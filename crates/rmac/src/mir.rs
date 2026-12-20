#![allow(dead_code)] // Full MIR subset and interpreter kept for library/test reuse.

// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Typed MIR subset with arithmetic, comparisons, branches, loops, stack slots,
//! reference interpreter, 2-pass ARM64 baseline lowering, and AnTT proof emitter.

use crate::arm64::{
    Cond, check_gpr, enc_add_reg_x, enc_add_sp, enc_adr, enc_b, enc_b_cond, enc_bl, enc_cmp_imm_x,
    enc_cmp_reg_x, enc_cset, enc_dmb_ish, enc_ldar_x, enc_ldp_fp_lr, enc_ldr_x_base, enc_ldr_x_sp,
    enc_mask_u8_x, enc_mov_reg_x,
    enc_movk_x, enc_movn_x, enc_movz_x, enc_msub_x, enc_mul_x, enc_ret, enc_sdiv_x, enc_stlr_x,
    enc_stp_fp_lr, enc_str_x_base, enc_str_x_sp, enc_sub_imm_x, enc_sub_reg_x, enc_sub_sp,
    enc_svc_darwin, enc_udiv_x, words_to_le_bytes,
};
use std::collections::{BTreeMap, BTreeSet};

/// Physical GPRs reserved for virtual registers (keeps x0..x2/x16 for Darwin ABI and avoids x18).
pub const REG_POOL: [u32; 10] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28];

#[derive(Clone, Debug)]
pub enum MirOp {
    Const { dst: usize, value: u64 },
    Add { dst: usize, lhs: usize, rhs: usize },
    Sub { dst: usize, lhs: usize, rhs: usize },
    SubImm { dst: usize, lhs: usize, imm: u16 },
    Mul { dst: usize, lhs: usize, rhs: usize },
    Div { dst: usize, lhs: usize, rhs: usize },
    Rem { dst: usize, lhs: usize, rhs: usize },
    DivU { dst: usize, lhs: usize, rhs: usize },
    RemU { dst: usize, lhs: usize, rhs: usize },
    CmpEq { dst: usize, lhs: usize, rhs: usize },
    CmpLt { dst: usize, lhs: usize, rhs: usize },
    CmpLtU { dst: usize, lhs: usize, rhs: usize },
    MaskU8 { dst: usize, src: usize },
    StoreSlot { src: usize, slot: usize },
    LoadSlot { dst: usize, slot: usize },
    LoadAt { dst: usize, addr: usize },
    StoreAt { addr: usize, src: usize },
    MmapAnon { dst: usize, len: u16 },
    Munmap { addr: usize, len: u16 },
    AtomicStoreRel { src: usize, addr: usize },
    AtomicLoadAcq { dst: usize, addr: usize },
    Barrier,
    FnEntry { id: usize, param_count: usize },
    Call { dst: usize, target_fn: usize, args: Vec<usize> },
    Ret { src: usize },
    Label { id: usize },
    Jump { target: usize },
    BranchIfGtImm { lhs: usize, imm: u16, target: usize },
    BranchIfEqZero { lhs: usize, target: usize },
    BranchIfLt { lhs: usize, rhs: usize, target: usize },
    Read { addr: usize, len: u16, dst: usize },
    Write { text: &'static str },
    WriteOwned { text: String },
    Exit { src: usize },
}

fn phys(vreg: usize) -> Result<u32, String> {
    let &reg = REG_POOL
        .get(vreg)
        .ok_or_else(|| format!("virtual register out of range: r{vreg}"))?;
    check_gpr(reg)?;
    Ok(reg)
}

fn stack_frame_bytes(ops: &[MirOp]) -> u16 {
    let max_slot = ops
        .iter()
        .filter_map(|op| match op {
            MirOp::StoreSlot { slot, .. } | MirOp::LoadSlot { slot, .. } => Some(*slot + 1),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    if max_slot == 0 {
        0
    } else {
        // Round slot space (8 bytes/slot) up to AAPCS64 16-byte alignment.
        ((max_slot * 8).div_ceil(16) * 16) as u16
    }
}

/// Callee frame size: 16B FP/LR + 80B saved `x19..x28` + 16B-aligned local slots.
const CALLEE_SAVE_BASE: u16 = 16;
const CALLEE_LOCALS_BASE: u16 = 96;

pub fn interpret_mir(ops: &[MirOp], step_limit: usize) -> Result<(Vec<u8>, u8), String> {
    interpret_mir_with_stdin(ops, &[], step_limit)
}

pub fn interpret_mir_with_stdin(
    ops: &[MirOp],
    stdin: &[u8],
    step_limit: usize,
) -> Result<(Vec<u8>, u8), String> {
    let mut labels = BTreeMap::new();
    let mut fn_entries: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    for (idx, op) in ops.iter().enumerate() {
        match op {
            MirOp::Label { id } => {
                labels.insert(*id, idx);
            }
            MirOp::FnEntry { id, param_count } => {
                fn_entries.insert(*id, (idx, *param_count));
            }
            _ => {}
        }
    }
    let mut regs = [0u64; REG_POOL.len()];
    let mut heap: BTreeMap<u64, u64> = BTreeMap::new();
    let mut next_page: u64 = 0x0002_0000_0000;
    let frame_bytes = stack_frame_bytes(ops) as usize;
    let mut stack = vec![0u64; frame_bytes / 8];
    let mut call_stack: Vec<(usize, [u64; REG_POOL.len()], Vec<u64>, usize)> = Vec::new();
    let mut stdin_pos = 0usize;
    let mut out = Vec::new();
    let mut pc = fn_entries.get(&0).map_or(0, |(idx, _)| *idx + 1);

    for _ in 0..step_limit {
        let op = ops.get(pc).ok_or("MIR fell off end without exit")?;
        match op {
            &MirOp::Const { dst, value } => {
                phys(dst)?;
                regs[dst] = value;
            }
            &MirOp::Add { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_add(regs[rhs]);
            }
            &MirOp::Sub { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_sub(regs[rhs]);
            }
            &MirOp::SubImm { dst, lhs, imm } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_sub(imm as u64);
            }
            &MirOp::Mul { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_mul(regs[rhs]);
            }
            &MirOp::Div { dst, lhs, rhs } => {
                phys(dst)?;
                let d = regs[rhs] as i64;
                if d == 0 {
                    return Err("division by zero".to_string());
                }
                regs[dst] = (regs[lhs] as i64).wrapping_div(d) as u64;
            }
            &MirOp::Rem { dst, lhs, rhs } => {
                phys(dst)?;
                let d = regs[rhs] as i64;
                if d == 0 {
                    return Err("remainder by zero".to_string());
                }
                regs[dst] = (regs[lhs] as i64).wrapping_rem(d) as u64;
            }
            &MirOp::DivU { dst, lhs, rhs } => {
                phys(dst)?;
                let d = regs[rhs];
                if d == 0 {
                    return Err("division by zero".to_string());
                }
                regs[dst] = regs[lhs] / d;
            }
            &MirOp::RemU { dst, lhs, rhs } => {
                phys(dst)?;
                let d = regs[rhs];
                if d == 0 {
                    return Err("remainder by zero".to_string());
                }
                regs[dst] = regs[lhs] % d;
            }
            &MirOp::CmpEq { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = u64::from(regs[lhs] == regs[rhs]);
            }
            &MirOp::CmpLt { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = u64::from((regs[lhs] as i64) < (regs[rhs] as i64));
            }
            &MirOp::CmpLtU { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = u64::from(regs[lhs] < regs[rhs]);
            }
            &MirOp::MaskU8 { dst, src } => {
                phys(dst)?;
                regs[dst] = regs[src] & 0xFF;
            }
            &MirOp::StoreSlot { src, slot } => {
                if slot >= stack.len() {
                    stack.resize(slot + 1, 0);
                }
                stack[slot] = regs[src];
            }
            &MirOp::LoadSlot { dst, slot } => {
                phys(dst)?;
                regs[dst] = *stack.get(slot).unwrap_or(&0);
            }
            &MirOp::LoadAt { dst, addr } => {
                phys(dst)?;
                let ptr = regs[addr];
                regs[dst] = *heap
                    .get(&ptr)
                    .ok_or("load from unmapped address (use-after-free)")?;
            }
            &MirOp::StoreAt { addr, src } => {
                let ptr = regs[addr];
                if !heap.contains_key(&ptr) {
                    return Err("store to unmapped address (use-after-free)".to_string());
                }
                heap.insert(ptr, regs[src]);
            }
            &MirOp::MmapAnon { dst, len } => {
                phys(dst)?;
                if len == 0 || !len.is_multiple_of(16384) {
                    return Err("mmap length must be a positive multiple of 16384 bytes".to_string());
                }
                let addr = next_page;
                next_page += len as u64;
                heap.insert(addr, 0);
                regs[dst] = addr;
            }
            &MirOp::Munmap { addr, .. } => {
                if heap.remove(&regs[addr]).is_none() {
                    return Err("munmap of unmapped address (double-free or invalid ptr)".to_string());
                }
            }
            &MirOp::AtomicStoreRel { src, addr } => {
                let ptr = regs[addr];
                if !heap.contains_key(&ptr) {
                    return Err("atomic store to unmapped address (use-after-free)".to_string());
                }
                heap.insert(ptr, regs[src]);
            }
            &MirOp::AtomicLoadAcq { dst, addr } => {
                phys(dst)?;
                let ptr = regs[addr];
                regs[dst] = *heap
                    .get(&ptr)
                    .ok_or("atomic load from unmapped address (use-after-free)")?;
            }
            MirOp::Barrier | MirOp::Label { .. } | MirOp::FnEntry { .. } => {}
            MirOp::Call { dst, target_fn, args } => {
                phys(*dst)?;
                let &(entry_idx, param_count) = fn_entries
                    .get(target_fn)
                    .ok_or_else(|| format!("unknown function id: {target_fn}"))?;
                if args.len() != param_count || args.len() > 8 {
                    return Err(format!(
                        "bad arg count calling fn {target_fn}: got {}, expected {param_count}",
                        args.len()
                    ));
                }
                let mut callee_regs = [0u64; REG_POOL.len()];
                for (i, &arg) in args.iter().enumerate() {
                    callee_regs[i] = regs[arg];
                }
                call_stack.push((pc + 1, regs, std::mem::take(&mut stack), *dst));
                regs = callee_regs;
                stack = vec![0u64; frame_bytes / 8];
                pc = entry_idx + 1;
                continue;
            }
            &MirOp::Ret { src } => {
                let val = regs[src];
                let (ret_pc, caller_regs, caller_stack, dst) = call_stack
                    .pop()
                    .ok_or("return executed with empty call stack")?;
                regs = caller_regs;
                stack = caller_stack;
                regs[dst] = val;
                pc = ret_pc;
                continue;
            }
            &MirOp::Jump { target } => {
                pc = *labels.get(&target).ok_or("unknown jump label")?;
                continue;
            }
            &MirOp::BranchIfGtImm { lhs, imm, target } => {
                if (regs[lhs] as i64) > (imm as i64) {
                    pc = *labels.get(&target).ok_or("unknown branch label")?;
                    continue;
                }
            }
            &MirOp::BranchIfEqZero { lhs, target } => {
                if regs[lhs] == 0 {
                    pc = *labels.get(&target).ok_or("unknown branch label")?;
                    continue;
                }
            }
            &MirOp::BranchIfLt { lhs, rhs, target } => {
                if (regs[lhs] as i64) < (regs[rhs] as i64) {
                    pc = *labels.get(&target).ok_or("unknown branch label")?;
                    continue;
                }
            }
            &MirOp::Read { addr, len, dst } => {
                phys(dst)?;
                let ptr = regs[addr];
                if !heap.contains_key(&ptr) {
                    return Err("read into unmapped address (use-after-free)".to_string());
                }
                let avail = stdin.len().saturating_sub(stdin_pos);
                let n = avail.min(len as usize);
                if n > 0 {
                    let mut buf = [0u8; 8];
                    let copy_n = n.min(8);
                    buf[..copy_n].copy_from_slice(&stdin[stdin_pos..stdin_pos + copy_n]);
                    heap.insert(ptr, u64::from_le_bytes(buf));
                    stdin_pos += n;
                }
                regs[dst] = n as u64;
            }
            MirOp::Write { text } => out.extend_from_slice(text.as_bytes()),
            MirOp::WriteOwned { text } => out.extend_from_slice(text.as_bytes()),
            &MirOp::Exit { src } => return Ok((out, (regs[src] & 0xFF) as u8)),
        }
        pc += 1;
    }
    Err("MIR interpreter exceeded step limit".to_string())
}

pub struct LoweredMir {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub words: Vec<u32>,
    pub used_regs: Vec<u32>,
    pub frame_bytes: u16,
    pub fn_frames: Vec<(usize, u16)>,
    pub syscalls: Vec<&'static str>,
}

enum BranchPatch {
    Uncond { idx: usize, target: usize },
    Cond { idx: usize, cond: Cond, target: usize },
    Call { idx: usize, target_fn: usize },
}

pub fn lower_mir_to_arm64(ops: &[MirOp]) -> Result<LoweredMir, String> {
    let mut words = Vec::new();
    let mut rodata = Vec::new();
    let mut adr_patches = Vec::new();
    let mut br_patches = Vec::new();
    let mut labels = BTreeMap::new();
    let mut fn_offsets = BTreeMap::new();
    let mut fn_frames = Vec::new();
    let mut regs_set: BTreeSet<u32> = [0, 1, 2, 16].into_iter().collect();
    let mut syscalls = Vec::new();
    let mut terminated = false;

    let has_fn_entries = ops.iter().any(|op| matches!(op, MirOp::FnEntry { .. }));
    let flat_frame_bytes = if has_fn_entries { 0 } else { stack_frame_bytes(ops) };

    // Build per-function frame sizes when `FnEntry` is present.
    let mut per_fn_locals: BTreeMap<usize, u16> = BTreeMap::new();
    if has_fn_entries {
        let mut cur_fn: Option<usize> = None;
        let mut max_slot = 0usize;
        for op in ops {
            match *op {
                MirOp::FnEntry { id, .. } => {
                    if let Some(prev) = cur_fn {
                        let local_b = if max_slot == 0 {
                            0
                        } else {
                            ((max_slot * 8).div_ceil(16) * 16) as u16
                        };
                        per_fn_locals.insert(prev, local_b);
                    }
                    cur_fn = Some(id);
                    max_slot = 0;
                }
                MirOp::StoreSlot { slot, .. } | MirOp::LoadSlot { slot, .. } => {
                    max_slot = max_slot.max(slot + 1);
                }
                _ => {}
            }
        }
        if let Some(prev) = cur_fn {
            let local_b = if max_slot == 0 {
                0
            } else {
                ((max_slot * 8).div_ceil(16) * 16) as u16
            };
            per_fn_locals.insert(prev, local_b);
        }
    }

    if !has_fn_entries && flat_frame_bytes > 0 {
        words.push(enc_sub_sp(flat_frame_bytes)?);
    }

    let mut cur_fn_id: Option<usize> = None;
    let mut cur_local_base: u16 = 0;
    let mut cur_fn_frame: u16 = flat_frame_bytes;

    for op in ops {
        match op {
            &MirOp::FnEntry { id, param_count } => {
                if param_count > 8 {
                    return Err(format!("fn {id} has {param_count} params (max 8)"));
                }
                fn_offsets.insert(id, words.len());
                cur_fn_id = Some(id);
                let local_b = *per_fn_locals.get(&id).unwrap_or(&0);
                if id == 0 {
                    // Entry `main`: starts at offset 0; no FP/LR save needed before Exit.
                    cur_local_base = 0;
                    cur_fn_frame = local_b;
                    fn_frames.push((id, local_b));
                    if local_b > 0 {
                        words.push(enc_sub_sp(local_b)?);
                    }
                } else {
                    // Helper function: full AAPCS64 prologue preserving FP/LR and x19..x28.
                    let total_frame = CALLEE_LOCALS_BASE + local_b;
                    if total_frame > 504 {
                        return Err(format!("fn {id} frame {total_frame} exceeds 504-byte STP limit"));
                    }
                    cur_local_base = CALLEE_LOCALS_BASE;
                    cur_fn_frame = total_frame;
                    fn_frames.push((id, total_frame));
                    words.push(enc_stp_fp_lr(total_frame)?);
                    for (i, &reg) in REG_POOL.iter().enumerate() {
                        words.push(enc_str_x_sp(reg, CALLEE_SAVE_BASE + (i * 8) as u16)?);
                    }
                    for i in 0..param_count {
                        let rd = phys(i)?;
                        regs_set.insert(rd);
                        words.push(enc_mov_reg_x(rd, i as u32)?);
                    }
                }
            }
            &MirOp::Call { dst, target_fn, ref args } => {
                if args.len() > 8 {
                    return Err(format!("call to fn {target_fn} has {} args (max 8)", args.len()));
                }
                let rd = phys(dst)?;
                regs_set.insert(rd);
                // x19..x28 are disjoint from AAPCS64 argument registers x0..x7.
                for (i, &arg) in args.iter().enumerate() {
                    let rm = phys(arg)?;
                    regs_set.insert(rm);
                    regs_set.insert(i as u32);
                    words.push(enc_mov_reg_x(i as u32, rm)?);
                }
                br_patches.push(BranchPatch::Call {
                    idx: words.len(),
                    target_fn,
                });
                words.push(0);
                words.push(enc_mov_reg_x(rd, 0)?);
            }
            &MirOp::Ret { src } => {
                let rm = phys(src)?;
                regs_set.insert(rm);
                words.push(enc_mov_reg_x(0, rm)?);
                if cur_fn_id != Some(0) && cur_fn_id.is_some() {
                    for (i, &reg) in REG_POOL.iter().enumerate() {
                        words.push(enc_ldr_x_sp(reg, CALLEE_SAVE_BASE + (i * 8) as u16)?);
                    }
                    words.push(enc_ldp_fp_lr(cur_fn_frame)?);
                }
                words.push(enc_ret());
            }
            &MirOp::Const { dst, value } => {
                let rd = phys(dst)?;
                regs_set.insert(rd);
                words.push(enc_movz_x(rd, (value & 0xFFFF) as u16, 0)?);
                for shift in [16u32, 32, 48] {
                    let chunk = ((value >> shift) & 0xFFFF) as u16;
                    if chunk != 0 {
                        words.push(enc_movk_x(rd, chunk, shift)?);
                    }
                }
            }
            &MirOp::Add { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_add_reg_x(rd, rn, rm)?);
            }
            &MirOp::Sub { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_sub_reg_x(rd, rn, rm)?);
            }
            &MirOp::SubImm { dst, lhs, imm } => {
                let (rd, rn) = (phys(dst)?, phys(lhs)?);
                regs_set.extend([rd, rn]);
                words.push(enc_sub_imm_x(rd, rn, imm)?);
            }
            &MirOp::Mul { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_mul_x(rd, rn, rm)?);
            }
            &MirOp::Div { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_sdiv_x(rd, rn, rm)?);
            }
            &MirOp::Rem { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm, 9]);
                // x9 is caller-saved scratch (never x18, never in REG_POOL).
                words.push(enc_sdiv_x(9, rn, rm)?);
                words.push(enc_msub_x(rd, 9, rm, rn)?);
            }
            &MirOp::DivU { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_udiv_x(rd, rn, rm)?);
            }
            &MirOp::RemU { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm, 9]);
                words.push(enc_udiv_x(9, rn, rm)?);
                words.push(enc_msub_x(rd, 9, rm, rn)?);
            }
            &MirOp::CmpEq { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                words.push(enc_cset(rd, Cond::Eq)?);
            }
            &MirOp::CmpLt { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                words.push(enc_cset(rd, Cond::Lt)?);
            }
            &MirOp::CmpLtU { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                words.push(enc_cset(rd, Cond::Lo)?);
            }
            &MirOp::MaskU8 { dst, src } => {
                let (rd, rn) = (phys(dst)?, phys(src)?);
                regs_set.extend([rd, rn]);
                words.push(enc_mask_u8_x(rd, rn)?);
            }
            &MirOp::StoreSlot { src, slot } => {
                let rt = phys(src)?;
                regs_set.insert(rt);
                words.push(enc_str_x_sp(rt, cur_local_base + (slot * 8) as u16)?);
            }
            &MirOp::LoadSlot { dst, slot } => {
                let rt = phys(dst)?;
                regs_set.insert(rt);
                words.push(enc_ldr_x_sp(rt, cur_local_base + (slot * 8) as u16)?);
            }
            &MirOp::LoadAt { dst, addr } => {
                let (rt, rn) = (phys(dst)?, phys(addr)?);
                regs_set.extend([rt, rn]);
                words.push(enc_ldr_x_base(rt, rn, 0)?);
            }
            &MirOp::StoreAt { addr, src } => {
                let (rn, rt) = (phys(addr)?, phys(src)?);
                regs_set.extend([rt, rn]);
                words.push(enc_str_x_base(rt, rn, 0)?);
            }
            &MirOp::MmapAnon { dst, len } => {
                if len == 0 || !len.is_multiple_of(16384) {
                    return Err("mmap length must be a positive multiple of 16384 bytes".to_string());
                }
                let rd = phys(dst)?;
                regs_set.extend([3, 4, 5, rd]);
                // Darwin SYS_mmap(0, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0)
                words.push(enc_movz_x(0, 0, 0)?);
                words.push(enc_movz_x(1, len, 0)?);
                words.push(enc_movz_x(2, 0x0003, 0)?); // PROT_READ | PROT_WRITE
                words.push(enc_movz_x(3, 0x1002, 0)?); // MAP_PRIVATE | MAP_ANON
                words.push(enc_movn_x(4, 0, 0)?);      // fd = -1
                words.push(enc_movz_x(5, 0, 0)?);      // offset = 0
                words.push(enc_movz_x(16, 197, 0)?);   // SYS_mmap
                words.push(enc_svc_darwin());
                words.push(enc_mov_reg_x(rd, 0)?);
                if !syscalls.contains(&"mmap") {
                    syscalls.push("mmap");
                }
            }
            &MirOp::Munmap { addr, len } => {
                if len == 0 || !len.is_multiple_of(16384) {
                    return Err("munmap length must be a positive multiple of 16384 bytes".to_string());
                }
                let ra = phys(addr)?;
                regs_set.insert(ra);
                words.push(enc_mov_reg_x(0, ra)?);
                words.push(enc_movz_x(1, len, 0)?);
                words.push(enc_movz_x(16, 73, 0)?);    // SYS_munmap
                words.push(enc_svc_darwin());
                if !syscalls.contains(&"munmap") {
                    syscalls.push("munmap");
                }
            }
            &MirOp::AtomicStoreRel { src, addr } => {
                let (rt, rn) = (phys(src)?, phys(addr)?);
                regs_set.extend([rt, rn]);
                words.push(enc_stlr_x(rt, rn)?);
            }
            &MirOp::AtomicLoadAcq { dst, addr } => {
                let (rt, rn) = (phys(dst)?, phys(addr)?);
                regs_set.extend([rt, rn]);
                words.push(enc_ldar_x(rt, rn)?);
            }
            MirOp::Barrier => {
                words.push(enc_dmb_ish());
            }
            &MirOp::Label { id } => {
                labels.insert(id, words.len());
            }
            &MirOp::Jump { target } => {
                br_patches.push(BranchPatch::Uncond { idx: words.len(), target });
                words.push(0);
            }
            &MirOp::BranchIfGtImm { lhs, imm, target } => {
                let rn = phys(lhs)?;
                regs_set.insert(rn);
                words.push(enc_cmp_imm_x(rn, imm)?);
                br_patches.push(BranchPatch::Cond {
                    idx: words.len(),
                    cond: Cond::Gt,
                    target,
                });
                words.push(0);
            }
            &MirOp::BranchIfEqZero { lhs, target } => {
                let rn = phys(lhs)?;
                regs_set.insert(rn);
                words.push(enc_cmp_imm_x(rn, 0)?);
                br_patches.push(BranchPatch::Cond {
                    idx: words.len(),
                    cond: Cond::Eq,
                    target,
                });
                words.push(0);
            }
            &MirOp::BranchIfLt { lhs, rhs, target } => {
                let (rn, rm) = (phys(lhs)?, phys(rhs)?);
                regs_set.extend([rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                br_patches.push(BranchPatch::Cond {
                    idx: words.len(),
                    cond: Cond::Lt,
                    target,
                });
                words.push(0);
            }
            &MirOp::Read { addr, len, dst } => {
                let (ra, rd) = (phys(addr)?, phys(dst)?);
                regs_set.extend([ra, rd]);
                // Darwin SYS_read(0, addr, len)
                words.push(enc_movz_x(0, 0, 0)?);
                words.push(enc_mov_reg_x(1, ra)?);
                words.push(enc_movz_x(2, len, 0)?);
                words.push(enc_movz_x(16, 3, 0)?);
                words.push(enc_svc_darwin());
                words.push(enc_mov_reg_x(rd, 0)?);
                if !syscalls.contains(&"read") {
                    syscalls.push("read");
                }
            }
            MirOp::Write { text } => {
                let data = text.as_bytes();
                let len = u16::try_from(data.len()).map_err(|_| "write exceeds 65535 bytes")?;
                let off = rodata.len();
                rodata.extend_from_slice(data);
                words.push(enc_movz_x(0, 1, 0)?);
                adr_patches.push((words.len(), off));
                words.push(0);
                words.push(enc_movz_x(2, len, 0)?);
                words.push(enc_movz_x(16, 4, 0)?);
                words.push(enc_svc_darwin());
                if !syscalls.contains(&"write") {
                    syscalls.push("write");
                }
            }
            MirOp::WriteOwned { text } => {
                let data = text.as_bytes();
                let len = u16::try_from(data.len()).map_err(|_| "write exceeds 65535 bytes")?;
                let off = rodata.len();
                rodata.extend_from_slice(data);
                words.push(enc_movz_x(0, 1, 0)?);
                adr_patches.push((words.len(), off));
                words.push(0);
                words.push(enc_movz_x(2, len, 0)?);
                words.push(enc_movz_x(16, 4, 0)?);
                words.push(enc_svc_darwin());
                if !syscalls.contains(&"write") {
                    syscalls.push("write");
                }
            }
            &MirOp::Exit { src } => {
                let rm = phys(src)?;
                regs_set.insert(rm);
                words.push(enc_mov_reg_x(0, rm)?);
                let exit_frame = if has_fn_entries { cur_fn_frame } else { flat_frame_bytes };
                if exit_frame > 0 {
                    words.push(enc_add_sp(exit_frame)?);
                }
                words.push(enc_movz_x(16, 1, 0)?);
                words.push(enc_svc_darwin());
                if !syscalls.contains(&"exit") {
                    syscalls.push("exit");
                }
                terminated = true;
            }
        }
    }

    if !terminated {
        return Err("MIR program missing terminating exit op".to_string());
    }

    // Pass 2: patch PC-relative branches, BL calls, and rodata ADR instructions.
    for patch in br_patches {
        match patch {
            BranchPatch::Uncond { idx, target } => {
                let dest = *labels.get(&target).ok_or("unknown jump label")?;
                words[idx] = enc_b(dest as i32 - idx as i32)?;
            }
            BranchPatch::Cond { idx, cond, target } => {
                let dest = *labels.get(&target).ok_or("unknown branch label")?;
                words[idx] = enc_b_cond(cond, dest as i32 - idx as i32)?;
            }
            BranchPatch::Call { idx, target_fn } => {
                let dest = *fn_offsets
                    .get(&target_fn)
                    .ok_or_else(|| format!("unknown call target fn {target_fn}"))?;
                words[idx] = enc_bl(dest as i32 - idx as i32)?;
            }
        }
    }
    let code_len = (words.len() * 4) as i32;
    for (adr_idx, ro_off) in adr_patches {
        let delta = code_len + ro_off as i32 - (adr_idx * 4) as i32;
        words[adr_idx] = enc_adr(1, delta)?;
    }

    let entry_frame = if has_fn_entries {
        fn_frames.first().map_or(0, |&(_, b)| b)
    } else {
        flat_frame_bytes
    };

    Ok(LoweredMir {
        code: words_to_le_bytes(&words),
        rodata,
        words,
        used_regs: regs_set.into_iter().collect(),
        frame_bytes: entry_frame,
        fn_frames,
        syscalls,
    })
}

pub fn emit_mir_proof_antt(module_name: &str, lowered: &LoweredMir) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    out.push_str("-- Generated by rattle-lite Rust MIR lowering (Apache-2.0)\n");
    out.push_str("from Prim.Native.Nat use ℕ\n");
    out.push_str("from RattleMac.arm64.Subset use INSTR_BYTES, is_sp_aligned, is_usable_gpr\n");
    out.push_str("from RattleMac.darwin.Executable use is_allowed_runtime_call\n");
    out.push_str("from RattleMac.darwin.Sysno use DarwinCall\n");
    out.push_str("from std.Bool use true\n");
    out.push_str("from std.List use List, [], ◌∷◌\n");
    out.push_str("from std.Path use refl, ◌≡◌\n\n");
    write!(out, "-- Module: {module_name}\n").unwrap();
    out.push_str("abbrev pub emitted_words : List ℕ\nemitted_words = ");
    for w in &lowered.words {
        write!(out, "{w} ∷ ").unwrap();
    }
    out.push_str("[]\n\npub fixed_width_a64 : INSTR_BYTES ≡ 4\nfixed_width_a64 = refl\n\n");
    write!(out,
        "pub frame_sp_aligned : is_sp_aligned {} ≡ true\nframe_sp_aligned = refl\n\n",
        lowered.frame_bytes
    ).unwrap();
    for &(fn_id, fbytes) in &lowered.fn_frames {
        write!(out,
            "pub frame_fn{fn_id}_sp_aligned : is_sp_aligned {fbytes} ≡ true\nframe_fn{fn_id}_sp_aligned = refl\n"
        ).unwrap();
    }
    if !lowered.fn_frames.is_empty() {
        out.push('\n');
    }
    for r in &lowered.used_regs {
        write!(out,
            "pub reg_x{r}_safe : is_usable_gpr {r} ≡ true\nreg_x{r}_safe = refl\n"
        ).unwrap();
    }
    out.push('\n');
    for name in &lowered.syscalls {
        write!(out,
            "pub call_{name}_allowed : is_allowed_runtime_call DarwinCall.{name} ≡ true\ncall_{name}_allowed = refl\n"
        ).unwrap();
    }
    out
}

pub const ADD_EXIT_DEMO: &[MirOp] = &[
    MirOp::Const { dst: 0, value: 19 },
    MirOp::Const { dst: 1, value: 23 },
    MirOp::Add { dst: 2, lhs: 0, rhs: 1 },
    MirOp::Write { text: "mir-ok\n" },
    MirOp::Exit { src: 2 },
];

/// Real looping program using a 16-byte stack slot, MUL, CMP, B.GT, and SubImm:
/// Computes `5! = 120`, stores/reloads result via stack slot 0, prints `"fact5-ok\n"`, exits 120.
pub const FACT5_LOOP_DEMO: &[MirOp] = &[
    MirOp::Const { dst: 0, value: 5 },   // n = 5
    MirOp::Const { dst: 1, value: 1 },   // acc = 1
    MirOp::Label { id: 0 },              // loop:
    MirOp::Mul { dst: 1, lhs: 1, rhs: 0 },
    MirOp::SubImm { dst: 0, lhs: 0, imm: 1 },
    MirOp::BranchIfGtImm { lhs: 0, imm: 1, target: 0 },
    MirOp::StoreSlot { src: 1, slot: 0 },
    MirOp::LoadSlot { dst: 2, slot: 0 },
    MirOp::Write { text: "fact5-ok\n" },
    MirOp::Exit { src: 2 },
];

/// Real Darwin heap + ARMv8 acquire-release demo:
/// Maps 16 KiB RW anon page, release-stores 77, DMB ISH, acquire-loads 77, unmaps, prints `"heap-ok\n"`, exits 77.
pub const HEAP_ATOMIC_DEMO: &[MirOp] = &[
    MirOp::MmapAnon { dst: 0, len: 16384 },
    MirOp::Const { dst: 1, value: 77 },
    MirOp::AtomicStoreRel { src: 1, addr: 0 },
    MirOp::Barrier,
    MirOp::AtomicLoadAcq { dst: 2, addr: 0 },
    MirOp::Munmap { addr: 0, len: 16384 },
    MirOp::Write { text: "heap-ok\n" },
    MirOp::Exit { src: 2 },
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_exit_interpreter_and_lowering() {
        let (stdout, code) = interpret_mir(ADD_EXIT_DEMO, 64).unwrap();
        assert_eq!(stdout, b"mir-ok\n");
        assert_eq!(code, 42);

        let lowered = lower_mir_to_arm64(ADD_EXIT_DEMO).unwrap();
        assert!(!lowered.used_regs.contains(&18));
        assert_eq!(lowered.frame_bytes, 0);
        assert_eq!(lowered.syscalls, vec!["write", "exit"]);
    }

    #[test]
    fn fact5_loop_with_stack_slot_and_proof() {
        let (stdout, code) = interpret_mir(FACT5_LOOP_DEMO, 128).unwrap();
        assert_eq!(stdout, b"fact5-ok\n");
        assert_eq!(code, 120);

        let lowered = lower_mir_to_arm64(FACT5_LOOP_DEMO).unwrap();
        assert!(!lowered.used_regs.contains(&18));
        assert_eq!(lowered.frame_bytes, 16); // AAPCS64 16-byte aligned!
        assert_eq!(lowered.syscalls, vec!["write", "exit"]);
        let proof = emit_mir_proof_antt("fact5", &lowered);
        assert!(proof.contains("frame_sp_aligned : is_sp_aligned 16 ≡ true"));
        assert!(proof.contains("call_write_allowed"));
        assert!(proof.contains("call_exit_allowed"));
    }

    #[test]
    fn heap_atomic_roundtrip_and_uaf_guard() {
        let (stdout, code) = interpret_mir(HEAP_ATOMIC_DEMO, 64).unwrap();
        assert_eq!(stdout, b"heap-ok\n");
        assert_eq!(code, 77);

        let lowered = lower_mir_to_arm64(HEAP_ATOMIC_DEMO).unwrap();
        assert!(!lowered.used_regs.contains(&18));
        assert_eq!(lowered.syscalls, vec!["mmap", "munmap", "write", "exit"]);

        // Use-after-free must be caught by the MIR interpreter.
        let uaf = [
            MirOp::MmapAnon { dst: 0, len: 16384 },
            MirOp::Munmap { addr: 0, len: 16384 },
            MirOp::AtomicLoadAcq { dst: 1, addr: 0 },
            MirOp::Exit { src: 1 },
        ];
        assert!(interpret_mir(&uaf, 64).is_err());
    }
}
