#![allow(dead_code)] // Full MIR subset and interpreter kept for library/test reuse.

// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Typed MIR subset with arithmetic, comparisons, branches, loops, stack slots,
//! reference interpreter, 2-pass ARM64 baseline lowering, and AnTT proof emitter.

use crate::arm64::{
    Cond, check_gpr, enc_add_reg_x, enc_add_sp, enc_adr, enc_b, enc_b_cond, enc_cmp_imm_x,
    enc_cmp_reg_x, enc_cset, enc_dmb_ish, enc_ldar_x, enc_ldr_x_sp, enc_mov_reg_x, enc_movk_x,
    enc_movn_x, enc_movz_x, enc_mul_x, enc_stlr_x, enc_str_x_sp, enc_sub_imm_x, enc_sub_reg_x,
    enc_sub_sp, enc_svc_darwin, words_to_le_bytes,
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
    CmpEq { dst: usize, lhs: usize, rhs: usize },
    CmpLt { dst: usize, lhs: usize, rhs: usize },
    StoreSlot { src: usize, slot: usize },
    LoadSlot { dst: usize, slot: usize },
    MmapAnon { dst: usize, len: u16 },
    Munmap { addr: usize, len: u16 },
    AtomicStoreRel { src: usize, addr: usize },
    AtomicLoadAcq { dst: usize, addr: usize },
    Barrier,
    Label { id: usize },
    Jump { target: usize },
    BranchIfGtImm { lhs: usize, imm: u16, target: usize },
    BranchIfEqZero { lhs: usize, target: usize },
    Write { text: &'static str },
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
        .filter_map(|op| match *op {
            MirOp::StoreSlot { slot, .. } | MirOp::LoadSlot { slot, .. } => Some(slot + 1),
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

pub fn interpret_mir(ops: &[MirOp], step_limit: usize) -> Result<(Vec<u8>, u8), String> {
    let mut labels = BTreeMap::new();
    for (idx, op) in ops.iter().enumerate() {
        if let MirOp::Label { id } = *op {
            labels.insert(id, idx);
        }
    }
    let mut regs = [0u64; REG_POOL.len()];
    let mut heap: BTreeMap<u64, u64> = BTreeMap::new();
    let mut next_page: u64 = 0x0002_0000_0000;
    let frame_bytes = stack_frame_bytes(ops) as usize;
    let mut stack = vec![0u64; frame_bytes / 8];
    let mut out = Vec::new();
    let mut pc = 0usize;

    for _ in 0..step_limit {
        let op = ops.get(pc).ok_or("MIR fell off end without exit")?;
        match *op {
            MirOp::Const { dst, value } => {
                phys(dst)?;
                regs[dst] = value;
            }
            MirOp::Add { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_add(regs[rhs]);
            }
            MirOp::Sub { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_sub(regs[rhs]);
            }
            MirOp::SubImm { dst, lhs, imm } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_sub(imm as u64);
            }
            MirOp::Mul { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = regs[lhs].wrapping_mul(regs[rhs]);
            }
            MirOp::CmpEq { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = u64::from(regs[lhs] == regs[rhs]);
            }
            MirOp::CmpLt { dst, lhs, rhs } => {
                phys(dst)?;
                regs[dst] = u64::from((regs[lhs] as i64) < (regs[rhs] as i64));
            }
            MirOp::StoreSlot { src, slot } => {
                stack[slot] = regs[src];
            }
            MirOp::LoadSlot { dst, slot } => {
                phys(dst)?;
                regs[dst] = stack[slot];
            }
            MirOp::MmapAnon { dst, len } => {
                phys(dst)?;
                if len == 0 || !len.is_multiple_of(16384) {
                    return Err("mmap length must be a positive multiple of 16384 bytes".to_string());
                }
                let addr = next_page;
                next_page += len as u64;
                heap.insert(addr, 0);
                regs[dst] = addr;
            }
            MirOp::Munmap { addr, .. } => {
                if heap.remove(&regs[addr]).is_none() {
                    return Err("munmap of unmapped address (double-free or invalid ptr)".to_string());
                }
            }
            MirOp::AtomicStoreRel { src, addr } => {
                let ptr = regs[addr];
                if !heap.contains_key(&ptr) {
                    return Err("atomic store to unmapped address (use-after-free)".to_string());
                }
                heap.insert(ptr, regs[src]);
            }
            MirOp::AtomicLoadAcq { dst, addr } => {
                phys(dst)?;
                let ptr = regs[addr];
                regs[dst] = *heap
                    .get(&ptr)
                    .ok_or("atomic load from unmapped address (use-after-free)")?;
            }
            MirOp::Barrier => {}
            MirOp::Label { .. } => {}
            MirOp::Jump { target } => {
                pc = *labels.get(&target).ok_or("unknown jump label")?;
                continue;
            }
            MirOp::BranchIfGtImm { lhs, imm, target } => {
                if (regs[lhs] as i64) > (imm as i64) {
                    pc = *labels.get(&target).ok_or("unknown branch label")?;
                    continue;
                }
            }
            MirOp::BranchIfEqZero { lhs, target } => {
                if regs[lhs] == 0 {
                    pc = *labels.get(&target).ok_or("unknown branch label")?;
                    continue;
                }
            }
            MirOp::Write { text } => out.extend_from_slice(text.as_bytes()),
            MirOp::Exit { src } => return Ok((out, (regs[src] & 0xFF) as u8)),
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
    pub syscalls: Vec<&'static str>,
}

enum BranchPatch {
    Uncond { idx: usize, target: usize },
    Cond { idx: usize, cond: Cond, target: usize },
}

pub fn lower_mir_to_arm64(ops: &[MirOp]) -> Result<LoweredMir, String> {
    let mut words = Vec::new();
    let mut rodata = Vec::new();
    let mut adr_patches = Vec::new();
    let mut br_patches = Vec::new();
    let mut labels = BTreeMap::new();
    let mut regs_set: BTreeSet<u32> = [0, 1, 2, 16].into_iter().collect();
    let mut syscalls = Vec::new();
    let mut terminated = false;

    let frame_bytes = stack_frame_bytes(ops);
    if frame_bytes > 0 {
        words.push(enc_sub_sp(frame_bytes)?);
    }

    for op in ops {
        match *op {
            MirOp::Const { dst, value } => {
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
            MirOp::Add { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_add_reg_x(rd, rn, rm)?);
            }
            MirOp::Sub { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_sub_reg_x(rd, rn, rm)?);
            }
            MirOp::SubImm { dst, lhs, imm } => {
                let (rd, rn) = (phys(dst)?, phys(lhs)?);
                regs_set.extend([rd, rn]);
                words.push(enc_sub_imm_x(rd, rn, imm)?);
            }
            MirOp::Mul { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_mul_x(rd, rn, rm)?);
            }
            MirOp::CmpEq { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                words.push(enc_cset(rd, Cond::Eq)?);
            }
            MirOp::CmpLt { dst, lhs, rhs } => {
                let (rd, rn, rm) = (phys(dst)?, phys(lhs)?, phys(rhs)?);
                regs_set.extend([rd, rn, rm]);
                words.push(enc_cmp_reg_x(rn, rm)?);
                words.push(enc_cset(rd, Cond::Lt)?);
            }
            MirOp::StoreSlot { src, slot } => {
                let rt = phys(src)?;
                regs_set.insert(rt);
                words.push(enc_str_x_sp(rt, (slot * 8) as u16)?);
            }
            MirOp::LoadSlot { dst, slot } => {
                let rt = phys(dst)?;
                regs_set.insert(rt);
                words.push(enc_ldr_x_sp(rt, (slot * 8) as u16)?);
            }
            MirOp::MmapAnon { dst, len } => {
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
            MirOp::Munmap { addr, len } => {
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
            MirOp::AtomicStoreRel { src, addr } => {
                let (rt, rn) = (phys(src)?, phys(addr)?);
                regs_set.extend([rt, rn]);
                words.push(enc_stlr_x(rt, rn)?);
            }
            MirOp::AtomicLoadAcq { dst, addr } => {
                let (rt, rn) = (phys(dst)?, phys(addr)?);
                regs_set.extend([rt, rn]);
                words.push(enc_ldar_x(rt, rn)?);
            }
            MirOp::Barrier => {
                words.push(enc_dmb_ish());
            }
            MirOp::Label { id } => {
                labels.insert(id, words.len());
            }
            MirOp::Jump { target } => {
                br_patches.push(BranchPatch::Uncond { idx: words.len(), target });
                words.push(0);
            }
            MirOp::BranchIfGtImm { lhs, imm, target } => {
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
            MirOp::BranchIfEqZero { lhs, target } => {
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
            MirOp::Exit { src } => {
                let rm = phys(src)?;
                regs_set.insert(rm);
                words.push(enc_mov_reg_x(0, rm)?);
                if frame_bytes > 0 {
                    words.push(enc_add_sp(frame_bytes)?);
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

    // Pass 2: patch PC-relative branches and rodata ADR instructions.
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
        }
    }
    let code_len = (words.len() * 4) as i32;
    for (adr_idx, ro_off) in adr_patches {
        let delta = code_len + ro_off as i32 - (adr_idx * 4) as i32;
        words[adr_idx] = enc_adr(1, delta)?;
    }

    Ok(LoweredMir {
        code: words_to_le_bytes(&words),
        rodata,
        words,
        used_regs: regs_set.into_iter().collect(),
        frame_bytes,
        syscalls,
    })
}

pub fn emit_mir_proof_antt(module_name: &str, lowered: &LoweredMir) -> String {
    let mut out = String::new();
    out.push_str("-- Generated by rattle-lite Rust MIR lowering (Apache-2.0)\n");
    out.push_str("from Prim.Native.Nat use ℕ\n");
    out.push_str("from RattleMac.arm64.Subset use INSTR_BYTES, is_sp_aligned, is_usable_gpr\n");
    out.push_str("from RattleMac.darwin.Executable use is_allowed_runtime_call\n");
    out.push_str("from RattleMac.darwin.Sysno use DarwinCall\n");
    out.push_str("from std.Bool use true\n");
    out.push_str("from std.List use List, [], ◌∷◌\n");
    out.push_str("from std.Path use refl, ◌≡◌\n\n");
    out.push_str(&format!("-- Verified module: {module_name}\n"));
    out.push_str("abbrev pub emitted_words : List ℕ\nemitted_words = ");
    for w in &lowered.words {
        out.push_str(&format!("{w} ∷ "));
    }
    out.push_str("[]\n\npub fixed_width_a64 : INSTR_BYTES ≡ 4\nfixed_width_a64 = refl\n\n");
    out.push_str(&format!(
        "pub frame_sp_aligned : is_sp_aligned {} ≡ true\nframe_sp_aligned = refl\n\n",
        lowered.frame_bytes
    ));
    for r in &lowered.used_regs {
        out.push_str(&format!(
            "pub reg_x{r}_safe : is_usable_gpr {r} ≡ true\nreg_x{r}_safe = refl\n"
        ));
    }
    out.push('\n');
    for name in &lowered.syscalls {
        out.push_str(&format!(
            "pub call_{name}_allowed : is_allowed_runtime_call DarwinCall.{name} ≡ true\ncall_{name}_allowed = refl\n"
        ));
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
