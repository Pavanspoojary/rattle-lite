#![allow(dead_code)] // Full MIR subset and interpreter kept for library/test reuse.

// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Minimal typed MIR subset, reference interpreter, ARM64 lowering, and AnTT proof emitter.

use crate::arm64::{
    check_gpr, enc_add_reg_x, enc_adr, enc_mov_reg_x, enc_movk_x, enc_movz_x, enc_sub_reg_x,
    enc_svc_darwin, words_to_le_bytes,
};
use std::collections::BTreeSet;

/// Physical GPRs reserved for virtual registers (keeps x0..x2/x16 for Darwin ABI and avoids x18).
pub const REG_POOL: [u32; 10] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28];

#[derive(Clone, Debug)]
pub enum MirOp {
    Const { dst: usize, value: u64 },
    Add { dst: usize, lhs: usize, rhs: usize },
    Sub { dst: usize, lhs: usize, rhs: usize },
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

pub fn interpret_mir(ops: &[MirOp]) -> Result<(Vec<u8>, u8), String> {
    let mut regs = [0u64; REG_POOL.len()];
    let mut out = Vec::new();
    for op in ops {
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
            MirOp::Write { text } => out.extend_from_slice(text.as_bytes()),
            MirOp::Exit { src } => return Ok((out, (regs[src] & 0xFF) as u8)),
        }
    }
    Err("MIR program missing terminating exit op".to_string())
}

pub struct LoweredMir {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub words: Vec<u32>,
    pub used_regs: Vec<u32>,
    pub syscalls: Vec<&'static str>,
}

pub fn lower_mir_to_arm64(ops: &[MirOp]) -> Result<LoweredMir, String> {
    let mut words = Vec::new();
    let mut rodata = Vec::new();
    let mut patches = Vec::new();
    let mut regs_set: BTreeSet<u32> = [0, 1, 2, 16].into_iter().collect();
    let mut syscalls = Vec::new();
    let mut terminated = false;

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
            MirOp::Write { text } => {
                let data = text.as_bytes();
                let len = u16::try_from(data.len()).map_err(|_| "write exceeds 65535 bytes")?;
                let off = rodata.len();
                rodata.extend_from_slice(data);
                words.push(enc_movz_x(0, 1, 0)?);
                patches.push((words.len(), off));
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
                words.push(enc_movz_x(16, 1, 0)?);
                words.push(enc_svc_darwin());
                if !syscalls.contains(&"exit") {
                    syscalls.push("exit");
                }
                terminated = true;
                break;
            }
        }
    }

    if !terminated {
        return Err("MIR program missing terminating exit op".to_string());
    }

    let code_len = (words.len() * 4) as i32;
    for (adr_idx, ro_off) in patches {
        let delta = code_len + ro_off as i32 - (adr_idx * 4) as i32;
        words[adr_idx] = enc_adr(1, delta)?;
    }

    Ok(LoweredMir {
        code: words_to_le_bytes(&words),
        rodata,
        words,
        used_regs: regs_set.into_iter().collect(),
        syscalls,
    })
}

pub fn emit_mir_proof_antt(module_name: &str, lowered: &LoweredMir) -> String {
    let mut out = String::new();
    out.push_str("-- Generated by rattle-lite Rust MIR lowering (Apache-2.0)\n");
    out.push_str("from Prim.Native.Nat use ℕ\n");
    out.push_str("from RattleMac.arm64.Subset use INSTR_BYTES, is_usable_gpr\n");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_exit_interpreter_and_lowering() {
        let (stdout, code) = interpret_mir(ADD_EXIT_DEMO).unwrap();
        assert_eq!(stdout, b"mir-ok\n");
        assert_eq!(code, 42);

        let lowered = lower_mir_to_arm64(ADD_EXIT_DEMO).unwrap();
        assert!(!lowered.used_regs.contains(&18));
        assert_eq!(lowered.syscalls, vec!["write", "exit"]);
        let proof = emit_mir_proof_antt("add_exit", &lowered);
        assert!(proof.contains("call_write_allowed"));
        assert!(proof.contains("call_exit_allowed"));
    }
}
