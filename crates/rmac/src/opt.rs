// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Lightweight single-pass MIR constant-folding optimizer.
//!
//! Resets abstract register facts at every control-flow boundary (`Label`, `Jump`, `Branch*`)
//! so loops and merges remain sound with zero heavy CFG/SSA infrastructure.

use crate::mir::MirOp;
use std::collections::BTreeMap;

/// Fold compile-time arithmetic and comparisons within straight-line basic blocks.
pub fn optimize_mir(ops: &[MirOp]) -> Vec<MirOp> {
    let mut consts: BTreeMap<usize, u64> = BTreeMap::new();
    let mut out = Vec::with_capacity(ops.len());

    for op in ops {
        match op {
            &MirOp::Const { dst, value } => {
                consts.insert(dst, value);
                out.push(op.clone());
            }
            &MirOp::Add { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = a.wrapping_add(b);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::Sub { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = a.wrapping_sub(b);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::SubImm { dst, lhs, imm } => {
                if let Some(&a) = consts.get(&lhs) {
                    let val = a.wrapping_sub(imm as u64);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::Mul { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = a.wrapping_mul(b);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::Div { dst, lhs, rhs } => {
                // Only fold when divisor is statically non-zero (`OptSoundness.div_nonzero_guard`).
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs))
                    && (b as i64) != 0
                {
                    let val = (a as i64).wrapping_div(b as i64) as u64;
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::Rem { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs))
                    && (b as i64) != 0
                {
                    let val = (a as i64).wrapping_rem(b as i64) as u64;
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::DivU { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs))
                    && b != 0
                {
                    let val = a / b;
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::RemU { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs))
                    && b != 0
                {
                    let val = a % b;
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::CmpEq { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = u64::from(a == b);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::CmpLt { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = u64::from((a as i64) < (b as i64));
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::CmpLtU { dst, lhs, rhs } => {
                if let (Some(&a), Some(&b)) = (consts.get(&lhs), consts.get(&rhs)) {
                    let val = u64::from(a < b);
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::MaskU8 { dst, src } => {
                if let Some(&a) = consts.get(&src) {
                    let val = a & 0xFF;
                    consts.insert(dst, val);
                    out.push(MirOp::Const { dst, value: val });
                } else {
                    consts.remove(&dst);
                    out.push(op.clone());
                }
            }
            &MirOp::LoadSlot { dst, .. }
            | &MirOp::LoadAt { dst, .. }
            | &MirOp::Read { dst, .. }
            | &MirOp::MmapAnon { dst, .. }
            | &MirOp::AtomicLoadAcq { dst, .. } => {
                consts.remove(&dst);
                out.push(op.clone());
            }
            MirOp::Label { .. }
            | MirOp::Jump { .. }
            | MirOp::FnEntry { .. }
            | MirOp::Call { .. }
            | MirOp::Ret { .. }
            | MirOp::BranchIfGtImm { .. }
            | MirOp::BranchIfEqZero { .. }
            | MirOp::BranchIfLt { .. } => {
                consts.clear();
                out.push(op.clone());
            }
            _ => out.push(op.clone()),
        }
    }
    out
}

/// Remove dead `Const` definitions never read before overwrite or program `Exit`.
fn eliminate_dead_consts(ops: &mut Vec<MirOp>) {
    let mut keep = vec![true; ops.len()];
    let mut live: BTreeMap<usize, bool> = BTreeMap::new();
    let mut closed_tail = false; // true after Exit with no intervening branch target

    for (i, op) in ops.iter().enumerate().rev() {
        match op {
            &MirOp::Const { dst, .. } => {
                let is_live = match live.get(&dst) {
                    Some(&flag) => flag,
                    None => !closed_tail,
                };
                if !is_live {
                    keep[i] = false;
                }
                live.insert(dst, false);
            }
            &MirOp::Add { dst, lhs, rhs }
            | &MirOp::Sub { dst, lhs, rhs }
            | &MirOp::Mul { dst, lhs, rhs }
            | &MirOp::Div { dst, lhs, rhs }
            | &MirOp::Rem { dst, lhs, rhs }
            | &MirOp::DivU { dst, lhs, rhs }
            | &MirOp::RemU { dst, lhs, rhs }
            | &MirOp::CmpEq { dst, lhs, rhs }
            | &MirOp::CmpLt { dst, lhs, rhs }
            | &MirOp::CmpLtU { dst, lhs, rhs } => {
                live.insert(dst, false);
                live.insert(lhs, true);
                live.insert(rhs, true);
            }
            &MirOp::MaskU8 { dst, src } => {
                live.insert(dst, false);
                live.insert(src, true);
            }
            &MirOp::SubImm { dst, lhs, .. } => {
                live.insert(dst, false);
                live.insert(lhs, true);
            }
            &MirOp::StoreSlot { src, .. } => {
                live.insert(src, true);
            }
            &MirOp::StoreAt { addr, src } => {
                live.insert(addr, true);
                live.insert(src, true);
            }
            &MirOp::LoadAt { dst, addr } => {
                live.insert(dst, false);
                live.insert(addr, true);
            }
            &MirOp::Read { addr, dst, .. } => {
                live.insert(dst, false);
                live.insert(addr, true);
            }
            &MirOp::Exit { src } => {
                live.clear();
                live.insert(src, true);
                closed_tail = true;
            }
            &MirOp::Ret { src } => {
                live.clear();
                live.insert(src, true);
                closed_tail = true;
            }
            MirOp::Call { dst, args, .. } => {
                live.insert(*dst, false);
                for &a in args {
                    live.insert(a, true);
                }
            }
            MirOp::FnEntry { .. } => {
                live.clear();
                closed_tail = false;
            }
            &MirOp::LoadSlot { dst, .. } | &MirOp::MmapAnon { dst, .. } => {
                live.insert(dst, false);
            }
            &MirOp::Munmap { addr, .. } => {
                live.insert(addr, true);
            }
            &MirOp::AtomicStoreRel { src, addr } => {
                live.insert(src, true);
                live.insert(addr, true);
            }
            &MirOp::AtomicLoadAcq { dst, addr } => {
                live.insert(dst, false);
                live.insert(addr, true);
            }
            &MirOp::BranchIfGtImm { lhs, .. } | &MirOp::BranchIfEqZero { lhs, .. } => {
                live.clear();
                live.insert(lhs, true);
                closed_tail = false;
            }
            &MirOp::BranchIfLt { lhs, rhs, .. } => {
                live.clear();
                live.insert(lhs, true);
                live.insert(rhs, true);
                closed_tail = false;
            }
            MirOp::Label { .. } | MirOp::Jump { .. } => {
                // Be conservative across control flow boundaries.
                live.clear();
                closed_tail = false;
            }
            MirOp::Barrier | MirOp::Write { .. } | MirOp::WriteOwned { .. } => {}
        }
    }
    let mut keep = keep.into_iter();
    ops.retain(|_| keep.next().unwrap());
}

pub fn optimize_and_dce(ops: &[MirOp]) -> Vec<MirOp> {
    let mut folded = optimize_mir(ops);
    eliminate_dead_consts(&mut folded);
    folded
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{ADD_EXIT_DEMO, FACT5_LOOP_DEMO, interpret_mir, lower_mir_to_arm64};

    #[test]
    fn folds_and_shrinks_add_exit_preserving_semantics() {
        let opt = optimize_and_dce(ADD_EXIT_DEMO);
        assert_eq!(interpret_mir(ADD_EXIT_DEMO, 64).unwrap(), interpret_mir(&opt, 64).unwrap());
        let w_orig = lower_mir_to_arm64(ADD_EXIT_DEMO).unwrap().words.len();
        let w_opt = lower_mir_to_arm64(&opt).unwrap().words.len();
        assert!(w_opt < w_orig, "expected fewer words after fold+DCE: {w_opt} vs {w_orig}");
    }

    #[test]
    fn preserves_fact5_loop_semantics() {
        let opt = optimize_and_dce(FACT5_LOOP_DEMO);
        assert_eq!(
            interpret_mir(FACT5_LOOP_DEMO, 128).unwrap(),
            interpret_mir(&opt, 128).unwrap()
        );
    }

    #[test]
    fn folds_div_rem_safely_and_skips_zero() {
        let prog = [
            MirOp::Const { dst: 0, value: 47 },
            MirOp::Const { dst: 1, value: 5 },
            MirOp::Div { dst: 2, lhs: 0, rhs: 1 },
            MirOp::Rem { dst: 3, lhs: 0, rhs: 1 },
            MirOp::Add { dst: 4, lhs: 2, rhs: 3 },
            MirOp::Exit { src: 4 },
        ];
        let opt = optimize_and_dce(&prog);
        assert_eq!(interpret_mir(&prog, 64).unwrap(), interpret_mir(&opt, 64).unwrap());
        assert_eq!(interpret_mir(&opt, 64).unwrap().1, 11); // 47/5 + 47%5 = 9 + 2

        let div_zero = [
            MirOp::Const { dst: 0, value: 10 },
            MirOp::Const { dst: 1, value: 0 },
            MirOp::Div { dst: 2, lhs: 0, rhs: 1 },
            MirOp::Exit { src: 2 },
        ];
        let opt_zero = optimize_mir(&div_zero);
        assert!(opt_zero.iter().any(|op| matches!(op, MirOp::Div { .. })));
        assert!(interpret_mir(&opt_zero, 64).is_err());
    }
}
