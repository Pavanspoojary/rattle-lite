// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Type-checker, linear `PageBuf` ownership verifier (`Live | Moved | Freed`),
//! MIR lowering, and contract certificate emitter for `.rt` programs.

use crate::front::{BinOp, Expr, FnDef, Program, Stmt, Ty};
use crate::mir::MirOp;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OwnState {
    Live,
    Moved,
    Freed,
}

#[derive(Clone, Debug)]
struct VarInfo {
    ty: Ty,
    mutable: bool,
    slot: usize,
    own: OwnState,
}

pub struct CheckedProgram {
    pub ops: Vec<MirOp>,
}

fn is_int(ty: &Ty) -> bool {
    matches!(ty, Ty::U8 | Ty::U64 | Ty::I64)
}

fn collect_calls(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { name, args } => {
            out.insert(name.clone());
            for a in args {
                collect_calls(a, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_calls(lhs, out);
            collect_calls(rhs, out);
        }
        Expr::Cast { expr, .. } => collect_calls(expr, out),
        _ => {}
    }
}

fn collect_stmt_calls(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => collect_calls(init, out),
            Stmt::Assign { val, .. } => collect_calls(val, out),
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_calls(cond, out);
                collect_stmt_calls(then_body, out);
                collect_stmt_calls(else_body, out);
            }
            Stmt::While { cond, body } => {
                collect_calls(cond, out);
                collect_stmt_calls(body, out);
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => collect_calls(e, out),
            Stmt::Return(None) => {}
        }
    }
}

/// Merge user program with transitively reachable helpers from stdlib programs.
pub fn merge_reachable_stdlib(mut user: Program, stdlibs: Vec<Program>) -> Program {
    let mut helpers = BTreeMap::new();
    for lib in stdlibs {
        for f in lib.fns {
            helpers.insert(f.name.clone(), f);
        }
    }
    for f in &user.fns {
        helpers.remove(&f.name);
    }
    // Preserve the name order used for function IDs. Removing a helper marks it visited.
    let mut queue: Vec<_> = (0..user.fns.len()).collect();
    queue.sort_unstable_by_key(|&i| &user.fns[i].name);
    while let Some(i) = queue.pop() {
        let mut called = BTreeSet::new();
        collect_stmt_calls(&user.fns[i].body, &mut called);
        for name in called {
            if let Some(helper) = helpers.remove(&name) {
                queue.push(user.fns.len());
                user.fns.push(helper);
            }
        }
    }
    user
}

fn check_contract_expr(
    expr: &Expr,
    vars: &BTreeMap<String, Ty>,
    fn_sigs: &BTreeMap<String, (Vec<Ty>, Ty)>,
) -> Result<Ty, String> {
    match expr {
        Expr::Int(_) => Ok(Ty::U64),
        Expr::Bool(_) => Ok(Ty::Bool),
        Expr::Str(_) => Err("string literal not allowed in contract clause".to_string()),
        Expr::Var(name) => vars
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown variable '{name}' in contract")),
        Expr::Cast { expr, ty } => {
            let inner = check_contract_expr(expr, vars, fn_sigs)?;
            if is_int(&inner) && is_int(ty) {
                Ok(ty.clone())
            } else {
                Err("invalid cast in contract".to_string())
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let lt = check_contract_expr(lhs, vars, fn_sigs)?;
            let rt = check_contract_expr(rhs, vars, fn_sigs)?;
            if !is_int(&lt) || !is_int(&rt) {
                if !matches!(op, BinOp::Eq | BinOp::Ne) || lt != rt {
                    return Err(format!("contract binary op {op:?} type mismatch: {lt:?} vs {rt:?}"));
                }
            }
            match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Ok(Ty::Bool)
                }
                _ => Ok(lt),
            }
        }
        Expr::Call { name, args } => {
            let (ptys, rty) = fn_sigs
                .get(name)
                .ok_or_else(|| format!("unknown call '{name}' in contract"))?;
            if args.len() != ptys.len() {
                return Err(format!("bad arg count in contract call '{name}'"));
            }
            for (a, p) in args.iter().zip(ptys.iter()) {
                let at = check_contract_expr(a, vars, fn_sigs)?;
                if &at != p && !(is_int(&at) && is_int(p)) {
                    return Err(format!("contract arg type mismatch calling '{name}'"));
                }
            }
            Ok(rty.clone())
        }
    }
}

struct LowerCtx<'a> {
    fn_ids: &'a BTreeMap<String, usize>,
    fn_sigs: &'a BTreeMap<String, (Vec<Ty>, Ty)>,
    vars: BTreeMap<String, VarInfo>,
    next_slot: usize,
    next_label: usize,
    ops: Vec<MirOp>,
    is_main: bool,
    ret_ty: Ty,
    terminated: bool,
}

impl<'a> LowerCtx<'a> {
    fn alloc_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn alloc_label(&mut self) -> usize {
        let l = self.next_label;
        self.next_label += 1;
        l
    }

    fn check_no_leaks(&self, context: &str) -> Result<(), String> {
        for (name, info) in &self.vars {
            if info.ty == Ty::PageBuf && info.own == OwnState::Live {
                return Err(format!(
                    "memory leak: PageBuf '{name}' is still live at {context} (call free_page)"
                ));
            }
        }
        Ok(())
    }

    fn emit_exit_or_ret(&mut self, src_reg: usize) {
        if self.is_main {
            self.ops.push(MirOp::Exit { src: src_reg });
        } else {
            self.ops.push(MirOp::Ret { src: src_reg });
        }
        self.terminated = true;
    }

    fn lower_expr(&mut self, expr: &Expr) -> Result<Ty, String> {
        match expr {
            Expr::Int(v) => {
                self.ops.push(MirOp::Const {
                    dst: 0,
                    value: *v as u64,
                });
                Ok(Ty::U64)
            }
            Expr::Bool(b) => {
                self.ops.push(MirOp::Const {
                    dst: 0,
                    value: u64::from(*b),
                });
                Ok(Ty::Bool)
            }
            Expr::Str(_) => Err("string literal only valid as argument to write(...)".to_string()),
            Expr::Var(name) => {
                let info = self
                    .vars
                    .get(name)
                    .ok_or_else(|| format!("unknown variable: '{name}'"))?
                    .clone();
                if info.ty == Ty::PageBuf && info.own != OwnState::Live {
                    return Err(format!(
                        "use-after-{:?}: PageBuf '{name}' cannot be used",
                        info.own
                    ));
                }
                self.ops.push(MirOp::LoadSlot {
                    dst: 0,
                    slot: info.slot,
                });
                Ok(info.ty)
            }
            Expr::Cast { expr, ty } => {
                let inner = self.lower_expr(expr)?;
                if is_int(&inner) && is_int(ty) {
                    if *ty == Ty::U8 {
                        self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                    }
                    Ok(ty.clone())
                } else {
                    Err(format!("cannot cast {inner:?} as {ty:?}"))
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let lt = self.lower_expr(lhs)?;
                let tmp = self.alloc_slot();
                self.ops.push(MirOp::StoreSlot { src: 0, slot: tmp });
                let rt = self.lower_expr(rhs)?;
                if !(is_int(&lt) && is_int(&rt))
                    && !(matches!(op, BinOp::Eq | BinOp::Ne) && lt == rt)
                {
                    return Err(format!("binary op {op:?} type mismatch: {lt:?} vs {rt:?}"));
                }
                // Move rhs -> r1, reload lhs -> r0.
                let rhs_tmp = self.alloc_slot();
                self.ops.push(MirOp::StoreSlot { src: 0, slot: rhs_tmp });
                self.ops.push(MirOp::LoadSlot { dst: 0, slot: tmp });
                self.ops.push(MirOp::LoadSlot { dst: 1, slot: rhs_tmp });
                let unsigned = matches!(lt, Ty::U8 | Ty::U64) && matches!(rt, Ty::U8 | Ty::U64);
                let result_u8 = lt == Ty::U8 && rt == Ty::U8;
                match op {
                    BinOp::Add => {
                        self.ops.push(MirOp::Add { dst: 0, lhs: 0, rhs: 1 });
                        if result_u8 {
                            self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                        }
                        Ok(lt)
                    }
                    BinOp::Sub => {
                        self.ops.push(MirOp::Sub { dst: 0, lhs: 0, rhs: 1 });
                        if result_u8 {
                            self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                        }
                        Ok(lt)
                    }
                    BinOp::Mul => {
                        self.ops.push(MirOp::Mul { dst: 0, lhs: 0, rhs: 1 });
                        if result_u8 {
                            self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                        }
                        Ok(lt)
                    }
                    BinOp::Div => {
                        self.ops.push(if unsigned {
                            MirOp::DivU { dst: 0, lhs: 0, rhs: 1 }
                        } else {
                            MirOp::Div { dst: 0, lhs: 0, rhs: 1 }
                        });
                        Ok(lt)
                    }
                    BinOp::Rem => {
                        self.ops.push(if unsigned {
                            MirOp::RemU { dst: 0, lhs: 0, rhs: 1 }
                        } else {
                            MirOp::Rem { dst: 0, lhs: 0, rhs: 1 }
                        });
                        Ok(lt)
                    }
                    BinOp::Eq => {
                        self.ops.push(MirOp::CmpEq { dst: 0, lhs: 0, rhs: 1 });
                        Ok(Ty::Bool)
                    }
                    BinOp::Ne => {
                        self.ops.push(MirOp::CmpEq { dst: 2, lhs: 0, rhs: 1 });
                        self.ops.push(MirOp::Const { dst: 3, value: 1 });
                        self.ops.push(MirOp::Sub { dst: 0, lhs: 3, rhs: 2 });
                        Ok(Ty::Bool)
                    }
                    BinOp::Lt => {
                        self.ops.push(if unsigned {
                            MirOp::CmpLtU { dst: 0, lhs: 0, rhs: 1 }
                        } else {
                            MirOp::CmpLt { dst: 0, lhs: 0, rhs: 1 }
                        });
                        Ok(Ty::Bool)
                    }
                    BinOp::Gt => {
                        self.ops.push(if unsigned {
                            MirOp::CmpLtU { dst: 0, lhs: 1, rhs: 0 }
                        } else {
                            MirOp::CmpLt { dst: 0, lhs: 1, rhs: 0 }
                        });
                        Ok(Ty::Bool)
                    }
                    BinOp::Le => {
                        // a <= b  <=>  !(b < a)
                        self.ops.push(if unsigned {
                            MirOp::CmpLtU { dst: 2, lhs: 1, rhs: 0 }
                        } else {
                            MirOp::CmpLt { dst: 2, lhs: 1, rhs: 0 }
                        });
                        self.ops.push(MirOp::Const { dst: 3, value: 1 });
                        self.ops.push(MirOp::Sub { dst: 0, lhs: 3, rhs: 2 });
                        Ok(Ty::Bool)
                    }
                    BinOp::Ge => {
                        // a >= b  <=>  !(a < b)
                        self.ops.push(if unsigned {
                            MirOp::CmpLtU { dst: 2, lhs: 0, rhs: 1 }
                        } else {
                            MirOp::CmpLt { dst: 2, lhs: 0, rhs: 1 }
                        });
                        self.ops.push(MirOp::Const { dst: 3, value: 1 });
                        self.ops.push(MirOp::Sub { dst: 0, lhs: 3, rhs: 2 });
                        Ok(Ty::Bool)
                    }
                }
            }
            Expr::Call { name, args } => match name.as_str() {
                "write" => {
                    if args.len() != 1 {
                        return Err("write expects exactly 1 string literal".to_string());
                    }
                    match &args[0] {
                        Expr::Str(s) => {
                            self.ops.push(MirOp::WriteOwned { text: s.clone() });
                            self.ops.push(MirOp::Const { dst: 0, value: 0 });
                            Ok(Ty::Unit)
                        }
                        _ => Err("write argument must be a string literal".to_string()),
                    }
                }
                "alloc_page" => {
                    if !args.is_empty() {
                        return Err("alloc_page expects 0 arguments".to_string());
                    }
                    self.ops.push(MirOp::MmapAnon { dst: 0, len: 16384 });
                    Ok(Ty::PageBuf)
                }
                "free_page" => {
                    if args.len() != 1 {
                        return Err("free_page expects 1 PageBuf argument".to_string());
                    }
                    let var_name = match &args[0] {
                        Expr::Var(n) => n.clone(),
                        _ => return Err("free_page expects a PageBuf variable".to_string()),
                    };
                    let (slot, ty, own) = {
                        let info = self
                            .vars
                            .get(&var_name)
                            .ok_or_else(|| format!("unknown PageBuf '{var_name}'"))?;
                        (info.slot, info.ty.clone(), info.own)
                    };
                    if ty != Ty::PageBuf {
                        return Err(format!("free_page expected PageBuf, got {ty:?}"));
                    }
                    match own {
                        OwnState::Live => {}
                        OwnState::Freed => {
                            return Err(format!("double-free: PageBuf '{var_name}' already freed"));
                        }
                        OwnState::Moved => {
                            return Err(format!("use-after-move: PageBuf '{var_name}' already moved"));
                        }
                    }
                    self.ops.push(MirOp::LoadSlot { dst: 0, slot });
                    self.ops.push(MirOp::Munmap { addr: 0, len: 16384 });
                    self.vars.get_mut(&var_name).unwrap().own = OwnState::Freed;
                    self.ops.push(MirOp::Const { dst: 0, value: 0 });
                    Ok(Ty::Unit)
                }
                "load" => {
                    if args.len() != 1 {
                        return Err("load expects 1 PageBuf argument".to_string());
                    }
                    let var_name = match &args[0] {
                        Expr::Var(n) => n.clone(),
                        _ => return Err("load expects a PageBuf variable".to_string()),
                    };
                    let info = self
                        .vars
                        .get(&var_name)
                        .ok_or_else(|| format!("unknown PageBuf '{var_name}'"))?
                        .clone();
                    if info.ty != Ty::PageBuf {
                        return Err(format!("load expected PageBuf, got {:?}", info.ty));
                    }
                    if info.own != OwnState::Live {
                        return Err(format!(
                            "use-after-{:?}: cannot load from PageBuf '{var_name}'",
                            info.own
                        ));
                    }
                    self.ops.push(MirOp::LoadSlot { dst: 1, slot: info.slot });
                    self.ops.push(MirOp::LoadAt { dst: 0, addr: 1 });
                    Ok(Ty::U64)
                }
                "store" => {
                    if args.len() != 2 {
                        return Err("store expects (PageBuf, u64)".to_string());
                    }
                    let var_name = match &args[0] {
                        Expr::Var(n) => n.clone(),
                        _ => return Err("store expects a PageBuf variable".to_string()),
                    };
                    let info = self
                        .vars
                        .get(&var_name)
                        .ok_or_else(|| format!("unknown PageBuf '{var_name}'"))?
                        .clone();
                    if info.ty != Ty::PageBuf {
                        return Err(format!("store expected PageBuf, got {:?}", info.ty));
                    }
                    if info.own != OwnState::Live {
                        return Err(format!(
                            "use-after-{:?}: cannot store into PageBuf '{var_name}'",
                            info.own
                        ));
                    }
                    let vt = self.lower_expr(&args[1])?;
                    if !is_int(&vt) {
                        return Err(format!("store value must be integer, got {vt:?}"));
                    }
                    self.ops.push(MirOp::LoadSlot { dst: 1, slot: info.slot });
                    self.ops.push(MirOp::StoreAt { addr: 1, src: 0 });
                    self.ops.push(MirOp::Const { dst: 0, value: 0 });
                    Ok(Ty::Unit)
                }
                "read" => {
                    if args.len() != 2 {
                        return Err("read expects (PageBuf, len)".to_string());
                    }
                    let var_name = match &args[0] {
                        Expr::Var(n) => n.clone(),
                        _ => return Err("read expects a PageBuf variable".to_string()),
                    };
                    let len = match &args[1] {
                        Expr::Int(v) if *v > 0 && *v <= 16384 => *v as u16,
                        _ => return Err("read length must be integer in 1..=16384".to_string()),
                    };
                    let info = self
                        .vars
                        .get(&var_name)
                        .ok_or_else(|| format!("unknown PageBuf '{var_name}'"))?
                        .clone();
                    if info.ty != Ty::PageBuf || info.own != OwnState::Live {
                        return Err(format!(
                            "invalid PageBuf '{var_name}' in read (state {:?})",
                            info.own
                        ));
                    }
                    self.ops.push(MirOp::LoadSlot { dst: 1, slot: info.slot });
                    self.ops.push(MirOp::Read {
                        addr: 1,
                        len,
                        dst: 0,
                    });
                    Ok(Ty::U64)
                }
                "assert" => {
                    if args.len() != 1 {
                        return Err("assert expects 1 bool argument".to_string());
                    }
                    let ct = self.lower_expr(&args[0])?;
                    if ct != Ty::Bool {
                        return Err(format!("assert expects bool, got {ct:?}"));
                    }
                    let ok_lbl = self.alloc_label();
                    let fail_lbl = self.alloc_label();
                    self.ops.push(MirOp::BranchIfEqZero {
                        lhs: 0,
                        target: fail_lbl,
                    });
                    self.ops.push(MirOp::Jump { target: ok_lbl });
                    self.ops.push(MirOp::Label { id: fail_lbl });
                    self.ops.push(MirOp::Write {
                        text: "assert-failed\n",
                    });
                    self.ops.push(MirOp::Const { dst: 0, value: 1 });
                    self.ops.push(MirOp::Exit { src: 0 });
                    self.ops.push(MirOp::Label { id: ok_lbl });
                    self.ops.push(MirOp::Const { dst: 0, value: 0 });
                    Ok(Ty::Unit)
                }
                _ => {
                    let target_fn = *self
                        .fn_ids
                        .get(name)
                        .ok_or_else(|| format!("unknown function: '{name}'"))?;
                    let (ptys, rty) = self.fn_sigs.get(name).unwrap().clone();
                    if args.len() != ptys.len() {
                        return Err(format!(
                            "fn '{name}' expects {} args, got {}",
                            ptys.len(),
                            args.len()
                        ));
                    }
                    let mut arg_slots = Vec::with_capacity(args.len());
                    for (arg, expected) in args.iter().zip(ptys.iter()) {
                        let actual = self.lower_expr(arg)?;
                        if &actual != expected && !(is_int(&actual) && is_int(expected)) {
                            return Err(format!(
                                "arg mismatch calling '{name}': got {actual:?}, expected {expected:?}"
                            ));
                        }
                        if *expected == Ty::U8 && actual != Ty::U8 {
                            self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                        }
                        if *expected == Ty::PageBuf
                            && let Expr::Var(vn) = arg
                        {
                            self.vars.get_mut(vn).unwrap().own = OwnState::Moved;
                        }
                        let s = self.alloc_slot();
                        self.ops.push(MirOp::StoreSlot { src: 0, slot: s });
                        arg_slots.push(s);
                    }
                    let mut arg_regs = Vec::with_capacity(arg_slots.len());
                    for (i, s) in arg_slots.into_iter().enumerate() {
                        self.ops.push(MirOp::LoadSlot { dst: i, slot: s });
                        arg_regs.push(i);
                    }
                    self.ops.push(MirOp::Call {
                        dst: 0,
                        target_fn,
                        args: arg_regs,
                    });
                    Ok(rty)
                }
            },
        }
    }

    fn lower_block(&mut self, stmts: &[Stmt]) -> Result<(), String> {
        for s in stmts {
            if self.terminated {
                break;
            }
            self.lower_stmt(s)?;
        }
        Ok(())
    }

    fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                ty,
                init,
            } => {
                if let Some(prev) = self.vars.get(name)
                    && prev.ty == Ty::PageBuf
                    && prev.own == OwnState::Live
                {
                    return Err(format!(
                        "memory leak: rebinding live PageBuf '{name}' without freeing"
                    ));
                }
                let actual = self.lower_expr(init)?;
                let final_ty = match ty {
                    Some(t) if t == &actual || (is_int(t) && is_int(&actual)) => t.clone(),
                    Some(t) => {
                        return Err(format!(
                            "let '{name}' type mismatch: declared {t:?}, got {actual:?}"
                        ));
                    }
                    None => actual.clone(),
                };
                if final_ty == Ty::U8 && actual != Ty::U8 {
                    self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                }
                if final_ty == Ty::PageBuf
                    && let Expr::Var(vn) = init
                {
                    self.vars.get_mut(vn).unwrap().own = OwnState::Moved;
                }
                let slot = self.alloc_slot();
                self.ops.push(MirOp::StoreSlot { src: 0, slot });
                self.vars.insert(
                    name.clone(),
                    VarInfo {
                        ty: final_ty,
                        mutable: *mutable,
                        slot,
                        own: OwnState::Live,
                    },
                );
                Ok(())
            }
            Stmt::Assign { name, val } => {
                let info = self
                    .vars
                    .get(name)
                    .ok_or_else(|| format!("assign to unknown variable '{name}'"))?
                    .clone();
                if !info.mutable {
                    return Err(format!("cannot assign to immutable variable '{name}'"));
                }
                if info.ty == Ty::PageBuf && info.own == OwnState::Live {
                    return Err(format!(
                        "memory leak: overwriting live PageBuf '{name}' without freeing"
                    ));
                }
                let vt = self.lower_expr(val)?;
                if vt != info.ty && !(is_int(&vt) && is_int(&info.ty)) {
                    return Err(format!(
                        "assign '{name}' mismatch: expected {:?}, got {vt:?}",
                        info.ty
                    ));
                }
                if info.ty == Ty::U8 && vt != Ty::U8 {
                    self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                }
                self.ops.push(MirOp::StoreSlot {
                    src: 0,
                    slot: info.slot,
                });
                if info.ty == Ty::PageBuf {
                    self.vars.get_mut(name).unwrap().own = OwnState::Live;
                }
                Ok(())
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let ct = self.lower_expr(cond)?;
                if ct != Ty::Bool {
                    return Err(format!("if condition must be bool, got {ct:?}"));
                }
                let else_lbl = self.alloc_label();
                let end_lbl = self.alloc_label();
                self.ops.push(MirOp::BranchIfEqZero {
                    lhs: 0,
                    target: else_lbl,
                });

                let base_vars = self.vars.clone();
                let base_term = self.terminated;

                self.lower_block(then_body)?;
                let then_vars = self.vars.clone();
                let then_term = self.terminated;
                if !then_term {
                    self.ops.push(MirOp::Jump { target: end_lbl });
                }

                self.vars = base_vars;
                self.terminated = base_term;
                self.ops.push(MirOp::Label { id: else_lbl });
                self.lower_block(else_body)?;
                let else_vars = self.vars.clone();
                let else_term = self.terminated;
                self.ops.push(MirOp::Label { id: end_lbl });

                if !then_term && !else_term {
                    for (k, v) in &then_vars {
                        if v.ty == Ty::PageBuf
                            && let Some(ev) = else_vars.get(k)
                            && v.own != ev.own
                        {
                            return Err(format!(
                                "inconsistent PageBuf '{k}' ownership across if/else ({:?} vs {:?})",
                                v.own, ev.own
                            ));
                        }
                    }
                    self.vars = then_vars;
                    self.terminated = false;
                } else if then_term && !else_term {
                    self.vars = else_vars;
                    self.terminated = false;
                } else if !then_term && else_term {
                    self.vars = then_vars;
                    self.terminated = false;
                } else {
                    self.terminated = true;
                }
                Ok(())
            }
            Stmt::While { cond, body } => {
                let loop_lbl = self.alloc_label();
                let end_lbl = self.alloc_label();
                self.ops.push(MirOp::Label { id: loop_lbl });
                let ct = self.lower_expr(cond)?;
                if ct != Ty::Bool {
                    return Err(format!("while condition must be bool, got {ct:?}"));
                }
                self.ops.push(MirOp::BranchIfEqZero {
                    lhs: 0,
                    target: end_lbl,
                });
                let before_own: BTreeMap<String, OwnState> = self
                    .vars
                    .iter()
                    .filter(|(_, v)| v.ty == Ty::PageBuf)
                    .map(|(k, v)| (k.clone(), v.own))
                    .collect();
                self.lower_block(body)?;
                for (k, state) in before_own {
                    if let Some(v) = self.vars.get(&k)
                        && v.own != state
                    {
                        return Err(format!(
                            "PageBuf '{k}' ownership changed inside while loop ({state:?} -> {:?})",
                            v.own
                        ));
                    }
                }
                self.ops.push(MirOp::Jump { target: loop_lbl });
                self.ops.push(MirOp::Label { id: end_lbl });
                self.terminated = false;
                Ok(())
            }
            Stmt::Return(expr_opt) => {
                if let Some(e) = expr_opt {
                    let rt = self.lower_expr(e)?;
                    if rt != self.ret_ty && !(is_int(&rt) && is_int(&self.ret_ty)) {
                        return Err(format!(
                            "return type mismatch: expected {:?}, got {rt:?}",
                            self.ret_ty
                        ));
                    }
                    if self.ret_ty == Ty::U8 && rt != Ty::U8 {
                        self.ops.push(MirOp::MaskU8 { dst: 0, src: 0 });
                    }
                    if self.ret_ty == Ty::PageBuf
                        && let Expr::Var(vn) = e
                    {
                        self.vars.get_mut(vn).unwrap().own = OwnState::Moved;
                    }
                } else {
                    if self.ret_ty != Ty::Unit {
                        return Err(format!("empty return in fn returning {:?}", self.ret_ty));
                    }
                    self.ops.push(MirOp::Const { dst: 0, value: 0 });
                }
                self.check_no_leaks("return")?;
                self.emit_exit_or_ret(0);
                Ok(())
            }
            Stmt::Expr(e) => {
                let ty = self.lower_expr(e)?;
                if ty == Ty::PageBuf {
                    return Err("leaked PageBuf expression value (bind and call free_page)".to_string());
                }
                Ok(())
            }
        }
    }
}

pub fn typecheck_and_lower(prog: &Program) -> Result<CheckedProgram, String> {
    if prog.fns.is_empty() {
        return Err("program has no functions".to_string());
    }
    let mut fn_ids = BTreeMap::new();
    let mut fn_sigs = BTreeMap::new();
    let mut has_main = false;
    let mut next_id = 1usize;

    for f in &prog.fns {
        if f.params.len() > 8 {
            return Err(format!("fn '{}' has {} params (max 8)", f.name, f.params.len()));
        }
        if fn_sigs.contains_key(&f.name) {
            return Err(format!("duplicate function definition: '{}'", f.name));
        }
        let id = if f.name == "main" {
            has_main = true;
            0
        } else {
            let cur = next_id;
            next_id += 1;
            cur
        };
        fn_ids.insert(f.name.clone(), id);
        fn_sigs.insert(
            f.name.clone(),
            (f.params.iter().map(|p| p.ty.clone()).collect(), f.ret_ty.clone()),
        );
    }
    if !has_main {
        return Err("missing entry point 'fn main()'".to_string());
    }

    // Order `main` (id=0) FIRST so entry execution begins at instruction offset 0.
    let mut ordered: Vec<&FnDef> = prog.fns.iter().collect();
    ordered.sort_by_key(|f| fn_ids[&f.name]);

    let mut ops = Vec::new();
    let mut next_label = 0usize;

    for f in ordered {
        let id = fn_ids[&f.name];
        let mut contract_vars: BTreeMap<String, Ty> = f
            .params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect();
        for req in &f.requires {
            let ty = check_contract_expr(req, &contract_vars, &fn_sigs)?;
            if ty != Ty::Bool {
                return Err(format!("fn '{}' requires clause must be bool", f.name));
            }
        }
        contract_vars.insert("result".to_string(), f.ret_ty.clone());
        for ens in &f.ensures {
            let ty = check_contract_expr(ens, &contract_vars, &fn_sigs)?;
            if ty != Ty::Bool {
                return Err(format!("fn '{}' ensures clause must be bool", f.name));
            }
        }

        ops.push(MirOp::FnEntry {
            id,
            param_count: f.params.len(),
        });

        let mut ctx = LowerCtx {
            fn_ids: &fn_ids,
            fn_sigs: &fn_sigs,
            vars: BTreeMap::new(),
            next_slot: 0,
            next_label,
            ops: Vec::new(),
            is_main: id == 0,
            ret_ty: f.ret_ty.clone(),
            terminated: false,
        };

        for (i, p) in f.params.iter().enumerate() {
            let slot = ctx.alloc_slot();
            ctx.ops.push(MirOp::StoreSlot { src: i, slot });
            ctx.vars.insert(
                p.name.clone(),
                VarInfo {
                    ty: p.ty.clone(),
                    mutable: false,
                    slot,
                    own: OwnState::Live,
                },
            );
        }

        ctx.lower_block(&f.body)?;
        if !ctx.terminated {
            ctx.check_no_leaks(&format!("end of fn '{}'", f.name))?;
            ctx.ops.push(MirOp::Const { dst: 0, value: 0 });
            ctx.emit_exit_or_ret(0);
        }
        next_label = ctx.next_label;
        ops.extend(ctx.ops);
    }

    Ok(CheckedProgram { ops })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::front::parse_program;
    use crate::mir::interpret_mir;

    #[test]
    fn reachable_helpers_preserve_user_overrides_and_terminate_on_cycles() {
        let user = parse_program("
            fn main() -> u8 { return a(); }
            fn local() -> u8 { return 1; }
        ").unwrap();
        let lib = parse_program("
            fn a() -> u8 { return b() + local(); }
            fn b() -> u8 { return a(); }
            fn local() -> u8 { return unused(); }
            fn unused() -> u8 { return 0; }
        ").unwrap();
        let merged = merge_reachable_stdlib(user, vec![lib]);
        let names: Vec<_> = merged.fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["main", "local", "a", "b"]);
    }

    #[test]
    fn rejects_use_after_free_compile_time() {
        let src = r#"
            fn main() -> u8 {
                let p: PageBuf = alloc_page();
                free_page(p);
                let x: u64 = load(p);
                return x as u8;
            }
        "#;
        let err = typecheck_and_lower(&parse_program(src).unwrap()).err().unwrap();
        assert!(err.contains("use-after-Freed"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_double_free_compile_time() {
        let src = r#"
            fn main() -> u8 {
                let p: PageBuf = alloc_page();
                free_page(p);
                free_page(p);
                return 0;
            }
        "#;
        let err = typecheck_and_lower(&parse_program(src).unwrap()).err().unwrap();
        assert!(err.contains("double-free"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_page_leak_compile_time() {
        let src = r#"
            fn main() -> u8 {
                let p: PageBuf = alloc_page();
                store(p, 7);
                return 0;
            }
        "#;
        let err = typecheck_and_lower(&parse_program(src).unwrap()).err().unwrap();
        assert!(err.contains("memory leak"), "unexpected error: {err}");
    }

    #[test]
    fn rejects_use_after_move_compile_time() {
        let src = r#"
            fn sink(buf: PageBuf) -> () {
                free_page(buf);
            }
            fn main() -> u8 {
                let p: PageBuf = alloc_page();
                sink(p);
                store(p, 1);
                return 0;
            }
        "#;
        let err = typecheck_and_lower(&parse_program(src).unwrap()).err().unwrap();
        assert!(err.contains("use-after-Moved"), "unexpected error: {err}");
    }

    #[test]
    fn compiles_and_runs_multi_fn_div_rem() {
        let src = r#"
            fn sum_div_rem(a: u64, b: u64) -> u64 {
                return (a / b) + (a % b);
            }
            fn main() -> u8 {
                let v: u64 = sum_div_rem(47, 5);
                return v as u8;
            }
        "#;
        let checked = typecheck_and_lower(&parse_program(src).unwrap()).unwrap();
        let (_, code) = interpret_mir(&checked.ops, 512).unwrap();
        assert_eq!(code, 11);
    }
}
