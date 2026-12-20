// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Translate `.rt` `requires`/`ensures` contracts into real AnTT proof obligations
//! over `Prim.Native.Nat` (unbounded natural arithmetic) and fail closed via `antt check`.
//!
//! Scope (honest boundary):
//! - Models `u8`, `u64`, and `bool` expressions with unbounded `ℕ` arithmetic
//!   (64-bit overflow and division-by-zero traps are not modeled; `as u8` models `% 256`).
//! - Proves `ensures` for pure total functions (no `while`, mutation, `PageBuf`, `i64`, or recursion).
//! - Proves `requires` at every call site whose arguments and active branch guards are pure.
//! - Rejects compilation whenever AnTT rejects a proof obligation, emits a hole, or encounters
//!   a contract that falls outside the modeled subset.

use crate::front::{BinOp, Expr, FnDef, Program, Stmt, Ty};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct VerifiedContracts {
    pub module_source: String,
    pub obligations: usize,
    pub theorems: Vec<String>,
}

struct ScratchDir(PathBuf);

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn has_any_contract(prog: &Program) -> bool {
    prog.fns
        .iter()
        .any(|f| !f.requires.is_empty() || !f.ensures.is_empty())
}

fn is_modeled_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::U8 | Ty::U64 | Ty::Bool)
}

fn antt_ty(ty: &Ty) -> Result<&'static str, String> {
    match ty {
        Ty::U8 | Ty::U64 => Ok("ℕ"),
        Ty::Bool => Ok("Bool"),
        other => Err(format!("unsupported contract type {other:?} (only u8, u64, bool)")),
    }
}

fn fn_sym(name: &str) -> String {
    format!("rt_fn_{name}")
}

fn antt_binop(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::Add => Some("+"),
        BinOp::Sub => Some("-"),
        BinOp::Mul => Some("*"),
        BinOp::Div => Some("/"),
        BinOp::Rem => Some("%"),
        _ => None,
    }
}

fn expr_val_ty(
    e: &Expr,
    env: &BTreeMap<String, (String, Ty)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
) -> Result<Ty, String> {
    match e {
        Expr::Int(n) => {
            if *n < 0 {
                return Err(format!("negative integer {n} is outside Nat contract model"));
            }
            Ok(Ty::U64)
        }
        Expr::Bool(_) => Ok(Ty::Bool),
        Expr::Str(_) => Err("string literal is outside Nat contract model".to_string()),
        Expr::Var(name) => env
            .get(name)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| format!("variable '{name}' is unavailable in pure contract context")),
        Expr::Binary { op, lhs, rhs } => {
            let lt = expr_val_ty(lhs, env, fn_sigs)?;
            let rt = expr_val_ty(rhs, env, fn_sigs)?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    if matches!(lt, Ty::U8 | Ty::U64) && matches!(rt, Ty::U8 | Ty::U64) {
                        Ok(Ty::U64)
                    } else {
                        Err(format!("arithmetic {op:?} requires unsigned int operands in contract"))
                    }
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if !is_modeled_ty(&lt) || !is_modeled_ty(&rt) {
                        return Err(format!("comparison {op:?} uses unsupported type"));
                    }
                    Ok(Ty::Bool)
                }
            }
        }
        Expr::Cast { expr, ty } => {
            let src = expr_val_ty(expr, env, fn_sigs)?;
            if !matches!(src, Ty::U8 | Ty::U64 | Ty::Bool) || !matches!(ty, Ty::U8 | Ty::U64) {
                return Err(format!("unsupported cast {src:?} as {ty:?} in contract"));
            }
            Ok(ty.clone())
        }
        Expr::Call { name, .. } => {
            let f = fn_sigs
                .get(name)
                .ok_or_else(|| format!("unknown function '{name}' in contract"))?;
            if !is_modeled_ty(&f.ret_ty) {
                return Err(format!("call to '{name}' returns unsupported type {:?}", f.ret_ty));
            }
            Ok(f.ret_ty.clone())
        }
    }
}

fn translate_val(
    e: &Expr,
    env: &BTreeMap<String, (String, Ty)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled_fns: &BTreeSet<String>,
) -> Result<String, String> {
    match e {
        Expr::Int(n) => {
            if *n < 0 {
                return Err(format!("negative integer {n} is outside Nat contract model"));
            }
            Ok(n.to_string())
        }
        Expr::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
        Expr::Str(_) => Err("string literal is outside Nat contract model".to_string()),
        Expr::Var(name) => env
            .get(name)
            .map(|(v, _)| v.clone())
            .ok_or_else(|| format!("variable '{name}' is unavailable in pure contract context")),
        Expr::Binary { op, lhs, rhs } => {
            let l = translate_val(lhs, env, fn_sigs, modeled_fns)?;
            let r = translate_val(rhs, env, fn_sigs, modeled_fns)?;
            if let Some(sym) = antt_binop(*op) {
                return Ok(format!("({l} {sym} {r})"));
            }
            let lt = expr_val_ty(lhs, env, fn_sigs)?;
            match (op, lt) {
                (BinOp::Lt, _) => Ok(format!("(ltb {l} {r})")),
                (BinOp::Le, _) => Ok(format!("(leb {l} {r})")),
                (BinOp::Gt, _) => Ok(format!("(ltb {r} {l})")),
                (BinOp::Ge, _) => Ok(format!("(leb {r} {l})")),
                (BinOp::Eq, Ty::U8 | Ty::U64) => Ok(format!("(eqb {l} {r})")),
                (BinOp::Ne, Ty::U8 | Ty::U64) => Ok(format!("(not (eqb {l} {r}))")),
                _ => Err(format!("unsupported boolean binary op {op:?} in contract value")),
            }
        }
        Expr::Cast { expr, ty } => {
            let inner = translate_val(expr, env, fn_sigs, modeled_fns)?;
            let src = expr_val_ty(expr, env, fn_sigs)?;
            match (src.clone(), ty) {
                (Ty::U8 | Ty::U64, Ty::U8) => Ok(format!("({inner} % 256)")),
                (Ty::U8 | Ty::U64, Ty::U64) => Ok(inner),
                (Ty::Bool, Ty::U8 | Ty::U64) => Ok(format!("(cond {inner} 1 0)")),
                _ => Err(format!("unsupported cast {src:?} as {ty:?} in contract")),
            }
        }
        Expr::Call { name, args } => {
            if !modeled_fns.contains(name) {
                return Err(format!("function '{name}' is not modeled as a pure AnTT definition"));
            }
            let mut out = fn_sym(name);
            for a in args {
                let va = translate_val(a, env, fn_sigs, modeled_fns)?;
                out.push(' ');
                out.push_str(&va);
            }
            Ok(format!("({out})"))
        }
    }
}

fn translate_prop(
    e: &Expr,
    negated: bool,
    env: &BTreeMap<String, (String, Ty)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled_fns: &BTreeSet<String>,
) -> Result<String, String> {
    match e {
        Expr::Bool(b) => Ok(if *b ^ negated {
            "(true ≡ true)".to_string()
        } else {
            "(false ≡ true)".to_string()
        }),
        Expr::Binary { op, lhs, rhs } => {
            let l = translate_val(lhs, env, fn_sigs, modeled_fns)?;
            let r = translate_val(rhs, env, fn_sigs, modeled_fns)?;
            let eff = match (op, negated) {
                (BinOp::Eq, false) | (BinOp::Ne, true) => "≡",
                (BinOp::Ne, false) | (BinOp::Eq, true) => "≢",
                (BinOp::Lt, false) | (BinOp::Ge, true) => "<",
                (BinOp::Le, false) | (BinOp::Gt, true) => "≤",
                (BinOp::Gt, false) | (BinOp::Le, true) => return Ok(format!("({r} < {l})")),
                (BinOp::Ge, false) | (BinOp::Lt, true) => return Ok(format!("({r} ≤ {l})")),
                _ => return Err(format!("expected boolean proposition, found {op:?}")),
            };
            Ok(format!("({l} {eff} {r})"))
        }
        other => {
            let v = translate_val(other, env, fn_sigs, modeled_fns)?;
            let target = if negated { "false" } else { "true" };
            Ok(format!("({v} ≡ {target})"))
        }
    }
}

fn ensure_modeled(
    name: &str,
    fn_sigs: &BTreeMap<String, &FnDef>,
    visiting: &mut BTreeSet<String>,
    modeled: &mut BTreeSet<String>,
    defs: &mut Vec<String>,
    next_id: &mut usize,
) -> Result<(), String> {
    if modeled.contains(name) {
        return Ok(());
    }
    if !visiting.insert(name.to_string()) {
        return Err(format!("cannot verify ensures involving recursive fn '{name}'"));
    }
    let f = fn_sigs
        .get(name)
        .copied()
        .ok_or_else(|| format!("unknown fn '{name}' referenced by ensured contract"))?;
    if !is_modeled_ty(&f.ret_ty) || f.params.iter().any(|p| !is_modeled_ty(&p.ty)) {
        return Err(format!(
            "cannot verify ensures on fn '{name}': only u8, u64, bool signatures are modeled"
        ));
    }

    // First model callees in topological order.
    let mut called = BTreeSet::new();
    collect_calls_in_stmts(&f.body, &mut called);
    for c in called {
        ensure_modeled(&c, fn_sigs, visiting, modeled, defs, next_id)?;
    }

    let mut env = BTreeMap::new();
    let mut sig_parts = Vec::new();
    let mut param_names = Vec::new();
    for p in &f.params {
        let pv = format!("p_{}", p.name);
        sig_parts.push(antt_ty(&p.ty)?);
        param_names.push(pv.clone());
        env.insert(p.name.clone(), (pv, p.ty.clone()));
    }
    sig_parts.push(antt_ty(&f.ret_ty)?);

    let body = translate_pure_block(&f.body, &env, fn_sigs, modeled, next_id)
        .map_err(|e| format!("cannot verify ensures on fn '{name}': {e}"))?;

    let sym = fn_sym(name);
    let lhs = if param_names.is_empty() {
        sym.clone()
    } else {
        format!("{sym} {}", param_names.join(" "))
    };
    defs.push(format!(
        "abbrev pub {sym} : {}\n{lhs} = {body}\n",
        sig_parts.join(" → ")
    ));
    visiting.remove(name);
    modeled.insert(name.to_string());
    Ok(())
}

fn translate_pure_block(
    stmts: &[Stmt],
    env: &BTreeMap<String, (String, Ty)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    next_id: &mut usize,
) -> Result<String, String> {
    let Some((first, rest)) = stmts.split_first() else {
        return Err("missing return value in pure function body".to_string());
    };
    match first {
        Stmt::Let {
            name,
            mutable: false,
            ty,
            init,
        } => {
            let init_ty = match ty {
                Some(t) => {
                    if !is_modeled_ty(t) {
                        return Err(format!("unsupported let binding type {t:?}"));
                    }
                    t.clone()
                }
                None => expr_val_ty(init, env, fn_sigs)?,
            };
            let iv = translate_val(init, env, fn_sigs, modeled)?;
            let id = *next_id;
            *next_id += 1;
            let antt_name = format!("v_{id}_{name}");
            let mut next_env = env.clone();
            next_env.insert(name.clone(), (antt_name.clone(), init_ty));
            let tail = translate_pure_block(rest, &next_env, fn_sigs, modeled, next_id)?;
            Ok(format!("let {antt_name} = {iv} in {tail}"))
        }
        Stmt::Return(Some(e)) => translate_val(e, env, fn_sigs, modeled),
        Stmt::If {
            cond,
            then_body,
            else_body,
        } => {
            let c = translate_val(cond, env, fn_sigs, modeled)?;
            let t_stmts: Vec<Stmt> = then_body.iter().chain(rest).cloned().collect();
            let e_stmts: Vec<Stmt> = else_body.iter().chain(rest).cloned().collect();
            let t = translate_pure_block(&t_stmts, env, fn_sigs, modeled, next_id)?;
            let e = translate_pure_block(&e_stmts, env, fn_sigs, modeled, next_id)?;
            Ok(format!("(cond {c} ({t}) ({e}))"))
        }
        Stmt::While { .. } => Err("while loop requires loop invariant (not yet modeled)".to_string()),
        Stmt::Assign { .. } | Stmt::Let { mutable: true, .. } => {
            Err("mutable variable assignment is not yet modeled".to_string())
        }
        Stmt::Expr(_) | Stmt::Return(None) => {
            Err("statement without pure value is not yet modeled".to_string())
        }
    }
}

fn collect_calls_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Call { name, args } => {
            out.insert(name.clone());
            for a in args {
                collect_calls_in_expr(a, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_calls_in_expr(lhs, out);
            collect_calls_in_expr(rhs, out);
        }
        Expr::Cast { expr, .. } => collect_calls_in_expr(expr, out),
        _ => {}
    }
}

fn collect_calls_in_stmts(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => collect_calls_in_expr(init, out),
            Stmt::Assign { val, .. } => collect_calls_in_expr(val, out),
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_calls_in_expr(cond, out);
                collect_calls_in_stmts(then_body, out);
                collect_calls_in_stmts(else_body, out);
            }
            Stmt::While { cond, body } => {
                collect_calls_in_expr(cond, out);
                collect_calls_in_stmts(body, out);
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => collect_calls_in_expr(e, out),
            Stmt::Return(None) => {}
        }
    }
}

fn emit_call_obligations_in_expr(
    caller: &FnDef,
    e: &Expr,
    ctx_params: &[(String, &'static str)],
    env: &BTreeMap<String, (String, Ty)>,
    assums: &[String],
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    call_idx: &mut usize,
    theorems: &mut Vec<String>,
    names: &mut Vec<String>,
) -> Result<(), String> {
    match e {
        Expr::Binary { lhs, rhs, .. } => {
            emit_call_obligations_in_expr(
                caller, lhs, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
            )?;
            emit_call_obligations_in_expr(
                caller, rhs, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
            )?;
        }
        Expr::Cast { expr, .. } => {
            emit_call_obligations_in_expr(
                caller, expr, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
            )?;
        }
        Expr::Call { name, args } => {
            for a in args {
                emit_call_obligations_in_expr(
                    caller, a, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
            }
            if let Some(callee) = fn_sigs.get(name)
                && !callee.requires.is_empty()
            {
                let mut callee_env = BTreeMap::new();
                for (p, a) in callee.params.iter().zip(args) {
                    if !is_modeled_ty(&p.ty) {
                        return Err(format!(
                            "cannot verify call '{}' in fn '{}': parameter '{}' has unsupported type {:?}",
                            callee.name, caller.name, p.name, p.ty
                        ));
                    }
                    let av = translate_val(a, env, fn_sigs, modeled).map_err(|e| {
                        format!(
                            "cannot verify requires of '{}' called from '{}': {e}",
                            callee.name, caller.name
                        )
                    })?;
                    callee_env.insert(p.name.clone(), (av, p.ty.clone()));
                }
                let idx = *call_idx;
                *call_idx += 1;
                for (r, req) in callee.requires.iter().enumerate() {
                    let goal = translate_prop(req, false, &callee_env, fn_sigs, modeled).map_err(|e| {
                        format!(
                            "cannot verify requires #{r} of '{}' called from '{}': {e}",
                            callee.name, caller.name
                        )
                    })?;
                    let thm = format!("call_{}_{idx}_req_{r}", caller.name);
                    theorems.push(format_theorem(&thm, ctx_params, assums, &goal));
                    names.push(thm);
                }
            }
        }
        _ => {}
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_call_obligations_in_stmts(
    caller: &FnDef,
    stmts: &[Stmt],
    ctx_params: &mut Vec<(String, &'static str)>,
    env: &mut BTreeMap<String, (String, Ty)>,
    assums: &mut Vec<String>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    call_idx: &mut usize,
    theorems: &mut Vec<String>,
    names: &mut Vec<String>,
) -> Result<(), String> {
    for s in stmts {
        match s {
            Stmt::Let {
                name,
                mutable,
                ty,
                init,
            } => {
                emit_call_obligations_in_expr(
                    caller, init, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
                if !mutable
                    && let Ok(val) = translate_val(init, env, fn_sigs, modeled)
                    && let Ok(val_ty) = ty
                        .clone()
                        .map_or_else(|| expr_val_ty(init, env, fn_sigs), Ok)
                    && is_modeled_ty(&val_ty)
                {
                    env.insert(name.clone(), (val, val_ty));
                } else {
                    env.remove(name);
                }
            }
            Stmt::Assign { name, val } => {
                emit_call_obligations_in_expr(
                    caller, val, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
                env.remove(name);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                emit_call_obligations_in_expr(
                    caller, cond, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
                let mut then_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, false, env, fn_sigs, modeled) {
                    then_assums.push(p);
                }
                let mut then_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller,
                    then_body,
                    ctx_params,
                    &mut then_env,
                    &mut then_assums,
                    fn_sigs,
                    modeled,
                    call_idx,
                    theorems,
                    names,
                )?;
                let mut else_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, true, env, fn_sigs, modeled) {
                    else_assums.push(p);
                }
                let mut else_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller,
                    else_body,
                    ctx_params,
                    &mut else_env,
                    &mut else_assums,
                    fn_sigs,
                    modeled,
                    call_idx,
                    theorems,
                    names,
                )?;
                // Variables mutated in either branch are no longer guaranteed unchanged.
                env.retain(|k, v| then_env.get(k) == Some(v) && else_env.get(k) == Some(v));
            }
            Stmt::While { cond, body } => {
                // Inside a loop body, any variable reassigned anywhere in the body loses its entry value.
                let mut mutated = BTreeSet::new();
                collect_assigned(body, &mut mutated);
                for m in mutated {
                    env.remove(&m);
                }
                emit_call_obligations_in_expr(
                    caller, cond, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
                let mut body_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, false, env, fn_sigs, modeled) {
                    body_assums.push(p);
                }
                let mut body_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller,
                    body,
                    ctx_params,
                    &mut body_env,
                    &mut body_assums,
                    fn_sigs,
                    modeled,
                    call_idx,
                    theorems,
                    names,
                )?;
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                emit_call_obligations_in_expr(
                    caller, e, ctx_params, env, assums, fn_sigs, modeled, call_idx, theorems, names,
                )?;
            }
            Stmt::Return(None) => {}
        }
    }
    Ok(())
}

fn collect_assigned(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Assign { name, .. } => {
                out.insert(name.clone());
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned(then_body, out);
                collect_assigned(else_body, out);
            }
            Stmt::While { body, .. } => collect_assigned(body, out),
            _ => {}
        }
    }
}

fn format_theorem(
    name: &str,
    params: &[(String, &'static str)],
    assums: &[String],
    goal: &str,
) -> String {
    let mut ty_parts = Vec::new();
    let mut binders = Vec::new();
    for (p, ty) in params {
        ty_parts.push(format!("({p} : {ty})"));
        binders.push(p.clone());
    }
    for (i, a) in assums.iter().enumerate() {
        ty_parts.push(a.clone());
        binders.push(format!("_h{i}"));
    }
    let sig = if ty_parts.is_empty() {
        goal.to_string()
    } else {
        format!("{} → {goal}", ty_parts.join(" → "))
    };
    let lhs = if binders.is_empty() {
        name.to_string()
    } else {
        format!("{name} {}", binders.join(" "))
    };
    format!("pub {name} : {sig}\n{lhs} = grind\n")
}

pub fn emit_contracts_antt(prog: &Program) -> Result<VerifiedContracts, String> {
    let fn_sigs: BTreeMap<String, &FnDef> = prog.fns.iter().map(|f| (f.name.clone(), f)).collect();
    let mut modeled = BTreeSet::new();
    let mut visiting = BTreeSet::new();
    let mut defs = Vec::new();
    let mut theorems = Vec::new();
    let mut names = Vec::new();
    let mut next_id = 0usize;

    let mut ordered: Vec<&FnDef> = prog.fns.iter().collect();
    ordered.sort_by(|a, b| a.name.cmp(&b.name));

    for f in &ordered {
        if !f.ensures.is_empty() {
            ensure_modeled(
                &f.name,
                &fn_sigs,
                &mut visiting,
                &mut modeled,
                &mut defs,
                &mut next_id,
            )?;
            let mut env = BTreeMap::new();
            let mut params = Vec::new();
            for p in &f.params {
                let pv = format!("p_{}", p.name);
                params.push((pv.clone(), antt_ty(&p.ty)?));
                env.insert(p.name.clone(), (pv, p.ty.clone()));
            }
            let mut assums = Vec::new();
            for req in &f.requires {
                assums.push(translate_prop(req, false, &env, &fn_sigs, &modeled)?);
            }
            let call_args: Vec<String> = params.iter().map(|(p, _)| p.clone()).collect();
            let res_expr = if call_args.is_empty() {
                fn_sym(&f.name)
            } else {
                format!("({} {})", fn_sym(&f.name), call_args.join(" "))
            };
            env.insert("result".to_string(), (res_expr, f.ret_ty.clone()));
            for (i, ens) in f.ensures.iter().enumerate() {
                let goal = translate_prop(ens, false, &env, &fn_sigs, &modeled)?;
                let thm = format!("{}_ensures_{i}", fn_sym(&f.name));
                theorems.push(format_theorem(&thm, &params, &assums, &goal));
                names.push(thm);
            }
        }
    }

    for f in &ordered {
        let mut ctx_params = Vec::new();
        let mut env = BTreeMap::new();
        for p in &f.params {
            if is_modeled_ty(&p.ty) {
                let pv = format!("p_{}", p.name);
                ctx_params.push((pv.clone(), antt_ty(&p.ty)?));
                env.insert(p.name.clone(), (pv, p.ty.clone()));
            }
        }
        let mut assums = Vec::new();
        for req in &f.requires {
            if let Ok(p) = translate_prop(req, false, &env, &fn_sigs, &modeled) {
                assums.push(p);
            }
        }
        let mut call_idx = 0usize;
        emit_call_obligations_in_stmts(
            f,
            &f.body,
            &mut ctx_params,
            &mut env,
            &mut assums,
            &fn_sigs,
            &modeled,
            &mut call_idx,
            &mut theorems,
            &mut names,
        )?;
    }

    let mut out = String::new();
    out.push_str("-- Generated by rattle-lite contract verifier (Apache-2.0)\n");
    out.push_str("-- Model: unbounded Prim.Native.Nat (overflow and div-by-zero traps excluded; `as u8` = `% 256`).\n");
    out.push_str("from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌*◌, ◌/◌, ◌%◌, ◌≤◌, ◌<◌\n");
    out.push_str("from native.Bool use leb, ltb, eqb\n");
    out.push_str("from std.Bool use Bool, cond, false, not, true\n");
    out.push_str("from std.Logic use ◌≢◌\n");
    out.push_str("from std.Path use ◌≡◌\n\n");
    for d in defs {
        out.push_str(&d);
        out.push('\n');
    }
    for t in &theorems {
        out.push_str(t);
        out.push('\n');
    }

    Ok(VerifiedContracts {
        module_source: out,
        obligations: names.len(),
        theorems: names,
    })
}

fn find_antt_and_rattle() -> Result<(PathBuf, PathBuf), String> {
    let antt = if let Some(val) = std::env::var_os("ANTT_BIN") {
        let p = PathBuf::from(val);
        if !p.is_file() {
            return Err(format!("ANTT_BIN does not exist: {}", p.display()));
        }
        p
    } else {
        let exe_candidate = std::env::current_exe().ok().and_then(|exe| {
            // <workspace>/rattle-lite/crates/rmac/target/release/rmac -> <workspace>/rattle/antt/target/release/antt
            let mut p = exe;
            for _ in 0..6 {
                p = p.parent()?.to_path_buf();
            }
            let c = p.join("rattle/antt/target/release/antt");
            c.is_file().then_some(c)
        });
        let cwd_candidate = Path::new("../rattle/antt/target/release/antt");
        let manifest_candidate = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../rattle/antt/target/release/antt");
        exe_candidate
            .or_else(|| cwd_candidate.is_file().then(|| cwd_candidate.to_path_buf()))
            .or_else(|| manifest_candidate.is_file().then_some(manifest_candidate))
            .ok_or("contract verification requires ANTT_BIN or sibling ../rattle/antt/target/release/antt")?
    };
    let antt = fs::canonicalize(&antt).map_err(|e| format!("failed resolving antt path: {e}"))?;
    // <rattle>/antt/target/release/antt -> <rattle>
    let rattle = antt
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .and_then(Path::parent)
        .ok_or("cannot locate sibling rattle checkout from antt binary path")?
        .to_path_buf();
    if !rattle.join("antt/lib").is_dir() || !rattle.join("antt/lib/native").is_dir() {
        return Err(format!(
            "cannot locate antt libraries under {}",
            rattle.join("antt/lib").display()
        ));
    }
    Ok((antt, rattle))
}

/// Emit and kernel-check all `.rt` contracts via AnTT. Returns `Ok(None)` if the program has no contracts.
pub fn verify_contracts(prog: &Program) -> Result<Option<VerifiedContracts>, String> {
    if !has_any_contract(prog) {
        return Ok(None);
    }
    let emitted = emit_contracts_antt(prog)?;
    if emitted.obligations == 0 {
        return Ok(Some(emitted));
    }
    let (antt, rattle) = find_antt_and_rattle()?;
    let tmp = std::env::temp_dir().join(format!(
        "rmac-contracts-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos()
    ));
    let proj = tmp.join("proj");
    let specs = proj.join("specs");
    fs::create_dir_all(&specs).map_err(|e| format!("failed creating contract temp dir: {e}"))?;
    let _guard = ScratchDir(tmp.clone());

    #[cfg(unix)]
    std::os::unix::fs::symlink(&rattle, tmp.join("rattle"))
        .map_err(|e| format!("failed symlinking rattle libraries: {e}"))?;

    fs::write(
        proj.join("antt-project.json"),
        "{\n  \"name\": \"RtContracts\",\n  \"src\": \"specs\",\n  \"mounts\": {\n    \"native\": \"../rattle/antt/lib/native\",\n    \"std\": \"../rattle/antt/lib\"\n  },\n  \"native-extensions\": [\"nat\"]\n}\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(specs.join("Lib.antt"), "pub mod Contracts\n").map_err(|e| e.to_string())?;
    let file = specs.join("Contracts.antt");
    fs::write(&file, &emitted.module_source).map_err(|e| e.to_string())?;

    let output = Command::new(&antt)
        .args(["check", "--no-cache", "-j", "1"])
        .arg(&file)
        .output()
        .map_err(|e| format!("failed invoking {}: {e}", antt.display()))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}\n{stderr}");
    if !output.status.success() || !combined.contains("0 rejected, 0 with holes") {
        let mut msg = String::from("contract verification failed (AnTT rejected):\n");
        if !stdout.trim().is_empty() {
            msg.push_str(stdout.trim());
            msg.push('\n');
        }
        if !stderr.trim().is_empty() {
            msg.push_str(stderr.trim());
        }
        return Err(msg);
    }
    Ok(Some(emitted))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::front::parse_program;

    #[test]
    fn proves_valid_pure_ensures_and_call_sites() {
        let src = r#"
fn safe_sub(a: u64, b: u64) -> u64
    requires { b <= a }
    ensures { result <= a }
{
    return a - b;
}
fn main() -> u8 {
    let x: u64 = safe_sub(10, 3);
    return x as u8;
}
"#;
        let prog = parse_program(src).unwrap();
        let res = verify_contracts(&prog).unwrap().unwrap();
        assert_eq!(res.obligations, 2);
    }

    #[test]
    fn rejects_false_ensures_postcondition() {
        let src = r#"
fn lying_value() -> u64
    requires { 1 > 0 }
    ensures { result == 999 }
{
    return 7;
}
fn main() -> u8 {
    return lying_value() as u8;
}
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("false ensures must fail");
        assert!(err.contains("contract verification failed"), "{err}");
        assert!(err.contains("rt_fn_lying_value_ensures_0"), "{err}");
    }

    #[test]
    fn rejects_violated_requires_call_site() {
        let src = r#"
fn bounded(n: u64) -> u64
    requires { n <= 20 }
{
    return n;
}
fn main() -> u8 {
    return bounded(25) as u8;
}
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("bad call precondition must fail");
        assert!(err.contains("contract verification failed"), "{err}");
        assert!(err.contains("call_main_0_req_0"), "{err}");
    }

    #[test]
    fn fails_closed_on_unmodeled_loop_ensures() {
        let src = r#"
fn sum_to(n: u64) -> u64
    ensures { result >= n }
{
    let mut i: u64 = 0;
    let mut s: u64 = 0;
    while i < n {
        s = s + i;
        i = i + 1;
    }
    return s;
}
fn main() -> u8 {
    return sum_to(4) as u8;
}
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("loop ensures must fail closed");
        assert!(
            err.contains("cannot verify ensures on fn 'sum_to'")
                && (err.contains("loop invariant") || err.contains("mutable variable")),
            "{err}"
        );
    }
}
