// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Translate `.rt` `requires`/`ensures` contracts into real AnTT proof obligations
//! over `Prim.Native.Nat` (unbounded natural arithmetic until Stage 2 modular width)
//! and fail closed using `antt report --no-cache` with a strict zero-dependency JSON parser.

use crate::front::{BinOp, Expr, FnDef, Program, Stmt, Ty};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug)]
pub enum ContractOutcome {
    /// Program contains no `requires` or `ensures` clauses; AnTT was not launched.
    NoClauses,
    /// Program contains contract clauses (e.g. uncalled `requires`-only helper) but zero reachable obligations.
    ZeroObligations,
    /// Real AnTT obligations were emitted and strictly verified.
    Checked(VerifiedContracts),
}

#[derive(Debug)]
pub struct VerifiedContracts {
    pub module_source: String,
    pub obligations: usize,
    pub theorems: Vec<String>,
    pub expected_decls: Vec<String>,
}

/// Tracks which AnTT symbols are actually emitted so generated modules have zero unused imports.
#[derive(Default)]
struct Imports {
    nat: BTreeSet<&'static str>,
    native_bool: BTreeSet<&'static str>,
    std_bool: BTreeSet<&'static str>,
    std_logic: BTreeSet<&'static str>,
    std_path: BTreeSet<&'static str>,
}

impl Imports {
    fn nat(&mut self, s: &'static str) -> &'static str {
        self.nat.insert(s);
        s
    }
    fn nb(&mut self, s: &'static str) -> &'static str {
        self.native_bool.insert(s);
        s
    }
    fn sb(&mut self, s: &'static str) -> &'static str {
        self.std_bool.insert(s);
        s
    }
    fn sl(&mut self, s: &'static str) -> &'static str {
        self.std_logic.insert(s);
        s
    }
    fn sp(&mut self, s: &'static str) -> &'static str {
        self.std_path.insert(s);
        s
    }
    fn render(&self) -> String {
        let mut out = String::new();
        for (module, set) in [
            ("Prim.Native.Nat", &self.nat),
            ("native.Bool", &self.native_bool),
            ("std.Bool", &self.std_bool),
            ("std.Logic", &self.std_logic),
            ("std.Path", &self.std_path),
        ] {
            if !set.is_empty() {
                let items: Vec<&str> = set.iter().copied().collect();
                out.push_str(&format!("from {module} use {}\n", items.join(", ")));
            }
        }
        out
    }
    fn from_emitted(body: &str) -> Self {
        let mut imp = Self::default();
        let has_word = |tok: &str| {
            let mut rest = body;
            while let Some(idx) = rest.find(tok) {
                let before = rest[..idx].chars().next_back();
                let after = rest[idx + tok.len()..].chars().next();
                let is_id = |c: char| c.is_alphanumeric() || c == '_';
                if !before.is_some_and(is_id) && !after.is_some_and(is_id) {
                    return true;
                }
                rest = &rest[idx + tok.len()..];
            }
            false
        };
        for sym in ["ℕ", "◌+◌", "◌-◌", "◌*◌", "◌/◌", "◌%◌", "◌≤◌", "◌<◌"] {
            let needle = match sym {
                "◌+◌" => " + ",
                "◌-◌" => " - ",
                "◌*◌" => " * ",
                "◌/◌" => " / ",
                "◌%◌" => " % ",
                "◌≤◌" => " ≤ ",
                "◌<◌" => " < ",
                other => other,
            };
            if body.contains(needle) {
                imp.nat.insert(sym);
            }
        }
        for sym in ["leb", "ltb", "eqb"] {
            if has_word(sym) {
                imp.native_bool.insert(sym);
            }
        }
        for sym in ["Bool", "cond", "false", "not", "true"] {
            if has_word(sym) {
                imp.std_bool.insert(sym);
            }
        }
        if body.contains("≢") {
            imp.std_logic.insert("◌≢◌");
        }
        if body.contains("≡") {
            imp.std_path.insert("◌≡◌");
        }
        imp
    }
}

const U64_MOD_STR: &str = "18446744073709551616";
const U8_MOD_STR: &str = "256";

fn range_bound(var: &str, ty: &Ty) -> Option<String> {
    match ty {
        Ty::U64 => Some(format!("({var} < {U64_MOD_STR})")),
        Ty::U8 => Some(format!("({var} < {U8_MOD_STR})")),
        _ => None,
    }
}

fn fixed_width_helpers(body: &str) -> (Vec<String>, Vec<String>) {
    let mut defs = Vec::new();
    let mut names = Vec::new();
    let need_u64 = body.contains("u64_add") || body.contains("u64_sub") || body.contains("u64_mul");
    if need_u64 {
        defs.push(format!("abbrev pub U64_MOD : ℕ\nU64_MOD = {U64_MOD_STR}\n"));
        names.push("U64_MOD".to_string());
    }
    if body.contains("u64_add") {
        defs.push("abbrev pub u64_add : ℕ → ℕ → ℕ\nu64_add a b = (a + b) % U64_MOD\n".to_string());
        names.push("u64_add".to_string());
    }
    if body.contains("u64_sub") {
        defs.push("abbrev pub u64_sub : ℕ → ℕ → ℕ\nu64_sub a b = (a + (U64_MOD - (b % U64_MOD))) % U64_MOD\n".to_string());
        names.push("u64_sub".to_string());
    }
    if body.contains("u64_mul") {
        defs.push("abbrev pub u64_mul : ℕ → ℕ → ℕ\nu64_mul a b = (a * b) % U64_MOD\n".to_string());
        names.push("u64_mul".to_string());
    }
    if body.contains("u8_add") {
        defs.push("abbrev pub u8_add : ℕ → ℕ → ℕ\nu8_add a b = (a + b) % 256\n".to_string());
        names.push("u8_add".to_string());
    }
    if body.contains("u8_sub") {
        defs.push("abbrev pub u8_sub : ℕ → ℕ → ℕ\nu8_sub a b = (a + (256 - (b % 256))) % 256\n".to_string());
        names.push("u8_sub".to_string());
    }
    if body.contains("u8_mul") {
        defs.push("abbrev pub u8_mul : ℕ → ℕ → ℕ\nu8_mul a b = (a * b) % 256\n".to_string());
        names.push("u8_mul".to_string());
    }
    (defs, names)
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

fn antt_ty(ty: &Ty, imp: &mut Imports) -> Result<&'static str, String> {
    match ty {
        Ty::U8 | Ty::U64 => Ok(imp.nat("ℕ")),
        Ty::Bool => Ok(imp.sb("Bool")),
        other => Err(format!("unsupported contract type {other:?} (only u8, u64, bool)")),
    }
}

fn fn_sym(name: &str) -> String {
    format!("rt_fn_{name}")
}

fn antt_binop(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::Add => Some("◌+◌"),
        BinOp::Sub => Some("◌-◌"),
        BinOp::Mul => Some("◌*◌"),
        BinOp::Div => Some("◌/◌"),
        BinOp::Rem => Some("◌%◌"),
        _ => None,
    }
}

fn binop_sym(op: BinOp) -> Option<&'static str> {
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
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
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
            .map(|(_, ty, _)| ty.clone())
            .ok_or_else(|| format!("variable '{name}' is unavailable in pure contract context")),
        Expr::Binary { op, lhs, rhs } => {
            let lt = expr_val_ty(lhs, env, fn_sigs)?;
            let rt = expr_val_ty(rhs, env, fn_sigs)?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    if lt == Ty::U64 && rt == Ty::U64 {
                        Ok(Ty::U64)
                    } else if lt == Ty::U8 && rt == Ty::U8 {
                        Ok(Ty::U8)
                    } else {
                        Err(format!(
                            "mixed-width or unsupported arithmetic {op:?} on {lt:?} and {rt:?} in contract"
                        ))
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

/// Collects the set of source-level variable names referenced by a translated expression.
fn expr_deps(e: &Expr, env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>, out: &mut BTreeSet<String>) {
    match e {
        Expr::Var(name) => {
            out.insert(name.clone());
            if let Some((_, _, deps)) = env.get(name) {
                out.extend(deps.iter().cloned());
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_deps(lhs, env, out);
            expr_deps(rhs, env, out);
        }
        Expr::Cast { expr, .. } => expr_deps(expr, env, out),
        Expr::Call { args, .. } => {
            for a in args {
                expr_deps(a, env, out);
            }
        }
        Expr::Int(_) | Expr::Bool(_) | Expr::Str(_) => {}
    }
}

fn translate_val(
    e: &Expr,
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled_fns: &BTreeSet<String>,
    imp: &mut Imports,
) -> Result<String, String> {
    match e {
        Expr::Int(n) => {
            if *n < 0 {
                return Err(format!("negative integer {n} is outside Nat contract model"));
            }
            imp.nat("ℕ");
            Ok(n.to_string())
        }
        Expr::Bool(b) => Ok(imp.sb(if *b { "true" } else { "false" }).to_string()),
        Expr::Str(_) => Err("string literal is outside Nat contract model".to_string()),
        Expr::Var(name) => env
            .get(name)
            .map(|(v, _, _)| v.clone())
            .ok_or_else(|| format!("variable '{name}' is unavailable in pure contract context")),
        Expr::Binary { op, lhs, rhs } => {
            let lt = expr_val_ty(lhs, env, fn_sigs)?;
            let rt = expr_val_ty(rhs, env, fn_sigs)?;
            let l = translate_val(lhs, env, fn_sigs, modeled_fns, imp)?;
            let r = translate_val(rhs, env, fn_sigs, modeled_fns, imp)?;
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                let width = match (&lt, &rt) {
                    (Ty::U64, Ty::U64) => "u64",
                    (Ty::U8, Ty::U8) => "u8",
                    _ => {
                        return Err(format!(
                            "mixed-width arithmetic {op:?} on {lt:?} and {rt:?} is unsupported in contract"
                        ));
                    }
                };
                let helper = match op {
                    BinOp::Add => format!("{width}_add"),
                    BinOp::Sub => format!("{width}_sub"),
                    BinOp::Mul => format!("{width}_mul"),
                    _ => unreachable!(),
                };
                return Ok(format!("({helper} {l} {r})"));
            }
            if matches!(op, BinOp::Div | BinOp::Rem) {
                if !((lt == Ty::U64 && rt == Ty::U64) || (lt == Ty::U8 && rt == Ty::U8)) {
                    return Err(format!(
                        "mixed-width {op:?} on {lt:?} and {rt:?} is unsupported in contract"
                    ));
                }
                // Nonzero divisor obligation is enforced separately; reject unguarded div/rem literals.
                let (name, sym) = (antt_binop(*op).unwrap(), binop_sym(*op).unwrap());
                imp.nat(name);
                return Ok(format!("({l} {sym} {r})"));
            }
            match (op, lt) {
                (BinOp::Lt, _) => Ok(format!("({} {l} {r})", imp.nb("ltb"))),
                (BinOp::Le, _) => Ok(format!("({} {l} {r})", imp.nb("leb"))),
                (BinOp::Gt, _) => Ok(format!("({} {r} {l})", imp.nb("ltb"))),
                (BinOp::Ge, _) => Ok(format!("({} {r} {l})", imp.nb("leb"))),
                (BinOp::Eq, Ty::U8 | Ty::U64) => Ok(format!("({} {l} {r})", imp.nb("eqb"))),
                (BinOp::Ne, Ty::U8 | Ty::U64) => {
                    Ok(format!("({} ({} {l} {r}))", imp.sb("not"), imp.nb("eqb")))
                }
                _ => Err(format!("unsupported boolean binary op {op:?} in contract value")),
            }
        }
        Expr::Cast { expr, ty } => {
            let inner = translate_val(expr, env, fn_sigs, modeled_fns, imp)?;
            let src = expr_val_ty(expr, env, fn_sigs)?;
            match (src.clone(), ty) {
                (Ty::U8 | Ty::U64, Ty::U8) => {
                    imp.nat("◌%◌");
                    Ok(format!("({inner} % 256)"))
                }
                (Ty::U8 | Ty::U64, Ty::U64) => Ok(inner),
                (Ty::Bool, Ty::U8 | Ty::U64) => {
                    imp.sb("cond");
                    Ok(format!("(cond {inner} 1 0)"))
                }
                _ => Err(format!("unsupported cast {src:?} as {ty:?} in contract")),
            }
        }
        Expr::Call { name, args } => {
            if !modeled_fns.contains(name) {
                return Err(format!("function '{name}' is not modeled as a pure AnTT definition"));
            }
            let callee = fn_sigs.get(name);
            let mut out = fn_sym(name);
            for (i, a) in args.iter().enumerate() {
                let raw = translate_val(a, env, fn_sigs, modeled_fns, imp)?;
                let va = if let Some(c) = callee
                    && let Some(p) = c.params.get(i)
                {
                    let src_ty = expr_val_ty(a, env, fn_sigs)?;
                    narrow_u8_if_needed(raw, &p.ty, &src_ty, imp)
                } else {
                    raw
                };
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
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled_fns: &BTreeSet<String>,
    imp: &mut Imports,
) -> Result<String, String> {
    match e {
        Expr::Bool(b) => {
            let eq = imp.sp("◌≡◌");
            let bool_ty = imp.sb("Bool");
            let lhs = imp.sb(if *b ^ negated { "true" } else { "false" });
            let rhs = imp.sb("true");
            Ok(format!("({eq} {{A = {bool_ty}}} {lhs} {rhs})"))
        }
        Expr::Binary { op, lhs, rhs } => {
            let lt = expr_val_ty(lhs, env, fn_sigs)?;
            let l = translate_val(lhs, env, fn_sigs, modeled_fns, imp)?;
            let r = translate_val(rhs, env, fn_sigs, modeled_fns, imp)?;
            let eff = match (op, negated) {
                (BinOp::Eq, false) | (BinOp::Ne, true) => {
                    let eq = imp.sp("◌≡◌");
                    let ty = antt_ty(&lt, imp)?;
                    return Ok(format!("({eq} {{A = {ty}}} {l} {r})"));
                }
                (BinOp::Ne, false) | (BinOp::Eq, true) => {
                    let neq = imp.sl("◌≢◌");
                    let ty = antt_ty(&lt, imp)?;
                    return Ok(format!("({neq} {{A = {ty}}} {l} {r})"));
                }
                (BinOp::Lt, false) | (BinOp::Ge, true) => {
                    imp.nat("◌<◌");
                    "<"
                }
                (BinOp::Le, false) | (BinOp::Gt, true) => {
                    imp.nat("◌≤◌");
                    "≤"
                }
                (BinOp::Gt, false) | (BinOp::Le, true) => {
                    imp.nat("◌<◌");
                    return Ok(format!("({r} < {l})"));
                }
                (BinOp::Ge, false) | (BinOp::Lt, true) => {
                    imp.nat("◌≤◌");
                    return Ok(format!("({r} ≤ {l})"));
                }
                _ => return Err(format!("expected boolean proposition, found {op:?}")),
            };
            Ok(format!("({l} {eff} {r})"))
        }
        other => {
            let v = translate_val(other, env, fn_sigs, modeled_fns, imp)?;
            let eq = imp.sp("◌≡◌");
            let bool_ty = imp.sb("Bool");
            let target = imp.sb(if negated { "false" } else { "true" });
            Ok(format!("({eq} {{A = {bool_ty}}} {v} {target})"))
        }
    }
}

fn ensure_modeled(
    name: &str,
    fn_sigs: &BTreeMap<String, &FnDef>,
    visiting: &mut BTreeSet<String>,
    modeled: &mut BTreeSet<String>,
    defs: &mut Vec<String>,
    expected_decls: &mut Vec<String>,
    imp: &mut Imports,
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

    let mut called = BTreeSet::new();
    collect_calls_in_stmts(&f.body, &mut called);
    for c in called {
        ensure_modeled(&c, fn_sigs, visiting, modeled, defs, expected_decls, imp, next_id)?;
    }

    let mut env = BTreeMap::new();
    let mut sig_parts = Vec::new();
    let mut param_names = Vec::new();
    for p in &f.params {
        let pv = format!("p_{}", p.name);
        sig_parts.push(antt_ty(&p.ty, imp)?);
        param_names.push(pv.clone());
        env.insert(p.name.clone(), (pv, p.ty.clone(), BTreeSet::new()));
    }
    sig_parts.push(antt_ty(&f.ret_ty, imp)?);

    let body = translate_pure_block(&f.body, &f.ret_ty, &env, fn_sigs, modeled, imp, next_id)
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
    expected_decls.push(sym);
    visiting.remove(name);
    modeled.insert(name.to_string());
    Ok(())
}

fn narrow_u8_if_needed(val: String, target: &Ty, src: &Ty, imp: &mut Imports) -> String {
    if *target == Ty::U8 && *src != Ty::U8 {
        imp.nat("◌%◌");
        format!("({val} % 256)")
    } else {
        val
    }
}

fn translate_pure_block(
    stmts: &[Stmt],
    ret_ty: &Ty,
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    imp: &mut Imports,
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
            let src_ty = expr_val_ty(init, env, fn_sigs)?;
            let init_ty = match ty {
                Some(t) => {
                    if !is_modeled_ty(t) {
                        return Err(format!("unsupported let binding type {t:?}"));
                    }
                    t.clone()
                }
                None => src_ty.clone(),
            };
            let iv = narrow_u8_if_needed(
                translate_val(init, env, fn_sigs, modeled, imp)?,
                &init_ty,
                &src_ty,
                imp,
            );
            let id = *next_id;
            *next_id += 1;
            let antt_name = format!("v_{id}_{name}");
            let mut next_env = env.clone();
            next_env.insert(name.clone(), (antt_name.clone(), init_ty, BTreeSet::new()));
            let tail = translate_pure_block(rest, ret_ty, &next_env, fn_sigs, modeled, imp, next_id)?;
            Ok(format!("let {antt_name} = {iv} in {tail}"))
        }
        Stmt::Return(Some(e)) => {
            let src_ty = expr_val_ty(e, env, fn_sigs)?;
            Ok(narrow_u8_if_needed(
                translate_val(e, env, fn_sigs, modeled, imp)?,
                ret_ty,
                &src_ty,
                imp,
            ))
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
        } => {
            let c = translate_val(cond, env, fn_sigs, modeled, imp)?;
            let t_stmts: Vec<Stmt> = then_body.iter().chain(rest).cloned().collect();
            let e_stmts: Vec<Stmt> = else_body.iter().chain(rest).cloned().collect();
            let t = translate_pure_block(&t_stmts, ret_ty, env, fn_sigs, modeled, imp, next_id)?;
            let e = translate_pure_block(&e_stmts, ret_ty, env, fn_sigs, modeled, imp, next_id)?;
            imp.sb("cond");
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

#[allow(clippy::too_many_arguments)]
fn emit_div_nonzero_in_expr(
    f: &FnDef,
    e: &Expr,
    params: &[(String, &'static str)],
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    assums: &[&str],
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    imp: &mut Imports,
    div_idx: &mut usize,
    theorems: &mut Vec<String>,
    names: &mut Vec<String>,
    expected_decls: &mut Vec<String>,
) -> Result<(), String> {
    match e {
        Expr::Binary { op, lhs, rhs } => {
            emit_div_nonzero_in_expr(
                f, lhs, params, env, assums, fn_sigs, modeled, imp, div_idx, theorems, names,
                expected_decls,
            )?;
            emit_div_nonzero_in_expr(
                f, rhs, params, env, assums, fn_sigs, modeled, imp, div_idx, theorems, names,
                expected_decls,
            )?;
            if matches!(op, BinOp::Div | BinOp::Rem) {
                let r = translate_val(rhs, env, fn_sigs, modeled, imp)?;
                let idx = *div_idx;
                *div_idx += 1;
                let neq = imp.sl("◌≢◌");
                let nat_ty = imp.nat("ℕ");
                let thm = format!("{}_div_nonzero_{idx}", fn_sym(&f.name));
                theorems.push(format_theorem(
                    &thm,
                    params,
                    assums,
                    &format!("({neq} {{A = {nat_ty}}} {r} 0)"),
                ));
                names.push(thm.clone());
                expected_decls.push(thm);
            }
        }
        Expr::Cast { expr, .. } => {
            emit_div_nonzero_in_expr(
                f, expr, params, env, assums, fn_sigs, modeled, imp, div_idx, theorems, names,
                expected_decls,
            )?;
        }
        Expr::Call { args, .. } => {
            for a in args {
                emit_div_nonzero_in_expr(
                    f, a, params, env, assums, fn_sigs, modeled, imp, div_idx, theorems, names,
                    expected_decls,
                )?;
            }
        }
        _ => {}
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_div_nonzero_in_stmts(
    f: &FnDef,
    stmts: &[Stmt],
    params: &[(String, &'static str)],
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    assums: &[&str],
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    imp: &mut Imports,
    div_idx: &mut usize,
    theorems: &mut Vec<String>,
    names: &mut Vec<String>,
    expected_decls: &mut Vec<String>,
) -> Result<(), String> {
    let mut local_env = env.clone();
    let local_assums: Vec<String> = assums.iter().map(|s| (*s).to_string()).collect();
    for s in stmts {
        match s {
            Stmt::Let {
                name,
                mutable: false,
                ty,
                init,
            } => {
                let refs: Vec<&str> = local_assums.iter().map(String::as_str).collect();
                emit_div_nonzero_in_expr(
                    f, init, params, &local_env, &refs, fn_sigs, modeled, imp, div_idx, theorems,
                    names, expected_decls,
                )?;
                let src_ty = expr_val_ty(init, &local_env, fn_sigs)?;
                let val_ty = ty.clone().unwrap_or_else(|| src_ty.clone());
                let val = narrow_u8_if_needed(
                    translate_val(init, &local_env, fn_sigs, modeled, imp)?,
                    &val_ty,
                    &src_ty,
                    imp,
                );
                let mut deps = BTreeSet::new();
                expr_deps(init, &local_env, &mut deps);
                local_env.insert(name.clone(), (val, val_ty, deps));
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let refs: Vec<&str> = local_assums.iter().map(String::as_str).collect();
                emit_div_nonzero_in_expr(
                    f, cond, params, &local_env, &refs, fn_sigs, modeled, imp, div_idx, theorems,
                    names, expected_decls,
                )?;
                let mut then_assums = local_assums.clone();
                if let Ok(p) = translate_prop(cond, false, &local_env, fn_sigs, modeled, imp) {
                    then_assums.push(p);
                }
                let then_refs: Vec<&str> = then_assums.iter().map(String::as_str).collect();
                emit_div_nonzero_in_stmts(
                    f, then_body, params, &local_env, &then_refs, fn_sigs, modeled, imp, div_idx,
                    theorems, names, expected_decls,
                )?;
                let mut else_assums = local_assums.clone();
                if let Ok(p) = translate_prop(cond, true, &local_env, fn_sigs, modeled, imp) {
                    else_assums.push(p);
                }
                let else_refs: Vec<&str> = else_assums.iter().map(String::as_str).collect();
                emit_div_nonzero_in_stmts(
                    f, else_body, params, &local_env, &else_refs, fn_sigs, modeled, imp, div_idx,
                    theorems, names, expected_decls,
                )?;
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                let refs: Vec<&str> = local_assums.iter().map(String::as_str).collect();
                emit_div_nonzero_in_expr(
                    f, e, params, &local_env, &refs, fn_sigs, modeled, imp, div_idx, theorems,
                    names, expected_decls,
                )?;
            }
            _ => {}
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

#[derive(Clone)]
struct Assum {
    prop: String,
    deps: BTreeSet<String>,
}

fn drop_stale_assums(assums: &mut Vec<Assum>, invalidated: &BTreeSet<String>) {
    if invalidated.is_empty() {
        return;
    }
    assums.retain(|a| a.deps.is_disjoint(invalidated));
}

#[allow(clippy::too_many_arguments)]
fn emit_call_obligations_in_expr(
    caller: &FnDef,
    e: &Expr,
    ctx_params: &[(String, &'static str)],
    env: &BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    assums: &[Assum],
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    imp: &mut Imports,
    call_idx: &mut usize,
    theorems: &mut Vec<String>,
    names: &mut Vec<String>,
) -> Result<(), String> {
    match e {
        Expr::Binary { lhs, rhs, .. } => {
            emit_call_obligations_in_expr(
                caller, lhs, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
            )?;
            emit_call_obligations_in_expr(
                caller, rhs, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
            )?;
        }
        Expr::Cast { expr, .. } => {
            emit_call_obligations_in_expr(
                caller, expr, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
            )?;
        }
        Expr::Call { name, args } => {
            for a in args {
                emit_call_obligations_in_expr(
                    caller, a, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
            }
            if let Some(callee) = fn_sigs.get(name)
                && !callee.requires.is_empty()
            {
                let mut callee_env = BTreeMap::new();
                for (p, a) in callee.params.iter().zip(args) {
                    if !is_modeled_ty(&p.ty) {
                        return Err(format!(
                            "fn '{}' requires #{}: parameter '{}' of '{}' has unsupported type {:?}",
                            caller.name, 0, p.name, callee.name, p.ty
                        ));
                    }
                    let src_ty = expr_val_ty(a, env, fn_sigs).map_err(|e| {
                        format!(
                            "cannot verify call to '{}' from fn '{}' (requires #0): {e}",
                            callee.name, caller.name
                        )
                    })?;
                    let raw_av = translate_val(a, env, fn_sigs, modeled, imp).map_err(|e| {
                        format!(
                            "cannot verify call to '{}' from fn '{}' (requires #0): {e}",
                            callee.name, caller.name
                        )
                    })?;
                    let av = narrow_u8_if_needed(raw_av, &p.ty, &src_ty, imp);
                    let mut deps = BTreeSet::new();
                    expr_deps(a, env, &mut deps);
                    callee_env.insert(p.name.clone(), (av, p.ty.clone(), deps));
                }
                let idx = *call_idx;
                *call_idx += 1;
                let assum_props: Vec<&str> = assums.iter().map(|a| a.prop.as_str()).collect();
                for (r, req) in callee.requires.iter().enumerate() {
                    let goal = translate_prop(req, false, &callee_env, fn_sigs, modeled, imp).map_err(|e| {
                        format!(
                            "cannot verify requires #{r} of '{}' called from '{}': {e}",
                            callee.name, caller.name
                        )
                    })?;
                    let thm = format!("call_{}_{idx}_req_{r}", caller.name);
                    theorems.push(format_theorem(&thm, ctx_params, &assum_props, &goal));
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
    ctx_params: &[(String, &'static str)],
    env: &mut BTreeMap<String, (String, Ty, BTreeSet<String>)>,
    assums: &mut Vec<Assum>,
    fn_sigs: &BTreeMap<String, &FnDef>,
    modeled: &BTreeSet<String>,
    imp: &mut Imports,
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
                    caller, init, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
                let mut shadow = BTreeSet::new();
                shadow.insert(name.clone());
                drop_stale_assums(assums, &shadow);
                if !mutable
                    && let Ok(src_ty) = expr_val_ty(init, env, fn_sigs)
                    && let val_ty = ty.clone().unwrap_or_else(|| src_ty.clone())
                    && is_modeled_ty(&val_ty)
                    && let Ok(raw_val) = translate_val(init, env, fn_sigs, modeled, imp)
                {
                    let val = narrow_u8_if_needed(raw_val, &val_ty, &src_ty, imp);
                    let mut deps = BTreeSet::new();
                    expr_deps(init, env, &mut deps);
                    env.insert(name.clone(), (val, val_ty, deps));
                } else {
                    env.remove(name);
                }
            }
            Stmt::Assign { name, val } => {
                emit_call_obligations_in_expr(
                    caller, val, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
                let mut inv = BTreeSet::new();
                inv.insert(name.clone());
                drop_stale_assums(assums, &inv);
                env.remove(name);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                emit_call_obligations_in_expr(
                    caller, cond, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
                let mut cond_deps = BTreeSet::new();
                expr_deps(cond, env, &mut cond_deps);
                let mut then_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, false, env, fn_sigs, modeled, imp) {
                    then_assums.push(Assum {
                        prop: p,
                        deps: cond_deps.clone(),
                    });
                }
                let mut then_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller, then_body, ctx_params, &mut then_env, &mut then_assums, fn_sigs, modeled, imp,
                    call_idx, theorems, names,
                )?;
                let mut else_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, true, env, fn_sigs, modeled, imp) {
                    else_assums.push(Assum {
                        prop: p,
                        deps: cond_deps,
                    });
                }
                let mut else_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller, else_body, ctx_params, &mut else_env, &mut else_assums, fn_sigs, modeled, imp,
                    call_idx, theorems, names,
                )?;
                // Drop stale facts and bindings mutated in either branch at join.
                let mut mutated = BTreeSet::new();
                collect_assigned(then_body, &mut mutated);
                collect_assigned(else_body, &mut mutated);
                drop_stale_assums(assums, &mutated);
                env.retain(|k, v| then_env.get(k) == Some(v) && else_env.get(k) == Some(v));
            }
            Stmt::While { cond, body } => {
                let mut mutated = BTreeSet::new();
                collect_assigned(body, &mut mutated);
                drop_stale_assums(assums, &mutated);
                for m in &mutated {
                    env.remove(m);
                }
                emit_call_obligations_in_expr(
                    caller, cond, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
                let mut body_assums = assums.clone();
                if let Ok(p) = translate_prop(cond, false, env, fn_sigs, modeled, imp) {
                    let mut deps = BTreeSet::new();
                    expr_deps(cond, env, &mut deps);
                    body_assums.push(Assum { prop: p, deps });
                }
                let mut body_env = env.clone();
                emit_call_obligations_in_stmts(
                    caller, body, ctx_params, &mut body_env, &mut body_assums, fn_sigs, modeled, imp,
                    call_idx, theorems, names,
                )?;
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                emit_call_obligations_in_expr(
                    caller, e, ctx_params, env, assums, fn_sigs, modeled, imp, call_idx, theorems, names,
                )?;
            }
            Stmt::Return(None) => {}
        }
    }
    Ok(())
}

fn format_theorem(
    name: &str,
    params: &[(String, &'static str)],
    assums: &[&str],
    goal: &str,
) -> String {
    let mut ty_parts = Vec::new();
    let mut binders = Vec::new();
    for (p, ty) in params {
        ty_parts.push(format!("({p} : {ty})"));
        binders.push(p.clone());
    }
    for (i, a) in assums.iter().enumerate() {
        ty_parts.push((*a).to_string());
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
    let mut expected_decls = Vec::new();
    let mut imp = Imports::default();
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
                &mut expected_decls,
                &mut imp,
                &mut next_id,
            )?;
            let mut env = BTreeMap::new();
            let mut params = Vec::new();
            for p in &f.params {
                let pv = format!("p_{}", p.name);
                params.push((pv.clone(), antt_ty(&p.ty, &mut imp)?));
                env.insert(p.name.clone(), (pv, p.ty.clone(), BTreeSet::new()));
            }
            let mut assums = Vec::new();
            for p in &f.params {
                if let Some(bound) = range_bound(&format!("p_{}", p.name), &p.ty) {
                    assums.push(bound);
                }
            }
            for (r, req) in f.requires.iter().enumerate() {
                if f.name == "main" {
                    // Entry point `main` preconditions must hold unconditionally from empty context.
                    let goal = translate_prop(req, false, &env, &fn_sigs, &modeled, &mut imp)
                        .map_err(|e| format!("fn 'main' requires #{r}: {e}"))?;
                    let thm = format!("entry_main_req_{r}");
                    theorems.push(format_theorem(&thm, &params, &[], &goal));
                    names.push(thm.clone());
                    expected_decls.push(thm);
                } else {
                    let prop = translate_prop(req, false, &env, &fn_sigs, &modeled, &mut imp)
                        .map_err(|e| format!("fn '{}' requires #{r}: {e}", f.name))?;
                    assums.push(prop);
                }
            }
            let assum_refs: Vec<&str> = assums.iter().map(String::as_str).collect();
            let mut div_idx = 0usize;
            emit_div_nonzero_in_stmts(
                f,
                &f.body,
                &params,
                &env,
                &assum_refs,
                &fn_sigs,
                &modeled,
                &mut imp,
                &mut div_idx,
                &mut theorems,
                &mut names,
                &mut expected_decls,
            )?;
            let call_args: Vec<String> = params.iter().map(|(p, _)| p.clone()).collect();
            let res_expr = if call_args.is_empty() {
                fn_sym(&f.name)
            } else {
                format!("({} {})", fn_sym(&f.name), call_args.join(" "))
            };
            env.insert("result".to_string(), (res_expr, f.ret_ty.clone(), BTreeSet::new()));
            for (i, ens) in f.ensures.iter().enumerate() {
                let goal = translate_prop(ens, false, &env, &fn_sigs, &modeled, &mut imp)
                    .map_err(|e| format!("fn '{}' ensures #{i}: {e}", f.name))?;
                let thm = format!("{}_ensures_{i}", fn_sym(&f.name));
                theorems.push(format_theorem(&thm, &params, &assum_refs, &goal));
                names.push(thm.clone());
                expected_decls.push(thm);
            }
        }
    }

    for f in &ordered {
        let mut ctx_params = Vec::new();
        let mut env = BTreeMap::new();
        for p in &f.params {
            if is_modeled_ty(&p.ty) {
                let pv = format!("p_{}", p.name);
                ctx_params.push((pv.clone(), antt_ty(&p.ty, &mut imp)?));
                env.insert(p.name.clone(), (pv, p.ty.clone(), BTreeSet::new()));
            }
        }
        let mut assums = Vec::new();
        for p in &f.params {
            if let Some(bound) = range_bound(&format!("p_{}", p.name), &p.ty) {
                let mut deps = BTreeSet::new();
                deps.insert(p.name.clone());
                assums.push(Assum { prop: bound, deps });
            }
        }
        for (r, req) in f.requires.iter().enumerate() {
            if f.name == "main" {
                if f.ensures.is_empty() {
                    let goal = translate_prop(req, false, &env, &fn_sigs, &modeled, &mut imp)
                        .map_err(|e| format!("fn 'main' requires #{r}: {e}"))?;
                    let thm = format!("entry_main_req_{r}");
                    theorems.push(format_theorem(&thm, &ctx_params, &[], &goal));
                    names.push(thm.clone());
                    expected_decls.push(thm);
                }
            } else {
                let prop = translate_prop(req, false, &env, &fn_sigs, &modeled, &mut imp)
                    .map_err(|e| format!("fn '{}' requires #{r}: {e}", f.name))?;
                let mut deps = BTreeSet::new();
                expr_deps(req, &env, &mut deps);
                assums.push(Assum { prop, deps });
            }
        }
        let mut call_idx = 0usize;
        let mut call_names = Vec::new();
        emit_call_obligations_in_stmts(
            f,
            &f.body,
            &ctx_params,
            &mut env,
            &mut assums,
            &fn_sigs,
            &modeled,
            &mut imp,
            &mut call_idx,
            &mut theorems,
            &mut call_names,
        )?;
        for cn in call_names {
            names.push(cn.clone());
            expected_decls.push(cn);
        }
    }

    let mut body_out = String::new();
    for d in defs {
        body_out.push_str(&d);
        body_out.push('\n');
    }
    for t in &theorems {
        body_out.push_str(t);
        body_out.push('\n');
    }
    let (helper_defs, helper_names) = fixed_width_helpers(&body_out);
    expected_decls.extend(helper_names);
    let mut full_body = String::new();
    for hd in helper_defs {
        full_body.push_str(&hd);
        full_body.push('\n');
    }
    full_body.push_str(&body_out);
    let used_imp = Imports::from_emitted(&full_body);
    let mut out = String::new();
    out.push_str("-- Generated by rattle-lite contract verifier (Apache-2.0)\n");
    out.push_str("-- Model: fixed-width unsigned modular arithmetic (`u64` mod 2^64, `u8` mod 256, `as u8` = `% 256`).\n");
    out.push_str(&used_imp.render());
    if !full_body.is_empty() {
        out.push('\n');
        out.push_str(&full_body);
    }

    Ok(VerifiedContracts {
        module_source: out,
        obligations: names.len(),
        theorems: names,
        expected_decls,
    })
}

// --- Strict zero-dependency JSON parser for `antt report --no-cache <file>` ---

#[derive(Debug, PartialEq)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    Num(u64),
    NegNum,
    Float,
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

pub(crate) fn parse_json(input: &str) -> Result<Json, String> {
    struct Parser<'a> {
        b: &'a [u8],
        i: usize,
    }
    impl<'a> Parser<'a> {
        fn ws(&mut self) {
            while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
                self.i += 1;
            }
        }
        fn peek(&self) -> Option<u8> {
            self.b.get(self.i).copied()
        }
        fn expect(&mut self, ch: u8) -> Result<(), String> {
            match self.peek() {
                Some(c) if c == ch => {
                    self.i += 1;
                    Ok(())
                }
                other => Err(format!("expected '{}' at {}, found {other:?}", ch as char, self.i)),
            }
        }
        fn parse_str(&mut self) -> Result<String, String> {
            self.expect(b'"')?;
            let mut s = String::new();
            while let Some(c) = self.peek() {
                self.i += 1;
                match c {
                    b'"' => return Ok(s),
                    b'\\' => match self.peek() {
                        Some(esc) => {
                            self.i += 1;
                            match esc {
                                b'"' => s.push('"'),
                                b'\\' => s.push('\\'),
                                b'/' => s.push('/'),
                                b'b' => s.push('\u{0008}'),
                                b'f' => s.push('\u{000C}'),
                                b'n' => s.push('\n'),
                                b'r' => s.push('\r'),
                                b't' => s.push('\t'),
                                b'u' => {
                                    let hex = self.b.get(self.i..self.i + 4)
                                        .ok_or("truncated unicode escape")?;
                                    let hs = std::str::from_utf8(hex).map_err(|_| "bad unicode escape")?;
                                    let code = u32::from_str_radix(hs, 16)
                                        .map_err(|_| "invalid hex unicode escape")?;
                                    self.i += 4;
                                    if (0xD800..=0xDBFF).contains(&code) {
                                        if self.b.get(self.i..self.i + 2) != Some(b"\\u") {
                                            return Err("unpaired high surrogate".to_string());
                                        }
                                        self.i += 2;
                                        let low_hex = self.b.get(self.i..self.i + 4)
                                            .ok_or("truncated low surrogate")?;
                                        let ls = std::str::from_utf8(low_hex).map_err(|_| "bad low surrogate")?;
                                        let low = u32::from_str_radix(ls, 16)
                                            .map_err(|_| "invalid low surrogate")?;
                                        if !(0xDC00..=0xDFFF).contains(&low) {
                                            return Err("invalid low surrogate range".to_string());
                                        }
                                        self.i += 4;
                                        let full = 0x10000 + (((code - 0xD800) << 10) | (low - 0xDC00));
                                        s.push(char::from_u32(full).ok_or("invalid scalar")?);
                                    } else {
                                        s.push(char::from_u32(code).ok_or("invalid unicode scalar")?);
                                    }
                                }
                                other => return Err(format!("invalid escape '\\{}'", other as char)),
                            }
                        }
                        None => return Err("truncated escape".to_string()),
                    },
                    c if c < 0x20 => return Err("unescaped control char in string".to_string()),
                    _ => {
                        self.i -= 1;
                        let rest = std::str::from_utf8(&self.b[self.i..])
                            .map_err(|_| "invalid utf-8 in json string")?;
                        let ch = rest.chars().next().ok_or("unterminated string")?;
                        s.push(ch);
                        self.i += ch.len_utf8();
                    }
                }
            }
            Err("unterminated json string".to_string())
        }
        fn parse_num(&mut self) -> Result<Json, String> {
            let start = self.i;
            let mut neg = false;
            if self.peek() == Some(b'-') {
                neg = true;
                self.i += 1;
            }
            let dstart = self.i;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.i += 1;
            }
            if self.i == dstart {
                return Err(format!("invalid number at {start}"));
            }
            let mut is_float = false;
            if self.peek() == Some(b'.') {
                is_float = true;
                self.i += 1;
                let fstart = self.i;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.i += 1;
                }
                if self.i == fstart {
                    return Err("invalid fraction".to_string());
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                is_float = true;
                self.i += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.i += 1;
                }
                let estart = self.i;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.i += 1;
                }
                if self.i == estart {
                    return Err("invalid exponent".to_string());
                }
            }
            if is_float {
                return Ok(Json::Float);
            }
            if neg {
                return Ok(Json::NegNum);
            }
            let raw = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "bad number")?;
            let v = raw.parse::<u64>().map_err(|_| format!("integer out of u64 range: {raw}"))?;
            Ok(Json::Num(v))
        }
        fn parse_val(&mut self, depth: usize) -> Result<Json, String> {
            if depth > 64 {
                return Err("json nesting too deep".to_string());
            }
            self.ws();
            match self.peek() {
                Some(b'"') => self.parse_str().map(Json::Str),
                Some(b'{') => {
                    self.i += 1;
                    self.ws();
                    let mut map = BTreeMap::new();
                    if self.peek() == Some(b'}') {
                        self.i += 1;
                        return Ok(Json::Obj(map));
                    }
                    loop {
                        self.ws();
                        let key = self.parse_str()?;
                        self.ws();
                        self.expect(b':')?;
                        let val = self.parse_val(depth + 1)?;
                        if map.insert(key.clone(), val).is_some() {
                            return Err(format!("duplicate json key '{key}'"));
                        }
                        self.ws();
                        match self.peek() {
                            Some(b',') => self.i += 1,
                            Some(b'}') => {
                                self.i += 1;
                                return Ok(Json::Obj(map));
                            }
                            other => return Err(format!("expected ',' or '}}' at {}, found {other:?}", self.i)),
                        }
                    }
                }
                Some(b'[') => {
                    self.i += 1;
                    self.ws();
                    let mut arr = Vec::new();
                    if self.peek() == Some(b']') {
                        self.i += 1;
                        return Ok(Json::Arr(arr));
                    }
                    loop {
                        arr.push(self.parse_val(depth + 1)?);
                        self.ws();
                        match self.peek() {
                            Some(b',') => self.i += 1,
                            Some(b']') => {
                                self.i += 1;
                                return Ok(Json::Arr(arr));
                            }
                            other => return Err(format!("expected ',' or ']' at {}, found {other:?}", self.i)),
                        }
                    }
                }
                Some(b't') => {
                    if self.b.get(self.i..self.i + 4) == Some(b"true") {
                        self.i += 4;
                        Ok(Json::Bool(true))
                    } else {
                        Err("invalid literal".to_string())
                    }
                }
                Some(b'f') => {
                    if self.b.get(self.i..self.i + 5) == Some(b"false") {
                        self.i += 5;
                        Ok(Json::Bool(false))
                    } else {
                        Err("invalid literal".to_string())
                    }
                }
                Some(b'n') => {
                    if self.b.get(self.i..self.i + 4) == Some(b"null") {
                        self.i += 4;
                        Ok(Json::Null)
                    } else {
                        Err("invalid literal".to_string())
                    }
                }
                Some(b'-' | b'0'..=b'9') => self.parse_num(),
                other => Err(format!("unexpected json byte {other:?} at {}", self.i)),
            }
        }
    }
    let mut p = Parser {
        b: input.as_bytes(),
        i: 0,
    };
    let val = p.parse_val(0)?;
    p.ws();
    if p.i != p.b.len() {
        return Err(format!("trailing bytes in json at {}", p.i));
    }
    Ok(val)
}

fn get_obj<'a>(map: &'a BTreeMap<String, Json>, key: &str) -> Result<&'a BTreeMap<String, Json>, String> {
    match map.get(key) {
        Some(Json::Obj(o)) => Ok(o),
        _ => Err(format!("report missing object field '{key}'")),
    }
}

fn get_arr<'a>(map: &'a BTreeMap<String, Json>, key: &str) -> Result<&'a [Json], String> {
    match map.get(key) {
        Some(Json::Arr(a)) => Ok(a),
        _ => Err(format!("report missing array field '{key}'")),
    }
}

fn get_str<'a>(map: &'a BTreeMap<String, Json>, key: &str) -> Result<&'a str, String> {
    match map.get(key) {
        Some(Json::Str(s)) => Ok(s),
        _ => Err(format!("report missing string field '{key}'")),
    }
}

fn get_bool(map: &BTreeMap<String, Json>, key: &str) -> Result<bool, String> {
    match map.get(key) {
        Some(Json::Bool(b)) => Ok(*b),
        _ => Err(format!("report missing bool field '{key}'")),
    }
}

fn get_u64(map: &BTreeMap<String, Json>, key: &str) -> Result<u64, String> {
    match map.get(key) {
        Some(Json::Num(n)) => Ok(*n),
        _ => Err(format!("report missing u64 field '{key}'")),
    }
}

/// Strictly validates a single-file `antt report --no-cache` JSON document against exact expectations.
pub(crate) fn validate_single_report(
    exit_ok: bool,
    stdout: &str,
    stderr: &str,
    expected_module: &str,
    expected_decls: Option<&[String]>,
) -> Result<(), String> {
    let parsed = parse_json(stdout).map_err(|e| {
        let mut msg = format!("malformed AnTT report JSON: {e}");
        if !stderr.trim().is_empty() {
            msg.push_str(&format!("\nstderr: {}", stderr.trim()));
        }
        msg
    })?;
    let Json::Obj(root) = parsed else {
        return Err("AnTT report root must be a JSON object".to_string());
    };
    let verdict = get_str(&root, "verdict")?;
    let module = get_str(&root, "module")?;
    let elaborated = get_bool(&root, "elaborated_this_run")?;
    let reused = get_u64(&root, "reused_declarations")?;
    let holes = get_obj(&root, "holes")?;
    let hole_decls = get_u64(holes, "declarations")?;
    let hole_goals = get_u64(holes, "goals")?;
    if !matches!(root.get("stopped"), Some(Json::Null)) {
        return Err("AnTT report indicates stopped != null".to_string());
    }
    if !get_arr(&root, "caught")?.is_empty() {
        return Err("AnTT report indicates non-empty caught list".to_string());
    }
    let trust = get_obj(&root, "trust")?;
    let assumed = get_arr(trust, "assumed")?;
    let on_trust = get_arr(trust, "on_trust")?;
    let on_trust_elsewhere = get_u64(trust, "on_trust_elsewhere")?;
    let decls = get_arr(&root, "declarations")?;

    if !exit_ok || verdict != "accepted" {
        let mut details = Vec::new();
        for d in decls {
            if let Json::Obj(dm) = d
                && let Ok(name) = get_str(dm, "name")
                && let Ok(errs) = get_arr(dm, "errors")
            {
                for err in errs {
                    if let Json::Obj(em) = err
                        && let Ok(msg) = get_str(em, "message")
                    {
                        details.push(format!("{name}: {msg}"));
                    }
                }
            }
        }
        let mut out = format!("contract verification failed (verdict={verdict}, exit_ok={exit_ok})");
        if !details.is_empty() {
            out.push('\n');
            out.push_str(&details.join("\n"));
        }
        if !stderr.trim().is_empty() {
            out.push_str(&format!("\nstderr: {}", stderr.trim()));
        }
        return Err(out);
    }
    if module != expected_module {
        return Err(format!("report module mismatch: expected '{expected_module}', got '{module}'"));
    }
    if !elaborated {
        return Err("report indicates elaborated_this_run == false".to_string());
    }
    if reused != 0 {
        return Err(format!("report indicates reused_declarations == {reused}"));
    }
    if hole_decls != 0 || hole_goals != 0 {
        return Err(format!("report contains holes: declarations={hole_decls}, goals={hole_goals}"));
    }
    if !assumed.is_empty() || !on_trust.is_empty() || on_trust_elsewhere != 0 {
        return Err("report contains unexpected trust assumptions (assumed/on_trust)".to_string());
    }

    let mut seen_decls = BTreeSet::new();
    for d in decls {
        let Json::Obj(dm) = d else {
            return Err("declaration entry must be a JSON object".to_string());
        };
        let name = get_str(dm, "name")?;
        if !seen_decls.insert(name.to_string()) {
            return Err(format!("duplicate declaration '{name}' in report"));
        }
        if get_str(dm, "status")? != "admitted" {
            return Err(format!("declaration '{name}' is not admitted"));
        }
        if get_bool(dm, "assumed")? {
            return Err(format!("declaration '{name}' is assumed"));
        }
        if get_bool(dm, "reused")? {
            return Err(format!("declaration '{name}' was reused"));
        }
        if !get_bool(dm, "kernel_checked")? {
            return Err(format!("declaration '{name}' was not kernel_checked"));
        }
        if !get_arr(dm, "errors")?.is_empty() {
            return Err(format!("declaration '{name}' has errors"));
        }
        if !get_arr(dm, "goals")?.is_empty() {
            return Err(format!("declaration '{name}' has open goals"));
        }
        if !get_arr(dm, "depends_on_holes")?.is_empty() {
            return Err(format!("declaration '{name}' depends on holes"));
        }
        if !get_arr(dm, "depends_on_unadmitted")?.is_empty() {
            return Err(format!("declaration '{name}' depends on unadmitted items"));
        }
    }
    if let Some(expected) = expected_decls {
        let mut exp_set = BTreeSet::new();
        for name in expected {
            if !exp_set.insert(name.clone()) {
                return Err(format!("duplicate expected declaration '{name}'"));
            }
        }
        if seen_decls != exp_set {
            return Err(format!(
                "report declaration set mismatch: expected {exp_set:?}, got {seen_decls:?}"
            ));
        }
    } else if seen_decls.is_empty() {
        return Err("report contains zero declarations".to_string());
    }
    Ok(())
}

pub(crate) fn find_antt_and_rattle() -> Result<(PathBuf, PathBuf), String> {
    let antt = if let Some(val) = std::env::var_os("ANTT_BIN") {
        let p = PathBuf::from(val);
        if !p.is_file() {
            return Err(format!("ANTT_BIN does not exist: {}", p.display()));
        }
        p
    } else {
        let exe_candidate = std::env::current_exe().ok().and_then(|exe| {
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

/// Emit and strictly kernel-check all `.rt` contracts via a single `antt report --no-cache` run.
pub fn verify_contracts(prog: &Program) -> Result<ContractOutcome, String> {
    if !has_any_contract(prog) {
        return Ok(ContractOutcome::NoClauses);
    }
    let emitted = emit_contracts_antt(prog)?;
    if emitted.obligations == 0 {
        return Ok(ContractOutcome::ZeroObligations);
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
        .args(["report", "--no-cache"])
        .arg(&file)
        .output()
        .map_err(|e| format!("failed invoking {}: {e}", antt.display()))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    validate_single_report(
        output.status.success(),
        &stdout,
        &stderr,
        "RtContracts.Contracts",
        Some(&emitted.expected_decls),
    )?;
    Ok(ContractOutcome::Checked(emitted))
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
        match verify_contracts(&prog).unwrap() {
            ContractOutcome::Checked(res) => assert_eq!(res.obligations, 2),
            other => panic!("expected Checked, got {other:?}"),
        }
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

    #[test]
    fn rejects_false_main_precondition() {
        let src = r#"
fn main() -> u8
    requires { 1 > 2 }
{
    return 0;
}
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("main with false requires must fail");
        assert!(err.contains("entry_main_req_0"), "{err}");
    }

    #[test]
    fn rejects_invalid_nested_call_precondition() {
        let src = r#"
fn id(x: u64) -> u64 { return x; }
fn need_small(n: u64) -> u64 requires { n <= 5 } { return n; }
fn main() -> u8 {
    let y: u64 = need_small(id(10));
    return y as u8;
}
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("invalid nested call must fail");
        assert!(err.contains("need_small") && err.contains("#0"), "{err}");
    }

    #[test]
    fn uncalled_requires_helper_reports_zero_obligations() {
        let src = r#"
fn unused_req(n: u64) -> u64 requires { n <= 5 } { return n; }
fn main() -> u8 { return 0; }
"#;
        let prog = parse_program(src).unwrap();
        match verify_contracts(&prog).unwrap() {
            ContractOutcome::ZeroObligations => {}
            other => panic!("expected ZeroObligations, got {other:?}"),
        }
    }

    #[test]
    fn drops_stale_facts_after_assignment_and_branch_join() {
        let src = r#"
fn need_small(n: u64) -> u64 requires { n <= 5 } { return n; }
fn f(flag: bool) -> u64 {
    let mut x: u64 = 1;
    if flag {
        x = 99;
    } else {
        x = 2;
    }
    return need_small(x);
}
fn main() -> u8 { return f(true) as u8; }
"#;
        let prog = parse_program(src).unwrap();
        let err = verify_contracts(&prog).err().expect("stale x after branch join must fail");
        assert!(err.contains("need_small"), "{err}");
    }

    #[test]
    fn emits_no_unused_imports_across_minimal_modules() {
        let cases = [
            "fn eq() -> u64 ensures { result == 7 } { return 7; } fn main() -> u8 { return eq() as u8; }",
            "fn br(b: bool) -> u64 ensures { result <= 2 } { if b { return 1; } else { return 2; } } fn main() -> u8 { return br(true) as u8; }",
            "fn sb(a: u64, b: u64) -> u64 requires { b <= a } ensures { result <= a } { return a - b; } fn main() -> u8 { return sb(5, 2) as u8; }",
        ];
        for src in cases {
            let prog = parse_program(src).unwrap();
            let emitted = emit_contracts_antt(&prog).unwrap();
            let (antt, rattle) = find_antt_and_rattle().unwrap();
            let tmp = std::env::temp_dir().join(format!(
                "rmac-imp-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_nanos()
            ));
            let proj = tmp.join("proj");
            let specs = proj.join("specs");
            fs::create_dir_all(&specs).unwrap();
            let _g = ScratchDir(tmp.clone());
            std::os::unix::fs::symlink(&rattle, tmp.join("rattle")).unwrap();
            fs::write(proj.join("antt-project.json"), "{\n  \"name\": \"RtContracts\",\n  \"src\": \"specs\",\n  \"mounts\": { \"native\": \"../rattle/antt/lib/native\", \"std\": \"../rattle/antt/lib\" },\n  \"native-extensions\": [\"nat\"]\n}\n").unwrap();
            fs::write(specs.join("Lib.antt"), "pub mod Contracts\n").unwrap();
            let f = specs.join("Contracts.antt");
            fs::write(&f, &emitted.module_source).unwrap();
            let out = Command::new(&antt).args(["report", "--no-cache"]).arg(&f).output().unwrap();
            let json = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
            let Json::Obj(m) = json else { panic!("expected obj") };
            assert_eq!(get_arr(&m, "unused_use").unwrap().len(), 0, "unused_use in:\n{}", emitted.module_source);
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
        }
    }

    #[test]
    fn strict_report_parser_rejects_bad_reports() {
        let good = r#"{
            "verdict": "accepted",
            "module": "RtContracts.Contracts",
            "elaborated_this_run": true,
            "reused_declarations": 0,
            "holes": { "declarations": 0, "goals": 0 },
            "stopped": null,
            "caught": [],
            "trust": { "assumed": [], "on_trust": [], "on_trust_elsewhere": 0 },
            "declarations": [{
                "name": "t0", "status": "admitted", "assumed": false, "reused": false,
                "kernel_checked": true, "errors": [], "goals": [],
                "depends_on_holes": [], "depends_on_unadmitted": []
            }]
        }"#;
        assert!(validate_single_report(true, good, "", "RtContracts.Contracts", Some(&["t0".into()])).is_ok());
        // Misleading stderr must not rescue bad exit or missing JSON.
        assert!(validate_single_report(false, good, "0 rejected, 0 with holes", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        assert!(validate_single_report(true, "10 rejected, 0 with holes", "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        // Truncated JSON, trailing garbage, duplicate key.
        assert!(validate_single_report(true, &good[..20], "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        assert!(validate_single_report(true, &format!("{good} true"), "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        assert!(validate_single_report(true, r#"{"verdict":"accepted","verdict":"accepted"}"#, "", "RtContracts.Contracts", None).is_err());
        // Missing expected declaration.
        assert!(validate_single_report(true, good, "", "RtContracts.Contracts", Some(&["t0".into(), "t1".into()])).is_err());
        // Duplicated declaration in report JSON (even with matching expected count).
        let dup_report = r#"{
            "verdict": "accepted",
            "module": "RtContracts.Contracts",
            "elaborated_this_run": true,
            "reused_declarations": 0,
            "holes": { "declarations": 0, "goals": 0 },
            "stopped": null,
            "caught": [],
            "trust": { "assumed": [], "on_trust": [], "on_trust_elsewhere": 0 },
            "declarations": [
                {"name": "t0", "status": "admitted", "assumed": false, "reused": false, "kernel_checked": true, "errors": [], "goals": [], "depends_on_holes": [], "depends_on_unadmitted": []},
                {"name": "t0", "status": "admitted", "assumed": false, "reused": false, "kernel_checked": true, "errors": [], "goals": [], "depends_on_holes": [], "depends_on_unadmitted": []}
            ]
        }"#;
        assert!(validate_single_report(true, dup_report, "", "RtContracts.Contracts", Some(&["t0".into(), "t1".into()])).is_err());
        assert!(validate_single_report(true, dup_report, "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        // Unrelated accepted declaration with the same count.
        assert!(validate_single_report(true, &good.replace("\"t0\"", "\"unrelated\""), "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        // Duplicate name in expected_decls itself must be rejected rather than deduplicated.
        assert!(validate_single_report(true, good, "", "RtContracts.Contracts", Some(&["t0".into(), "t0".into()])).is_err());
        // Non-zero holes / assumed / reused.
        assert!(validate_single_report(true, &good.replace("\"declarations\": 0", "\"declarations\": 1"), "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        assert!(validate_single_report(true, &good.replace("\"assumed\": []", "\"assumed\": [\"ax\"]"), "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
        assert!(validate_single_report(true, &good.replace("\"reused_declarations\": 0", "\"reused_declarations\": 1"), "", "RtContracts.Contracts", Some(&["t0".into()])).is_err());
    }

    #[test]
    fn milestone_unsigned_zero_minus_one_matches_wrapping_u64() {
        let bad = r#"
fn underflow() -> u64
    ensures { result == 0 }
{
    return 0 - 1;
}
fn main() -> u8 { return 0; }
"#;
        let err = verify_contracts(&parse_program(bad).unwrap())
            .err()
            .expect("0 - 1 promising 0 MUST be rejected");
        assert!(err.contains("rt_fn_underflow_ensures_0"), "{err}");

        let good = r#"
fn underflow() -> u64
    ensures { result == (9223372036854775807 + 9223372036854775807 + 1) }
{
    return 0 - 1;
}
fn max_plus_one() -> u64
    ensures { result == 0 }
{
    return (0 - 1) + 1;
}
fn mul_overflow() -> u64
    ensures { result == 0 }
{
    return 4294967296 * 4294967296;
}
fn narrow_cast() -> u64
    ensures { result == 42 }
{
    if ((257 as u8) as u64) == 1 {
        return 42;
    } else {
        return 7;
    }
}
fn high_bit_cmp() -> u64
    ensures { result == 42 }
{
    let big: u64 = 9223372036854775807 + 1;
    if 1 < big {
        return 42;
    } else {
        return 7;
    }
}
fn high_bit_div_rem() -> u64
    ensures { result == 42 }
{
    let big: u64 = 0 - 1;
    let q: u64 = big / 2;
    let r: u64 = big % 2;
    if (q == 9223372036854775807) {
        if r == 1 {
            return 42;
        } else {
            return 7;
        }
    } else {
        return 8;
    }
}
fn main() -> u8 { return 0; }
"#;
        match verify_contracts(&parse_program(good).unwrap()).unwrap() {
            ContractOutcome::Checked(vc) => assert!(vc.obligations >= 6),
            other => panic!("expected Checked, got {other:?}"),
        }
    }

    #[test]
    fn rejects_zero_divisor_in_ensured_fn() {
        let src = r#"
fn bad_div(a: u64) -> u64
    ensures { result == 0 }
{
    return a / 0;
}
fn main() -> u8 { return 0; }
"#;
        let err = verify_contracts(&parse_program(src).unwrap())
            .err()
            .expect("division by zero must be rejected");
        assert!(err.contains("div_nonzero"), "{err}");
    }

    #[test]
    fn rl01_rejects_u8_param_narrowing_bypass() {
        let src = r#"
fn need_nz_u8(x: u8) -> u8 requires { x != 0 } { return x; }
fn main() -> u8 {
    return need_nz_u8(256);
}
"#;
        let err = verify_contracts(&parse_program(src).unwrap())
            .err()
            .expect("passing 256 (0 mod 256) to u8 requires { x != 0 } must fail");
        assert!(err.contains("call_main_0_req_0"), "{err}");
    }

    #[test]
    fn rl01_rejects_nested_and_reassigned_zero_allows_guarded() {
        let nested_bad = r#"
fn id(x: u64) -> u64 ensures { result == x } { return x; }
fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
fn main() -> u8 { return need_nz(id(0)) as u8; }
"#;
        let err = verify_contracts(&parse_program(nested_bad).unwrap()).err().unwrap();
        assert!(err.contains("call_main_0_req_0"), "{err}");

        let branch_bad = r#"
fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
fn f(flag: bool) -> u64 {
    let mut x: u64 = 1;
    if flag {
        x = 0;
    }
    return need_nz(x);
}
fn main() -> u8 { return f(true) as u8; }
"#;
        let err = verify_contracts(&parse_program(branch_bad).unwrap()).err().unwrap();
        assert!(err.contains("need_nz") && err.contains("unavailable"), "{err}");

        let shadow_bad = r#"
fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
fn f(flag: bool, x: u64) -> u64 requires { x != 0 } {
    if flag {
        let x: u64 = 0;
        return need_nz(x);
    } else {
        return need_nz(x);
    }
}
fn main() -> u8 { return f(true, 5) as u8; }
"#;
        let err = verify_contracts(&parse_program(shadow_bad).unwrap()).err().unwrap();
        assert!(err.contains("call_f_0_req_0"), "{err}");

        let unsupported = r#"
fn unmodeled(x: u64) -> u64 { return x; }
fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
fn main() -> u8 { return need_nz(unmodeled(1)) as u8; }
"#;
        let err = verify_contracts(&parse_program(unsupported).unwrap()).err().unwrap();
        assert!(err.contains("not modeled"), "{err}");

        let guarded_ok = r#"
fn id(x: u64) -> u64 ensures { result == x } { return x; }
fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
fn f(x: u64) -> u64 {
    if x != 0 {
        return need_nz(id(x));
    } else {
        return 1;
    }
}
fn main() -> u8 { return f(5) as u8; }
"#;
        match verify_contracts(&parse_program(guarded_ok).unwrap()).unwrap() {
            ContractOutcome::Checked(vc) => assert_eq!(vc.obligations, 2),
            other => panic!("expected Checked(2), got {other:?}"),
        }
    }
}
