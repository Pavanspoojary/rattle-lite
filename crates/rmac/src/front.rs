// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Minimal recursive-descent lexer and parser for the `.rt` source subset.

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    U8,
    U64,
    I64,
    Bool,
    Unit,
    PageBuf,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Int(i64),
    Bool(bool),
    Str(String),
    Var(String),
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: Ty,
    },
    Call {
        name: String,
        args: Vec<Expr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<Ty>,
        init: Expr,
    },
    Assign {
        name: String,
        val: Expr,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        cond: Expr,
        body: Vec<Stmt>,
    },
    Return(Option<Expr>),
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnDef {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Ty,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub fns: Vec<FnDef>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Int(i64),
    Str(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Semi,
    Arrow,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eof,
}

fn lex(src: &str) -> Result<Vec<Tok>, String> {
    let b = src.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'"' {
            i += 1;
            let mut s = String::new();
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                    match b.get(i).copied() {
                        Some(b'n') => s.push('\n'),
                        Some(b't') => s.push('\t'),
                        Some(b'\\') => s.push('\\'),
                        Some(b'"') => s.push('"'),
                        other => return Err(format!("invalid escape in string: {other:?}")),
                    }
                } else {
                    s.push(b[i] as char);
                }
                i += 1;
            }
            if b.get(i) != Some(&b'"') {
                return Err("unterminated string literal".to_string());
            }
            i += 1;
            out.push(Tok::Str(s));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                i += 1;
            }
            let num: String = src[start..i].chars().filter(|&ch| ch != '_').collect();
            let v: i64 = num.parse().map_err(|e| format!("bad int literal '{num}': {e}"))?;
            out.push(Tok::Int(v));
            continue;
        }
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Ident(src[start..i].to_string()));
            continue;
        }
        let next = b.get(i + 1).copied();
        match (c, next) {
            (b'-', Some(b'>')) => {
                out.push(Tok::Arrow);
                i += 2;
            }
            (b'=', Some(b'=')) => {
                out.push(Tok::EqEq);
                i += 2;
            }
            (b'!', Some(b'=')) => {
                out.push(Tok::Ne);
                i += 2;
            }
            (b'<', Some(b'=')) => {
                out.push(Tok::Le);
                i += 2;
            }
            (b'>', Some(b'=')) => {
                out.push(Tok::Ge);
                i += 2;
            }
            (b'(', _) => { out.push(Tok::LParen); i += 1; }
            (b')', _) => { out.push(Tok::RParen); i += 1; }
            (b'{', _) => { out.push(Tok::LBrace); i += 1; }
            (b'}', _) => { out.push(Tok::RBrace); i += 1; }
            (b',', _) => { out.push(Tok::Comma); i += 1; }
            (b':', _) => { out.push(Tok::Colon); i += 1; }
            (b';', _) => { out.push(Tok::Semi); i += 1; }
            (b'=', _) => { out.push(Tok::Eq); i += 1; }
            (b'<', _) => { out.push(Tok::Lt); i += 1; }
            (b'>', _) => { out.push(Tok::Gt); i += 1; }
            (b'+', _) => { out.push(Tok::Plus); i += 1; }
            (b'-', _) => { out.push(Tok::Minus); i += 1; }
            (b'*', _) => { out.push(Tok::Star); i += 1; }
            (b'/', _) => { out.push(Tok::Slash); i += 1; }
            (b'%', _) => { out.push(Tok::Percent); i += 1; }
            _ => return Err(format!("unexpected character: '{}'", c as char)),
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        self.toks.get(self.pos).unwrap_or(&Tok::Eof)
    }

    fn peek2(&self) -> &Tok {
        self.toks.get(self.pos + 1).unwrap_or(&Tok::Eof)
    }

    fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: &Tok) -> Result<(), String> {
        let got = self.bump();
        if &got == expected {
            Ok(())
        } else {
            Err(format!("expected {expected:?}, got {got:?}"))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        match self.bump() {
            Tok::Ident(s) => Ok(s),
            other => Err(format!("expected identifier, got {other:?}")),
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Tok::Ident(s) if s == kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn parse_ty(&mut self) -> Result<Ty, String> {
        if *self.peek() == Tok::LParen {
            self.bump();
            self.expect(&Tok::RParen)?;
            return Ok(Ty::Unit);
        }
        match self.expect_ident()?.as_str() {
            "u8" => Ok(Ty::U8),
            "u64" => Ok(Ty::U64),
            "i64" => Ok(Ty::I64),
            "bool" => Ok(Ty::Bool),
            "PageBuf" => Ok(Ty::PageBuf),
            other => Err(format!("unknown type: '{other}'")),
        }
    }

    fn parse_fn(&mut self) -> Result<FnDef, String> {
        if !self.eat_kw("fn") {
            return Err(format!("expected 'fn', got {:?}", self.peek()));
        }
        let name = self.expect_ident()?;
        self.expect(&Tok::LParen)?;
        let mut params = Vec::new();
        while *self.peek() != Tok::RParen {
            let pname = self.expect_ident()?;
            self.expect(&Tok::Colon)?;
            let pty = self.parse_ty()?;
            params.push(Param { name: pname, ty: pty });
            if *self.peek() == Tok::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&Tok::RParen)?;
        let ret_ty = if *self.peek() == Tok::Arrow {
            self.bump();
            self.parse_ty()?
        } else {
            Ty::Unit
        };

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            if self.eat_kw("requires") {
                self.expect(&Tok::LBrace)?;
                requires.push(self.parse_expr()?);
                self.expect(&Tok::RBrace)?;
            } else if self.eat_kw("ensures") {
                self.expect(&Tok::LBrace)?;
                ensures.push(self.parse_expr()?);
                self.expect(&Tok::RBrace)?;
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        Ok(FnDef {
            name,
            params,
            ret_ty,
            requires,
            ensures,
            body,
        })
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&Tok::LBrace)?;
        let mut stmts = Vec::new();
        while *self.peek() != Tok::RBrace {
            if *self.peek() == Tok::Eof {
                return Err("unclosed block '{'".to_string());
            }
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&Tok::RBrace)?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, String> {
        if self.eat_kw("let") {
            let mutable = self.eat_kw("mut");
            let name = self.expect_ident()?;
            let ty = if *self.peek() == Tok::Colon {
                self.bump();
                Some(self.parse_ty()?)
            } else {
                None
            };
            self.expect(&Tok::Eq)?;
            let init = self.parse_expr()?;
            self.expect(&Tok::Semi)?;
            return Ok(Stmt::Let {
                name,
                mutable,
                ty,
                init,
            });
        }
        if self.eat_kw("if") {
            let cond = self.parse_expr()?;
            let then_body = self.parse_block()?;
            let else_body = if self.eat_kw("else") {
                self.parse_block()?
            } else {
                Vec::new()
            };
            return Ok(Stmt::If {
                cond,
                then_body,
                else_body,
            });
        }
        if self.eat_kw("while") {
            let cond = self.parse_expr()?;
            let body = self.parse_block()?;
            return Ok(Stmt::While { cond, body });
        }
        if self.eat_kw("return") {
            if *self.peek() == Tok::Semi {
                self.bump();
                return Ok(Stmt::Return(None));
            }
            let e = self.parse_expr()?;
            self.expect(&Tok::Semi)?;
            return Ok(Stmt::Return(Some(e)));
        }
        if matches!(self.peek(), Tok::Ident(_)) && *self.peek2() == Tok::Eq {
            let name = self.expect_ident()?;
            self.expect(&Tok::Eq)?;
            let val = self.parse_expr()?;
            self.expect(&Tok::Semi)?;
            return Ok(Stmt::Assign { name, val });
        }
        let expr = self.parse_expr()?;
        if *self.peek() == Tok::Semi {
            self.bump();
            Ok(Stmt::Expr(expr))
        } else if *self.peek() == Tok::RBrace {
            // Trailing expression acts as implicit return value.
            Ok(Stmt::Return(Some(expr)))
        } else {
            Err(format!("expected ';' or '}}', got {:?}", self.peek()))
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek() {
                Tok::EqEq => BinOp::Eq,
                Tok::Ne => BinOp::Ne,
                Tok::Lt => BinOp::Lt,
                Tok::Le => BinOp::Le,
                Tok::Gt => BinOp::Gt,
                Tok::Ge => BinOp::Ge,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Tok::Plus => BinOp::Add,
                Tok::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = match self.peek() {
                Tok::Star => BinOp::Mul,
                Tok::Slash => BinOp::Div,
                Tok::Percent => BinOp::Rem,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_cast()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, String> {
        let mut expr = self.parse_primary()?;
        while self.eat_kw("as") {
            let ty = self.parse_ty()?;
            expr = Expr::Cast {
                expr: Box::new(expr),
                ty,
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.bump() {
            Tok::Int(v) => Ok(Expr::Int(v)),
            Tok::Minus => {
                if let Tok::Int(v) = self.bump() {
                    Ok(Expr::Int(-v))
                } else {
                    Err("unary '-' only supports integer literals".to_string())
                }
            }
            Tok::Str(s) => Ok(Expr::Str(s)),
            Tok::LParen => {
                let e = self.parse_expr()?;
                self.expect(&Tok::RParen)?;
                Ok(e)
            }
            Tok::Ident(s) => {
                if s == "true" {
                    return Ok(Expr::Bool(true));
                }
                if s == "false" {
                    return Ok(Expr::Bool(false));
                }
                if *self.peek() == Tok::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    while *self.peek() != Tok::RParen {
                        args.push(self.parse_expr()?);
                        if *self.peek() == Tok::Comma {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&Tok::RParen)?;
                    Ok(Expr::Call { name: s, args })
                } else {
                    Ok(Expr::Var(s))
                }
            }
            other => Err(format!("unexpected token in expression: {other:?}")),
        }
    }
}

pub fn parse_program(src: &str) -> Result<Program, String> {
    let toks = lex(src)?;
    let mut p = Parser { toks, pos: 0 };
    let mut fns = Vec::new();
    while *p.peek() != Tok::Eof {
        fns.push(p.parse_fn()?);
    }
    Ok(Program { fns })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_fn_with_contracts_and_control_flow() {
        let src = r#"
            // sample
            fn add(a: u64, b: u64) -> u64
                requires { a < 1000 }
                ensures { result == a + b }
            {
                a + b
            }
            fn main() -> u8 {
                let x: u64 = add(19, 23);
                write("ok\n");
                return x as u8;
            }
        "#;
        let prog = parse_program(src).unwrap();
        assert_eq!(prog.fns.len(), 2);
        assert_eq!(prog.fns[0].requires.len(), 1);
        assert_eq!(prog.fns[0].ensures.len(), 1);
        assert_eq!(prog.fns[1].ret_ty, Ty::U8);
    }
}
