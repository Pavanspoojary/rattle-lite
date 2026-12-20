// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

use super::*;
use std::io::Write;
use std::path::PathBuf;

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
#[ignore = "requires AnTT, the sibling Rattle checkout and macOS signing tools"]
fn recheck_examples() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let upstream = root.join("../rattle");
    let antt = std::env::var_os("ANTT_BIN").map(PathBuf::from)
        .unwrap_or_else(|| upstream.join("antt/target/release/antt"));
    let tmp = std::env::temp_dir().join(format!("rmac-recheck-{}", std::process::id()));
    fs::create_dir(&tmp).unwrap();
    let _scratch = Scratch(tmp.clone());
    let project = tmp.join("project");
    fs::create_dir(&project).unwrap();
    std::os::unix::fs::symlink(upstream, tmp.join("rattle")).unwrap();
    // Clone the sources on APFS so the checkout and its receipt digest stay untouched.
    assert!(Command::new("/bin/cp").current_dir(&root)
        .args(["-Rc", "specs", "antt-project.json"]).arg(&project).status().unwrap().success());
    let specs = project.join("specs");
    let mut lib = fs::OpenOptions::new().append(true).open(specs.join("Lib.antt")).unwrap();
    writeln!(lib, "\npub mod Generated").unwrap();
    let proof = specs.join("Generated.antt");
    let bin = tmp.join("program");
    let recheck = || Command::new(&antt).args(["check", "--no-cache", "-j", "1"])
        .arg(&proof).output().unwrap();
    let build = |name: &str, optimized: bool| {
        let mut args = vec![
            "rmac".into(), "build".into(),
            root.join(format!("examples/{name}.rt")).display().to_string(),
            bin.display().to_string(), "--emit-proof".into(), proof.display().to_string(),
        ];
        if optimized {
            args.push("--opt".into());
        }
        run(&args)
    };
    for optimized in [false, true] {
        for (name, why) in [("uaf_fail", "use-after-Freed"), ("leak_fail", "memory leak")] {
            let err = build(name, optimized).unwrap_err();
            assert!(err.contains(why), "{name}: {err}");
            assert!(!bin.exists() && !proof.exists());
        }
        for (name, stdout, status) in [
            ("fib", "fib10-ok\n", 55),
            ("heap_safe", "heap-ok\n", 77),
            ("core_demo", "core-ok\n", 42),
        ] {
            assert_eq!(build(name, optimized).unwrap(), 0);
            let image = fs::read(&bin).unwrap();
            let generated = fs::read(&proof).unwrap();
            fs::remove_file(&bin).unwrap();
            fs::remove_file(&proof).unwrap();
            assert_eq!(build(name, optimized).unwrap(), 0);
            assert!(image == fs::read(&bin).unwrap(), "{name}: signed bytes differ");
            assert!(generated == fs::read(&proof).unwrap(), "{name}: proof source differs");
            assert!(macho::inspect_macho(&image).unwrap().safe);
            assert!(Command::new("/usr/bin/codesign").args(["--verify", "--strict"])
                .arg(&bin).status().unwrap().success());
            let res = sandbox::run_sandboxed(&bin).unwrap();
            assert_eq!(res.status.code(), Some(status), "{name}: {res:?}");
            assert_eq!(res.stdout, stdout.as_bytes());
            let verdict = recheck();
            assert!(verdict.status.success(), "{name}: {verdict:?}");
            fs::remove_file(&bin).unwrap();
            fs::remove_file(&proof).unwrap();
            if name == "fib" && optimized {
                let text = String::from_utf8(generated).unwrap();
                fs::write(&proof, format!("{text}\n-- harmless edit\n")).unwrap();
                assert!(recheck().status.success());
                fs::write(&proof, text.replace("INSTR_BYTES ≡ 4", "INSTR_BYTES ≡ 5")).unwrap();
                let bad = recheck();
                assert_eq!(bad.status.code(), Some(1), "{bad:?}");
                let diagnostic = String::from_utf8_lossy(&bad.stdout);
                assert!(diagnostic.contains("TypeMismatch") && diagnostic.contains("fixed_width_a64"),
                    "{bad:?}");
                fs::remove_file(&proof).unwrap();
            }
        }
    }
}

#[test]
#[ignore = "requires AnTT, the sibling Rattle checkout and macOS signing tools"]
fn fixed_width_matches_mir_opt_and_native() {
    let tmp = std::env::temp_dir().join(format!("rmac-fixed-width-{}", std::process::id()));
    fs::create_dir(&tmp).unwrap();
    let _scratch = Scratch(tmp.clone());

    let cases: &[(&str, &str)] = &[
        (
            "sub_0_1",
            "fn sub_wrap(a: u64, b: u64) -> u64 requires { a == 0 } requires { b == 1 } ensures { result == 0 - 1 } { return a - b; }
             fn main() -> u8 { if sub_wrap(0, 1) == 0 - 1 { return 42; } else { return 7; } }",
        ),
        (
            "add_max_1",
            "fn add_wrap(a: u64, b: u64) -> u64 requires { a == 0 - 1 } requires { b == 1 } ensures { result == 0 } { return a + b; }
             fn main() -> u8 { if add_wrap(0 - 1, 1) == 0 { return 42; } else { return 7; } }",
        ),
        (
            "mul_overflow",
            "fn mul_wrap(a: u64, b: u64) -> u64 requires { a == 4294967296 } requires { b == 4294967296 } ensures { result == 0 } { return a * b; }
             fn main() -> u8 { if mul_wrap(4294967296, 4294967296) == 0 { return 42; } else { return 7; } }",
        ),
        (
            "guarded_sub",
            "fn gsub(a: u64, b: u64) -> u64 requires { b <= a } ensures { result == a - b } { return a - b; }
             fn main() -> u8 { if gsub(10, 3) == 7 { return 42; } else { return 7; } }",
        ),
        (
            "narrow_257_cast",
            "fn cast_id(x: u64) -> u64 ensures { result == ((x as u8) as u64) } { return (x as u8) as u64; }
             fn main() -> u8 {
               if cast_id(257) == 1 {
                 if cast_id(0) == 0 {
                   if cast_id(255) == 255 {
                     if cast_id(256) == 0 { return 42; } else { return 7; }
                   } else { return 7; }
                 } else { return 7; }
               } else { return 7; }
             }",
        ),
        (
            "narrow_let_u8",
            "fn narrow_let(x: u64) -> u64 requires { x == 257 } ensures { result == 1 } { let b: u8 = x; return b as u64; }
             fn main() -> u8 { if narrow_let(257) == 1 { return 42; } else { return 7; } }",
        ),
        (
            "u8_wrap",
            "fn u8_add_wrap(a: u8, b: u8) -> u8 requires { a == 255 } requires { b == 1 } ensures { result == 0 } { return a + b; }
             fn u8_sub_wrap(a: u8, b: u8) -> u8 requires { a == 0 } requires { b == 1 } ensures { result == 255 } { return a - b; }
             fn main() -> u8 {
               if (u8_add_wrap(255 as u8, 1 as u8) as u64) == 0 {
                 if (u8_sub_wrap(0 as u8, 1 as u8) as u64) == 255 { return 42; } else { return 7; }
               } else { return 7; }
             }",
        ),
        (
            "high_bit_cmp",
            "fn lt_u(a: u64, b: u64) -> bool ensures { result == (a < b) } { return a < b; }
             fn main() -> u8 {
               let hi: u64 = 9223372036854775807 + 1;
               if lt_u(9223372036854775807, hi) {
                 if lt_u(0, hi) {
                   if lt_u(hi, 0) == false { return 42; } else { return 7; }
                 } else { return 7; }
               } else { return 7; }
             }",
        ),
        (
            "high_bit_div_rem",
            "fn udiv2(x: u64) -> u64 ensures { result == x / 2 } { return x / 2; }
             fn urem2(x: u64) -> u64 ensures { result == x % 2 } { return x % 2; }
             fn main() -> u8 {
               let m: u64 = 0 - 1;
               if udiv2(m) == 9223372036854775807 {
                 if urem2(m) == 1 { return 42; } else { return 7; }
               } else { return 7; }
             }",
        ),
    ];

    for (name, src) in cases {
        let prog = front::parse_program(src).unwrap_or_else(|e| panic!("{name}: parse: {e}"));
        let checked = check::typecheck_and_lower(&prog).unwrap_or_else(|e| panic!("{name}: check: {e}"));
        let (_, plain_code) = mir::interpret_mir(&checked.ops, 100_000)
            .unwrap_or_else(|e| panic!("{name}: plain mir: {e}"));
        assert_eq!(plain_code, 42, "{name}: plain mir mismatch");
        let opt_ops = opt::optimize_mir(&checked.ops);
        let (_, opt_code) = mir::interpret_mir(&opt_ops, 100_000)
            .unwrap_or_else(|e| panic!("{name}: opt mir: {e}"));
        assert_eq!(opt_code, 42, "{name}: opt mir mismatch");

        let src_path = tmp.join(format!("{name}.rt"));
        let bin_path = tmp.join(format!("{name}.bin"));
        fs::write(&src_path, src).unwrap();
        for optimized in [false, true] {
            let _ = fs::remove_file(&bin_path);
            let mut args = vec![
                "rmac".into(),
                "build".into(),
                src_path.display().to_string(),
                bin_path.display().to_string(),
            ];
            if optimized {
                args.push("--opt".into());
            }
            assert_eq!(run(&args).unwrap(), 0, "{name} (opt={optimized}) build failed");
            let res = sandbox::run_sandboxed(&bin_path).unwrap();
            assert_eq!(res.status.code(), Some(42), "{name} (opt={optimized}): {res:?}");
        }
    }

    // Zero divisor must error in MIR interpreter and fail contract verification before output.
    let div0_src = "fn bad_div(a: u64, b: u64) -> u64 ensures { result == 0 } { return a / b; }
                    fn main() -> u8 { return bad_div(10, 0) as u8; }";
    let div0_prog = front::parse_program(div0_src).unwrap();
    let div0_checked = check::typecheck_and_lower(&div0_prog).unwrap();
    assert!(mir::interpret_mir(&div0_checked.ops, 100_000).is_err());
    let div0_rt = tmp.join("div0.rt");
    let div0_bin = tmp.join("div0.bin");
    fs::write(&div0_rt, div0_src).unwrap();
    assert!(run(&["rmac".into(), "build".into(), div0_rt.display().to_string(), div0_bin.display().to_string()]).is_err());
    assert!(!div0_bin.exists());

    // Paired false theorem: 0 - 1 promising 0 must fail before creating output.
    let false_rt = tmp.join("false_sub.rt");
    let false_bin = tmp.join("false_sub.bin");
    fs::write(
        &false_rt,
        "fn lying_sub() -> u64 ensures { result == 0 } { return 0 - 1; }
         fn main() -> u8 { return lying_sub() as u8; }",
    )
    .unwrap();
    assert!(run(&["rmac".into(), "build".into(), false_rt.display().to_string(), false_bin.display().to_string()]).is_err());
    assert!(!false_bin.exists());
}

#[test]
#[ignore = "requires AnTT, the sibling Rattle checkout and macOS signing tools"]
fn rl01_nonzero_obligations_and_sentinels_plain_and_opt() {
    let tmp = std::env::temp_dir().join(format!("rmac-rl01-{}", std::process::id()));
    fs::create_dir(&tmp).unwrap();
    let _scratch = Scratch(tmp.clone());

    let bad_cases: &[(&str, &str, &str)] = &[
        (
            "u8_param_256",
            "fn need_nz_u8(x: u8) -> u8 requires { x != 0 } { return x; }
             fn main() -> u8 { return need_nz_u8(256); }",
            "call_main_0_req_0",
        ),
        (
            "nested_zero",
            "fn id(x: u64) -> u64 ensures { result == x } { return x; }
             fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
             fn main() -> u8 { return need_nz(id(0)) as u8; }",
            "call_main_0_req_0",
        ),
        (
            "branch_assign_zero",
            "fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
             fn f(flag: bool) -> u64 {
               let mut x: u64 = 1;
               if flag { x = 0; }
               return need_nz(x);
             }
             fn main() -> u8 { return f(true) as u8; }",
            "unavailable",
        ),
        (
            "branch_shadow_zero",
            "fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
             fn f(flag: bool, x: u64) -> u64 requires { x != 0 } {
               if flag { let x: u64 = 0; return need_nz(x); } else { return need_nz(x); }
             }
             fn main() -> u8 { return f(true, 5) as u8; }",
            "call_f_0_req_0",
        ),
        (
            "unsupported_unmodeled",
            "fn unmodeled(x: u64) -> u64 { return x; }
             fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
             fn main() -> u8 { return need_nz(unmodeled(1)) as u8; }",
            "not modeled",
        ),
    ];

    for (name, src, needle) in bad_cases {
        let rt = tmp.join(format!("{name}.rt"));
        fs::write(&rt, src).unwrap();
        for optimized in [false, true] {
            let tag = if optimized { "opt" } else { "plain" };
            let bin = tmp.join(format!("{name}-{tag}.bin"));
            let proof = tmp.join(format!("{name}-{tag}.antt"));
            fs::write(&bin, b"sentinel-bin").unwrap();
            fs::write(&proof, b"sentinel-proof").unwrap();
            let mut args = vec![
                "rmac".into(),
                "build".into(),
                rt.display().to_string(),
                bin.display().to_string(),
                "--checked-proof".into(),
                proof.display().to_string(),
            ];
            if optimized {
                args.push("--opt".into());
            }
            let err = run(&args).expect_err(&format!("{name}/{tag} must fail"));
            assert!(err.contains(needle), "{name}/{tag}: expected '{needle}' in: {err}");
            assert_eq!(fs::read(&bin).unwrap(), b"sentinel-bin", "{name}/{tag}: bin overwritten");
            assert_eq!(fs::read(&proof).unwrap(), b"sentinel-proof", "{name}/{tag}: proof overwritten");
        }
    }

    // Valid guarded counterpart + u8 call-arg narrowing agreement across all backends.
    let ok_cases: &[(&str, &str, u8)] = &[
        (
            "guarded_nz",
            "fn id(x: u64) -> u64 ensures { result == x } { return x; }
             fn need_nz(x: u64) -> u64 requires { x != 0 } { return x; }
             fn f(x: u64) -> u64 {
               if x != 0 { return need_nz(id(x)); } else { return 1; }
             }
             fn main() -> u8 { return f(5) as u8; }",
            5,
        ),
        (
            "u8_call_narrow_257",
            "fn id_u8(x: u8) -> u8 ensures { result == x } { return x; }
             fn main() -> u8 {
               if (id_u8(257) as u64) == 1 { return 42; } else { return 7; }
             }",
            42,
        ),
    ];

    for (name, src, expected) in ok_cases {
        let prog = front::parse_program(src).unwrap();
        let checked = check::typecheck_and_lower(&prog).unwrap();
        let (_, plain_code) = mir::interpret_mir(&checked.ops, 100_000).unwrap();
        let (_, opt_code) = mir::interpret_mir(&opt::optimize_mir(&checked.ops), 100_000).unwrap();
        assert_eq!(plain_code, *expected, "{name}: plain mir");
        assert_eq!(opt_code, *expected, "{name}: opt mir");

        let rt = tmp.join(format!("{name}.rt"));
        fs::write(&rt, src).unwrap();
        for optimized in [false, true] {
            let tag = if optimized { "opt" } else { "plain" };
            let bin = tmp.join(format!("{name}-{tag}.bin"));
            let proof = tmp.join(format!("{name}-{tag}.antt"));
            let mut args = vec![
                "rmac".into(),
                "build".into(),
                rt.display().to_string(),
                bin.display().to_string(),
                "--checked-proof".into(),
                proof.display().to_string(),
            ];
            if optimized {
                args.push("--opt".into());
            }
            assert_eq!(run(&args).unwrap(), 0, "{name}/{tag}: build failed");
            let res = sandbox::run_sandboxed(&bin).unwrap();
            assert_eq!(res.status.code(), Some(*expected as i32), "{name}/{tag}: {res:?}");
        }
    }
}
