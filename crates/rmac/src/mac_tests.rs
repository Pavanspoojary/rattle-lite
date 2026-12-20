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
