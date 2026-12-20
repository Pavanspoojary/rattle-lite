// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

mod arm64;
mod cache;
mod check;
mod checked_proof;
mod contracts;
mod front;
mod gc;
mod macho;
mod mir;
mod opt;
mod sandbox;
mod verify_antt;

use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};

fn write_exec_with_id(
    path: &Path,
    bytes: &[u8],
    sign: bool,
    identifier: Option<&str>,
) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(path, bytes).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    }
    if sign && cfg!(target_os = "macos") {
        let mut cmd = Command::new("codesign");
        cmd.args(["--force", "--options=runtime", "-s", "-"]);
        if let Some(id) = identifier {
            cmd.args(["-i", id]);
        }
        let status = cmd.arg(path).status().map_err(|e| e.to_string())?;
        if !status.success() {
            return Err("codesign failed".to_string());
        }
    }
    Ok(())
}

fn write_exec(path: &Path, bytes: &[u8], sign: bool) -> Result<(), String> {
    write_exec_with_id(path, bytes, sign, None)
}

fn run(args: &[String]) -> Result<i32, String> {
    match args.get(1).map(String::as_str) {
        Some("emit-exit") => {
            let code: u16 = args
                .get(2)
                .ok_or("usage: rmac emit-exit <code> <output>")?
                .parse()
                .map_err(|e| format!("bad exit code: {e}"))?;
            let out = Path::new(args.get(3).ok_or("usage: rmac emit-exit <code> <output>")?);
            let code_bytes = arm64::build_exit_program(code)?;
            let image = macho::build_macho_arm64(&code_bytes, &[])?;
            write_exec(out, &image, true)?;
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some("emit-write") => {
            let msg = args.get(2).ok_or("usage: rmac emit-write <msg> <output>")?;
            let out = Path::new(args.get(3).ok_or("usage: rmac emit-write <msg> <output>")?);
            let mut payload = msg.as_bytes().to_vec();
            payload.push(b'\n');
            let (code_bytes, rodata) = arm64::build_write_and_exit_program(&payload, 0)?;
            let image = macho::build_macho_arm64(&code_bytes, &rodata)?;
            write_exec(out, &image, true)?;
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some(cmd @ ("emit-fact5" | "emit-heap" | "emit-add-exit")) => {
            let out = Path::new(args.get(2).ok_or("expected <output> [proof.antt]")?);
            let (module, ops) = match cmd {
                "emit-fact5" => ("fact5", mir::FACT5_LOOP_DEMO),
                "emit-heap" => ("heap_atomic", mir::HEAP_ATOMIC_DEMO),
                _ => ("add_exit", mir::ADD_EXIT_DEMO),
            };
            let lowered = if cmd == "emit-fact5" {
                mir::lower_mir_to_arm64(ops)?
            } else {
                mir::lower_mir_to_arm64(&opt::optimize_and_dce(ops))?
            };
            let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata)?;
            write_exec(out, &image, true)?;
            if let Some(proof_path) = args.get(3) {
                let p = Path::new(proof_path);
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                fs::write(p, mir::emit_mir_proof_antt(module, &lowered))
                    .map_err(|e| e.to_string())?;
                println!("emitted proof source (unchecked): {}", p.display());
            }
            if cmd == "emit-add-exit" {
                println!("emitted: {} ({} bytes, {} A64 words)", out.display(), image.len(), lowered.words.len());
            } else {
                println!("emitted: {} ({} bytes)", out.display(), image.len());
            }
            Ok(0)
        }
        Some("gc") => {
            let cache = Path::new(args.get(2).ok_or("usage: rmac gc <cache_dir> [root]")?);
            let root = args.get(3).map(Path::new).unwrap_or_else(|| Path::new("."));
            let digest = gc::compute_spec_digest(root)?;
            let (count, bytes) = gc::prune_cache(cache, Some(&digest))?;
            println!("pruned: {count} entries ({bytes} bytes) | active_digest: {digest}");
            Ok(0)
        }
        Some("cache-check") => {
            let cache = Path::new(args.get(2).ok_or("usage: rmac cache-check <cache_dir> <root> <fn_name> <payload>")?);
            let root = Path::new(args.get(3).ok_or("usage: rmac cache-check <cache_dir> <root> <fn_name> <payload>")?);
            let fn_name = args.get(4).ok_or("usage: rmac cache-check <cache_dir> <root> <fn_name> <payload>")?;
            let payload = args.get(5).ok_or("usage: rmac cache-check <cache_dir> <root> <fn_name> <payload>")?;
            let digest = gc::compute_spec_digest(root)?;
            if cache::has_verified_receipt(cache, &digest, fn_name, payload.as_bytes()) {
                println!("hit: {fn_name} (skip re-prove)");
                Ok(0)
            } else {
                println!("miss: {fn_name}");
                Ok(1)
            }
        }
        Some("cache-record") => {
            let cache = Path::new(args.get(2).ok_or("usage: rmac cache-record <cache_dir> <root> <fn_name> <payload>")?);
            let root = Path::new(args.get(3).ok_or("usage: rmac cache-record <cache_dir> <root> <fn_name> <payload>")?);
            let fn_name = args.get(4).ok_or("usage: rmac cache-record <cache_dir> <root> <fn_name> <payload>")?;
            let payload = args.get(5).ok_or("usage: rmac cache-record <cache_dir> <root> <fn_name> <payload>")?;
            let digest = gc::compute_spec_digest(root)?;
            let key = cache::record_verified_receipt(cache, &digest, fn_name, payload.as_bytes())?;
            println!("recorded: {fn_name} ({key})");
            Ok(0)
        }
        Some("run-sandboxed") => {
            let bin = Path::new(args.get(2).ok_or("usage: rmac run-sandboxed <binary>")?);
            let out = sandbox::run_sandboxed(bin)?;
            use std::io::Write;
            std::io::stdout().write_all(&out.stdout).map_err(|e| e.to_string())?;
            std::io::stderr().write_all(&out.stderr).map_err(|e| e.to_string())?;
            Ok(out.status.code().unwrap_or(1))
        }
        Some("verify-proofs") => {
            let root = Path::new(args.get(2).ok_or("usage: rmac verify-proofs <root> <cache_dir> [theorem | --source name]")?);
            let cache = Path::new(args.get(3).ok_or("usage: rmac verify-proofs <root> <cache_dir> [theorem | --source name]")?);
            use verify_antt::Check;
            let antt_bin = std::env::var("ANTT_BIN").unwrap_or_else(|_| "antt".to_string());
            let core_bin = std::env::var("ANTT_CORE_BIN").ok();
            let check = Check::parse(&args[4..], core_bin.as_deref())?;
            let rep = verify_antt::verify_project_proofs(root, cache, &antt_bin, check)?;
            let scope = match check {
                Check::Project => "project",
                Check::Core { .. } => "project+core",
                Check::Source(_) => "source",
            };
            println!(
                "verified: cache_hit={} antt_ran={} core_ran={} digest={} scope={scope}",
                rep.cache_hit, !rep.cache_hit, !rep.cache_hit && matches!(check, Check::Core { .. }), rep.digest
            );
            Ok(0)
        }
        Some("build") => {
            let src_path = Path::new(args.get(2).ok_or("usage: rmac build <program.rt> <output> [--emit-proof <file.antt> | --checked-proof <file.antt>] [--stdlib <dir>] [--opt]")?);
            let out = Path::new(args.get(3).ok_or("usage: rmac build <program.rt> <output> [--emit-proof <file.antt> | --checked-proof <file.antt>] [--stdlib <dir>] [--opt]")?);
            let mut proof_path: Option<String> = None;
            let mut checked_proof_path: Option<String> = None;
            let mut stdlib_dir: Option<String> = None;
            let mut use_opt = false;
            let mut i = 4usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--emit-proof" => {
                        proof_path = Some(args.get(i + 1).ok_or("--emit-proof requires a path")?.clone());
                        i += 2;
                    }
                    "--checked-proof" => {
                        checked_proof_path = Some(args.get(i + 1).ok_or("--checked-proof requires a path")?.clone());
                        i += 2;
                    }
                    "--stdlib" => {
                        stdlib_dir = Some(args.get(i + 1).ok_or("--stdlib requires a directory")?.clone());
                        i += 2;
                    }
                    "--opt" => {
                        use_opt = true;
                        i += 1;
                    }
                    other => return Err(format!("unknown flag for build: {other}")),
                }
            }
            if proof_path.is_some() && checked_proof_path.is_some() {
                return Err("use either --emit-proof (unchecked) or --checked-proof, not both".to_string());
            }
            if let Some(ref pp) = proof_path {
                checked_proof::check_non_overlapping(out, Path::new(pp))?;
            }
            if let Some(ref cp) = checked_proof_path {
                checked_proof::check_non_overlapping(out, Path::new(cp))?;
            }
            let src = fs::read_to_string(src_path).map_err(|e| format!("failed reading {}: {e}", src_path.display()))?;
            let user_prog = front::parse_program(&src)?;

            let mut stdlibs = Vec::new();
            let candidate_dir = stdlib_dir.as_deref().map(Path::new).map(Path::to_path_buf).or_else(|| {
                let p = Path::new("stdlib");
                if p.is_dir() {
                    return Some(p.to_path_buf());
                }
                src_path.parent().and_then(|par| {
                    let alt = par.join("../stdlib");
                    if alt.is_dir() { Some(alt) } else { None }
                })
            });
            if let Some(dir) = candidate_dir {
                for name in ["core.rt", "alloc.rt", "io.rt"] {
                    let f = dir.join(name);
                    if f.is_file() {
                        let lib_src = fs::read_to_string(&f).map_err(|e| format!("failed reading {}: {e}", f.display()))?;
                        stdlibs.push(front::parse_program(&lib_src)?);
                    }
                }
            }

            let merged = check::merge_reachable_stdlib(user_prog, stdlibs);
            let checked = check::typecheck_and_lower(&merged)?;
            let verified_contracts = contracts::verify_contracts(&merged)?;
            let final_ops = if use_opt {
                opt::optimize_and_dce(&checked.ops)
            } else {
                checked.ops
            };
            let lowered = mir::lower_mir_to_arm64(&final_ops)?;
            let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata)?;
            let format_proof = || {
                let mut antt = mir::emit_mir_proof_antt(
                    src_path.file_stem().and_then(|s| s.to_str()).unwrap_or("rt_program"),
                    &lowered,
                );
                if let contracts::ContractOutcome::Checked(vc) = &verified_contracts {
                    antt.push_str(&format!(
                        "\n-- contracts verified by AnTT (modular u64/u8 model): {} obligation(s)\n",
                        vc.obligations
                    ));
                    for thm in &vc.theorems {
                        antt.push_str("--   proved: ");
                        antt.push_str(thm);
                        antt.push('\n');
                    }
                } else if matches!(verified_contracts, contracts::ContractOutcome::ZeroObligations) {
                    antt.push_str("\n-- contracts: clauses present, 0 reachable obligations checked\n");
                }
                antt
            };
            if let Some(cp) = checked_proof_path {
                let antt = format_proof();
                let decls = checked_proof::expected_structural_decls(&lowered);
                let rep = checked_proof::stage_check_and_publish(
                    &image,
                    &antt,
                    &decls,
                    out,
                    Path::new(&cp),
                    true,
                )?;
                println!(
                    "structural proof checked by AnTT: {} declaration(s) ({} words matched code range)",
                    rep.proof_decls, rep.matched_words
                );
                println!("macho layout: safe={}", rep.macho_safe);
                println!("signature: valid={}", rep.signature_valid);
            } else {
                write_exec(out, &image, true)?;
                if let Some(pp) = proof_path {
                    let p = Path::new(&pp);
                    if let Some(parent) = p.parent()
                        && !parent.as_os_str().is_empty()
                    {
                        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                    }
                    fs::write(p, format_proof()).map_err(|e| e.to_string())?;
                    println!("emitted proof source (unchecked): {}", p.display());
                }
            }
            match &verified_contracts {
                contracts::ContractOutcome::Checked(vc) => {
                    println!("contracts verified by AnTT: {} obligation(s)", vc.obligations);
                }
                contracts::ContractOutcome::ZeroObligations => {
                    println!("contracts: clauses present, 0 reachable obligations checked");
                }
                contracts::ContractOutcome::NoClauses => {}
            }
            println!(
                "built: {} ({} bytes, {} A64 words, {} fns)",
                out.display(),
                image.len(),
                lowered.words.len(),
                lowered.fn_frames.len()
            );
            Ok(0)
        }
        Some("verify") => {
            let bin = Path::new(args.get(2).ok_or("usage: rmac verify <binary>")?);
            let raw = fs::read(bin).map_err(|e| e.to_string())?;
            let r = macho::inspect_macho(&raw)?;
            println!(
                "safe: {}\nscope: Mach-O layout only\nsignature_validity: unchecked\nmagic_ok: {}\narm64_ok: {}\npie_ok: {}\npagezero_ok: {}\nhas_code_signature: {}\nwx_violations: {:?}\nunaligned_segments: {:?}",
                r.safe, r.magic_ok, r.arm64_ok, r.pie_ok, r.pagezero_ok, r.has_code_signature, r.wx_violations, r.unaligned_segments
            );
            Ok(if r.safe { 0 } else { 1 })
        }
        _ => Err("usage: rmac <build|emit-exit|emit-write|emit-add-exit|emit-fact5|emit-heap|gc|cache-check|cache-record|verify-proofs|run-sandboxed|verify> ...".to_string()),
    }
}

fn main() -> ExitCode {
    match run(&std::env::args().collect::<Vec<_>>()) {
        Ok(0) => ExitCode::SUCCESS,
        Ok(code) => ExitCode::from(code as u8),
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
#[test]
fn signed_fib_matches_mir_and_emitted_instructions() {
    let src = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/fib.rt");
    let program = front::parse_program(&fs::read_to_string(src).unwrap()).unwrap();
    let checked = check::typecheck_and_lower(&program).unwrap();
    let dir = std::env::temp_dir().join(format!("rmac-fib-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    for optimized in [false, true] {
        let bin = dir.join(if optimized { "optimized" } else { "plain" });
        let mut args = vec!["rmac".into(), "build".into(), src.into(), bin.to_str().unwrap().into()];
        let folded;
        let ops = if optimized {
            args.push("--opt".into());
            folded = opt::optimize_and_dce(&checked.ops);
            &folded
        } else {
            &checked.ops
        };
        let (stdout, status) = mir::interpret_mir(ops, 100_000).unwrap();
        assert_eq!(stdout, b"fib10-ok\n");
        assert_eq!(status, 55);
        assert_eq!(run(&args).unwrap(), 0);
        assert!(Command::new("/usr/bin/codesign").args(["--verify", "--strict"])
            .arg(&bin).status().unwrap().success());
        let image = fs::read(&bin).unwrap();
        assert!(macho::inspect_macho(&image).unwrap().safe);
        let lowered = mir::lower_mir_to_arm64(ops).unwrap();
        // LC_MAIN points to the first instruction in rmac's thin Mach-O images.
        let start = macho::entry_offset(&image);
        assert_eq!(&image[start..start + lowered.code.len()], lowered.code);
        let native = Command::new(&bin).output().unwrap();
        assert_eq!(native.stdout, stdout);
        assert_eq!(native.status.code(), Some(i32::from(status)));
        fs::remove_file(bin).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod mac_tests;
