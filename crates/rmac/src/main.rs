// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

mod arm64;
mod cache;
mod gc;
mod macho;
mod mir;
mod opt;
mod sandbox;
mod verify_antt;

use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};

fn write_exec(path: &Path, bytes: &[u8], sign: bool) -> Result<(), String> {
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
        let status = Command::new("codesign")
            .args(["--force", "--options=runtime", "-s", "-"])
            .arg(path)
            .status()
            .map_err(|e| e.to_string())?;
        if !status.success() {
            return Err("codesign failed".to_string());
        }
    }
    Ok(())
}

fn run() -> Result<i32, String> {
    let args: Vec<String> = std::env::args().collect();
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
        Some("emit-fact5") => {
            let out = Path::new(args.get(2).ok_or("usage: rmac emit-fact5 <output> [proof.antt]")?);
            let lowered = mir::lower_mir_to_arm64(mir::FACT5_LOOP_DEMO)?;
            let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata)?;
            write_exec(out, &image, true)?;
            if let Some(proof_path) = args.get(3) {
                let p = Path::new(proof_path);
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                fs::write(p, mir::emit_mir_proof_antt("fact5", &lowered))
                    .map_err(|e| e.to_string())?;
                println!("emitted proof: {}", p.display());
            }
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some("emit-heap") => {
            let out = Path::new(args.get(2).ok_or("usage: rmac emit-heap <output> [proof.antt]")?);
            let opt_ops = opt::optimize_and_dce(mir::HEAP_ATOMIC_DEMO);
            let lowered = mir::lower_mir_to_arm64(&opt_ops)?;
            let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata)?;
            write_exec(out, &image, true)?;
            if let Some(proof_path) = args.get(3) {
                let p = Path::new(proof_path);
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                fs::write(p, mir::emit_mir_proof_antt("heap_atomic", &lowered))
                    .map_err(|e| e.to_string())?;
                println!("emitted proof: {}", p.display());
            }
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some("emit-add-exit") => {
            let out = Path::new(args.get(2).ok_or("usage: rmac emit-add-exit <output> [proof.antt]")?);
            let opt_ops = opt::optimize_and_dce(mir::ADD_EXIT_DEMO);
            let lowered = mir::lower_mir_to_arm64(&opt_ops)?;
            let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata)?;
            write_exec(out, &image, true)?;
            if let Some(proof_path) = args.get(3) {
                let p = Path::new(proof_path);
                if let Some(parent) = p.parent()
                    && !parent.as_os_str().is_empty()
                {
                    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                fs::write(p, mir::emit_mir_proof_antt("add_exit", &lowered))
                    .map_err(|e| e.to_string())?;
                println!("emitted proof: {}", p.display());
            }
            println!("emitted: {} ({} bytes, {} A64 words)", out.display(), image.len(), lowered.words.len());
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
            let root = Path::new(args.get(2).ok_or("usage: rmac verify-proofs <root> <cache_dir> [theorem]")?);
            let cache = Path::new(args.get(3).ok_or("usage: rmac verify-proofs <root> <cache_dir> [theorem]")?);
            let theorem = args.get(4).map(String::as_str);
            let antt_bin = std::env::var("ANTT_BIN").unwrap_or_else(|_| "antt".to_string());
            let core_bin = std::env::var("ANTT_CORE_BIN").ok();
            let rep = verify_antt::verify_project_proofs(root, cache, &antt_bin, core_bin.as_deref(), theorem)?;
            println!(
                "verified: cache_hit={} antt_ran={} core_ran={} digest={}",
                rep.cache_hit, rep.antt_ran, rep.core_ran, rep.digest
            );
            Ok(0)
        }
        Some("verify") => {
            let bin = Path::new(args.get(2).ok_or("usage: rmac verify <binary>")?);
            let raw = fs::read(bin).map_err(|e| e.to_string())?;
            let r = macho::inspect_macho(&raw)?;
            println!(
                "safe: {}\nmagic_ok: {}\narm64_ok: {}\npie_ok: {}\npagezero_ok: {}\nhas_code_signature: {}\nwx_violations: {:?}\nunaligned_segments: {:?}",
                r.safe, r.magic_ok, r.arm64_ok, r.pie_ok, r.pagezero_ok, r.has_code_signature, r.wx_violations, r.unaligned_segments
            );
            Ok(if r.safe { 0 } else { 1 })
        }
        _ => Err("usage: rmac <emit-exit|emit-write|emit-add-exit|emit-fact5|emit-heap|gc|cache-check|cache-record|verify-proofs|run-sandboxed|verify> ...".to_string()),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(0) => ExitCode::SUCCESS,
        Ok(code) => ExitCode::from(code as u8),
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}
