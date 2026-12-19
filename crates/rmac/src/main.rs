// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

mod arm64;
mod macho;

use std::fs;
use std::path::Path;
use std::process::ExitCode;

fn write_exec(path: &Path, bytes: &[u8]) -> Result<(), String> {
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
            write_exec(out, &image)?;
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
            write_exec(out, &image)?;
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some("emit-add-exit") => {
            let out = Path::new(args.get(2).ok_or("usage: rmac emit-add-exit <output>")?);
            let (code_bytes, rodata, _words) = arm64::build_add_exit_demo()?;
            let image = macho::build_macho_arm64(&code_bytes, &rodata)?;
            write_exec(out, &image)?;
            println!("emitted: {} ({} bytes)", out.display(), image.len());
            Ok(0)
        }
        Some("verify") => {
            let bin = Path::new(args.get(2).ok_or("usage: rmac verify <binary>")?);
            let raw = fs::read(bin).map_err(|e| e.to_string())?;
            let r = macho::inspect_macho(&raw)?;
            println!(
                "safe: {}\nmagic_ok: {}\narm64_ok: {}\nhas_code_signature: {}\nwx_violations: {:?}\nunaligned_segments: {:?}",
                r.safe, r.magic_ok, r.arm64_ok, r.has_code_signature, r.wx_violations, r.unaligned_segments
            );
            Ok(if r.safe { 0 } else { 1 })
        }
        _ => Err("usage: rmac <emit-exit|emit-write|emit-add-exit|verify> ...".to_string()),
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
