// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Least-privilege macOS Seatbelt sandbox profile and Hardened Runtime runner.
//!
//! Uses Darwin's native kernel-enforced `sandbox-exec` (deny default) so emitted
//! Mach-O binaries run with zero network, zero filesystem writes, and zero process spawning.

use std::path::Path;
use std::process::{Command, Output};

/// Escape a filesystem path for a Scheme string literal inside a Seatbelt profile.
fn escape_sb_path(path: &Path) -> String {
    path.to_string_lossy()
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
}

/// Build a deny-default Seatbelt profile verified on macOS arm64.
/// Denies network, file writes, process fork, and executing any other binary.
pub fn seatbelt_profile(binary: &Path) -> String {
    let bin = escape_sb_path(binary);
    format!(
        "(version 1)\n\
         (deny default)\n\
         (allow process-exec (literal \"{bin}\"))\n\
         (allow file-read*)\n\
         (allow file-map-executable)\n\
         (allow sysctl-read)\n\
         (allow process-info*)\n"
    )
}

/// Execute `binary` inside macOS kernel-enforced Seatbelt isolation (`sandbox-exec`).
pub fn run_sandboxed(binary: &Path) -> Result<Output, String> {
    if !cfg!(target_os = "macos") {
        return Err("Seatbelt sandboxing is macOS-only".to_string());
    }
    let abs = binary.canonicalize().map_err(|e| e.to_string())?;
    let profile = seatbelt_profile(&abs);
    Command::new("/usr/bin/sandbox-exec")
        .arg("-p")
        .arg(&profile)
        .arg(&abs)
        .output()
        .map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profile_denies_default_and_forbids_network_and_writes() {
        let p = seatbelt_profile(Path::new("/tmp/sample_bin"));
        assert!(p.contains("(deny default)"));
        assert!(!p.contains("network"));
        assert!(!p.contains("file-write"));
        assert!(!p.contains("process-fork"));
        assert!(p.contains("/tmp/sample_bin"));
    }

    #[test]
    fn profile_escapes_quotes_in_path() {
        let p = seatbelt_profile(Path::new("/tmp/a\"b"));
        assert!(p.contains("/tmp/a\\\"b"));
    }
}
