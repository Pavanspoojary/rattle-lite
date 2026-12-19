// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Proof-verification driver integrating `cache.rs` receipts with `antt` / `antt-core`.
//!
//! Keeps `rmac` zero-dependency and ~550 KB while avoiding redundant proof checking
//! when `spec_digest` matches an existing verified receipt.

use crate::cache::{has_verified_receipt, record_verified_receipt};
use crate::gc::compute_spec_digest;
use std::path::Path;
use std::process::Command;

pub struct VerifyProofsReport {
    pub digest: String,
    pub cache_hit: bool,
    pub antt_ran: bool,
    pub core_ran: bool,
}

pub fn verify_project_proofs(
    root: &Path,
    cache_dir: &Path,
    antt_bin: &str,
    core_bin: Option<&str>,
    theorem: Option<&str>,
) -> Result<VerifyProofsReport, String> {
    let digest = compute_spec_digest(root)?;
    let receipt_name = match theorem {
        Some(t) => format!("project:{t}"),
        None => "project:all".to_string(),
    };
    if has_verified_receipt(cache_dir, &digest, &receipt_name, digest.as_bytes()) {
        return Ok(VerifyProofsReport {
            digest,
            cache_hit: true,
            antt_ran: false,
            core_ran: false,
        });
    }

    let antt_cache = cache_dir.join(&digest).join("antt");
    std::fs::create_dir_all(&antt_cache).map_err(|e| e.to_string())?;
    let status = Command::new(antt_bin)
        .args(["check", "-j", "2"])
        .arg(root)
        .env("ANTT_CACHE_DIR", &antt_cache)
        .status()
        .map_err(|e| format!("failed to invoke antt ({antt_bin}): {e}"))?;
    if !status.success() {
        return Err(format!("antt check failed with status {status}"));
    }

    let mut core_ran = false;
    if let (Some(core), Some(thm)) = (core_bin, theorem) {
        let cstatus = Command::new(core)
            .args(["--allow-native-ext", "nat", "--show", thm])
            .arg(&antt_cache)
            .status()
            .map_err(|e| format!("failed to invoke antt-core ({core}): {e}"))?;
        if !cstatus.success() {
            return Err(format!("antt-core failed for {thm} with status {cstatus}"));
        }
        core_ran = true;
    }

    record_verified_receipt(cache_dir, &digest, &receipt_name, digest.as_bytes())?;
    Ok(VerifyProofsReport {
        digest,
        cache_hit: false,
        antt_ran: true,
        core_ran,
    })
}
