// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Per-function incremental proof receipt cache (zero deps, reuses `gc::Sha256`).
//!
//! Each entry keys on `sha256(spec_digest || "\0" || fn_name || "\0" || fn_payload)`.
//! Unchanged functions hit the cache directly without re-running proof checks.

use crate::gc::Sha256;
use std::fs;
use std::path::{Path, PathBuf};

pub fn fn_cache_key(spec_digest: &str, fn_name: &str, payload: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(spec_digest.as_bytes());
    h.update(b"\0");
    h.update(fn_name.as_bytes());
    h.update(b"\0");
    h.update(payload);
    h.finalize_hex()
}

fn receipt_path(cache_root: &Path, spec_digest: &str, key: &str) -> PathBuf {
    cache_root.join(spec_digest).join(format!("{key}.ok"))
}

pub fn has_verified_receipt(cache_root: &Path, spec_digest: &str, fn_name: &str, payload: &[u8]) -> bool {
    let key = fn_cache_key(spec_digest, fn_name, payload);
    let path = receipt_path(cache_root, spec_digest, &key);
    fs::read_to_string(path).ok().as_deref() == Some(key.as_str())
}

pub fn record_verified_receipt(
    cache_root: &Path,
    spec_digest: &str,
    fn_name: &str,
    payload: &[u8],
) -> Result<String, String> {
    let key = fn_cache_key(spec_digest, fn_name, payload);
    let path = receipt_path(cache_root, spec_digest, &key);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(&path, key.as_bytes()).map_err(|e| e.to_string())?;
    Ok(key)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receipt_hits_only_for_exact_spec_and_payload() {
        let tmp = std::env::temp_dir().join(format!("rmac_fn_cache_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let d1 = "1".repeat(64);
        let d2 = "2".repeat(64);

        assert!(!has_verified_receipt(&tmp, &d1, "add_exit", b"v1"));
        record_verified_receipt(&tmp, &d1, "add_exit", b"v1").unwrap();
        assert!(has_verified_receipt(&tmp, &d1, "add_exit", b"v1"));
        // Changing payload or spec digest invalidates the receipt immediately.
        assert!(!has_verified_receipt(&tmp, &d1, "add_exit", b"v2"));
        assert!(!has_verified_receipt(&tmp, &d2, "add_exit", b"v1"));
        assert!(!has_verified_receipt(&tmp, &d1, "other", b"v1"));
        let _ = fs::remove_dir_all(&tmp);
    }
}
