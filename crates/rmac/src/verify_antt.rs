// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Cache only successful checks. Source checks never stand in for core checks.

use crate::cache::{has_verified_receipt, record_verified_receipt};
use crate::gc::compute_spec_digest;
use std::path::Path;
use std::process::Command;

#[derive(Clone, Copy)]
pub enum Check<'a> {
    Project,
    Core { name: &'a str, bin: &'a str },
    Source(&'a str),
}

impl<'a> Check<'a> {
    pub fn parse(args: &'a [String], core: Option<&'a str>) -> Result<Self, &'static str> {
        match args {
            [] => Ok(Self::Project),
            [flag, name] if flag == "--source" => Ok(Self::Source(name)),
            [name] if !name.is_empty() && !name.starts_with('-') => Ok(Self::Core {
                name,
                bin: core.filter(|s| !s.is_empty()).ok_or("named core check requires ANTT_CORE_BIN")?,
            }),
            _ => Err("expected [theorem] or --source RattleMac.module.name"),
        }
    }
}

pub struct VerifyProofsReport {
    pub digest: String,
    pub cache_hit: bool,
}

pub fn verify_project_proofs(
    root: &Path,
    cache_dir: &Path,
    antt_bin: &str,
    check: Check<'_>,
) -> Result<VerifyProofsReport, String> {
    let digest = compute_spec_digest(root)?;
    // NUL separates fields and keeps these keys out of the manual cache-record CLI.
    // Older project:* receipts could be written even when the core checker was skipped.
    let receipt = match check {
        Check::Project => format!("project\0{antt_bin}"),
        Check::Core { name, bin } => format!("core\0{antt_bin}\0{bin}\0{name}"),
        Check::Source(name) => format!("source\0{antt_bin}\0{name}"),
    };
    if has_verified_receipt(cache_dir, &digest, &receipt, b"") {
        return Ok(VerifyProofsReport { digest, cache_hit: true });
    }

    run_check(root, cache_dir, &digest, antt_bin, check)?;
    record_verified_receipt(cache_dir, &digest, &receipt, b"")?;
    Ok(VerifyProofsReport { digest, cache_hit: false })
}

#[cold]
fn run_check(
    root: &Path,
    cache_dir: &Path,
    digest: &str,
    antt_bin: &str,
    check: Check<'_>,
) -> Result<(), String> {
    let mut antt = Command::new(antt_bin);
    let mut core = None;
    match check {
        Check::Source(name) => {
            // Resolve only modules inside the spec tree covered by the digest.
            let (module, _) = name.strip_prefix("RattleMac.")
                .and_then(|n| n.rsplit_once('.'))
                .filter(|_| name.split('.').all(|s| !s.is_empty() &&
                    s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')))
                .ok_or("expected RattleMac.module.name")?;
            let file = root.join("specs").join(module.replace('.', "/")).with_extension("antt");
            antt.args(["type", "--no-cache", "-j", "1"]).arg(file).arg(name);
        }
        Check::Project => {
            antt.args(["check", "--no-cache", "-j", "1"]).arg(root);
        }
        Check::Core { name, bin } => {
            let cache = std::path::absolute(cache_dir).map_err(|e| e.to_string())?
                .join(digest).join("antt");
            std::fs::create_dir_all(&cache).map_err(|e| e.to_string())?;
            antt.args(["check", "-j", "1"]).arg(root).env("ANTT_CACHE_DIR", &cache);
            let mut cmd = Command::new(bin);
            cmd.args(["-j", "1", "--allow-native-ext", "nat", "--show", name]).arg(cache);
            core = Some(cmd);
        }
    }
    let status = antt.status().map_err(|e| format!("failed to invoke {antt_bin}: {e}"))?;
    if !status.success() {
        return Err(format!("antt failed with status {status}"));
    }
    if let Some(mut cmd) = core {
        let status = cmd.status().map_err(|e| format!("failed to invoke antt-core: {e}"))?;
        if !status.success() {
            return Err(format!("antt-core failed with status {status}"));
        }
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn only_successful_matching_checks_are_reused() {
        let root = std::env::temp_dir().join(format!("rmac-proof-{}", std::process::id()));
        let cache = root.join("cache");
        let spec = root.join("specs/test.antt");
        std::fs::create_dir(&root).unwrap();
        std::fs::create_dir(root.join("specs")).unwrap();
        std::fs::write(&spec, "first").unwrap();
        let digest = compute_spec_digest(&root).unwrap();
        record_verified_receipt(&cache, &digest, "project:all", digest.as_bytes()).unwrap();
        let run = |check| verify_project_proofs(&root, &cache, "/usr/bin/true", check);
        assert!(Check::parse(&["all".into()], None).is_err());
        assert!(verify_project_proofs(&root, &cache, "/usr/bin/false", Check::Project).is_err());
        assert!(!run(Check::Project).unwrap().cache_hit);
        assert!(run(Check::Project).unwrap().cache_hit);
        let checker = root.join("core");
        let core = Check::Core { name: "all", bin: checker.to_str().unwrap() };
        assert!(run(core).is_err());
        std::os::unix::fs::symlink("/usr/bin/false", &checker).unwrap();
        assert!(run(core).is_err());
        std::fs::remove_file(&checker).unwrap();
        std::os::unix::fs::symlink("/usr/bin/true", &checker).unwrap();
        assert!(!run(core).unwrap().cache_hit);
        assert!(run(core).unwrap().cache_hit);
        assert!(run(Check::Source("RattleMac...bad")).is_err());
        let src = Check::Source("RattleMac.test.all");
        assert!(!run(src).unwrap().cache_hit);
        assert!(run(src).unwrap().cache_hit);
        std::fs::write(&spec, "second").unwrap();
        assert!(!run(core).unwrap().cache_hit);
        assert!(!run(src).unwrap().cache_hit);
        std::fs::remove_dir_all(root).unwrap();
    }
}
