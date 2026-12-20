// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Stage, kernel-check, verify Mach-O code-range + signature, and publish
//! a signed Mach-O binary alongside its generated structural AnTT proof source
//! with rollback on handled errors (two renames do not provide crash atomicity).

use crate::{contracts, macho, mir};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

struct ScratchDir(PathBuf);

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct TempFile(PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        if fs::symlink_metadata(&self.0).is_ok() {
            let _ = fs::remove_file(&self.0);
        }
    }
}

pub(crate) struct CheckedReport {
    pub(crate) proof_decls: usize,
    pub(crate) matched_words: usize,
    pub(crate) macho_safe: bool,
    pub(crate) signature_valid: bool,
}

fn unique_suffix() -> String {
    let ns = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    format!("{}-{ns}", std::process::id())
}

fn file_id(path: &Path) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::metadata(path).ok()?;
        Some((meta.dev(), meta.ino()))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        None
    }
}

fn symlink_id(path: &Path) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::symlink_metadata(path).ok()?;
        Some((meta.dev(), meta.ino()))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        None
    }
}

fn toggle_first_ascii_letter(name: &str) -> Option<String> {
    let mut chars = name.chars();
    let mut out = String::with_capacity(name.len());
    let mut toggled = false;
    for ch in chars.by_ref() {
        if !toggled && ch.is_ascii_alphabetic() {
            toggled = true;
            if ch.is_ascii_lowercase() {
                out.push(ch.to_ascii_uppercase());
            } else {
                out.push(ch.to_ascii_lowercase());
            }
        } else {
            out.push(ch);
        }
    }
    toggled.then_some(out)
}

fn is_case_alias_entry(dir: &Path, name: &std::ffi::OsStr) -> bool {
    let Some(s) = name.to_str() else {
        return false;
    };
    let Some(alt) = toggle_first_ascii_letter(s) else {
        return false;
    };
    let p = dir.join(name);
    let q = dir.join(alt);
    matches!((symlink_id(&p), symlink_id(&q)), (Some(a), Some(b)) if a == b)
}

/// Probes whether the volume backing `dir` folds ASCII case without assuming global macOS behavior.
fn dir_is_case_insensitive(dir: &Path, probe_file: Option<&Path>) -> bool {
    if let Some(pf) = probe_file
        && let (Some(parent), Some(name)) = (pf.parent(), pf.file_name())
        && is_case_alias_entry(parent, name)
    {
        return true;
    }
    let Some(target_dev) = symlink_id(dir).map(|(d, _)| d) else {
        return false;
    };
    if let Ok(rd) = fs::read_dir(dir) {
        for entry in rd.flatten() {
            if is_case_alias_entry(dir, &entry.file_name()) {
                return true;
            }
        }
    }
    let mut cur = Some(dir);
    while let Some(d) = cur {
        if symlink_id(d).map(|(dev, _)| dev) != Some(target_dev) {
            break;
        }
        if let (Some(parent), Some(name)) = (d.parent(), d.file_name())
            && is_case_alias_entry(parent, name)
        {
            return true;
        }
        cur = d.parent();
    }
    false
}

/// Resolves `path` across existing symlinks (including dangling final symlinks) and
/// collapses `.` / `..` through absent parent directories without creating them.
fn normalize_path(path: &Path) -> Result<PathBuf, String> {
    use std::collections::VecDeque;
    use std::path::Component;

    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(path)
    };
    let mut pending: VecDeque<std::ffi::OsString> = abs
        .components()
        .filter_map(|c| match c {
            Component::RootDir => None,
            Component::CurDir => Some(std::ffi::OsString::from(".")),
            Component::ParentDir => Some(std::ffi::OsString::from("..")),
            Component::Normal(s) => Some(s.to_os_string()),
            Component::Prefix(p) => Some(p.as_os_str().to_os_string()),
        })
        .collect();
    let mut cur = PathBuf::from("/");
    let mut missing_tail: Vec<std::ffi::OsString> = Vec::new();
    let mut hops = 0usize;

    while let Some(comp) = pending.pop_front() {
        if comp == "." {
            continue;
        }
        if comp == ".." {
            if !missing_tail.is_empty() {
                missing_tail.pop();
            } else {
                cur.pop();
            }
            continue;
        }
        if !missing_tail.is_empty() {
            missing_tail.push(comp);
            continue;
        }
        let next = cur.join(&comp);
        match fs::symlink_metadata(&next) {
            Ok(meta) if meta.file_type().is_symlink() => {
                hops += 1;
                if hops > 32 {
                    return Err(format!("symlink loop resolving {}", path.display()));
                }
                let target = fs::read_link(&next)
                    .map_err(|e| format!("failed reading symlink {}: {e}", next.display()))?;
                if target.is_absolute() {
                    cur = PathBuf::from("/");
                }
                let mut rest = Vec::new();
                for tc in target.components() {
                    match tc {
                        Component::RootDir => {}
                        Component::CurDir => rest.push(std::ffi::OsString::from(".")),
                        Component::ParentDir => rest.push(std::ffi::OsString::from("..")),
                        Component::Normal(s) => rest.push(s.to_os_string()),
                        Component::Prefix(p) => rest.push(p.as_os_str().to_os_string()),
                    }
                }
                for item in rest.into_iter().rev() {
                    pending.push_front(item);
                }
            }
            Ok(_) => {
                cur = fs::canonicalize(&next)
                    .map_err(|e| format!("failed resolving {}: {e}", next.display()))?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                missing_tail.push(comp);
            }
            Err(e) => {
                return Err(format!("failed inspecting {}: {e}", next.display()));
            }
        }
    }

    for part in missing_tail {
        cur.push(part);
    }
    if cur.file_name().is_none() {
        return Err(format!("output path has no file name: {}", path.display()));
    }
    Ok(cur)
}

fn nearest_existing_dir(path: &Path) -> Option<PathBuf> {
    let mut cur = path.parent();
    while let Some(d) = cur {
        if d.is_dir() {
            return Some(d.to_path_buf());
        }
        cur = d.parent();
    }
    None
}

fn paths_alias_case_insensitive(a: &Path, b: &Path, probe_file: Option<&Path>) -> bool {
    let ac: Vec<&std::ffi::OsStr> = a.iter().collect();
    let bc: Vec<&std::ffi::OsStr> = b.iter().collect();
    if ac.len() != bc.len() {
        return false;
    }
    let mut differs_only_in_case = false;
    for (x, y) in ac.iter().zip(bc.iter()) {
        if x == y {
            continue;
        }
        match (x.to_str(), y.to_str()) {
            (Some(xs), Some(ys)) if xs.eq_ignore_ascii_case(ys) => {
                differs_only_in_case = true;
            }
            _ => return false,
        }
    }
    if !differs_only_in_case {
        return false;
    }
    nearest_existing_dir(a)
        .or_else(|| nearest_existing_dir(b))
        .is_some_and(|dir| dir_is_case_insensitive(&dir, probe_file))
}

fn check_non_overlapping_with_probe(
    a_path: &Path,
    b_path: &Path,
    label: &str,
    probe_file: Option<&Path>,
) -> Result<(), String> {
    let a = normalize_path(a_path)?;
    let b = normalize_path(b_path)?;
    if a == b {
        return Err(format!(
            "{label} overlap: {} and {}",
            a_path.display(),
            b_path.display()
        ));
    }
    // Check inode equality for hard links and existing symlinks pointing to the same file.
    if let (Some(ai), Some(bi)) = (file_id(&a), file_id(&b))
        && ai == bi
    {
        return Err(format!(
            "{label} overlap (same file inode): {} and {}",
            a_path.display(),
            b_path.display()
        ));
    }
    if let (Some(ai), Some(bi)) = (file_id(a_path), file_id(b_path))
        && ai == bi
    {
        return Err(format!(
            "{label} overlap (same file inode): {} and {}",
            a_path.display(),
            b_path.display()
        ));
    }
    if paths_alias_case_insensitive(&a, &b, probe_file) {
        return Err(format!(
            "{label} overlap (case-insensitive alias): {} and {}",
            a_path.display(),
            b_path.display()
        ));
    }
    Ok(())
}

pub(crate) fn check_non_overlapping(bin_dst: &Path, proof_dst: &Path) -> Result<(), String> {
    check_non_overlapping_with_probe(bin_dst, proof_dst, "output paths", None)
}

pub(crate) fn check_distinct_build_paths(
    src_path: &Path,
    bin_dst: &Path,
    proof_dst: Option<&Path>,
) -> Result<(), String> {
    check_non_overlapping_with_probe(src_path, bin_dst, "source and binary output paths", None)?;
    if let Some(p) = proof_dst {
        check_non_overlapping_with_probe(src_path, p, "source and proof output paths", None)?;
        check_non_overlapping_with_probe(bin_dst, p, "output paths", None)?;
    }
    Ok(())
}

pub(crate) fn expected_structural_decls(lowered: &mir::LoweredMir) -> Vec<String> {
    let mut decls = vec![
        "emitted_words".to_string(),
        "fixed_width_a64".to_string(),
        "frame_sp_aligned".to_string(),
    ];
    for &(fn_id, _) in &lowered.fn_frames {
        decls.push(format!("frame_fn{fn_id}_sp_aligned"));
    }
    for r in &lowered.used_regs {
        decls.push(format!("reg_x{r}_safe"));
    }
    for name in &lowered.syscalls {
        decls.push(format!("call_{name}_allowed"));
    }
    decls
}

pub(crate) fn parse_emitted_words(proof_text: &str) -> Result<Vec<u32>, String> {
    let mut found: Option<&str> = None;
    for line in proof_text.lines() {
        if let Some(rest) = line.strip_prefix("emitted_words = ") {
            if found.is_some() {
                return Err("duplicate emitted_words definition in proof source".to_string());
            }
            found = Some(rest.trim());
        }
    }
    let rhs = found.ok_or("missing emitted_words definition in proof source")?;
    let mut words = Vec::new();
    for part in rhs.split('∷') {
        let tok = part.trim();
        if tok == "[]" {
            return Ok(words);
        }
        let w: u32 = tok
            .parse()
            .map_err(|e| format!("invalid emitted_words entry '{tok}': {e}"))?;
        words.push(w);
    }
    Err("emitted_words list missing terminating '[]'".to_string())
}

pub(crate) fn verify_words_match_image(proof_text: &str, image: &[u8]) -> Result<usize, String> {
    let words = parse_emitted_words(proof_text)?;
    let bytes = crate::arm64::words_to_le_bytes(&words);
    let entry = macho::entry_offset(image);
    let end = entry
        .checked_add(bytes.len())
        .ok_or("emitted_words length overflow")?;
    if end > image.len() {
        return Err(format!(
            "Mach-O image truncated: expected code range {entry}..{end}, image length {}",
            image.len()
        ));
    }
    let actual = &image[entry..end];
    if actual != bytes.as_slice() {
        return Err(format!(
            "emitted_words mismatch against signed Mach-O code range {entry}..{end}"
        ));
    }
    Ok(words.len())
}

pub(crate) fn verify_codesign(path: &Path) -> Result<(), String> {
    if !cfg!(target_os = "macos") {
        return Err("codesign verification requires macOS".to_string());
    }
    let out = Command::new("/usr/bin/codesign")
        .args(["--verify", "--strict"])
        .arg(path)
        .output()
        .map_err(|e| format!("failed launching codesign: {e}"))?;
    if !out.status.success() {
        let msg = String::from_utf8_lossy(&out.stderr);
        return Err(format!("codesign verification failed: {}", msg.trim()));
    }
    Ok(())
}

pub(crate) fn check_proof_in_isolated_project(
    proof_text: &str,
    expected_decls: &[String],
) -> Result<(), String> {
    let (antt, rattle) = contracts::find_antt_and_rattle()?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map_err(|e| format!("failed locating rattle-lite root: {e}"))?;
    let tmp = std::env::temp_dir().join(format!("rmac-checked-proof-{}", unique_suffix()));
    let proj = tmp.join("project");
    fs::create_dir_all(&proj).map_err(|e| format!("failed creating isolated project: {e}"))?;
    let _guard = ScratchDir(tmp.clone());

    std::os::unix::fs::symlink(&rattle, tmp.join("rattle"))
        .map_err(|e| format!("failed linking sibling rattle checkout: {e}"))?;
    let cp = Command::new("/bin/cp")
        .current_dir(&root)
        .args(["-Rc", "specs", "antt-project.json"])
        .arg(&proj)
        .status()
        .map_err(|e| format!("failed copying specs for isolated check: {e}"))?;
    if !cp.success() {
        return Err("failed cloning specs into isolated AnTT project".to_string());
    }
    let specs = proj.join("specs");
    let mut lib = fs::OpenOptions::new()
        .append(true)
        .open(specs.join("Lib.antt"))
        .map_err(|e| format!("failed opening isolated Lib.antt: {e}"))?;
    writeln!(lib, "\npub mod CheckedGenerated")
        .map_err(|e| format!("failed updating isolated Lib.antt: {e}"))?;
    let proof_file = specs.join("CheckedGenerated.antt");
    fs::write(&proof_file, proof_text)
        .map_err(|e| format!("failed writing staged proof source: {e}"))?;

    let out = Command::new(&antt)
        .current_dir(&proj)
        .args(["report", "--no-cache"])
        .arg(&proof_file)
        .output()
        .map_err(|e| format!("failed launching antt at {}: {e}", antt.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    contracts::validate_single_report(
        out.status.success(),
        &stdout,
        &stderr,
        "RattleMac.CheckedGenerated",
        Some(expected_decls),
    )
    .map_err(|e| format!("structural proof check failed: {e}"))
}

fn sibling_temp(dst: &Path, tag: &str) -> Result<PathBuf, String> {
    let parent = dst
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let name = dst
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("invalid output filename: {}", dst.display()))?;
    Ok(parent.join(format!(".{name}.{tag}.{}", unique_suffix())))
}

trait PublishOps {
    fn entry_exists(&self, path: &Path) -> bool;
    fn is_dir(&self, path: &Path) -> bool;
    fn rename(&self, from: &Path, to: &Path) -> std::io::Result<()>;
    fn remove_file(&self, path: &Path) -> std::io::Result<()>;
}

struct FsPublishOps;

impl PublishOps for FsPublishOps {
    fn entry_exists(&self, path: &Path) -> bool {
        fs::symlink_metadata(path).is_ok()
    }
    fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }
    fn rename(&self, from: &Path, to: &Path) -> std::io::Result<()> {
        fs::rename(from, to)
    }
    fn remove_file(&self, path: &Path) -> std::io::Result<()> {
        fs::remove_file(path)
    }
}

fn format_recovery_err(
    primary: String,
    recovery_errors: Vec<String>,
    surviving_backups: Vec<String>,
) -> String {
    if recovery_errors.is_empty() {
        return primary;
    }
    let mut msg = format!("{primary}; rollback incomplete: {}", recovery_errors.join("; "));
    if !surviving_backups.is_empty() {
        msg.push_str(&format!("; surviving backup(s): {}", surviving_backups.join(", ")));
    }
    msg
}

fn rollback_binary(
    ops: &dyn PublishOps,
    bin_bak: Option<&Path>,
    bin_dst: &Path,
    recovery_errors: &mut Vec<String>,
    surviving_backups: &mut Vec<String>,
) {
    if let Some(bak) = bin_bak {
        if let Err(re) = ops.rename(bak, bin_dst) {
            recovery_errors.push(format!("failed restoring binary {} from {}: {re}", bin_dst.display(), bak.display()));
            surviving_backups.push(bak.display().to_string());
        }
    } else if ops.entry_exists(bin_dst)
        && let Err(re) = ops.remove_file(bin_dst)
    {
        recovery_errors.push(format!("failed removing newly created binary {}: {re}", bin_dst.display()));
    }
}

fn publish_pair_with(
    ops: &dyn PublishOps,
    staged_bin: &Path,
    bin_dst: &Path,
    staged_proof: &Path,
    proof_dst: &Path,
) -> Result<(), String> {
    if ops.is_dir(bin_dst) {
        return Err(format!("binary destination is a directory: {}", bin_dst.display()));
    }
    if ops.is_dir(proof_dst) {
        return Err(format!("proof destination is a directory: {}", proof_dst.display()));
    }
    let bin_bak = if ops.entry_exists(bin_dst) {
        Some(sibling_temp(bin_dst, "rmac-bak")?)
    } else {
        None
    };
    let proof_bak = if ops.entry_exists(proof_dst) {
        Some(sibling_temp(proof_dst, "rmac-bak")?)
    } else {
        None
    };

    if let Some(ref bak) = bin_bak {
        ops.rename(bin_dst, bak)
            .map_err(|e| format!("failed backing up {}: {e}", bin_dst.display()))?;
    }
    if let Err(e) = ops.rename(staged_bin, bin_dst) {
        let mut recovery_errors = Vec::new();
        let mut surviving_backups = Vec::new();
        if let Some(ref bak) = bin_bak
            && let Err(re) = ops.rename(bak, bin_dst)
        {
            recovery_errors.push(format!("failed restoring binary {} from {}: {re}", bin_dst.display(), bak.display()));
            surviving_backups.push(bak.display().to_string());
        }
        return Err(format_recovery_err(
            format!("failed publishing binary {}: {e}", bin_dst.display()),
            recovery_errors,
            surviving_backups,
        ));
    }

    if let Some(ref bak) = proof_bak
        && let Err(e) = ops.rename(proof_dst, bak)
    {
        let mut recovery_errors = Vec::new();
        let mut surviving_backups = Vec::new();
        rollback_binary(ops, bin_bak.as_deref(), bin_dst, &mut recovery_errors, &mut surviving_backups);
        return Err(format_recovery_err(
            format!("failed backing up {}: {e}", proof_dst.display()),
            recovery_errors,
            surviving_backups,
        ));
    }
    if let Err(e) = ops.rename(staged_proof, proof_dst) {
        let mut recovery_errors = Vec::new();
        let mut surviving_backups = Vec::new();
        if let Some(ref pbak) = proof_bak
            && let Err(re) = ops.rename(pbak, proof_dst)
        {
            recovery_errors.push(format!("failed restoring proof {} from {}: {re}", proof_dst.display(), pbak.display()));
            surviving_backups.push(pbak.display().to_string());
        }
        rollback_binary(ops, bin_bak.as_deref(), bin_dst, &mut recovery_errors, &mut surviving_backups);
        return Err(format_recovery_err(
            format!("failed publishing proof {}: {e}", proof_dst.display()),
            recovery_errors,
            surviving_backups,
        ));
    }

    if let Some(ref bak) = bin_bak {
        let _ = ops.remove_file(bak);
    }
    if let Some(ref bak) = proof_bak {
        let _ = ops.remove_file(bak);
    }
    Ok(())
}

fn publish_pair(
    staged_bin: &Path,
    bin_dst: &Path,
    staged_proof: &Path,
    proof_dst: &Path,
) -> Result<(), String> {
    publish_pair_with(&FsPublishOps, staged_bin, bin_dst, staged_proof, proof_dst)
}

/// Stage signed binary and proof source, check AnTT proof, code range, Mach-O layout, and signature,
/// then publish both destinations with rollback on handled errors (two renames do not provide crash atomicity).
#[cfg(test)]
pub(crate) fn stage_check_and_publish(
    image: &[u8],
    proof_text: &str,
    expected_decls: &[String],
    bin_dst: &Path,
    proof_dst: &Path,
    sign: bool,
) -> Result<CheckedReport, String> {
    stage_check_and_publish_with_src(image, proof_text, expected_decls, None, bin_dst, proof_dst, sign)
}

pub(crate) fn stage_check_and_publish_with_src(
    image: &[u8],
    proof_text: &str,
    expected_decls: &[String],
    src_path: Option<&Path>,
    bin_dst: &Path,
    proof_dst: &Path,
    sign: bool,
) -> Result<CheckedReport, String> {
    if let Some(src) = src_path {
        check_distinct_build_paths(src, bin_dst, Some(proof_dst))?;
    } else {
        check_non_overlapping(bin_dst, proof_dst)?;
    }
    if let Some(parent) = bin_dst.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating binary output dir {}: {e}", parent.display()))?;
    }
    if let Some(parent) = proof_dst.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating proof output dir {}: {e}", parent.display()))?;
    }

    let bin_tmp_path = sibling_temp(bin_dst, "rmac-tmp")?;
    let proof_tmp_path = sibling_temp(proof_dst, "rmac-tmp")?;
    let _bin_tmp = TempFile(bin_tmp_path.clone());
    let _proof_tmp = TempFile(proof_tmp_path.clone());
    let sign_id = bin_dst.file_name().and_then(|s| s.to_str());
    crate::write_exec_with_id(&bin_tmp_path, image, sign, sign_id)?;
    fs::write(&proof_tmp_path, proof_text)
        .map_err(|e| format!("failed staging proof {}: {e}", proof_tmp_path.display()))?;

    // Re-check aliasing after staging using a guaranteed ASCII-letter probe on the destination volume.
    if let Some(src) = src_path {
        check_non_overlapping_with_probe(src, bin_dst, "source and binary output paths", Some(&bin_tmp_path))?;
        check_non_overlapping_with_probe(src, proof_dst, "source and proof output paths", Some(&proof_tmp_path))?;
    }
    check_non_overlapping_with_probe(bin_dst, proof_dst, "output paths", Some(&bin_tmp_path))?;

    let staged_image = fs::read(&bin_tmp_path)
        .map_err(|e| format!("failed reading staged binary: {e}"))?;
    let layout = macho::inspect_macho(&staged_image)?;
    if !layout.safe {
        return Err(format!(
            "Mach-O layout verification failed: has_code_signature={} wx={:?} unaligned={:?}",
            layout.has_code_signature, layout.wx_violations, layout.unaligned_segments
        ));
    }
    verify_codesign(&bin_tmp_path)?;
    let matched_words = verify_words_match_image(proof_text, &staged_image)?;
    check_proof_in_isolated_project(proof_text, expected_decls)?;

    publish_pair(&bin_tmp_path, bin_dst, &proof_tmp_path, proof_dst)?;
    Ok(CheckedReport {
        proof_decls: expected_decls.len(),
        matched_words,
        macho_safe: layout.safe,
        signature_valid: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{check, front, opt};

    fn sample_build() -> (Vec<u8>, String, Vec<String>) {
        let src = "fn main() -> u8 { return 42; }";
        let prog = front::parse_program(src).unwrap();
        let checked = check::typecheck_and_lower(&prog).unwrap();
        let lowered = mir::lower_mir_to_arm64(&opt::optimize_and_dce(&checked.ops)).unwrap();
        let image = macho::build_macho_arm64(&lowered.code, &lowered.rodata).unwrap();
        let proof = mir::emit_mir_proof_antt("sample", &lowered);
        let decls = expected_structural_decls(&lowered);
        (image, proof, decls)
    }

    #[test]
    fn rejects_overlapping_output_paths() {
        let tmp = std::env::temp_dir().join(format!("rmac-overlap-{}", unique_suffix()));
        fs::create_dir(&tmp).unwrap();
        let _g = ScratchDir(tmp.clone());
        let a = tmp.join("out");
        let b = tmp.join("./out");
        assert!(check_non_overlapping(&a, &b).unwrap_err().contains("overlap"));
        // Valid distinct siblings pass.
        assert!(check_non_overlapping(&tmp.join("a.bin"), &tmp.join("b.antt")).is_ok());
    }

    #[test]
    fn rejects_absent_parent_symlink_hardlink_dangling_and_source_aliases() {
        let tmp = std::env::temp_dir().join(format!("rmac-alias-{}", unique_suffix()));
        fs::create_dir_all(&tmp).unwrap();
        let _g = ScratchDir(tmp.clone());

        // 1. Absent parent: out vs new/../out (must not create `new/`).
        let out = tmp.join("out");
        let via_new = tmp.join("new/../out");
        assert!(check_non_overlapping(&out, &via_new).unwrap_err().contains("overlap"));
        assert!(!tmp.join("new").exists());

        // 2. Equivalent parent through symlink + absent subdir.
        let real_dir = tmp.join("real_dir");
        let sym_dir = tmp.join("sym_dir");
        fs::create_dir(&real_dir).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&real_dir, &sym_dir).unwrap();
        fs::write(real_dir.join("out"), b"sym-orig").unwrap();
        assert!(
            check_non_overlapping(&real_dir.join("out"), &sym_dir.join("abs/../out"))
                .unwrap_err()
                .contains("overlap")
        );
        assert!(!real_dir.join("abs").exists());

        // 3. Two hard links to one existing file.
        let hl1 = tmp.join("hl1");
        let hl2 = tmp.join("hl2");
        fs::write(&hl1, b"hl-orig").unwrap();
        fs::hard_link(&hl1, &hl2).unwrap();
        assert!(check_non_overlapping(&hl1, &hl2).unwrap_err().contains("same file inode"));

        // 4. Dangling final symlink targeting the other destination.
        let target = tmp.join("dangle_target");
        let link = tmp.join("dangle_link");
        #[cfg(unix)]
        std::os::unix::fs::symlink(&target, &link).unwrap();
        assert!(check_non_overlapping(&link, &target).unwrap_err().contains("overlap"));

        // 5. Case-only aliases when the backing volume folds case.
        let case_dir = tmp.join("casedir");
        fs::create_dir(&case_dir).unwrap();
        if dir_is_case_insensitive(&case_dir, None) {
            assert!(
                check_non_overlapping(&case_dir.join("out"), &case_dir.join("OUT"))
                    .unwrap_err()
                    .contains("case-insensitive")
            );
            fs::write(case_dir.join("exists"), b"x").unwrap();
            assert!(check_non_overlapping(&case_dir.join("exists"), &case_dir.join("EXISTS")).is_err());
        } else {
            assert!(check_non_overlapping(&case_dir.join("out"), &case_dir.join("OUT")).is_ok());
        }

        // 6. Distinct build paths guard source against both destinations.
        let src = tmp.join("prog.rt");
        fs::write(&src, b"fn main() -> u8 { return 0; }").unwrap();
        assert!(check_distinct_build_paths(&src, &src, Some(&tmp.join("p.antt"))).is_err());
        assert!(check_distinct_build_paths(&src, &tmp.join("b.bin"), Some(&src)).is_err());
        assert!(check_distinct_build_paths(&src, &tmp.join("b.bin"), Some(&tmp.join("p.antt"))).is_ok());
    }

    #[test]
    fn no_abandoned_temp_files_on_staging_failure() {
        let tmp = std::env::temp_dir().join(format!("rmac-tmpclean-{}", unique_suffix()));
        let ro = tmp.join("ro");
        fs::create_dir_all(&ro).unwrap();
        let _g = ScratchDir(tmp.clone());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&ro, fs::Permissions::from_mode(0o555)).unwrap();
        }
        let bin_dst = tmp.join("bin");
        let proof_dst = ro.join("proof.antt");
        fs::write(&bin_dst, b"orig-bin").unwrap();
        let (image, proof, decls) = sample_build();
        let err = stage_check_and_publish(&image, &proof, &decls, &bin_dst, &proof_dst, true)
            .err()
            .unwrap();
        assert!(err.contains("staging proof") || err.contains("Permission"), "{err}");
        assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
        // Verify zero leftover `.rmac-tmp.*` files in `tmp`.
        let leftovers: Vec<_> = fs::read_dir(&tmp)
            .unwrap()
            .flatten()
            .filter(|e| e.file_name().to_string_lossy().contains("rmac-tmp"))
            .collect();
        assert!(leftovers.is_empty(), "abandoned temp files: {leftovers:?}");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&ro, fs::Permissions::from_mode(0o755));
        }
    }

    struct FaultOps {
        fail_on_call: std::cell::Cell<usize>,
        fail_indices: Vec<usize>,
    }

    impl FaultOps {
        fn new(fail_indices: Vec<usize>) -> Self {
            Self {
                fail_on_call: std::cell::Cell::new(0),
                fail_indices,
            }
        }
        fn maybe_fail(&self, label: &str) -> std::io::Result<()> {
            let idx = self.fail_on_call.get();
            self.fail_on_call.set(idx + 1);
            if self.fail_indices.contains(&idx) {
                Err(std::io::Error::other(format!("injected fault #{idx} ({label})")))
            } else {
                Ok(())
            }
        }
    }

    impl PublishOps for FaultOps {
        fn entry_exists(&self, path: &Path) -> bool {
            fs::symlink_metadata(path).is_ok()
        }
        fn is_dir(&self, path: &Path) -> bool {
            path.is_dir()
        }
        fn rename(&self, from: &Path, to: &Path) -> std::io::Result<()> {
            self.maybe_fail("rename")?;
            fs::rename(from, to)
        }
        fn remove_file(&self, path: &Path) -> std::io::Result<()> {
            self.maybe_fail("remove_file")?;
            fs::remove_file(path)
        }
    }

    #[test]
    fn rolls_back_all_four_present_absent_combos_and_backup_failure() {
        use std::os::unix::fs::PermissionsExt;
        for (bin_present, proof_present) in [
            (true, true),
            (true, false),
            (false, true),
            (false, false),
        ] {
            let tmp = std::env::temp_dir().join(format!("rmac-rb-{bin_present}-{proof_present}-{}", unique_suffix()));
            fs::create_dir_all(&tmp).unwrap();
            let _g = ScratchDir(tmp.clone());
            let bin_src = tmp.join("staged.bin");
            let proof_src = tmp.join("staged.antt");
            let bin_dst = tmp.join("final.bin");
            let proof_dst = tmp.join("final.antt");
            fs::write(&bin_src, b"new-bin").unwrap();
            fs::write(&proof_src, b"new-proof").unwrap();
            if bin_present {
                fs::write(&bin_dst, b"orig-bin").unwrap();
                fs::set_permissions(&bin_dst, fs::Permissions::from_mode(0o751)).unwrap();
            }
            if proof_present {
                fs::write(&proof_dst, b"orig-proof").unwrap();
                fs::set_permissions(&proof_dst, fs::Permissions::from_mode(0o640)).unwrap();
            }
            // Remove staged proof so the second rename fails after bin_dst is published.
            fs::remove_file(&proof_src).unwrap();

            let err = publish_pair(&bin_src, &bin_dst, &proof_src, &proof_dst).unwrap_err();
            assert!(err.contains("failed publishing proof"), "{bin_present}/{proof_present}: {err}");
            if bin_present {
                assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
                assert_eq!(fs::metadata(&bin_dst).unwrap().permissions().mode() & 0o777, 0o751);
            } else {
                assert!(fs::symlink_metadata(&bin_dst).is_err(), "{bin_present}/{proof_present}: new bin left behind");
            }
            if proof_present {
                assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");
                assert_eq!(fs::metadata(&proof_dst).unwrap().permissions().mode() & 0o777, 0o640);
            } else {
                assert!(fs::symlink_metadata(&proof_dst).is_err());
            }
        }

        // Failure backing up proof AFTER publishing binary (with symlink bin_dst and regular proof_dst).
        let tmp = std::env::temp_dir().join(format!("rmac-rb-bakfail-{}", unique_suffix()));
        fs::create_dir_all(&tmp).unwrap();
        let _g = ScratchDir(tmp.clone());
        let bin_src = tmp.join("staged.bin");
        let proof_src = tmp.join("staged.antt");
        let bin_dst = tmp.join("final.bin");
        let proof_dst = tmp.join("final.antt");
        let sym_target = tmp.join("real_target");
        fs::write(&sym_target, b"target-bytes").unwrap();
        fs::write(&bin_src, b"new-bin").unwrap();
        fs::write(&proof_src, b"new-proof").unwrap();
        std::os::unix::fs::symlink(&sym_target, &bin_dst).unwrap();
        fs::write(&proof_dst, b"orig-proof").unwrap();
        // op 0: backup bin, op 1: publish bin, op 2: backup proof (FAIL)
        let ops = FaultOps::new(vec![2]);
        let err = publish_pair_with(&ops, &bin_src, &bin_dst, &proof_src, &proof_dst).unwrap_err();
        assert!(err.contains("failed backing up"), "{err}");
        assert_eq!(fs::read_link(&bin_dst).unwrap(), sym_target);
        assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");
    }

    #[test]
    fn preserves_backups_and_reports_incomplete_recovery() {
        let tmp = std::env::temp_dir().join(format!("rmac-rb-inc-{}", unique_suffix()));
        fs::create_dir_all(&tmp).unwrap();
        let _g = ScratchDir(tmp.clone());
        let bin_src = tmp.join("staged.bin");
        let proof_src = tmp.join("staged.antt");
        let bin_dst = tmp.join("final.bin");
        let proof_dst = tmp.join("final.antt");
        fs::write(&bin_src, b"new-bin").unwrap();
        fs::write(&proof_src, b"new-proof").unwrap();
        fs::write(&bin_dst, b"orig-bin").unwrap();
        fs::write(&proof_dst, b"orig-proof").unwrap();
        // op 0: bak bin, op 1: pub bin, op 2: bak proof, op 3: pub proof (FAIL),
        // op 4: restore proof (FAIL), op 5: restore bin (FAIL).
        let ops = FaultOps::new(vec![3, 4, 5]);
        let err = publish_pair_with(&ops, &bin_src, &bin_dst, &proof_src, &proof_dst).unwrap_err();
        assert!(err.contains("failed publishing proof"), "{err}");
        assert!(err.contains("rollback incomplete"), "{err}");
        assert!(err.contains("surviving backup(s):"), "{err}");
        // Both backup files MUST remain intact on disk.
        let baks: Vec<_> = fs::read_dir(&tmp)
            .unwrap()
            .flatten()
            .filter(|e| e.file_name().to_string_lossy().contains("rmac-bak"))
            .collect();
        assert_eq!(baks.len(), 2, "expected both backups preserved: {baks:?}");
    }

    #[test]
    #[ignore = "requires AnTT, the sibling Rattle checkout and macOS signing tools"]
    fn checked_publish_catches_tampering_and_accepts_harmless_comment() {
        let tmp = std::env::temp_dir().join(format!("rmac-stage3-{}", unique_suffix()));
        fs::create_dir_all(&tmp).unwrap();
        let _g = ScratchDir(tmp.clone());
        let bin_dst = tmp.join("out.bin");
        let proof_dst = tmp.join("out.antt");
        fs::write(&bin_dst, b"orig-bin").unwrap();
        fs::write(&proof_dst, b"orig-proof").unwrap();

        let (image, proof, decls) = sample_build();

        // 1. Corrupted width theorem fails AnTT check.
        let bad_thm = proof.replace("INSTR_BYTES ≡ 4", "INSTR_BYTES ≡ 5");
        let err = stage_check_and_publish(&image, &bad_thm, &decls, &bin_dst, &proof_dst, true)
            .err()
            .unwrap();
        assert!(err.contains("structural proof check failed"), "{err}");
        assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
        assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");

        // 2. Changed emitted word without changing theorem fails code-range comparison.
        let words = parse_emitted_words(&proof).unwrap();
        let bad_word = proof.replacen(
            &format!("{} ∷", words[0]),
            &format!("{} ∷", words[0] ^ 1),
            1,
        );
        let err = stage_check_and_publish(&image, &bad_word, &decls, &bin_dst, &proof_dst, true)
            .err()
            .unwrap();
        assert!(err.contains("emitted_words mismatch"), "{err}");
        assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
        assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");

        // 3. Unsigned binary fails Mach-O signature presence check, and tampered signed binary fails codesign.
        let err = stage_check_and_publish(&image, &proof, &decls, &bin_dst, &proof_dst, false)
            .err()
            .unwrap();
        assert!(err.contains("has_code_signature=false"), "{err}");
        assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
        assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");
        let signed_tmp = tmp.join("signed_tamper.bin");
        crate::write_exec(&signed_tmp, &image, true).unwrap();
        let mut tampered = fs::read(&signed_tmp).unwrap();
        let code_off = macho::entry_offset(&tampered);
        tampered[code_off] ^= 0xFF;
        fs::write(&signed_tmp, &tampered).unwrap();
        assert!(verify_codesign(&signed_tmp).unwrap_err().contains("codesign verification failed"));

        // 4. Harmless comment passes every check and replaces both outputs.
        let commented = format!("{proof}\n-- harmless comment\n");
        let rep = stage_check_and_publish(&image, &commented, &decls, &bin_dst, &proof_dst, true)
            .unwrap();
        assert!(rep.macho_safe && rep.signature_valid);
        assert_eq!(rep.matched_words, words.len());
        assert_eq!(rep.proof_decls, decls.len());
        assert_eq!(fs::read_to_string(&proof_dst).unwrap(), commented);
        assert!(verify_codesign(&bin_dst).is_ok());
    }
}
