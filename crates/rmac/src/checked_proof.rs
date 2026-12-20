// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Stage, kernel-check, verify Mach-O code-range + signature, and atomically publish
//! a signed Mach-O binary alongside its generated structural AnTT proof source.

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
        if self.0.exists() {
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

fn normalize_path(path: &Path) -> Result<PathBuf, String> {
    if path.exists() {
        return fs::canonicalize(path)
            .map_err(|e| format!("failed resolving {}: {e}", path.display()));
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(path)
    };
    let Some(name) = abs.file_name() else {
        return Err(format!("output path has no file name: {}", path.display()));
    };
    let parent = abs.parent().unwrap_or_else(|| Path::new("."));
    let canon_parent = if parent.exists() {
        fs::canonicalize(parent)
            .map_err(|e| format!("failed resolving parent of {}: {e}", path.display()))?
    } else {
        parent.to_path_buf()
    };
    Ok(canon_parent.join(name))
}

pub(crate) fn check_non_overlapping(bin_dst: &Path, proof_dst: &Path) -> Result<(), String> {
    let a = normalize_path(bin_dst)?;
    let b = normalize_path(proof_dst)?;
    if a == b {
        return Err(format!(
            "output paths overlap: {} and {}",
            bin_dst.display(),
            proof_dst.display()
        ));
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

fn publish_pair(
    staged_bin: &Path,
    bin_dst: &Path,
    staged_proof: &Path,
    proof_dst: &Path,
) -> Result<(), String> {
    let bin_existed = bin_dst.exists();
    let proof_existed = proof_dst.exists();
    if bin_dst.is_dir() {
        return Err(format!("binary destination is a directory: {}", bin_dst.display()));
    }
    if proof_dst.is_dir() {
        return Err(format!("proof destination is a directory: {}", proof_dst.display()));
    }
    let bin_bak = if bin_existed {
        Some(sibling_temp(bin_dst, "rmac-bak")?)
    } else {
        None
    };
    let proof_bak = if proof_existed {
        Some(sibling_temp(proof_dst, "rmac-bak")?)
    } else {
        None
    };

    if let Some(ref bak) = bin_bak {
        fs::rename(bin_dst, bak)
            .map_err(|e| format!("failed backing up {}: {e}", bin_dst.display()))?;
    }
    if let Err(e) = fs::rename(staged_bin, bin_dst) {
        if let Some(ref bak) = bin_bak {
            let _ = fs::rename(bak, bin_dst);
        }
        return Err(format!("failed publishing binary {}: {e}", bin_dst.display()));
    }

    if let Some(ref bak) = proof_bak
        && let Err(e) = fs::rename(proof_dst, bak)
    {
        if let Some(ref bbak) = bin_bak {
            let _ = fs::rename(bbak, bin_dst);
        } else {
            let _ = fs::remove_file(bin_dst);
        }
        return Err(format!("failed backing up {}: {e}", proof_dst.display()));
    }
    if let Err(e) = fs::rename(staged_proof, proof_dst) {
        if let Some(ref pbak) = proof_bak {
            let _ = fs::rename(pbak, proof_dst);
        }
        if let Some(ref bbak) = bin_bak {
            let _ = fs::rename(bbak, bin_dst);
        } else {
            let _ = fs::remove_file(bin_dst);
        }
        return Err(format!("failed publishing proof {}: {e}", proof_dst.display()));
    }

    if let Some(ref bak) = bin_bak {
        let _ = fs::remove_file(bak);
    }
    if let Some(ref bak) = proof_bak {
        let _ = fs::remove_file(bak);
    }
    Ok(())
}

/// Stage signed binary and proof source, check AnTT proof, code range, Mach-O layout, and signature,
/// then atomically publish both destinations (rolling back on failure of the second publish).
pub(crate) fn stage_check_and_publish(
    image: &[u8],
    proof_text: &str,
    expected_decls: &[String],
    bin_dst: &Path,
    proof_dst: &Path,
    sign: bool,
) -> Result<CheckedReport, String> {
    check_non_overlapping(bin_dst, proof_dst)?;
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
    let sign_id = bin_dst.file_name().and_then(|s| s.to_str());
    crate::write_exec_with_id(&bin_tmp_path, image, sign, sign_id)?;
    let _bin_tmp = TempFile(bin_tmp_path.clone());
    fs::write(&proof_tmp_path, proof_text)
        .map_err(|e| format!("failed staging proof {}: {e}", proof_tmp_path.display()))?;
    let _proof_tmp = TempFile(proof_tmp_path.clone());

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
    }

    #[test]
    fn rejects_unwritable_destination_without_touching_existing() {
        let tmp = std::env::temp_dir().join(format!("rmac-ro-{}", unique_suffix()));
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
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&ro, fs::Permissions::from_mode(0o755));
        }
    }

    #[test]
    fn rolls_back_binary_when_second_publish_fails() {
        let tmp = std::env::temp_dir().join(format!("rmac-rollback-{}", unique_suffix()));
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
        // Remove staged proof so the second rename fails after bin_dst is replaced.
        fs::remove_file(&proof_src).unwrap();

        let err = publish_pair(&bin_src, &bin_dst, &proof_src, &proof_dst).unwrap_err();
        assert!(err.contains("failed publishing proof"), "{err}");
        assert_eq!(fs::read(&bin_dst).unwrap(), b"orig-bin");
        assert_eq!(fs::read(&proof_dst).unwrap(), b"orig-proof");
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
