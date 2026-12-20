// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Content-addressed cache digest (FIPS 180-4 SHA-256, zero deps) and intermediate artifact GC.

use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

const INTERMEDIATE_SUFFIXES: &[&str] = &[
    ".tmp",
    ".object",
    ".o",
    ".rto",
    ".bodies",
    ".interface",
    ".codegen-interface",
];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    len: u64,
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0; 64],
            len: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        let used = (self.len % 64) as usize;
        self.len += data.len() as u64;
        if used != 0 {
            let n = data.len().min(64 - used);
            self.buf[used..used + n].copy_from_slice(&data[..n]);
            if used + n < 64 {
                return;
            }
            Self::compress(&mut self.state, &self.buf);
            data = &data[n..];
        }
        let (blocks, tail) = data.as_chunks::<64>();
        for block in blocks {
            Self::compress(&mut self.state, block);
        }
        self.buf[..tail.len()].copy_from_slice(tail);
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for (i, word) in w.iter_mut().take(16).enumerate() {
            let o = i * 4;
            *word = u32::from_be_bytes([block[o], block[o + 1], block[o + 2], block[o + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (s, v) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(v);
        }
    }

    fn update_file(&mut self, path: &Path) -> std::io::Result<()> {
        let mut file = fs::File::open(path)?;
        let mut buf = [0; 4096];
        loop {
            match file.read(&mut buf) {
                Ok(0) => return Ok(()),
                Ok(n) => self.update(&buf[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn finalize_hex(mut self) -> String {
        let used = (self.len % 64) as usize;
        self.buf[used] = 0x80;
        self.buf[used + 1..].fill(0);
        if used >= 56 {
            Self::compress(&mut self.state, &self.buf);
            self.buf.fill(0);
        }
        self.buf[56..].copy_from_slice(&(self.len * 8).to_be_bytes());
        Self::compress(&mut self.state, &self.buf);
        use std::fmt::Write;
        let mut out = String::with_capacity(64);
        for word in self.state {
            write!(out, "{word:08x}").unwrap();
        }
        out
    }
}

fn collect_antt_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let kind = entry.file_type().map_err(|e| e.to_string())?;
        let path = entry.path();
        if kind.is_dir() || (kind.is_symlink() && path.is_dir()) {
            collect_antt_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("antt") {
            out.push(path);
        }
    }
    Ok(())
}

pub fn compute_spec_digest(root: &Path) -> Result<String, String> {
    let mut h = Sha256::new();
    let project = root.join("antt-project.json");
    if project.try_exists().map_err(|e| e.to_string())? {
        h.update(b"antt-project.json\0");
        h.update_file(&project).map_err(|e| e.to_string())?;
    }
    let mut files = Vec::new();
    let specs = root.join("specs");
    if specs.try_exists().map_err(|e| e.to_string())? {
        collect_antt_files(&specs, &mut files)?;
    }
    files.sort();
    for path in files {
        let rel = path
            .strip_prefix(root)
            .map_err(|e| e.to_string())?
            .to_string_lossy()
            .replace('\\', "/");
        h.update(rel.as_bytes());
        h.update(b"\0");
        h.update_file(&path).map_err(|e| e.to_string())?;
    }
    Ok(h.finalize_hex())
}

fn is_digest_dir(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn dir_size(path: &Path) -> u64 {
    let mut total = 0u64;
    if let Ok(entries) = fs::read_dir(path) {
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                total += dir_size(&p);
            } else if let Ok(meta) = p.metadata() {
                total += meta.len();
            }
        }
    }
    total
}

pub fn prune_cache(cache_dir: &Path, keep_digest: Option<&str>) -> Result<(u64, u64), String> {
    if !cache_dir.exists() {
        return Ok((0, 0));
    }
    let mut removed_entries = 0u64;
    let mut removed_bytes = 0u64;
    let mut entries: Vec<_> = fs::read_dir(cache_dir)
        .map_err(|e| e.to_string())?
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if path.is_file() && INTERMEDIATE_SUFFIXES.iter().any(|s| name.ends_with(s)) {
            removed_bytes += fs::metadata(&path).map_err(|e| e.to_string())?.len();
            fs::remove_file(&path).map_err(|e| e.to_string())?;
            removed_entries += 1;
        } else if path.is_dir()
            && is_digest_dir(&name)
            && keep_digest.is_some_and(|keep| keep != name)
        {
            removed_bytes += dir_size(&path);
            fs::remove_dir_all(&path).map_err(|e| e.to_string())?;
            removed_entries += 1;
        }
    }
    Ok((removed_entries, removed_bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_matches_standard_vector() {
        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(
            h.finalize_hex(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn sha256_handles_split_blocks_and_two_block_padding() {
        // FIPS 180-4 test messages, fed at different boundaries.
        for (input, expected) in [
            ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
             "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
            (concat!("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno",
                     "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"),
             "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
        ] {
            for size in [1, 17, 55, 63, 64, 65, 112] {
                let mut h = Sha256::new();
                for chunk in input.as_bytes().chunks(size) {
                    h.update(chunk);
                }
                assert_eq!(h.finalize_hex(), expected);
            }
        }
    }

    #[test]
    fn prune_keeps_non_digest_and_active_dirs() {
        let tmp = std::env::temp_dir().join(format!("rmac_gc_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let active = "a".repeat(64);
        let stale = "0".repeat(64);
        fs::create_dir_all(tmp.join(&active)).unwrap();
        fs::create_dir_all(tmp.join(&stale)).unwrap();
        fs::create_dir_all(tmp.join("RattleMac")).unwrap();
        fs::write(tmp.join("scratch.object"), b"tmp").unwrap();
        let (count, bytes) = prune_cache(&tmp, Some(&active)).unwrap();
        assert_eq!(count, 2);
        assert_eq!(bytes, 3);
        assert!(tmp.join(&active).exists());
        assert!(tmp.join("RattleMac").exists());
        assert!(!tmp.join(&stale).exists());
        assert!(!tmp.join("scratch.object").exists());
        let _ = fs::remove_dir_all(&tmp);
    }
}
