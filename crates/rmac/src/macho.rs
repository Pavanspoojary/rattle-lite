// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Minimal 64-bit ARM64 Mach-O executable writer matching `emitter/macho.py` byte-for-byte.

pub const MH_MAGIC_64: u32 = 0xFEED_FACF;
const FAT_MAGIC_BE: u32 = 0xCAFE_BABE;
pub const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0;
const MH_EXECUTE: u32 = 2;
const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x0020_0000;

const LC_SEGMENT_64: u32 = 0x19;
const LC_LOAD_DYLIB: u32 = 0x0C;
const LC_LOAD_DYLINKER: u32 = 0x0E;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_MAIN: u32 = 0x8000_0028;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_UUID: u32 = 0x1B;
const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0B;

const PLATFORM_MACOS: u32 = 1;
const VM_PROT_NONE: u32 = 0;
const VM_PROT_READ: u32 = 1;
const VM_PROT_WRITE: u32 = 2;
const VM_PROT_EXECUTE: u32 = 4;

pub const DARWIN_PAGE_SIZE: u64 = 16384;
const BASE_ADDR: u64 = 0x0000_0001_0000_0000;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

fn align(value: u64, step: u64) -> u64 {
    value.div_ceil(step) * step
}

fn fixed_name(name: &[u8]) -> [u8; 16] {
    let mut out = [0u8; 16];
    let n = name.len().min(16);
    out[..n].copy_from_slice(&name[..n]);
    out
}

fn pack_segment_64(
    name: &[u8],
    vmaddr: u64,
    vmsize: u64,
    fileoff: u64,
    filesize: u64,
    maxprot: u32,
    initprot: u32,
    sections: &[Vec<u8>],
) -> Vec<u8> {
    let sect_bytes: usize = sections.iter().map(Vec::len).sum();
    let cmdsize = (72 + sect_bytes) as u32;
    let mut out = Vec::with_capacity(cmdsize as usize);
    out.extend_from_slice(&LC_SEGMENT_64.to_le_bytes());
    out.extend_from_slice(&cmdsize.to_le_bytes());
    out.extend_from_slice(&fixed_name(name));
    out.extend_from_slice(&vmaddr.to_le_bytes());
    out.extend_from_slice(&vmsize.to_le_bytes());
    out.extend_from_slice(&fileoff.to_le_bytes());
    out.extend_from_slice(&filesize.to_le_bytes());
    out.extend_from_slice(&maxprot.to_le_bytes());
    out.extend_from_slice(&initprot.to_le_bytes());
    out.extend_from_slice(&(sections.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    for s in sections {
        out.extend_from_slice(s);
    }
    out
}

fn pack_section_64(
    sectname: &[u8],
    segname: &[u8],
    addr: u64,
    size: u64,
    offset: u32,
    align_pow2: u32,
    flags: u32,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(80);
    out.extend_from_slice(&fixed_name(sectname));
    out.extend_from_slice(&fixed_name(segname));
    out.extend_from_slice(&addr.to_le_bytes());
    out.extend_from_slice(&size.to_le_bytes());
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&align_pow2.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // reloff
    out.extend_from_slice(&0u32.to_le_bytes()); // nreloc
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out
}

fn pack_dylinker(path: &[u8]) -> Vec<u8> {
    let cmdsize = align((12 + path.len() + 1) as u64, 8) as u32;
    let mut out = vec![0u8; cmdsize as usize];
    out[0..4].copy_from_slice(&LC_LOAD_DYLINKER.to_le_bytes());
    out[4..8].copy_from_slice(&cmdsize.to_le_bytes());
    out[8..12].copy_from_slice(&12u32.to_le_bytes());
    out[12..12 + path.len()].copy_from_slice(path);
    out
}

fn pack_dylib(path: &[u8]) -> Vec<u8> {
    let cmdsize = align((24 + path.len() + 1) as u64, 8) as u32;
    let mut out = vec![0u8; cmdsize as usize];
    out[0..4].copy_from_slice(&LC_LOAD_DYLIB.to_le_bytes());
    out[4..8].copy_from_slice(&cmdsize.to_le_bytes());
    out[8..12].copy_from_slice(&24u32.to_le_bytes());
    out[12..16].copy_from_slice(&2u32.to_le_bytes());
    out[16..20].copy_from_slice(&0x0547_0000u32.to_le_bytes());
    out[20..24].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    out[24..24 + path.len()].copy_from_slice(path);
    out
}

fn pack_build_version() -> Vec<u8> {
    let mut out = Vec::with_capacity(24);
    for v in [LC_BUILD_VERSION, 24, PLATFORM_MACOS, 0x000E_0000, 0x000F_0000, 0] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn pack_uuid() -> Vec<u8> {
    let mut out = Vec::with_capacity(24);
    out.extend_from_slice(&LC_UUID.to_le_bytes());
    out.extend_from_slice(&24u32.to_le_bytes());
    out.extend_from_slice(b"rattle-lite-a64!");
    out
}

fn pack_symtab(symoff: u32, stroff: u32, strsize: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(24);
    for v in [LC_SYMTAB, 24, symoff, 0, stroff, strsize] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn pack_dysymtab() -> Vec<u8> {
    let mut out = vec![0u8; 80];
    out[0..4].copy_from_slice(&LC_DYSYMTAB.to_le_bytes());
    out[4..8].copy_from_slice(&80u32.to_le_bytes());
    out
}

fn pack_entry(entryoff: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(24);
    out.extend_from_slice(&LC_MAIN.to_le_bytes());
    out.extend_from_slice(&24u32.to_le_bytes());
    out.extend_from_slice(&entryoff.to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out
}

pub fn build_macho_arm64(code: &[u8], rodata: &[u8]) -> Result<Vec<u8>, String> {
    if code.is_empty() || !code.len().is_multiple_of(4) {
        return Err("ARM64 code length must be non-empty and a multiple of 4".to_string());
    }
    let code_offset: u64 = 0x400;
    let payload_len = (code.len() + rodata.len()) as u64;
    let text_size = align(code_offset + payload_len, DARWIN_PAGE_SIZE);
    let linkedit_offset = text_size;
    let linkedit_len = 16usize;

    let text_sect = pack_section_64(
        b"__text",
        b"__TEXT",
        BASE_ADDR + code_offset,
        code.len() as u64,
        code_offset as u32,
        2,
        S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
    );
    let cmds = [
        pack_segment_64(b"__PAGEZERO", 0, BASE_ADDR, 0, 0, VM_PROT_NONE, VM_PROT_NONE, &[]),
        pack_segment_64(
            b"__TEXT",
            BASE_ADDR,
            text_size,
            0,
            text_size,
            VM_PROT_READ | VM_PROT_EXECUTE,
            VM_PROT_READ | VM_PROT_EXECUTE,
            &[text_sect],
        ),
        pack_segment_64(
            b"__LINKEDIT",
            BASE_ADDR + text_size,
            DARWIN_PAGE_SIZE,
            linkedit_offset,
            linkedit_len as u64,
            VM_PROT_READ,
            VM_PROT_READ,
            &[],
        ),
        pack_dylinker(b"/usr/lib/dyld"),
        pack_dylib(b"/usr/lib/libSystem.B.dylib"),
        pack_build_version(),
        pack_uuid(),
        pack_symtab(linkedit_offset as u32, linkedit_offset as u32, linkedit_len as u32),
        pack_dysymtab(),
        pack_entry(code_offset),
    ];

    let cmds_blob: Vec<u8> = cmds.concat();
    if 32 + cmds_blob.len() > code_offset as usize {
        return Err("Mach-O load commands exceed reserved code_offset".to_string());
    }

    let mut image = vec![0u8; linkedit_offset as usize + linkedit_len];
    let flags = MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE;
    for (i, v) in [
        MH_MAGIC_64,
        CPU_TYPE_ARM64,
        CPU_SUBTYPE_ARM64_ALL,
        MH_EXECUTE,
        cmds.len() as u32,
        cmds_blob.len() as u32,
        flags,
        0,
    ]
    .iter()
    .enumerate()
    {
        image[i * 4..(i + 1) * 4].copy_from_slice(&v.to_le_bytes());
    }
    image[32..32 + cmds_blob.len()].copy_from_slice(&cmds_blob);
    let c0 = code_offset as usize;
    image[c0..c0 + code.len()].copy_from_slice(code);
    image[c0 + code.len()..c0 + code.len() + rodata.len()].copy_from_slice(rodata);
    Ok(image)
}

#[derive(Debug)]
pub struct MachOReport {
    pub safe: bool,
    pub magic_ok: bool,
    pub arm64_ok: bool,
    pub pie_ok: bool,
    pub pagezero_ok: bool,
    pub has_code_signature: bool,
    pub wx_violations: Vec<String>,
    pub unaligned_segments: Vec<String>,
}

fn read_u32_le(data: &[u8], off: usize) -> Result<u32, String> {
    let b = data.get(off..off + 4).ok_or("truncated u32")?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_u32_be(data: &[u8], off: usize) -> Result<u32, String> {
    let b = data.get(off..off + 4).ok_or("truncated u32")?;
    Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_u64_le(data: &[u8], off: usize) -> Result<u64, String> {
    let b = data.get(off..off + 8).ok_or("truncated u64")?;
    Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

fn extract_arm64_slice(raw: &[u8]) -> Result<&[u8], String> {
    if raw.len() < 8 {
        return Err("file smaller than Mach-O header".to_string());
    }
    if read_u32_be(raw, 0)? != FAT_MAGIC_BE {
        return Ok(raw);
    }
    let nfat = read_u32_be(raw, 4)? as usize;
    for i in 0..nfat {
        let off = 8 + i * 20;
        let cpu = read_u32_be(raw, off)?;
        let slice_off = read_u32_be(raw, off + 8)? as usize;
        let slice_size = read_u32_be(raw, off + 12)? as usize;
        if cpu == CPU_TYPE_ARM64 {
            return raw
                .get(slice_off..slice_off + slice_size)
                .ok_or_else(|| "truncated ARM64 slice".to_string());
        }
    }
    Err("no ARM64 slice found in universal binary".to_string())
}

pub fn inspect_macho(raw: &[u8]) -> Result<MachOReport, String> {
    let data = extract_arm64_slice(raw)?;
    if data.len() < 32 {
        return Err("file smaller than mach_header_64".to_string());
    }
    let magic = read_u32_le(data, 0)?;
    let cputype = read_u32_le(data, 4)?;
    let ncmds = read_u32_le(data, 16)? as usize;
    let header_flags = read_u32_le(data, 24)?;
    let mut off = 32usize;
    let mut has_sig = false;
    let mut pagezero_ok = false;
    let mut wx = Vec::new();
    let mut unaligned = Vec::new();

    for _ in 0..ncmds {
        let cmd = read_u32_le(data, off)?;
        let cmdsize = read_u32_le(data, off + 4)? as usize;
        if cmdsize < 8 || off + cmdsize > data.len() {
            return Err("invalid load command size".to_string());
        }
        if cmd == LC_SEGMENT_64 {
            let name_bytes = data.get(off + 8..off + 24).ok_or("truncated segname")?;
            let end = name_bytes.iter().position(|&b| b == 0).unwrap_or(16);
            let name = String::from_utf8_lossy(&name_bytes[..end]).into_owned();
            let vmaddr = read_u64_le(data, off + 24)?;
            let vmsize = read_u64_le(data, off + 32)?;
            let maxprot = read_u32_le(data, off + 56)?;
            let initprot = read_u32_le(data, off + 60)?;
            if name == "__PAGEZERO" && vmaddr == 0 && vmsize > 0 && initprot == 0 && maxprot == 0 {
                pagezero_ok = true;
            }
            let init_wx = (initprot & VM_PROT_WRITE) != 0 && (initprot & VM_PROT_EXECUTE) != 0;
            let max_wx = (maxprot & VM_PROT_WRITE) != 0 && (maxprot & VM_PROT_EXECUTE) != 0;
            if init_wx || max_wx {
                wx.push(name.clone());
            }
            if vmsize > 0 && (!vmaddr.is_multiple_of(DARWIN_PAGE_SIZE) || !vmsize.is_multiple_of(DARWIN_PAGE_SIZE)) {
                unaligned.push(name);
            }
        } else if cmd == LC_CODE_SIGNATURE {
            has_sig = true;
        }
        off += cmdsize;
    }

    let magic_ok = magic == MH_MAGIC_64;
    let arm64_ok = cputype == CPU_TYPE_ARM64;
    let pie_ok = (header_flags & MH_PIE) != 0;
    let safe = magic_ok
        && arm64_ok
        && pie_ok
        && pagezero_ok
        && has_sig
        && wx.is_empty()
        && unaligned.is_empty();
    Ok(MachOReport {
        safe,
        magic_ok,
        arm64_ok,
        pie_ok,
        pagezero_ok,
        has_code_signature: has_sig,
        wx_violations: wx,
        unaligned_segments: unaligned,
    })
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
pub fn entry_offset(image: &[u8]) -> usize {
    let mut off = 32;
    for _ in 0..read_u32_le(image, 16).unwrap() {
        if read_u32_le(image, off).unwrap() == LC_MAIN {
            return read_u64_le(image, off + 8).unwrap() as usize;
        }
        off += read_u32_le(image, off + 4).unwrap() as usize;
    }
    panic!("missing LC_MAIN");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emitted_image_passes_hardening_except_signature() {
        let code = crate::arm64::build_exit_program(42).unwrap();
        let img = build_macho_arm64(&code, &[]).unwrap();
        let r = inspect_macho(&img).unwrap();
        assert!(r.magic_ok && r.arm64_ok && r.pie_ok && r.pagezero_ok);
        assert!(r.wx_violations.is_empty() && r.unaligned_segments.is_empty());
        assert!(!r.has_code_signature); // attached by `codesign` on macOS
    }
}
