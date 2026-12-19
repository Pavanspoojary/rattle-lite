"""Minimal 64-bit ARM64 Mach-O executable writer (zero external deps, 16 KiB aligned).

Emits a valid Apple Silicon Mach-O binary (`MH_EXECUTE`, `__PAGEZERO`, RX `__TEXT`,
`__LINKEDIT`, `LC_LOAD_DYLINKER`, `LC_LOAD_DYLIB libSystem.B.dylib`, `LC_MAIN`).
Sign with `codesign -s -` on macOS to attach `LC_CODE_SIGNATURE` for kernel execution.
"""

import struct

MH_MAGIC_64 = 0xFEEDFACF
CPU_TYPE_ARM64 = 0x0100000C
CPU_SUBTYPE_ARM64_ALL = 0
MH_EXECUTE = 2
MH_NOUNDEFS = 0x1
MH_DYLDLINK = 0x4
MH_TWOLEVEL = 0x80
MH_PIE = 0x200000

LC_SEGMENT_64 = 0x19
LC_LOAD_DYLIB = 0xC
LC_LOAD_DYLINKER = 0xE
LC_MAIN = 0x80000028
LC_BUILD_VERSION = 0x32
LC_UUID = 0x1B
LC_SYMTAB = 0x2
LC_DYSYMTAB = 0xB

PLATFORM_MACOS = 1
VM_PROT_NONE = 0
VM_PROT_READ = 1
VM_PROT_EXECUTE = 4

DARWIN_PAGE_SIZE = 16384  # 16 KiB on Apple Silicon
BASE_ADDR = 0x100000000
S_REGULAR = 0x0
S_ATTR_PURE_INSTRUCTIONS = 0x80000000
S_ATTR_SOME_INSTRUCTIONS = 0x00000400


def _align(value: int, step: int) -> int:
    return (value + step - 1) // step * step


def _pack_segment_64(
    name: bytes,
    vmaddr: int,
    vmsize: int,
    fileoff: int,
    filesize: int,
    maxprot: int,
    initprot: int,
    sections: list[bytes],
) -> bytes:
    cmdsize = 72 + sum(len(s) for s in sections)
    hdr = struct.pack(
        "<II16sQQQQIIII",
        LC_SEGMENT_64,
        cmdsize,
        name.ljust(16, b"\x00"),
        vmaddr,
        vmsize,
        fileoff,
        filesize,
        maxprot,
        initprot,
        len(sections),
        0,
    )
    return hdr + b"".join(sections)


def _pack_section_64(
    sectname: bytes,
    segname: bytes,
    addr: int,
    size: int,
    offset: int,
    align_pow2: int,
    flags: int,
) -> bytes:
    return struct.pack(
        "<16s16sQQIIIIIIII",
        sectname.ljust(16, b"\x00"),
        segname.ljust(16, b"\x00"),
        addr,
        size,
        offset,
        align_pow2,
        0,  # reloff
        0,  # nreloc
        flags,
        0,
        0,
        0,
    )


def _pack_dylinker(path: bytes) -> bytes:
    str_off = 12
    padded = path + b"\x00"
    cmdsize = _align(str_off + len(padded), 8)
    return struct.pack("<III", LC_LOAD_DYLINKER, cmdsize, str_off) + padded.ljust(
        cmdsize - str_off, b"\x00"
    )


def _pack_dylib(path: bytes) -> bytes:
    str_off = 24
    padded = path + b"\x00"
    cmdsize = _align(str_off + len(padded), 8)
    return struct.pack(
        "<IIIIII", LC_LOAD_DYLIB, cmdsize, str_off, 2, 0x05470000, 0x00010000
    ) + padded.ljust(cmdsize - str_off, b"\x00")


def _pack_build_version(min_os: int = 0x000E0000, sdk: int = 0x000F0000) -> bytes:
    return struct.pack("<IIIIII", LC_BUILD_VERSION, 24, PLATFORM_MACOS, min_os, sdk, 0)


def _pack_entry(entryoff: int) -> bytes:
    return struct.pack("<IIQQ", LC_MAIN, 24, entryoff, 0)


def _pack_symtab(symoff: int, nsyms: int, stroff: int, strsize: int) -> bytes:
    return struct.pack("<IIIIII", LC_SYMTAB, 24, symoff, nsyms, stroff, strsize)


def _pack_dysymtab() -> bytes:
    return struct.pack("<II" + "I" * 18, LC_DYSYMTAB, 80, *([0] * 18))


def build_macho_arm64(code: bytes, rodata: bytes = b"") -> bytes:
    """Assemble a minimal, 16 KiB-aligned, W^X-clean ARM64 Mach-O executable."""
    if not code or len(code) % 4 != 0:
        raise ValueError("ARM64 code length must be non-empty and a multiple of 4 bytes")

    payload = code + rodata
    # Place code right at offset 0x4000 (first full page? No, inside page 0 right after headers
    # — Mach-O convention maps __TEXT from fileoff 0 so header stays inside __TEXT!)
    code_offset = 0x400
    if code_offset + len(payload) > DARWIN_PAGE_SIZE:
        text_size = _align(code_offset + len(payload), DARWIN_PAGE_SIZE)
    else:
        text_size = DARWIN_PAGE_SIZE

    linkedit_offset = text_size
    linkedit_data = b"\x00" * 16  # Minimal empty string table for codesign compatibility
    linkedit_vmaddr = BASE_ADDR + text_size
    linkedit_vmsize = DARWIN_PAGE_SIZE

    # Load commands
    pagezero = _pack_segment_64(b"__PAGEZERO", 0, BASE_ADDR, 0, 0, VM_PROT_NONE, VM_PROT_NONE, [])
    text_sect = _pack_section_64(
        b"__text",
        b"__TEXT",
        BASE_ADDR + code_offset,
        len(code),
        code_offset,
        2,  # 2^2 = 4-byte instruction alignment
        S_REGULAR | S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
    )
    text_seg = _pack_segment_64(
        b"__TEXT",
        BASE_ADDR,
        text_size,
        0,
        text_size,
        VM_PROT_READ | VM_PROT_EXECUTE,
        VM_PROT_READ | VM_PROT_EXECUTE,
        [text_sect],
    )
    linkedit_seg = _pack_segment_64(
        b"__LINKEDIT",
        linkedit_vmaddr,
        linkedit_vmsize,
        linkedit_offset,
        len(linkedit_data),
        VM_PROT_READ,
        VM_PROT_READ,
        [],
    )
    dylinker = _pack_dylinker(b"/usr/lib/dyld")
    libsystem = _pack_dylib(b"/usr/lib/libSystem.B.dylib")
    build_ver = _pack_build_version()
    uuid_cmd = struct.pack("<II16s", LC_UUID, 24, b"rattle-lite-a64!")
    symtab = _pack_symtab(linkedit_offset, 0, linkedit_offset, len(linkedit_data))
    dysymtab = _pack_dysymtab()
    main_cmd = _pack_entry(code_offset)

    cmds = [
        pagezero,
        text_seg,
        linkedit_seg,
        dylinker,
        libsystem,
        build_ver,
        uuid_cmd,
        symtab,
        dysymtab,
        main_cmd,
    ]
    cmds_blob = b"".join(cmds)
    header_size = 32
    if header_size + len(cmds_blob) > code_offset:
        raise ValueError("Mach-O load commands exceed reserved code_offset")

    header = struct.pack(
        "<IIIIIIII",
        MH_MAGIC_64,
        CPU_TYPE_ARM64,
        CPU_SUBTYPE_ARM64_ALL,
        MH_EXECUTE,
        len(cmds),
        len(cmds_blob),
        MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE,
        0,
    )

    image = bytearray(linkedit_offset + len(linkedit_data))
    image[0:header_size] = header
    image[header_size : header_size + len(cmds_blob)] = cmds_blob
    image[code_offset : code_offset + len(payload)] = payload
    image[linkedit_offset : linkedit_offset + len(linkedit_data)] = linkedit_data
    return bytes(image)
