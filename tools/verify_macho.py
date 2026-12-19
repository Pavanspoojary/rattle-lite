#!/usr/bin/env python3
"""Minimal Mach-O 64-bit ARM64 safety checker mirroring specs/darwin/MachO.antt."""

import struct
import sys

MH_MAGIC_64 = 0xFEEDFACF
FAT_MAGIC_BE = 0xCAFEBABE
FAT_CIGAM = 0xBEBAFECA
CPU_TYPE_ARM64 = 0x0100000C
LC_SEGMENT_64 = 0x19
LC_CODE_SIGNATURE = 0x1D
VM_PROT_READ = 1
VM_PROT_WRITE = 2
VM_PROT_EXECUTE = 4
DARWIN_PAGE_SIZE = 16384


def _extract_arm64_slice(data: bytes) -> bytes:
    """Return thin Mach-O bytes; extract ARM64 slice from a universal FAT header."""
    if len(data) < 8:
        raise ValueError("file smaller than Mach-O header")
    magic_be = struct.unpack_from(">I", data, 0)[0]
    if magic_be != FAT_MAGIC_BE:
        return data
    nfat = struct.unpack_from(">I", data, 4)[0]
    for i in range(nfat):
        off = 8 + i * 20
        if off + 20 > len(data):
            raise ValueError("truncated FAT arch entry")
        cputype, _cpusub, slice_off, slice_size, _align = struct.unpack_from(">IIIII", data, off)
        if cputype == CPU_TYPE_ARM64:
            if slice_off + slice_size > len(data):
                raise ValueError("truncated ARM64 slice")
            return data[slice_off : slice_off + slice_size]
    raise ValueError("no ARM64 slice found in universal binary")


def inspect_macho(path: str) -> dict:
    with open(path, "rb") as f:
        data = _extract_arm64_slice(f.read())
    if len(data) < 32:
        raise ValueError("file smaller than mach_header_64")
    magic, cputype, _cpusub, _filetype, ncmds, _sizeofcmds, _flags, _res = struct.unpack_from(
        "<IIIIIIII", data, 0
    )
    offset = 32
    segments = []
    has_sig = False
    for _ in range(ncmds):
        if offset + 8 > len(data):
            raise ValueError("truncated load command header")
        cmd, cmdsize = struct.unpack_from("<II", data, offset)
        if cmdsize < 8 or offset + cmdsize > len(data):
            raise ValueError("invalid load command size")
        if cmd == LC_SEGMENT_64:
            segname, vmaddr, vmsize, _foff, _fsize, maxprot, initprot, _nsects, _sflags = (
                struct.unpack_from("<16sQQQQIIII", data, offset + 8)
            )
            name = segname.split(b"\x00", 1)[0].decode("ascii", "replace")
            segments.append({
                "name": name,
                "vmaddr": vmaddr,
                "vmsize": vmsize,
                "r": bool(initprot & VM_PROT_READ),
                "w": bool(initprot & VM_PROT_WRITE),
                "x": bool(initprot & VM_PROT_EXECUTE),
                "max_wx": bool((maxprot & VM_PROT_WRITE) and (maxprot & VM_PROT_EXECUTE)),
            })
        elif cmd == LC_CODE_SIGNATURE:
            has_sig = True
        offset += cmdsize

    wx_violations = [s["name"] for s in segments if (s["w"] and s["x"]) or s["max_wx"]]
    unaligned = [
        s["name"] for s in segments
        if s["vmsize"] > 0 and (s["vmaddr"] % DARWIN_PAGE_SIZE != 0 or s["vmsize"] % DARWIN_PAGE_SIZE != 0)
    ]
    safe = (
        magic == MH_MAGIC_64
        and cputype == CPU_TYPE_ARM64
        and has_sig
        and not wx_violations
        and not unaligned
    )
    return {
        "safe": safe,
        "magic_ok": magic == MH_MAGIC_64,
        "arm64_ok": cputype == CPU_TYPE_ARM64,
        "has_code_signature": has_sig,
        "wx_violations": wx_violations,
        "unaligned_segments": unaligned,
        "segments": segments,
    }


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: verify_macho.py <binary>", file=sys.stderr)
        return 2
    res = inspect_macho(sys.argv[1])
    for k in ("safe", "magic_ok", "arm64_ok", "has_code_signature", "wx_violations", "unaligned_segments"):
        print(f"{k}: {res[k]}")
    return 0 if res["safe"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
