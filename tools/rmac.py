#!/usr/bin/env python3
"""Lean CLI (`rmac`) for emitting, signing, and verifying rattle-lite ARM64 Mach-O binaries."""

import argparse
import os
import platform
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from emitter.arm64 import build_exit_program, build_write_and_exit_program  # noqa: E402
from emitter.macho import build_macho_arm64  # noqa: E402
from tools.verify_macho import inspect_macho  # noqa: E402


def _write_and_sign(path: Path, data: bytes, sign: bool) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    os.chmod(path, 0o755)
    if sign and platform.system() == "Darwin":
        subprocess.run(["codesign", "--force", "-s", "-", str(path)], check=True)


def main() -> int:
    parser = argparse.ArgumentParser(prog="rmac", description="rattle-lite ARM64 Mach-O CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_exit = sub.add_parser("emit-exit", help="Emit verified exit(code) ARM64 Mach-O binary")
    p_exit.add_argument("code", type=int)
    p_exit.add_argument("-o", "--output", required=True, type=Path)
    p_exit.add_argument("--no-sign", action="store_true")

    p_hello = sub.add_parser("emit-write", help="Emit write(1, msg)+exit(code) ARM64 Mach-O binary")
    p_hello.add_argument("message", type=str)
    p_hello.add_argument("--exit-code", type=int, default=0)
    p_hello.add_argument("-o", "--output", required=True, type=Path)
    p_hello.add_argument("--no-sign", action="store_true")

    p_ver = sub.add_parser("verify", help="Verify Mach-O 64-bit ARM64 W^X and signature invariants")
    p_ver.add_argument("binary", type=Path)

    args = parser.parse_args()
    if args.cmd == "emit-exit":
        code = build_exit_program(args.code)
        image = build_macho_arm64(code)
        _write_and_sign(args.output, image, sign=not args.no_sign)
    elif args.cmd == "emit-write":
        msg = args.message.encode("utf-8") + b"\n"
        code, rodata = build_write_and_exit_program(msg, args.exit_code)
        image = build_macho_arm64(code, rodata)
        _write_and_sign(args.output, image, sign=not args.no_sign)
    elif args.cmd == "verify":
        res = inspect_macho(str(args.binary))
        for k in ("safe", "magic_ok", "arm64_ok", "has_code_signature", "wx_violations", "unaligned_segments"):
            print(f"{k}: {res[k]}")
        return 0 if res["safe"] else 1

    if not args.no_sign and platform.system() == "Darwin":
        res = inspect_macho(str(args.output))
        if not res["safe"]:
            print(f"verification failed: {res}", file=sys.stderr)
            return 1
        print(f"emitted & verified: {args.output} ({args.output.stat().st_size} bytes)")
    else:
        print(f"emitted (unsigned): {args.output} ({args.output.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
