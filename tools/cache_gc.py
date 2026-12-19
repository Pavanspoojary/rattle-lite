#!/usr/bin/env python3
"""Content-addressed cache digest and intermediate artifact GC for rattle-lite."""

import hashlib
import shutil
import sys
from pathlib import Path

INTERMEDIATE_SUFFIXES = (".tmp", ".object", ".o", ".rto", ".bodies", ".interface", ".codegen-interface")


def compute_spec_digest(root: Path) -> str:
    """SHA-256 over antt-project.json and all sorted .antt files (prevents stale caches)."""
    h = hashlib.sha256()
    project_file = root / "antt-project.json"
    if project_file.exists():
        h.update(b"antt-project.json\0")
        h.update(project_file.read_bytes())
    specs_dir = root / "specs"
    if specs_dir.is_dir():
        for p in sorted(specs_dir.rglob("*.antt")):
            rel = p.relative_to(root).as_posix().encode("utf-8")
            h.update(rel + b"\0")
            h.update(p.read_bytes())
    return h.hexdigest()


def _is_digest_dir(name: str) -> bool:
    return len(name) == 64 and all(ch in "0123456789abcdef" for ch in name)


def prune_cache(cache_dir: Path, keep_digest: str | None = None) -> tuple[int, int]:
    """Delete intermediate build files and stale 64-hex digest subdirs. Returns (files, bytes)."""
    removed_files = 0
    removed_bytes = 0
    if not cache_dir.exists():
        return 0, 0
    for entry in sorted(cache_dir.iterdir()):
        if entry.is_file() and entry.name.endswith(INTERMEDIATE_SUFFIXES):
            removed_bytes += entry.stat().st_size
            entry.unlink()
            removed_files += 1
        elif (
            entry.is_dir()
            and keep_digest is not None
            and _is_digest_dir(entry.name)
            and entry.name != keep_digest
        ):
            size = sum(f.stat().st_size for f in entry.rglob("*") if f.is_file())
            shutil.rmtree(entry)
            removed_bytes += size
            removed_files += 1
    return removed_files, removed_bytes


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: cache_gc.py <cache_dir> [project_root]", file=sys.stderr)
        return 2
    cache_dir = Path(sys.argv[1])
    digest = compute_spec_digest(Path(sys.argv[2])) if len(sys.argv) > 2 else None
    count, nbytes = prune_cache(cache_dir, keep_digest=digest)
    print(f"pruned: {count} entries ({nbytes} bytes)")
    if digest:
        print(f"active_digest: {digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
