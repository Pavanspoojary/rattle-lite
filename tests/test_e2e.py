#!/usr/bin/env python3
"""End-to-end differential, Mach-O safety, x18 guard, and cache GC tests for rattle-lite."""

import json
import platform
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from emitter.arm64 import check_gpr  # noqa: E402
from emitter.mir import interpret_mir  # noqa: E402
from tools.cache_gc import compute_spec_digest, prune_cache  # noqa: E402
from tools.verify_macho import inspect_macho  # noqa: E402


class RattleLiteE2ETests(unittest.TestCase):
    def test_x18_rejected(self) -> None:
        with self.assertRaises(ValueError):
            check_gpr(18)

    def test_mir_differential_execution(self) -> None:
        mir_path = ROOT / "examples" / "add_exit.json"
        ops = json.loads(mir_path.read_text(encoding="utf-8"))
        want_stdout, want_code = interpret_mir(ops)

        with tempfile.TemporaryDirectory() as tmp:
            out_bin = Path(tmp) / "add_exit"
            out_proof = Path(tmp) / "MirProof.antt"
            r = subprocess.run(
                [sys.executable, str(ROOT / "tools" / "rmac.py"), "build-mir", str(mir_path), "-o", str(out_bin), "--emit-proof", str(out_proof)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertTrue(out_proof.exists())
            self.assertIn("call_write_allowed", out_proof.read_text(encoding="utf-8"))
            self.assertIn("call_exit_allowed", out_proof.read_text(encoding="utf-8"))

            if platform.system() == "Darwin" and platform.machine() == "arm64":
                ver = inspect_macho(str(out_bin))
                self.assertTrue(ver["safe"], ver)
                run = subprocess.run([str(out_bin)], capture_output=True)
                self.assertEqual(run.stdout, want_stdout)
                self.assertEqual(run.returncode, want_code)

    def test_cache_gc_prunes_stale_and_intermediates(self) -> None:
        digest = compute_spec_digest(ROOT)
        self.assertEqual(len(digest), 64)
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            keep = cache / digest
            stale = cache / ("0" * 64)
            keep.mkdir()
            stale.mkdir()
            (keep / "ok.oantt").write_bytes(b"ok")
            (stale / "old.oantt").write_bytes(b"old")
            (cache / "scratch.object").write_bytes(b"tmp")
            count, nbytes = prune_cache(cache, keep_digest=digest)
            self.assertEqual(count, 2)
            self.assertGreater(nbytes, 0)
            self.assertTrue(keep.exists())
            self.assertFalse(stale.exists())
            self.assertFalse((cache / "scratch.object").exists())


if __name__ == "__main__":
    unittest.main()
