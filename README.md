# rattle-lite

Minimal, Apple Silicon (`arm64` / macOS) adaptation of [anthropics/rattle](https://github.com/anthropics/rattle) preserving the end-to-end verification seam (`IsBuiltFrom` -> `IsCompiledFrom`) without `mathlib`, Bazel, Stages 1-5 bootstrap, `quick`, or `O3`.

## Architecture Seams

| Upstream (`rattle/`) | Replacement (`rattle-lite/`) | Notes |
|---|---|---|
| `logic/semantics/` + `logic/{sep,types,contracts,typing}` | Reuse unchanged | OS-agnostic syscall-log semantics |
| `refinement/behavior/src/Budget.antt` (4 KiB pages) | `specs/target/PageBudget.antt` (16 KiB pages) | Apple Silicon VM page size is 16,384 bytes |
| `X86User.Abi.Sysno` + `linux_calls` | `specs/darwin/Sysno.antt` | Minimal userspace Darwin runtime/syscall table |
| `X86User.Abi.Elf` + `HasNoWritableCode` | `specs/darwin/MachO.antt` | 64-bit `arm64` Mach-O segments, no W+X, ad-hoc signature |
| `X86.Isa` + `x86-model/` | `specs/arm64/Subset.antt` | Minimal EL0 AArch64 subset (32-bit fixed width, `x18` reserved) |
| `codegen/{baseline,quick,optimizing}` | `arm64` `baseline` only (Phase 4) | Same `Program.antt` theorem at ~1/12th the size |

## Status

- Phase 1: `antt` (72 MB) + `antt-core` (7.8 MB) built cleanly on Colab (`5dece6`, `x86_64` Linux, `-j 2`, `lto = "thin"`, `debug = 0`, `overflow-checks = true`, 14m 07s, peak RAM 8.5 GiB, 679 MB `target/`).
- Phase 2/3: Core seams and Darwin/ARM64 specs verified via `antt check` (13 modules, 66 declarations admitted, 0 rejected, 0 warnings, 0.16s incremental) and `antt-core` slow kernel (`axioms: none`, `passed`).
- Phase 4: Zero-dependency `emitter/arm64.py` + `emitter/macho.py` + `tools/verify_macho.py` + `tools/rmac.py` emit real 16 KiB-aligned, W^X-clean, ad-hoc signed ARM64 Mach-O binaries (16,736 bytes, zero `clang`/`ld`) verified executing natively on Apple Silicon.
- Phase 5: End-to-end MIR lowering (`emitter/mir.py`), generated AnTT proof certificates (`specs/arm64/AddExitProof.antt`), content-addressed cache GC (`tools/cache_gc.py`), and differential test suite (`tests/test_e2e.py`, 3/3 passed in 0.21s) complete.
- Phase 6: Zero-dependency Rust crate `crates/rmac/` (`std` only, `overflow-checks = true`, `lto = "thin"`, `debug = 0`) compiled on Colab `5dece6` in **4.89s** into a **445 KB** binary with **byte-for-byte SHA-256 parity** against Python `rmac.py` on `exit42`, `hello`, and `add_exit`.
