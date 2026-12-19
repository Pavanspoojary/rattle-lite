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
- Phase 2/3: Core seams, Darwin/ARM64 specs, offline emitter property proofs (`EmitterProps.antt`, `DecodeProof.antt`), and formal Seatbelt contract (`Sandbox.antt`) verified via `antt check` (16 modules, 91 declarations admitted, 0 rejected, 0 warnings, 0.12s incremental) and `antt-core` slow kernel (`axioms: none`, `passed`).
- Phase 4/5/6 (100% Rust + AnTT): Zero-dependency `crates/rmac/` (`std` only, `overflow-checks = true`, `lto = "thin"`, `debug = 0`) covers ARM64 baseline emission, 16 KiB-aligned W^X + PIE + `__PAGEZERO` Mach-O writing & verification, Hardened Runtime (`codesign --options=runtime`) + deny-default macOS Seatbelt sandboxing (`sandbox.rs`, tested executing `add_exit` on Apple Silicon: `mir-ok`, `exit=42`), MIR lowering + proof certificate emission, FIPS 180-4 SHA-256 digest-safe cache GC, and per-function incremental proof receipt caching (`cache.rs`). Compiled on Colab `5dece6` in **6.31s** (**530 KB** binary, **10/10** tests passed, 0 warnings).
