# rattle-lite

Low-compute, Apple Silicon (`arm64` / macOS) verified compiler core adapted from [anthropics/rattle](https://github.com/anthropics/rattle).

**100% Rust (`std` only) + AnTT formal specs.** Zero Python runtime, zero external Cargo dependencies, zero `clang`/`ld` required to emit runnable Mach-O binaries.

> Research prototype. Not security audited. Do not use for untrusted or malicious inputs.

## Architecture Seams

| Upstream (`anthropics/rattle`) | `rattle-lite` Replacement | Role |
|---|---|---|
| `logic/semantics/` (OS-agnostic) | Kept unchanged | Syscall-log contract design |
| `Budget.antt` (4 KiB Linux pages) | `specs/target/PageBudget.antt` | **16 KiB** Apple Silicon VM pages |
| `X86User.Abi.Sysno` + `linux_calls` | `specs/darwin/Sysno.antt` | Minimal 13-call userspace Darwin table (SDK-verified) |
| `X86User.Abi.Elf` + `HasNoWritableCode` | `specs/darwin/MachO.antt` | 64-bit `arm64` Mach-O W^X + signature contract |
| `X86.Isa` + `x86-model/` | `specs/arm64/{Subset,Encode,ControlFlow,DecodeProof,EmitterProps}.antt` | Fixed 32-bit A64 subset, `x18` excluded, 16-byte `SP` |
| — | `specs/darwin/Sandbox.antt` | Deny-default Seatbelt + Hardened Runtime policy |
| `codegen/{baseline,quick,optimizing}` | `crates/rmac/src/{arm64,mir,macho}.rs` | Single zero-dep baseline emitter + Mach-O writer |
| Bazel + 5-stage bootstrap | `crates/rmac/src/{cache,gc,sandbox,main}.rs` | Per-function SHA-256 receipts, cache GC, Seatbelt runner |

## Components (`crates/rmac/`)

- **`arm64.rs`**: Fixed 32-bit AArch64 encoder (`MOVZ`, `MOVK`, `ADD`/`SUB` imm & reg, `MUL`, `CMP`, `CSET`, `B`, `BL`, `B.cond`, `STP`/`LDP` FP/LR, `STR`/`LDR` SP-relative, `ADR`, `SVC #0x80`, `RET`). Blocks Darwin-reserved `x18` and enforces 16-byte `SP` alignment.
- **`mir.rs`**: Typed MIR subset (`Const`, `Add`, `Sub`, `SubImm`, `Mul`, `CmpEq`, `CmpLt`, `StoreSlot`, `LoadSlot`, `Label`, `Jump`, `BranchIfGtImm`, `BranchIfEqZero`, `Write`, `Exit`), step-bounded interpreter, 2-pass ARM64 lowering, and `.antt` proof certificate emitter.
- **`macho.rs`**: 16 KiB-aligned 64-bit ARM64 Mach-O writer and verifier (enforces `MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_PIE`, `__PAGEZERO` `PROT_NONE`, zero W+X segments, 16 KiB alignment, `LC_CODE_SIGNATURE`, universal FAT slice parsing).
- **`cache.rs`**: Per-function incremental proof receipt cache keyed on `sha256(spec_digest || fn_name || payload)`.
- **`gc.rs`**: Pure-Rust FIPS 180-4 SHA-256 spec digest and digest-safe cache garbage collector (never touches AnTT's internal dirs).
- **`sandbox.rs`**: Deny-default macOS Seatbelt (`/usr/bin/sandbox-exec`) runner paired with `codesign --force --options=runtime -s -` (Hardened Runtime).

## CLI Usage

```sh
cargo build --release --manifest-path crates/rmac/Cargo.toml

rmac emit-exit 42 ./out_exit
rmac emit-write "hello from rattle-lite!" ./out_hello
rmac emit-add-exit ./out_add ./AddExitProof.antt
rmac emit-fact5 ./out_fact5 ./Fact5Proof.antt
rmac verify ./out_fact5
rmac run-sandboxed ./out_fact5
rmac cache-check <cache_dir> . <fn_name> <payload>
rmac cache-record <cache_dir> . <fn_name> <payload>
rmac gc <cache_dir> .
```

## Measured Benchmarks & Security Tests

Measured live on Colab (`x86_64`, 2 vCPUs, 12 GiB RAM) and Apple Silicon macOS 27.3 (`arm64`):

| Metric | Upstream `anthropics/rattle` (Official) | `rattle-lite` (Measured) |
|---|---|---|
| Build / bootstrap | **4–6 hours** (12 cores, 32 GiB RAM); `antt` ~15m / 9 GiB | `antt`+`antt-core`: **14m 07s** (2 vCPUs, 8.5 GiB peak); `rmac`: **6.34s** |
| Incremental check | Compiler rebuild ~45m (goal: `<100ms`) | `antt check`: **6.28s** cold / **0.12s** warm (~**52x** speedup) |
| Per-function receipt hit | Declaration-level cache in AnTT | **2.31 ms** SHA-256 receipt check |
| Emit binary latency | Full crate pipeline | **2.26 ms** avg (`emit-add-exit` + proof cert) |
| Disk footprint | **~10 GB** (use) / **~100 GB** (tests) / **150+ GB** (debug) | **~700 MB** total (`rattle-lite` 2.0M + `antt/target` 679M + cache 18M) |
| Output binary size | Static ELF64 | **16,400 B** unsigned / **16,736 B** Hardened Runtime signed Mach-O |
| Peak runtime perf | `zlib` **1.5x** `libdeflate` (large files); ray tracer **0.9–1.0x** Embree 4.4 | Unoptimized baseline A64 (no O3/SIMD) |

### Security Verification
- **Mach-O tamper suite (`7/7` rejected):** `bad_magic`, `no_pie`, `wx_text_maxprot`, `wx_text_initprot`, `broken_pagezero`, `unsigned_binary`, `truncated_header`.
- **macOS Seatbelt negative tests (`4/4` blocked):** file write (`EPERM`), network connect (`EPERM`), `fork()` (`EPERM`), unlisted `execve` (`EPERM`).
- **Hardened Runtime:** verified `flags=0x10002(adhoc,runtime)`.
- **AnTT proofs:** `antt check` (`0` rejected, `0` warnings) and `antt-core` slow Aeneas-verified kernel (`axioms: none`, `passed`).

## Honest `/100` Scorecard

| Category | Weight | Upstream Rattle | `rattle-lite` |
|---|---:|---:|---:|
| Formal verification depth | 25 | **24** | 8 |
| Language & stdlib completeness | 20 | **18** | 3 |
| Runtime peak performance | 15 | **15** | 4 |
| Security & isolation | 15 | 10 | **11** |
| Disk & RAM efficiency | 10 | 2 | **10** |
| Build & iteration speed | 10 | 4 | **9** |
| macOS Apple Silicon native | 5 | 0 | **5** |
| **TOTAL** | **100** | **73 / 100** | **50 / 100** |

## Scope & Honest Gaps

`rattle-lite` verifies target contracts, opcode encodings, round-trip decoders, sandbox policies, and concrete emitted MIR certificates offline in AnTT (`antt-core` slow kernel) — **not** the full `.rt` surface language, Polonius borrow checker, `core`/`alloc`/`std` libraries, or general `IsCompiledFrom` proof for arbitrary user programs (nor formal verification of the Rust source code itself via Aeneas/Verus).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
