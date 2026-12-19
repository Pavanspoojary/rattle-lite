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
| `X86User.Abi.Elf` + `HasNoWritableCode` | `specs/darwin/{MachO,MachOLaws}.antt` | 64-bit `arm64` Mach-O W^X + universal `∀` safety laws |
| `X86.Isa` + `x86-model/` | `specs/arm64/{Subset,Encode,ControlFlow,DecodeProof,EmitterProps,Concurrency,ConcurrencyLaws}.antt` | Fixed 32-bit A64 subset, `x18` excluded, 16-byte `SP`, acquire-release laws |
| Memory & isolation specs | `specs/darwin/{Memory,MemoryLaws,Sandbox}.antt` | RW-only 16 KiB heap lifecycle `∀` laws + deny-default Seatbelt policy |
| MIR optimizer soundness | `specs/mir/OptSoundness.antt` | Structural induction proof `fold_sound` (`0` native code, `0` axioms) |
| `codegen/{baseline,quick,optimizing}` | `crates/rmac/src/{arm64,mir,opt,macho}.rs` | Baseline emitter + basic-block constant folding/DCE + Mach-O writer |
| Bazel + 5-stage bootstrap | `crates/rmac/src/{cache,gc,verify_antt,sandbox,main}.rs` | Per-function SHA-256 receipts, proof driver, cache GC, Seatbelt runner |

## Components (`crates/rmac/`)

- **`arm64.rs`**: Fixed 32-bit AArch64 encoder (`MOVZ`, `MOVN`, `MOVK`, `ADD`/`SUB` imm & reg, `MUL`, `CMP`, `CSET`, `B`, `BL`, `B.cond`, `STP`/`LDP` FP/LR, `STR`/`LDR` SP-relative, `LDAR`, `STLR`, `DMB ISH`, `ADR`, `SVC #0x80`, `RET`). Blocks Darwin-reserved `x18` and enforces 16-byte `SP` alignment.
- **`mir.rs`**: Typed MIR subset (`Const`, `Add`, `Sub`, `SubImm`, `Mul`, `CmpEq`, `CmpLt`, `StoreSlot`, `LoadSlot`, `MmapAnon`, `Munmap`, `AtomicStoreRel`, `AtomicLoadAcq`, `Barrier`, `Label`, `Jump`, `BranchIfGtImm`, `BranchIfEqZero`, `Write`, `Exit`), step-bounded interpreter (catches UAF & double-unmap), 2-pass ARM64 lowering, and `.antt` proof certificate emitter.
- **`opt.rs`**: Single-pass basic-block constant folding and dead-`Const` elimination (conservative across control-flow boundaries; folds `add_exit` from **11 → 9 A64 words**).
- **`macho.rs`**: 16 KiB-aligned 64-bit ARM64 Mach-O writer and verifier (enforces `MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_PIE`, `__PAGEZERO` `PROT_NONE`, zero W+X segments, 16 KiB alignment, `LC_CODE_SIGNATURE`, universal FAT slice parsing).
- **`cache.rs`**: Per-function incremental proof receipt cache keyed on `sha256(spec_digest || fn_name || payload)`.
- **`verify_antt.rs`**: Direct `antt` + `antt-core` proof verification runner short-circuited by `cache.rs` receipts (`ANTT_BIN`, `ANTT_CORE_BIN`; **8.79s cold / 3.07 ms warm ≈ 2,864x speedup**).
- **`gc.rs`**: Pure-Rust FIPS 180-4 SHA-256 spec digest and digest-safe cache garbage collector (never touches AnTT's internal dirs).
- **`sandbox.rs`**: Deny-default macOS Seatbelt (`/usr/bin/sandbox-exec`) runner paired with `codesign --force --options=runtime -s -` (Hardened Runtime).

## CLI Usage

```sh
cargo build --release --manifest-path crates/rmac/Cargo.toml

rmac emit-exit 42 ./out_exit
rmac emit-write "hello from rattle-lite!" ./out_hello
rmac emit-add-exit ./out_add ./AddExitProof.antt
rmac emit-fact5 ./out_fact5 ./Fact5Proof.antt
rmac emit-heap ./out_heap ./HeapProof.antt
rmac verify ./out_heap
rmac run-sandboxed ./out_heap
rmac verify-proofs . <cache_dir> [RattleMac.darwin.Memory.freed_page_blocked]
rmac cache-check <cache_dir> . <fn_name> <payload>
rmac cache-record <cache_dir> . <fn_name> <payload>
rmac gc <cache_dir> .
```

## Measured Benchmarks & Security Tests

Measured live on Colab (`x86_64`, 2 vCPUs, 12 GiB RAM) and Apple Silicon macOS 27.3 (`arm64`):

| Metric | Upstream `anthropics/rattle` (Official) | `rattle-lite` (Measured) |
|---|---|---|
| Build / bootstrap | **4–6 hours** (12 cores, 32 GiB RAM); `antt` ~15m / 9 GiB | `antt`+`antt-core`: **14m 07s** (2 vCPUs, 8.5 GiB peak); `rmac`: **8.59s** |
| Full proof check (cold vs warm) | Compiler rebuild ~45m (goal: `<100ms`) | `verify-proofs`: **8.79s** cold (140 modules + `antt-core`) / **3.07 ms** warm (**~2,864x** speedup) |
| AnTT incremental check | Declaration-level cache in AnTT | **6.28s** cold / **0.12s** warm (~**52x** speedup); **2.31 ms** receipt hit |
| Emit latency & opt | Full crate pipeline | **2.26 ms** avg; `opt.rs` folds `add_exit` **11 → 9** A64 words (-18%) |
| Disk footprint | **~10 GB** (use) / **~100 GB** (tests) / **150+ GB** (debug) | **~700 MB** total (`rattle-lite` 2.0M + `antt/target` 679M + cache 18M) |
| Compiler / output size | Full `rattle` + musl + AnTT / static ELF64 | `rmac`: **636 KB** (`std` only); output: **16,400 B** unsigned / **16,736 B** signed Mach-O |
| Peak runtime perf | `zlib` **1.5x** `libdeflate` (large files); ray tracer **0.9–1.0x** Embree 4.4 | Baseline A64 + basic-block constant folding/DCE (no O3/SIMD) |

### Security & Verification Results
- **Rust unit tests:** **16/16 passed (0.00s), 0 warnings** (`arm64`, `mir`, `opt`, `macho`, `cache`, `gc`, `sandbox`).
- **Mach-O tamper suite (`7/7` rejected):** `bad_magic`, `no_pie`, `wx_text_maxprot`, `wx_text_initprot`, `broken_pagezero`, `unsigned_binary`, `truncated_header`.
- **macOS Seatbelt negative tests (`4/4` blocked):** file write (`EPERM`), network connect (`EPERM`), `fork()` (`EPERM`), unlisted `execve` (`EPERM`).
- **Live sandboxed execution:** `fact5_rs` (`fact5-ok`, `exit=120`) and `heap_rs` (`mmap` 16 KiB RW + `STLR`/`DMB ISH`/`LDAR` + `munmap` → `heap-ok`, `exit=77`), Hardened Runtime `flags=0x10002(adhoc,runtime)`.
- **AnTT proofs:** **24 `RattleMac` modules, 164 declarations admitted, 0 rejected, 0 warnings** (`6.60s` fresh cache); **8/8** universal `∀`-quantified theorems (`MachOLaws`, `MemoryLaws`, `ConcurrencyLaws`, inductive `OptSoundness.fold_sound`) passed `antt-core` slow Aeneas-verified kernel with **`axioms: none`**.

## Honest `/100` Scorecard

| Category | Weight | Upstream Rattle | `rattle-lite` |
|---|---:|---:|---:|
| Formal verification depth | 30 | **29** | 16 |
| Language & stdlib completeness | 20 | **18** | 5 |
| Runtime peak performance | 15 | **15** | 5 |
| Security & isolation | 15 | 10 | **12** |
| Disk & RAM efficiency | 10 | 2 | **10** |
| Build & iteration speed | 10 | 4 | **9** |
| **TOTAL** | **100** | **78 / 100** | **57 / 100** |

## Scope & Honest Gaps

`rattle-lite` verifies target contracts, opcode encodings, round-trip decoders, memory/concurrency policies, sandbox policies, and emitted MIR certificates offline in AnTT (`antt-core` slow kernel) — **not** the full `.rt` surface language, Polonius borrow checker, `core`/`alloc`/`std` libraries, true in-process `antt` Rust library linking (would bloat `rmac` from **636 KB** to ~72 MB+), or general `IsCompiledFrom` proof for arbitrary user programs (nor formal verification of the Rust source code itself via Aeneas/Verus).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
