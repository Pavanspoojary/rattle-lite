# rattle-lite

Low-compute, Apple Silicon (`arm64` / macOS) verified compiler core adapted from [anthropics/rattle](https://github.com/anthropics/rattle).

**100% Rust (`std` only) + AnTT formal specs.** Zero Python runtime, zero external Cargo dependencies, zero `clang`/`ld` required to emit runnable, signed Mach-O binaries.

> Research prototype. Not security audited. Do not use for untrusted or malicious inputs.

## Architecture Seams

| Upstream (`anthropics/rattle`) | `rattle-lite` Replacement | Role |
|---|---|---|
| `logic/semantics/` (OS-agnostic) | Kept unchanged | Syscall-log contract design |
| `Budget.antt` (4 KiB Linux pages) | `specs/target/PageBudget.antt` | **16 KiB** Apple Silicon VM pages |
| `X86User.Abi.Sysno` + `linux_calls` | `specs/darwin/Sysno.antt` | Minimal 13-call userspace Darwin table (SDK-verified) |
| `X86User.Abi.Elf` + `HasNoWritableCode` | `specs/darwin/{MachO,MachOLaws}.antt` | 64-bit `arm64` Mach-O W^X + universal `∀` safety laws |
| `X86.Isa` + `x86-model/` | `specs/arm64/{Subset,Encode,ControlFlow,DecodeProof,EmitterProps,Concurrency,ConcurrencyLaws}.antt` | Fixed 32-bit A64 subset, `x18` excluded, 16-byte `SP`, acquire-release laws |
| Memory, ownership & isolation specs | `specs/darwin/{Memory,MemoryLaws,MoveLaws,Sandbox}.antt` | RW-only 16 KiB heap lifecycle, linear `PageBuf` move laws, deny-default Seatbelt policy |
| MIR optimizer soundness | `specs/mir/OptSoundness.antt` | Structural induction `fold_sound` + `div_nonzero_guard` (`0` native code, `0` axioms) |
| Minimal stdlib laws | `specs/std/StdLaws.antt` + `stdlib/{core,alloc,io}.rt` | Auto-inlined `min`/`max`/`clamp`/`abs_diff`/`assert_eq_u64`/`PageBuf`/I/O reusing `std.Nat` |
| `.rt` frontend & lowering | `crates/rmac/src/{front,check,arm64,mir,opt,macho}.rs` | Recursive-descent `.rt` parser, linear UAF/double-free/leak checker, AAPCS64 frames, Mach-O writer |
| Bazel + 5-stage bootstrap | `crates/rmac/src/{cache,gc,verify_antt,sandbox,main}.rs` | Per-function SHA-256 receipts, proof driver, cache GC, Seatbelt runner |

## Components (`crates/rmac/`)

- **`front.rs`**: Zero-dep recursive-descent lexer and parser for the `.rt` subset (`fn`, `requires`/`ensures`, `u8`/`u64`/`i64`/`bool`/`()`/`PageBuf`, `let [mut]`, `if`/`else`, `while`, `return`, arithmetic `+ - * / %`, comparisons `== != < <= > >=`, calls, `write`, `read`, `alloc_page`, `free_page`, `store`, `load`, `assert`).
- **`check.rs`**: Type-checker, reachability-based stdlib merger (`merge_reachable_stdlib`), linear `PageBuf` ownership verifier (`Live | Moved | Freed` rejecting compile-time UAF, double-free, use-after-move, and leaks), MIR lowering, and contract summary extractor.
- **`arm64.rs`**: Fixed 32-bit AArch64 encoder (`MOVZ`, `MOVN`, `MOVK`, `ADD`/`SUB`, `MUL`, `SDIV`, `UDIV`, `MSUB`, `CMP`, `CSET`, `B`, `BL`, `B.cond`, `STP`/`LDP` FP/LR, `STR`/`LDR` SP-relative/base/indexed, `LDAR`, `STLR`, `DMB ISH`, `ADR`, `SVC #0x80`, `RET`). Hard-blocks Darwin-reserved `x18` and enforces 16-byte `SP`.
- **`mir.rs`**: Typed MIR with arithmetic, `Div`/`Rem`, `LoadAt`/`StoreAt`, `Read`, `Write`/`WriteOwned`, `MmapAnon`/`Munmap`, atomics, `FnEntry`/`Call`/`Ret` (AAPCS64 callee-saved `x19..x28` + `FP/LR` frames supporting recursion), step-bounded call-stack interpreter, 2-pass lowering, and `.antt` proof emitter.
- **`opt.rs`**: Single-pass basic-block constant folding and dead-`Const` elimination (`closed_tail`, safe `/ 0` non-folding, conservative across `Call`/`Ret`/`FnEntry`/branches). Folds `add_exit` **11 -> 9**, `fib` **122 -> 120**, `heap_safe` **85 -> 81**, `core_demo` **443 -> 441** A64 words.
- **`macho.rs`**: 16 KiB-aligned 64-bit ARM64 Mach-O writer and verifier (`MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_PIE`, `__PAGEZERO` `PROT_NONE`, zero W+X, 16 KiB alignment, `LC_CODE_SIGNATURE`, universal FAT slice parsing).
- **`cache.rs` / `gc.rs` / `verify_antt.rs`**: Pure-Rust SHA-256 spec digest, digest-safe cache GC, and scoped proof receipts (see the Mac comparison below).
- **`sandbox.rs`**: Deny-default macOS Seatbelt (`/usr/bin/sandbox-exec`) runner paired with `codesign --force --options=runtime -s -` (Hardened Runtime).

## CLI Usage

```sh
cargo +stable build --release --manifest-path crates/rmac/Cargo.toml
export PATH="$PWD/crates/rmac/target/release:$PATH"

rmac build examples/fib.rt ./out_fib --opt --emit-proof ./FibProof.antt
rmac build examples/heap_safe.rt ./out_heap --opt --emit-proof ./HeapProof.antt
rmac build examples/core_demo.rt ./out_core --opt --emit-proof ./CoreProof.antt
rmac verify ./out_core
rmac run-sandboxed ./out_core

rmac emit-exit 42 ./out_exit
rmac emit-write "hello from rattle-lite!" ./out_hello
rmac emit-add-exit ./out_add ./AddExitProof.antt
rmac emit-fact5 ./out_fact5 ./Fact5Proof.antt
rmac emit-heap ./out_heap_demo ./HeapDemoProof.antt
export ANTT_BIN="$PWD/../rattle/antt/target/release/antt"
cache="$HOME/Library/Caches/rattle-lite"
rmac verify-proofs . "$cache"
rmac verify-proofs . "$cache" --source RattleMac.mir.OptSoundness.fold_sound
rmac gc "$cache" .
```

## What verification covers

- **Project.** `verify-proofs` runs `antt check --no-cache -j 1` on a miss. A hit uses the local receipt and launches no checker.
- **Named source declaration.** `--source RattleMac.mir.OptSoundness.fold_sound` runs `antt type --no-cache -j 1` on the declaring file and its imports. It checks that file and looks up the admitted name. Use dot-separated ASCII identifiers under `RattleMac`. A source receipt cannot satisfy a project or core request.
- **Core replay.** A positional theorem requires `ANTT_CORE_BIN`. On a miss both project checking and `antt-core --show` must succeed. The upstream build tested here uses Linux’s `/proc/self/exe` for its module cache and a Linux-only proved kernel. On macOS replay fails without issuing a receipt. There is no automatic fallback.
- **Executable.** `rmac verify` checks Mach-O layout and signature command presence. Run `codesign --verify --strict ./out_fib` to validate the signature. The Apple Silicon test compares signed instructions at the entry point against ARM64 lowering and compares native output and exit status with the MIR interpreter.
- **Generated AnTT.** `--emit-proof` writes source. To check it, emit to `specs/FibGenerated.antt` in a scratch copy of the project, add `pub mod FibGenerated` to `specs/Lib.antt`, and run `"$ANTT_BIN" check --no-cache specs/FibGenerated.antt`. The declarations check selected properties such as frame alignment. Contracts remain comments. These checks do not establish end-to-end equivalence of source and executable.

Use a private cache with trusted inputs. Receipts cover the project manifest, local spec contents and paths, check scope, name and configured checker paths. Older ambiguous receipts are ignored. Use a fresh cache after changing mounted libraries, replacing a checker in place or changing what PATH resolves. Keep inputs stable during a check. `gc` removes obsolete digest directories.

## Test on Apple Silicon

Run these from the repository root with the sibling Rattle checkout and its release AnTT binary. The extended test uses the system signing, APFS copy and Seatbelt tools. Ordinary builds and the default test run skip this extra work.

```sh
export ANTT_BIN="$PWD/../rattle/antt/target/release/antt"
cargo +stable test --release --locked -j1 --manifest-path crates/rmac/Cargo.toml -- --include-ignored --test-threads=1
"$ANTT_BIN" check --no-cache -j 1 .
for law in specs/arm64/ConcurrencyLaws.antt specs/darwin/*Laws.antt specs/mir/OptSoundness.antt specs/std/StdLaws.antt
do
    "$ANTT_BIN" report --no-cache "$law" || exit 1
done
```

All **29 tests passed** on an Apple M4. The [upstream test instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#testing) and [program variants](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/README.md) inform these checks.

| Check | Local evidence |
|---|---|
| Programs | Plain and optimized builds of `fib`, `heap_safe` and `core_demo` passed Mach-O inspection and strict signature verification. All six ran under Seatbelt with the expected stdout and exit codes 55, 77 and 42 respectively. |
| Reproducibility | Two builds of each configuration produced identical signed bytes and AnTT source at the same output path. |
| Rejections | Both modes rejected `uaf_fail` for use after free and `leak_fail` for a live page. Neither left a binary or proof. |
| Proof variants | AnTT checked all six generated modules independently. It accepted a harmless comment and rejected a claim that ARM64 instructions occupy five bytes with a type mismatch in `fixed_width_a64`. |
| Project and laws | 3,797 declarations passed across 148 modules, including 196 in 27 local modules. All six law reports were accepted with zero holes, empty `assumed` and empty `on_trust`. Native Nat answers appeared in three reports. |

Rattle-lite has no self-hosted bootstrap or proof of its Rust compiler. These are local regression and proof checks. Upstream’s Linux/x86 Bazel suite and compiler verdict targets were not run.

## Full verification resource measurements

Both worker counts checked the same 3,797 declarations with caching disabled. The one-worker default keeps the lower CPU and memory use. The two-worker trial reached 0.67 seconds but exceeded both budgets.

| Mac workload | Wall time | CPU time | Peak RSS | Highest sampled CPU | Disk bytes written |
|---|---:|---:|---:|---:|---:|
| `rmac verify-proofs`, fresh cache | 1.179 s | 1.177 s | 92.1 MiB | 100.3% | 4,096 |
| Same command, receipt hit | 2.23 ms | 1.91 ms | 1.83 MiB | Too short to sample | 0 |
| `antt check --no-cache -j 1 .` | 1.185 s | 1.184 s | 92.4 MiB | 100.0% | 0 |
| `antt check --no-cache -j 2 .` | 0.656 s | 1.236 s | 119.0 MiB | 202.4% | 0 |

Three alternating trials per row used macOS `wait4` for CPU time and peak RSS and `proc_pid_rusage` for process CPU deltas and disk accounting. Times and RSS are medians. CPU peaks use the highest complete sample at roughly 100 ms intervals, with 100% representing one core. Shorter spikes may be missed. Sampling and worker coordination can put a reading slightly above the worker count.

The driver wrote one 64-byte receipt. macOS charged it 4 KiB of disk output and 20–52 KiB of logical writes on fresh runs. The checker showed zero writes, as did repeated receipt hits. These are per-process OS counters, not physical SSD wear. A receipt hit skips full verification.

### M4 checker experiments

On an M4 MacBook Air, we compared the installed release checker with each temporary build, reversing the run order after each pair. The table shows medians for `antt check --no-cache -j 1 .`. All builds stayed near one core and recorded zero disk writes during checking. Build costs are excluded.

| Trial | Pairs | Wall time, installed → trial | CPU time, installed → trial | Peak RSS, installed → trial |
|---|---:|---:|---:|---:|
| M4-targeted link with fat LTO | 4 | 1.172 → 1.164 s | 1.171 → 1.163 s | 92.27 → 92.31 MiB |
| M4 build with changes to identifier handling, integer decoding, export lookup and node allocation | 5 | 1.180 → 1.201 s | 1.180 → 1.201 s | 92.44 → 95.14 MiB |

The first difference was within run-to-run variation. The second build disabled link-time optimization to fit the disk budget, so its results cannot isolate the source changes. Neither build met the 0.67 s target. About two thirds of the checking thread samples were in refinement, including its callees. Reaching 0.67 s on one core would require roughly 43% less CPU time.

Across three fresh-cache pairs, `rmac verify-proofs` with the installed checker took 1.198 s wall and 1.191 s CPU, with 92.4 MiB peak RSS, 100.13% highest sampled CPU and 4,096 bytes of disk output. The modified build took 1.195 s wall and 1.193 s CPU with 95.2 MiB peak RSS and the same disk output. The installed checker remains unchanged.

Both builds matched the installed checker's module reports, step counts and trust results. To audit this revision for skipped checks, run the following separately from timing with `ANTT_BIN` set as above and `jq` installed. Update the expected counts when the project changes.

```sh
"$ANTT_BIN" report --no-cache -j 1 . | jq -e '
  .verdict == "accepted" and .sums.modules == 148 and .sums.admitted == 3797 and
  (.modules | length == 148 and all(.[];
    .kernel_checked and .elaborated_this_run and
    .reused_declarations == 0 and .counts.with_holes == 0))'
```

## Apple Silicon comparison

The release compiler shrank from **778,816 to 659,536 bytes** with release symbols stripped. Signed Fibonacci binaries stayed at 16,736 bytes. Each successful check writes one 64-byte receipt on a miss. A hit writes none. Distinct scopes have separate receipts.

The table compares revision `4b5d032` with this release on the same arm64 Mac and Rust 1.100.1. Each cell shows baseline → current medians from alternating runs. Wall time includes process startup. CPU time sums user and system time from `wait4`. RSS is the median of each run’s peak resident size.

| Workload | Runs per version | Wall time (ms) | CPU time (ms) | Peak RSS (KiB) |
|---|---:|---:|---:|---:|
| Empty project cache | 5 | 666 → 1,189 | 1,237 → 1,186 | 122,752 → 94,944 |
| One spec comment changed | 5 | 668 → 1,195 | 1,250 → 1,193 | 123,312 → 94,912 |
| Unchanged project | 35 | 2.034 → 1.965 | 1.622 → 1.564 | 1,888 → 1,888 |
| Fibonacci build | 20 | 15.54 → 15.42 | 13.01 → 12.94 | 5,184 → 5,168 |
| Fibonacci with `--opt` | 20 | 14.96 → 14.64 | 12.59 → 12.39 | 5,184 → 5,184 |

One checker worker reduces CPU and memory at the cost of about half a second on a project miss. Build differences overlap run-to-run variation. These measurements do not establish a hard ceiling on instantaneous CPU, temporary disk use or physical writes.

The original 28 release tests passed. The project check admitted 3,797 declarations across 148 modules. Both generated Fibonacci modules passed separately with 15 declarations each and no holes. Core replay failed on this Mac and did not create a receipt.

## Historical benchmarks and tests

Measured live on Apple Silicon macOS (`arm64`, 10 cores, 16 GiB RAM, `rustc 1.100.1`):

| Metric | Upstream `anthropics/rattle` (Official) | `rattle-lite` (Measured) |
|---|---|---|
| Build / bootstrap | **4–6 hours** (12 cores, 32 GiB RAM); `antt` ~15m / 9 GiB | `antt`+`antt-core`: **8m 30s** (stable); `rmac`: **4.65s** |
| Full proof check (cold vs warm) | Compiler rebuild ~45m (goal: `<100ms`) | `antt check .`: **0.65s** (148 modules / 3,797 decls); `rmac verify-proofs`: **0.666s** cold / **4 ms** warm (**~166x**) |
| Emit & optimize | Full crate pipeline | `add_exit`: **9 A64 words** (`16,400 B` unsigned); `emit-add-exit` incl. `codesign`: **15.20 ms** avg |
| Disk footprint | **~10 GB** (use) / **~100 GB** (tests) / **150+ GB** (debug) | **~659 MB** total (`rattle-lite` 4.8M + `antt/target` 654M) |
| Compiler / output size | Full `rattle` + musl + AnTT / static ELF64 | `rmac`: **761 KB** (`std` only); output: **16,400 B** unsigned Mach-O |
| Peak runtime perf | `zlib` **1.5x** `libdeflate` (large files); ray tracer **0.9–1.0x** Embree 4.4 | Baseline A64 + basic-block constant folding/DCE + AAPCS64 register args (no O3/SIMD) |

### Earlier verification results
- **Rust unit tests:** **24/24 passed (0.00s), 0 warnings** (`arm64`, `front`, `check`, `mir`, `opt`, `macho`, `cache`, `gc`, `sandbox`).
- **Sandboxed `.rt` end-to-end runs (unopt + `--opt`, Hardened Runtime, `safe: true`):**
  - `examples/fib.rt`: `122 -> 120` A64 words, `fib10-ok`, exit `55`
  - `examples/heap_safe.rt`: `85 -> 81` A64 words, `heap-ok`, exit `77`
  - `examples/core_demo.rt`: `443 -> 441` A64 words (6 fns), `core-ok`, exit `42`
- **Compile-time negative fixtures:** `examples/uaf_fail.rt` (`use-after-Freed`, `rc=2`) and `examples/leak_fail.rt` (`memory leak`, `rc=2`) rejected before codegen.
- **Mach-O tamper suite (`7/7` rejected):** `bad_magic`, `no_pie`, `wx_text_maxprot`, `wx_text_initprot`, `broken_pagezero`, `unsigned_binary`, `truncated_header`.
- **macOS Seatbelt negative tests (`4/4` blocked):** file write (`EPERM`), network connect (`EPERM`), `fork()` (`EPERM`), unlisted `execve` (`EPERM`).
- **AnTT formal proofs:** **27 `RattleMac` modules, 196 declarations admitted, 0 rejected, 0 holes** (`antt check .` in `0.65s`). `antt report --no-cache` on all 6 law modules (`MachOLaws`, `MemoryLaws`, `MoveLaws`, `ConcurrencyLaws`, `OptSoundness`, `StdLaws`) returned `verdict=accepted`, `holes=0`, `assumed=[]`, `on_trust=[]` (with `native_answers=0` on `MoveLaws`, `OptSoundness`, and `StdLaws`). Note: `antt-core --kernel proved` runs on Linux only; macOS checks use `antt check` + `antt report --no-cache`.

## Historical subjective scorecard (not a benchmark)

| Category | Weight | Upstream Rattle | `rattle-lite` |
|---|---:|---:|---:|
| Formal verification depth | 30 | **29** | 19 |
| Language & stdlib completeness | 20 | **18** | 12 |
| Runtime peak performance | 15 | **15** | 6 |
| Security & isolation | 15 | 10 | **13** |
| Disk & RAM efficiency | 10 | 2 | **10** |
| Build & iteration speed | 10 | 4 | **9** |
| **TOTAL** | **100** | **78 / 100** | **69 / 100** |

## Scope & Honest Gaps

`rattle-lite` verifies target contracts, opcode encodings, round-trip decoders, memory/ownership/concurrency/sandbox policies, minimal stdlib laws, optimizer guards, and selected properties of lowered MIR in AnTT — **not** traits/generics/`dyn`, full Polonius lifetime regions, `async`/`await`, macros, SIMD floats, C FFI, `HashMap`, upstream's 35 MB `library/` tree, in-process `antt` Rust library linking, or Aeneas/Verus verification of `rmac`'s Rust source code itself.

## License

Apache License 2.0 — see [LICENSE](LICENSE).
