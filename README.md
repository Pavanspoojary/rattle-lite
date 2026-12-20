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
- **`check.rs`**: Type-checker, reachability-based stdlib merger (`merge_reachable_stdlib`), linear `PageBuf` ownership verifier (`Live | Moved | Freed` rejecting compile-time UAF, double-free, use-after-move, and leaks), explicit `MaskU8` narrowing and unsigned `DivU`/`RemU`/`CmpLtU` lowering.
- **`contracts.rs`**: Fail-closed AnTT contract verifier for pure `.rt` `u8`/`u64`/`bool` functions using modular `u64`/`u8` arithmetic, nonzero-divisor obligations, empty-context `main` preconditions, stale-fact invalidation, minimal used-only imports, and a strict zero-dep `antt report --no-cache` JSON parser.
- **`checked_proof.rs`**: Stages signed binary (deterministic `codesign -i`) and generated proof source, checks the exact staged proof in an isolated AnTT project, compares `emitted_words` against the signed Mach-O code range, checks layout and `codesign --verify --strict`, rejects overlapping/aliased/source-overwriting/unwritable outputs, and publishes with rollback on handled errors (two renames do not provide crash atomicity).
- **`arm64.rs`**: Fixed 32-bit AArch64 encoder (`MOVZ`, `MOVN`, `MOVK`, `ADD`/`SUB`, `MUL`, `SDIV`, `UDIV`, `MSUB`, `AND #0xFF`, `CMP`, `CSET` incl. `LO`/`HS`/`HI`/`LS`, `B`, `BL`, `B.cond`, `STP`/`LDP` FP/LR, `STR`/`LDR` SP-relative/base/indexed, `LDAR`, `STLR`, `DMB ISH`, `ADR`, `SVC #0x80`, `RET`). Hard-blocks Darwin-reserved `x18` and enforces 16-byte `SP`.
- **`mir.rs`**: Typed MIR with signed and unsigned `Div`/`Rem`/`CmpLt`, `MaskU8`, `LoadAt`/`StoreAt`, `Read`, `Write`/`WriteOwned`, `MmapAnon`/`Munmap`, atomics, `FnEntry`/`Call`/`Ret` (AAPCS64 callee-saved `x19..x28` + `FP/LR` frames supporting recursion), step-bounded call-stack interpreter, 2-pass lowering, and `.antt` proof emitter.
- **`opt.rs`**: Single-pass basic-block constant folding and dead-`Const` elimination (`closed_tail`, safe `/ 0` non-folding across signed and unsigned div/rem, `MaskU8` and `CmpLtU` folding, conservative across `Call`/`Ret`/`FnEntry`/branches). Folds `add_exit` **11 -> 9**, `fib` **123 -> 121**, `heap_safe` **86 -> 82**, `core_demo` **444 -> 442** A64 words.
- **`macho.rs`**: 16 KiB-aligned 64-bit ARM64 Mach-O writer and verifier (`MH_MAGIC_64`, `CPU_TYPE_ARM64`, `MH_PIE`, `__PAGEZERO` `PROT_NONE`, zero W+X, 16 KiB alignment, `LC_CODE_SIGNATURE`, universal FAT slice parsing).
- **`cache.rs` / `gc.rs` / `verify_antt.rs`**: Pure-Rust SHA-256 spec digest, digest-safe cache GC, and scoped proof receipts (see the Mac comparison below).
- **`sandbox.rs`**: Deny-default macOS Seatbelt (`/usr/bin/sandbox-exec`) runner paired with `codesign --force --options=runtime -s -` (Hardened Runtime).

## CLI Usage

```sh
cargo +stable build --release --manifest-path crates/rmac/Cargo.toml
export PATH="$PWD/crates/rmac/target/release:$PATH"

rmac build examples/fib.rt ./out_fib --opt --checked-proof ./FibProof.antt
rmac build examples/fib.rt ./out_fib_unchecked --opt --emit-proof ./FibUnchecked.antt
rmac build examples/heap_safe.rt ./out_heap --opt --checked-proof ./HeapProof.antt
rmac build examples/core_demo.rt ./out_core --opt --checked-proof ./CoreProof.antt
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
- **Generated AnTT.** `--emit-proof` writes unchecked source without running AnTT. `--checked-proof` stages the signed binary (using deterministic `codesign -i`) and proof source, runs `antt report --no-cache` in an isolated project copy, validates the exact declaration set and `emitted_words` against the signed Mach-O code range, checks Mach-O layout and `codesign --verify --strict`, and publishes both with rollback on handled errors (two renames do not provide crash atomicity). Contracts, structural proof checks, Mach-O layout, and signing are reported separately. These checks do not establish full source-to-binary semantic equivalence.

## Contract Verification & Fixed-Width Model (2026-12-20)

`rmac build` runs AnTT contract verification automatically when any `.rt` function declares `requires` or `ensures`, and fails closed (exit `2`) before writing outputs. No-contract builds launch no checker.

- **Supported clauses:** pure `u8`/`u64`/`bool` functions, immutable `let` bindings, `if`/`else` branches, pure helper calls, `main` preconditions (proved from an empty context), and call-site preconditions with stale-fact invalidation after shadowing, assignments, joins, and loops. Reports distinguish no clauses, zero reachable obligations (never reported as verified), and checked theorems.
- **Strict report validation:** invokes a single `antt report --no-cache <file>` and parses JSON strictly (zero Cargo deps), rejecting missing binaries, nonzero exit, malformed/duplicate-key/trailing-byte output, wrong module or declaration set, reused declarations, holes, `stopped != null`, non-empty `caught`, and non-empty `assumed`/`on_trust`. Modules emit only used imports.
- **Fixed-width arithmetic:** unsigned `+`, `-`, `*` wrap explicitly mod `2^64` (`u64`) or `2^8` (`u8`) matching MIR and ARM64. Narrowing to `u8` (`as u8`, `let x: u8`, assignment, return, and `u8` call arguments) emits `MirOp::MaskU8` (`AND Xd, Xn, #0xFF`). Unsigned `/`, `%`, and `<`/`>`/`<=`/`>=` use `DivU`/`RemU`/`CmpLtU` (`UDIV`, `MSUB`, `CMP+CSET LO`). Ensured functions must prove divisors nonzero (`div_nonzero_<i>`).
- **Confirmed failure examples (exit `2`, pre-existing outputs untouched):**
  - `fn bad() -> u64 ensures { result == 0 } { return 0 - 1; }` rejected (`grind`: `rt_fn_bad ≡ 0` fails under modular `u64_sub`).
  - `fn main() -> u8 requires { 1 == 2 } { return 0; }` rejected from empty context.
  - `fn bad_div(a: u64, b: u64) -> u64 ensures { result == 0 } { return a / b; }` rejected (unproved nonzero divisor).
  - Mutable assignments, `while` loop postconditions without invariants, mixed-width `u8`/`u64` arithmetic, negative literals, signed contracts, and `PageBuf` contracts fail closed.
  - `ANTT_BIN=/nonexistent/antt` exits `2` without creating output files.
- **Current limits:** verified contracts cover the pure scalar `.rt` subset only. Full MIR-to-ARM64 translation validation, loop invariants, termination measures, heap/syscall state models, self-hosted compiler bootstrap, and Linux proved-kernel replay remain separate projects.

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

All **51 Mac tests passed** on an Apple M4 (2026-12-20, `rustc 1.100.1`, macOS `27.3`, `lto = "fat"` AnTT checker; total disk `6872` KiB + `668788` KiB ≈ `691.9 MB`). Earlier milestones passed 29 and 46 tests. The [upstream test instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#testing) and [program variants](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/README.md) inform these checks.

| Check | Local evidence |
|---|---|
| Programs | Both `--emit-proof` (unchecked) and `--checked-proof` builds of `fib`, `heap_safe` and `core_demo` passed Mach-O inspection and strict signature verification. All ran under Seatbelt with expected stdout and exit codes `55`, `77` and `42`. |
| Reproducibility | Two rebuilds of each configuration at the same output path produced byte-identical signed binaries and AnTT source (deterministic `codesign -i` used when staging `--checked-proof`). |
| Fixed-width equivalence | `fixed_width_matches_mir_opt_and_native` matched plain MIR, optimized MIR, plain native Mach-O, optimized native Mach-O, and AnTT contracts across `0 - 1`, `max + 1`, `mul` overflow, guarded sub, `((257 as u8) as u64) == 1`, implicit `let b: u8 = 257`, `u8` call-arg narrowing (`id_u8(257) == 1`, `need_nz_u8(256)` rejected), `u8` wrapping, `2^63` unsigned ordering, and high-bit unsigned `div`/`rem`. `AND #0xFF` and `CSET LO/HS/HI/LS` encodings matched `clang`. |
| Rejections & rollback | Both modes rejected `uaf_fail`, `leak_fail`, `0 - 1` promising `0`, false `main` requirement, zero divisor, `need_nz_u8(256)`, nested invalid calls, reassigned/shadowed zero after nonzero fact, duplicate expected/reported declarations, and missing `ANTT_BIN` with exit `2` and no partial output (pre-existing sentinels stayed byte-identical). `checked_proof` rejected corrupted `INSTR_BYTES ≡ 5`, tampered `emitted_words`, unsigned/tampered-signature binaries, absent-parent/symlink/hardlink/dangling/case-insensitive aliases, source overwrites, and unwritable dirs; cleaned up temp files on staging failure; verified rollback across all four present/absent combinations, proof-backup failure, and incomplete-recovery backup preservation. |
| Proof variants | AnTT accepted a harmless comment and rejected `INSTR_BYTES ≡ 5` with `TypeMismatch` in `fixed_width_a64`. |
| Project and laws | 3,797 declarations passed across 148 modules (`1.10 s` wall, `0.97 s` user, `0.03 s` sys, `90.9 MiB` RSS, `70.9 MB` peak footprint, `12.16B` instructions, `0` block outputs). `jq` audit confirmed `accepted`, `elaborated_this_run`, `reused_declarations == 0`, `with_holes == 0`. All six law reports were accepted with zero holes, empty `assumed`, and empty `on_trust` (`native_answers`: `ConcurrencyLaws` 55, `MachOLaws` 18, `MemoryLaws` 31, `MoveLaws`/`OptSoundness`/`StdLaws` 0). |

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

### Local AnTT optimization pass (fat LTO, `rustc 1.100.1`)

Applying surgical local optimizations in the sibling `rattle/antt` checkout (never pushed upstream) with `lto = "fat"`, `codegen-units = 1`, `overflow-checks = true`, and `antt-appendvec` `debug-assertions = true` intact reduced single-worker full verification below 1.0 s while keeping zero skipped checks, zero reused declarations, zero holes, and zero checker disk writes:

| Workload | Metric | Original | Optimized | Delta |
|---|---|---:|---:|---:|
| `antt check --no-cache -j 1 .` (5 alternating pairs) | Wall time (median / min) | 1.185 s / 1.174 s | 0.992 s / 0.986 s | -16.33% |
| `antt check --no-cache -j 1 .` (5 alternating pairs) | CPU time (median / min) | 1.183 s / 1.171 s | 0.989 s / 0.983 s | -16.35% |
| `antt check --no-cache -j 1 .` (5 alternating pairs) | Peak RSS (median) | 92.41 MiB | 89.88 MiB | -2.53 MiB |
| `antt check --no-cache -j 1 .` (`/usr/bin/time -l`) | Instructions retired | 15.11B | 12.01B | -20.50% |
| `antt check --no-cache -j 1 .` (`/usr/bin/time -l`) | Cycles elapsed | 4.74B | 4.01B | -15.52% |
| `antt check --no-cache -j 1 .` (`/usr/bin/time -l`) | Peak memory footprint | 70.49 MB | 70.85 MB | +0.36 MB (+0.51%) |
| `antt check --no-cache -j 1 .` (`wait4`) | Disk block outputs (`oublock`) | 0 | 0 | 0 |
| `rmac verify-proofs`, fresh cache (3 alternating pairs) | Wall / CPU / peak RSS | 1.183 s / 1.181 s / 93.11 MiB | 0.992 s / 0.989 s / 89.80 MiB | -16.1% / -16.3% / -3.31 MiB |

Key local changes in `rattle/antt`:
- Eliminated `.@unfolding` `DefBody::Withheld` + `Asked::Pay` splitting in `antt-text/src/door/client.rs`, removing 600+ `Limit::Body` panic unwinds and retries.
- Reused `part.bytes` directly for checked `Asked::Def` frames (`written_def` / `def_named_in` in `antt-text/src/door/write.rs`) and reused `Door`, `Told`, `nodes`, and scratch buffers across `antt-bytes/src/wire.rs`, `antt-judge/src/door.rs`, `antt-judge/src/load.rs`, `antt-text/src/door/{client,parts,read}.rs`, `antt-values/src/write.rs`, and `antt-values/src/globals/load.rs`.
- Replaced `RandomState` (SipHash-1-3) in `antt-text/src/hashed.rs` with a per-table seeded fast hasher (`OnceLock` random base XOR `AtomicU64` sequence). **Trust caveat:** this non-cryptographic hasher is for trusted local benchmarks only and is not collision-resistant against adversarial `.antt` inputs (revert `Seeded` to `std::collections::hash_map::RandomState` before checking untrusted text).
- Skipped redundant `read_as_asked` passes on multi-module graph files without plugins, un-`use`d `QName` paths, or `its_own_set` tactics (`grind`, `grind_qf`, `omega`), keeping full `read_as_asked` on single-file/IDE entries (`allow_skip = false`).
- Minor hot-path cleanups in `antt-bytes/src/atoms.rs` (UTF-8 lead-byte checks), `antt-elab/src/ast.rs` (`Set<u32>` instead of `vec![false; n]`), and `antt-judge/src/term.rs` (single `first_over` pass).

The **0.67 s target remains unmet** by ~0.32 s on one core. Post-optimization sampling is flat (no Rust function exceeds ~1.3% of checking samples across `antt_values`, `antt_judge`, `antt_elab`, `antt_refiner`, `antt_tactics`, and `antt_text`), leaving core cubical elaboration, value evaluation, read-back, interning, tactic proof synthesis, and separate kernel checking.

Verification passed on the installed 46 MB binary (total footprint ~655 MB: `rattle-lite` 5.3 MB + `rattle/antt/target/release` 650 MB):
- `jq` verdict audit: `accepted`, 148 modules, 3,797 declarations admitted, all `kernel_checked` and `elaborated_this_run`, `reused_declarations == 0`, `with_holes == 0`. Report parity against the original binary showed identical `verdict`, `sums`, `counts`, `trust`, `steps.elaboration`, and `steps.generated`; `steps.kernel` and `largest_task.kernel` are higher because single-pass `.@unfolding` checking sums type and body steps instead of taking `max(type, body)`.
- All six law suites accepted with zero holes, empty `assumed`, and empty `on_trust`.
- 29/29 Mac tests passed (`rmac`).
- Modified AnTT crate tests passed: `antt-bytes` (12/12), `antt-judge` (86/86), `antt-text` (162/162 unit + integration + doctests), `antt-values` (37/37 + doctests), and targeted `antt-elab` `read_ahead`/`unused_leaf`/`unfolding` tests (156/156).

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
