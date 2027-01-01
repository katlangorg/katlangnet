# KatLang for Rust

The [library](katlang/src/lib.rs) and [`katlang eval`](katlang-cli/src/main.rs)
use the same [source parser](SYNTAX.md), [elaboration and program admission](ELABORATION.md).
The [execution fragment](FRAGMENT.md) is smaller. For example, `1 + 2 * 3`
parses with a product on the right and passes admission. Execution reports a
limit. `1 2 3` fails syntax and `F() = typo` fails name checking. Try a Boolean,
the empty sequence or one closed declaration and a call to get a value.

## Run a worksheet

From `rust/`, use Cargo to select the binary in this workspace. The PowerShell
example prints `[false]`.

```powershell
cargo run --locked -p katlang-cli -- eval "Middle(a, *xs, z) = xs`nMiddle(true, false, true)"
```

On a POSIX shell, a quoted argument can contain the line break itself.

```sh
cargo run --locked -p katlang-cli -- eval 'K(a) = true
K(K())'
```

That prints `true`. The body never reads `a`. Changing the body to `a`
demands `K()`, which fails with an arity error at line 2, column 3.
An explicit `K()*` instead asks for the inner call during supply formation.
The process accepts `eval [--] <source>`, writes a terminated result to
stdout with status 0, or a terminated diagnostic to stderr with status 1.
Before a bare `--`, an operand that starts with two dashes is an option
and produces the short usage message. After `--` it is source. A single
leading dash stays part of the source. The rest of the
[reference CLI](../docs/cli.md) is outside this milestone.

## Use the library

Add `katlang` as a path dependency pointing to `rust/katlang/`. The library
and binary build with stable Cargo alone. The following program uses only the
[public interface](katlang/tests/consumer.rs). The library's documentation
tests compile and run this example.

```rust
use katlang::{Outcome, View, eval};

fn main() {
    let observation = eval("F(a) = a\nF(())");
    match observation.outcome {
        Outcome::Success { value, emitted } => {
            assert_eq!(emitted, 1);
            assert_eq!(value.view(), View::EmptySequence);
            assert_eq!(value.raw(), "S[]");
            println!("{value}");
        }
        Outcome::SyntaxErrors(notices) => {
            for notice in notices {
                eprintln!("{notice:?}");
            }
        }
        Outcome::ParseError(issue) => eprintln!("{:?}", issue),
        Outcome::AdmissionError(error) => eprintln!("{}", error.terminal_message()),
        Outcome::EvalError(error) => eprintln!("{:?}", error.inner),
        Outcome::Unsupported { reason } => eprintln!("{reason}"),
        Outcome::InternalFailure => panic!("engine invariant"),
    }
}
```

Each `eval` starts a new run. Inspect `observation.publication` even on
failure. `Z()=true` followed by `Z(Z()*)` publishes `Z` during spread
formation, then rejects the outer supply of one. `value.view()` borrows the
structure. `value.raw()` gives its portable encoding and `Display` renders
the same completion. No value can contain a deferred computation.

Check `observation.warnings` on a clean front end. A front-end refusal
keeps retained warnings and errors together in `SyntaxErrors`, except for
the two compact diagnostics in `ParseError`. A prebuilt graph enters
[`host::admit`](katlang/src/host.rs) directly. Use
[`modules::prepare`](katlang/src/modules.rs) for a finite set of host
responses, a root-input query or a deferred selection. Neither of these
interfaces evaluates a row.

The virtual workspace has one Cargo lock and three production packages.
`katlang-cli` depends only on `katlang`, which calls the dependency-free
[`katlang-kernel`](katlang-kernel/src/lib.rs). The kernel contains the
sequential functions selected for extraction. The library provides source
encoding, structured public observations and presentation. The JSON reader
`serde_json` is a test-only dependency for the portable corpus and its reports.

[Proof statements and trust boundary](../docs/design/formal-correspondence-ledger.md#rust-source-execution)
are in the ledger. The [style guide](STYLE_GUIDE.md) sets the Rust rules.
Its planning examples and toolchain comparison predate this workspace.
Use the [pins below](#reference-and-tools) and the ledger for current status.

## Calling the binder

The engine has one route into [`plan_level`](katlang-kernel/src/binder.rs).
[`enter`](katlang-kernel/src/evaluation.rs) takes the immutable supply after
spreads, derives its length, asks for an ordinary plan and immediately
selects a constant, an original cell or an original slice. It exposes no plan
or integer index to its caller. The plan in the lower-level kernel remains
a standalone calculation, so a separate caller must still keep its count
and supply together. `FamilyAttempt` applies only to one clause attempt.
[Admission](katlang-kernel/src/admission.rs) checks families before
execution. Choosing and running a clause remains outside this evaluator.

`Plan::source` uses zero-based positions and half-open cell ranges. For
`F(first, *middle, last)` with two cells the plan is `0, 1..1, 1`. With three
cells it is `0, 1..2, 2`. Iterate over the original level and keep the original
supply. Construction scans the tags once and uses constant space. Queries take
constant time. No cell is inspected, copied or forced.

### Rules and integration cases

- [Structural patterns](../docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns)
  and [collecting parameter lists](../docs/design/language-rules/sequences-lists-and-calls.md#collecting-parameter-lists-deconstruction-and-callbacks)
  govern [`collecting-minimum-arity`](../conformance/features/collecting-parameters.json),
  [`family-list-pattern-collects-tail`, `family-nested-collectors-keep-one-per-level`,
  `literal-clause-sequence-pattern-collects-between-fixed-positions`](../conformance/features/clause-dispatch.json).
- The [explicitly empty parameter list](../docs/design/language-rules/syntax.md#the-explicitly-empty-parameter-list-q-46)
  gives [`empty-parameter-list-accepts-no-argument`](../conformance/features/explicit-empty-parameter-lists.json).
  [Builtin META parameters](../docs/design/language-rules/call-by-need.md#builtin-meta-parameters-whilemeta-step-and-repeatmeta-step-count-meta-s3-3-2026-10-20)
  count as fixed positions in [`loop-meta-exact-arity`](../conformance/features/loop-steps.json).
- [Arity error payloads](../docs/design/language-rules/sequences-lists-and-calls.md#arity-error-payloads)
  apply to [`fixed-empty-spread-zero-items`](../conformance/features/spread-and-empty-values.json).
  [NEED-05](../docs/design/language-rules/call-by-need.md#need-05--whole-source-validation-then-runtime-demand-phases)
  puts [`need-explicit-spread-precedes-arity` and `need-wrong-arity-precedes-cell-demand`](../conformance/features/call-by-need.json)
  on opposite sides of this gate. A failing explicit spread prevents entry.

The [lexer](katlang-kernel/src/lexer.rs) preserves the offsets of the two
units in `-2` and the gap in `-\r2`. The [parser](katlang-kernel/src/parser.rs)
leaves a misplaced closer for its owner.
[`owed-closer-recovery-keeps-later-declarations`](../conformance/features/scope-and-syntax.json)
checks that recovery preserves the next declaration in the root.
[Source analysis](katlang-kernel/src/lib.rs) uses the recovered document
even when an earlier error blocks module acquisition and admission.
[`projection::published`](katlang-kernel/src/projection.rs) reads the admitted
body and its resolved references. A clean worksheet can fail admission
or need execution beyond the fragment. The execution limit comes after
admission. The one-collector rule is also exercised by
[`family-nested-collectors-keep-one-per-level`](../conformance/features/clause-dispatch.json).
The [single output and value boundaries](../docs/design/language-rules/sequences-lists-and-calls.md#value-boundaries)
are pinned by [`empty-literal`](../conformance/features/grouping-and-output.json), `fixed-empty-arg-visible` and
`fixed-empty-spread-zero-items` in the
[empty and spread cases](../conformance/features/spread-and-empty-values.json).

The [demand and identity tests](katlang-kernel/src/evaluation/tests.rs) and
[public tests](katlang/tests/consumer.rs) use Boolean witnesses for three
[call-by-need rules](../conformance/features/call-by-need.json).

| Body and call | What distinguishes the rule | Canonical case |
| --- | --- | --- |
| `K(a)=true` then `K(K())` | No ordinary demand | `need-unused-ordinary-argument` |
| `Id(a)=a` then `Id(Id(),false)` | Outer counts `[1,2]` before any ordinary demand | `need-wrong-arity-precedes-cell-demand` |
| `Id(a)=a` then `Id(false,Id()*)` | Inner counts `[1,0]` during formation | `need-explicit-spread-precedes-arity` |

The [fresh zero-supply rule](../docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache)
is also covered by [`tick-property-is-cached-call-is-fresh`](../conformance/features/tick.json)
and [`empty-parameter-list-read-is-cached-and-call-is-fresh`](../conformance/features/explicit-empty-parameter-lists.json).
The original numeric programs still require later features. These witnesses
do not count as passes for those programs. Only the JSON runner scores the
shared corpus. The pointer identities, heap events, API fields, spans and
[byte-level process tests](katlang-cli/tests/eval.rs) have additional checks
because the portable schema does not record them.

## Portable conformance

[The Rust test target](katlang/tests/conformance/main.rs) reads the
[version 3 manifest](../conformance/cases.json) and checks the physical
file list and IDs. It runs each program, including every excluded case and
probe, with fresh default state. A probe never inherits its parent's result.
It checks raw structure, emitted count, innermost category and payload,
diagnostic code and fragment, display on the same completed value and
publications on success or error. Decimal settings cannot affect these values.

Use a new report path for each run. These commands produce both verdicts from
the same inventory. The second command is **expected to fail** while any
worksheet or requested check is missing, unsupported or wrong.

```powershell
$env:KATLANG_CONFORMANCE_REPORT = Join-Path ([IO.Path]::GetTempPath()) ("katlang-" + [guid]::NewGuid() + ".json")
cargo test --locked -p katlang --test conformance -- --show-output
cargo test --locked -p katlang --test conformance strict_full_language -- --ignored --exact
Remove-Item Env:KATLANG_CONFORMANCE_REPORT
```

Each file has separate totals and a row per stable case ID and zero-based
probe index. Each row gives the source, observations and grades. An
implementation limit counts as unsupported. Dependent
display and publication checks without an observation count as unexecuted.
Failures never become exemptions. The milestone checks the positive coverage
list and all other available results. The strict gate checks every source
and regrades the observations against the current corpus before recounting
the rows and subchecks. The report belongs to the build that produced
it. Across the 54 pinned files, M3 required 58 of 1,088 cases,
12 of 2,003 probes and 4 of 678 displays. Of those 58 cases, 53 require
syntax errors. The five original case checks and all 11 original
probes remain required. The additional probe is
`dot-receiver-passes-a-value` at zero-based index 12. It uses a fluent
spread that produces an empty argument supply for a collector.

M4 requires **at least 201 cases** on the merged corpus. The historical
floor of five executions, 53 raw refusals and 136 later refusals remains
intact. Of the 14 new cases, one fails in the parser and six fail during
elaboration. All 196 refusals earn front-end credit only. The 54 files
now contain 1,102 cases, 2,012 probes, 683 displays and 15 publication
checks. A display or publication needs its own observation.

The [raw comparison](SYNTAX.md#comparing-the-raw-stage) and
[semantic comparison](ELABORATION.md#comparing-the-stages) preserve the
3,091 original portable sources. The merged comparison records the 14
new cases and nine probes separately. These comparisons stop before
runtime grading.

## Reference and tools

The proof package imports the language model and its structural laws at
[`c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5`](https://github.com/katlangorg/katlangnet/commit/c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5).
The Git trees of `lean/` and `conformance/` are respectively
`cfa52f79f02d63a16d47b4e712496158bed902bf` and `462c2ef9f0f017a5a07b03f4a9c3cd043422a1b8`.
Lake resolves the Git package independently of changes in the checkout.
Lean 4.36.0 checks the proof build with zero warnings.

| Git input at that revision | SHA-256 of LF bytes |
| --- | --- |
| `lean/KatLang.lean` | `5efea22443385cf9b3a2c39cc8889479299136bec46076481a2092941a6501b7` |
| `lean/KatLangArityLaws.lean` | `3a173fb725e66d8056ca9d3b630a8d0b212b18ab2d9e0d96df65a6f2ab35f937` |
| `lean/KatLangArityLaws/WrittenTargetView.lean` | `366dee9a320a94a0b9415a9b1d450aa554cc24ccd21a58a654dcb36c733083fb` |
| `lean/KatLangArityLaws/WrittenDeclarationLaws.lean` | `46a42473aadc2fd62247813496c4522daf7ded9af1e67178eb4f77e45b0efd00` |
| `conformance/cases.json` | `05f7119c0b5d6d747b4b14dc355371f4ddc4dcc14767f3ae974c3e902679cf4e` |

The [MOD-10 comparison](ELABORATION.md#when-an-enclosing-owner-can-resolve-an-ambiguity)
uses a separate source archive at `288a6dd1` for ambiguity timing.
[SuiteDelta.py](scripts/semantic/SuiteDelta.py) compares the same
owner-sensitive lookups across four revisions, keeping the previous
merge at `c7bf4f8a` separate. [Current.py](scripts/semantic/Current.py)
checks MOD-10 on `b9e8299c`, including the first certain use and both
Grace spellings. Rust and C# now agree on the
[Grace timing decision](ELABORATION.md#when-grace-names-an-opened-property)
when only the provider can change. Two marked-receiver controls still
differ. The `--historical` option checks `4438a02e` in a separate archive.
The Lean package stays at `c7bf4f8a`.

The [historical Q-56 comparison](SYNTAX.md#original-q-56-comparison)
retains the original `572356de` and the repaired C# `3db93d45`.
Both have Git tree `0d10d75cddd3b5d7531e3a1c20927453dcff0d60` for
`lean/` and `a3cc6ae33fe406ee91be2d87eb66881914b7e511` for `conformance/`.

| Component | Pin |
| --- | --- |
| Host | Native PowerShell 7.7.1 (7.4+ required), Git, MSVC, rustup, elan, `x86_64-pc-windows-msvc`, 64-bit |
| Stable | Rust 1.100.1 (`20ddd01716a87c0fcf06ae4752d85a4abc15bcdf`), Cargo 1.100.1, Clippy 0.1.100, rustfmt 1.11.0 |
| Extraction | Rust nightly-2026-11-25 (`739adecd444342128b4ef32cbbd8352856cb1651`), Cargo 1.102.0-nightly, Charon 0.1.329 |
| [Windows Charon](https://github.com/kixel-ai/charon/tree/f8b1659f26417a745ee187003f862de338cf89a4) | `f8b1659f26417a745ee187003f862de338cf89a4` from the backend's `charon-pin` |
| [Windows Aeneas and its Lean backend](https://github.com/kixel-ai/aeneas/tree/95baf674552ed4872d51d1ca54966d9a12cb8eaf) | `95baf674552ed4872d51d1ca54966d9a12cb8eaf`, tag `rind-nightly-2026.11.29-b434e6e` |
| Lean | `leanprover/lean4:v4.36.0`, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, transitive pins in [lake-manifest.json](proofs/lake-manifest.json) |

The upstream source pairs checked during selection were
[`6aaefc2b`](https://github.com/AeneasVerif/aeneas/tree/6aaefc2be07fd1dc53a4074c383c29b33ff369fb)
with [`bea3fcc2`](https://github.com/AeneasVerif/charon/tree/bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)
(Lean 4.36.0, nightly-2026-11-25) and
[`5a392f4b`](https://github.com/AeneasVerif/aeneas/tree/5a392f4b80a4d0d05abc240eb2a7fa70622a9a35)
with [`454586e9`](https://github.com/AeneasVerif/charon/tree/454586e9b770231e66d2062993e632dfc06463e2)
(Lean 4.35.0, nightly-2026-09-17). Neither release provided native Windows binaries.
The selected Windows build carries its own Charon path fixes.
Its `backends/lean` Git tree `754a52464f0441ad984764c4631da904d82e6a0d` matches
upstream `b434e6e83413c88a359dd15a2068885ccc4744c2`. Lake takes the **fork's** exact commit.
Keep the archive together. [Extract.ps1](scripts/Extract.ps1) checks all five files
and both compiler commits against [Pins.ps1](scripts/Pins.ps1).

## Replay on Windows

Run these commands from `rust/` in PowerShell 7. Use a short path on a drive
with space for the separate Git dependencies and Mathlib cache. An existing
matching bundle works. To retrieve a fresh one in a new directory, run

```powershell
$tools = [IO.Directory]::CreateTempSubdirectory('katlang-tools-').FullName
$archive = Join-Path $tools 'aeneas-windows-x86_64.tar.gz'
$release = 'https://github.com/kixel-ai/aeneas/releases/download/rind-nightly-2026.11.29-b434e6e'
Invoke-WebRequest "$release/aeneas-windows-x86_64.tar.gz" -OutFile $archive
if ((Get-FileHash $archive).Hash -ne '2065e97ff03f084ac54d532489bbe8d7785c51ae58bd14b2df57982eab16e3dd') {
    throw 'Archive digest mismatch'
}
tar -xf $archive -C $tools
```

Check `rustup toolchain list` and `elan toolchain list` first. Where needed,
install side by side, keeping your defaults. If `stable` is already 1.100.1,
use it directly and omit the first two commands.

```powershell
rustup toolchain install 1.100.1 --profile minimal --component rustfmt,clippy
$env:KATLANG_RUST_STABLE = '1.100.1'
rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev,llvm-tools,rust-src,miri
elan toolchain install leanprover/lean4:v4.36.0
```

Prepare the isolated Git dependencies once. This reads the committed Lake lock.
Leave the canonical `lean/.lake` alone. The helper uses the backend's CI mode
to avoid precompiling the meta modules. It asks for only the Mathlib imports
used by the pinned backend and their dependency closure.

```powershell
pwsh -NoProfile -File ./scripts/Prepare-Proofs.ps1
```

### Read-only verification

```powershell
$env:RUSTUP_TOOLCHAIN = $env:KATLANG_RUST_STABLE ?? 'stable'
cargo fmt --all --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo build --locked --workspace
cargo +nightly-2026-11-25 build --locked --workspace
cargo test --locked --workspace
cargo test --locked --workspace --release
pwsh -NoProfile -File ./scripts/Verify.ps1 -ToolDir $tools -Fresh
```

[`Verify.ps1`](scripts/Verify.ps1) runs the architecture and extraction checks, compares the generated
bytes, checks all locked Git revisions and runs
Lake from `proofs/` with `--no-cache --rehash build KatLangRust`. The `-Fresh`
option adds only a temporary root build directory to the Lake configuration
and checks for a newly compiled module for every local Lean file. The
dependency lock and the canonical Lake project stay independent. The audit
checks all local declarations for unexpected axioms, matches the public
theorems to their source locations and traverses the actual computational
definitions. The audit checks public propositions in
[`Relations`](proofs/Relations) with no parameters against the conclusions
of public theorems in `Proofs`. It checks the historical refutation of
`RustM2.ExactDomain` separately. The grammar-indexed obligations are
instantiated explicitly at [the audit root](proofs/KatLangRust.lean).
A fresh build exercises missing-obligation controls for M3 and M4 on
disposable copies and tests incomplete and contradictory audit transcripts.

**The default command fails while an M4 obligation is open.** Use
`-ReplayOnly` for a development run that reports open obligations. It still
checks the compiled claims, the declaration audit and the M3 comparison.
It gives no M4 completion verdict. The [end-to-end goals](proofs/Relations/M4/Completion.lean)
include hypotheses inside the named propositions so their absence from
the proof inventory is visible. The eleventh requirement, `RustM4.HostTree.StructuralAgreement`,
has a [proof from the three canonical equivalences](proofs/Proofs/M4/TreeCompared.lean).
`HostTree.Plain` remains a separate condition on stored numbers.
The [host decision proof](proofs/Proofs/M4/HostDecisionProof.lean)
combines admission of both dotted families with the resource bounds
for submitted graphs. The minimum size bound is eight. A decision
under the resource bound can be a semantic refusal.
The success output limits the claim to the named proofs. Independent
review must still check the scope and premises, including the actual
charges behind each resource stop and the admission of joined and selected
bodies. The production goal includes admission at 4,095, 4,096 and 4,097
UTF-16 units for the padded identity example. See the [caller table
bound](proofs/Relations/M4/CallerTables.lean) for configured inputs.

[GoalSurface](scripts/GoalSurface.py) compares the 45 compiled M4
propositions and their local dependencies with the [M4 table](proofs/M4-surfaces.tsv).
It also compares the 6114 required theorem types and their dependencies
with the [theorem table](proofs/M4-theorems.tsv). The historical table
still pins 376 entries. The expanded inventory requires a new proposal
and independent review before this gate can pass. The fresh run must
detect a trivialized goal, a missing diagnostic site, exchanged module
destinations, a one-way comparison law, an impossible numeric
condition and an added false premise. Changes to statements or their
local definitions need new proposals and independent review. Verification
only reads the tables.
To produce a separate proposal, from `rust/proofs` run
`lake env python -X utf8 -B ../scripts/GoalSurface.py --library $lib --write-proposal $out`
with the compiled library and a new path outside the checkout. The
theorem proposal uses the same stem with the suffix `.theorems.tsv`.
Compare the changed rows and their definitions before replacing
either table. The script verifies both SHA-256 digests.

The [claim map](proofs/M3-claims.tsv) accounts for all 2,731 public M3
names. [ClaimSurface](scripts/ClaimSurface.lean) reads each compiled
statement and the local definitions it uses, including constructors and
recursor rules. [The comparison](scripts/ClaimSurface.py) rejects a
`replayed` row if the statement or a dependency differs from the
[reviewed M3 baseline](proofs/M3-surfaces.tsv). It ignores binder names
and source metadata. A renamed generated constant can cause a difference.
The comparison neither proves semantic equivalence nor compares proof
terms. The declaration audit checks axioms and computational dependencies.

To reproduce the baseline, build the reviewed M3 proof package in a
separate directory with its locked dependencies. Set `$m3Lib` to its
`build/lib/lean` directory and run from `rust/proofs` on M4. Use new
output paths outside both trees. The pinned digest is checked before
the script writes a baseline. To inspect the current build, use
`--details` alone or supply its fresh library directory with `--library`.

```powershell
lake env python -X utf8 -B ../scripts/ClaimSurface.py --library $m3Lib `
  --details "$env:TEMP/katlang-m3-statements.json" `
  --write-baseline "$env:TEMP/katlang-m3-surfaces.tsv"
```

See the [proof boundary](ELABORATION.md#proof-boundary) for changed
statements and remaining hypotheses.

The workspace check can also run alone with `pwsh -NoProfile -File ./scripts/Check-Workspace.ps1`.
It reads `cargo metadata --format-version 1 --no-deps --locked` so inactive
dependency declarations are included.

The extraction helper runs Charon on the production library with the Aeneas
preset and the distributed sysroot (`--preset=aeneas --sysroot default`).
Aeneas translates the LLBC with `-backend lean -sequential -loops-to-rec`.
The backend supplies the standard-library models.
Debug and release each use a fresh target directory to force MIR
translation. Both profiles enable overflow checks. Replay verifies the
target, preset, local bodies and feature set and rejects conditional source
or Cargo overrides. The kernel has no dependencies or features. Its
out-of-line unit tests are excluded from both production translations. Default
compiler settings still differ, including optimization, debug assertions and
the nightly compiler's additional target features. Use an isolated
`CARGO_HOME` if a user config would affect the build.

### Intentional regeneration and mutation

```powershell
pwsh -NoProfile -File ./scripts/Extract.ps1 -ToolDir $tools -Regenerate
```

Only this mode replaces the generated file. Review the diff, update the
relations or proofs if required, and rerun verification. The pinned KatLang corpus supplies
the counted observer. No canonical artifacts are regenerated. After the
successful proof build, run the seven negative controls.

```powershell
pwsh -NoProfile -File ./scripts/Test-NegativeControl.ps1 -ToolDir $tools
```

Each control extracts a new disposable workspace. The first changes
`>=` to `>` for a collecting supply. The two-cell Rust witness and
`RustBinder.accepts_eq` must both fail at equality. The second keeps the
binder intact and redirects the second cell read to the first. On
`R(*m,s,t)=t` the mutant CLI must select the wrong suffix for two
opposite, same-length supplies, and `RustM2.supply_binding` must fail at
the read of that cell. The third compares adjacent minus with
the CR gap after substituting column arithmetic for source adjacency.
The fourth consumes a closer owned by an outer construct. It changes the
diagnostics and the scope of a later declaration. Their respective proofs
are `RustM3.adjacency` and `RustM3.Recovery.expect`. The fifth moves the
callback position. The sixth charges the lexical fallback even on intrinsic
misses. They must change the inferred signature and the exposure verdict
respectively and break the corresponding theorem in
[`Consumers.lean`](proofs/Proofs/M4/Consumers.lean). The seventh stores
`true` for both Boolean inputs on the host route. It must change the
verdict on two declarations with the same identity and break
[`boolean_input`](proofs/Proofs/M4/BooleanInput.lean) for `false`.
Each copied proof can
import only its fresh translation and proofs and the pinned dependency
packages. A tool failure or an unrelated Lean error fails the control.
