# The without-detachment replay (December 2026)

This historical replay requires the evaluator and test seams from before the rule change. Commit `8483ed50` contains the kit and those inputs together. In these instructions `today` means that earlier evaluator. The current evaluator implements `fresh`.

> **Status (2026-12-13).** The last commit on which this kit runs is `e7ced7f4`, which differs from `8483ed50` only in a
> CLI test. `instrument.py` patches `Evaluator.DetachedEvaluation`, which the rule change of `96fdabb3` rewrote, and
> `WithoutDetachmentProbe.cs` selects its modes through `DetachedEvaluationTestSeam`. The removal of the bookkeeping of
> detached evaluation (2026-12-13, over `96fdabb3`) deleted that seam and the definitions the Lean model builds on
> (`EvalCtx.detach`, `EvalState.cellInputs`, `judgeRetainedCellReuse` and others). The model moved here from
> `lean/KatLangArityLaws/` and is no longer built; `reproduce.ps1` still builds `KatLangArityLaws.WithoutDetachmentModel`,
> so run the kit from a checkout of that commit. The results in this directory stay as they were recorded.

The replay compares detached evaluation of exported properties with three other rules. The first is the
candidate rule the owner asked to model on 2026-12-11: exposure is static, a computation reads what it lexically reaches,
and there is no detached evaluation and no retained-cell judgment. The second is the narrower change its counterexample
suggested: an exported calculation starts with empty inherited tiers, nothing else. The third, added on 2026-12-13, is the
rule the owner decided on 2026-12-12 (option B with B1 (ii)): an exported calculation inherits nothing from its reader, so it
starts with empty need and value environments in a fresh binding context. The rules, the results and the verdicts are in
[`docs/design/evaluation-without-detachment-model-2026-12.md`](../../evaluation-without-detachment-model-2026-12.md). The
earlier survey tables are [`results-2026-12-12.md`](results-2026-12-12.md), and the survey of B1 (ii) is
[`results-2026-12-13.md`](results-2026-12-13.md). Nothing here is built by the solution, the CI or `lake build` of a target.
Until 2026-12-13 the Lean model [`WithoutDetachmentModel.lean`](WithoutDetachmentModel.lean) was
`lean/KatLangArityLaws/WithoutDetachmentModel.lean`, a leaf module of `KatLangArityLaws` (see the status note above).

**B1 (ii) holds under the owner's reading of condition 4.** In the December 13 survey both engines give `(7, 7)`
and `(9, 9)` for the two orders of the host-built `C5-host-free-local` under `today`, `none`, `tiers` and `fresh`,
with no ticks or draws. The separate Lean C1-c2 model with required owners gives `UnknownName(x)` in both orders.
As written, condition 4 fails on this control, and the measurement stopped there. On 2026-12-13 the owner clarified
that condition 4 covers the families that start an exported calculation. The control starts none and is an accepted
limit of the host contract. Task 2 can start. The default phase alone does not include that survey control.

**Start with the counterexamples.** The default phase runs the two host counterexamples in both orders, HP-18a in both
orders and both ordinary D2 orders. It checks all three C# routes, the repeat baselines and five Lean runs: today, the
model's three variants and C1-c2 with required owners. A successful command confirms two things. The candidate rule fails C1
and C4. Under B1 (ii), the forced `RunScopedReader` is `UnknownName(y)` in both orders in both engines, and the free-name
trees and HP-18a stay refused: conditions 2 and 3 of B1 (ii). The summary and raw observations are in `out/summary.md`,
`out/counterexample.jsonl` and `out/lean.tsv` under the printed scratch path. `out/summary.md` opens with the five
conditions of B1 (ii) for those eight inputs, and its C4 sections and `out/results.md` distinguish C# from Lean.
With empty tiers alone, C# refuses
both orders of `RunScopedReader` while Lean still shares the first reader's value.
Run from the repository root with an empty scratch directory outside the checkout.

```powershell
$kit = 'docs/design/experiments/without-detachment'
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Counterexample
```

The survey phases use a separate scratch directory. Since 2026-12-13 they run all four C# modes and the five Lean runs,
and they reverse the host-built, forced and captured trees too. `WithoutDetachment.Reversed` adds an `@rev` member
when the root has multiple reader rows or its one row names a parameterless body with multiple rows. Trees built from
source permutations use the source order labels. The December 12 survey sampled permutations of source only, and its historical
table excludes an incomplete Lean input.

```powershell
$kit = 'docs/design/experiments/without-detachment'
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase CSharp -Scratch C:\Temp\wd
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Pins -Scratch C:\Temp\wd -FullPins
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Lean -Scratch C:\Temp\wd -Workers 2
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Summarize -Scratch C:\Temp\wd
```

| Phase | What it does | Output (in the scratch directory) |
| --- | --- | --- |
| CSharp | Exports the working tree (tracked and untracked files, ignored ones excluded) to `export/`, instruments the export (`instrument.py`), builds its test project, and runs `WithoutDetachmentReplay.Record` over the witnesses, the two detached test classes with the capture hook, and the corpora (the test literals extracted by `extract_literals.py`) | `out/*.jsonl` (one record per program: every mode's three routes), `out/*.plain.tsv` (corpus programs with no detachment point, identical in every mode), `out/record.log` |
| Pins | Runs `DetachedExportedEvaluationTests` and `DetachedPlannedLoopModeTests` in the export today and forced into each rule (`KATLANG_EXPERIMENT_DETACHMENT=none`, `tiers`, `fresh`). With `-FullPins` it also runs the whole fast tier of `KatLang.Tests` forced into `tiers` and into `fresh`, then re-runs in today's mode every method either run failed (`rerun_filter.py`), so that a failure the export or the machine causes is set apart. `pins.py` lists the failures by class | `out/pins-*.trx`, `pins-*.log`, `pins-*.txt` (`pins-fast.txt`: the fast tier) |
| Lean | Builds the modules the drivers import in the repository (build output only) and runs `replay.py lean`: five observations per program (today, the model's `none`, `tiersOnly` and `freshContext` variants, C1-c2 with required owners) | `out/lean/chunk-*.lean` and logs, `out/lean.tsv`, `out/lean-failures.txt` |
| Summarize | `replay.py summarize` and `tables.py` | `out/summary.md` (the five conditions of B1 (ii) with their verdicts, counts, every claim's check, every change), `out/table.tsv`, `out/results.md` |

**Reading the result.** A completed command writes the measurement, including a negative result. Check the survey's
five verdicts in `out/summary.md`. A failure stops the proposal. Condition 4 compares families with multiple recorded
orders. A family that starts an exported calculation (a detachment point on any route in any mode) fails if its
`fresh` outcomes depend on order without an observed effect in either engine. For a family that starts none, the kit
compares each order across all four modes in each engine with observations. A changed outcome fails the condition
even if the change makes the orders agree. If the outcomes stay the same across modes but depend on order without
an effect, the summary reports the as-written failure beside the passing verdict under the owner's reading.
Condition 5 compares the set of uniform disagreements with the 184 recorded on December 12.
`boundary_fingerprint` hashes the sorted observations with duplicates, including group, ID, source, outcomes and ticks
in the two live engines. For test literals the file identifies the source location, so moving a literal within its
file preserves the comparison. A changed set requires investigation.

**The modes.** `today` is production semantics. `none` is the candidate rule:
`DetachedEvaluationTestSeam.DisableDetachmentAndRetainedCellJudgment` (both mutation-guard flags off), so an exported
calculation runs in its reader's context with the reader's values and no reuse is judged. `tiers` is the narrower change:
`KeepOnlyEmptyTiers`, the same with `Evaluator.DetachedEvaluation` returning the reader's context with `NeedEnv = []` and
an empty value environment that keeps the reader's binding identity. `fresh` is B1 (ii):
`EmptyTiersInFreshBindingContext`, the same with `DetachedEvaluation` returning the reader's context with a freshly minted
empty binding tier as `NeedEnv` and an empty value environment that carries that tier as its identity. Both engines replace
one identity, the binding context, by a fresh one minted with the function every binding boundary uses:

- C#: the tier `MintNeedBindingContext([], [], [])` mints, a new `BoundNeedEnv`, which `Evaluator.BindingContextIdentity`
  returns even though it is empty (CACHE-OWNER-D2). Local-only property and alias keys on an unactivated chain read it,
  as do the CACHE-OWNER-D1 fallback of a property-style read and activation capture when no owner supplies the identity.
  The alias key no longer falls back to the shared `NoBindingCellValues`.
- Lean: `Variant.freshContext` of the model enters with `needBindingContext { ctx with needEnv := [] } []`, so
  `EvalCtx.bindingContext` becomes a value `EvalCtx.bindParameters` mints from `EvalState.nextBindingContext`. The same keys
  read it: `propertyKeyBindingContext` (property and alias keys), the CACHE-OWNER-D1 fallback of
  `evalPropertyDemandCounted` and `recordParameterActivation`.

In both engines the entry is a binding boundary that binds nothing over no inherited tier, so a key computed inside an
exported calculation never names its reader's binding context. The switches exist only in the scratch export
(`instrument.py`) and in the model; the checkout's production code is unchanged.

**The routes and the records.** Each program runs in every mode on the generic and the optimized synchronous observed runs and
the forced asynchronous twin, each on a dedicated 256 MiB-stack thread, with the random seed 20261212. Only the arbitrary
literal corpus uses a 120 s cancellation token because it includes deliberately infinite loops. A
route records the outcome, the shared error payload, the formatted diagnostic, the `tick()` count, the random draws, the steps,
the expression checkpoints, the peak depth, the materialized items and the detachment points reached. A witness runs today
twice. The counterexample check requires the repeat to match. For identical observations with no detachment point,
the survey saves one shared record including the diagnostic, effects and charges. Each record names its kind: `source`
(elaborated from source), `classified` (a host-parent case whose tree the front end classified), `host` (built by the
host), `forced` (an exposure forced on an elaborated tree) or `captured` (a tree a detached test class evaluated, built
by means the capture does not record).

**The groups.** `REVIEW` … `LOOP` the owner establishment replay's witnesses (`../owner-establishment/Witnesses.cs`), `RH` the
receiver-head replay's sources, `CF` the cases and probes of `call-reference-demand.json`, `loop-steps.json` and
`exposure-shapes.json`, `HP` every host-parent corpus case, `C1` and `C5` this replay's witnesses (`Witnesses.cs`), `DE` and `DP`
the programs the two detached test classes evaluate (each forced-exposure tree with its correctly classified twin), then the
corpora. The survey splitter recognizes simple comma-separated final lines. It generates up to 24 permutations per
recognized source before deduplication. The order comparison requires at least two recorded orders.

**Lean.** `replay.py lean` skips a program that has no Lean text, that C# stops at a host limit (Lean has none, RUN-03) or that
C# charges more than 100,000 steps or materialized items. The December 12 survey stopped a driver and recovered
19 of its 20 inputs separately, omitting `RuntimeAliasCellLifetimeTests.cs:443`. Drivers now run to completion. On
2026-12-13 that literal gave C#'s value in all five Lean runs. Its driver took 43 minutes, because each run keeps one alias
cell for each of its 20,000 rounds and the model's time grows faster than linearly with them.
The replay fails on a driver error, incomplete or duplicate observations, or retained R-1 records under any variant.

Requirements: the .NET SDK of `global.json`, Python 3, and the Lean toolchain of `lean/lean-toolchain` (`lake` on the path).
On 2026-12-13 the CSharp phase took 46 minutes (the test literals dominate) and `-Phase Pins -FullPins` 87 minutes (each
forced fast-tier run 41 to 44 minutes). The Lean phase took 69 minutes with two workers: 54 minutes for 430 of the 431
drivers, and 43 minutes for the driver holding `RuntimeAliasCellLifetimeTests.cs:443`, which ran beside them. On 2026-12-12
each driver process needed about 2.5 GB.
