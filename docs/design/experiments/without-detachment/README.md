# The without-detachment replay (December 2026)

This replay compares today's detached evaluation of exported properties with the candidate rule the owner asked to model on
2026-12-11 — exposure is static, a computation reads what it lexically reaches, no detached evaluation and no retained-cell
judgment — and with the narrower change its counterexample suggests (an exported calculation starts with empty inherited
tiers, nothing else). The rules, the results and the verdicts are in
[`docs/design/evaluation-without-detachment-model-2026-12.md`](../../evaluation-without-detachment-model-2026-12.md); the
earlier survey tables are [`results-2026-12-12.md`](results-2026-12-12.md). Nothing here is built by the solution, the CI or
`lake build` of a target, except the Lean model `lean/KatLangArityLaws/WithoutDetachmentModel.lean`, a leaf module of
`KatLangArityLaws`.

**Start with the stop condition.** The default phase runs the two host counterexamples in both orders plus
HP-18a and both ordinary D2 orders. It checks all three C# routes, repeat baselines and all four Lean policies.
A successful command confirms that the proposed rule fails C1 and C4. The summary and raw observations are in
`out/summary.md`, `out/counterexample.jsonl` and `out/lean.tsv` under the printed scratch path.
The C4 sections and `out/results.md` distinguish C# from Lean. With empty tiers, C# refuses both orders of
`RunScopedReader` while Lean still shares the first reader's value. The dated survey predates this separate
reporting and lists C# order counts for today, none and tiers.
Run from the repository root with an empty scratch directory outside the checkout.

```powershell
$kit = 'docs/design/experiments/without-detachment'
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Counterexample
```

The following phases describe the earlier survey. They use a separate scratch directory. The broad survey sampled
permutations and did not reverse the two host trees. Its historical table excludes an incomplete Lean input.

```powershell
$kit = 'docs/design/experiments/without-detachment'
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase CSharp -Scratch C:\Temp\wd
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Pins -Scratch C:\Temp\wd
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Lean -Scratch C:\Temp\wd
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Summarize -Scratch C:\Temp\wd
```

| Phase | What it does | Output (in the scratch directory) |
| --- | --- | --- |
| CSharp | Exports the working tree (tracked and untracked files, ignored ones excluded) to `export/`, instruments the export (`instrument.py`), builds its test project, and runs `WithoutDetachmentReplay.Record` over the witnesses, the two detached test classes with the capture hook, and the corpora (the test literals extracted by `extract_literals.py`) | `out/*.jsonl` (one record per program: every mode's three routes), `out/*.plain.tsv` (corpus programs with no detachment point, identical in every mode), `out/record.log` |
| Pins | Runs `DetachedExportedEvaluationTests` and `DetachedPlannedLoopModeTests` in the export today and forced into each rule (`KATLANG_EXPERIMENT_DETACHMENT=none`, `tiers`); with `-FullPins`, the whole fast tier of `KatLang.Tests` forced too; `pins.py` lists the failures, and `rerun_filter.py` writes a runsettings that re-runs exactly the failing methods (run it by hand in today's mode, to set apart failures the export or the machine causes, and under the other rule) | `out/pins-*.trx`, `pins-*.log`, `pins-*.txt` |
| Lean | Builds the modules the drivers import in the repository (build output only) and runs `replay.py lean`: four observations per program (today, the two model variants, C1-c2 with required owners) | `out/lean/chunk-*.lean` and logs, `out/lean.tsv`, `out/lean-failures.txt` |
| Summarize | `replay.py summarize` and `tables.py` | `out/summary.md` (counts, every claim's check, every change), `out/table.tsv`, `out/results.md` |

**The modes.** `today` is production semantics. `none` is the candidate rule: `DetachedEvaluationTestSeam
.DisableDetachmentAndRetainedCellJudgment` (both mutation-guard flags off), so an exported calculation runs in its reader's
context with the reader's values and no reuse is judged. `tiers` is the narrower change: `KeepOnlyEmptyTiers`, the same with
`Evaluator.DetachedEvaluation` returning the reader's context with `NeedEnv = []` and an empty value environment that keeps the
reader's binding identity. The switches exist only in the scratch export (`instrument.py`); the checkout's production code
is unchanged.

**The routes and the records.** Each program runs in every mode on the generic and the optimized synchronous observed runs and
the forced asynchronous twin, each on a dedicated 256 MiB-stack thread, with the random seed 20261212. Only the arbitrary
literal corpus uses a 120 s cancellation token because it includes deliberately infinite loops. A
route records the outcome, the shared error payload, the formatted diagnostic, the `tick()` count, the random draws, the steps,
the expression checkpoints, the peak depth, the materialized items and the detachment points reached. A witness runs today
twice. The counterexample check requires the repeat to match. For identical observations with no detachment point,
the survey saves one shared record including the diagnostic, effects and charges.

**The groups.** `REVIEW` … `LOOP` the owner establishment replay's witnesses (`../owner-establishment/Witnesses.cs`), `RH` the
receiver-head replay's sources, `CF` the cases and probes of `call-reference-demand.json`, `loop-steps.json` and
`exposure-shapes.json`, `HP` every host-parent corpus case, `C1` and `C5` this replay's witnesses (`Witnesses.cs`), `DE` and `DP`
the programs the two detached test classes evaluate (each forced-exposure tree with its correctly classified twin), then the
corpora. The survey splitter recognizes simple comma-separated final lines. It generates up to 24 permutations per
recognized source before deduplication. Captured hosts keep their supplied order.

**Lean.** `replay.py lean` skips a program that has no Lean text, that C# stops at a host limit (Lean has none, RUN-03) or that
C# charges more than 100,000 steps or materialized items. The December 12 survey stopped a driver and recovered
19 of its 20 inputs separately, omitting `RuntimeAliasCellLifetimeTests.cs:443`. Drivers now run to completion.
The replay fails on a driver error, incomplete or duplicate observations, or retained R-1 records under either variant.

Requirements: the .NET SDK of `global.json`, Python 3, and the Lean toolchain of `lean/lean-toolchain` (`lake` on the path).
The CSharp phase takes about 45 minutes (the test literals dominate), the Lean phase about 35 minutes with three workers
(each driver process needs about 2.5 GB), and `-FullPins` about 45 minutes per rule.
