# The owner establishment replay (C1-c2, December 2026)

> **Status (2026-12-13).** The last commit on which this kit runs is `96fdabb3`. The removal of the bookkeeping of
> detached evaluation (2026-12-13, over `96fdabb3`) deleted `DetachedEvaluationTestSeam`, which
> `OwnerEstablishmentProbe.cs` reads, and the definitions the Lean model builds on (`EvalCtx.detach`,
> `EvalState.cellInputs`, `CellInputs`, `judgeRetainedCellReuse` and others). The model moved here from
> `lean/KatLangArityLaws/` and is no longer built; `reproduce.ps1` still builds `KatLangArityLaws.OwnerEstablishmentModel`,
> so run the kit from a checkout of that commit. The results in this directory stay as they were recorded.

This replay runs the witnesses of the C1-c2 model through today's C#, today's Lean evaluator and the model
[`OwnerEstablishmentModel.lean`](OwnerEstablishmentModel.lean) (until 2026-12-13
`lean/KatLangArityLaws/OwnerEstablishmentModel.lean`), under both statements of the rule's clause 6(c). The rule, the results and their
classification are in [`docs/design/detached-reuse-owner-establishment-model-2026-12.md`](../../detached-reuse-owner-establishment-model-2026-12.md).
Nothing here is built by the solution, the CI or `lake build` of a target: the C# files compile only in a scratch copy of
the test project, and the Lean drivers are generated.

From the repository root (`-Scratch` names an empty directory outside the checkout; it defaults to a new temporary one):

```powershell
$kit = 'docs/design/experiments/owner-establishment'
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Scratch C:\Temp\oe                    # all three phases
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase CSharp -Scratch C:\Temp\oe
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Lean -Scratch C:\Temp\oe
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository . -Phase Summarize -Scratch C:\Temp\oe
```

| Phase | What it does | Output (in the scratch directory) |
| --- | --- | --- |
| CSharp | Copies the tracked C# tree, the conformance cases and the receiver-head replay to a new scratch directory; `instrument.py` adds `OwnerEstablishmentProbe.cs` and `Witnesses.cs` to the scratch `KatLang.Tests` and makes `DetachedExportedEvaluationTests` record every program it runs; builds; runs `OwnerEstablishmentWitnesses.Record` and the whole `DetachedExportedEvaluationTests` class | `out/witnesses.jsonl`: one record per program — group, id, source where known, the host-parent harness's C# observation (every C# route agreeing on value, emitted count, error payload and `tick()` count) and the Lean text |
| Lean | Builds `CoreTests.HostParentDifferential` and `KatLangArityLaws.OwnerEstablishmentModel` in the repository's `lean` directory (build output only); `replay.py lean` writes drivers of 25 programs and runs each with `lake env lean` (each driver must exit successfully and produce all three observations for every comparable program) | `out/lean/chunk-*.lean`, `out/lean.tsv` (per program: today's Lean, the model with the literal clause 6(c) `c2`, the model with the required-owner clause 6(c) `c2r`; outcome, payload, `tick()` count, retention), and one full compiler log per driver |
| Summarize | `replay.py summarize` joins both sides | `out/table.md` (every witness), `out/summary.md` (counts by group and class, then every witness that differs or disagrees, with its source) |

The groups: `REVIEW` the review's §4.5 programs; `RECON` reconstructions of the review's witnesses whose programs it does
not print (the review's probe directory is not tracked); `NEW` the model's new witnesses, each in every row order; `RETRY` the two stores after a caught failure, with both readers using the same state and both row orders; `LOOP`
retention under a loop at 1, 2, 4, 8 and 16 iterations; `DEFECT` the smallest witnesses of the literal clause 6(c)'s lost
refusal and their controls; `HP` the host-parent corpus cases HP-19 … HP-29 and HP-32; `RH` the receiver-head replay's
sources; `CF` every case and probe of `conformance/features/call-reference-demand.json` and `loop-steps.json`; `DE` every
distinct program `DetachedExportedEvaluationTests` runs, named by its test and an ordinal, with the helper that built it
(`MisExposed(F.P)` marks a tree whose `P` is forced exported).

Requirements: the .NET SDK of `global.json`, Python 3, and the Lean toolchain of `lean/lean-toolchain` (`lake` on the
path). The checked results are in [the complete witness table](results-2026-12-11.md). The probe leaves the production C# settings in effect for the baseline, including when it captures a mutation test’s input. The original mutation test still uses its own seam. The host-limit control is recorded only in C#: constructing its 999,999,999-item range has no corresponding Lean admission limit. The unavailability is kept out of the agreement counts.

The RETRY rows also run an internal two-demand driver. It enters the root once and retains the same stores and tick counter across the first failed demand. The second row then reads the same binding. Both orders guard the error and cumulative tick count of each attempt in all engines. Ordinary KatLang execution still stops at the first unhandled failure.
