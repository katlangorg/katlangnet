# The C#-only alias visits of six row-alias cases, 8 December 2026

The [per-decision comparison of 6 December](../README.md#per-decision-comparison-6-december-2026) found one chase that only C# makes. In six consulted-level `row-alias` cases C# made one first visit of `A = L` and Lean made no alias decision. The two `wrapped-both` cases of the same shape visited nothing in either engine. That study left the C# path and the controls unexplained. This follow-up explains both.

The C# visit comes from supply-time classification of `A.D`. Lean's `supplyNeed` allocates the suspended cell directly. For these programs, a runtime-target alias in the admitted program enables classification. The six cases have one in `U = { public C = 1 ⏎ z }` (or `⏎ m` in the `wrapped-outer` cases). The `wrapped-both` row `z + m` makes `U` an ordinary algorithm, and the gate stays closed. Both engines return `0` without using an alias binding cell. Skipping classification changes no source outcome on the five C# routes or publication, checkpoint or host effect in the study. The chase takes one static name step. These observations leave no language-policy choice for the owner.

## Inputs and revisions

Each program ends with `{ public X = Apply(A.D) ⏎ X }.X`, with `A = L` and `Apply(f) = 0`. The cases with a wrapped binding run inside `M(1)`. See [`ConsultedLevelReentryFamily.cs`](../../../../../dotnet/fuzz/KatLang.ParserFuzz/Semantic/ConsultedLevelReentryFamily.cs) and its [Lean encodings](../../../../../lean/CoreTests/ConsultedLevelReentryFamily.lean).

| Case | Row of `U` | `U` is a runtime-target alias |
|---|---|---|
| `root-level/alias-outside-argument`, `wrapped-level/alias-inside-member` | `z` | yes |
| `wrapped-outer/name-list`, `…/alias-inside-member`, `…/alias-outside-argument`, `…/qualified-argument` | `m` | yes |
| `wrapped-both/name-list`, `wrapped-both/qualified-argument` (controls) | `z + m` | no |

The kit traces `d016854f`. Since 2026-12-13 it no longer compiles against `main`: `SupplyVisitProbeTests.cs` prints `EvaluationBudget.ActivationWatermark`, which the removal of the bookkeeping of detached evaluation deleted (over `96fdabb3`, the last commit that has it; the kit was not run there). The 6 December census traced the visits on `53606aeb`. The brief's triage baseline was `a02e20c7`. In `61e70712` (Option S, owner decision of 7 December 2026), `DotPathReachesRuntimeAlias` switched its receiver chase from `AliasChase.StaticStructure` to `AliasChase.SupplyClassification`. Both modes take the same static name step for `A = L`. The gate and that step are also present at `a02e20c7` by code inspection.

## The C# call path

The supply of `Apply`'s argument classifies the written reference before it forms the cell. This is the trace of the plain route, innermost frame first, up to the row's call:

```
AliasChaseMachine.Visit                      (the visited-set insertion the census recorded)
  <- AliasChaseMachine.AdvanceStep <- Advance <- Run <- Chase
  <- Evaluator.ChaseAlias                    (AliasChase.SupplyClassification, no binding)
  <- Evaluator.DotPathReachesRuntimeAlias    (head A by LookupLexicalRaw; A is an alias)
  <- Evaluator.ReferenceReachesRuntimeAliasCore <- ReferenceReachesRuntimeAlias
  <- Evaluator.SupplyCell                    (gate MayReachRuntimeAliases && MayResolveThroughAlias(A.D))
  <- Evaluator.TrySupplyArgument <- FormNeedSupply <- EvalNeedUserBodyCounted <- EvalUserCallCounted…
```

The probe adds the `ReferenceReachesRuntimeAliasCore` frame. The counted, generic and optimized routes use the same path. The asynchronous twin reaches the same synchronous `FormNeedSupply` from `EvalNeedUserBody`. The `root-level` and `wrapped-level` cases read `X` through `EvaluateDetachedZeroArgPropertyResult`. The four `wrapped-outer` cases and the `wrapped-both` counterfactuals read it attached. Both access paths make the same visit.

The chase is a single static step. `AdvanceStep` visits `A`. Its row `L` is no runtime row (`AliasTargetRows.IsRuntimeRow`), so `TakeStep` resolves `L` by `LookupLexicalNoted` from `A`'s scope. The selection is structural. The input record is removed, so nothing is noted. The next iteration reaches a user algorithm and ends the chase with `Identity(L)`. The chase has no memo binding. `DotPathReachesRuntimeAlias` passes none, and the chase ends before the step's binding could be used. So it publishes no static-end memo. Then `LookupPropBinding(L, "D")` selects `D`, a user algorithm, and the classification answers `false`. `SupplyCell` forms an ordinary `ExpressionSuspension` cell without a runtime projection. A run with the gate closed forms the same cell. `Apply` never demands it.

Each `ChaseAlias` call of the classification builds a fresh `AliasChaseMachine`, whose visited set is discarded on return. A supply-time chase projects nothing, so it never parks for an asynchronous retry. Its visit therefore cannot take part in another chase's cycle decision.

## Why the `wrapped-both` controls visit nothing

`SupplyCell` classifies a reference only when `EvaluationBudget.MayReachRuntimeAliases` is true. The run sets that flag once, before evaluation, from `AstStructuralPreflight.MayReachRuntimeAlias`: some admitted node is a deferred module region, or an alias whose target is a runtime row. In the six programs, the carrier `U` has the lone parameter row `z` or `m`. In `wrapped-both`, `U`'s body `z + m` is no alias, so the gate stays closed and no classification runs. Two counterfactuals give both directions, on every route:

- `cf-runtime-alias`: each control preceded by an unused `W(w) = { V = w ⏎ V }`, whose `V = w` is a runtime-target alias. The gate opens, C# classifies `A.D`, and C# makes the same single visit. Lean still makes none.
- `cf-no-runtime-alias`: each of the six with `U`'s row changed to `z + 0` or `m + 0`. The gate closes, and C# classifies and visits nothing.

On the generic route for the 98 non-recovering consulted-level cases, the gate is open in 76. Of those, 46 classify a reference and every classification answers `false`. Only the six record a visit during classification. `family.tsv` records counts per case.

## What the visit changes

The skip-classification probe mode answers “no reach” without chasing. The six cases and the `cf-runtime-alias` pair give the results below in both modes. Budget totals and property-cache publications are read on the generic, optimized and asynchronous routes. Per-run events cover all five routes.

- The plain route returns `0`. Each counted route reports `ok 0 n=1`.
- Both observed synchronous routes publish `X` once. The asynchronous route publishes one entry, the total its observer exposes. The probe records no alias binding-cell access or value-view cell lookup.
- **Run state.** The run-scoped static-end memo stays empty and no route decision is settled. No static-end memo is published anywhere, so none on an activation either. No route navigation, settled-route reuse or open route occurs.
- **Checkpoints and charges.** The budget's `CheckContinuation`, `ObserveToken` and `ObserveCancellation` run the same number of times, and none runs inside the classification. Steps, expression checkpoints, structural work units, ticks, resolution retries, parked resumes and the activation watermark are all unchanged.
- **The cell.** `A.D`'s cell has the same kind (`ExpressionSuspension`, no runtime projection) and is never demanded.

Of the compared budget fields, only `AliasChaseVisits` changes, from 1 to 0. The visit events show the same difference on all five routes. The programs invoke no effectful host operation and leave the tick count at zero. Code inspection shows that classification selects and wires declarations without running their bodies. Across the whole family the two modes agree on the measured effects and on the neutral outcomes, which compare values, emission counts where available, and error categories.

On both Lean routes (`runResultM` and `runCountedM`), `supplyNeed` allocates an `.expression` cell for `A.D`. The trace shows zero first VALUE demands and zero `resolveAliasChase` visits. Lean returns `0`, publishes `X` once per route, and ends with zero alias binding cells and zero ticks. These observations agree with the uninstrumented build. In the demanded controls, `Apply(f) = f` makes both engines report `LocalOnlyProperty`. C# makes its classification visit before the VALUE demand, and both engines make the structure visit during the demand. A plain `A(2)` makes one invocation visit in each engine.

## Structural lookup and unsettled `.Algorithm` routes

This visit is the static identity work for a name. The route-decision branch of `AdvanceStep` runs only for a runtime row: an argumentless `.Algorithm` link whose head is not a parameter. That branch is the one the Option S regressions L1i, L1m and RS went through ([differential observations](../../../differential-observations.md#supply-time-route-classification-option-s-2026-12-07)). It reuses a settled decision, or it navigates the receiver through the static structure. When that structure ends at a runtime-target alias, it leaves the route open (`LeaveRouteOpen`). The cell then becomes a runtime projection, and nothing is projected. Before `61e70712`, that navigation nested a projecting structure chase and could run receiver effects at supply time. A settled decision that read projections also checks the run's continuation there (`SettledRoute`; `SupplyTimeClassificationTests.SettledMemberRoute_ChangesFreshClassification_AndChecksContinuation`). None of this happens for `A = L`. The trace has no route navigation, settled-route hit, open route or classification checkpoint.

## Finite observations and general claims

**Observed** (scratch kit at `d016854f`, both engines instrumented):

- The 20 programs listed under Reproduce, on five C# routes, in production and mutant mode.
- The 98 non-recovering family cases, on the same routes and in both modes.
- The 20 programs on two Lean routes, with outputs equal to the repository build's.

**From the code, not traced in general.**

- Lean supplies a cell without classifying it, so a supply runs no chase.
- C# classifies a supplied reference when four conditions hold. The run gate is open. The run has no deferred module region; with one, every reference cell becomes a runtime projection without a chase. The written expression is a name, an argumentless dot path or an inline alias block. It is not captured as an invocation plan or classified earlier as a runtime-projection source.
- Classifying an alias-headed reference can add C# chase visits at supply time. Lean can visit the alias when a demand actually chases it.
- Such a classification can write C#-only state. With a name head, which has a binding, it publishes the static-end memo. A route decision made from static facts can be settled. Open levels can be consulted ([R-1 brief, "Cold and memoized levels"](../../../r1-open-target-owner-decision-brief-2026-11.md)).
- A reused route decision that read projections checks the run's continuation.

These effects are documented as implementation-only and outcome-preserving. This kit does not show them preserving outcomes beyond its inputs.

**Not established.** No proof covers inertness of the classification in general, and no test pins that the six cases visit only through it.

## Relation to E-35 and E-37

The [ledger](../../../formal-correspondence-ledger.md#evaluator-and-heap) rows E-35 and E-37 describe Lean's `resolveAliasChase`. E-35 covers the visit key and the revisit decision. E-37 covers the activation chains at its recursive requests. This visit has no Lean request, so it is outside the domain of both rows. E-37's nearest-against-full-chain agreement concerns Lean requests, and nothing on the Lean side corresponds to this visit. A C# visit of the classification lives in a visited set that only its own chase sees. So, from the code, it cannot change a revisit decision that E-35's keys would govern. The 6 December comparison treated the six as named exceptions for the same reason.

## Limits

- This is scratch evidence. Both engines are instrumented only in an exported tree, and no test or CI job runs the kit.
- The mutant compares production with a classification that does not run. It shows what the chase adds on these inputs, not that the classification is inert where it answers `true`.
- The generic, optimized and asynchronous routes expose budgets and publications to the probe. For plain and counted the probe checks the result and per-run events. The cancellation comparison counts checkpoints with no cancellation injected. It does not measure cancellation timing or wall-clock overhead.
- The two source reports named in the brief, tasks `9406f8ef…` and `34e7aec5…`, were not available locally. The first is the 6 December comparison committed as `f77cc470`. This study adds one fact to the second, the cancellation question for `SupplyCell`: in these cases the classification passes no checkpoint, so a cancellation cannot be observed inside it.

## Reproduce

**Do not pass a checkout of `main` to `reproduce.sh`.** The script exports the supplied Git checkout's `HEAD` and uses its Lean build. The probe cannot compile on `main` because `EvaluationBudget.ActivationWatermark` was removed. The authors did not run the kit on `96fdabb3`, the last revision with that field.

**Historical reconstruction (unverified).** The study used `d016854f`. Its child `f709eb04` added the kit without changing the engine inputs. The script reads the probes and patches beside itself, so extract the whole kit separately and give it a detached source checkout and a fresh, empty scratch directory.

Start at the repository root in Bash (Git Bash on Windows) with both commits available locally. Put Git, tar, Perl, the .NET SDK specified by `d016854f`'s `global.json` and `lake` from its `lean/lean-toolchain` on `PATH`. The script expects an English `dotnet test` summary.

```bash
(
  set -euo pipefail
  work=$(mktemp -d "${TMPDIR:-/tmp}/supply-visit.XXXXXX")
  git clone --no-checkout . "$work/source"
  git -C "$work/source" checkout --detach d016854f
  mkdir "$work/kit" "$work/scratch"
  git archive f709eb04:docs/design/experiments/alias-scope-identity/supply-visit |
    tar -x -C "$work/kit"
  cd "$work/source"
  (cd lean && lake build KatLang)
  bash ../kit/reproduce.sh "$PWD" ../scratch
)
```

The script prints the scratch path. Check that `scratch/BASE_COMMIT.txt` starts with `d016854f`.

The script runs `SupplyVisitProbeTests` on the instrumented export, checks the Lean decisions and compares the generated driver's output byte for byte across the two Lean builds. A successful run would print `PASSED` and leave the following results under `scratch/out/`.

- C# decisions and visit stacks in `trace.txt`, with `summary.tsv` and `family.tsv`.
- Lean outputs in `lean-out-repository.tsv` and `lean-out.tsv`, with `lean-trace.log` and `lean-decisions.tsv`.

The 20 programs are the six, the two controls, the two `cf-runtime-alias` and six `cf-no-runtime-alias` counterfactuals, the two `cf-demanded` cases (`Apply(f) = f` in the first two of the six) and two alias-call controls.

| File | Purpose |
|---|---|
| [SupplyVisitProbe.cs](SupplyVisitProbe.cs) and [patch.pl](patch.pl) | The C# hooks and the mutant switch |
| [SupplyVisitProbeTests.cs](SupplyVisitProbeTests.cs) | The programs, the five routes, the expectations, the family sweep and the Lean driver |
| [patch-lean.pl](patch-lean.pl) | Lean traces of chase visits, supplied expression cells and their first VALUE demand |
| [reproduce.sh](reproduce.sh) | Export, build, both phases and the Lean checks |
