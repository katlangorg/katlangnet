# A held member call can distinguish Lean and C# in ordinary source

> **Status (2026-12-14).** The replay still checks outcomes, exposure and
> publications. Its Lean driver reads plan routes from `CoreTests.HostParentRoutes`.
> For the former C# admission trace and Lean retained-cell records, use the
> driver at `96fdabb3`, the last commit with those observations.
>
> **Status (2026-12-12).** The owner decision of 2026-12-12 (option B with
> B1 (ii)) replaces detached evaluation: an exported calculation inherits
> nothing from its reader — no need cell, no value and no binding context — and
> no retained cell's reuse is judged. Every source of this replay now returns a
> value in both engines; 23 of the 30 sources changed (W, WI, WO, WC1, WC4, WOC1,
> S01–S05, M1, M2, M2C1, M2C3, M2INV, M3, M4, M5, M9, M10, M11 and F1). W and
> WC4 publish one P and one Q: W is `S[7, L[6], L[6], 1, 6]`, WC1
> `S[7, L[6], L[6], L[6], 6]` and WC4 `S[7, L[6], 1, L[6], 6]`, each emitting
> five values; WC2 is unchanged. `Program.cs` pins these in its Lean guards. The
> portable case is now `exported-property-reads-through-callable-of-its-own-call`,
> which returns `1`. The sections below record the earlier states.
>
> **Status (2026-12-06).** The owner also settled the static question (Option K):
> exposure is classified from what a declaration statically selects, and
> following a call result or a returned `.Algorithm` value adds no requirement,
> so W, WC1 and WC4 stay refused in both engines. The rule's minimal witness is
> the portable conformance case
> `exported-property-refused-through-callable-of-its-own-call` (see
> [The static question](#the-static-question-2026-12-06) below).
>
> **Status (2026-12-05).** The owner chose Option A: every execution of a held
> member call resolves its member path again under the access state of that
> execution, as Lean already did. C# now refuses W too, and all 29 source
> variants and both calibrations agree (see
> [After the owner decision](#after-the-owner-decision-2026-12-05) below). The
> sections before it record the divergence as it was measured.

On `8ee0a3cefd0454fe9fa5b315284766e2cc19f4c1`, C# returns
`S[7, L[6], L[6], 1, 6]` (five emitted values) for [witness.kat](witness.kat).
Lean refuses the second read of `Box.Mk` with
`localOnlyProperty "Box" "Mk" (localCapturedAncestorParams ["y"])`.
The production parser accepts this program. Lean's independent `exposureAgrees`
check succeeds, including the required binding names and declaring-owner depths.
This was the smallest complete witness in the 29-source search.

## Reproduce from the repository root

Run each command after its predecessor succeeds. The first two commands replay
the existing HP-25 controls. The additional Lean module provides the C# prelude
for the exposure judgment.

```powershell
dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter "FullyQualifiedName~HostParentDifferentialTests.HeldMemberCall"
cd lean
lake build CoreTests.HostParentRoutes
lake build CoreTests.ExposureJudgment
cd ..
dotnet run --project docs/design/experiments/receiver-head/Replay.csproj -- artifacts/validation/receiver-head-replay
cd lean
lake env lean ../artifacts/validation/receiver-head-replay/Replay.lean
cd ..
```

For just the public C# result, run
`dotnet run --project dotnet/src/KatLang.CLI -- run docs/design/experiments/receiver-head/witness.kat`.
The replay writes the literal text of each source variant and its Lean encoding
under the requested output directory. It uses `KatLangEngine.Run` on each source
and sends the same cleanly elaborated tree to the five-route C# harness and
`LeanAstEncoder`. The Lean replay checks exposure for every case and prints
the outcome, error payload on failure, publications and plan routes.
The sole forced tree comes from the existing HP-25a corpus fixture.

## Calibration and exposure

| Input | C# | Lean | Published by C# / Lean | Exposure agrees |
|---|---|---|---|---|
| [Original HP-25i](original.kat) | `S[L[2], 1, 2]`, emitted 1 | Same | P,Q / P,Q | Yes |
| HP-25a, with only P and Q forced exported | Same as HP-25i | `localOnlyProperty [Sub, captured]` | P,Q / P | No |
| Source witness W | `S[7, L[6], L[6], 1, 6]`, emitted 5 | `localOnlyProperty [Mk, captured]` | P,Q / P | Yes |

| Elaboration | Exported, with no required bindings | Local-only, with binding and owner depth |
|---|---|---|
| Original | `Cap`, `F`, `F.Lib`, `F.Lib.Sub.Box`, `F.Lib.Sub.Box.Mk`, `F.Hold` | `F.A`, `F.P`, `F.Q` require `y@0`. Public `F.Lib.Sub` requires `y@1`. `F.Hold.G` requires `v@0`. |
| W | `Cap`, `Hold`, `F`, `F.Box`, `F.P`, `F.Q`, root aliases `B` and `A` | Public `F.Box.Mk` requires `y@1`. `F.Sel` requires `y@0`. `Hold.G` requires `v@0`. |

## The first different lookup

1. `B(7)` establishes the returned `Sel` callable and the activation of `F(1)`
   that binds `y`. `A(0)` establishes a second alias cell. Its computation
   reaches that earlier activation through `B(0)` and creates the held
   `Box.Mk(5)` inside `Hold(v)`.
2. `B(1)` reads exported `P`. As it detaches `F(1)`, its reuse of `A` is
   admitted. The cell has yet to record any read of that activation. The list
   `[v]` still has a suspended element when P publishes.
3. `A(1)` inspects `Cap(v).Arguments.count`. This selects the member and
   records its capture of `F(1)` while that activation is attached.
4. `B(2)` reads exported `Q`. As Q serves the detached `F(1)`, `P[0]`
   executes the held plan. C# uses the member stored in `PlanRoute.Wired`.
   Lean's `NeedPlan.executeAlong` runs the callee phase, which consumes the
   member path again. That second access to `Mk` produces the refusal.

In the instrumented Lean run, P was admitted to cell 16 with detached owner 0
and an empty read set. Plan 22 then selected `Mk` with `serving=[]`. The same
member note on cell 16 with `serving=[0]` was refused. The uninstrumented
model's final record has `reads=[0]` and `readers=[0]` on cell 16. In the
opened-path variant WO the C# observer records one successful consumption of
`Box` through `Lib.Sub` at route selection. Lean refuses the repeated step at
`Sub`. C#'s observer covers open selections. For the direct member, the C#
evidence is the member dispatch implementation and the public result.

The static dependency of P is the exported root alias A. At runtime the
returned callable lets A reach P's own enclosing activation. F1 additionally
stores the plan in a local alias `A1`. Its cell 25 forwards to cell 16, where
reader 0 was admitted. The same value/refusal split survives that forwarding.

## Controls and search results

| Single edit to W | C# and Lean | Publications in each |
|---|---|---|
| `A(1)` → `A(0)` in the output (WC1, like HP-25j) | Both refuse at the first access to `Mk` under Q | P |
| Final `B(2)` → `B(1)[0]` (WC2, like HP-25k) | Both return W's C# value, emitted 5 | P |
| Remove the initial `B(7)` (WC3) | Both return `S[L[6], L[6], 1, 6]`, emitted 4 | P,Q |
| Exchange `B(1)` and `A(1)` (WC4) | Both refuse P's reuse of `A`, payload `[A, exported]` | None |

The commands above replay the 29 variants defined in [Sources.cs](Sources.cs).
All 29 encoded, passed the exposure check, and produced a complete value or
structured failure on each engine. All five C# routes agreed.

| Variants | Variation | Observed pair |
|---|---|---|
| S01–S04, WO | Opened path, including early argument inspection, callee projection or loop setup, and a late `Invoke()` | C# value and P,Q. Lean refuses `Sub` and publishes P. |
| M1, M2, M2INV, M3, M4, W, WI | Direct member, lazy map or list, optional arithmetic, late value or invocation | C# value and P,Q. Lean refuses `Mk` and publishes P. |
| M9, M10, M11, F1 | Parameter receiver, nested scope, extra demand, forwarded record | C# value and P,Q. Lean refuses `Mk` and publishes P. |
| M5 | `Mk(k) = if(true, k, y)` | C# `unknownName [y]`. Lean refuses `Mk`. Both publish P. |
| S05, M2C1, WC1, WOC1 | No early selection | Both refuse at `Sub` or `Mk` and publish P. |
| S06, M2C2, WC2 | Attached demand | Both return the value and publish P. |
| M2C3, WC4 | Selection before admission | Both refuse reuse at `A`. No publications. |
| M2C4, WC3, M8 | Remove the separate warmup or use a plain call | Both return the value and publish P,Q. |

For WI, explicit invocation attempts execution while the plan's ordinary value
remains suspended. A second lookup alone is insufficient to distinguish the
engines. The observable result here depends on which activation is being served
at that lookup.

## Re-run on main, 2026-12-02

On `d4f44922265c890ba603aedf6c4aa44f9c21b40c` the commands above reproduce
the tables for all 29 source variants and both calibrations. Exposure agrees for
all 29 and the original source. The deliberately forced HP-25a calibration still
fails `exposureAgrees`, as its guard requires.

For WC4 and M2C3, the public C# message on that revision ended with

```text
Property 'A' on `an enclosing call` is local-only.
```

With the formatter change, the same refusal ends with

```text
Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.
```

The code, the payload `[A, exported]`, the position and the publications are
unchanged. [RetainedCellReuseMessageTests](../../../../dotnet/tests/KatLang.Tests/RetainedCellReuseMessageTests.cs)
pins that message, the local-only message of WC1 and that of a local-only
alias.

> **Update (2026-12-07).** The owner decision of 2026-12-07 gives this refusal
> the reason `LocalOnlyPropertyReason.NamedAliasReuse` (Lean
> `LocalOnlyReason.namedAliasReuse`). The WC4 payload is now
> `[A, exported, namedAliasReuse]`, and the message ends with
> `Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.`
> The code, the position and the publications are unchanged; the text above
> records the revision of 2026-12-02. The current record is item 15 of R-1 in
> [decision-lineages.md](../../../constitution/decision-lineages.md).
>
> **Update (2026-12-08).** WC4 is tracked as the host-parent corpus case HP-25u,
> compared with Lean on every run of the differential: both engines refuse with
> `[A, exported, namedAliasReuse]` and publish nothing (item 16 of R-1 in
> [decision-lineages.md](../../../constitution/decision-lineages.md)).

The current records are row R-1 of the
[formal correspondence ledger](../../formal-correspondence-ledger.md), "From
ordinary source" in the R-1 section of
[differential-observations.md](../../differential-observations.md), items 10, 12 and 14 of
R-1 in [decision-lineages.md](../../../constitution/decision-lineages.md) and
"Neutrality" in
[evaluator-and-hosting.md](../../language-rules/evaluator-and-hosting.md). The
owner settled W's execution rule on 2026-12-05 and the static question on
2026-12-06 ([below](#the-static-question-2026-12-06)).

## After the owner decision, 2026-12-05

Option A of the decision brief: selecting a dotted member while its enclosing
call is attached records the selection, and every actual execution of the held
member call resolves its argumentless member path again in the plan's captured
context, under the access state in effect at that execution. C# implements it
in `Evaluator.ResolvePlannedMember` (`dotnet/src/KatLang/Evaluator.CallPlans.cs`),
which repeats the route's own selection at each execution; the route itself stays
recorded. The commands above were re-run over `main` @ `06bc4999` with the
change. The generated `Replay.lean` and Lean's output are byte-identical to the
run before the change; the C# results now equal Lean's for all 29 source
variants and both calibrations (before the change 17 source variants and the
forced calibration differed).

| Input | C# before | C# after and Lean | Published by C# after / Lean |
|---|---|---|---|
| W | `S[7, L[6], L[6], 1, 6]`, P,Q published | `localOnlyProperty [Mk, captured]` at `Box.Mk(5)` (10:28) | P / P |
| WC1: `A(1)` → `A(0)` | `localOnlyProperty [Mk, captured]` | Same, at the first selection | P / P |
| WC2: final `B(2)` → `B(1)[0]` | `S[7, L[6], L[6], 1, 6]`, P published | Same | P / P |

Lean's diagnostic for W is `localOnlyProperty "Box" "Mk"
(localCapturedAncestorParams ["y"])` under the frames `call to B`, three `call
to if` and `dotCall .Mk of Box`. C# reports the same payload and frames and
locates the call at 10:28–10:37. Since 2026-12-09 C# also adds a frame of its
own, `property Q`, directly above the member access: the exported property whose
detached evaluation is refused names itself (diagnostics only; Lean renders no
such frame). `HeldMemberCallExecutionTests` checks that span
and the order and outcome of the direct `Mk` reads for W, WC1 and WC2. A repeated invocation of
one held call (`[v]` → `[Cap(v).Invoke()]`, `Cap(v).Arguments.count` →
`Cap(v).Invoke()`) is admitted at its attached execution in `A(1)` and refused
at its second execution under `Q`; before the change C# returned
`S[7, L[6], L[6], 6, 6]`, which both engines still return when both executions
are attached. W, WC1, WC2 and the repeated invocation with its controls are
host-parent corpus cases HP-25o…t, compared with Lean on every run of the
differential, so this replay is no longer their only check.

## The static question, 2026-12-06

Option K: a property's exposure is classified from the names, member paths and
opens its declaration statically selects, including the enclosing-parameter
requirements of those declarations. Following a call result or a returned
`.Algorithm` value adds no static requirement of its own, and ordinary lexical
capture is unchanged. An exported evaluation is refused where a read actually
reaches an input of the particular enclosing invocation it detached; a
different invocation of the same declaration has its own identity. The owner
kept structural access such as `F.P` and chose no propagation, narrow or wide,
and no declaration warning. An input that must travel with a later call
becomes an explicit parameter.

So W, WC1 and WC4 stay refused in both engines, as the tables above record,
and no observation here changed. The replay's programs stay outside the
conformance corpus. The rule's minimal witness is the portable case
`exported-property-refused-through-callable-of-its-own-call` in
[call-reference-demand.json](../../../../conformance/features/call-reference-demand.json):
`B(1)` is `UnknownName(y)` before `P` publishes, and its probes `F.P` and
`C = F(2).Algorithm` with `C(1)` return `1`.
