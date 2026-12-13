# A successful route lookup changes whether an exported reader can reuse a binding

> **Since 2026-12-12.** The owner decision of 2026-12-12 (option B with B1 (ii)) deleted the reuse judgment of
> retained cells: an exported reader reuses a binding by its key, whoever reads it, and an exported calculation
> inherits nothing from its reader. The controls C1 and D1 (HP-32f and HP-32g) now answer in both engines,
> `S[7, L[6], 6, L[6]]` and `S[7, L[6], 1, L[6]]` (`algorithm-route-value-use-reuses-the-binding` and
> `algorithm-route-dot-form-reuses-the-binding`, formerly `…-refuses-binding-reuse`). The notes below record the
> earlier states.
>
> **Decided and aligned.** The owner decided on 2026-12-04 that Lean's behavior is the rule: deciding whether an
> argumentless `.Algorithm` edge names a declared member or the intrinsic performs the existing lookup, access
> check and route selection and records nothing; the member is recorded where evaluation consumes it. C# was
> aligned on 2026-12-05 over `main` @ `3cf3b30d` (`IsAlgorithmIntrinsicEdge` asks `SelectDotEdge` with
> `noteAdmission: false`). R1 and R2 below, the argument index, the zero-round loop setup and the second exported
> reader are now the host-parent cases HP-32a…e, with the controls C1, D1 and the brief's `Example(y)` as HP-32f…i;
> both engines observe the Lean column of the table below for each
> ([`evaluator-and-hosting.md` § Exported calculations](../language-rules/evaluator-and-hosting.md#exported-calculations),
> [differential observations](../differential-observations.md#algorithm-route-classification-witnesses-hp-32-2026-12-05)).
> The rest of this note records the comparison as it stood before the decision; W keeps its separate difference.

On `6986e64e450f0fe75accdf4549adad9ddfb9411e`, inspecting the arguments of a held
`(Box.Algorithm)(5)` makes C# refuse a later read of `A`. Lean returns four values and
publishes `P`. Both engines select the declared member and retain the ordinary call route.
They differ on **when the selection becomes a recorded input of the retained binding of `A`**.

## What happens, in order

1. Start with the [ordinary-source W fixture](receiver-head/witness.kat). Rename its public
   member `Mk` to `Algorithm`, write the call as `(Box.Algorithm)(5)`, and end with
   `B(7), A(0), A(1), B(1)`. The first two calls establish the returned callables and the
   held plan inside `Hold(v)`. The member's exposure requires the activation of `F(1)`
   for `y`, even though the taken branch computes `k + 1`.
2. `A(1)` asks for `Cap(v).Arguments.count`. This classifies the plan while its member
   body is still suspended. In the instrumented C# run the successful selection records
   owner 1 on cell `A` with no detached owner being served. In the instrumented Lean run
   the route decision returns `false` for “intrinsic”, cell 16 keeps `reads=[]`, and plan 22
   records `.call`. The two engines number the same `F(1)` activation 1 and 0 respectively.
3. `B(1)` reads exported `P = A(0)` while detaching that activation. C# sees `A.reads=[1]`
   and refuses reuse at the `A` in `P` (line 8, columns 7–8, end exclusive). Lean sees
   `reads=[]`, admits the reader and publishes `P` with a suspended list element.
   Final materialization consumes the member with the owner attached. Lean then records
   `reads=[0], readers=[0]` on cell 16.

| Ordinary source | C# outcome and published entries | Lean outcome and published entries |
|---|---|---|
| R1, argument count as above | `localOnlyProperty [A, exported]`, none | `S[7, L[6], 1, L[6]]`, emitted 4, P once |
| R2, append `B(2)` | Same refusal, none | `localOnlyProperty [Algorithm, captured]` at `Box.Algorithm` under Q, P once |
| C1, change the count to `v + 0` | `localOnlyProperty [A, exported]`, none | Same refusal, none |
| D1, use `Box.Algorithm(5)` | `localOnlyProperty [A, exported]`, none | Same refusal, none |

In C1 actual consumption occurs before the judgment. C# records the owner at classification
and checks it again at consumption. Lean records it at consumption. In D1 Lean's dot-form
classifier itself records the member evidence. R2's full Lean payload names receiver
`Box` and required parameter `y`. Publications in the table are zero-argument property
cache entries, including entries surviving a failed run.

## Where the difference occurs

- **C#.** `Evaluator.CallPlans.cs:175` calls `IsAlgorithmIntrinsicRoute`.
  `Evaluator.AlgorithmProjection.cs:248` uses `SelectDotEdge`, whose call to
  `IsAccessibleFrom` at `Evaluator.DotCalls.cs:546` enables recording by default.
  `Evaluator.cs:656` commits the selected member's owners through `AdmitMemberAccess`.
  Execution of the call-form plan resolves the callee again at `Evaluator.CallPlans.cs:1006`.
- **Lean.** In `lean/KatLang.lean`, `selectDotEdge` (11072) returns `.member _ p reads`.
  `algorithmIntrinsicRoute` (12084) and the final selection of `aliasRouteIsIntrinsicWith`
  (11122) inspect the verdict and discard those reads. The call arm of `classifyPlanRouteWith`
  (11137) returns `.call` and `NeedPlan.routeOf` (9723) stores it. Execution takes `calleeAlong`'s ordinary target (9797)
  and `projectNeedStructuralMember` records the successful access (11956).
- **Other sites.** For the value-only callee `(Box.Mem)()` with `public Mem = y`, the trace
  shows two successful C# member notes and one Lean note at consumption. Source inspection
  attributes the second C# lookup to `ResolveNoIdentityDotCallee` (`Evaluator.Calls.cs:173–185`).
  Both return `S[7, L[1], 0, L[1]]`, emitted 4, and publish P once in the R1 order.
  The ordinary aliases `AA = Box.Algorithm` and `R2 = Box` followed by `AA = R2.Algorithm`
  took the C# static step (`Ast.cs:4865`). Lean checked the alias route and recorded at
  the consuming step. These cases establish no separate observable alias discrepancy.
  Host-built alias shapes and Lean's `aliasOriginBinding?` remain outside this comparison.
  *(2026-12-07: the host-parent cases HP-35a…l now compare host-built `A = Box.Algorithm` aliases over a declared
  member, with miss, branch-only, local-only and ordinary-source controls; both engines agree, and
  `CoreTests/AliasForwarding.lean` § HP-35 guards Lean's route step and `aliasOriginBinding?` for them. See
  [differential-observations.md](../differential-observations.md), § Host-built `.Algorithm` member routes.)*

W has a different event order. It admits the reader first, then classifies a dot-form plan,
then executes it under Q. C# reuses its wired member there and Lean re-reads the receiver
path. For R1 and R2 the classification succeeds in both engines, so Lean 17's question
about retention of a *failed* route never arises. [W replay and controls](receiver-head/README.md)

Across 26 ordinary-source variants, a scratch C# build skipped admission for this intrinsic
test while preserving the verdict for a declared member. A separate scratch Lean model
recorded the evidence at both route decisions. Each change switched the
same five outcomes, shared payloads and publication counts to the other engine's observations.
Those five used an argument count, an argument index, zero-iteration loop setup, a later
detached demand, or a second exported reader. The renamed W control kept its original divergence.
The Lean model is authoritative here. Any
decision to change what constitutes consumption belongs in a separate task. R1 and R2
are candidates for the host-parent differential corpus with distinct engine observations.
C1 supplies the matched consumption control.

## Reproduce the comparison

From the repository root in PowerShell, use the existing W replay's parser, five-route C#
harness, Lean encoder and exposure check. The following replaces only the driver in a
scratch copy. Each outcome is printed together with its publication counts. The Lean
output also includes the retained-cell records.

```powershell
$fixture = 'docs/design/experiments/receiver-head'
$scratch = 'artifacts/validation/lean07/replay'
New-Item -ItemType Directory -Force $scratch | Out-Null
Copy-Item "$fixture/Replay.csproj","$fixture/witness.kat" $scratch
$driver = @'
var w = Read("witness.kat");
var r1 = w.Replace("Mk(k)", "Algorithm(k)").Replace("Box.Mk(5)", "(Box.Algorithm)(5)")
    .Replace("B(1), A(1), B(2)", "A(1), B(1)");
RunSource("R1", r1);
RunSource("R2", r1.TrimEnd() + ", B(2)");
RunSource("C1", r1.Replace("Cap(v).Arguments.count", "v + 0"));
RunSource("D1", r1.Replace("(Box.Algorithm)(5)", "Box.Algorithm(5)"));
RunSource("V1", r1.Replace("Algorithm(k) = if(true, k + 1, y + 0)", "Mem = y")
    .Replace("(Box.Algorithm)(5)", "(Box.Mem)()"));
RunSource("W", w);
'@
$source = Get-Content -Raw "$fixture/Program.cs"
($source -replace '(?s)// Use the corpus.+?(?=File.WriteAllText)', ($driver + [Environment]::NewLine)) |
    Set-Content "$scratch/Program.cs" -Encoding utf8
dotnet run --project "$scratch/Replay.csproj" -- "$scratch/out"
Push-Location lean
lake build CoreTests.HostParentDifferential CoreTests.ExposureJudgment
lake env lean "../$scratch/out/Replay.lean"
Pop-Location
```

The inputs pass `SourceProvenance.ParseValid`. Lean evaluates the encoded elaborated trees
with their root-row inputs and independently checks `exposureAgrees`. C#'s harness compares
values and structured failures across five routes, named publications on its synchronous
cache-observing routes and the total on async. The numbered event trace above came from
instrumented plain runs. This replay uses the production engines for the outcomes.
