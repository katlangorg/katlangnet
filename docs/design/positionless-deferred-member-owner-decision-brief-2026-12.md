# When to check a positionless host member in a deferred unit

**Recommendation for the owner, December 2026.** Check the inferred-parameter output rule (X-07) when a selected unit materializes, before any body effect. Keep the primary diagnostic span empty when the member has no legitimate anchor. Q-61 already requires checking unread declarations at selection. Lean checks the same invariant across the whole tree in `validateAlgorithmTree`. This is a proposed change to the low-level C# host path. The current policy remains in effect pending the owner's decision. [Q-61](language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) · [X-07](language-rules/ownership-and-lookup.md#inferred-signatures-are-held-to-the-rules-of-written-ones-x-02-september-30-2026)

## What happens today

```katlang
F(0) = 0
F(n) = {
  open 'https://mods.test/plain.kat'
  D = { 4 } + 1
  trace(1) + 6
}
F(1)
```

On `main` at `6b9a6544`, `Parser.ParseAsync` with a downloader leaves the second branch deferred. Before `Evaluator.RunAsync`, the host appends an inline open target to the retained open list of the block inside `D`. Its public member `M` has a stored parameter `x` treated as inferred, a public `V = 1`, and no output. The located twin differs only in the declaration span the host gives `M`, the written `D` at 4:3. For each demand below, the final row reads `trace(1) + D`.

| Use in selected branch | Without a usable member span | With the host's declaration span |
| --- | --- | --- |
| Unused, program as shown | Returns `7` | `ExplicitParametersRequireOutput` at `D` |
| Read `M` as a value in `Read() = M + 0`, then call `Read()` | `ArityMismatch` (expected 1, supplied 0) at `M`, 4:18 | Same materialization failure at `D` |
| Call `M(n)` | `MissingOutput` at `M(n)`, 4:9–4:13 | Same materialization failure at `D` |
| Read `M.V` | Returns `3` | Same materialization failure at `D` |

Every selected case fetches once. With the declaration span, the materialization front end rejects the unit before `trace(1)`. Without it, the body runs the trace once, and any error comes from evaluating the written demand. `F(0)` returns `0` with zero fetches and zero traces for all four uses at both locations. A span on the capture alone or on the enclosing open target also leaves the unused result at `7`.

| Control | Result, phase and location |
| --- | --- |
| Same capture-free pattern expanded as a tree or shared as a DAG | Both unused twins return `7` without a location. Both fail during materialization with X-07 at the host-supplied declaration when located. |
| Ordinary source, `public M = { a, b = x, 1 }` | The selected unit fails with X-07 at the written inference `x` (4:36) before the trace, for all uses, including navigation via `M.a`. The unselected unit returns `0` without a fetch. Removing the load makes either selection a front-end `ParseFailure` at `x` (3:36). Imported source has its import site as a fallback. |
| Whole positionless host tree handed to the evaluator | The synchronous and asynchronous pre-evaluation gates report `ExplicitParametersRequireOutput` before evaluation, for all four uses. There is no caller span. |

## Compatibility and attribution

The existing gate skips deferred placeholders. At materialization, `InferredParameterOutputValidator.ValidateDeferredBody` finds the completed signature but emits X-07 only if it can anchor it. A host that inserts the member between parsing and evaluation can therefore observe a successful value or a later demand error. The recommendation would replace those outcomes with X-07 before the trace. Unselected units would stay silent. Written and imported source already have anchors. A host-added list marked as *explicit* follows a separate parser-owned check.

For the positionless member, the written `F(1)` at 7:1–7:5 in the example is the caller that selected the unit. It exists even when nobody reads `M`. A prototype produced a spanless primary diagnostic and the public error at that call with the context “while evaluating call to F”. Adopt that contextual attribution when a caller span exists, with a narrow qualification to Q-61's written/import-site rule. When the entire call chain is positionless, leave the public error span empty too. Neither the unrelated load nor the enclosing block locates the declaration of `M`.

## What was already covered

The X-07 public API tests establish the written, imported and deferred source results and the whole-host-tree fallback. The Q-61 open-target tests cover selection and silence. The shared-pattern regression covers the located, unread host member for both tree shapes. The q58 P6 log also records `7` for the unlocated tree and DAG and X-07 at 1:14 when a located inferred capture was added. The anchor walk fix at `0ee53ba2` is already on this baseline. [X-07 tests](../../dotnet/tests/KatLang.Tests/InferredParameterOutputValidationTests.cs) · [Q-61 tests](../../dotnet/tests/KatLang.Tests/OpenTargetResolverValidationTests.cs) · [Shared-pattern tests](../../dotnet/tests/KatLang.Tests/SharedPatternDagConsumerTests.cs)

The previously unpinned boundary was the positionless *selected host unit*, including its bare read, call and structural lookup. The focused tests now exercise it alongside the located and unselected twins. The original observation is in `artifacts/validation/q58-anchor-table/out/p6.txt`. The prototype's primary and public spans are recorded in `artifacts/validation/positionless-deferred-output/out-report-m/p1.txt`. [Focused tests](../../dotnet/tests/KatLang.Tests/PositionlessDeferredMemberDecisionTests.cs)
