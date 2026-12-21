# Two owner decisions on deconstruction · December 2026

**List demand resolved by Option E, 2026-12-20.** All three programs below now raise `DivisionByZero`. Assignment and structural matching require the complete list before allocation. The raw view still lets `a` return `1`. Its target `r` waits, then completes every element of its slice before any selection, count or re-supply. See [VAR-03](../constitution/constitution.md#law-var-03), [VAR-05](../constitution/constitution.md#law-var-05) and [the decision record](ordinary-data-option-e.md).

**Missing root input resolved by R-A, 2026-12-21.** [PAR-03](../constitution/constitution.md#law-par-03) retains the whole-root report before the first output row when no output row requires any missing input. This decision is independent of Option E.

## 1. When a collected list position is read

**Historical comparison.** This section records the pre-decision behavior and alternatives. Option E supersedes L2 and L3 and the former results below.

These three programs run with `katlang run example.kat`. The middle position fails if demanded.

**Plain-list assignment** fails with `DivisionByZero` at `1 / 0`.

```katlang
a, *r = [1, 1 / 0, 5]
r[1]
```

**Structural list pattern** returns `5`. Changing the body to `r` and the call to `F([1, 1 / 0, 5])[1]` fails. Returning the collector demands its slice before the caller can select.

```katlang
F([a, *r]) = r[1]
F([1, 1 / 0, 5])
```

**Argument-view assignment** returns `5`, including through an intermediate property `S = r` followed by `S[1]`.

```katlang
Capture(meta op) = op
Pack(*items) = 0
R = Capture(Pack(1, 1 / 0, 5))
a, *r = R.Arguments
r[1]
```

**Matching comes first.** An unused assignment does nothing. When a target is needed, or when a call matches a list pattern, the binder discovers the length and checks cardinality. Discovering a filtered list can run predicates. Plain, distinct names bind positions without demanding them. With a constant body `7`, the head `F([a, *r])` accepts `[1 / 0, 2]`. The head `F([0, *r])` fails on the same input while matching the literal. Nested structural fields inspect their own position, and repeated value names inspect positions to establish equality. A sequence argument such as `(1, 1 / 0, 5)` must already be evaluated to match a sequence pattern.

**After binding**, these are the current observations for the three programs above. Each row makes a fresh run, replacing only the expression that reads `r`. In the spread row, define `Count(*xs) = count(xs)` in the same program.

| Expression | List assignment | Inside list pattern | View assignment |
| --- | --- | --- | --- |
| `r[1]` or `last(r)` | DivisionByZero | 5 | 5 |
| `count(r)` | DivisionByZero | 2 | 2 |
| `r[0]` or whole program result `r` | DivisionByZero | DivisionByZero | DivisionByZero |
| `Count(r*)` | DivisionByZero | 2 | DivisionByZero |

The assignment target is a property. Its first value demand evaluates the collected positions left to right, stopping on failure. Inside the list pattern, selection, `count`, `first`, `last` and `take` can observe the retained cells directly, and an argument spread transfers them. A view target holds a list of positions. Its selection is lazy and spreading its list demands the values. [Current collecting rules](language-rules/call-by-need.md#need-07--lazy-supply-eager-collection-value) · [Argument views](language-rules/call-by-need.md#argument-views-rarguments-callreference-s2-2026-10-17)

- **Slice boundaries.** In both plain-list forms, inputs `[1 / 0]` and `[1, 2]` give whole tails `[]` and `[2]`. For `[1, [2, 1 / 0], 3]`, both return `2` for `r[0][0]` and fail for `r[0][1]`. Demanding an outer position preserves its inner list.
- **Effects.** Replace the three input values by `tick()` and read `r[1], tick()`. Assignment yields `(2, 3)`. The pattern and the view yield `(1, 2)`. The first fixed position is unused in all three.
- **Repeated failure.** For a stored list `L = [1, Mark(1) / 0, 5]`, an internal test receiver demands the failing collected position and `L[1]` in one run. Each demand reports the same division span and `Mark` runs once. The pattern and view have the same sharing with their original positions. Ordinary source execution stops at the first error. [Repeated-demand tests](../../dotnet/tests/KatLang.Tests/DeconstructionOwnerDecisionTests.cs)

### List options and compatibility

| Option | Assignment target | Structural list pattern |
| --- | --- | --- |
| **L1 · Keep** | First value demand evaluates the slice. | Observers use retained cells. Returning the collector evaluates the slice. |
| **L2 · Use the view rule for assignment** | Produces a list of suspended positions. The first example returns `5` and `count(r)` returns `2`. `Count(r*)` still demands the failing value. | Current behavior. |
| **L2b · Expose the retained slice** | Give observers and a supply spread access to the collector. Predicted results are `5` for selection and `2` for `Count(r*)`. Passing `r` to a structural list pattern still demands its whole value. | Current behavior. This variant was inferred from the existing observer rules. |
| **L3 · Extend L2 to list patterns** | As L2. | Returning the collector also produces suspended positions. `F([a, *r]) = r` followed by `F([1, 1 / 0, 5])[1]` returns `5`. A call's top-level collecting parameter keeps its current behavior. |

**Even a whole result can change.** With `a, *r = [0, tick(), tick()]` followed by `r, tick()`, today the result is `([1, 2], 3)`. L2 and L3 give `([2, 3], 1)`. The later tick runs before the returned list is materialized. An independent failing row can likewise become the first error. Partial reads can skip effects, failures or random draws entirely. With `MaxMaterializedItems` set to 3 or 4, L2 and L3 reserve the slice before demanding it. Even the whole-result version of the first program then reports `MaterializationLimitExceeded` where today it reports `DivisionByZero`.

**Preparation already shared.** The argument view prepares the invocation's route and explicit spreads once. Its readers share the recorded supply and each argument's memoized outcome. C# makes a temporary position-list wrapper when checking preparation for diagnostic blame and another when binding. Both reference the same cells. A plain list shares its discovered positions and their outcomes. Eligible C# targets also share the bind of the published right-hand side (`SharedDeconstructionBind`). L2 can choose the existing `PositionListCell` for the assignment collector in `BindAcceptedNeedPatterns`. The view's two wrappers play no part in this cost, so no allocation benchmark was needed. In Lean, L2 could extend `EvalBody.unpackedHead`. L3 also reaches the generic binder and its correspondence proofs.

## 2. A root input used only by an unused assignment

**Decision R-A.** The free name `x` on the right-hand side below becomes an input of the root. Reporting it does not evaluate the unused assignment.

```katlang
a, b = x
trace(1)
```

The test host's `trace(1)` records the call and returns `1`. For the CLI use `tick()` as the second row. Here no output row requires a missing input, so the run reports `UnresolvedImplicitParams` at `x` (line 1, column 8) with an empty host log. Inserting `c, d = y` before the trace makes the same report name both `x` and `y`. Replacing the assignment in the original program with `A = x + 1` gives the unused property its own input `x`. The host records one trace and the program returns `1`.

Q-42 applies as soon as any output row requires a missing input. The [portable worksheets](../../conformance/features/root-input-row-order.json) both start with `left, right = x` followed by `1 / 0`. The case `root-input-no-output-row-requires-is-reported-first` ends there and reports `x`. The probe `root-input-deconstruction-target-requires-its-source-inputs@probe0` adds a final `left`. There the division runs first and raises `DivisionByZero`. Neither failure returns partial output.

The [public-entry laws](../../lean/KatLangArityLaws/PublicRunBridge.lean) take the row requirements supplied by elaboration. The missing-input step cannot succeed for any such facts. With no facts it reports the whole root without evaluating rows. [Host-built roots](language-rules/evaluator-and-hosting.md#missing-root-inputs-follow-output-row-order-q-42-2026-11-28) that require an argument keep this fallback. A collecting-only root accepts empty supply and runs.

**Historical comparison.** The owner retained R-A. R-B and R-C were alternatives only for an elaborated root with missing inputs and no requiring output row.

| Source after the assignment | R-A · Keep | R-B · Run rows, then report | R-C · Ignore an input no row requires |
| --- | --- | --- | --- |
| `trace(1)` | Report `x`, zero calls | Trace once, then the same report | Trace once and return `1` |
| `1 / 0` | Report `x` | DivisionByZero at the division | DivisionByZero at the division |
| `trace(1)` then `a` | Trace once, report `x` at `a` | Same | Same |
| `trace(1)` then `y + 1` | Trace once, report only `y` at that row | Same | Same |

R-B would have made earlier effects and failures observable while every such root still failed. R-C would also have permitted success with an inferred input still in the signature, changing PAR-03 and the premise of Lean's public-entry reasoning that a root requiring input cannot succeed. Both would have required the front end to distinguish an examined root with no requiring row from a tree without applicable facts.

## Evidence and scope

Baseline `main` at `db3b1e0b`. [The focused tests](../../dotnet/tests/KatLang.Tests/DeconstructionOwnerDecisionTests.cs) now pin Option E and R-A. The measurements below describe the historical comparison. Ordinary examples use six routes including engine, generic, optimized and forced async. The same-run failure probe uses those four. Run the tests from the repository root with `dotnet test dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter FullyQualifiedName~DeconstructionOwnerDecisionTests`.

Lean observations use the actual elaborated trees. The original 59 modelled list witnesses agree on values or error category. The eight host-trace witnesses are C# observations. For the unused and demanded root controls, Lean leaves the tick counter at 0 and 1 respectively. The scratch R-B gate leaves it at 1 for both. [Lean list and view guards](../../lean/KatLangArityLaws/ArgumentViewUnpackingGuards.lean) · [Lean root guards](../../lean/CoreTests/RootInputRows.lean)

In the C# prototype comparisons, L2 and L3 changed zero of 2,743 conformance cases and probes. R-B and R-C changed the one named canonical case. None changed the outcomes of 315 extracted documentation examples. A separate bounded scan of 18,406 pre-existing test literals found two complete programs affected by L2/L3 and two by R-B or three by R-C. That scan included fragments and excluded 127 nondeterministic or random-using entries. These counts describe the samples. They do not measure production usage. The prototypes ran outside the shipped evaluators, covered R-B/R-C for unedited source trees, and supplied no Lean implementation of L2, L2b, L3 or R-C.
