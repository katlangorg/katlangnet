# Sequence-Boundary Audit and Semantic Explorer (July 2026)

> **Syntax note (2026-07-29):** the collection/spreading surface syntax was later redesigned: prefix `*name` is now the collect marker (collecting binding / collecting parameter), postfix `value*` is the spread marker, and the former spellings `name...`, `spread(x)`, and `x.spread` are no longer KatLang syntax (`spread` is an ordinary identifier). Spellings in the historical text below are the spellings of their time; the semantics they describe are unchanged.

> **Syntax note (2026-10-12):** selection is now variadic postfix selection `x[i]` (`docs/design/language-rules/sequences-lists-and-calls.md` § Variadic postfix selection); the colon form `x:i` is retired with a migration diagnostic. Read a historical `x:i` below as `x[i]` and `x:i:j` as `x[i][j]`; the corpus and both generated artifacts use the bracket spelling.

> **Syntax note (2026-11-11):** string interpolation and double-quoted strings were removed from KatLang (STR-03, `docs/design/language-rules/syntax.md` § Strings). The only string literal is the raw single-quoted `'text'`; a double quote in code is the lexical error `UnsupportedDoubleQuotedString`. Passages below that mention interpolation, holes or double-quoted literals are dated records of the removed feature; §5.1 states the current corpus counts.

Status: completed audit + durable validator. This document is the Phase-1
receiver/boundary review deliverable for the small-state arity-semantics
validator, and the reference for the invariants that validator enforces.

> **Update (2026-07-17, builtin-list follow-up).** Collection-producing
> builtins (`filter`, `map`, `order`, `orderDesc`, `distinct`, `take`, `skip`,
> `range`) now materialize ONE exact immutable list value via
> `makeCollectionListResult` / `MakeCollectionListResult`;
> `combineCollectionResult` / `CombineCollectionResult` no longer exists:
> zero kept items form `[]`, one kept item forms `[item]`, and builtin
> the builtin collection view opens a lone bound LIST like a lone sequence value.
> Canonical arity capture and output-slot combination remain sequence-centered.
> Variadic/collecting binding now uses exact immutable list collection instead. The semantic descriptions below have been updated;
> the corpus/accounting history remains the July 2026 audit record. See
> AGENTS.md and `dotnet/src/KatLang/CALLABLES.md` for the operational rules.

The validator itself lives in:

- `dotnet/tests/KatLang.Tests/SemanticExplorerCorpus.cs` — bounded value space x receiver templates (shared corpus),
- `dotnet/tests/KatLang.Tests/SemanticExplorerHarness.cs` — neutral observation format (raw structure, emitted count, error category),
- `dotnet/tests/KatLang.Tests/SemanticExplorerTests.cs` — C#-side structural invariants + machine-readable report,
- `dotnet/tests/KatLang.Tests/SemanticExplorerLeanArtifactTests.cs` — generator/pin for the differential artifact,
- `lean/SemanticExplorerCases.lean` — generated Lean AST corpus with `#guard`s pinned to C#-observed results (`lake build SemanticExplorerCases` fails on any Lean/C# divergence).

## 1. The current boundary model (as implemented)

One rule with four explicitly documented non-boundary exceptions, confirmed by
executable evidence on the surface corpus (current accounting in §5.1).

**Counts.** Every evaluation step carries `CountedResult = (value, emittedCount)`.
`Result.valueCount` is 0 for `()` and 1 for everything else.

**Value boundaries** (result re-counted to `valueCount` via
`reCountValueBoundary` / inline equivalent — the value itself is never
rebuilt): user calls, conditional calls, lexical zero-arg property access `A`,
explicit call `A()`, structural dot access `A.B` / `A.B()`, `if`, and the
collection-producing builtins (`order`, `orderDesc`, `distinct`, `take`,
`skip`, `filter`, `map`, `range`, `atoms`).

**Non-boundaries** (multi-item counts flow through):

1. Root/body output accumulation: a spread slot contributes its spread item
   count (possibly 0); a **non-spread slot contributes `max(1, emitted)`** —
   so `()` stays one visible row, and a supply-emitting expression such as
   a multi-slot loop result emits several rows at root. *(September 2026:
   indexing no longer emits a supply — see **Indexing** below. October 2026,
   Q-26: a completed `while`/`repeat` is a value boundary too, so no surface
   non-spread expression emits a supply any more — a lone loop row is one root row; see
   `language-rules/sequences-lists-and-calls.md` § Loops.)*
2. `while`/`repeat` multi-slot loop state. *(October 2026: only the step's own
   row supply — the loop's iteration protocol — remains multi-item; the
   completed loop result is one value, Q-26.)*
3. *(Superseded, October 2026 — Q-25 resolved, Option B: a `map`/`reduce`
   callback returns its ORDINARY call result, so a multi-output callback body is
   one sequence value and `()` an ordinary value, exactly as at every call
   boundary. Formerly: "The strict single-value `map`/`reduce` callback contract
   (multi-output or `()`-valued callback results are errors, not grouped
   values).")*

*(Superseded, July 2026 collecting-binding change: raw variadic parameter
storage — `variadicSupplyEnv` / `VariadicStreamEnv` with raw item counts —
was removed. Collecting bindings now collect ONE exact immutable list with emitted
count 1 (`collectSegment` / `CollectSegment`), and forwarding is ordinary list
spread: `sum(a)` passes the bound list as the one collection argument, and
`a.spread` re-spreads exactly the collected items.)*

**Construction.** Surviving parenthesized lists parse to `Capture` bundles whose
written slots keep `()` items visible; slots are combined with the shallow
`CombineOutputSlots` (1 slot -> the slot itself, else one sequence value).
Written singleton parens are transparent (`(1)` = `1`, `(())` = `()`,
`(((1,2)))` = `(1,2)`). Deep `Result.Normalize` is applied only at
construction/capture sites whose inputs are already canonical, so it never
flattens meaningful nested multi-item structure.

**Collection builtin returns.** `filter`, `map`, `order`, `orderDesc`,
`distinct`, `take`, `skip`, and `range` materialize one exact immutable list:
0 items -> `[]`, 1 item -> `[item]`, and 2+ items -> `[item, ...]`, preserving
all sibling boundaries including `()` items. This exact materialization is not
canonical arity capture. `atoms` joined this family in the issue #136
follow-up: it recursively collects numeric atoms through both sequence and
list boundaries via the dedicated `languageAtoms` collector and materializes
them as one exact list. (Since first-class Booleans — September 2026 — truth
is not read from any atom view at all: only a Boolean value is a condition,
`Result.asBool?`, so lists, numbers, and strings alike have no truth value.)

**Spread.** `expr.spread` opens exactly one layer via `spreadItems`: `().spread` and
`[].spread` contribute zero items, an atom spreads to itself, a sequence or list
supplies its immediate items, and nested values stay intact.

**Indexing / selection (revised September 2026).** SELECTION IS A VALUE
BOUNDARY: `x:i`, `first(x)`, and `last(x)` select one top-level item of the
target's position view and return it exactly as stored, re-counted through the
ordinary value boundary — `(selected, valueCount selected)`. A selected
sequence or list is one value at EVERY receiver (a lone root row, a collecting
dotted receiver — which, since dot-call passes a value, is the ordinary leading
argument — a loop-step row, a callback body), a selected `()` re-counts to
zero values (like any `()` value; the root bump still shows it as one row, and
passed unspread it is one written argument, `[()]`), and a selected `[]` is
one exact list. Only the spread marker opens a
selected value, one boundary. Higher-order callback items are selected values
under the same rule. *(Superseded: the original audit modeled `x:i` as a
"selection projects content" supply `(projectedValue, itemCount)` observable
at root rows and dotted collecting receivers; that projection — Lean
`projectSelectedContent`, C# `SelectProjected`/`ProjectIteratedContent` — was
removed. The matrix rows and §3/§4 notes below that mention the projection
supply describe the July 2026 model; the current rule is
`docs/design/language-rules/sequences-lists-and-calls.md` § Value boundaries.)*

**Equality.** `==`/`!=` compare evaluated raw structure (`BEq` / 
`Result.ValueComparer`), no normalization at comparison time, mixed kinds
compare unequal. `()` is a first-class operand for `==`/`!=`. For every
*non*-equality binary operator it is an ordinary non-scalar operand and is
rejected like `(1, 2)` or `[]` (SYN-01, September 2026: `() > 1` and
`() + ()` are type errors). Unary `-()` and `not ()` are likewise value-kind errors
(`typeMismatch`), exactly like other unsupported sequence/list operands. *(Corrected
2026-10-05, Q-27 / X-31: this note said both failed their numeric conversion with
`badArity`; `not ()` was already the Boolean-operand `typeMismatch` since the
Boolean value kind, and `-()` became the numeric-operand `typeMismatch` with Q-27.)*

**count / .count.** Both paths supply exactly one fixed `collection` argument.
Only after fixed binding, the builtin collection view opens one outer sequence
or exact-list boundary; sibling groups remain items. `count(V)` and `V.count`
therefore agree. `count(V.spread)` has ordinary spread-call meaning instead: it is
valid only when the spread supplies exactly one argument, and otherwise is an
ordinary arity error for `count(collection)`.

**Cache.** `A` vs `A()` changes only the per-run zero-arg property cache
usage; the cached raw count is re-counted at every observable boundary, so
caching cannot change observable counts or structure (validated).

## 2. Receiver/boundary matrix

Neutral encoding: `S[...]` = sequence value (raw structure), `n` = emitted
count at the observed boundary, `E:x` = typed error. Full per-cell data for
all 2,821 surface cases is in the machine-readable report
(`SemanticExplorerReport.json`, written next to the test assembly on every
run). `lean/SemanticExplorerCases.lean` pins the 2,805 surface cases that
elaborate, and the C# report also covers the 16 parse errors. The matrix
below is the required-values digest; Lean/C# agreement is per the generated
artifact (see §5).

Written value V (canonical raw after capture / survives?):

| V (source) | raw structure | `(1)`-style distinction survives? |
|---|---|---|
| `()` | `S[]` | — |
| `1` | `1` | — |
| `(1)` | `1` | no (transparent grouping, documented) |
| `(1, 2)` | `S[1, 2]` | yes |
| `((), ())` | `S[S[], S[]]` | yes |
| `((), 1)` | `S[S[], 1]` | yes |
| `((1, 2), 3)` | `S[S[1, 2], 3]` | yes |
| `((1, 2), (3, 4))` | `S[S[1, 2], S[3, 4]]` | yes |
| `(())` | `S[]` | no (canonicalizes, documented) |
| `((1))` | `1` | no |
| `(((1, 2)))` | `S[1, 2]` | no (one argument at call sites; since September 2026 the parser erases the redundant groups outright — parentheses group syntax — so this IS `(1, 2)` at every consumer, patterned callees included) |

Receiver rows (columns: input `V`; supplied arity seen internally; output raw;
observable count at root; notes):

| Receiver / operation | internal supplied arity | output raw | n | notes |
|---|---|---|---|---|
| root output `V` | 1 slot | canonical V | 1 | non-spread slot ≥ 1 row, incl. `()` |
| root `V.spread` | `items(V)` | canonical V | `items(V).count` | `().spread` -> 0 rows, display `""` |
| root `(), 99` | 2 slots | `S[S[], 99]` | 2 | `()` stays a visible row |
| capture `x = V` | 1 | canonical V | 1 | identical for `x`, `x()`, `A.X`, `A.X()` |
| fixed param `F(V)` | 1 arg | V | 1 | call never opens a grouped arg |
| fixed `F(V.spread)` | `items(V)` args | item / `E:arity` | 1 | succeeds iff exactly 1 item |
| variadic `F(V)` / `F(V.spread)` | 1 arg / items | `L[V]` / `L[items(V).spread]` | 1 | the variadic parameter COLLECTS an exact list; grouped and spread calls always differ (July 2026 supersession of the old single-variadic coincidence) |
| mixed `F(h, t...)(V.spread)` | items | front/back split; the variadic parameter collects the middle as `L[...]` | 1 | a 1-item collected segment stays `[item]` (no collapse; July 2026 supersession of the old capture law) |
| deconstruction `x, y = V` | `items(V)` | element-wise match | 1 | `= V` ≡ `= V.spread` (unpacking receiver) |
| explicit seq `(V, 99)` | 2 slots | `S[V, 99]` | 1 | `()` survives as item; nesting intact |
| spread in seq `(V.spread, 99)` | items+1 | shallow combine | 1 | `(().spread, 99)` = `99` (singleton collapse) |
| `count(V)` / `V.count` | 1 fixed collection arg | `items(V).count` | 1 | collection view opens one bound sequence/list boundary |
| `count(V.spread)` | `items(V).count` ordinary args | count or `E:arity` | 1 / — | succeeds only when spread supplies exactly one argument |
| `x[0]` (item = pair) | — | the stored pair, one value | 1 | selection is a value boundary (Sept 2026; was a `max(1, k)` supply at root) |
| `x[0]` (item = `()`) | — | `S[]` | 1 | value count 0, root bump to 1 row |
| `x[9]` / `x[-1]` | — | `E:index` | — | a selector is an ordinary expression slot: `-1` names no position (October 2026; the colon form rejected `x:-1` at parse) |
| `==` / `!=` | 2 values | `true`/`false` | 1 | structural, reflexive, path-independent |
| re-entry `I(x)`, `P = R` | 1 | unchanged | 1 | validated across double re-entry |
| `take/skip/filter/distinct/order/map` | items | exact list of survivors/results | 1 | zero -> `[]`; one -> `[item]`; never singleton-erased |
| `range` | — | exact integer list | 1 | inclusive ascending/descending span |
| `atoms` | — | exact list of collected atoms | 1 | recursive flattener through sequence AND list boundaries; Booleans and strings contribute no atoms, and no atom view is a truth view |

## 3. Answers to the architectural questions

1. **Should collection-producing builtins return a captured sequence-value
   boundary?** No. They return one exact immutable list value. Empty and
   singleton list boundaries remain visible (`[]`, `[item]`); canonical
   sequence capture remains reserved for arity storage and combination.
2. **Should lexical zero-arg access and structural dot access re-count
   identically?** They already do (validated: `capture`/`captureCall`/
   `dotAccess`/`dotAccessCall` agree on every corpus value).
3. **Which operations may preserve an internal item supply?** Exactly the
   documented non-boundaries (§1). *(July 2026: also `:` projection between
   evaluation and the next boundary — removed September 2026, when selection
   became a value boundary.)* No others were found in the sweep.
4. **Which must expose a captured value?** Every property/call/builtin result,
   argument slot, sequence-literal item, and stored binding.
5. **Where is capture/normalization applied?** Deep `normalize` at written
   sequence construction and ordinary value capture (inputs canonical); shallow
   combine at output slots. Collecting binding and collection-producing builtins
   instead construct exact lists and never renormalize item internals.
6. **Where may a value be re-spread?** Any expression-list context (root/body
   slots, call args, sequence literals, builtin supplies) — exactly one layer.
7. **Can any operation construct a literal-unwritable value?** No. 0 orphan
   singleton nodes across all generated cases (enforced as `UnexpectedWrapper`).
8. **Is every displayed value reconstructable?** Yes for numeric/sequence
   values including all counts (enforced as `DisplayNotReconstructable`),
   with two documented exceptions: string display drops quotes (explicit
   non-goal), and a zero-item output displays as no text, which is not a
   parseable program (`().spread` at root).
9. **Can two values display identically but behave differently?** No collision
   found across the corpus (enforced as `DisplayCollision`).
10. **Can one raw value observe differently by construction path?** No.
    Equality/count/indexing agree across literal, capture, call-return,
    builtin-return, deconstruction, and cache/no-cache paths (validated).
11. **Can a collection builtin erase a one-survivor boundary?** No. The exact
    result is `[survivor]`, so `count(take(V, 1))` is 1 whenever `V` supplies an
    item, including when that item is a sequence value or `()`. Explicit
    `take(V, 1).spread` re-spreads the list and supplies the survivor itself.
12. **Can a non-spread `()` disappear from an item position?** Not from any
    parser-reachable position (root rows, property bodies, sequence literals,
    argument slots, builtin supplies all preserve it — validated as
    `DroppedVisibleEmpty`). The one code path that *would* drop it —
    `Expr.SequenceConstruct` evaluation (`EvalSequenceConstructCounted`,
    which skips `valueCount = 0` leaves) — is not produced by the C# parser
    for any surface syntax; it exists as an evaluator-internal reshaping node
    (strict-variadic suffix splitting) and in Lean-side test constructions.
    See §6 (residual risks).
13. **Can singleton erasure flatten meaningful nested structure?** No. Deep
    sequence-normalize sites receive canonical inputs; arity combine sites are
    shallow; exact list materialization applies no singleton erasure.
    Validated by `UnexpectedFlattening` on nested values incl. `((), (1, 2))`,
    `(((), 1), 2)`, and exact nested list elements.
14. **Are root output, property access, function return, builtin return one
    rule?** One rule + the *documented* exceptions of §1. *(July 2026 note,
    superseded: `:` projection emitted a supply that root rows displayed
    opened while every other receiver re-materialized it — "selection
    projects content" meeting "root output is not a value boundary". Since
    September 2026 selection is a value boundary, so this interaction no
    longer exists.)*

## 4. Findings classification

**Confirmed bug (found by the differential corpus, fixed):** Lean's plain
`evalAlgOutputCore` kept a non-empty spread output slot as **one un-expanded
slot**, while Lean's own counted core (`evalAlgOutputCountedCore`) and the C#
evaluator splice the spread items. Observable divergence on the surface
program `(A.spread, 99)` with a multi-item `A` — Lean produced `((1, 2), 99)`
where C# and the tutorial (`(Values.spread, 8)` = `(1, 2, 3, 8)`) produce
`(1, 2, 99)` — through every plain-evaluation path: value-position sequence
literals, binary-operand evaluation (so `(P.spread, 99) == (1, 2, 99)` was `0` in
Lean), spread operands of written blocks, the `eval .param` thunk fallback,
and Lean's own `runResult` root. Lean was also internally inconsistent: its
plain and counted evaluators disagreed on the same AST. 11 of the 905 initial
differential cases failed (`spreadInSeq` x every multi-item value); all other
894 cells agreed. Fix: `evalAlgOutputCore` is now the value projection of
`evalAlgOutputCountedCore`, exactly mirroring C#'s `EvalAlgOutputCore`
(`Evaluator.cs:4715`). Loop-step state, which legitimately keeps spread
boundaries structured, was never on this path (it uses `evalAlgOutputSlots`
with its explicit preserve flag).

One pre-existing CoreTests guard had pinned the divergent grouped behavior
(`sequenceValueVariadicLoopStepPreservesSequenceValueHistorySlot`), citing a
C# regression name that does not exist; the actual C# regression
(`Eval_LoopStep_SequenceValueCommaHistorySlotUsesExplicitSpreadAcrossRepeat`)
asserts the flat result. The guard was corrected to the C#-verified flat
behavior and renamed `sequenceValueVariadicLoopStepSpreadGrowsHistoryFlat`;
four new CoreTests guards pin the splicing rule at the value-position,
root-row, written-`()`-slot, and equality-operand layers.

(The corpus also reproduces the historical bug classes as regression pins:
#133 one-survivor wrappers, #132 property-call boundary, #128 `()`
visibility, orphan construction, empty-item preservation in builtin
supplies.)

**Likely design inconsistencies:** none that survive contact with the
documented rules. Candidates examined and resolved as rule-consistent:

- `count(take(V, 1)) != 1` (see §3.11) — consequence of two documented rules.
- *(July 2026, superseded)* `x:0` emitting several root rows while `G(x:0)`
  passed one argument — the former projection/supply semantics vs the
  written-slot argument rule. Since September 2026 `x:0` is one root row too.
- `x:0` on a `()` item shows one `()` row (value count 0, root bump) —
  same rule that keeps a non-spread `()` visible.

**Intentional behavior (documented):** singleton-paren transparency;
call-vs-deconstruction opening asymmetry; string display non-roundtrip.
*(October 2026, Q-25: the former strict single-value map/reduce callback result
contract is superseded — a callback returns its ordinary call result.)*

*(Superseded, September 2026 — SYN-01: `()` operator transparency for
non-equality binary operators and unary `-`/`not` was removed. `()` carries no numeric scalar
value, so it is now rejected by ordinary operand validation like any other
non-scalar operand; empty-supply neutrality in the arity algebra is
unchanged.)*

*(Superseded, July 2026 collecting-binding change: the single-variadic coincidence
`F(V)` ≡ `F(V.spread)` and its theorem `agree_on_lone_seq_iff_lone_rest` are
GONE — collecting bindings collect exact immutable lists, so `F(V)` and `F(V.spread)`
always differ, and the receiver contrast is now proven by
`receivers_never_agree_on_lone_seq` / `lone_collecting_disagrees_on_lone_list` in
`CoreArityAlgebraProofs.lean` plus the collect bridge laws in
`KatLangArityLaws.lean`. Refined again in September 2026 by the collector
supply-boundary law: for a stored SEQUENCE `V` the lone collecting call `F(V)`
opens the written value one level and coincides with `F(V*)` once more
(`variadic_collect_written_seq_eq_spread`, `receivers_agree_on_lone_seq_lone_collecting`),
while lists stay exact (`variadic_collect_distinguishes_spread_list`,
`receivers_never_same_on_lone_list`) — see `AGENTS.md` and
`docs/design/language-rules/sequences-lists-and-calls.md` § Collecting parameters. The correction pass additionally routed flat
callbacks with a top-level variadic parameter through the shared prefix/collecting/suffix binder,
so `[7].map(Collect)` collects `items = [7]`. Superseded once more in September 2026 by
VALUES STAY VALUES: a collector never opens an argument, so `F(V)` collects `[V]` for a
sequence and a list alike and never coincides with `F(V*)`
(`variadic_collect_distinguishes_spread_seq` / `_list`,
`receivers_never_same_on_lone_structure`), and every callback element is one ordinary
argument bound exactly as the direct call — the flat-callback row convention is gone.)*

**Unresolved design choices (pre-existing, unchanged):** zero-item root output
displaying as empty text (not reconstructable as a program).

*(Resolved, September 2026 — S3: sequence-value callback deconstruction on
scalar elements, formerly listed here as still strict and deferred per
BINDING-ARCHITECTURE.md Phase 26, now follows the ordinary call. The counted
callback binder's nested-pattern scalar fallback was singleton-only, so
`map([7], P)` with `P((x, *rest))` was a bare `badArity` while `P(7)` bound
`x = 7, rest = []`; both binders now open a pattern's value through the ONE
rule `Result.sequenceValuePatternItems` / `SequenceValuePatternItems`, so a
callback binds each supplied value exactly as the ordinary call supplying that
value does. The `patternHead` / `patternHeadMap` / `patternPair` /
`patternPairMap` templates below pin each spelling per value, and a C# test
relates the direct and callback spellings.)*

*(Superseded by the September 2026 structural-pattern decision: ordinary and
callback binders still agree, but `(…)` now opens sequence values only and
`[…]` list values only. A scalar or the other structural kind is a type
mismatch; there is no scalar fallback. The current openers are
`Result.sequencePatternItems?` / `listPatternItems?` in Lean and
`SequencePatternItems` / `ListPatternItems` in C#. The templates and their
list-pattern counterparts now pin this kind-specific law.)*

## 5. Lean/C# differential results

The generated artifact pins every Lean-representable corpus case
(**2,805 surface cases** as of this update — the surface corpus minus its 16
parse-level cases such as `(3,)`, `A.spread == A.spread`, `1 ; 2`, `open count, Lib`, `open Lib.S` through a private `S`, a written `X` that `open L1, L2` provides twice, the rejected double-quoted strings of STR-03, the two reads that can never pass where they are written (Option B, December 2026) and the read of a member declared only inside clause branches (owner decision of 2026-12-11), which
are C#-only typed outcomes since Lean has no surface parser — plus **19**
direct internal-node cases; see §5.1 for the full accounting). Encoding
notes:

- Parenthesized lists are emitted as capture bundles (`.capture [...]`),
  mirroring the C# parser. They are **not** emitted as `.sequenceConstruct`
  chains: `sequenceConstruct` is an internal/test form on both sides (its
  evaluation drops `()` leaves, and the C# parser never produces it for
  written parentheses). Note for Lean test authors: the two encodings are
  interchangeable except for a non-spread leaf whose value is `()`, which the
  join drops and a capture keeps; a spread leaf contributes exactly what the same
  spread row contributes to a capture, a spread-produced `()` item included
  (since the October 2026 spread-leaf fix, §7).
- Assignment deconstruction is emitted in its parser-elaborated form (shared
  RHS property + `unpacking` receiver helper).
- The root emitted count is observed through a generated `runCountedM`
  (same wiring as `runResultM`, keeping `evalAlgOutputCounted`'s count),
  matching C# `Evaluator.RunCounted`.
- The artifact's `obs` additionally cross-checks Lean's plain (`runResult`)
  and counted evaluators on every case; any disagreement between Lean's own
  two paths surfaces as an `internalMismatch` observation and fails the
  guard. This is the check that would have caught the §4 bug directly.
- `SemanticExplorerHarness.Observe` applies the SAME cross-check on the C#
  side (`Evaluator.Run` against `Evaluator.RunCounted`, throwing on any
  value/error-category disagreement), so both implementations' plain and
  counted evaluators are compared on every surface case. Before the August
  2026 coverage census the C# surface path observed only `RunCounted`, so a
  plain-evaluator regression could not fail any generated guard;
  `ObserveAst` already cross-checked the internal-node cases.

First run: 11 of the 905 initially generated surface cases failed
(`spreadInSeq` on every multi-item value), identifying the §4 divergence.
(Earlier prose reported 906/912-style figures; those counted a header comment
that mentions `#guard` — the generated footer totals are authoritative.)
After the one-definition Lean fix and adding divergence-class specials:
**`lake build SemanticExplorerCases` passes — all differential cases agree**
(values x receivers, spread, deconstruction, indexing, equality,
`()` operand handling, collection builtins, re-entry, error categories),
including the plain/counted internal consistency check on every case.

### 5.1 Corpus and guard accounting

Counts below are as of this audit. Every total is computed by the tooling —
the JSON report's `partition` object, the generated artifact's footer, and
the test runner — never maintained by hand; the partition identity
(surface = Lean-representable + parse-level, exclusions exactly the
parse-level set) is enforced by
`CorpusPartition_LeanExclusionsAreExactlyTheParseLevelCases`.

| Suite / artifact | Exact count | Included | Excluded | Source of truth |
|---|---:|---|---|---|
| Surface corpus (= C# semantic report surface section) | 2,821 | 2,210 template cases (65 receiver templates x 34 values) + 611 specials; outcomes 2,218 ok / 587 err / 16 parse-error | internal-node cases; anchor pins | `SemanticExplorerCorpus.AllCases()`; report `partition.surfaceCases` |
| Lean-representable surface differential | 2,805 | the 2,821 above minus the 16 parse-level cases (sixteen deliberate parse-error specials — the 34 `indexNeg__*` cases became Lean-representable with variadic postfix selection, October 2026, since `x[-1]` is an ordinary selector slot evaluating to `BadIndex` where `x:-1` was a parse error — the builtin open target `open count, Lib` among them since the final audit of September 2026, the private dotted open step `open Lib.S` since the name-resolution audit #8, the three written open ambiguities since Q-29 A-U, October 2026, the two rejected double-quoted strings `doubleQuotedStringRejected` / `doubleQuotedInterpolationRejected` since STR-03, November 2026, the two never-passing reads `openLocalOnlyCapturedParamsOutsideOwner` / `huntA7Anchor1H09ContainerReadAtRoot` since the owner decision of December 9 2026, Option B, and the branch-only read `huntA7Dot1D04BranchMember` since the owner decision of December 11 2026, question 1 (a)) | parse-level cases (Lean has no surface parser) | report `partition.leanRepresentable`; artifact header/footer |
| Internal `SequenceConstruct` corpus | 19 | direct-AST `internal__sc_*` cases (four lone-item spread-leaf cases and one output-less spread leaf added by the spread-leaf fix, October 2026) | everything source-driven | `SemanticExplorerCorpus.InternalNodeCases()`; report `partition.internalNodeCases` |
| Generated Lean case guards | 2,824 | 2,805 surface + 19 internal-node (one `#guard` per case), plus two partition-count guards | nothing (header states the split) | `SemanticExplorerCases.lean` header/footer |
| C# semantic report internal-node section | 19 | id, relation, internal + surface observations per case | — | report `internalNodeCases` |
| Parser/elaboration reachability sweep | 2,821 attempted, 2,805 scanned | every corpus source that parses (post-`FrontEndPipeline` ASTs) | the 16 deliberate parse-error cases (skipped) | `EntireSemanticExplorerCorpus_ParsesWithoutSequenceConstruct` |
| Containment test invocations | 68 | parser theories, corpus sweep, AST-family pins, visitor-preservation facts, direct-node pins (13 rows) and their async-twin theory (13), the spread-leaf written-form agreement theory (6), difference facts, the two lone-builtin-argument facts, and the call-function `NotAnAlgorithm` payload pin (recounted October 2026: 44 at `a366f888`, where the row still said 42 because string interpolation had added two surface forms without updating it; the spread-leaf fix adds 24) | explorer/anchor tests (counted separately) | `dotnet test ./dotnet/KatLang.slnx --filter FullyQualifiedName~SequenceConstructContainmentTests` |
| Explorer-related test invocations | 44 | 37 explorer/anchor pins + four artifact freshness/comparability/partition/accounting facts + three cross-harness/containment/formatting guards matched by the filter | — | `dotnet test ./dotnet/KatLang.slnx --filter FullyQualifiedName~SemanticExplorer` |
| Full .NET solution | 6,338 (6,330 main-suite + 8 formatting public-API invocations, as of this audit; the suite grows — the live run is authoritative) | everything incl. all of the above | — | `dotnet test .\dotnet\KatLang.slnx -p:UseSharedCompilation=false` |

Historical accounting note: the original audit's **931 vs 912** and
**925 vs 924** discrepancies came from counting a header comment that mentioned
`#guard`. The corpus has since expanded (the three stacked `value**` templates
`spreadRootStacked` / `collectingStacked` / `captureStacked` added by the
arity-differential campaign, July 2026; then the four direct no-output-block
spread specials and the call-function internal-node case added by the Track 4
output-composition fixes, August 2026 — the previously uncovered direct
`.block` spread-operand arm; then the 39 specials added by the Track 9
coverage census, August 2026 — 37 for `min`/`max`/`first`/`last`/`orderDesc`/
`while`/`contains`, the six builtins that had Lean guards and C# tests but no
SHARED differential case, plus two `dotAccessPublicMember` specials covering
the public spelling of structural dot access; then the 19 `open`/visibility
specials added by the Track 10 name-resolution audit, August 2026 — the family
covering public/private/local-only exposure through `open`, provider ambiguity,
open-target dedup, inline blocks, dotted paths, ownership-first shadowing,
nested-scope leakage, builtin collision, and structural dot access to a private
member, none of which had ANY case in either generated artifact before); the
generated header, partition guards, JSON report, and table above now agree on
2,641 surface cases, 45 parse-level exclusions, 2,596 Lean-representable
surface cases, and 14 internal-node cases (since variadic postfix selection,
October 2026: 11 parse-level exclusions and 2,630 Lean-representable cases, the
34 `indexNeg__*` cases now evaluating `x[-1]` to `BadIndex` on both sides; 19 internal-node cases since the
spread-leaf fix of October 2026: four lone-item spread leaves and one output-less spread leaf). String interpolation (STR-02,
October 2026) added three receiver templates — `interpolation` (a hole written
directly), `interpolationViaProp` (a property read in two holes) and
`interpolationViaParam` (a parameter read in a hole), 102 cases that pin every
corpus value's structural text on both sides (Lean `Result.canonicalText`) — and
seven `interpolation*` specials (nesting, inference order, lifting, the first
failing hole, a hole without output, unquoted nested strings, a hole-free
double-quoted literal), and changed no existing observation; display-collision
checking skips string results exactly as the display round trip always has
(a string displays without quotes by design). **STR-03 notice (decided 2026-11-11):
string interpolation and double-quoted strings were removed from the language.**
The three `interpolation*` templates (102 cases) and the seven `interpolation*`
specials left the corpus with the feature, and two parse-level specials
(`doubleQuotedStringRejected`, `doubleQuotedInterpolationRejected`) pin the
rejected-quote rule, C#-only because Lean has no surface lexer; the table above
then stated the resulting counts (2,564 surface cases, 13 parse-level exclusions,
2,551 Lean-representable cases), and no surviving observation changed. Earlier
paragraphs of this document that mention interpolation describe the removed
feature and are kept as history. The October 2026 loop cardinality law
(Q-24 + Q-26) added twelve loop specials (`loopResult*`, `loopZeroSlotResult`,
`repeatedNameStep*`, `structuralStep*`, `historyStepSpreadRowEqualsDirectCall`,
`nestedLoopStepRow*`, `callbackBodyLoopIsOneValue`) and changed one existing
observation, `whileTwoSlotState` (`n=2` to `n=1`: a completed loop is one value). Q-23 (October 2026: a loop step is an ordinary callable invoked over the current state supply) added seventeen `loopStep*` specials — clause families, builtins, aliases, a forwarded family, a value step and zero iterations — and changed no existing observation. The September 2026 "zero-argument
value demand follows actual call arity" change extended the surface corpus with seven specials pinning that a collecting-only callable is a
zero-argument value while a required fixed parameter beside a collector is not. The September 2026 Boolean review added eight scalar/nested Boolean value forms crossed with all receiver templates, and the September 2026 "dot-call passes a value" correction added the three dotted-collecting templates `dotCollectingViaProp` / `literalDotCollecting` / `fluentSpreadCollecting` (57 templates in all), which differentially pin `x.F == F(x)`, `(v).F == F((v))`, and `x*.F == F(x*)` for every corpus value. The September 2026 S3 correction (callback binding uses the ordinary call's nested-pattern rules) added the four templates `patternHead` / `patternHeadMap` / `patternPair` / `patternPairMap` (61 templates in all): each spelling is pinned against Lean for every corpus value — a nested head-plus-collector pattern and a nested fixed pair, called directly and as a `map` callback — and `CallbackNestedPatternBindingTests.ExplorerTemplatePairs_MapEveryValueExactlyAsTheDirectCall` relates the two spellings value by value (`map([v], P)` maps `v` exactly as `P(v)` binds it). The September 2026 explicit-value-opening decision (values stay values: a non-spread argument is one item at every collector, and a callback element is one ordinary argument, with no flat-callback row convention) re-pinned every collecting template's sequence cells as one collected item (`Coll((1, 2))` is `[(1, 2)]`), turned `mapPairSwapOk` into the structural-pattern form `Swap((a, b))`, and added three specials: `mapPairSwapFlatIsArity` (the flat two-parameter callback is the ordinary arity error), `callbackMixedCollectingRowPattern` (the structural row pattern beside `callbackMixedCollectingRow`, whose flat form is now an arity error), and `callbackCollectingElementIsOneArgument` (a collecting callback counts one argument per element, a sequence and a list alike). The September 2026 comparison-chain hostile audit added four specials — `chainLtThenEq` (`1 < 2 == 2`), `chainLtThenGt` (`1 < 2 > 1`), `chainNeThenLt` (`1 != 2 < 3`), and `chainFalseFirstThenEqFalse` (`2 < 1 == false`) — each of whose values differs from the left-associated reading `(a op b) op c`, so the derived Lean guards pin adjacent-pair chain semantics on the parsed chain itself. The final comparison-chain review (September 2026) added eight more — `chainGroupedNotOperand` (`(not true) == false`), `chainParenLeftUnderOrdering` (`(1 < 2) < 3`), `chainNegatedBasePower` (`(-2) ^ 2 < -3`), `chainNegatedPowerOperand` (`1 < -2 ^ 2`), `chainGroupedNegatedBasePowerOperand` (`1 < (-2) ^ 2`), `chainArithmeticTiers` (`1 + 1 < 2 * 2 == 2 ^ 2`), `chainMiddleOperandError` (`1 < 1 / 0 < true`), and `chainGroupedSelectionReceiver` (`(1 < 2 < 3):0 == true`) — so the precedence neighbours of the comparison tier, parentheses on either side of a link, an operand's own error between links, and a grouped chain as a postfix receiver are each pinned against Lean on the tree the parser actually builds. The Q-03 hostile review (September 28 2026) added one special, `collectorZeroArgumentCallableFailureIsItsOwn` (`Bad(*xs) = 1 / 0` collected by `Coll(Bad)`): a callable that accepts zero supplied arguments is a value at a collector, so its failed read surfaces its own division-by-zero error rather than the callable type mismatch. The Q-05 decision (September 29 2026: repeated names are constraints, not merges) added ten specials, `repeatedNameCallableThenValue`, `repeatedNameValueThenCallable`, `repeatedNameFailedThenValue`, `repeatedNameValueThenFailed`, `repeatedNameAcrossCollectorCallable`, `repeatedNameAcrossNestedGroupFailed`, `repeatedNameForwardedCallable`, `repeatedNameDotReceiverFailed`, `repeatedNameValuelessBeforeVerdict` and `repeatedNameAccompanyingChannel`: every occurrence of a repeated parameter name supplies its own value, so a callable-only or failed argument is its own failure in either position, across a collector, a nested group, forwarding and a dot receiver, and before any verdict of the level — never a binding that pairs one argument's value with another's callable — while a callable still accompanies an equal value its own argument supplied (`P(5, A)` with `A = 5` is `(5, 5)`). Since NEED-04's Option C (December 16 2026: the arguments of one repeated name are all the same callable or all equal values) each of the ten writes a definition beside a value and is refused as that mixture, a type error, before the definition or a later value is evaluated; `P(5, A)` is one of them. The decision that implicit forwarding is by binding name (September 29 2026, reversing the Q-72 refusal of the same day) added ten specials, `forwardByNameAlias`, `forwardByNameThreeOccurrences`, `forwardByNameNestedGroup`, `forwardByNameAcrossGroup`, `forwardByNameInsideOneGroup`, `forwardByNameBesideCollector`, `forwardByNameClosedList`, `forwardByNameAcrossCallees`, `forwardByNameFailedArgument` and `forwardByNameCallableArgument`: a callee that repeats a parameter name receives the caller's ONE binding at every occurrence (`Some = P` with `P(x, x)` is `Some(x) = P(x, x)`), at the top level, inside one group, across groups, beside a collector and under a closed list that binds the name, exactly as a name shared across callees does, while a failed or callable-only argument stays its own failure; the Lean programs are derived from those elaborations. The September 2026 structural-pattern model (structural pattern delimiters select the value kind they destructure: a sequence pattern `(…)` opens sequence values only, a list pattern `[…]` list values only, and no value is ever a one-item structure) re-pinned the four S3 pattern templates' list and scalar cells as kind mismatches (`err type`) and added their list-pattern twins `listPatternHead` / `listPatternHeadMap` / `listPatternPair` / `listPatternPairMap` (65 templates in all), so both structural kinds are pinned against Lean for every corpus value, directly and as a `map` callback. The alias and bare-forwarding rules (FWD-02, September 29–30 2026: a body whose one row is a bare callable that declares parameters is an exact alias when the body is open and bare forwarding when its parameter list is written — BY NAME from existing compatible bindings, never by position, never renamed, never added to the closed list, never reshaped from same-named leaves — and only a formula that USES a callable lifts by binding name) rewrote the ten `forwardByName*` specials as formulas (`Some = [P]:0` is `Some(x) = [P(x, x)]:0`; the bare `Some = P` is now an exact alias) and added eighteen: `aliasKeepsRepeatedSignature`, `aliasKeepsRepeatedConstraint`, `aliasKeepsListPattern`, `aliasKeepsListPatternRejection`, `aliasKeepsBinderlessSignature`, `aliasOfCollectorKeepsSignature`, `aliasChainKeepsSignature`, `bareForwardingSameName`, `bareForwardingIsNotPositional`, `bareForwardingIgnoresUnusedParameter`, `bareForwardingOfAZeroParameterTarget`, `bareForwardingSamePattern`, `bareForwardingRespreadsItsCollector`, `bareForwardingBranchForwardsItsBinder`, `bareForwardingReusesEnclosingBinding`, `bareForwardingRepeatedName`, `writtenCallInfersWrittenNames` and `writtenCallIgnoresCalleeBinderNames` (263 specials in all) — each pinned against Lean on the elaborated tree (the alias's inherited signature and rebuilt call, the forwarded bindings, the written call's inferred parameters); the rejected forms are front-end diagnostics, pinned by the spec corpus's `bare-forwarding-never-*` cases. The unified formula-lifting law (September 30 2026: a reference in a VALUE position lifts whatever callable it resolves to — builtins, Math members and host operations, opened and dotted members, clause families named by their clauses — with the role decided by the immediate consumer, recursively and blind to laziness) moved the sixteen F9 value-demand specials under a closed list (`Probe(u) = ...`), because those value positions now lift in an inferring root, and added thirteen `formulaLifting*` specials (276 specials in all) pinning the lifting of an `if` branch, a builtin value slot, a builtin's and a loop's own signatures, a dotted and an opened member, a clause family, a capture element, the `.string` receiver and an expression nested in a user argument, the root program that then needs the lifted parameter, and the callbacks and whole user arguments that keep the callable. Callable aliases as binding indirection (October 1 2026: a lone row naming ANY callable that declares parameterized structure — every builtin, every clause family, Math members, host operations, members reached by any route — is `Algorithm.alias`, a binding of its own whose callable IS the target, resolved in the alias's own scope; nothing is synthesized) re-derived the `alias*` specials' Lean programs as `.alias` nodes (same observations) and added thirteen specials (289 specials in all): `aliasOfBuiltinCount`, `aliasOfIfIsLazy`, `aliasOfMapDemandsNoCallback`, `aliasOfRepeatKeepsMinimumArity`, `aliasChainOfBuiltin`, `aliasOfFamilyDispatches`, `aliasOfFamilyNoMatchingBranch`, `aliasOfUnnameableFamily`, `aliasRolesAreTargetRoles`, `aliasCallableIdentityIsTarget`, `aliasPassedAsCallableNavigatesTarget`, `bareForwardingThroughAlias` and `formulaLiftingThroughAlias` — each pinned against Lean, whose evaluator resolves every `.alias` in its own scope. Open provider identity and static open ambiguity (Q-19 D-I and Q-29 A-U, decided October 6 2026: an `open` list counts the providers its targets resolve to by declaration identity, never by spelling, and a WRITTEN name two different providers supply at one open level is the front end's `AmbiguousOpen` at that name) turned `openTwoProvidersAmbiguous`, `openDuplicateInlineBlocksAmbiguous` and `openLocalOnlyMemberIsASecondProvider` into parse-level cases and added four specials (322 specials in all): `openTwoProvidersAmbiguousAtRuntime`, `openDuplicateInlineBlocksAmbiguousAtRuntime` and `openLocalOnlyMemberIsASecondProviderAtRuntime` — the same providers reached by a dot fallback the receiver decides, which stays the evaluators' run-time ambiguity — and `openTwoSpellingsOneProvider` (`open Sub, Lib.Sub` inside `Lib` is one provider). META-S3-3 (October 2026: `while(meta step)` / `repeat(meta step, count)`) migrated every loop source to the new spelling, changed the two value-step specials (`loopStepValueRejected`, `loopStepZeroIterationsNeverProject`: a value now reaches the step slot through a parameter, since a value written as the META argument is refused by META capture) and added eight `loopMeta*` specials (plain/dot spellings, zero state, spread-before-count, exact arity, the META refusal of a value and of a property read, the qualified-callee refusal and its named-alias workaround) — 337 specials in all. X-29 / Q-36 (decided October 24 2026: only a spread operand's OWN missing output is `spreadMissingOutput`; a missing output nested in its dependencies, arguments, rows or construction keeps its category) added nineteen `spread*` specials — the own controls `spreadOwnInvoked` and `spreadForwardedOwn`, the nested dependency, call, argument, row, capture, list, builtin-argument, clause-match, pattern-binding and `.string`-receiver operands, the supply and callback slots, the forwarded nested argument, direct and forwarded collector-element failures, an inner spread's own report and an ordinary failure kept unchanged — each pinned against Lean on the elaborated tree (359 specials in all). The C#/Lean differential bug hunt of 2026-11-20 added 257 `hunt*` specials (611 specials in all; 2,821 surface cases, 13 parse-level exclusions, 2,808 Lean-representable cases) and changed no existing observation: 126 are slices of its program generators (`huntGenLoops*` planned loops with step temporaries, `huntGenFusion*` filter-count fusion, `huntGenFaults*` the order of two faults, `huntGenInfer*` parameter inference, `huntGenEq*` equality of shared structure, `huntGenExpo*` and `huntGenExpo2*` exposure across calls at one and two nesting levels, `huntGenChaos*` front-end chaos) and 131 are hand-written (`huntA1*` to `huntA14*`: exposure, call-by-need, cache publication, loops, selection, spreads, the dot route and anchoring, aliases, META, front-end inference, forwarding and output spreading, comparisons, builtins, arithmetic and opens). The hunt ran before the inner-property lifetime rule (November 2026: every call of an owner and every loop round works out the owner's inner properties and aliases afresh, and a read from outside every call uses the run's own), so four of them are pinned at that rule's values, not at the hunt's: `huntA3Cache2C204ExportedOwner` (`O(), O, O.V` is `(1, 1, 2)`, formerly `(1, 1, 1)`), `huntA3Cache3C301tPropertyTwinExported` (the final `tick()` is 4, formerly 2), and `huntA3Cache3C303AliasCellLoop` and `huntA3Cache3C303tPropertyTwinLoop` (the final `tick()` is 4, formerly 2). The never-passing read (owner decision of December 9 2026, Option B: a read that can never pass its owner's access check where it is written is a program error, reported before the program runs) turned two `err localOnlyProperty` specials into parse-level cases, `openLocalOnlyCapturedParamsOutsideOwner` (`open Outer.Lib` written outside `Outer`, then `X`) and `huntA7Anchor1H09ContainerReadAtRoot` (`F.p.Q` written at the root), and changed no other observation (2,821 surface cases, 15 parse-level exclusions, 2,806 Lean-representable cases).

Corpus fidelity note (M11, August 2026): NO corpus Lean program is
hand-transcribed any more. `LeanAstEncoder` prints the Lean constructor form of
the source's real ELABORATED AST, and both differential corpora
(`SemanticExplorerCorpus` — templates, specials, and the internal-node cases —
and `LanguageSpecCorpus`) derive every Lean-representable case's program
through it at corpus-construction time, so a differential case provably runs
the SAME program on both sides. The former test-side re-implementations of
parser rules (the `ExplorerValue.LeanExpr` redundant-parenthesis
normalization and the `LDecon` deconstruction-elaboration templates) are
deleted; derivation surfaced and fixed the stored programs that had quietly
drifted from the real elaboration (hand-written one-row capture bodies for
multi-row `x = 3, 1, 2` sources, phantom `.capture` nodes for parser-unwrapped
redundant parentheses, simplified deconstruction shapes, and clause-family
property ordering) — none of which changed any pinned observation. The
encoder is fail-loud on anything it does not model, so it cannot silently
approximate a program the way the Track 9 defect below did; its encoding of
semantics-bearing metadata is pinned by manually reviewed goldens in
`LeanAstEncoderTests` and `OpenVisibilityCorpusFidelityTests` (the Track 10
`open`/visibility family, where exposure metadata — `publicProp` /
`privateProp` / `publicLocalProp .localCapturedAncestorParams` — IS the
semantics under test, and the front end additionally rewrites names that no
provider supplies into implicit parameters: the honest Lean encoding of
`open Lib` over a private `X` is `alg ["X"] [.resolve "Lib"] [] [.param "X"]`,
not the naive shape of the written source). Per-corpus ratchets
(`FidelityRatchet_EncoderDerivedCoverageCannotSilentlyShrink`,
`FidelityRatchet_LeanGuardedCoverageCannotSilentlyShrink`) pin the minimum
derived-case counts so coverage cannot silently regress.
Every explorer parse-level exclusion also carries a non-blank
`LeanExclusionReason`, and both corpora pin their excluded case IDs exactly;
changing the exclusion partition therefore requires a conspicuous reviewed
test update rather than only changing a count.

Corpus fidelity note (Track 9): the `dotAccess` / `dotAccessCall` templates
and the `multiPropDot` special write `A = { X = ... }`, which the C# parser
elaborates as a PRIVATE property, but their Lean encoding used
`publicProp "X"` — so 109 differential cases were comparing structurally
different programs. The encoding now uses `privateProp`, which both restores
fidelity and makes those cases pin the documented rule that structural dot
access sees private members (`open` filters to public members,
`Algorithm.lookupProp` does not). No pinned observation changed.

## 6. Recommended rule and residual risks

**Recommended coherent rule (already the implemented one — recommendation is
to keep it and enforce it):**

> Every property/call/builtin result, argument slot, sequence-literal item,
> and stored binding is a *value* boundary: one value, count `valueCount`.
> Item supplies exist only inside root/body output accumulation and loop
> state; only a written spread `value*` (or the documented opener:
> deconstruction RHS) may open one layer of a value into a surrounding
> supply — selection (`:`, `first`, `last`) chooses a value and never opens it. Collection builtins first bind one ordinary fixed `collection`
> value, then apply their separate post-binding one-level view.
> Sequence-centered arity construction erases exactly the unwritable
> boundaries (singleton wrap, redundant empty nesting) and nothing else;
> collection-producing builtins construct exact writable list boundaries.

*(July 2026 collecting-binding update: the original recommendation listed "raw
variadic storage" as a third item-supply site. That storage no longer exists —
collecting bindings collect ONE exact immutable list (`collectSegment`), a value
boundary like every other stored binding, and forwarding re-spreads it only
through a written named spread intrinsic.)*

The smallest implementation change needed to enforce it: **none** — the rule
holds today; the change delivered is the validator that keeps it holding.

**Residual risks tracked by the validator:**

1. `Expr.SequenceConstruct`'s `()`-dropping evaluation is intentional
   internal-join semantics, contained and guarded — see §7.
2. New builtins that return collections must use
   `MakeCollectionListResult` / `makeCollectionListResult`; adding one to the
   corpus is one template entry.
3. Numeric divergence (Lean `Int` vs C# `decimal`) is out of scope for the
   integer-only corpus; extending values to decimals would surface it
   deliberately.

## 7. `Expr.SequenceConstruct` containment (July 2026 follow-up)

**Role (provenance-audited).** `Expr.SequenceConstruct` / Lean
`Expr.sequenceConstruct` is an internal sequence-JOIN node retained for
semantic AST compatibility with the Lean model; surface spreading is the
named `spread` intrinsic (`Expr.SequenceSpread`) and never builds it. It is
**not** the AST representation of
written parenthesized sequence values — surviving groups parse to
`Expr.Capture` nodes (and `()` to `Expr.EmptySequence`).

**Provenance (origin vs rebuild).** Precise terminology matters here: an
*origin site* can introduce the node into an AST that did not already contain
it; a *rebuild site* reconstructs one only because its input already contains
it. The parser and all current production transformations have **zero origin
sites** for `Expr.SequenceConstruct`: the parser never constructs it
(directly, via desugaring, or in error recovery — and `Parser.Parse` runs the
full `FrontEndPipeline`, so the containment sweep scans post-elaboration
ASTs); no evaluator path creates one. *(October 13 2026 retirement note:
the historical `resultToExpr` conversion emitted captures, not blocks, and
had no evaluator caller after Model C; it is now deleted.)*
**Nine production visitor branches** (`ModuleLoader`,
`ParameterDetector` x4, `ImplicitArgumentResolver` x3,
`PropertyExposureResolver`) may **rebuild** an existing node while mapping
its children — preservation is pinned by
`ProductionVisitor_PreservesExternallyOriginatedNode` — but none can
introduce one. After this audit removed C#'s last production origin site
(the legacy reshape, below), the remaining origin mechanisms are
**intentional and external**: the public C# AST API
(`new Expr.SequenceConstruct(...)` + public `Evaluator.Run(Expr)`), Lean's
exported `sequenceConstruct` helper, and the test suites. The node is
therefore unreachable from valid KatLang surface syntax, but deliberately
reachable through public semantic-AST construction.

**Why its evaluation drops `()`.** The node has join semantics: an empty
contribution adds no items
(`evalSequenceConstructCounted` skips `valueCount = 0` leaves, splices each spread
leaf's items — exactly the items the spread expression supplies, one boundary per
written star, read back like a spread output row — and normalizes). This is intentional for the internal role, pinned by
CoreTests (`spreadEmptyJoinContributesNoItems`,
`internalSequenceConstruct*` guards), and exactly why the node must stay
surface-unreachable: written parentheses always keep a non-spread `()`
visible. Canonical counterexample: internal `sequenceConstruct((), 1)`
evaluates to `1`; written `((), 1)` is `S[S[], 1]`.

**Divergence found and fixed — compatibility note for semantic-AST
consumers (authoritative statement; other documents cross-reference this
paragraph).** C# previously applied an undocumented, C#-only strict-variadic
suffix reshape (`SplitStrictVariadicSuffixArgument` +
`ConstructSequenceExpr`) when a builtin call's argument algorithm was exactly
one `Expr.SequenceConstruct`. Current KatLang parsing never produced that
shape, so **no KatLang source program is affected** — the path was reachable
only through manually authored or externally supplied semantic ASTs built
with the public AST API. The reshape had no Lean counterpart, was exercised
by zero tests, and could produce results different from Lean; it was
inconsistent with the then-current boundary model, which treated a lone
grouped source as one collection value rather than structurally redistributing
written slots across the control-argument boundary. It was **removed** before
the fixed-collection migration. Under the current model, an externally
constructed `SequenceConstruct` used as the collection argument value-evaluates
once, binds as the one fixed `collection` value, and is opened only by the
post-binding collection view on both implementations. This is a
**compatibility-affecting bug fix for public semantic-AST consumers**, even
though it is not a surface-language change. Verified outcomes (pinned in
`SequenceConstructContainmentTests` and the `internal__sc_*` differential
cases):

| Current hand-built AST input | Current aligned result |
|---|---|
| `take(SC[1, (2, 5)], 2)` | `[1, (2, 5)]` on both; the nested pair stays one item |
| `take(SC[1, 2, 5], 2)` | `[1, 2]` on both |
| `take(SC[(), 1, 2], 2)` | `[1, 2]` on both; the internal join drops the `()` leaf |
| `sum(SC[1, 2])` | `3` on both |

**Spread-leaf double opening found and fixed (October 2026) — compatibility note for
semantic-AST consumers.** Since the June 2026 removal of the semicolon syntax (`ad757205`),
the join handed a whole spread LEAF `x*` to the spread-OPERAND helper (then
`evalSequenceSupplyOperandItems` / `EvalSequenceSupplyOperandItems`, now
`evalSequenceSpreadOperandItems` / `EvalSequenceSpreadOperandItems`; the async twin copied
the hand-off when async execution arrived in `12ea7457`, August 2026), whose generic arm
evaluated the spread expression — the capture of `x`'s items — and spread that captured
value again: a k-star leaf behaved like k+1 written layers. Values first diverged
when exact lists arrived (`d202b746`, July 2026), and only for a leaf supplying exactly ONE
structured item. Lean and C# (sync and async) agreed, so no differential test noticed; five
hand-written Lean CoreTests guards depended on it after the same June commit had changed
their initial states to one join-built value (four loop-step guards, restored to three
initial slots: the two repeat guards and the while guard with the step shapes of their C# twins
`EvaluatorLoopTests.Eval_VariadicLoopStep_*`, the dot-call take guard — which has no C# twin of
its own — reusing the repeat fixture) or kept a join-built step (the reduce
guard, restored to the written capture `(history*, item)` and its C# twin's nested result). The join now reads
a spread leaf exactly as a written capture reads a spread row (Lean `evalCounted` +
`countedTopLevelValues`, C# `EvalCounted` + `AddCountedTopLevelValues`): the operand is still
evaluated once, errors (including `SpreadMissingOutput`), spans and step charges are
unchanged, and only the join's own collection reservation sees the corrected item count. No
KatLang source program is affected (the node has no surface origin). Pinned in
`SequenceConstructContainmentTests` and the `internal__sc_spread_lone_*` /
`internal__sc_spread_stacked_lone` differential cases:

| Hand-built AST input | Before | After (= the written capture) |
|---|---|---|
| `SC[[[7]]*, 3]` | `(7, 3)` | `([7], 3)` |
| `SC[[()]*, 3]` | `3` | `((), 3)` — a spread-produced `()` item is kept; only a NON-spread `()` leaf drops |
| `SC[[(1, 2)]*, 3]` | `(1, 2, 3)` | `((1, 2), 3)` |
| `SC[[[[7]]]**, 3]` | `(7, 3)` | `([7], 3)` |
| `SC[(1, 2)*, 3]` | `(1, 2, 3)` | unchanged |
| `SC[{A = 1}*, 3]` | `SpreadMissingOutput` | unchanged (`internal__sc_spread_missing_output`) |

**Containment guarantees and their enforcing tests:**

| Guarantee | Enforced by |
|---|---|
| Surface syntax never parses or elaborates to the node (zero origin sites) | `SequenceConstructContainmentTests.SurfaceSequenceSyntax_NeverParsesToSequenceConstruct` + `EntireSemanticExplorerCorpus_ParsesWithoutSequenceConstruct` (all corpus programs attempted, the deliberate parse-error cases skipped; see §5.1) + pre-existing `ParserTests` absence assertions |
| Surface forms keep their intended AST family | `ParenthesizedSequenceSyntax_UsesExpectedNodes` |
| Production visitors rebuild, never drop or originate | `ProductionVisitor_PreservesExternallyOriginatedNode` |
| Node semantics pinned (incl. `()`-drop, spread splice) | `DirectSequenceConstruct_DropsEmptyLeavesAndSplicesSpreads`, `DirectSequenceConstruct_SpreadLeafSuppliesExactlyItsWrittenSpreadItems` and `DirectSequenceConstruct_AsyncTwinMatchesThePinnedObservation` (C#), `AsyncExpressionDispatchTests.SequenceConstruct_ChildEvaluationRoutesThroughTheAsyncSeam` (spread leaves read on the async seam), `internalSequenceConstruct*` guards and `RepeatedSpread` `joinSpreadLeaf*` guards (Lean CoreTests) |
| Fresh spread-leaf operand runs once | `SequenceConstructSpreadReviewTests.SpreadLeaf_FreshOperandRunsOnceAcrossRealSuspension` (explicit host calls, a deterministic suspension gate, and twice-written controls); CoreTests `RepeatedSpread.joinSpreadLeafEvaluatesItsOperandOnce` (fresh call binding contexts and twice-written controls). These kill replay within the join, which the ordinary spread-once pins do not cover. |
| Independent one-to-three-layer shapes, positioned missing output, and join reservation | `SequenceConstructSpreadReviewTests.SpreadLeaf_EachLayerHasAnIndependentShapeOracle`, `SpreadLeaf_OutputlessPropertyKeepsItsErrorAndOperandSpanAfterSuspension`, and `SpreadLeaf_ReservationCountsTheSuppliedItemsExactly` (sync/async value, count, work checkpoints and materialization counters). |
| Lean/C# agreement on the node | 19 `internal__sc_*` cases in the generated `SemanticExplorerCases.lean` (pinned to C#-observed results) |
| Lean plain/counted agreement | plain eval is the counted projection on both sides + the artifact's per-case internal cross-check |
| Accidental surface exposure detected at the observation level | `InternalNodeSurfaceHazard` findings in `SemanticExplorerTests` (internal vs surface-counterpart relations, visible in `SemanticExplorerReport.json` under `internalNodeCases`) + `DirectSequenceConstruct_IsIntentionallyDifferentFromWrittenParentheses` |
| Purpose documented at definition/eval sites | doc comments on `Ast.cs` `SequenceConstruct`, `EvalSequenceConstructCounted`, Lean `Expr.sequenceConstruct`, `evalSequenceConstructCounted` |

**Guidance for future syntax work:** do not reuse this node for written
sequence syntax; surviving parenthesized lists are captures. If a new internal join is
ever needed, prefer extending the explorer's internal-node corpus in the
same change.

## 8. Running the validator

- C# invariants + JSON report: `dotnet test .\dotnet\KatLang.slnx --filter SemanticExplorer`
  (also runs in the full suite; report at
  `dotnet/tests/KatLang.Tests/bin/<cfg>/net10.0/SemanticExplorerReport.json`).
- Lean differential: `lake build SemanticExplorerCases` (wired into
  `scripts/validate-all.ps1`).
- Regenerate after intentional semantics changes:
  `$env:KATLANG_REGENERATE_SEMANTIC_EXPLORER = "1"; dotnet test .\dotnet\KatLang.slnx --filter SemanticExplorerLeanArtifact`,
  review the artifact diff, then rebuild the Lean target.
