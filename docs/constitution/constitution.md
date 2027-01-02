# KatLang Semantic Constitution

**Status: draft for human review. This document is not authoritative in itself.**

It states KatLang's accepted language design in one place, as a set of numbered laws.

- The **[reading guide](reading-guide.md)** introduces fourteen principles and shows when to check a law's qualifications.
- The **[glossary](#glossary)** links working terms to their definitions.
- The **[law index](constitution-summary.md)** groups laws by family and links each identifier to its law.
- The **[review log](constitution-review-log.md)** records changes by date, including the [former opening notes](constitution-review-log.md#history-moved-2026-12-15).

## Authority

Where this document and another source differ, this order decides, strongest first:

1. `lean/KatLang.lean`, for every construct it models (FORMAL-01, FORMAL-02).
2. Accepted owner decisions as recorded in `AGENTS.md` and `docs/design/language-rules/`, which are binding and tracked. A later decision supersedes an earlier one.
3. `dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md` for change classification and decision records, and `docs/design/formal-correspondence-ledger.md` for the status of every proof claim.
4. This document.

Implementation behavior alone never settles intent, and neither does the oldest wording. Where intent cannot be established, a law carries an *Open* note that states the question. Use the identifier assigned in `open-questions.md` (`Q-n`) or `docs/design/formal-correspondence-ledger.md` (`FD-Fn`), where `n` is one or more decimal digits.

## How to read

- **Laws.** Each law has a stable identifier. A retired identifier stays as a one-line stub. Identifiers `NEED-nn` and `CR-n` are the laws formerly held in annexes.
- **Layout.** In each active law the heading is followed by an optional scope note and then an optional *Open* note, each in its own paragraph. The rule follows them. **Qualifications**, **Examples** and **Related laws** follow in that order where needed. Short examples can stay beside the clauses they illustrate. *Evidence* pointers identify supporting records.
- **Obligations.** Bullets, ordered steps, numbered or lettered clauses and tables can all state binding rules. **Qualifications** set out exceptions, boundaries and scope limits and are equally binding. A condition on a single step, row or branch stays with it. Examples illustrate the law. If an example appears to conflict with the rule or a qualification, the rule or qualification governs.
- **Markers.** Scope and *Open* status are independent. A law can carry either note, both or neither. A law with neither is Current.
  - **Scope.** *C#-only by design* means only C# performs the work named in the note, whether the whole law or a specified part. A [front-end decision](#law-formal-02) can still have a Lean specification on stated inputs. See [C# extensions](#law-formal-03) and the [Decimal128 tier](#law-formal-04) for the limits of the model. Neither the marker nor its absence says what has been [proved](#law-formal-07).
  - **Open.** Only the question named in the *Open* note is unsettled. The stated current behavior still applies. For a registered question, write one plain identifier, a spaced em dash and the question, as in `*Open: Q-54 — whether …*` or `*Open: FD-F2 — which …*`. For an unnumbered question, write `*Open: whether …*`.
  - Only the identifier in that leading position gives the law its question. An identifier mentioned anywhere else (in prose, a link, a citation, parentheses or code) confers no status.
  - The index repeats a law's notes as suffixes after its exact Markdown title, in the same order.

    | Law notes in order | Index suffixes |
    | --- | --- |
    | Neither | None |
    | `*C#-only by design.*` | `*(C#-only)*` |
    | `*Open: whether …*` | `*(Open)*` |
    | `*C#-only by design.*` then `*Open: FD-F2 — …*` | `*(C#-only)* *(Open FD-F2)*` |

  - A note that names a C#-only part keeps its wording in the law. The index shows `*(C#-only)*` or a short qualified form such as `*(C#-only: non-integral count rejection)*`.
- **Index.** When adding or retiring a law or changing its heading or either note, update the [law index](constitution-summary.md) in the same edit. Each law's anchor precedes its heading and uses `law-` followed by the identifier in lower case, as in `#law-val-11`. It stays the same when the title changes.
- **Examples.** A fenced program is followed by `⇒` and its outcome on the public engine: `S[…]` for a sequence or several root rows, `L[…]` for a list, `'text'` for a string, or an error kind. In running text, ` / ` separates the lines of a program. `trace(x)` and `tock()` are host operations configured for these examples: `trace` records and returns `x`, and `tock` counts. Random examples run with seed 42. Unless the text says otherwise, an example that loads a module runs with loading available (RUN-01): an asynchronous run, a host that admits the address and a downloader that returns the described text. Placeholders such as `u`, `r`, `'u'`, `'lib'`, `'…'` and `'…catalog.kat'` stand for such addresses.
- **Error kinds** are the public `KatLangErrorCode` names, unless a law names a Lean constructor.
- **Provenance.** Dated decision history is not repeated here. It is in `decision-lineages.md`, `issue-ledger.md` and `constitution-review-log.md`. The registry of open questions and past violations is `open-questions.md`.
- **Change notes.** Add dated change notes for the Constitution and its index to the [review log](constitution-review-log.md).
- **Changing a law.** Keep these updates in one patch.
  1. Edit the law that owns the meaning. Review dependent laws, qualifications, examples and cross-references. Refer briefly to the owner wherever it already gives the full rule.
  2. Keep the identifier and anchor through title changes. Give new laws unused identifiers. Retire a law in place with a one-line stub naming its successor where applicable. Never reuse an identifier. Update the law index as described under **Index**.
  3. Preserve the exact scope of C#-only clauses and unresolved questions (see **Markers**). Update each note and its index suffix independently. When a decision settles a question, remove the *Open* note and suffix and keep any applicable scope qualification. Reconcile the change with `open-questions.md`, the formal-correspondence ledger and the relevant decision records. Put dated explanations and evidence in the review log (see **Change notes**). Link current findings to tracked tests or Lean declarations.
  4. Follow [Authority](#authority). Check meaning against `lean/KatLang.lean` where modeled and the relevant tracked evidence elsewhere. Keep implementation details in `docs/design/language-rules/`, alignment decisions in `dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md` and proof status in `docs/design/formal-correspondence-ledger.md`.
- **Review.** The [automated checks](../testing-and-validation.md#subsystem-coverage-map) compare the laws with the index and check structure and links. Compare the patch with the pre-edit documents and the owning rule. Look for a law deleted from both files, a qualification narrowed without authority or a plausible but incorrect outcome. All three can escape the checks.

## Scope

This document covers language semantics. The areas below are deliberately outside it. Each names its residue: what remains of it here.

1. **Presentation.** Exact message text, arity payload numbers, context frames, argument blame, synthetic-frame transparency, receiver-aware diagnostics, suggestions and provenance notes, rendered names, bounded diagnostic lists, spans and coordinate spaces, the choice, order and number of diagnostics unless expressly specified, display text of rows and collections, the host decimal-places API, and output formatters. *Residue:* the error kind (RUN-07, FORMAL-06) and any diagnostic information expressly required by a law. Named front-end errors are subject to the bounded list ([RUN-04](#law-run-04)). See [COLL-05](#law-coll-05) for required numeric item diagnostics. RUN-06 governs display. The `.string` value (OP-14, DOT-08) and lowercase Boolean display (BOOL-01) remain in scope.
2. **Host policy and protection.** Limit values and their calibration, available host-stack headroom, parser budgets, structural preflight, the stack backstop, traversal of deep or shared values, source-processing limits, load-target admission and URL canonicalization, module count and splice charging, cancellation observation points, and the mechanism that makes limits terminal. *Residue:* deterministic limit verdicts and failure points across C# routes, subject to host-stack exhaustion ([RUN-01](#law-run-01), [RUN-03](#law-run-03)), and the source rules of MOD-07 and MOD-09.
3. **Mechanisms whose only law is transparency.** Planned loops and their eligibility gates, pipeline fusion, async twins and routing, operational counters, planning memos, cache-key representation, front-end sharing structures, binder duplication, lookup twins, and the front end's pass staging. *Residue:* RUN-01, RES-09, FORMAL-05.
4. **Host-built shapes outside the source-reachable core.** Single-row and empty captures, a capture callee, a zero-link comparison chain, surviving Grace, a single-clause family with a binder head, the zero-arity family arm, runtime duplicate rechecks, host exposure metadata that contradicts a property's reads, and the evaluator kinds `UnknownProperty` and `NotPublicProperty`. *Residue:* FORMAL-08. The truth view's clause for a redundant singleton sequence around a Boolean also belongs here: no public run of the Lean evaluator hands it such an operand ([BOOL-02](#law-bool-02)).
5. **API, packaging, CLI and process.** The public API layering and baseline, closed hierarchies, `RunResult` projections, host-level immutability, host-atom projections, host-operation API details, the downloader contract, CLI flags, release and CI workflows, validation levels and regeneration flags.
6. **Library surface details.** The complete inventory of builtin and Math signatures and parameter names, transcendental accuracy except for the exact logarithms in [OP-07](#law-op-07), the accuracy of delegated powers (OP-09), the quantum of arithmetic results beyond OP-05, `round`'s digit rules, NaN placement in `order`, range-bound canonicalization, which of several same-signed equal inputs `min`/`max` returns, the PRNG algorithm and cross-version stream stability. *Residue:* parameter names are observable in by-name forwarding and lifting ([FWD-02](#law-fwd-02), [PAR-07](#law-par-07)). `C(collection) = count` / `C([1, 2, 3])` gives `3` because `count` takes `collection` (COLL-01, COLL-02). The results in [OP-07](#law-op-07) bind every Decimal128 implementation. See also OP-05, OP-11, OP-13, COLL-09 and RAND-01 to RAND-03.
7. **Editor and tooling.** Hover, references, completion ranking, classification, module provenance collection, recovery binders, and the representation of scope-visibility views. *Residue:* RES-09.
8. **Recovery.** Delimiter ownership, reported-character stand-ins, clause-head confinement, recovery of semicolons and collectors, refused loads kept as written, withheld provisional diagnostics. *Residue:* SYN-14, RUN-04, MOD-11.
9. **Evidence artefacts.** `CoreArityAlgebra` definitions, Lean law names, tutorial result claims, spec-link and generator-prompt checks, harness encoding conventions, Lean's own message strings. *Residue:* FORMAL-01, FORMAL-06, FORMAL-07.

Superseded spellings and laws (`;` joins, `...`, `spread(x)`, receiver segments, numeric truth, the colon selector, the retired loop interface, double-quoted strings and string interpolation, the single `DisplayDecimals` setting) are history, kept in the lineages. Current law is stated positively in the rules.

*Resolved (Q-44, recorded 2026-12-01).* RES-01 states when a consistent rename preserves the calculation. It accounts for prelude and host-operation lookup, implicit arguments (PAR-07, FWD-02) and inferred parameter order (PAR-05). The spelling-specific roles of `load`, root `MinDecimalPlaces` and `MaxDecimalPlaces`, contextual `meta` and the dot intrinsics `.string`, `.Invoke`, `.Arguments` and `.Algorithm` remain outside the guarantee. Diagnostics and editor displays can show the new name (items 1 and 7).

## Law index

See the [complete law index](constitution-summary.md) for titles, markers and links to individual laws.

## Glossary

| A–D | E–P | R–W |
| --- | --- | --- |
| [activation](#call--calls-argument-binding-and-parameters) | [element count](#law-val-08) | [ready cell](#need--call-by-need-supplied-computations-demand-and-transport) |
| [actual call](#call--calls-argument-binding-and-parameters) | [emitted count](#law-formal-05) | [receiver of a supply](#sup--item-supply-slots-spread-and-capture) |
| [alias](#law-fwd-03) | [entry (property)](#law-prop-04) | [retained slice](#law-var-03) |
| [argument view](#ref--call-references-meta-invoke-arguments-algorithm) | [explicit call](#law-prop-06) | [row (written output)](#law-val-07) |
| [binding](#res--name-resolution-and-ownership) | [invocation](#need--call-by-need-supplied-computations-demand-and-transport) | [selective read](#law-need-07) |
| [C#-only scope](#how-to-read) | [invocation plan identity](#law-cr-3) | [slot (written)](#law-sup-01) |
| [call arity](#law-call-04) | [item (supplied)](#law-sup-01) | [spread](#law-sup-02) |
| [call reference](#ref--call-references-meta-invoke-arguments-algorithm) | [key (property entry)](#law-prop-07) | [state slot](#loop--repeat-and-while-stepping-an-explicit-multi-slot-state) |
| [callable identity](#law-alg-07) | [one-level view](#law-seq-03) | [structural forwarding carrier](#law-fwd-03) |
| [cell (need cell)](#need--call-by-need-supplied-computations-demand-and-transport) | [output arity](#law-val-08) | [supplied item count](#law-val-08) |
| [collecting binding](#law-var-01) | [output item](#law-val-07) | [supply](#sup--item-supply-slots-spread-and-capture) |
| [declaration](#res--name-resolution-and-ownership) | [owning evaluation](#law-prop-09) | [transparent reference](#law-fwd-03) |
| [declaration identity](#law-alg-07) | [owning invocation](#law-prop-08) | [transport](#need--call-by-need-supplied-computations-demand-and-transport) |
| [demand (VALUE)](#need--call-by-need-supplied-computations-demand-and-transport) | [prelude alias](#law-op-11) | [value](#law-val-06) |
| [displayed result row](#law-val-07) | [projection (CALLABLE)](#need--call-by-need-supplied-computations-demand-and-transport) · [property-style read](#prop--properties-declarations-demand-and-one-value-per-binding-per-owning-invocation) | [value boundary](#law-val-06) |
| [dot receiver](#dot--dot-syntax-member-access-the-string-intrinsic-and-extension-calls) | [publication](#law-prop-04) · [publication origin](#law-prop-06) | [whole read](#law-val-06) |

## VAL — Value model: kinds, canonical forms, value boundaries and counts

KatLang computes immutable [values](#law-val-06). See [ALG-02](#law-alg-02) for algorithms and [VAL-10](#law-val-10) for failures. A [value boundary](#law-val-06) delivers one value. An **accumulating receiver** gathers [output items](#law-val-07) in order, as in a body or a loop step. The [emitted count](#law-formal-05) is zero or one at a value boundary and can be larger for a spread or row accumulation.

<a id="law-val-01"></a>

### VAL-01 — Every value is exactly one of six kinds, and kinds never convert

- Every evaluated value is exactly one of six kinds: a number, a string, a Boolean, a sequence, a list, or an opaque run-scoped call reference (REF). A reference identifies an [invocation plan](#law-cr-3). It is never an algorithm. Its lazy argument view `R.Arguments` is a facet of the same kind: distinct from its reference, equal only to itself, never invocable.
- For the distinction between these kinds and [callable identity](#law-alg-07) see [ALG-02](#law-alg-02).
- No operation implicitly converts a value from one kind to another. An operator or value view that receives the wrong kind rejects it with an error. Equality between values of different kinds is `false`, never an error and never a conversion (CMP). `.string` (DOT-08) is an explicit rendering of a number: it builds a new string and converts nothing.
- Values are immutable: no language operation changes a value once it has been produced.

**Qualifications**
- Kind is decided by the value, not the written form: `(7)` and `7` are the same value (VAL-03), while `[7]` and `7` are different kinds.
- Numbers are `Int` in Lean and IEEE `Decimal128` in C#. NaN, ±∞, −0 and decimal quantum exist only in C# (OP, FORMAL-04).

**Examples**

```katlang
true == 1, [1] == 1, [] == (), '1' == 1, (1, 2) == [1, 2], false == 0
```
⇒ `S[false, false, false, false, false, false]`

`true + 1`, `1 + '1'`, `true < false` and `if(1, 2, 3)` are `TypeMismatch`.

<a id="law-val-02"></a>

### VAL-02 — Strings are opaque scalar values with exact equality, produced only by literals, `.string` and the host

- A string, written `'…'` (SYN-02, SYN-15), produced by `.string` (DOT-08) or supplied by the host (a host operation's result, RUN-05, or a host-built literal), is a scalar. A collection view reads it as one element: `count('abc')` is 1 and `'abc'[0]` is `'abc'`.
- `==` and `!=` compare strings by exact, case-sensitive character equality. Ordering, arithmetic and unary minus reject a string with `TypeMismatch`.
- No operation converts a string to another kind or back. `.string` accepts only a numeric scalar. Nothing joins strings or builds text from values: there is no concatenation, no formatting builtin and no implicit conversion of a value to text (OP-04).
- A string contributes no numeric atoms.

**Qualifications**
- `'42'` and `42` are unequal even when a host displays them alike (see [String values](../design/language-rules/evaluator-and-hosting.md#string-values)).
- A string literal has no escapes, and nothing is evaluated inside it (SYN-15). The only string operations are equality and literal pattern matching (PAT-05).
- A sequence or list that holds strings and numbers holds them as distinct values and is never a built string: a number beside a string is still a number, so the display settings reach it (RUN-06).
- A string element in a numeric collection builtin is `TypeMismatch` (`sum(('a', 'b'))`; COLL).

<a id="law-val-03"></a>

### VAL-03 — Sequences are canonical: there is no one-item sequence

- **A sequence with one item is that item wherever a KatLang value is observed. A list retains its boundary at every length.** This is a language guarantee. A property can return a number directly or several related values as a tuple, and a collecting parameter always receives a list, including for zero or one supplied item (VAR-01).
- It holds wherever a value is observed, inside a program as well as in its result: by equality, selection, `count`, a structural pattern, an operator, a spread and a call argument. Canonicalization does no evaluation. Constructing the input follows [SEQ-02](#law-seq-02).
- Every sequence produced by construction or capture is normalized. A sequence of exactly one item IS that item, recursively at every depth, and nested empty sequences collapse (`(())` is `()`). A sequence therefore has either zero elements or at least two.
- `(v)`, `((v))` and the capture of a one-item supply such as `([v]*)` all equal `v`.
- Normalization never removes a list boundary (SEQ-01). It does normalize sequence structure inside list elements: `[(5)] == [5]`.
- Nesting with more than one item is never flattened: `((1, 2), ())` keeps both boundaries.
- Normalization is deliberately not injective. A one-row table written as a sequence, `((10, 20))`, IS the row `(10, 20)`. A list is the way to keep a one-element collection.
- A one-item sequence pattern (`(x)`, `((x))`, `(([x]))`) describes a boundary no value has, so it is invalid source; the one-element collection pattern is `[x]` (PAT-06).

**Qualifications**
- This is the value-side law: it holds for values from every route, spread capture and host returns included. Parenthesis erasure (`(E)` ≡ `E`, SYN) is its parser-side face.
- Host-operation results are normalized at the host boundary, before any consumer or cache sees them: a host `[(9)]` is observed as `[9]`, and the list keeps its constructor and its length. A host-constructed `SequenceValue` may be non-canonical outside evaluation, where it is not yet a KatLang value.
- Parentheses around ONE ordinary expression are erased by the parser (SYN), so `(7) == 7` alone exercises grouping. The second example spreads a list to exercise capture at different lengths.
- With `Row = ('Ada', 10)`, `Captured = ([Row]*)` and `Rows = [Row]`, `Captured[0]` selects the first field, because the capture of a one-row table IS the row, while `Rows[0]` selects the whole row.

*Evidence for Q-50.* [Ledger rows E-25 and E-24](../design/formal-correspondence-ledger.md#evaluator-and-heap) cover canonical shape and ordinary data completeness separately.

**Examples**

```katlang
Z = ((1, 2))
One = [7]
(7) == 7, Z == (1, 2), Z.count, (()) == (), (One*) == 7, [(5)] == [5], (5, ()*) == 5
```
⇒ `S[true, true, 2, true, true, true, true]`

```katlang
CaptureItems(items) = (items*)
Gather(*items) = items
CaptureItems([]), CaptureItems([7]), CaptureItems([7, 8]), CaptureItems([[7]]), [CaptureItems([7]), [7]]
Gather(), Gather(7), Gather(7, 8), Gather((7, 8))
```
⇒ `S[S[], 7, S[7, 8], L[7], L[7, L[7]], L[], L[7], L[7, 8], L[S[7, 8]]]`

<a id="law-val-04"></a>

### VAL-04 — `()` is a real value, never an absence and never an identity

- `()` is the empty sequence value. It has zero elements (`count(())` is 0), equals itself and `(())`, and is distinct from `[]`, `0`, `false` and every string.
- Written as a [non-spread slot](#law-sup-01) (a row, a sequence or list element, an argument) it is exactly ONE visible item, like any other value. Only an explicit spread of it (`()*`) supplies zero items.
- It is no operator's identity and has no truth value. Every scalar operator, unary and binary alike, and every condition rejects it with `TypeMismatch`.
- Its emitted count at a value boundary is 0 (VAL-06), yet every accumulating receiver still takes a non-spread `()` as one [item](#law-val-07). For `E = ()`, `E*` supplies nothing because [spread](#law-sup-02) opens the empty value. The emitted count does not determine the supply.
- A `map` transform or `reduce` step may return `()`: it is one ordinary element or accumulator, never "skip this element" or "keep the previous accumulator" (HO-03).

**Qualifications**
- `{}` is not `()` (VAL-05). `[]` is the empty list: one value with emitted count 1, so the program `[], 1` has two rows and `([]*, 1)` is `1`.
- `E = ()` / `E*` and `()` each have one written output row. The spread emits zero items and the plain row emits one. Both programs succeed with value `()` (VAL-05, VAL-07, FORMAL-06).

**Examples**

```katlang
E = ()
Coll(*xs) = xs
E, count(E), (E, 5), (E*, 5), E == [], Coll(E), Coll(E*), [E]
```
⇒ `S[S[], 0, S[S[], 5], 5, false, L[S[]], L[], L[S[]]]`

<a id="law-val-05"></a>

### VAL-05 — An output-less algorithm is a container, not a value: "no output" is never the empty value

- An algorithm whose body has no [output rows](#law-val-07), such as `{}` or `{ X = 1 }`, is a container. It has no value.
- Demanding its value anywhere fails with `MissingOutput`, and spreading it fails with `SpreadMissingOutput`. Demands include reading, comparing, counting, a builtin value slot, a literal or structural pattern, a [whole read](#law-var-03) of a collector that holds it, and calling it with no arguments (`A()`). A repeated name compares a definition by its identity and never demands its value (NEED-04).
- Merely passing it to a parameter or collecting parameter demands nothing (CALL-02, VAR-03). A call that supplies arguments is first an arity verdict (NEED-05): `A(6)` is `ArityMismatch`.
- It is never silently treated as `()` or as an omitted argument. A program whose root has no output rows likewise has no result, and that is not an empty success.
- An algorithm with rows that supply zero items (`{ []* }`, or `F(*a) = a*` called as `F()`) DOES have output: the value `()`.
- An output-less algorithm is still an algorithm. It can be bound on the algorithm channel and passed, its members stay reachable (`A.X`), and it can be opened (MOD). An undemanded container argument is no error.
- An algorithm that declares parameters but has no output rows is rejected before its compilation unit runs (`ExplicitParametersRequireOutput`): a container takes no parameters, and a function must produce something. The front end checks written lists at parse time and inferred ones when signatures are complete. RUN-04 governs when a deferred unit's error is reported. The pre-evaluation gate rejects the same shape in a host-built tree.

**Qualifications**
- The split between `NoProgramOutput` and `MissingOutput` is host API (RUN-01 exception 3). The law is only that no output is not a success.
- A clause family is outside the before-evaluation rejection. A branch whose body has no output parses when every clause of the family has none (PAT-03 (d)), and selecting it is the run-time `MissingOutput`: `F(0) = { Q = 2 }` / `F(0)` is `MissingOutput`, while `F(x) = { Q = 2 }` / `5` is `ExplicitParametersRequireOutput`.
- An empty written parameter list declares no parameter (PAT-01), so the rejection does not apply to it: `F() = { Q = 2 }` / `5` gives `5` and `F() = { Q = 2 }` / `F.Q` gives `2`, as with `F = { Q = 2 }`, and reading `F` itself is `MissingOutput`.
- A parameter rejects an output-less argument only when it demands it. `Coll(*xs) = 7` / `Coll({ X = 1 })` gives `7`, while `Coll(*xs) = xs` / `Coll({ X = 1 })` and `P((a, b)) = 7` / `P({ X = 1 })` are `MissingOutput`.

**Examples**

```katlang
open A
A = { public X = 1 }
Use(f) = f.X
Ignore(f) = 0
A.X, Use(A), Ignore(A), X
```
⇒ `S[1, 1, 0, 1]`

<a id="law-val-06"></a>

### VAL-06 — Every value boundary delivers exactly one value

- A **value** is an immutable result of a calculation. It has one of the [six kinds](#law-val-01). A **whole read** obtains it as a unit. Ordinary data must be complete, including nested items ([SEQ-02](#law-seq-02)). A call reference or argument view is itself a value. Reading it whole neither executes the captured call nor reads the view's positions ([CR-4](#law-cr-4), [CR-12](#law-cr-12)).
- Reading a [collector](#law-var-03) whole builds its list. [Selective reads](#law-need-07) can use its retained cells directly.
- A **value boundary** delivers exactly one value to the consumer, however many rows or items the body produced. This applies to each of the following.
  - a property read, whether lexical, a structural member (`Obj.P`) or an opened name;
  - a user or clause-family call (`A()`, `F(x)`, `Obj.M(x)`), a `map`/`reduce` callback invocation included (HO-03);
  - a builtin call result, a completed `while`/`repeat` included (LOOP-07);
  - the selected branch of `if`;
  - a brace block or a surviving capture in value position.
- A multi-output body arrives as one sequence value. The value is delivered unchanged, with [emitted count](#law-formal-05) `valueCount`: 0 for `()`, and 1 for everything else, `[]` and every list included.
- At a [supply](#sup--item-supply-slots-spread-and-capture) site only a [spread](#law-sup-02) turns this result into separate supplied items (SUP). An explicit opener can inspect the resulting value after binding (SEQ-03). A spread inside a body is local to that body's output.
- Selection (`A[i, …]`, `first`, `last`; SEQ), callback elements and callback results (ALGHO) obey the same boundary.

**Qualifications**
- Root and body output accumulation (VAL-07) and a loop step's own row supply (LOOP-03) are NOT value boundaries. The completed `while`/`repeat` result is one.
- Collection-producing builtins return ONE exact list (COLL).

**Examples**

```katlang
Fib(a, b) = b, a + b
C(*xs) = xs.count
C(repeat(Fib(0, 1), 3)), repeat(Fib(0, 1), 3), 9
```
⇒ `S[1, S[2, 3], 9]`

<a id="law-val-07"></a>

### VAL-07 — Output rows are an item supply, not a value boundary

- An **output row** is one written [slot](#law-sup-01) in a body, including the program root. An **output item** is one value that a row contributes to the body's [supply](#sup--item-supply-slots-spread-and-capture).
- The rows of an algorithm body, the program root included, are evaluated once each in order from left to right, subject to [RUN-07](#law-run-07) on failure. The exception is a step body activated by a `while` round, whose rows are formed at most once each, condition first (LOOP-06).
- A non-spread row contributes its value as one item, even for `()` or a completed `while` or `repeat` (LOOP-07). A spread row contributes its supplied items, possibly none. A loop step supplies items in the same way ([LOOP-03](#law-loop-03), [LOOP-06](#law-loop-06)).
- In the root and in a brace body, comma and newline separate independent rows with the same output meaning. A token that takes a binary continuation role starts no row (SYN-08). A spread row is closed by explicit same-line syntax or by the end of its line after an attached star (SYN-11): `A*` newline `B` is two rows, while the detached `A *` newline `B` is the product `A * B`.
- A simple definition body ends before an independent next-line expression: `P = 1` newline `2` is the definition followed by the root row `2`. A leading comma or an eligible binary role continues the owning body.
- The collected items form the body's output. One item gives that value itself and several form one sequence value. Rows supplying no items give `()`. A body with no rows has [no output](#law-val-05). A caller sees the output only through a [value boundary](#law-val-06).
- At the root each output item is a top-level result with its own **displayed result row**. One written row can therefore account for zero, one or several result rows.
- Grouping comes only from values (parentheses, lists, results), never from line layout.

**Qualifications**
- A capture group `(a, b)` uses the same row loop, but from outside it is a value boundary.
- The format of displayed rows is presentation only.
- Finish the ordinary value of each reached row recursively before entering the next row. This is the construction rule of [SEQ-02](#law-seq-02) and [COLL-04](#law-coll-04). In `L = [tick(), tick()]` / `L, tick()` the result is `S[L[1, 2], 3]` with row counts `[1, 1]`. Writing `(L, tick())` produces the same value with counts `[1]`. A row can emit zero items. A later root input gate can prevent that row from being entered (RUN-07).

**Examples**

```katlang
A = 1, 2
B = { A*, (), [3] }
A
A*
(), 9
B
B.count
```
⇒ `S[S[1, 2], 1, 2, S[], 9, S[1, 2, S[], L[3]], 4]`

<a id="law-val-08"></a>

### VAL-08 — Element count, supplied items and emitted count are distinct measures

- Three counts describe evaluation. No consumer implicitly derives one from another.
  - (a) **Element count** is the number of positions in a value's [one-level view](#law-seq-03). [`count(v)`](#law-coll-03) reports it. A scalar counts 1. Both `()` and `[]` count 0. For a [retained collector slice](#law-need-07) or an [argument view](#law-cr-10), `count` can read the length without demanding the elements.
  - (b) **Supplied item count** is the number of contributions to a receiver, summed over its [slots](#law-sup-01). An unspread slot supplies one item, even for `()`. A spread can supply zero, one or several.
  - (c) [**Emitted count**](#law-formal-05) accompanies a counted result. At a [value boundary](#law-val-06) it is 0 for `()` and 1 otherwise. Only spread and [row accumulation](#law-val-07) can exceed 1.
- [Call arity](#law-call-04) uses (b). For example, an unspread `()` supplies one argument despite having zero elements and emitted count zero at its value boundary ([VAL-04](#law-val-04)). "Arity" is metalanguage only. KatLang has no `arity` construct, so `arity` is an ordinary name.

**Qualifications**
- **Output arity** counts written top-level output slots, one per [row](#law-val-07), even for a spread. This structural count belongs to the body. The call result is one value and carries no row count. Three rules distinguish callables with equal results and different written row counts.
  - Clause-family branch validation ([PAT-03](#law-pat-03)): `G(0) = 1, 2` with `G(x) = x` is `BranchOutputArityMismatch`, while `G(0) = (1, 2)` with `G(x) = x` is accepted.
  - Loop steps (LOOP-03): with `F(a, b) = b, a + b` and `G(a, b) = (b, a + b)`, `F(0, 1) == G(0, 1)` is `true`, yet `repeat(F(0, 1), 2)` gives `(1, 2)` while `repeat(G(0, 1), 2)` is `ArityMismatch`.
  - The `while` flag, the last item of the step's row supply (LOOP-06): with `S(x) = x + 1, x < 3` and `T(x) = (x + 1, x < 3)`, `S(0) == T(0)` is `true` and `while(S(0))` gives `3`, while `while(T(0))` is `TypeMismatch`.
- `ArityMismatch` reports a cardinality failure (RUN-07 (f)) or, in an ordinary binder, unequal counted values for a repeated name ([NEED-04](#law-need-04)). A value of the wrong kind gives `TypeMismatch`.

**Examples**

```katlang
P = 10, 20
Add(x, y) = x + y
Cnt(*xs) = xs.count
P.count, Cnt(P), Cnt(P*), Add(P*)
```
⇒ `S[2, 1, 2, 30]`

With the same `P` and `Add`, `Add(P)` and `count(P*)` are `ArityMismatch`.

<a id="law-val-09"></a>

### VAL-09 — Values carry no provenance

- In every consumer, a value's behaviour depends only on the value itself and on whether it was explicitly spread at that consumer.
- It never depends on the route that produced it: a literal, a parenthesized group, a property or alias, a call result, `if`, a selection, `first`/`last`, a block, a capture or a dot receiver. Likewise a string records nothing of where its text came from: the literal `'12'` and `12.string` are one value.
- Ordinary calculation values carry no written-source provenance. A call reference explicitly denotes an original supplied invocation plan, and transporting it preserves that identity without adding provenance-sensitive views to ordinary values.
- A value read from a property (`X = A[0]`) behaves like that same value delivered directly, a completed `while`/`repeat` result included. Repeating the producing expression can repeat effects or create fresh identities, even inside a collection. A generative reference follows the ordinary property cache ([CR-3](#law-cr-3)).

**Qualifications**
- The law is about VALUES. Algorithm identity on the algorithm channel is separate: a name and a written expression can differ in callability (ALGHO, CALL). A `meta` parameter captures the supplied COMPUTATION, not its value: with `Start = Step(0)`, `Step(0).while` loops while `Start.while` is the ordinary META refusal (CR-2).
- Whether and when a producing expression runs is governed by PROP and RUN: a zero-argument property read is cached, while `A()` evaluates afresh.
- The binder-specific consequence, that no collector, forwarding or dot mechanism carries per-item provenance, is VAR-04. A supplied cell keeps its written source as the suspended computation itself and for blame. That is no provenance record on a value.
- **Representation is not provenance.** `1.50` and `1.5` (or `-0` and `0`) are one value with different representations (VAL-11). The representation is data the value carries, produced by the operation, never a record of the route.

**Examples**

```katlang
A = (1, 2), 3
V = 1, 2
X = A[0]
Id(v) = v
Coll(*xs) = xs
Coll(V), Coll(X), Coll(A[0]), Coll(Id(V)), Coll((1, 2)), Coll(first(A)), Coll(if(true, V, 0)), V.Coll
```
⇒ `S[L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]]]`

<a id="law-val-10"></a>

### VAL-10 — Failures are outside the value domain and cannot be caught

- Evaluating a demanded expression yields either one value (with its emitted count) or one failure: a structured error of exactly one kind. Context frames attached while the failure travels outward are presentation (FORMAL-06 keeps the innermost kind).
- A failure is not a value kind. It cannot be bound, stored in a property, passed as an argument value, collected, compared, selected, spread or tested. A supplied computation is not its value: one that would fail can be passed, forwarded and collected unevaluated (NEED-01, NEED-07, NEED-08), and it fails only if demanded.
- No construct catches, inspects, replaces, retries or defaults a failure. There is no try/catch, no default-on-error and no error sentinel value (OP-06).
- [RUN-07](#law-run-07) governs propagation, reporting, output and earlier effects.
- A computation left undemanded spends no evaluation work and raises no failure of its own ([RUN-08](#law-run-08)).

**Qualifications**
- For initial and deferred front-end errors see [RUN-04](#law-run-04). A missing root input follows [PAR-03](#law-par-03) and RUN-07 (e).
- Resource limits and cancellation are host policy ([RUN-03](#law-run-03)). Cancellation is a host exception. For terminal cell outcomes see NEED-02 and NEED-09.
- The spread error translation in [SUP-02](#law-sup-02) provides no recovery.
- A supplied cell retains its completed ordinary failure for later demands without making it a value ([NEED-02](#law-need-02)). For the effect on subsequent rows see [RUN-07](#law-run-07). `A = trace(1), 1 / 0` / `B = A` / `F(x) = x` / `F(B), trace(3)` is `DivisionByZero` with host log `[trace(1)]`.
- RUN-01 governs route invariance.

**Examples**

```katlang
Bad = trace(1) / 0
Ignore(f) = 0
Unused = Bad + 1
Ignore(Bad), if(false, Bad, 2)
```
⇒ `S[0, 2]`, with an empty host log: nothing demands `Bad`.

`trace(1), 1 / 0, trace(2)` is `DivisionByZero` with host log `[trace(1)]`.

<a id="law-val-11"></a>

### VAL-11 — A numeric datum carries value and representation: equality ignores representation, observers may not

*C#-only in its representation clauses: on Lean's `Int` every value has one representation (FORMAL-04).*

- **One value relation.** Use the structural equality defined in [CMP-03](#law-cmp-03) for `==`, its negation `!=`, `contains` and the classes of `distinct` ([COLL-07](#law-coll-07)), literal matching ([PAT-05](#law-pat-05)), literals in duplicate heads ([PAT-02](#law-pat-02)), and the value comparison for repeated names ([NEED-04](#law-need-04), [PAT-09](#law-pat-09)). The last also checks emitted counts. Callable identity is a separate comparison. [CMP-05](#law-cmp-05) governs Decimal128 leaves under [FORMAL-04](#law-formal-04). No consumer substitutes representation equality.
- **Representation is data, not provenance.** A number carries its exact Decimal128 representation: quantum, zero sign, NaN sign. It is produced by the operation from its operands' representations, never a record of the route, the source spelling or the evaluation path (VAL-09). Two `==`-equal data may carry different representations, and no `==` class has a canonical representation: the computed `0.5 + 0.5` and the literal `1.0` are bit-identical.
- **Representation-preserving operations.** Every value-carrying operation (binding, storage, selection, passing, collecting, sorting) carries the representation unchanged. Only an operation whose own contract says so normalizes it (transcendental Math results and fractional powers, whose trailing zeros are removed, and `range` bounds under COLL-09).
- **Collapsing operations state their representative.** An operation that collapses several `==`-equal inputs into one result states which input's representation survives, or states explicitly that the choice is unspecified. A repeated name binds one complete original contribution, never a splice: its first occurrence's (PAT-09, NEED-04). `distinct` keeps the first occurrence (COLL-07). `order` and `orderDesc` collapse nothing: each keeps every input, equal ones in input order (COLL-06). `min`/`max` follow OP-13, which fixes the signed-zero tie and leaves explicitly unspecified which of several same-signed `==`-equal inputs is returned. There is no global normalization and no synthesized representative.
- **Observers.** `.string` (OP-14) is the in-language observer of the quantum and among the observers of the zero sign: `1.50.string == 1.5.string` is `false`. IEEE-sign-sensitive Math results also see the zero sign (`atan2(0 * -1, -1) == atan2(0, -1)` is `false`; DOT-08, OP-14). Display and the host API's Decimal128 values observe the representation outside the language.
- **Presentation never feeds back.** Presentation (the decimal-places settings, RUN-06) may round, trim and pad the displayed digits, but never changes a value, a representation, `.string`, or any comparison, pattern, collection or arithmetic result.

**Qualifications**
- `.string` cannot show everything: positional text shows neither a positive quantum exponent (`1e3.string == 1000.string`) nor a NaN sign. Only the host API's `Decimal128` values expose them.
- Permuting one repeated name's contributions is governed by PAT-09 and [NEED-04](#law-need-04): acceptance on the stable domain is permutation-invariant, while failure reporting follows ordinary binding order, so the error category may change. There is no exact-representative permutation invariance.

**Examples**

```katlang
P(x, x) = x.string
A = 1.50
1.50 == 1.5, 1.50.string == 1.5.string, 0 == -0, 0.string == (-0).string
P(1.5, 1.50), P(1.50, 1.5), P(0, -0), P(-0, 0), P(1.5, A()), P(A(), 1.5)
distinct((1.0, 1)), order((1.0, 1)), (0.5 + 0.5).string
```
⇒ `S[true, false, true, false, '1.5', '1.50', '0', '-0', '1.5', '1.50', L[1.0], L[1.0, 1], '1.0']`

<a id="law-val-12"></a>

### VAL-12 — (retired: string interpolation was removed, STR-03)

## SEQ — Sequences, lists, and selection

KatLang has two collection kinds. A **sequence value** is the canonical value that commas, several outputs and surviving parentheses produce; its redundant structure normalizes, so there is no one-element sequence (VAL-03). A **list value** `[…]` keeps its exact shape: its own boundary is never normalized and it never equals a sequence. Both kinds contain complete data. In separate runs, `[10, 1 / 0][0]` and `(10, 1 / 0)[0]` both fail with `DivisionByZero`. [SEQ-03](#law-seq-03) defines the **openers** and their one-level view. **Selection** (`A[i, …]`, `first`, `last`) chooses stored elements of the receiver's one-level positions and never opens them (SEQ-04, SEQ-05).

<a id="law-seq-01"></a>

### SEQ-01 — A list is a second collection kind whose own boundary is never normalized

- A list value and a sequence value are different kinds. Structural equality between them is `false` even when their elements are equal: `[1, 2] == (1, 2)` and `[] == ()` are both `false`.
- A list boundary is never erased, collapsed or created by normalization: `[x]` is never `x`, `[[x]]` never `[x]`, `[[]]` never `[]`, and `[()]` never `[]`. A list keeps its exact length and nesting through storage, argument passing, selection and return.
- A list, `[]` included, is always one visible value with value count 1. Only `()` has value count 0 (VAL-06).
- Each kind has its own structural pattern: `(…)` matches sequence values only and `[…]` list values only (PAT-06).
- Kinds never convert implicitly. A list boundary is created only by a list literal, a collecting binding (VAR), or a collection-producing builtin (COLL); a host operation may also return one (RUN-05). It is removed only by an explicit opener (SEQ-03).

**Qualifications**
- Sequence structure inside a list element still normalizes: `[(7)]` is `[7]` (VAL-03). Redundant parentheses around a list are only grouping: `([1, 2])` is `[1, 2]` (SYN).
- Sequence structure arises from capture and output (VAL, SUP-06). So `(L*)` captures a list's items and then normalizes: with `S = 1, 2`, `[S*]`, `Coll(S*)` (with `Coll(*xs) = xs`), `take(S, 2)`, `map(S, {x})` and `*all = S` are all `[1, 2]` and `x, *rest = S` gives `rest = [2]`, while `([1, 2]*)` is `(1, 2)`, `([7]*)` is `7` and `([]*)` is `()`.
- For structural equality see [CMP-03](#law-cmp-03) and for its consumers see [VAL-11](#law-val-11). This law fixes the distinction between the two kinds.

**Examples**

```katlang
[7] == 7, [] == (), [1, 2] == (1, 2), [[7]] == [7], ([1, 2]) == [1, 2], [(7)] == [7]
[7], [[]], [()], ((7))
```
⇒ `S[false, false, false, false, true, true, L[7], L[L[]], L[S[]], 7]`

<a id="law-seq-02"></a>

### SEQ-02 — A list literal completes its items in written order and yields one exact list

- A [declaration](#res--name-resolution-and-ownership) installs a binding. When the list itself is demanded, evaluate its slots from left to right. Complete each reached item recursively before the next slot. A failure ends construction immediately. If a slot does not finish, later slots are never reached. A successful literal yields one list with emitted count 1.
- Form each explicit spread at its written slot ([SUP-02](#law-sup-02)). Each star opens one boundary. All other slots contribute their whole value.
- This rule stops at run-owned handles. Storing a call reference or argument view neither executes the call nor reads the view. Export restrictions still apply ([CR-12](#law-cr-12)).
- A non-spread slot contributes exactly one element: its value whole, whatever it is, including `()`, `[]`, a multi-output property's sequence value, a selection, and a block's output value. The literal opens nothing by itself.
- An output-less slot fails during construction. Both `[1, {}].count` and `[1, {}][0]` raise `MissingOutput`.
- Bracket content is a pure expression list: a declaration inside brackets is a parse error (`[X = 1]`), and whitespace never separates slots (`[1 2]` and `Data[0 1]` are `UnseparatedSameLineItem`, SYN-07). Inside an open `[`, a newline separates slots as it does inside `(`: `[1` / `2, 3` / `]` on three lines is `[1, 2, 3]`.
- A capture or zero-parameter block used as an element has its ordinary value or failure.
- A `[` that begins an expression or a slot, or stands on a later physical line, begins a new list literal. A `[` on the same physical line as a completed receiver expression (any whitespace except LF may intervene, SYN-03) opens that receiver's selector list instead (SEQ-05): `A[1]` and `A [1]` select from `A`, while `A, [1]` and `A` newline `[1]` are two slots. `[` is never a call delimiter.
- Recursive property reads obey [PROP-09](#law-prop-09). In `L = [L]` / `count(L)` another read begins before the first can publish. No finite ordinary list results. The C# run stops at a resource limit. A running need cell retains its own cycle rule.

**Qualifications**
- A declaration or an unused argument can leave an entire list unevaluated. For example, `Ignore(x) = 5` / `Ignore([1 / 0, 5])` is `5`. For retained collectors see [NEED-07](#law-need-07), for argument views [CR-10](#law-cr-10) and [VAR-05](#law-var-05).
- The literal evaluates in its own lexical environment, including when an exported calculation constructs it (NEED-10, PROP-08).
- C# reserves a fixed width before the first item. For a width determined by expansion it checks the exact size after successful formation ([RUN-03](#law-run-03)).

**Examples**

```katlang
A = 1, 2
[trace(1), A, A*, (), [], { 4, 5 }, trace(6)]
```
⇒ `L[1, S[1, 2], 1, 2, S[], L[], S[4, 5], 6]` with host log `[trace(1), trace(6)]`. The two reads of `A` share its value.

`[trace(1), trace(2)].count` and `[trace(1), trace(2)][1]` each yield `2` after both calls in order. `[10, 1 / 0][0]` raises `DivisionByZero` before selection.

<a id="law-seq-03"></a>

### SEQ-03 — Collections are opened only by explicit openers, one boundary at a time: the kind-blind openers open both kinds alike, and a structural pattern opens only its own kind

- A sequence or list stays one [whole value](#law-val-06) until an explicit opener acts on it. This holds for a call argument, fixed parameter, collected item, dot receiver, callback element, stored property, root row, loop-state slot and selected element.
- A list never coerces to a number (`[5] + 1` is `TypeMismatch`) and never has a truth value (BOOL).
- The **one-level view** gives the ordered positions of an ordinary value already in hand. A sequence or list offers its immediate items. Each nested sequence or list occupies one position. `()` and `[]` offer none. A number, Boolean, string (including `''`) or call reference offers itself once.
- An ordinary value has already completed all its items. A [retained collector slice](#law-need-07) and an [argument view](#law-cr-10) each have their own observation rules.
- The only openers are the spread marker `v*` ([SUP-02](#law-sup-02)), assignment deconstruction's unpacking receiver ([VAR-05](#law-var-05)), selection of positions on a receiver ([SEQ-05](#law-seq-05)), a collection builtin's post-binding view of its `collection` argument ([COLL-03](#law-coll-03)) and structural parameter patterns ([PAT-06](#law-pat-06), [PAT-08](#law-pat-08)). Each opens exactly one boundary.
- The first four share the one-level view. A sequence and a list with the same items offer the same positions. Equality compares whole values without opening them and distinguishes the two kinds (SEQ-01, CMP-03).
- A sequence pattern opens only a sequence and a list pattern only a list. Neither treats a scalar as a one-item structure.
- The argument view `R.Arguments` is distinct from its call reference (VAL-01). An opener never treats the view itself as one position. See [CR-10](#law-cr-10) for selection and collection builtins, [VAR-05](#law-var-05) for deconstruction (Q-84) and [CR-11](#law-cr-11) for spread.
- The recursive numeric projection by `atoms` ([COLL-10](#law-coll-10)) is separate from all five openers.

**Qualifications**
- Opening is never recursive: `count([1, [2], 3])` is `3`, and `Coll([[1, 2]]*)` supplies the one list `[1, 2]`.
- Deconstruction opens the one value its right-hand side captures. `x, *xs = [[1, 2]]` gives `xs = []`, while `x, *xs = (A*)` with `A = [[1, 2]]` gives `xs = [2]`. The difference comes from capture normalization of the spread supply (SUP-06), not from a kind asymmetry.
- The flat numeric projection a host requests sees through both kinds recursively; it is outside the language and never feeds back into evaluation ([RUN-06](#law-run-06)).

**Examples**

```katlang
S = 1, 2
L = [1, 2]
Coll(*xs) = xs
P((x, y)) = x + y
LP([x, y]) = x + y
count(S), count(L), Coll(S), Coll(L), P(S), LP(L), (L*), [S*]
```
⇒ `S[2, 2, L[S[1, 2]], L[L[1, 2]], 3, 3, S[1, 2], L[1, 2]]`

With `Add(x, y) = x + y`, `Add([1, 2])` is `ArityMismatch` while `Add([1, 2]*)` is `3`. `P(L)` and `LP(S)` are `TypeMismatch`. See [The evaluation-error taxonomy](../design/language-rules/evaluator-and-hosting.md#the-evaluation-error-taxonomy).

<a id="law-seq-04"></a>

### SEQ-04 — Selection chooses stored values and never opens them

- `A[i]`, `first(A)` and `last(A)` choose one element of the receiver's position view (SEQ-05) and return it exactly as stored. `A[i1, …, in]` chooses one element per supplied index, in supplied order, a repeated index repeating the stored element. A chosen element is never rebuilt, normalized, projected or opened: a selected sequence stays one sequence value, a selected list one exact list, a selected `()` the value `()`.
- The result passes through the ordinary value boundary (VAL-06), so a selected `()` spreads to nothing and any other selected value is one value.
- Only the result grouping is normalized, by ordinary capture (SUP-06): zero selections give `()`, one gives the chosen element itself, several give one sequence of the chosen elements, each kept whole (a chosen `()` or `[]` stays an element). No selector count survives. A multi-selection is one sequence value, never an argument supply.
- The selection's origin is forgotten. Every later consumer sees exactly what it would see for the same value from any other source, including a stored `X = A[0]`: fixed parameter, collector, dot receiver, pattern, `count`, list slot, root row and loop-state slot alike.
- To spread the selected value under [SEQ-03](#law-seq-03) and [SUP-02](#law-sup-02), write `A[0]*`, meaning `(A[0])*`. Chained selection peels one boundary per bracket (`A[0][1]`), while commas inside one bracket select siblings (`A[0, 1]`).
- For every value `v` in hand, `first(v)` and `v[0]`, and `last(v)` and `v[count(v) - 1]`, have the same outcome: the same value and count, or the same `BadIndex` when the value has no requested position. These are laws over a value in hand, not rewrites of effectful expressions: `last(BuildData())` invokes `BuildData` once, `BuildData()[count(BuildData()) - 1]` twice. Higher-order callback items are selected values under the same rule (HO-03).
- `first(())`, `first([])`, `last(())`, `last([])` and `().first` are `BadIndex`, exactly as `()[0]` and `[][0]` are.

**Qualifications**
- `first`/`last` read their bound collection (COLL-03) and selection reads its receiver (SEQ-05) through the same one-level view ([SEQ-03](#law-seq-03)). They agree on every kind, scalars and strings included. `first(7)` is `7[0]` is `7`, and `first('abc')` is `'abc'[0]`.
- A selected `()` written as a non-spread root row or loop-state slot still occupies one visible slot, because those receivers count every non-spread row as one slot (VAL-07), not because of a selection-specific count. In `count(A[0])` the opener of the selected value is `count` ([SEQ-03](#law-seq-03)).

**Examples**

```katlang
A = (1, 2), 3
B = (), 1
Coll(*xs) = xs
X = A[0]
A[0], Coll(A[0], 3), A[0].Coll, X.Coll, (A[0])*.Coll, first(A), last(A), B[0].Coll, (B[0])*.Coll
```
⇒ `S[S[1, 2], L[S[1, 2], 3], L[S[1, 2]], L[S[1, 2]], L[1, 2], S[1, 2], 3, L[S[]], L[]]`

With `Data = [10, 20, 30]`, `Data[2, 0, 2]` is `(30, 10, 30)` and `Data[]` is `()`. With `Nested = [(10, 20), [30, 40], (), []]`, `Nested[2, 3]` is `((), [])`. With `Data = [(10, 20), 30]`, `[Data[0]*]` is `[10, 20]`. With `Add(x, y) = x + y` and `Data = [10, 20]`, `Add(Data[0, 1])` is `ArityMismatch` and `Add(Data[0, 1]*)` is `30`.

<a id="law-seq-05"></a>

### SEQ-05 — Selection positions are the target's zero-based one-level positions, and a missing position is an error

- **Evaluation order.** When `T[s1, …, sn]` is demanded: (1) the receiver `T` supplies its retained collector slice (NEED-07) or is demanded once through its ordinary value path (`Data` is the ordinary cached read; `Data()` is one fresh invocation that never reads or replaces the entry, though its owning success may establish an empty entry, PROP-05, PROP-06), and a receiver failure stops the selection before any selector runs, even for `T[]`; (2) the selector list forms its supply exactly like a call's argument list ([SUP-02](#law-sup-02), [NEED-07](#law-need-07), [CR-11](#law-cr-11)), with ordinary selectors supplied under [NEED-01](#law-need-01); (3) the supplied indices are taken from left to right. Each is demanded and validated, and the position it names is read before the next is demanded. The first failure ends the selection. (4) Only the result grouping is normalized ([SEQ-04](#law-seq-04)). Formation precedes validation.
- **Positions.** The receiver's positions are those of its one-level view ([SEQ-03](#law-seq-03)), numbered from zero. A scalar is therefore position 0 of itself: `7[0]` is `7`, `'ab'[0]` is `'ab'`, the empty string too (`''[0]` is `''`), and a string is never its characters. An argument view `R.Arguments` offers the captured call's effective argument cells: each selector is validated before it reads the view's supply, and only the selected cells are demanded (`R.Arguments[]` reads nothing).
- **Ordinary receiver.** [SEQ-02](#law-seq-02) and [COLL-04](#law-coll-04) apply before any selector. Even an empty selection requires the receiver. `[1 / 0][99]` raises `DivisionByZero`. With `Data = [10]`, `Data[9, 1 / 0]` raises `BadIndex`, while `Data[[9, 1 / 0]*]` raises `DivisionByZero` during selector formation.
- `count`, `first`, `last` and selection read the same one-level view (COLL-03): `count('abc')` is `1` and `'abc'[1]` is `BadIndex`. The view is distinct from argument cardinality, emitted count and explicit-spread supply.
- Positions are zero-based and counted from the front only. A numeric selector that names no position is `BadIndex`, never a default or empty value; in C# this covers negative, fractional, non-finite and beyond-int-range selectors. A selector whose value is not numeric (string, Boolean, `()`, sequence, list) is `TypeMismatch`.
- A selector is a whole expression slot of the selector list: `A[i + 1]`, `A[B.I]` and `A[f(1)]` select the positions those expressions name, and `A[-1]` is `BadIndex`. There is no negative indexing, slicing, string-character indexing, mutation or user-defined indexing, and `[…]` never resolves a user-visible name.
- Grammar: the `[` stands on the receiver's physical line (any whitespace except LF may intervene, SYN-03); once open, the list may span lines like a list literal. Commas select siblings and chained brackets descend: `Grid[0, 1]` is two elements of `Grid`, `Grid[0][1]` one element of one. The colon form `A:i` is retired and is the parse error `RetiredColonSelection`.
- A spread is a legal whole selector slot (`Data[Indexes*]` supplies the items of `Indexes` as selectors); a collection-valued selector that is not spread is one supplied value (`Data[(0, 1)]` is `TypeMismatch`). A star before `[` is multiplication (SYN-11): `A*[0]` is `A * [0]`; capture-then-select is `(A*)[0]`, select-then-spread `A[0]*`.

**Qualifications**
- The error category of each bad selector is part of the contract (FORMAL-06): `TypeMismatch` for a non-number, `BadIndex` for a number naming no position. `first`/`last` of an empty collection use the same `BadIndex` rule (SEQ-04). Fractional and non-finite selectors exist only in C#; Lean selectors are `Int`.

**Examples**

```katlang
Nums = 10, 20, 30
Nums[0], Nums[2], [[1, 2], [3, 4]][1][0], 7[0], 'ab'[0], trace(Nums)[trace(1)]
```
⇒ `S[10, 30, 3, 7, 'ab', 20]` with host log `[trace(S[10, 20, 30]), trace(1)]`

`Nums[3]`, `Nums[1.5]` and `[][0]` are `BadIndex`; `Nums['x']`, `Nums[true]` and `Nums[()]` are `TypeMismatch`. `[10, 20][99, 1 / 0]` is `BadIndex` (`1 / 0` is never demanded) while `[10, 20][99, (1 / 0)*]` is `DivisionByZero`, because the spread runs during formation. `(1/0)[trace(0)]` is `DivisionByZero` and `trace(0)` never runs. With `Is = [2, 0]`, `Nums[Is*], Nums[1, Is*]` gives `S[30, 10]`, `S[20, 30, 10]`.

## SUP — Item supply: slots, spread, and capture

A **supply** is an ordered series of contributions to a **receiver**, the construct that takes them. [Slots and items](#law-sup-01) distinguish the written expressions from their contributions. Bodies accumulate their rows' values. Captures and list literals also take values. Calls and selector lists take [cells](#need--call-by-need-supplied-computations-demand-and-transport), which may suspend computations, hold ready values or come from an earlier supply. The receiver determines evaluation order ([SUP-01](#law-sup-01)). A [dot receiver](#dot--dot-syntax-member-access-the-string-intrinsic-and-extension-calls) is the expression to the left of the dot.

For ordinary values, `spread : Value -> Supply` opens one boundary (`v*`). A spread into an argument or selector list can also transfer cells ([SUP-02](#law-sup-02)). A surviving parenthesized group uses `capture : Supply -> Value` ([SUP-06](#law-sup-06)). A collecting binding uses `collect : Supply -> ListValue` and yields one exact list on a [whole read](#law-var-03).

<a id="law-sup-01"></a>

### SUP-01 — A supply is built slot by slot: each non-spread slot supplies exactly one item, each spread slot supplies its spread items

- A **slot** is one written expression position in an expression list. An **item** is one contribution the receiver gets, a value or a cell. A parameter slot is a position in a signature. A [state slot](#loop--repeat-and-while-stepping-an-explicit-multi-slot-state) is a position in a loop state.
- These slot rules apply after elaboration. At eligible sites [SUP-08](#law-sup-08) inserts a spread for a call to a marked declaration. Every expression-list receiver keeps contributions in slot order. Receivers are root and body output rows, a surviving parenthesized group, list-literal elements, call and dot-call argument lists, a postfix selector list (SEQ-05), a definition body, and a loop step's output rows (LOOP-03, LOOP-06).
- A slot without a spread marker contributes exactly one item: its whole value ([SEQ-03](#law-seq-03)) or the [cell](#law-need-01) supplying it, whatever the value is (number, string, Boolean, sequence, list, `()`, `[]`) and whatever produced it. No construct turns a non-spread slot into zero items or into several; a nested `while`/`repeat` result is one value (LOOP-07).
- A slot `E*` contributes the items of [SUP-02](#law-sup-02).
- A spread creates no value of its own. The receiver decides what the items become. A capture yields one canonical value (SUP-06), a list literal one exact list (SEQ-02). A call binds arguments (CALL), a collector gathers its slice (VAR), and root and body rows supply output items (VAL-07). [LOOP-03](#law-loop-03) and [LOOP-06](#law-loop-06) decide which step items become state slots.
- Evaluation follows the receiver. Root and body output rows, a surviving parenthesized group, a definition body and a `repeat` step's rows evaluate each reached slot once in written order (NEED-03). A list literal follows this order too (SEQ-02). A `while` receiver discovers its flag by forming rows right to left until one supplies an item, then forms the earlier rows left to right only after `true`; each row is formed at most once (LOOP-06). A call, dot-call or selector list uses [SUP-02](#law-sup-02) for ordinary spreads, [NEED-07](#law-need-07) for known slices and [CR-11](#law-cr-11) for argument views. For the order of selector demands see [SEQ-05](#law-seq-05). For non-spread argument cells see [NEED-01](#law-need-01) and [NEED-02](#law-need-02).

**Qualifications**
- A same-line item after a spread needs a comma (`A*, B`); without it `A* B` is multiplication. An attached `A*` at the end of a line already ends its item (SYN-11).
- With `Fib(a, b) = b, a + b`, a non-spread `repeat(Fib(0, 1), 1)` slot is one item in every receiver, loop-step receiver included: `Nest(x) = repeat(Fib(0, 1), 1), x` / `repeat(Nest(5), 1)` is `((1, 1), 5)`, while `Nest(x) = { repeat(Fib(0, 1), 1)*, x }` supplies the items, `(1, 1, 5)`.

**Examples**

```katlang
A = [1, 2]
X = { A* }
Coll(*xs) = xs
Add(x, y) = x + y
X
[0, A*, ()]
Coll(A*, ())
Add(A*)
A*,
9
```
⇒ `S[S[1, 2], L[0, 1, 2, S[]], L[1, 2, S[]], 3, 1, 2, 9]`

The same `A*` becomes a captured sequence (the property body), list elements, collected items, two fixed arguments, and two root results; the unspread `()` stays one visible item in both the list and the collector. Captures, lists and reached output rows all follow written order ([SUP-06](#law-sup-06)). `[trace(1), [trace(2), trace(3)]], trace(4)` is `S[L[1, L[2, 3]], 4]` after `[trace(1), trace(2), trace(3), trace(4)]` (RUN-07). With `F(x, y) = y, x`, `F(trace(1), trace(2))` is `(2, 1)` after `trace(2), trace(1)` (the body's rows are in order, the argument computations run in demand order), and with `F(x, y) = x`, `F(1, trace(2))` never runs `trace(2)`. Compare [NEED-07](#law-need-07) with [SUP-02](#law-sup-02). With `F(a, b) = a` and `Fwd(*xs) = F(xs*)`, `Fwd(trace(1), trace(2))` logs only `trace(1)`, while `Mk(a, b) = [a, b]` / `F(Mk(trace(1), trace(2))*)` logs both. See the order in [NEED-05](#law-need-05).

<a id="law-sup-02"></a>

### SUP-02 — Spread supplies one item per immediate position, including one for a scalar. An argument view spreads only into argument or selector cells

- **Ordinary spread.** Each star opens one boundary ([SUP-04](#law-sup-04)). To open a value, `E*` evaluates `E` exactly once and supplies one item per position of its one-level view ([SEQ-03](#law-seq-03)), in order. `()*` and `[]*` supply zero items, and leave the number of supplied items unchanged. A written spread can still affect grouping and lifting roles (SUP-06, PAR-07).
- **Cell supplies.** In an argument or selector list use [NEED-07](#law-need-07) for a single star on a known collector slice and [CR-11](#law-cr-11) for a final star opening an argument view. A stacked collector spread such as `xs**` takes the ordinary value path. An ordinary spread runs at its slot during formation, left to right, and contributes ready value cells. Building a list uses values even for a collector spread ([SEQ-02](#law-seq-02)).
- Spread is total over ordinary values. [CR-11](#law-cr-11) excludes opening a view into values, so `[R.Arguments*]` and the inner star of `F(R.Arguments**)` give `TypeMismatch`.
- A missing output is never an empty supply. Only the operand's own missing output becomes `SpreadMissingOutput`. The own missing output is the output check of the computation the operand directly denotes or invokes: `{}*`, `G*`, `G()*`, and through a parameter or alias, which denote the supplied computation (`P(x) = x*` / `P({})`).
- A nested `MissingOutput` keeps its kind. It can arise in a dependency (`H = G + 1` / `H*`), an argument (`F({})*`), a written output row (`{ G }*`), a constructed value or operator operand (`(G, 1)*`, `[G]*`, `(G + 1)*`), a collector element, a builtin's argument or callback, an argument a pattern or clause inspects, and a dot intrinsic's receiver. Every other error, an inner spread's own `SpreadMissingOutput` included, passes through unchanged. This holds for every operand shape, and the failure's origin is part of the completed failure, so it survives memoization for every consumer.
- The first failure stops formation before the next slot. A failed spread supplies nothing. For user calls, families and builtins alike this puts the failure in the formation step of [NEED-05](#law-need-05). For example, `Bad = 1 / 0` / `take(Bad*)` is `DivisionByZero`, `count(1, {}*)` is `SpreadMissingOutput`, and `count(1, H*)` with `H = G + 1` is `G`'s `MissingOutput`.
- For the other explicit openers see [SEQ-03](#law-seq-03). Only spread converts a general value to a supply.

**Qualifications**
- `A[0]*` is `(A[0])*`, and a multi-selection spreads its chosen elements: `A[0, 1]*` (SEQ-04).
- A list must finish before a spread supplies its immediate values, in order. Deeper lists keep their boundaries. `Second(a, b) = b` gives `5` for `Second(1 / 0, 5)`. In `Second([1 / 0, 5]*)`, construction raises `DivisionByZero` before binding.
- `Coll({})` and `Coll({})*` both fail with `MissingOutput` because the argument lacks output. See [Spread semantics](../design/language-rules/sequences-lists-and-calls.md#spread-semantics) and [Blame for an output-less written argument](../design/language-rules/evaluator-and-hosting.md#blame-for-an-output-less-written-argument) for the reports.
- Only the operand's own `MissingOutput` is rewritten: with `F(x, y) = x`, `F(1)*` is `ArityMismatch`, and `Coll((1 + 'a')*)` is `TypeMismatch`.
- A loop step's top-level spread output row supplies its items exactly as everywhere: `Step((a, b)) = { (b, a + b)* }` supplies two next-state slots, which its one-pattern head cannot rebind, so `Step((0, 1)).repeat(3)` is `ArityMismatch`; `Step((a, b)) = (b, a + b)` keeps one slot (`(2, 3)`); the flat two-row `Step((a, b)) = b, a + b` is the same `ArityMismatch`.

**Examples**

```katlang
Coll(*xs) = xs
Coll((1, (2, 3))*, [(4, 5), [6]]*, 'ab'*, true*, ()*, []*)
```
⇒ `L[1, S[2, 3], S[4, 5], L[6], 'ab', true]`

```katlang
E = {}
Coll(*xs) = xs
Coll(E*)
```
⇒ `SpreadMissingOutput`

`{A = 1}*` is `SpreadMissingOutput`. `Coll(tick()*, (tick(), tick())*)` gives `L[1, 2, 3]`: each operand is evaluated once. With `G = { public X = 1 }`, `Coll(*xs) = xs`, `F(x) = x` and `Cnt(*xs) = xs.count`:

| Program | Unspread | Spread |
|---|---|---|
| `H = G + 1`: `H` vs `H*` | `MissingOutput` from `G` | `MissingOutput` from `G` |
| `(G + 1)*` | n/a | `MissingOutput` from `G` |
| `Coll({})` vs `Coll({})*` | `MissingOutput` | `MissingOutput` |
| `F({})` vs `F({})*` | `MissingOutput` | `MissingOutput` |
| `Cnt(F(G))` vs `Cnt(F(G)*)` | `1` (one suspended slot, [NEED-07](#law-need-07)) | `MissingOutput` from `G` when forming the spread of `F(G)` |
| `G*`, `G()*`, `{}*`, `P(x) = x*` / `P({})` | n/a | `SpreadMissingOutput` (the operand's own) |

<a id="law-sup-03"></a>

### SUP-03 — How receivers use spread items

- Each spread item occupies one position for a fixed parameter, collector, callback or root output. No binder, dot call or adapter implicitly reopens it. Only a structural pattern, another spread, deconstruction, selection or a collection builtin's post-binding view can open another level ([SEQ-03](#law-seq-03), [SUP-04](#law-sup-04)).
- A spread creates no callable identity ([ALG-02](#law-alg-02)). Argument and selector supplies can transfer original cells from retained slices or argument views, preserving their capabilities ([SUP-02](#law-sup-02), [NEED-07](#law-need-07), [CR-11](#law-cr-11)).
- With `P = [(1, 2)]`, `count(P*)` binds the pair as one argument, then counts its two positions and gives `2` ([COLL-03](#law-coll-03)). For `Add(a, b) = a + b`, `P*.Add` gives `ArityMismatch`.

**Qualifications**

- Deconstruction captures the right-hand supply before opening it ([SUP-06](#law-sup-06), [VAR-05](#law-var-05)). With `V = [(1, 2)]`, both `x, y = V*` and `x, y = (V*)` capture the pair and bind `1` and `2`, so `x + y` is `3`. With `x, y = V`, reading either target gives `ArityMismatch`.

**Examples**

```katlang
Coll(*xs) = xs
Id(x) = x
AddPair((x, y)) = x + y
P = [(1, 2)]
Coll(P*)
Id(P*)
AddPair(P*)
```
⇒ `S[L[S[1, 2]], S[1, 2], 3]`

With `Add(x, y) = x + y` and `P = [(1, 2)]`, `Add(P*)` is `ArityMismatch`: the one spread item `(1, 2)` is not reopened; only the explicit pattern `(x, y)` opens it.

<a id="law-sup-04"></a>

### SUP-04 — Stacked spread is composition through capture, never recursive flattening: `E**` means `(E*)*`

- In every spread position of SYN-11, each additional written star re-captures the previous layer's supply as one value, by ordinary capture (SUP-06), and then spreads that value. So `E**` supplies the items of `capture(items(v))`. A multi-item supply is therefore a fixed point, a zero-item supply stays empty, and a further boundary is exposed only when the previous layer supplied exactly one structured item (singleton capture collapses to that item, and the next star opens it).
- `E**` is never "flatten all levels". Apply [SUP-02](#law-sup-02) at each layer. The operand is evaluated exactly once, however many stars there are.

**Qualifications**
- Spread is not idempotent: `[[7]]*` is not `[[7]]**`. The intermediate capture turns a multi-element list into a sequence; that conversion is invisible because the items are re-spread.
- `value**next` is not exponentiation: it is a spread used as a multiplication operand and is rejected (`2**3` is `MisplacedSpread`, SUP-05).

**Examples**

```katlang
Coll(*xs) = xs
A = [[1, 2], [3, 4]]
Coll(A*)
Coll(A**)
Coll((A*)*)
Coll([[7]]*)
Coll([[7]]**)
Coll(([[7]]*)*)
Coll([[[7]]]***)
Coll([]**)
```
⇒ `S[L[L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]], L[L[7]], L[7], L[7], L[7], L[]]`

Stacked spread inside a loop step agrees: `Step(i, s) = i + 1, s + count(([[i, i]]**, (i, 7)*, ()*))` / `Step(0, 0).repeat(4)` is `(4, 16)`.

<a id="law-sup-05"></a>

### SUP-05 — A spread is a slot-level construct, not a value: legal only as a whole slot, as a spread operand, or as the fluent receiver

*C#-only by design: placement is parser territory.*

- A spread expression may appear only as a whole expression-list slot (a root or body row, a call argument, a group or list element, a definition-body slot, a selector slot such as `Data[Indexes*]`); as the operand of another spread (`E**`); or as the fluent receiver `E*.F(args)`, which lowers at parse time to the ordinary lexical call `F(E*, args)` with no structural member lookup (DOT).
- As a unary, binary or comparison operand, a spread is the parse error `MisplacedSpread`. A star before `[` is never a spread receiver: `A*[0]` is the multiplication `A * [0]` (SYN-11).
- Grouping changes the construct deliberately: `(E)*` is `E*` because a one-slot non-spread group is erased (SYN); `(E*)` is a capture (SUP-06), so `(A*).F` is `F((A*))`, one argument; `A[0]*` selects and then spreads; `(A*)[0]` captures and then selects.

**Qualifications**
- SYN-11 decides the syntactic role of a star (after a completed expression, a line-final star is classified by attachment: attached spreads and completes, detached multiplies; a star with a same-line operand multiplies whatever its spacing, and before any other same-line token it is a spread marker). SUP governs the resulting supply.
- `A*.count` is `count(A*)`, an `ArityMismatch` for `count(collection)` when `A` has several items; `(A*).count` counts one captured value (`3` for `A = (1, 2, 3)`, `2` for `A = [[1, 2], [3, 4]]`).
- `open A*, A` is rejected by open-form validation (`BadOpenForm`, MOD).
- With `A = 2` and `B = 3`, `A *` newline `B*, 0` rejects the right-hand spread as a multiplication operand (`MisplacedSpread`), while `A*` newline `B*, 0` is two spread rows. `Coll(A *)` is `InvalidSpreadMarker`.

**Examples**

```katlang
A = [[1, 2], [3, 4]]
Coll(*xs) = xs
Coll(A*)
[0, A*]
A*.Coll
(A)*.Coll
A[0]*,
(A*)[0]
```
⇒ `S[L[L[1, 2], L[3, 4]], L[0, L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]], L[L[1, 2], L[3, 4]], 1, 2, L[1, 2]]`

With `A = [1, 2]`, each of `A* + 1`, `1 < A*, 0`, `-A*, 0` and `A* == A*, 0` is `MisplacedSpread`. With `A = [[1, 2], [3, 4]]` and `B = [1, 0]`, `A[B*]` is `S[L[3, 4], L[1, 2]]`.

<a id="law-sup-06"></a>

### SUP-06 — Capture turns a supply into one canonical value: `()` for no items, the item itself for one, one sequence for several

- A parenthesized group survives as a capture exactly when its parentheses do something: it has two or more slots, or its single slot is a spread (`(A*)`). Every one-slot non-spread group is erased (SYN).
- A capture owns no scope (its free names belong to the enclosing algorithm, and declarations are not allowed inside it), evaluates its slots in the surrounding context in written order, once per reached slot until the first failure, and captures the supply into one value: zero items give `()`, one item gives that item unchanged, several give one sequence value of those items.
- Spreading a list removes its outer boundary. Capture preserves the items, including an inner list. `([7]*)` is `7`, `([]*)` is `()` and `([[7]]*)` is `L[7]`. A capture in value position has the emitted count of its value (VAL-08).
- Capture and collect are different operations on the same supply. Capture normalizes the grouping. `*xs` collects an exact list and never erases a singleton (VAR).
- A written capture can concatenate sequences (`(A*, B*)`). Multiple output rows and multi-selection also combine several items into one sequence when a value is required (VAL-06, VAL-07, SEQ-04). None of these operations joins text (VAL-02).

**Qualifications**
- `()` is the empty-sequence node, not a capture; `((1, 2))` is the pair itself and `(())` is `()`. The rule deciding which groups survive is C#-only; Lean sees only the resulting `.capture`.
- A list literal uses this same written order. Its result keeps the list boundary at every size ([SEQ-02](#law-seq-02)).
- A capture element is a value role for implicit-parameter lifting (PAR-07): with `A = x + 1`, `F = (A + 1, 2)` / `F(3)` is `(5, 2)` and `F = (A, 2)` / `F(3)` is `(4, 2)`.

**Examples**

```katlang
A = [1, 2, 3]
B = 4, 5
Coll(*xs) = xs
(A*)
(B*, 6)
(A*, B*)
([7]*)
([]*)
(A, B)
Coll(A*)
```
⇒ `S[S[1, 2, 3], S[4, 5, 6], S[1, 2, 3, 4, 5], 7, S[], S[L[1, 2, 3], S[4, 5]], L[1, 2, 3]]`

The last two rows differ from those above: `(A, B)` keeps both values whole, and the same spread becomes a sequence under capture (`(A*)`) but a list under collect (`Coll(A*)`). `(tick(), tick(), (), tock())` gives `(1, 2, (), 1)`: written order, the `()` slot visible, each slot evaluated once. With `A = x + 1`, `F = (x, 2)` / `F(5)` is `(5, 2)`: the capture's free `x` is `F`'s implicit parameter.

<a id="law-sup-07"></a>

### SUP-07 — A capture is a value, never an algorithm identity: no callable, no structural members, no open target

- A surviving capture ([SUP-06](#law-sup-06)) exposes none of its contents' callable identities ([ALG-02](#law-alg-02)).
- **Argument.** As a user-call argument it binds on the value channel only; calling the parameter is `NotAnAlgorithm`, and nothing inside the capture is evaluated to find that out (NEED-06). Evaluating the capture (a value demand) evaluates its elements, so an enclosed bare callable is demanded with zero arguments (CALL-05), unless the enclosing body infers its parameters, where a capture element's value role lifts a callable that requires arguments first (PAR-07).
- **Builtin slot.** In a builtin callback slot it has no callable identity, so the slot reports `NotAnAlgorithm` when the builtin needs to invoke it, exactly as a user parameter does. A loop's step is a `meta step` parameter (LOOP-01): a capture is no written invocation, so binding refuses it at once with `NotAnAlgorithm` ([CR-2](#law-cr-2)), before `repeat`'s count.
- **Receiver.** As a dot receiver it has no structural members: `(Obj*).V` and `(Obj, Obj).V` fall back lexically, passing the captured value as the leading argument (DOT, RES).
- **Open target.** It is never an `open` target (`BadOpenForm`).
- Brace blocks `{...}` are the opposite construct: every `AlgorithmExpr` carries algorithm identity whatever its parameter or row count (ALG-01), including a multi-row block `{a, b}` whose value equals the capture `(a, b)`.

**Qualifications**
- With `Call0(g) = g()`, `(1, 2, 3) == {1, 2, 3}` is `true` and `Call0({1, 2, 3})` is `(1, 2, 3)`, while `Call0((1, 2, 3))` is `NotAnAlgorithm`. With `Const = 5`, `Call0((Const)), Call0(Const), Call0({Const, Const})` gives `5, 5, (5, 5)`: the redundant group is erased and the block carries identity. In a builtin value slot a zero-declaration block is one value exactly like a capture: `count({1, 2, 3})` is `3`. A block additionally owns a scope, which a capture never does.
- A capture in callee position is reachable only from a host-built AST (Lean `captureCalleeIsAValueThunk`); source `(F, F)(1)` is `UnseparatedSameLineItem`. This shape is outside the source-reachable core (FORMAL-08).

**Examples**

```katlang
Apply(f) = f(9)
Call0(g) = g()
Inc(x) = x + 1
V(x) = 99
Obj = {
  public V = 7
  0
}
Apply(Inc)
Apply((Inc))
Call0({1, 2})
Obj.V
(Obj).V
(Obj*).V
(Obj, Obj).V
```
⇒ `S[10, 10, S[1, 2], 7, 7, 99, 99]`

The redundant group `(Inc)` / `(Obj)` is erased, so identity and members pass through it; the genuine captures `(Obj*)` and `(Obj, Obj)` fall back to the lexical `V`. Failures:

| Program | Result |
|---|---|
| `Apply((Inc, Inc))` at the root | `UnresolvedImplicitParams`: a capture element is a value role, so `Inc` lifts and the never-called root needs `x` (PAR-07) |
| `Probe(u) = Apply((Inc, Inc))` / `Probe(0)` | `NotAnAlgorithm`: `f(9)` projects the capture, which has no callable identity |
| `Id(v) = v` / `Probe(u) = Id((Inc, Inc))` / `Probe(0)` | `ArityMismatch`: a value demand of the capture demands the bare `Inc` with zero arguments (PAR-04, CALL-05) |
| `Call0((1, 2))`; `A = 1, 2` / `Apply((A*))`; `map([1, 2], (5, 6))` | `NotAnAlgorithm` |
| `open (M, M)` and `open (M*)` | `BadOpenForm` |

<a id="law-sup-08"></a>

### SUP-08 — A declaration's output-spreading marker changes no algorithm: every eligible call that resolves statically to a marked declaration is elaborated as its written-`*` counterpart

*C#-only by design: front-end elaboration, like Grace (PAR-06). Lean evaluates the inserted ordinary spreads and does not certify where they were inserted.*

- **The marker.** A declaration may carry one postfix `*` directly attached to its name or to its parameter list (`A* = x, y`, `A(x, y)* = x, y`; SYN-11, SYN-12), on every clause of a family or on none. The marker leaves the algorithm unchanged: its parameters, inference, body and result value stay the same.
- **Elaboration.** Every written, lifted or bare-forwarded call that the front end resolves statically, through transparent references, to that declaration is elaborated with the existing spread (SUP-02) wherever a written `*` supplies items: whole rows, argument slots of any callee and selector slots, list and multi-slot group elements, the operand of a written spread (`A(1, 2)*` is `A(1, 2)**`, SUP-04), and the receiver of an extension call. Every other value position keeps the call's one value: operator and comparison operands, selection receivers, receivers of intrinsic edges, and callees.
- **The counterpart.** A marked program IS the program with the markers removed and `*` written after each eligible call. That includes which references formula lifting turns into calls (PAR-07) and the order of inferred parameters (PAR-05); for a call that lifting creates, the counterpart writes `*` after the bare reference. Evaluation, call by need, caching and Lean's core are therefore unchanged.
- **What never spreads.** A read is not a call: a bare reference never spreads, and of a marked zero-parameter declaration only the explicit call `P()` does. Calls through a parameter, runtime-target aliases (FWD-04), `R.Algorithm(…)` and `R.Invoke()` routes, callbacks and loop iterations do not acquire the marker.
- **Aliases, carriers and wrappers.** A transparent alias inherits its target's marker. A transparent or runtime-target alias, an `.Algorithm` link that stays a calculation and a module holder cannot declare one (`OutputSpreadMarkerOnAlias`), and neither can a deconstruction target (`OutputSpreadMarkerOnDeconstructionTarget`). A structural forwarding carrier (`B* = { A }`, FWD-03) may carry its own marker. An explicit wrapper (`W(x, y) = A(x, y)`) and a bare-forwarding body are declarations of their own: calls to them spread only if they are marked.
- **D1: a marked extension edge is the lowered call.** `A(x, y).F(3)`, with `A` marked and `.F` an extension call, is `F(A(x, y)*, 3)` from parameter detection onward, exactly what the written `A(x, y)*.F(3)` is (DOT-07). So `H = A(x, y).F(3)` infers `H(F, x, y)`. Every other dot edge keeps its receiver-first order (DOT-05).
- **D2: a lifted marked call ends the known argument positions.** A marked call that formula lifting creates makes the later argument positions unknown to the lifting roles exactly as a written spread does (PAR-07). Roles and spread slots are decided together, left to right, before signature selection, from static facts: a final signature, or own parameters that require an argument, decide a lift.
  - A bare reference to a marked declaration is a read (no spread, no role change) when the declaration has no required parameter of its own and nothing its rows reach can lift one. A value-role reference can lift when its callee requires a supplied argument, or is an open declaration that has a required parameter of its own or whose own rows can lift, decided the same way; a link stays conservative. Declarations that read only each other cannot lift.
  - Every other case is a selection result. At a bare marked reference it is the front-end error `OutputSpreadReferenceNeedsCall`, only where that selection would change a later builtin slot's role and whether its reference lifts. Where only inference decides, the error names both spellings: `P(…)` calls it and spreads the result, `{ P }` reads it as one value.
  - A declaration whose marker is refused gets no such error at its uses, including a transparent alias whose target is validly marked.
- **Timing.** A marked call in an argument or selector slot runs while the supply is formed, under [SUP-02](#law-sup-02) and [NEED-05](#law-need-05), before the arity check, whether or not the callee uses it, META positions included.

**Qualifications**
- There is no opt-out syntax. Parentheses are transparent (`(A(1, 2))` spreads). A block `{ A(1, 2) }`, a list `[A(1, 2)]` or a stored property supplies one enclosing value. The eligible call inside still spreads. The block or property captures the items by the ordinary output rules, and the list holds them as elements.
- Item positions and value positions differ: with `A(x, y)* = x, y`, `A(1, 2)[0]` is `1`, while `first(A(1, 2))` and `count(A(1, 2))` are `ArityMismatch`.
- A marked algorithm cannot be a loop step or a `meta` argument directly: `Fib(0, 1).repeat(10)` is `repeat(Fib(0, 1)*, 10)`. A marked loop step uses an unmarked wrapper.
- The same algorithm behaves differently by route: a statically resolved call spreads, and the same algorithm called through a parameter does not. Marking a public declaration changes every caller, importing code included.
- The spelling errors of the marker are SYN-12's. A detached or repeated marker still stands, and a family whose clauses disagree (`MixedOutputSpreadMarkers`) recovers marked, so a report at their uses is genuine.

**Examples**

```katlang
A(x, y)* = x, y
Add(x, y) = x + y
Add(A(1, 2)), [A(3, 4)], A(1, 2)[0]
```
⇒ `S[3, L[3, 4], 1]`

The unmarked `A(x, y) = x, y` with `Add(A(1, 2)*), [A(3, 4)*], A(1, 2)[0]` is the same program.

```katlang
R(a, b)* = range(a, b)
V = R(1, 3)
V == [1, 2, 3], V == (1, 2, 3)
```
⇒ `S[false, true]`

The call spreads the three elements of the range list into the output of `V`. Reading `V` gives one sequence value, `(1, 2, 3)`.

```katlang
A(x, y)* = x, y
Add3(a, b, c) = a + b + c
H = A(x, y).F(3)
H(Add3, 1, 2)
```
⇒ `6`

- `P* = 1, 2` / `C(*xs) = xs.count` / `C(P), C(P()), C({ P() }), C([P()])` gives `S[1, 2, 1, 1]`: the read, the block and the list each keep one value.
- With `Add(a, b) = a + b` and `Inc(x) = x + 1`: `Q = [[1, 2], 3]` / `P* = Q[0]` / `H = reduce(P, Add, Inc)` / `H(-3)` is `1`, because `P` can never gain a parameter and the bare `P` is a read. With `Q(x) = [[x]]` the same `H` is `OutputSpreadReferenceNeedsCall`.
- With the `A` and `Add` above: `B = A` / `Add(B(1, 2))` is `3`, and so is `B* = { A }` / `Add(B(1, 2))`; `B* = A` is `OutputSpreadMarkerOnAlias`; `Apply(f) = Add(f(1, 2))` / `Apply(A)` is `ArityMismatch`; `W(x, y) = A(x, y)` / `C(*xs) = xs.count` / `C(W(1, 2)), C(A(1, 2))` gives `S[1, 2]`.
- `a*, b = 1, 2` is `OutputSpreadMarkerOnDeconstructionTarget`, and `F(0)* = 1` / `F(n) = n` is `MixedOutputSpreadMarkers`.
- `D(x, y)* = x / y, y` / `FirstOf(a, b, c) = a` / `FirstOf(5, D(1, 0))` is `DivisionByZero`: a marked argument call runs although `FirstOf` never uses it.
- `Fib(a, b)* = b, a + b` / `Fib(0, 1).repeat(10)` is `ArityMismatch`; with the wrapper `F(a, b) = Fib(a, b)`, `F(0, 1).repeat(10)` is `S[55, 89]`.

## CALL — Calls, argument binding, and parameters

A written call forms its [supply](#sup--item-supply-slots-spread-and-capture) of [cells](#need--call-by-need-supplied-computations-demand-and-transport) in the caller's context ([NEED-05](#law-need-05)). [PAR-01](#law-par-01) describes how parameters use the VALUE and CALLABLE channels. A [zero-argument value demand](#law-call-05) asks a callable for its value with no argument supplied.

An **activation** records a body's parameter [bindings](#res--name-resolution-and-ownership) and binding context on entry. The body retains its lexical link to the context where it was declared. An **actual call** binds a supply and enters a body with a fresh activation. This includes a user call (even an explicit `F()`), a family's selected clause and each loop round. A forwarding carrier adds no call of its own ([FWD-03](#law-fwd-03)). A property read can enter a body and bind a collector to an empty slice while inheriting its declaring context ([PROP-08](#law-prop-08)).

An **inferring level** is a body with no written parameter list, whose parameters the front end infers (PAR-03 to PAR-08). A **closed level** is the own level of a written parameter list or a clause-branch body. A **formula** is a body that uses a reference inside an expression. For a body whose one written row is a bare reference see [bare forwarding](#law-fwd-02) and [aliases](#law-fwd-03).

<a id="law-call-01"></a>

### CALL-01 — Only the selected callee's signature governs a call

- For `f(args)`, use the one callable selected in [NEED-05](#law-need-05). Only its signature governs binding.
- Resolution never considers the number or shape of the arguments. KatLang has no overloading and no fallback to another callable of the same name.
- Failure to bind the supply is an evaluation-time error. A wrong count gives `ArityMismatch` even for a family (PAT-02, PAT-03). An unevaluated wrong-arity call is inert.
- An [alias](#law-fwd-03) leads to its target. A value-only runtime alias answers `A()` from its cell (FWD-04).
- Where invocation requires a callable, absence gives `NotAnAlgorithm`. Examples are a parameter bound only to a value, a number, a call result, or a list.

**Qualifications**
- This rule owns "no overloading; wrong arity is an evaluation-time error, and an unevaluated wrong-arity call is inert". RES-06 (identity and shadowing) and COLL-01 (the builtin signature inventory) point here. SYN-13 owns only the parser side: no parse counts arguments.
- For example, `F(g) = g(trace(1))` / `F(5)` is `NotAnAlgorithm`, and it traces nothing.
- Shadowing of prelude names is RES-06's rule. This rule says only that once a callee is selected, its signature alone decides binding.
- `load` is still recognized by spelling. That is a deliberate MOD carve-out, not a call (MOD-07).
- The redundant group `(F)(1)` is `F(1)`. `(a.b)(1)` is a call on the argumentless edge `a.b` (DOT-09, SYN-09). A structural member path carries the member's own callable, so `(Box.G)(3)` is the member call `Box.G(3)`. An edge resolved by lexical fallback or by the `.string` intrinsic is a computed value: `Inc(x) = x + 1` / `K(z) = (5.Inc)(1)` / `K(0)` is `NotAnAlgorithm`.

**Examples**

```katlang
if(x) = x + 1
Add(a, b) = a + b
Fam(0) = 0
Fam(n) = n
P = count(1, 2, 3)
Q = if(true, 1)
R = Add(1)
S = Fam(1, 2)
if(7), 7.if
```
⇒ `S[8, 8]`

The wrong-arity properties are never evaluated, so they are inert. The user `if` hides the builtin completely: `if(x) = x + 1` / `if(true, 2, 3)` is `ArityMismatch`.

For a family, use the cardinality step of [NEED-05](#law-need-05). `Pick(0, y) = y` / `Pick(x, y) = x` / `Pick(trace(1), trace(2), trace(3))` is `ArityMismatch` with an empty host log, and so is the call `Fam()` of a source family. `P(0, y) = y` / `P(x, 0) = x` / `P(1, 1)` is `NoMatchingBranch`.

<a id="law-call-02"></a>

### CALL-02 — How a user call binds the caller's supply

- Fixed, collecting, mixed and patterned user algorithms and clause families all use the direct call order of [NEED-05](#law-need-05). An argument list owns no scope.
- For a non-spread slot apply [SUP-01](#law-sup-01) and [NEED-01](#law-need-01). In particular, a whole parameter reference requires its binding even when the callee ignores the slot.
- For a spread use [SUP-02](#law-sup-02), with the cell transfers of [NEED-07](#law-need-07) for a known slice and [CR-11](#law-cr-11) for an argument view (`F(R.Arguments*)`).
- After cardinality is accepted, inspecting patterns (NEED-04) and the consumers the body executes ([CALL-06](#law-call-06)) determine first-demand order ([NEED-03](#law-need-03)). Later VALUE demands share the cell's completion ([NEED-02](#law-need-02)).
- A non-spread slot never disappears from the supply. A written argument whose expression has no output fails as that argument (`MissingOutput`) whenever its value is demanded; it is never treated as an omitted argument ([VAL-05](#law-val-05)).
- No callee shape receives a second, written-slot view of a slot.

**Qualifications**
- C# bounds the expanded supply under [RUN-03](#law-run-03) at the step specified in [NEED-05](#law-need-05).
- Prelude builtins use the same formation and cardinality steps. [CALL-03](#law-call-03) gives their demand order. Math functions, random functions and host operations follow the user-call rules.
- Suspension under [NEED-01](#law-need-01) delays evaluation, including later lookups in the retained environment ([NEED-10](#law-need-10)). Static validation still checks unused arguments ([NEED-05](#law-need-05)), including undeclared names in a closed body and ambiguous open providers (RES-03). With `open A, B` both providing a public `X`, `F(p, q) = p` / `F(trace(1), X)` and `F(trace(1), X + 0)` are both `AmbiguousOpen` before anything runs.

**Examples**

```katlang
F(a, b, c, d) = a * 1000 + b * 100 + c * 10 + d
P = 2, 3
F(trace(1), trace(P)*, trace(4))
```
⇒ `1234`

The host log is `[trace(S[2, 3]), trace(1), trace(4)]`: the spread slot runs while the supply is formed, then the body demands `a`, `b`, `c` and `d` in its own order.

```katlang
K = 7
F(x) = {
  K = 100
  x
}
F(K)
```
⇒ `7`

A supplied computation runs in the caller's environment.

- `F(0, 0) = 100` / `F(x, y) = x + y` / `A = (0, 0)` / `F(A*)` gives `100`: the spread is expanded before clause selection.
- `Ignore(f) = 0` / `Ignore(trace(42))` gives `0` with an empty host log. `F(x, y) = y + x` / `F(trace(1), trace(2))` gives `3` with host log `[trace(2), trace(1)]`: demand order, not written order.
- `F(a, b) = a` / `F(trace(1), trace(2), trace(3))` is `ArityMismatch` with an empty host log.
- `F(x) = 7` / `F(trace(1), [trace(2) / 0]*)` is `DivisionByZero` after `[trace(2)]`: a required spread is formed, and fails, before the cardinality check, and the plain slot never runs.
- `Coll(*xs) = xs` / `Coll(), Coll(()), Coll([])` gives `S[L[], L[S[]], L[L[]]]`.

<a id="law-call-03"></a>

### CALL-03 — A builtin forms its supply like every call and decides which supplied cells it demands and in what order

- A builtin uses the written supply of [CALL-02](#law-call-02), including cell transport and explicit spreads ([NEED-01](#law-need-01), [SUP-02](#law-sup-02), [NEED-07](#law-need-07), [CR-11](#law-cr-11)). After the cardinality check ([NEED-05](#law-need-05)), its slot roles determine which cells it demands and in what order.
- **Which callables are builtins.** Math functions, their lowercase aliases, `random`/`randomInt` and host operations are C#-only prelude bindings that follow user-call rules (CALL-02, [Math members and host operations](../design/language-rules/ownership-and-lookup.md#math-members-host-operations-and-the-prelude-in-every-layer-audit-8)). Math wrappers demand arguments in parameter order and require each to be a number before demanding the next (`pow(trace('a'), trace(1))` is `TypeMismatch` after `[trace('a')]`). Random wrappers also check each bound's domain at that demand ([RAND-03](#law-rand-03), compare [COLL-09](#law-coll-09)). A host wrapper demands arguments in parameter order, reads each whole, then rejects a call reference or argument view at any depth before demanding the next. Only after all pass does it invoke the host ([RUN-05](#law-run-05)).
- **Non-sequence builtins** (`if`, `while`, `repeat`, `range`, `atoms`): the builtin demands its value slots (through CALL-05) or invokes its step slots in its own order, and makes no demand on a slot it does not select. Each value slot is demanded and validated before the next one is demanded: the `if` condition before any branch, and then only the selected branch (BOOL-05); `repeat`'s count only after inert `meta step` capture and the preparation in [CR-9](#law-cr-9) ([LOOP-01](#law-loop-01), [LOOP-05](#law-loop-05)); the `range` start before the stop.
- **Collection builtins** (a collection plus controls), each slot by the role its position has in the builtin's metadata:
  - a value slot, which is the collection and every value or whole-number control (`contains`'s `item`, `take`/`skip`'s `count`), is demanded once, when the builtin executes, the collection first (use [NEED-07](#law-need-07) for a retained slice and [CALL-05](#law-call-05) for a callable-shaped argument); its outcome, a value or a failure, is final and never retried ([NEED-02](#law-need-02), [CALL-06](#law-call-06)). Demanding a list completes every item (COLL-04). For the value slot `initial` in `reduce`, apply [HO-02](#law-ho-02).
  - the callback slot receives the supplied algorithm. Project it only for invocation. Empty input makes no callback request. A nonempty map or filter checks callability after obtaining the entire input (COLL-04, HO-02, HO-04, NEED-06). Missing callable identity gives `NotAnAlgorithm`.
  - each spread item takes the role of its destination, whether it arrives ready ([SUP-02](#law-sup-02)) or as a transferred cell ([NEED-07](#law-need-07), [CR-11](#law-cr-11)).
  - a surplus position (past the signature) makes an admitted supply fail the arity check before the builtin demands any ordinary slot.

**Qualifications**
- `tick` is a builtin with no slot (RUN-09).
- Laziness belongs to the resolved builtin identity: a user `if` or a parameter named `if` is an ordinary callee (RES-06), which demands what its own body and patterns demand (BOOL-05).
- In `if(true, Risky*)`, the branch choice cannot skip the spread. [SUP-02](#law-sup-02) requires `Risky` and the positions it opens during formation.
- The cardinality step of [NEED-05](#law-need-05) applies to builtins too. Thus `count(trace(1), trace(2))` and `map(trace(1), trace(2), trace(3))` are `ArityMismatch` with no host event, and `count(1 / 0, 2)` and `F(a) = a` / `F(1 / 0, 2)` are both `ArityMismatch`. For a formation failure under [SUP-02](#law-sup-02), `BadT = 1 + 'a'` / `take(1 / 0, BadT*)` is `TypeMismatch`.
- An undemanded slot reaches no limit. For a refusal during demand see [RUN-03](#law-run-03) and for the supply itself see [NEED-05](#law-need-05).

**Examples**

```katlang
range(trace(1), trace(3)*), if(trace(true), trace(10), trace(20)), take(trace([1, 2, 3]), trace(2)*)
```
⇒ `S[L[1, 2, 3], 10, L[1, 2]]`

The host log is `[trace(3), trace(1), trace(true), trace(10), trace(2), trace(L[1, 2, 3])]`: each call forms its spread first, then the builtin demands its value slots in its own order. A user callee forms its supply the same way: `F(a, b) = [a, b]` / `F(trace(1), trace(3)*)` gives `L[1, 3]` with host log `[trace(3), trace(1)]`.

Per-slot validation order:
- `pow('a', 1/0)` is `TypeMismatch` and `randomInt('a', 1/0)` is `TypeMismatch`: each rejects the first argument before demanding the second.
- `take('a', 1/0)` is `DivisionByZero`: the collection `'a'` is one item, and the `count` control is demanded next.
- `range('a', 1/0)` is `TypeMismatch`: `start` is validated before `stop` is demanded.
- `if('a', 1/0, 2)` is `TypeMismatch`: the condition is validated before any branch.
- `Inc(x) = x + 1` / `Inc(trace(1)).repeat(trace('a'))` is `TypeMismatch` with host log `[trace('a')]`. `pow(trace(2), trace('a'))` is `TypeMismatch` after `[trace(2), trace('a')]`.

Slot roles:
- `A = tock()` / `map([], A)` is `L[]` with no host event, and `L = L + 1` / `map([], L)` is `L[]`: a callback slot is never value-evaluated merely because it was supplied. `map([], 5)` is `L[]`, while `map([1], 5)` is `NotAnAlgorithm`.
- After supply formation and the arity check, `reduce` completes the collection, then evaluates `initial` once. Empty input returns that value without projecting the reducer. Otherwise the reducer runs in input order ([HO-02](#law-ho-02)). `reduce([], {x + y}, trace(1) / 0)` raises `DivisionByZero` after one `trace(1)`. `Pick(item, acc) = item` / `reduce([1, 2], Pick, 1 / 0)` raises `DivisionByZero` before any reducer call.
- `Bad = 1 / 0` / `take(Bad*)` is `DivisionByZero`, and so is `Bad = 1 / 0` / `reduce([], Bad*, 0)` at formation ([SUP-02](#law-sup-02)).

<a id="law-call-04"></a>

### CALL-04 — Arity counts supplied items, and a fixed parameter binds its item unchanged in every call form

- **Call arity** counts supplied arguments, one per [item](#law-sup-01) in the call's [supply of cells](#law-call-02). A signature's arity specifies the counts it accepts. A fixed signature requires exactly its top-level pattern count. With a top-level collector, the other patterns set the minimum ([VAR-02](#law-var-02)). Neither [element count nor output arity](#law-val-08) enters the check.
- A fixed parameter attaches one item's cell without demanding it ([NEED-04](#law-need-04)). Under [SEQ-03](#law-seq-03) its VALUE stays whole, even for `()` and `[]`.
- Within a call, only the caller's spread `v*`, a structural pattern parameter (PAT-06, PAT-08), or selection (`v[0], v[1]`) can supply several parameters from one value; a multi-selection `v[0, 1]` is one sequence value, so it supplies several only when spread (`v[0, 1]*`).
- A wrong supplied count gives `ArityMismatch` before the invocation demands any ordinary argument VALUE ([NEED-05](#law-need-05)). This holds for `F(v)`, the extension call `v.F` (DOT-03), a callback (HO-02) and a loop round (LOOP-02), including calls of a family (PAT-03). A failed spread stops formation before there is a count to check ([SUP-02](#law-sup-02)).

**Qualifications**
- A collecting parameter requires no item and a nested pattern requires one. VAR-01 and VAR-02 govern collector allocation.
- With `Add(x, y) = x + y` and `Inc(x) = x + 1`, `Add(1)` and `F(x, y) = x(y)` / `F(Inc)` both give `ArityMismatch`. `Inc` supplies one cell even if demanding its VALUE would fail. See [Arity error payloads](../design/language-rules/sequences-lists-and-calls.md#arity-error-payloads).

**Examples**

```katlang
Pair = 10, 20
Add(x, y) = x + y
Id(v) = v
Add(Pair*), Add(Pair[0], Pair[1]), Id(Pair), Id([1, 2]), Add(Pair[0, 1]*)
```
⇒ `S[30, 30, S[10, 20], L[1, 2], 30]`

A value's element count never fills parameters, in any call form: `Pair = 10, 20` / `Add(x, y) = x + y` / `Add(Pair)` is `ArityMismatch`, `Add(x, y) = x + y` / `(1, 2).Add` is `ArityMismatch`, and `Add(x, y) = x + y` / `map([(1, 2)], Add)` is `ArityMismatch`.

Compare cardinality with spread formation ([NEED-05](#law-need-05), [SUP-02](#law-sup-02)). `Add(x, y) = x + y` / `trace(1).Add(trace(2), trace(3))` is `ArityMismatch` with an empty host log, while `Add(x, y) = x + y` / `Add((1 / 0)*, trace(2), trace(3))` is the spread's `DivisionByZero`.

<a id="law-call-05"></a>

### CALL-05 — A zero-argument value demand is accepted exactly when an ordinary zero-argument call can bind the callable

- Several reads demand a callable's value with no arguments supplied: a bare reference in value position, a parameter read as a value whose supplied computation is a bare callable reference ([PAR-01](#law-par-01), [NEED-01](#law-need-01)), a builtin value slot (the `if` condition or branch, the `repeat` count, `atoms`, `range`, a collection argument), and the `.string` receiver.
- **Acceptance (user algorithms).** A demand of a user algorithm is accepted if and only if an ordinary call supplying zero arguments could bind it: the ordinary binder accepts the empty supply, that is, the minimum supplied item count is 0 (no top-level pattern, or only a top-level collector). A lone `F() = body` has zero patterns (PAT-01). For `F = body`, apply the same test to its completed signature after inference (PAR-03, PAR-07). An accepted demand evaluates through the ordinary binder against the empty supply.
- **Clause families.** Accept a bare VALUE demand exactly when a clause has top-level arity zero. Only then dispatch against the empty supply. Under [PAT-01](#law-pat-01), a lone `F()` defines an ordinary algorithm and a same-name group with `F()` beside another clause is refused. Thus a source family reaching bare demand gives `NoMatchingBranch` before dispatch. An explicit `Fam()` instead submits an empty supply to the family's cardinality check and gives `ArityMismatch` ([NEED-05](#law-need-05)).
- **Ordinary rejection report.** The callee body is never entered. The report depends on the demanded callable and on how the demand was written:
  - a user algorithm reached through a name, a parameter or a dot reference: `ArityMismatch` at the reference, reporting the true minimum supplied item count (a property reference also carries the property context);
  - a written brace block demanded as a value (`count({x + 1})`): `UnresolvedImplicitParams` over the block's own inferred parameters;
  - a block whose one row is a bare reference (`{ F }`, a structural forwarding carrier, FWD-03) has no signature of its own. Its demand follows the target’s ordinary contract, including a user algorithm’s `ArityMismatch`, a family’s `NoMatchingBranch`, a member path’s bare arity (`{ Lib.F }`) and a builtin’s own arity error. It never gives `UnresolvedImplicitParams` for the target’s parameters. A named alias delegates in the same way: `Inc(x) = x + 1` / `A = Inc` / `K(z) = count(A)` / `K(1)` is `ArityMismatch`. At the root, `count(A)` is a formula that lifts `x` instead, so it is `UnresolvedImplicitParams` (PAR-07);
  - a clause family, whatever the source: `NoMatchingBranch`. Only a host-built single-branch flat-binder family keeps an arity error. Source never produces one, because a single literal-free clause elaborates to a user algorithm (PAT-01).
- **Demanded `reduce` initializer.** After the input succeeds, `reduce` evaluates `initial` and reports `ArityMismatch` for the initial accumulator if this law rejects the zero-argument demand of a callable that declares at least one parameter name. Direct and dotted calls use the same rule.
  - Use the slot's original source, including after collector transfer. A written parameter's established failure takes precedence ([CALL-06](#law-call-06)). A transparent reference names its target. For an inline or named forwarding carrier, use its static VALUE target if available. Reporting never starts a runtime projection.
  - A source family's `NoMatchingBranch` stands. Failure while evaluating an accepted initializer propagates unchanged.
- **Collecting slots are not special ([VAR-03](#law-var-03)).** Collecting an argument makes no demand, and [NEED-07](#law-need-07) governs re-supply. Reading the collected list makes this zero-argument value demand of each element, with the rejection reports above, exactly as a fixed parameter's read does.
- **Builtins.** A builtin is not judged by this law; it keeps its own rejection: its arity error, or `tick`'s invocation-required `IllegalInEval` (RUN-09).
- **Invoking slots.** Callback and loop-step slots invoke the algorithm and never consult the law.

**Qualifications**
- Eligibility and the rejection report are all this law decides. Whether a bare demand reads the property cache, and why `A()` is fresh, is PROP's rule (PROP-04, PROP-06).
- [PAR-07](#law-par-07) uses the same acceptance test for lifting. A bare reference to a callable that accepts zero supplied arguments is never lifted, so a value use reaches this law and the cache. A lone bare reference in a non-root body follows the alias or bare-forwarding rules (FWD-02, FWD-03). `Only(*xs) = xs` / `A(xs) = Only` / `A(5)` is `L[5]`, the call `Only(xs)`. A callable that requires supplied arguments is still lifted where PAR-07 prescribes it.
- The `open` provider rule is deliberately stricter than this law: it asks for an empty effective parameter list, where this law asks whether a zero-argument call can bind the callable (Q-58). A collecting-only callable is therefore accepted here and refused as an `open` provider: an invocation may bind the collector to an empty supply, and `open` makes none ([MOD-04](#law-mod-04)).
- Only a host-built tree can exercise the accepting family arm ([FORMAL-08](#law-formal-08)).
- With `A = x + 1`, the bare root row `A` demands the value of `A` with no arguments and gives the callable's own `ArityMismatch` (Q-42). The root formula `A + 0` lifts `x` into the root (PAR-07) and gives `UnresolvedImplicitParams` on entry to that row (PAR-03).

**Examples**

```katlang
Only(*xs) = xs
Answer = 42
Only, Only(), count(Only), Answer, Answer()
```
⇒ `S[L[], L[], 0, 42, 42]`

`Answer() = 42` / `Answer, Answer()` gives `S[42, 42]` too: both declarations give `Answer` a zero-argument signature, so it can be read or called.

Rejected demands of user algorithms, each `ArityMismatch`:
- `Head(x, *rest) = x` / `Head` is `ArityMismatch`, reporting the minimum 1, and so are `Tail(*rest, z) = z` / `Tail` and `P((*xs)) = xs` / `P`: a structural pattern binds one supplied value, it never accepts none.
- `A = x` / `A` is `ArityMismatch`.
- `Inc(x) = x + 1` / `K(z) = if(true, Inc, 0)` / `K(1)` is `ArityMismatch`, at `Inc`. At the root, `Inc(x) = x + 1` / `if(true, Inc, 0)` is a formula whose `if` branch is a value role, so it lifts `x` into the root and is `UnresolvedImplicitParams` (PAR-07).
- `Inc(x) = x + 1` / `F(g) = g` / `F(Inc)` is `ArityMismatch`, at the argument `Inc`: the cell retains the original supplied computation.

The failure depends on what the slot demands.
- `Fam(0) = 0` / `Fam(n) = n` / `Fam` is `NoMatchingBranch`. So are `Fam(0) = 0` / `Fam(n) = n` / `K(z) = count(Fam)` / `K(1)`, and the same `K` with `if(true, Fam, 0)` or `Fam.string`. At the root those three are formulas: `Fam(0) = 0` / `Fam(n) = n` / `count(Fam)` lifts the family's nameable signature and is `UnresolvedImplicitParams`. Through a parameter, `Fam(0) = 0` / `Fam(n) = n` / `F(x) = x + 1` / `F(Fam)` is `NoMatchingBranch`, naming `Fam`.
- `Inc(x) = x + 1` / `K(z) = count({ Inc })` / `K(1)` is `ArityMismatch`, as for `count(Inc)`. `E(0) = 0` / `E(n) = n` / `K(z) = count({ E })` / `K(1)` is `NoMatchingBranch`, `K(z) = count({ count })` / `K(1)` is `ArityMismatch`, and the formula block `Inc(x) = x + 1` / `K(z) = count({ Inc + 0 })` / `K(1)` keeps `UnresolvedImplicitParams`, over its own inferred `x`.
- `Add(e, a) = e + a` / `Probe(unused) = reduce([1, 2], Add, { x + 1 })` / `Probe(0)` gives `ArityMismatch`. With `7` as `initial` it gives `10`. With `count({ x + 1 })` as the body of `Probe`, the same block gives `UnresolvedImplicitParams`.

An invoking slot does not demand: `Only(*xs) = xs.count` / `map([1, 2], Only)` is `L[1, 1]`.

<a id="law-call-06"></a>

### CALL-06 — Reading, sharing and invoking a supplied argument

A suspended argument runs once per cell, on first VALUE demand ([NEED-01](#law-need-01)). Forwarding and clause attempts share that cell ([NEED-08](#law-need-08), [NEED-04](#law-need-04)). Rereads reuse its success or failure without repeating effects or random draws ([NEED-02](#law-need-02)).

A raised failure ends the run ([RUN-07](#law-run-07)). [NEED-09](#law-need-09) covers overlap and cycles. [RUN-08](#law-run-08) lists exceptions to strict evaluation.

| Common use, including after forwarding | VALUE demand | Laws |
| --- | --- | --- |
| Value position | Yes when reached, including the intrinsic `.string` receiver and arguments to Math functions, random functions and host operations. | [PAR-01](#law-par-01), [DOT-08](#law-dot-08), [CALL-03](#law-call-03) |
| Builtin value slot | The builtin chooses which slots to demand and in what order. It reads parameters through their cells. | [CALL-03](#law-call-03), [HO-04](#law-ho-04) |
| Plain binding (non-repeated), transport, forwarding or collecting | None. | [NEED-01](#law-need-01), [NEED-04](#law-need-04), [VAR-03](#law-var-03) |
| Collector | Materialization demands every top-level item in order. `count`, `first`, `last`, `take` and postfix selection use a retained slice directly. | [NEED-07](#law-need-07) |
| Pattern inspection | Literal and structural patterns demand inspected slots. Each inspected ordinary list completes before matching. In clause families, attempted patterns and the selected body determine demand. | [NEED-04](#law-need-04), [PAT-07](#law-pat-07) |
| CALLABLE projection or structural navigation (`o.X`) | None on this cell. Runtime projection may demand others. Projection failure propagates unchanged, never as absence. | [NEED-06](#law-need-06), [DOT-02](#law-dot-02) |
| Invocation through a parameter | `f(x)`, `f()` and invoking builtin slots call afresh. Invocation never reads, repairs or replaces the slot's VALUE outcome. | [PAR-01](#law-par-01), [NEED-06](#law-need-06) |

META capture is inert ([CR-2](#law-cr-2)). Obtaining `R.Arguments` reads `R` without demanding the captured call's VALUE ([CR-8](#law-cr-8)). Counting the view ([CR-10](#law-cr-10)) or spreading it into a supply ([CR-11](#law-cr-11)) may resolve the route and run spreads. Preparation demands no ordinary argument VALUE ([CR-9](#law-cr-9)). `R.Arguments[i]`, `first` and `last` demand only the selected cell ([CR-10](#law-cr-10)). The original VALUE demand, each fresh `R.Invoke()` and the distinct rebuilt plan `R.Algorithm(R.Arguments*)` share argument cells ([CR-5](#law-cr-5), [CR-3](#law-cr-3)).

**Qualifications**

- When a builtin demands VALUE, a written parameter's established failure keeps its kind and origin and takes precedence over the independent CALLABLE channel's signature.
- Separate computations naming one property have distinct cells. Property reads use the binding's entry ([PROP-04](#law-prop-04)). A cell can retain a failure that creates no property entry ([NEED-10](#law-need-10)). [PROP-06](#law-prop-06) and [PROP-09](#law-prop-09) govern publication and re-entry. `Bad = trace(1) / 0` / `I(f) = 0` / `I(Bad), I(Bad)` gives `S[0, 0]` without tracing.
- For `Div(a) = 1 / a`, `0.Div` and `Div(0)` are suspended arguments without callable identity. Neither runs when unused ([ALG-02](#law-alg-02), [DOT-09](#law-dot-09)).
- Binding checks repeated names in written order. The first occurrence chooses the comparison. Compare callable identities without VALUE demand, or demand and compare counted VALUEs for value-only arguments. Reject a mixed pair before demanding the later VALUE ([NEED-04](#law-need-04), [PAT-09](#law-pat-09)). With `Bad = trace(1) / 0` and `Q(x, x) = x`, `Q(Bad(), 7)` and `Q(7, Bad())` each give `DivisionByZero` after one trace. `Q(Bad, 7)` gives `TypeMismatch` without tracing.
- With `NoOut = { X = 1 }` and `F(a) = sum(a)`, both `F(NoOut)` and `sum(NoOut)` propagate [`MissingOutput` from `NoOut`](../design/language-rules/evaluator-and-hosting.md#blame-for-an-output-less-written-argument).

**Examples**

```katlang
Bad = 1 / 0
Ignore(f) = 0
Ignore(Bad), Ignore({ 1 / 0 }), Ignore(1 / 0)
```
⇒ `S[0, 0, 0]`

```katlang
B = tick()
ThenRead(f) = f(), f, f(), f
ThenRead(B)
```
⇒ `S[1, 1, 2, 1]`

Each `f()` runs `B` afresh. The first call finds `B`'s entry empty and establishes it ([PROP-06](#law-prop-06)). Reading `f` demands the cell once through `B`'s entry and reuses that value. No invocation reads or replaces the cell's outcome.

At most once:
- `Bad = trace(1) / 0` / `F(v) = v` / `F(Bad)` is `DivisionByZero` with host log `[trace(1)]`.
- `B = if(tock() < 2, 1 / 0, tock())` / `Pair(x) = x, x` / `Pair(B), B` is `DivisionByZero` with host log `[tock#1]`: one parameter never has two values.
- `Bad = trace(1) / 0` / `I(f) = f` / `K2(f) = I(f) + I(f) + 1 / 0` / `K2(K2(K2(Bad)))` traces once.
- `F(x) = x, x` / `F(tick())` is `S[1, 1]` after one tick.
- `G(a) = a + a` / `R(meta c) = c.Invoke(), c.Invoke()` / `R(G(tock()))` is `S[2, 2]` after one `tock`: two executions over one sticky supply.

Only a demand runs a slot:
- `Plus(f, x) = f + x` / `Plus({x + 1}, 5)` is `UnresolvedImplicitParams`, and so is `Show(v) = v.string` / `Show({x + 1})`: a callable read as a value reports what the written argument raises.
- `Bad = 1 / 0` / `Coll(*xs) = 0` / `Coll(Bad)` gives `0`, `Div(a) = 1 / a` / `F(x, y) = x` / `F(1, 0.Div), F(1, Div(0))` gives `S[1, 1]`, and `F(x, y) = x` / `F(1, {})` gives `1`.

With a computation that reaches a resource limit, `Use(x) = 0` and `Use(x) = if(false, x, 0)` and a forwarding `Keep(w) = 5` / `Use(x) = Keep(x)` never reach it, while `Use(x) = x` (or `x, x`, `x.string`, `sum([x])`) reaches it and nothing after it runs. With `G(x, y) = y + x`, a failing `x` beside a limit-reaching `y` is the limit: `y` is demanded first, its limit ends the run, and `x` never runs.

<a id="law-par-01"></a>

### PAR-01 — A parameter binds on the value channel, the algorithm channel, or both, and owns its name on every channel

- An ordinary user parameter binds the supplied cell ([NEED-01](#law-need-01)). Its VALUE and CALLABLE (algorithm) channels are independent. [ALG-02](#law-alg-02) determines when the latter is available.
- **Value position.** Reading a parameter in value position demands its VALUE. It never invokes the CALLABLE channel. [NEED-01](#law-need-01) governs a suspended argument's first demand and [NEED-02](#law-need-02) reuse, including failure. The selective observers of [NEED-07](#law-need-07) can use a retained slice instead of reading its VALUE.
- A parameter in call position (`g(...)`, dot fallback `x.g`, an invoking builtin slot) uses only the CALLABLE (algorithm) channel; projecting it never demands the parameter's own VALUE but can demand a runtime projection's receiver (NEED-06, CR-16). A binding without callable identity is `NotAnAlgorithm`, reported when an invocation needs it. For transport of this binding see [NEED-01](#law-need-01) and [NEED-08](#law-need-08).
- **META parameters.** A parameter declared `meta name` (only a plain, fixed name written once at the top level of an ordinary explicit parameter list, otherwise the front-end `InvalidMetaParameter`, with host-built cases as in CR-1 and FORMAL-08) binds neither of its argument's channels. After the cardinality check, when written-order inspection reaches it (an earlier inspecting pattern's failure wins, PAT-10), it reifies the supplied cell's invocation plan, evaluating nothing, and binds one Ready cell whose VALUE is the run-scoped call reference (VAL-01) and which has no CALLABLE. Only a written invocation is capturable (a call through a name, parameter or argumentless path, or an argument-bearing dot edge); any other argument, a Ready reference included, is `NotAnAlgorithm` ([CR-2](#law-cr-2)). The builtins `while(meta step)` and `repeat(meta step, count)` bind their step the same way (LOOP-01). Formula lifting gives callers an ordinary binding of the name, and a callable alias keeps its target's META mode.
- Every binding site shadows the callee's parameter names out of all inherited tiers: the supplied-cell (need) tier and the value tier. A parameter that is unusable in the requested position therefore never falls through to a same-named binding of the caller.
- Names the callee does not bind keep the meaning their declaration's own lexical chain gives them (RES-07): shadowing removes only the callee's parameter names from the inherited tiers, and a callee's body never resolves a name against the caller's environment.

**Qualifications**
- Clause-family binders keep both channels of their cells. Binding demands only what the patterns inspect (NEED-04). In [PAT-07](#law-pat-07), `Inc` has a value role in both calls to `App` (PAR-07). The closed wrapper has no `x` to supply, so `App` receives `Inc` as a callable. The inferring root lifts `Inc` and reports `UnresolvedImplicitParams` for the missing `x`.
- Callback parameters bind the cells the builtin supplies: each element is a Ready VALUE with no CALLABLE identity, and a `reduce` accumulator is a ready VALUE-only cell with no CALLABLE identity, invocation plan or retained slice (HO-02).
- An invoking builtin slot reads a forwarded parameter's algorithm channel (HO-04).
- An explicit call `g()` re-runs the algorithm and never reads or reuses the VALUE outcome of the parameter's cell (PROP-06).

**Examples**

```katlang
K = 3
Inc(x) = x + 1
Both(g) = g + g()
Call(f) = f(10)
Both(K), Call(Inc), Call({ x * 2 })
```
⇒ `S[6, 11, 20]`

```katlang
Inc(x) = x + 1
Apply(f) = {
    Inner(f) = f(2)
    Inner(5)
}
Apply(Inc)
```
⇒ `NotAnAlgorithm`

`Inner`'s value-only `f` hides `Apply`'s callable `f`.

`y = 100` / `G(o) = o + y` / `H(y) = G(5)` / `H(1)` gives `105`: `H`'s parameter never reaches `G`'s `y`. `Pick(k) = if(k, {trace(1)}, {trace(2)})` / `Apply(f) = f()` / `Apply(Pick(true))` is `NotAnAlgorithm` with no host event: a call result carries no callable identity ([ALG-02](#law-alg-02)), and projection demands no VALUE ([NEED-06](#law-need-06)), so `Pick(true)` never runs.

<a id="law-par-02"></a>

### PAR-02 — (retired: merged into RES-07)

<a id="law-par-03"></a>

### PAR-03 — A promoted free name belongs to the outermost inferring level whose own rows use it

*C#-only for the inference pass and determination of each row's inputs. Lean models the promotion test on a supplied environment (FORMAL-02) and the timing of missing inputs given `RootRowInputs` (`missingRootInputsWith`).*

- **Promotion.** [RES-04](#law-res-04) decides whether a free name becomes an input. Casing makes no difference.
- "Inferred parameter" here and "implicit parameter" in RES and `UnresolvedImplicitParams` mean the same thing.
- **Ownership.** Each property body and each brace block is its own level. Ownership is claimed top-down:
  - An inferring level claims the free names in its own output rows and assignment-deconstruction right-hand sides (VAR-06). Its call arguments, captures, list items, operands and dot receivers count. Nested brace blocks and property bodies have their own rows.
  - A nested level captures a name already claimed by an ancestor. A name used only in the nested level belongs there.
  - Infer inputs within the separate regions of inline `open` targets ([MOD-06](#law-mod-06)) and loaded modules ([MOD-08](#law-mod-08)). A module keeps those inputs at every load site.
- **Closed levels.** A body without a written list infers unless it is a clause branch. A written list, even an empty one, or a branch head closes only its own level ([PAR-04](#law-par-04), PAT-04).
- **Member paths.** [FWD-04](#law-fwd-04) explains why the lone runtime member reference `A = b.C` can leave `A` parameterless even when `A = b.C + 0` would infer `C`.
- **Self-dependent inference.** Whether a name is an input can depend on the aliases, `open` providers and members that inference itself decides. When such a decision depends on its own answer with no well-founded reason (two consistent answers, none, or one reachable only through a self-read), the body is the front-end error `SelfDependentInferredParameters`. See [Static structure queries](../design/language-rules/ownership-and-lookup.md#static-structure-queries-alias-unify-1-b3-octobernovember-2026) for the report. The verdict never depends on declaration or traversal order. A decision whose answer does not actually depend on the unknown is decided, so as little as possible is rejected. An explicit parameter list closes the body, which is the way out. The rejected unit is never evaluated. [PAR-08](#law-par-08) covers the same error during joint signature selection.
- **A missing root input.** The program root is never called, so an inferred root input has no value. A run with a missing root input fails without returning any output.
  - **If any output row requires a missing input**, run the preceding rows in written order (Q-42). Their effects stand and an earlier failure ends the run. On entry to the first requiring row, report `UnresolvedImplicitParams` for [that row's inputs](../design/language-rules/evaluator-and-hosting.md#missing-root-inputs-follow-output-row-order-q-42-2026-11-28) alone, before evaluating it.
  - **If no output row requires any missing input**, report `UnresolvedImplicitParams` for the whole root before the first output row. An assignment right-hand side counts for root inference (VAR-06) and contributes no output row. It stays unevaluated when unused. A host-built root supplies no row requirements and gets the same report if it requires an argument (FORMAL-08).
  - **What a row requires.** A row requires a root input when its elaboration reads it. The row writes the name; formula lifting synthesized a call into the row whose argument is the input (PAR-07); a block written in the row captures it; or a declaration the row names captures it, directly or through other declarations. Such a declaration is a property that reads the root's input instead of owning one, a target of an assignment deconstruction whose right-hand side reads it (VAR-06), or a member reached by a path, an `open` or an alias. This is the requirement that makes a property local-only (RES-08): a row requires an input exactly when a property declared at the root with that elaborated row as its body would. It follows the binding, never the spelling, so a nested owner's own parameter of the same name is not a root input.
  - **The unit is the output row.** Each top-level output expression of the root is a row, whether rows share a line or not. Inside a row the requirement does not depend on what would be evaluated: a row that requires a missing input is refused on entry, even when it is the only row. So `(1 / 0) + x` reports `x`, and an unselected `if` branch, a short-circuited operand and an argument its callee never reads require their inputs all the same (PAR-07's laziness-blind role).
  - A root whose signature accepts the empty supply binds it and runs. A parameterized block in a row is not a root input: it fails at its own value demand, after earlier rows, with its own inferred parameters (CALL-05).
  - **Bare name and formula (Q-42).** Under [PAR-07](#law-par-07)'s root clause, `A = x + 1` / `A` reaches `A`'s own zero-argument demand and gives `ArityMismatch` (CALL-05). In `A = x + 1` / `A + 0` the formula lifts `x` into the root, so entry to that row gives `UnresolvedImplicitParams`. Earlier rows run in either case.

**Qualifications**
- Promotion of a free name is transparent through call arguments and captures. Lifting follows the immediate role ([PAR-07](#law-par-07)). A bare reference filling a whole argument of an ordinary user algorithm stays bare. A formula capture element and a clause-family argument have value roles. With `Inc(x) = x + 1`, `G = (Inc, 0)` lifts `Inc`, so `G(4)` gives `S[5, 0]`.
- An ambiguous written use gives `AmbiguousOpen` ([RES-03](#law-res-03), [RES-04](#law-res-04)).

**Examples**

```katlang
Tax = price * 0.2
Scale = values.map{n * factor}, factor
Apply(f) = f(4)
Tax(50), Scale([1, 2], 10), Apply({ x + 1 })
```
⇒ `S[10.0, S[L[10, 20], 10], 5]`

```katlang
Outer = {
  Mid = {
    Inner = z + 1
    Inner + z
  }
  Mid(5)
}
Outer
```
⇒ `11`

`Mid` claims `z` and `Inner` captures it.

```katlang
L = { public m = P.R }
L2 = { public n = { public m = 1 } }
P = {
    public R = C
    C = {
        open L
        public n = 1
        m
    }
    N = {
        open L2
        public S = n
        0
    }
    R.n + N.S.m
}
5
```
⇒ `SelfDependentInferredParameters`

`m` is an input of `P` exactly when `n` is, and `n` exactly when `m` is not, so the decision has no answer.

- `Scale = values.map{n * factor}` / `Scale([1, 2], 10)` is `ArityMismatch`: `factor` belongs to the block.
- `Id(v) = v` / `F = Id(q + 1), (r, 2)` / `F(5, 7)` gives `S[6, S[7, 2]]`: free names inside call arguments and captures belong to `F`.
- `x + 1` is `UnresolvedImplicitParams`. `trace(1), x + 1` is too, after the one host event `trace(1)`, while `x + 1, trace(1)` has an empty host log. `trace(1), {z}` is `UnresolvedImplicitParams` after `trace(1)` as well, for another reason: `z` is the block's own parameter, and the block fails at its value demand (CALL-05).
- `A = x + 1` / `1 / 0` / `A + 0` is `DivisionByZero`: the division's row requires no input and comes first. `A = x + 1` / `A + 0` / `1 / 0` is `UnresolvedImplicitParams` for `x` at `A + 0`, and the division is never reached.
- `A = x + 1` / `trace(1)` / `A + 0` makes exactly the host call `trace(1)` and then fails with `UnresolvedImplicitParams`; no output is returned. With the last row `A` it is `ArityMismatch` at the bare reference, after the same host call. With the last row `(1 / 0) + x` it is `UnresolvedImplicitParams` for `x` and not the division. `A = x + 1` / `B = A + 0` / `B(4)` is `5`.
- `x + 1` / `y + 2` reports `x` alone. `A = x + 1` / `A` / `1 / 0` / `x` reports `x` at the row `A`: the last row makes `x` the root's input, so `A` reads it instead of owning it. `F(x) = x + 1` / `F(2)` / `1 / 0` / `x` is `DivisionByZero`, because `F`'s `x` is its own. `a, b = x` / `trace(1)` is `UnresolvedImplicitParams` with an empty host log, since no output row requires `x`; with a third row `a` it fails at that row, after `trace(1)`.

<a id="law-par-04"></a>

### PAR-04 — An explicit parameter list is closed for its own level: nothing is inferred there, and forwarding never adds a parameter to it

*C#-only by design.*

- A written list `F(p1, …) = body` specifies all of F's own inputs. `F() = body` specifies zero (PAT-01). A clause branch's head likewise specifies all its inputs (PAT-04). Nested levels without their own lists or branch heads still infer ([PAR-03](#law-par-03)).
- **Why an empty list is written.** Writing `()` lets an author declare that gaining an input would be a bug. In an inferring definition a misspelled dependency becomes a parameter (PAR-03) and can propagate into inferring formulas that read it (PAR-07). Under `()` it is `UndeclaredIdentifier` at the misspelling.
- **Nothing is added to a closed list.** The consequence depends on the use.
  - **Undeclared name.** An unbound free name gives the front-end error `UndeclaredIdentifier` even in an unused definition. This includes a dot fallback name only when selection of the fallback is certain ([DOT-05](#law-dot-05)). [MOD-10](#law-mod-10) determines when the verdict is available in a deferred unit. A fixed absence is reported before selection at the name's first certain use, a missing fallback included. A name that an enclosing inferred list may gain waits.
  - **Invalid bare forwarding.** A closed lone row must satisfy [FWD-02](#law-fwd-02). An incompatible or missing required supplier gives `UnforwardableParameter`. An unnameable clause family gives `UnforwardableCallable`. [RUN-04](#law-run-04) applies even if `F` is never called.
  - **Resolved callable in a formula.** [PAR-07](#law-par-07) can lift a value-role reference using existing parameter bindings, including accessible enclosing ones. If they cannot supply the call, the reference stays bare. Its zero-argument VALUE demand can fail only when it executes (CALL-05, NEED-05), even in a strict Math argument. An uncalled definition, unselected branch or unused argument avoids that demand unless a spread requires it during supply formation (NEED-07).
- A target whose entire list is one top-level collector accepts zero arguments, so a formula never lifts it. A closed lone row can still supply that collector by name ([FWD-02](#law-fwd-02)).

**Qualifications**
- Visible properties and enclosing parameters remain available. `x = 10` / `F(y) = y + x` / `F(2)` gives `12`. In `Invoice(amount) = { Total() = amount ⏎ Total() }` / `Invoice(7)`, `Total` takes no input of its own and reads `amount` from the enclosing call, giving `7`. In `P() = { Q = z + 1 ⏎ Q(5) }` / `P`, `Q` infers its own input and the result is `6`.
- Grace on the closed level itself is an error (PAR-06).
- In a closed formula no position statically rejects a blocked lift: `Speed = distance / time` / `Q(m) = m * Speed` / `1` gives `1`, `Speed = distance / time` / `Q(m) = abs(Speed)` / `1` gives `1`, and each fails only if its demand executes. Even an eager condition, `A = x + 1` / `K(y) = if(abs(A) > 0, 1, 2)` / `1`, gives `1` until `K` is called.

**Examples**

```katlang
Speed = distance / time
KE(mass, distance, time) = mass * Speed ^ 2 / 2
KE(2, 10, 5)
```
⇒ `4`

`distance` and `time` are handed on by name.

```katlang
F(y) = {
  G = z + y
  G(5)
}
F(2)
```
⇒ `7`

The nested `G` still infers `z`.

```katlang
BasePrice = 100
UnitPrice() = BasePrice + 5
PairPrice = UnitPrice + UnitPrice
PairPrice
```
⇒ `210`

With `BasePrce` in place of `BasePrice` in the body of `UnitPrice`, the program is `UndeclaredIdentifier` at the misspelling, even if `UnitPrice` is never used. Written without the list, `UnitPrice = BasePrce + 5` infers `BasePrce`, and so does `PairPrice`: with no such binding in scope the misspelling is a parameter of both.

- `F(x) = x + y` / `F(1)` is `UndeclaredIdentifier`.
- `Inc(x) = x + 1` / `A() = Inc` / `A()` is `UnforwardableParameter`: the empty list has no parameter named `x`, and none is added (FWD-02), while `Inc(x) = x + 1` / `A = Inc` / `A(4)` gives `5` through the transparent alias (FWD-03). `Inc(x) = x + 1` / `K() = Inc + 1` / `1` gives `1`, and reading `K` is `ArityMismatch`, at `Inc`.
- `Speed = distance / time` / `KE(m, d, t) = m * Speed ^ 2 / 2` / `KE(2, 10, 5)` is `ArityMismatch`, at run time.
- `A = q + 1` / `F(x) = Math.Abs(A)` / `F(7)` is `ArityMismatch`, raised when `Math.Abs` demands its argument; `A = q + 1` / `F(x) = trace(x) + Math.Abs(A)` / `F(7)` traces `7` first, `A = q + 1` / `F(x) = if(true, 0, Math.Abs(A))` / `F(7)` gives `0`, and with no call of `F` the program is valid.
- `Cnt(*ys) = ys.count` / `H(k) = abs(Cnt) + k` / `H(5)` gives `5`: `Cnt` accepts zero supplied arguments, so it is no forwarding candidate.
- `A(x) = x + 1` / `F(a) = if(true, a, A*)` / `F(5)` is `ArityMismatch`, while `A(x) = x + 1` / `F(a) = if(true, a, A)` / `F(5)` gives `5`, and `A(x) = x + 1` / `Ignore(v) = 1` / `G(a) = Ignore(A*)` / `G(5)` is `ArityMismatch`.
- A closed formula adds nothing and renames nothing either: `F(q) = q * 2` / `A(p) = F + 1` / `A(5)` is `ArityMismatch` at run time, and so is `F(q) = q * 2` / `A(p) = abs(F)` / `A(5)` in a strict Math position, while `F(p) = p * 2` / `A(p) = F + 1` / `A(5)` gives `11`.

```katlang
A = y + 1
G = {
  F(x) = Math.Abs(A)
  F(1) + y
}
G(10)
```
⇒ `21`

A `y` written in the closed `F` already denotes `G`'s inferred `y`, so forwarding reuses it and `F`'s list stays `(x)`. The lone row `F(x) = A` is bare forwarding, which reuses the same `y` by name and leaves `F`'s own `x` unused, with the same result.

<a id="law-par-05"></a>

### PAR-05 — An inferred signature lists the level's own names by first semantic occurrence, followed by the names it forwards

*C#-only by design.*

- Build the inferred list in two parts. They never interleave.
- **Own names** start in order of first semantic occurrence. Read rows in written order, counting each hoisted deconstruction right-hand side at its written position.
  - A call contributes its callee and then its arguments. The direct call `t(a)` infers `(t, a)`.
  - A dot edge contributes its receiver, the member name if fallback may be selected, then its arguments ([DOT-05](#law-dot-05), DOT-04). Thus `a.t(b)` infers `(a, t, b)` regardless of the runtime argument order.
  - Apply Grace to these names alone ([PAR-06](#law-par-06)).
- **Lifted names** follow in order of first callee reference and each callee's parameter order. Skip any name already present or supplied by an enclosing parameter ([PAR-07](#law-par-07)).
- **Deduplication.** Keep the first occurrence of each new name, whether repeated within one pattern, across groups or across callees. In a formula `D` that lifts `P`, `P(x, x, x)` lifts one `x`, `P((x, a), x)` lifts `(x, a)`, `P(x, (x, a))` lifts `x, a`, and `P((x, x))` gives `D(x)`, never `D(x, x)`.
- **Pattern shape.** A group contributes only its new binders. A sequence group reduced to one non-collecting item contributes that item directly because the singleton `(x)` is invalid (PAT-06). A list group keeps its brackets. A group with no new binder adds nothing. [FWD-02](#law-fwd-02) rebuilds the callee's full groups at the call.
- **`meta`.** A callee's `meta` capture lifts as an ordinary binding of the same name, which transports its supplied cell into the callee's META slot (CR-1).
- **Lone rows.** An alias infers nothing: it has no signature of its own, and a transparent reference's or carrier's callable signature is its target's (FWD-03). Bare forwarding keeps its written list. A destination callable's parameter order never reorders an explicit source list: `F(y, x) = y - x` / `G(x, y) = F` keeps `G(x, y)` and supplies `F(y, x)` by name.

**Qualifications**
- The signatures of a recursive group are completed simultaneously by this same law (PAR-08).

**Examples**

```katlang
Divide = y / x
A = x - y
F = A - z
K = a.t(b)
Divide(10, 2), F(1, 10, 3), K(7, { x + y }, 1)
```
⇒ `S[5, 6, 8]`

`Divide` is `(y, x)`, `F` is `(z, x, y)` (own `z` first, then the lifted `x, y`), and `K` is `(a, t, b)`.

```katlang
P((x, x)) = x
Some = [P][0]
Some(7), Some([7]), Some((7, 8))
```
⇒ `S[7, L[7], S[7, 8]]`

`Some` infers `Some(x)` and calls `P((x, x))`, so `Some(v)` is the written `Some(x) = [P((x, x))][0]` for every `v`.

```katlang
P = x * 2
R = y * 3
F = {
  a, b = P, 10
  R + a + b
}
F(1, 2)
```
⇒ `18`

- `A = x + 1` / `F = A + x * 10` / `F(2)` gives `23`: a name that is both own and lifted is one parameter.
- `P([x, x]) = x` / `Some = [P][0]` / `Some([7])` gives `7`: `Some([x])` calls `P([x, x])`. `P([x, x]) = x` / `Some = [P][0]` / `Some(7)` is `TypeMismatch`, and `P([x, x]) = x` / `Some = [P][0]` / `Some([7, 8])` is `ArityMismatch`.
- An alias is not inferred at all: `P((x, x)) = x` / `Some = P` / `Some((7, 7))` gives `7`, and `P((x, x)) = x` / `Some = P` / `Some(7)` is `TypeMismatch`, the kind mismatch of `P(7)`.

<a id="law-par-06"></a>

### PAR-06 — Grace `~` moves the OWN inferred parameters of the owner whose rows contain it; saturation is never an error

*C#-only by design.*

- Each Grace marker attaches directly to one bare-name occurrence (SYN-12) and requests one adjacent exchange.
- **Owner.** Use the innermost algorithm level whose written rows contain the occurrence (root, property body, brace block or clause branch). Follow operators, calls and arguments, dot edges, captures, lists and redundant groups within that level. Hoisting a deconstruction leaves its right-hand side with the same owner. A nested property or brace block has its own level, even inside a clause branch.
- **Eligibility.** The owner must promote the marked occurrence to one of its own inferred parameters. Otherwise the marker gives `InvalidGraceMarker`. This excludes explicit parameters, branch binders, enclosing parameters, visible properties, builtins, opened names, structural members, intrinsic edges (`.string`, `.Invoke`, `.Arguments`, `.Algorithm`) and every occurrence on a closed level (PAT-04). Grace in a clause-head pattern is a pattern-grammar error.
- **Weights.** `~x` weighs −1 and `x~` weighs +1. Add all markers on all occurrences of the same name in one owner as unbounded integers. Opposite markers cancel before movement. Even a cancelling pair (`~x~`) must be eligible.
- **Order of movement.** Start with the owner's promoted names in first semantic occurrence order ([PAR-05](#law-par-05)). Fix both passes from that order and the initial sums. Names with positive weight take one turn each from last to first, then those with negative weight from first to last. A name with zero weight takes no turn. Of two names moving the same way, the one nearer its destination moves first. Opposing movers meet in written order.
- **Movement.** On its turn a name moves until its remaining weight reaches zero or a step is blocked. Each step swaps it with the next name for positive weight or the previous name for negative weight. Reduce the mover's remaining magnitude by one. The name it passes keeps its weight.
- **Blocking.** Stop at the end of the own names or at a neighbour moving the same way with at least as much remaining weight in magnitude. Compare the weights immediately before each step. A zero weight or the opposite direction never blocks.
- **Saturation.** Unused weight stays with the name and can still block a later mover. In `F = ~a * 100 + b * 10 + ~~c`, `a` keeps −1 at the front, giving `F(a, c, b)`. An unmarked `a` lets `c` reach the front. `SumOfParams = a~~ + b~` is `SumOfParams(b, a)`. Saturation is valid even for a single parameter or excess weight. Eligibility is independent of movement.
- **The lifted tail.** Append forwarded names only after movement (PAR-05, PAR-07). They have no weight and no name crosses that boundary.
- **Invariants.**
  1. Without effective markers the order is first occurrence.
  2. A single marked name moves exactly as many places as its weight, stopping at the end; the others keep their order.
  3. One more postfix marker never moves its name earlier and one more prefix marker never later, and the name never overtakes, in the wrong direction, a name it was behind.
  4. Names with equal accumulated weights keep their first-occurrence relative order.
  5. Every name with nonzero weight takes its turn, and no movement is lost to the order of turns: in the result, each name with remaining weight is held by the end it points to or by a same-direction neighbour with at least as much remaining weight.
  6. A contiguous equal-weight run moves as a unit in either direction when every parameter outside that run has zero weight.
  7. Prefix markers alone (one per earlier-written name that must end up after it) give exactly the intended order; so do postfix markers alone (one per later-written name that must end up before it).
  8. An unmarked name added at either end changes nothing among the others.
  9. The order depends only on each own name's first-occurrence position and total weight.
  10. At most n(n − 1) exchanges happen for n own names, whatever the weights.
- **Not guaranteed.** Mirror symmetry: `K = a * 100 + b~ * 10 + ~c` is `K(c, a, b)`, while `K = c~ * 100 + ~b * 10 + a` is `K(b, c, a)`. Independence: a marker on one name may change how two others end up. Displacement bounded by a name's own markers: `K = a + b~ + c~ + d~ + ~e` is `K(e, a, b, c, d)`, because b, c and d carry e one place left before e takes its own turn. A move never undone: a strictly stronger same-direction mover may pass a name back (`K = a + ~b + ~~c` is `K(c, b, a)`). Contiguity of an equal-weight run when other parameters also move: other movers can split the run while preserving its relative order, and `K = a~ * 1000 + b~ * 100 + ~c * 10 + ~d` takes `(c, a, d, b)`. "Desired position minus written position" is not a recipe.
- **No semantic effect otherwise.** Grace is stripped before evaluation and never changes resolution, selection, values, callability or evaluation. A graced name in redundant parentheses is the graced name.

**Qualifications**
- In a load-bearing branch (a deferred compilation unit, MOD-10) a marker is judged before selection when its verdict is fixed: `~n + 1` over the clause's binder `n` is refused before the clause is selected, nothing fetched (owner decision of 2026-12-14, option (c)). A marker on a name only a module of the unit may supply (`G = ~y + 1` under the unit's `open`) is judged when the unit is selected, like every other verdict MOD-10 leaves to selection. It is an error only if a module supplies the name. In a closed body a marker on a free name is always an error. It waits too if a module may bind the name, directly or through an enclosing inferred list, because the message names the binding. An unselected unit is never materialized to judge it.
  - *An opened name.* The message says that the name already resolves to an opened property. It does not identify a provider. Take `G() = { open U ⏎ ~foo }` with `U = { public foo = 2 }`. If no enclosing list can gain `foo`, the marker is refused before selection, whether a module is opened farther out than `U`, beside it or nearer. The module may change the provider or make `foo` ambiguous. If it can make an algorithm around `G` infer `foo`, the marker waits because the reason can change to an enclosing parameter. A marker also waits if a module can remove the last supply through opens. This can change the reason in a closed body or make the marker valid in an inferring body. [MOD-10](#law-mod-10) gives examples.
- The Grace forms on dot edges are DOT-06's rule.

**Examples**

```katlang
Divide = y / ~x
Weighted = a + 10 * b + 100 * ~~c
Divide(2, 10), Weighted(1, 2, 3)
```
⇒ `S[5, 132]`

```katlang
K = a~.t
L = a.~t
M = a.t
K({ x + 1 }, 7), L({ x + 1 }, 7), M(7, { x + 1 })
```
⇒ `S[8, 8, 8]`

Both graced dot forms are `(t, a)`.

- `F = ~x + 1` / `F(3)` gives `4`: the owner's only inferred parameter, saturated and valid.
- `K = s * 100 + ~x * 10 + ~y` is `K(x, y, s)`, and `Z = s~ * 100 + x~ * 10 + y` is `Z(y, s, x)`: neighbours moving the same way move together, the front one first.
- `K = a * 100 + b~ * 10 + ~~c` / `K(1, 2, 3)` gives `231`: b passes c; c, displaced but still owed its own turn, passes a, so `K(c, a, b)`, as without `b~`.
- `K = a~ * 100 + b * 10 + ~c` / `K(1, 2, 3)` gives `312`: postfix first, a passes b, then c passes a, so `K(b, c, a)`. Prefix-first movement would give `(c, a, b)`.
- `F = ~a * 100 + b * 10 + ~~c` / `F(1, 2, 3)` gives `132`: a is already first and keeps its unused −1; c passes b but not a, whose remaining weight equals its own, so `F(a, c, b)`. Unmarked, `F = a * 100 + b * 10 + ~~c` / `F(1, 2, 3)` gives `231`. `K = ~a * 100 + ~b * 10 + c` / `K(1, 2, 3)` gives `123`.
- `A = p - q` / `F = A - z~` / `F(1, 2, 3)` gives `-2`: `F(z, p, q)`, because `z~` cannot cross into the lifted `p, q` (saturated, valid).
- `K = a~ * 1000 + b~ * 100 + ~c * 10 + ~d` / `K(1, 2, 3, 4)` gives `2413`.
- `Apply(f) = f(1, 10)` / `F(0) = Apply({ y - ~x })` / `F(0)` gives `9`: the block infers `(x, y)` and owns its marker; without the marker it is `-9`.
- `X = 1` / `K = ~X + 2` is `InvalidGraceMarker`; `F(a) = ~a + 1` is `InvalidGraceMarker` (explicit parameter); `Apply(f) = f(1)` / `F(0) = 0` / `F(n) = Apply({ x - ~n })` is `InvalidGraceMarker` (an enclosing parameter).

<a id="law-par-07"></a>

### PAR-07 — In a formula, a value-role reference to a callable that requires supplied arguments becomes a call that forwards the parameter bindings its site already sees; automatic forwarding never changes what an existing name refers to

*C#-only for applying lifting to source and rewriting the program. Lean defines the role and signature decisions (`liftingSlotRole`, `Algorithm.liftingSignature?`) and forwarding on supplied owner chains (`forwardingSource`).*

**Formula lifting** replaces a bare reference with a call when its role is a value use, the callable requires arguments and the formula can supply them. [PAR-08](#law-par-08) selects the final signatures jointly before rewriting, independently of declaration order.

1. **Does the written form already decide the case?** A bare callable reference as a root output row follows the root clause below. For a non-root body whose sole written row is a bare algorithm reference, use [FWD-02](#law-fwd-02)'s table and [FWD-03](#law-fwd-03)'s eligibility and cycle tests. An explicit call supplies its written arguments. Root formulas, blocks inside a row and expressions inside arguments elaborate normally.
2. **Does the immediate consumer give this reference a value role?** Check even untaken branches. Callable roles keep the reference bare.
3. **Is there a static lifting signature that requires supply?** Only such a signature permits lifting. An unnameable clause family can give `UnliftableClauseFamily` in an inferring formula.
4. **Which parameter supplies each name?** Select each input by its binding name alone, among own and enclosing bindings. Only an inferring level can add missing inputs.
5. **How is the call rebuilt?** [PAR-05](#law-par-05) orders the caller's parameters and retains surviving groups. [FWD-02](#law-fwd-02) rebuilds the callee's full patterns.

- **Value roles.** An output row in a formula, a deconstruction right-hand side, an operator or comparison operand, a selection receiver or selector slot (a spread selector included), a spread operand, a list or capture element, and the receiver of a dot intrinsic (`.string`, `.Invoke`, `.Arguments`, `.Algorithm`).
  - A builtin's collection, value, whole-number and surplus slots are value positions (all three `if` slots and `repeat`'s count), as are arguments of Math members, host operations and clause families. A selected dot fallback `R.F(args)` takes the roles of `F(R, args)` slot by slot.
  - After a spread, later builtin slots have unknown positions. They have a value role only if every declared slot does. This includes spreads generated by a declaration's `*` on written or lifted calls (SUP-08).
- **Callable roles.** Keep a bare reference in these positions.
  - A call's callee, a builtin callback (`map`, `filter`, `reduce`) or a loop step. A loop's `meta step` transports its cell. There is no separate initial-state slot. The captured call's arguments supply the state and take that call's roles.
  - A whole argument of an ordinary user algorithm. Its binder decides at run time, and a plain capture keeps both channels. `Twice(A)` passes `A` itself, while `Twice(A + 0)` lifts `A`.
  - An argument of a callee known only at run time (a parameter, an unresolved name or a computed value).
  - A dot receiver used for structural navigation or whose dispatch depends on the runtime receiver.
- **Nested expressions** take their own consumer's role in every slot. Roles are static and independent of argument count. Rewriting demands no VALUE. The synthesized call runs only on demand (NEED-01, NEED-05).
- **Signature.** Use the identity selected by name resolution (RES-01 to RES-03, DOT-01), following aliases to the normalized target. Reaching it through the prelude, an `open` or a structural path gives it the same signature. The `load` directive has none.
  - A user algorithm contributes its completed parameter patterns, a Math member or host operation its declared parameters, and a builtin its callable interface. A loop's is `(meta step)` or `(meta step, count)`. [PAR-05](#law-par-05) covers lifting a `meta` capture.
  - A clause family contributes one whole-value slot per position. Each plain binder votes its name for that position. Literal, structural and binderless patterns cast no vote. Each position needs at least one vote, all its votes must agree, and different positions need distinct names.
  - A family without such names has no lifting signature. An inferring formula that would lift it gives the front-end error `UnliftableClauseFamily`. A closed level keeps the runtime zero-argument demand.
  - A callable that accepts zero supplied arguments is never lifted. This includes a user algorithm with no parameter or only a top-level collector. A VALUE use follows CALL-05 and the property cache rules (PROP-04). The builtin `tick` requires invocation, so its bare VALUE demand fails (RUN-09).
  - A reference to nothing static (a parameter, an unresolved name, an ambiguous open, a runtime receiver's member) has no lifting signature.
- **Suppliers by binding name.** In formula lifting and bare forwarding only parameter bindings can supply requested names. For each distinct callee name `n`, follow the owner walk ([RES-01](#law-res-01)). A closed lone row also requires the whole parameters or matching structures specified in [FWD-02](#law-fwd-02).
  1. Use the level's own written or inferred parameter `n` if present.
  2. Otherwise use the nearest enclosing parameter `n`, including an inferred parameter, a clause-branch binder or an inferred input of the never-called root. A nearer property stops the walk. Properties, structural members, opened names, module members and builtins cannot supply `n`.
  3. In a formula, an inferring level adds one input for each missing name ([PAR-05](#law-par-05)). A closed formula missing any source, even for a collecting capture, leaves the reference bare for a zero-supply VALUE demand ([PAR-04](#law-par-04)).
- **Assembly.** The callee's pattern determines how its argument is assembled ([FWD-02](#law-fwd-02)). It never selects a differently named binding. A callee whose whole list is one group holding a lone collector, `([*xs])` or `((*xs))`, requests `xs` like any other callee, even from a formula whose only parameter is a top-level collector of another name.
  - **No binding of the name.** With `Get([*xs]) = xs.count`, the closed `Use(*items) = [Get][0]` binds no `xs`. The program is accepted, `Use` keeps its signature and no call is synthesized. `Use(3, 4)` gives `ArityMismatch` on `Get`'s zero-argument demand, and replacing that row with `0` gives `0`. `Count((*xs)) = xs.count` / `Use(*items) = Count + 0` / `Use(3, 4)` gives `ArityMismatch` in the same way.
  - **An enclosing binding of the name** supplies it under steps 1 and 2. `Get([*xs]) = xs.count` / `Outer(*xs) = {` / `Use(*items) = [Get][0]` / `Use(3, 4)` / `}` / `Outer(1, 2, 3)` gives `3`.
  - **To pass the formula's own items,** give its collector the callee's name or write the call. `Use(*xs) = [Get][0]` and `Use(*items) = [Get([items*])][0]` each give `2` for `Use(3, 4)`.
- **One binding per name.** Lifting is transitive through siblings. One caller binding supplies every occurrence within and across callees, including across groups or beside a collector. `P(x, x)` and `P((x, a), x)` each use one `x`. Over `P(x, x)`, `D = P + 1` means `D(x) = P(x, x) + 1`. Over `F(x)` and `G(x)`, `H = F + G` means `H(x) = F(x) + G(x)`.
  - Each occurrence receives the same cell, with its VALUE outcome (including failure or the emitted count on success) and any CALLABLE (CALL-06, NEED-08). A value agrees with itself. Callable-only bindings and failed demands behave as in the written `Same(x) = P(x, x)`.
  - Independently supplied arguments, including through an alias, retain the compatibility checks of [PAT-09](#law-pat-09) and [NEED-04](#law-need-04). Repetition leaves roles, closed lists and the root clause unchanged.
  - Written and inferred signatures allow at most one collector per pattern level. Its name cannot repeat anywhere in that signature ([VAR-02](#law-var-02)).
- **Written references keep their bindings.** A new forwarded input counts for arity, order, binding, activation and exposure. It also counts for `ParameterPropertyCollision` under RES-05, including that law's root qualification. Written names were resolved before forwarding and never select that new input. Adding a reference to a formula or extracting a sub-expression into a property therefore preserves the bindings of already resolved names.

**Qualifications**
- **The root clause.** A bare root output row naming a callable keeps its own zero-argument VALUE demand (CALL-05). Thus `abs`, `Math.Abs` and `A = x + 1` / `A` each give `ArityMismatch`. Root formulas and blocks written inside a row elaborate normally. The formula `abs + 0` needs `x`, so the root reports `UnresolvedImplicitParams` on entry to that row ([PAR-03](#law-par-03)).
- `C = count` / `C((1, 2))` gives `2`, with `C` an alias of `count`, and the formula `C = count + 0` / `C((1, 2))` gives `2` too. An alias also preserves a collector-only target's zero-supply acceptance. `Cnt(*xs) = xs.count` / `Alias = Cnt` / `Alias, Alias(1, 2), map([1, 2], Alias)` gives `S[0, 2, L[1, 1]]`.
- The laziness-blind role of an `if` branch can add parameters without demanding its value. With `A = x + 1`, `F = if(false, A, 0)` / `F` gives `ArityMismatch` and the root formula `if(false, A + 0, 5)` gives `UnresolvedImplicitParams`. Signature growth can cause `ParameterPropertyCollision` or, in a lone row forwarding to the changed callee, `UnforwardableParameter`, even in unused code.
- [FWD-02](#law-fwd-02) uses the source binding's kind even for a reused enclosing parameter. With `Target(tag, *items) = items` / `Use(tag, *items) = [Target][0]`, `Use(0, 1, 2)` calls `Target(tag, items*)` and gives `[1, 2]`.
- A forwarded parameter gives no meaning to a name nothing declares: a closed branch's `v` stays `UndeclaredIdentifier` whatever its owner forwards.
- **Partial reuse.** Reusing enclosing `x` and forwarding only `*rest` leaves the formula able to accept zero arguments. A grouped pattern retains reused captures in the call, as the `P((a, b))` example shows (PAR-05).
- One body shared by reference under owners with different parameter bindings is forwarded per context.

**Examples**

```katlang
Speed = distance / time
KineticEnergy = mass * Speed ^ 2 / 2
KineticEnergy(2, 10, 5)
```
⇒ `4`

`KineticEnergy(mass, distance, time)`: callee parameter names are observable in formulas, deliberately, because formula forwarding is by name.

```katlang
A = y + 1
F(y) = {
  G = y * 1000 + A
  H(y) = G
  H(100)
}
F(3)
```
⇒ `3004`

Exactly the inlined `G = y * 1000 + (y + 1)`: `G` reuses `F`'s `y` for `A` and takes no parameter of its own, so `H`'s unrelated `y` cannot reach it.

```katlang
Area = width * height
Report(width, height) = {
  Doubled = Area * 2
  if(width > 1, Doubled, 0)
}
Report(3, 4)
```
⇒ `24`

`Doubled` is an ordinary zero-parameter property of `Report` (PROP-08).

```katlang
v = 99
Need(v) = v
Outer = {
  Inner = v
  Inner + Need
}
Outer(7)
```
⇒ `106`

`Outer` receives a forwarded `v` for `Need`, while `Inner`'s written `v` keeps denoting the root property. The root property never supplies `Need`'s parameter: `v = 99` / `Need(v) = v` / `Outer = Need + 1` / `Outer(7)` gives `8`.

```katlang
A = y + 1
Outer(y) = {
  Inner(y) = A * 2
  Inner(10) + y
}
Outer(3)
```
⇒ `25`

Explicit shadowing is intentional: inside `Inner` the reused `y` is `Inner`'s own.

```katlang
Plain(xs) = xs.count
Grouped([*xs]) = xs.count
Outer(*xs) = {
  Use(*items) = [Plain, Grouped]
  Use(3, 4)
}
Outer(1, 2, 3)
```
⇒ `L[3, 3]`

Both callees request `xs`. `Use` binds none, so each reads `Outer`'s collector by name, as `Plain(xs)` and `Grouped([xs*])`. `Use`'s own collector `items` supplies neither, although it is the only parameter `Use` declares.

```katlang
Head(x, *rest) = x + rest.count
F(x) = {
  H = [Head][0]
  H(10, 20)
}
F(4)
```
⇒ `6`

The formula `H` reuses `F`'s `x` and forwards only `*rest`. With the lone row `H = Head`, `H` is `Head` itself, whose own binders take both arguments, and the same program gives `11`.

```katlang
P((a, b)) = a + b
F(a) = {
  G = P + 0
  G(5)
}
F(10)
```
⇒ `15`

`G` takes only `b` and calls `P((a, b))` with `F`'s `a`. So `G((1, 2))` there binds `b` to the pair, and `P((10, (1, 2)))` is the `+` `TypeMismatch`.

A forwarded parameter can collide with a property of the formula's own body. A forwarding carrier has no parameters of its own, so its property cannot collide with a parameter of the target ([RES-05](#law-res-05)).

```katlang
Need(v) = v
Outer = {
  F(0) = 0
  F(n) = v
  F(1) + Need
}
Outer(7)
```
⇒ `UndeclaredIdentifier`

- `A = x + 1` / `F = A + 1, 2` / `G = [A + 1, 2]` / `F(5), G(5)` gives `S[S[7, 2], L[7, 2]]`. `A = x + 1` / `Id(v) = v` / `F = Id(A + 1)` / `F(5)` gives `7`; `A = x + 1` / `F = (A + 1, 2)` / `F(5)` gives `(7, 2)`; `Inc(x) = x + 1` / `K = sum(Inc)` / `K(4)` gives `5`; `A = x + 1` / `F = A.string` / `F(3)` gives `'4'`.
- A family lifts through its plain binders: `E(0) = 100` / `E(n) = n` / `Fam = E + 1` / `Fam(5)` gives `6`. `S(1) = 1` / `S(-1) = -1` / `G = S + 0` is `UnliftableClauseFamily`, while the closed `S(1) = 1` / `S(-1) = -1` / `G(x) = S + 0` / `G(1)` is the runtime `NoMatchingBranch`.
- `NeedMin(min) = min + 1` / `Safe = NeedMin + min((3, 4))` / `Safe(10)` gives `14`: the written `min(...)` still calls the builtin. `Clamp(x, min, max) = if(x < min, min, if(x > max, max, x))` / `Safe = Clamp + 0` / `Safe(15, 0, 10)` gives `10`: parameters named like builtins stay parameters to forward.
- `A = x + 1` / `Twice(f) = f(f(1))` / `F = Twice(A)` / `F` gives `3`: a user callable's whole argument is neutral, so `A` is passed as a callable.
- `A = trace(x) + 1` / `Choose(0, a) = 0` / `Choose(n, a) = a` / `F = Choose(0, A)` / `F(5)` gives `0` with no trace, yet `x` joins `F`'s signature, because the matching clause's plain binder `a` demands nothing (NEED-04), while `A = trace(x) + 1` / `Choose(0, a) = 0` / `Choose(n, a) = a` / `F = Choose(1, A)` / `F(5)` gives `6` and traces `5` once.
- `Roll(*xs) = randomInt(1, 1000000)` / `R0 = randomInt(1, 1000000)` / `Roll == Roll, R0 == R0, Roll, sum(Roll), Roll + 0` gives `S[true, true, 889632, 889632, 889632]`: `Roll` accepts zero supplied arguments, so no position lifts it and every read is the one cached draw. The two bare reads of `Roll` compare equal for every seed.
- `Cnt(*xs) = xs.count` / `Twice = Cnt + Cnt` / `Twice(1, 2)` is `ArityMismatch`: `Twice` lifts nothing. `Head(x, *rest) = x + rest.count` / `H = Head + 0` / `H(5, 6, 7)` gives `7`: a callee that requires an argument still lifts.
- `P(x, x) = x` / `D = P + 1` / `D(7)` gives `8`, and `P(x, x) = x` / `D = P + 1` / `D(7, 7)` is `ArityMismatch`: one binding name, one caller parameter. The same holds in every formula position, for nested repetitions (`P((x, a), x) = a` / `Some = [P][0]` / `Some((7, 8))` gives `8`), and under a closed list that binds the name (`P(x, x) = x` / `Q(x) = P + 1` / `Q(7)` gives `8`). A closed list that does not bind it keeps the reference bare: `P(x, x) = x` / `Q(y) = P + 1` / `Q(7)` is `ArityMismatch`.
- A call through the alias is `P`'s own call: `P(x, x) = x` / `Some = P` / `Some(7)` is `ArityMismatch`, `P(x, x) = x` / `Some = P` / `Some(7, 7)` gives `7`, `P(x, x) = x` / `Some = P` / `Some(7, 8)` is `ArityMismatch`, and `P((x, a), x) = a` / `Some = P` / `Some((7, 8), 7)` gives `8`.
- Who supplies the occurrences decides what is checked: `Common(x, x) = x` / `Twice(v) = Common(v, v)` / `Twice(8)` gives `8`, while `Common(x, x) = x` / `Both(a, b) = Common(a, b)` / `Both(7, 8)` is `ArityMismatch`. `F(x) = x + 1` / `G(x) = x * 2` / `H = F + G` / `H(3)` gives `10`.

<a id="law-par-08"></a>

### PAR-08 — Inferred signatures are selected jointly before any rewrite: a recursive inference that settles completes, and only a group with no unique grounded settled answer is refused

*C#-only by design.*

- **Two phases.** Inference has two phases before anything is rewritten. Analysis records one equation per written open body per declaring context: the body's own patterns and its value-role references in written order, each with its static callee identity, so an alias and its target are one callee. A nested helper's reads belong to the helper, never to its owner. Selection then decides every inferred signature of the operation jointly, and with it whether each `.Algorithm` link is a calculation (exactly when its selected signature is nonempty).
- **Order.** Declaration order that preserves bindings, processing order, allocation identity and scheduling cannot change the selected signatures or results (RES-10). No read sees a provisional signature. Traversal can affect diagnostic order.
- **One composition law.** Ordinary and recursive dependencies use [PAR-05](#law-par-05) and [PAR-07](#law-par-07) alike, including duplicate handling, binding sources, group shapes and `meta` lifting. Written reference order determines the order of lifted names and can affect the settled signature's validity.
- **Initial state.** A cycle is first read with every member declaring nothing, while own patterns and every fixed lower or external fact are included. If no read inside the cycle then lifts, that is the cycle's one meaning.
- **Simultaneous rounds.** Otherwise it is a genuine lifting cycle, completed simultaneously: from that first state, every member is recomposed in each round from the preceding round's facts, never from a partly updated neighbour, and facts outside the cycle stay fixed during its rounds.
- **Settlement.** Rounds stop when two successive rounds have the same full ordered state: every member's pattern tree (kinds, grouping, names, order) and its validity flag. The reached signatures are the result. Another structural fixed point of the same equations creates no ambiguity by itself, and a parameter or requirement that appears and later disappears during the rounds refuses nothing.
- **Written lists.** A written parameter list is final as written: rounds never change it, and it remains the way to choose an order the rounds did not reach.
- **Refusal.** A group is refused only when it has no unique grounded settled answer. A reading of the `.Algorithm` links is consistent when every link evaluates to its class and every body has a meaning, and grounded when no set of its calculation links holds only through its own support. A group fails when a recursive inference does not settle (a state repeats an earlier one with period greater than one), or when the links have two grounded readings, none (no coinductive reading is added), only self-supporting readings, or an undetermined one. Selection is joint: a reader can exclude a reading of what it reads, so a group's answer is decided with its readers.
- The refusal is the front-end error `SelfDependentInferredParameters`, reported at each body that failed on its own. A body that failed only because it reads a refused group is not reported again. The unit is never evaluated.
- **Validity belongs to the settled state.** An inferred signature must be one a programmer could write (VAR-02). A round's composition that breaks that rule is a step of the computation: its fact is the recovered list with the violation flagged, the next round reads that list, and the flag compares as part of the state. A flag a later round clears refuses nothing, and the settled list has passed the same validator as a written head. A flag the settled state keeps is the definition's own front-end error, and the affected unit never runs (RUN-04). There is no refusal of an intermediate state and no weaker validator for a settled one.
- The origin recorded for an inferred capture affects only diagnostics and editor analysis. See [Recursive parameter inference](../design/language-rules/ownership-and-lookup.md#recursive-parameter-inference-x-04-plain-a-agree-r1-origins-owner-direction-2026-11-05) for origins that follow a provider chain or a cycle.

**Qualifications**
- The promise is limited on purpose. Not every recursive program is accepted. Inference evaluates nothing: no user expression, `tick()`, callback or runtime effect. So a completed recursion can still fail or run forever when used. A completed answer need not be the only structural fixed point.
- An explicit recursive call never lifts, nor does a self read that infers nothing (PROP-09).
- A completed recursion can make an additional `.Algorithm` classification meaningful and leave two grounded readings. The group is then refused, never resolved by choosing one; writing the affected parameter lists resolves it.
- In C#, reaching the static analysis limit gives `StaticStructureLimitExceeded` (RUN-03). Neither that refusal nor cancellation counts as a failure to settle, and neither publishes a result.
- A deferred unit selects its own signatures when it is selected (MOD-10), reading what the eager unit published.

**Examples**

```katlang
F = if(tick() > 3, x, F + 1)
F(10)
```
⇒ `13`

`F` completes as `F(x)`, as its written form would.

```katlang
C = B + z
A = {
  H = B + 0
  x + 1
}
B = y + A
C(1, 2, 3)
```
⇒ `7`

`C` is `C(z, y, x)` in every declaration order: the helper `H` reads `B`, never `A`.

```katlang
X(x) = x
Y(y) = y
A = B + X
B = A + Y
A(1, 2)
```
⇒ `SelfDependentInferredParameters`

The two members alternate between two orders. Each refused body reports once, and a reader `C = A + 0` adds no report.

```katlang
E(e) = e * 10
F = if(tick() > 2, 0, F + G + E)
G = p + F + 0
F(1, 2)
```
⇒ `24`

The rounds reach `F(e, p)`. The written `F(p, e) = …` is equally consistent and gives `42`: reaching one fixed point is no ambiguity, and a written list is how to choose the other.

```katlang
C1(a, *p) = a
C2(b, *q) = b
A = if(tick() > 2, 0, B + C1 + C2)
B = A + 0
A(1, 2, 3, 4, 5)
```
⇒ `10`

`A`'s first round breaks the collector rule; `B` picks up the recovered list, and reading `B` first gives `A` a plain `q` before `C2`'s `*q` arrives, so the settled `A(a, *p, b, q)` is writable. With `C1 + C2 + B`, both collectors are rebuilt in every round, the flag stays, and `C1(a, *p) = a` / `C2(b, *q) = b` / `A = if(tick() > 2, 0, C1 + C2 + B)` / `B = A + 0` is `InvalidCollectingBinding`.

- `A = if(tick() > 3, x, B + 1)` / `B = A + 1` / `A(10)` gives `16` in both orders of the two declarations.
- `A = if(x <= 0, 0, B)` / `B = if(x <= 0, A, A(x - 1)) + 1` / `A(3)` gives `3`.
- Written reference order stays meaningful: `A = if(tick() > 3, x + y, B + 1)` / `B = A + z` makes `A` `A(x, y, z)` and `B` `B(z, x, y)`.
- `Fact = if(n <= 1, 1, n * Fact(n - 1))` / `Fact(5)` gives `120`, and `A = if(tick() < 3, A + 1, 0)` / `A, A` gives `S[2, 2]`: neither lifts.

## NEED — Call by need: supplied computations, demand and transport

A **cell** (need cell) holds a computation or value that its users share within a run. A suspended argument retains its expression and caller context. A [collector cell](#law-var-03) holds a slice of cells. A **ready cell** holds an already computed value with no callable identity. Callee, receiver, binding and element describe the cell's role.

These laws govern how supplied computations are acquired and forced wherever another law seems to say otherwise. A cell has two independent channels, VALUE and CALLABLE.

- A **VALUE demand** asks for the result. It starts a suspended computation at most once and shares the [completed outcome](#law-need-02).
- A **CALLABLE projection** asks independently whether the cell carries a [callable identity](#law-alg-07). It leaves that cell's VALUE alone. Finding the route can demand the VALUE of a receiver or another prerequisite ([NEED-06](#law-need-06)).
- An **invocation** executes a callable afresh with the given [supply](#sup--item-supply-slots-spread-and-capture). The supplied cells keep their outcomes ([NEED-05](#law-need-05)).
- **Transport** passes on an existing cell or an exact slice of cells. It reads neither channel ([NEED-08](#law-need-08)).

<a id="law-need-01"></a>

### NEED-01 — Supply computations in the caller environment

- The caller forms the ordered supply in its captured lexical environment at the formation step of [NEED-05](#law-need-05).
- Each ordinary (non-spread) written argument supplies one cell whatever the eventual value, including a sequence, list or empty value ([SUP-01](#law-sup-01)). Distinct written computations create distinct cells, even when both name the same property.
- **Parameter transport.** When the whole ordinary slot is a parameter reference, it passes the existing cell with its caller ownership and all available channels intact, without demanding VALUE. An unavailable lexical activation gives `UnknownName` during formation even for an unused slot ([PROP-08](#law-prop-08)). Every other ordinary written slot suspends its expression, including a larger expression containing that parameter.
- **First VALUE demand.** For a cell suspending a written argument, follow that expression in the caller's captured lexical environment ([NEED-10](#law-need-10)). A named property uses ordinary property access, a brace block its own evaluation and a dot expression ordinary dot resolution. [NEED-02](#law-need-02) governs reuse.
- Already computed components use ready cells. [HO-02](#law-ho-02) specifies the ready accumulator supplied by `reduce`.
- Allocation and transport execute no supplied computation and introduce no invocation.

**Examples**

```katlang
Ignore(x) = 0
Twice(x) = x + x
Pass(y) = Twice(y), y
Ignore(tick()), Pass(tick()), tick()
```
⇒ `S[0, S[2, 1], 2]`

<a id="law-need-02"></a>

### NEED-02 — One immutable completed VALUE outcome

- For a suspended computation, the first VALUE demand starts it once. The cell stores its completed counted value, with the established value boundary, or its ordinary runtime failure with original provenance.
- Later VALUE demands observe that outcome without re-execution, redraw, repeat effect or restart.
- A separately available CALLABLE identity is not derived from a successful VALUE outcome.
- Static diagnostics are never cell outcomes.
- A cell cannot restart from the terminal completion defined in [RUN-03](#law-run-03).

**Qualifications**
- C#-only: a computation that ends by cancellation stores a sticky cancellation outcome (NEED-09).

**Examples**

```katlang
Twice(x) = x, x
Stable(x) = x == x
Twice(tick()), Stable(randomInt(1, 1000000))
```
⇒ `S[S[1, 1], true]`

<a id="law-need-03"></a>

### NEED-03 — Executed demands determine effects

- Only executed supply opening, inspecting patterns and semantic consumers demand computations.
- Effects, random draws, suspensions and failures follow first-demand order. Supply positions do not prescribe effect order.
- Plain unused bindings execute nothing.
- Operators, output rows, collection construction and other consumers keep the internal order and demand policy their own laws fix: `and` and `or` evaluate their right operand only when the left one does not decide (BOOL-04). Ordinary data and stages finish in order (SEQ-02, COLL-04).
- For the effect of a failure on subsequent work see [RUN-07](#law-run-07).
- No evaluation may speculate on an undemanded computation.
- `tick()` (RUN-09) makes executed demands observable and adds no law. Each actual execution is an effect like a host call: an undemanded supply runs nothing, a supplied `tick()` demanded twice is one cell outcome, a bare `tick` reference is CALLABLE transport only, and the effect is never rolled back by a later failure.

**Examples**

```katlang
Swap(x, y) = y, x
Ignore(x) = 0
Swap(tick(), tick()), Ignore(tick()), tick()
```
⇒ `S[S[1, 2], 0, 3]`

<a id="law-need-04"></a>

### NEED-04 — Ordered pattern inspection and shared clause supply

- After cardinality validation, patterns are traversed left to right, recursively in written order.
- A non-repeated plain binder retains its complete cell: it neither projects CALLABLE nor demands VALUE.
- A literal demands its position.
- A structural pattern demands the supplied value. Only after completion does it test kind and cardinality and bind fields. Each opened child carries VALUE alone. `P([a, b]) = b` / `P([1 / 0, 2])` is `DivisionByZero`, as is a clause family whose first pattern would reject the completed list (SEQ-02, COLL-04).
- Collector positions establish exact slice boundaries without reading slice elements. The same traversal rule applies to their fixed prefix and suffix and to nested patterns.
- Each clause attempt uses the same supply cells and retains earlier outcomes. [PAT-07](#law-pat-07) decides whether inspection continues with another clause. A successful branch retains both channels of its bound cells.

**Repeated names agree in one kind.** Every occurrence of a repeated name ([PAT-09](#law-pat-09)) is an inspecting pattern, including its first. All occurrences must agree in one of two ways (owner decision of 2026-12-16, Option C).

- They all carry the same callable identity. The binder compares identities and demands no occurrence's VALUE.
- They are all value-only arguments. Their whole values must be equal under [VAL-11](#law-val-11) and their emitted counts must agree.

A mixed group is incompatible in either order, even if the callable would produce the supplied value. A callable is never compared with a value. A successful group keeps its first occurrence's complete original binding.

Consider `A = 7` / `B = 7` / `Bad = 1 / 0` / `Same(x, x) = true` / `Same(x, y) = false`. When the first clause fails to match, the second returns `false`. Each row is a separate call.

| Call | Result | What the first clause compares |
| --- | --- | --- |
| `Same(A, 7)` or `Same(7, A)` | `false` | A callable and a plain value cannot agree. |
| `Same(A, A())` | `false` | A callable and a call result cannot agree either. |
| `Same(A(), 7)` | `true` | The call result and the number are equal values. |
| `Same(A, A)` | `true` | Both arguments name the same definition. |
| `Same(A, B)` | `false` | The definitions have different identities. |
| `Same(Bad, Bad)` | `true` | Both arguments name the same definition, which is not evaluated. |
| `Same(Bad, 7)` or `Same(7, Bad)` | `false` | The mixed pair fails to match without evaluating `Bad`. |
| `Same(A, Bad())` | `false` | The mixed pair fails to match before the call is evaluated. |
| `Same(Bad(), A)` or `Same(Bad(), Bad())` | `DivisionByZero` | The first argument is a call result, so its value is demanded. |

With only `P(x, x) = x` there is no second clause: `P(A, 7)`, `P(7, A)` and `P(A, B)` are `TypeMismatch`, and `P(7, 8)` is `ArityMismatch`.

- At each visited occurrence the binder first projects that original cell's CALLABLE through the ordinary protocol, single flights and cycle detection included. A successful identity makes the occurrence **callable-bearing**, contributing its normalized full structural identity (through transparent references, stopping at structural carriers). A successful absence makes it **value-only**. A projection failure propagates unchanged, and is never absence or a mismatch ([PAT-07](#law-pat-07)).
- The group's first occurrence chooses the comparison. Per repeated name, binder activation and clause attempt, the binder keeps that occurrence's callable identity or its counted VALUE, never both.
- A callable-bearing first occurrence demands no VALUE. A later callable-bearing occurrence is compared with its identity, and a conflict rejects the ordinary binding with `TypeMismatch`. No VALUE is demanded for the group.
- A value-only first occurrence demands its own whole counted VALUE at its turn. A later value-only occurrence demands its own and is compared with it. Counted-value inequality (the value under [VAL-11](#law-val-11), and its emitted count) is ordinary binding `BadArity`, public `ArityMismatch`.
- An occurrence of the other kind rejects the ordinary binding with `TypeMismatch` immediately after its projection, before that occurrence's VALUE is demanded and before later patterns are inspected. Earlier checks may already have demanded other values.
- For the family consequences of these incompatibilities and of projection or demand failures see [PAT-07](#law-pat-07).
- The binding is the group's first occurrence: one original cell with its own address, owner, VALUE and CALLABLE, never a splice of one contribution's identity with another's VALUE. On the Decimal128 tier the first of several equal plain values keeps its exact representation: `P(x, x) = x.string` / `P(1.50, 1.5), P(1.5, 1.50)` is `S['1.50', '1.5']`.
- The binder never inspects a future occurrence, projects through an unopened structural value or passes an intervening pattern speculatively. A non-matching literal between two occurrences ends the attempt before the later occurrence is projected.

**What follows**
- See [Ordered pattern inspection and shared clause supply](../design/language-rules/call-by-need.md#need-04--ordered-pattern-inspection-and-shared-clause-supply) for the worked consequences.
- The pattern decides what it inspects. A plain name keeps its binding without evaluating it, a literal or structural pattern inspects a value ([PAT-05](#law-pat-05), PAT-06), an explicit call supplies a result with no callable identity, and `==` compares values (CMP-03).
- Failure reporting is ordered: `A = 1.0` / `P(x, x, x) = x` / `P(1, 2, A)` is `ArityMismatch`, while `A = 1.0` / `P(x, x, x) = x` / `P(1, A, 2)` is `TypeMismatch`. Both are unsatisfiable.

**Permutation**
- On the stable domain (successful, stable channel observations under the identity domain's stated premises), a group succeeds exactly when every contribution carries the same callable identity, or every contribution is value-only with the same counted VALUE. That acceptance is invariant under permuting the group's contributions.
- A successful value-only group also preserves the bound counted VALUE up to `==`. It keeps the representation of whichever contribution comes first.
- A successful callable group preserves identity and callable availability, and binds whichever contribution comes first. It does not preserve counted VALUE: two cells of one identity may hold different completed VALUEs, and a later body read sees the first contribution's.
- A permutation can change which contribution fails first, the error kind and the order of effects.

**Qualifications**
- The group state is matching state only: no parameter, value, cache domain or spliced cell. It is released on success, mismatch, exception and cancellation.
- Sharing one cell twice reuses its memo. Independent equal spellings do not share.
- [RUN-03](#law-run-03) applies to cancellation and resource refusals in callable groups too.
- Repeated collecting names and repeated `meta` binders stay invalid. Fixed repeated names beside collectors use the same group state.

**Examples**

```katlang
A = 7
B = 7
Alias = A
Carrier = { A }

Same(x, x) = true
Same(x, y) = false
IsSeven(7) = true
IsSeven(x) = false
Equal(x, y) = x == y
Add(x, y) = x + y

Same(A, 7)
Same(7, A)
Same(A, A())
Same(A(), 7)
Same(A, A)
Same(A, B)
Same(A, Alias)
Same(A, Carrier)
Same(7, 7)
Same(7, 8)
IsSeven(A)
Equal(A, B)
Add(1, 1)
Add(A, A)
```
⇒ `S[false, false, false, true, true, false, true, false, true, false, true, true, 2, 14]`

<a id="law-need-05"></a>

### NEED-05 — Whole-source validation, then runtime demand phases

- The whole-source boundaries come first: parsing, resolving written names, and validating signatures, patterns and forwarding contracts all precede executing validated code. In a deferred unit the written text is parsed and its fixed verdicts checked up front. The remaining checks wait for materialization (MOD-10).
- Argument laziness excuses none of those checks on available written definitions, an uncalled invalid forwarding definition included: `F(q) = q` / `A(p) = F` / `1` is `UnforwardableParameter`.
- Formula lifting still follows the immediate consumer's role and zero-supply acceptance (PAR-07). Closed heads gain no new bindings.
- A resolved callable reference whose implicit lift a closed head cannot supply remains its ordinary zero-supply VALUE demand, rejected when it executes with the callable's established runtime rejection. No static blocked-lift diagnostic exists for Math, another value consumer, a selector branch, an alias or a forwarding route. Static roles decide elaboration, not a proof of eventual execution, and actual consumers validate the values they demand.
- Directly undeclared closed-list names and invalid structural forwarding remain static errors.
- **Direct written call.** Apply these steps in order to user algorithms, clause families and builtins.
  1. Resolve one callee ([CALL-01](#law-call-01)). Failed resolution prevents argument formation.
  2. Form the supply left to right ([NEED-01](#law-need-01)), opening explicit spreads as reached ([SUP-02](#law-sup-02)). Stop at the first failure, before any later slot. Detecting excess size in C# leaves formation running, so a later spread failure wins over the pending refusal.
  3. In C# only, check the expanded supply's size after successful formation ([RUN-03](#law-run-03)). Refuse an oversized supply before binding or checking cardinality.
  4. The supply is admitted once formation and any applicable size check succeed. Check cardinality, then inspect patterns and dispatch, then execute the selected body or builtin.
- **Ordinary invocation.** Every invocation uses the same binding and dispatch rules as a direct call of the selected callable with the same ordered supply. Each execution is fresh. The calling construct determines how it obtains the callable, what it supplies, when it invokes and how it consumes the output (VAL-06, LOOP-03, LOOP-06).
- The same supply means the original cells in order, with their available VALUE and CALLABLE channels, captured bindings and any written invocation information the callee needs (NEED-01, CR-2). Equal values alone are insufficient. Passing an already formed supply never repeats its spreads, materializes it or rebuilds expressions.
- On the admitted supply a wrong count gives `ArityMismatch` before that invocation demands any ordinary argument VALUE. Work that formation itself required has already run. Callbacks and loops keep their own setup before invocation ([HO-02](#law-ho-02), [LOOP-01](#law-loop-01), [CR-9](#law-cr-9)). Captured plans obtain their route and supply under [CR-2](#law-cr-2). Selection obtains its receiver before forming the selector supply (SEQ-05). At an accepted count, exhausting a family's clauses gives `NoMatchingBranch` ([PAT-07](#law-pat-07)). Mixed branch-head arities in source remain the static error `BranchArityMismatch`.
- A fixed binder takes one item (CALL-04), and a collector takes its allocated slice (VAR-02). A structural pattern consumes one item and opens only a value of its own kind (PAT-06, PAT-08). Ordered inspection and repeated-name agreement follow NEED-04 and PAT-10. For incompatibility and inspection failures see [PAT-07](#law-pat-07). Builtins retain their own demand, validation and invocation roles (CALL-03).
- Fresh execution gives the callee fresh bindings (HO-05, PROP-08). Supplied cells keep completed outcomes (NEED-02). [PROP-06](#law-prop-06) and [PROP-09](#law-prop-09) govern [publication](#law-prop-04) by qualifying zero-supply calls. Bare VALUE demand (CALL-05) and CALLABLE projection (NEED-06) are distinct from invocation.

**Qualifications**
- Arity payloads name the selected signature's actual requirement for supplied items, not flattened captures (CALL-04). A builtin's acceptance facts are its own (CALL-03).

**Examples**

```katlang
Inc(x) = x + 1
K(z) = abs(Inc)
7
```
⇒ `7`

```katlang
Inc(x) = x + 1
K(z) = abs(Inc)
K(1)
```
⇒ `ArityMismatch`

`F(x) = x` / `F(1 / 0, 2)` is `ArityMismatch`, while `F(x) = x` / `F(1, (1 / 0)*)` is `DivisionByZero`.

<a id="law-need-06"></a>

### NEED-06 — CALLABLE projection and fresh invocation

- CALLABLE projection reads a supplied computation's resolved identity and captured owner without demanding that computation's VALUE. Identity-only projection evaluates nothing. A **runtime projection** (a reference's `.Algorithm` link, and navigation through a parameter whose cell is one) may demand other cells' VALUE on its callee route, through their ordinary single flights, never the projected cell's own VALUE.
- Projection preserves the identity, aliases and availability of the forms in [ALG-02](#law-alg-02). A reference exposes its callee only through `.Algorithm` ([CR-14](#law-cr-14)).
- Invocation through the projected identity follows [NEED-05](#law-need-05) and incurs normal invocation charges.
- Callbacks and loop steps request CALLABLE. Native value slots, operators and selected results request VALUE. If both occur, effects follow their executed order.
- A VALUE failure does not erase independent identity. Neither channel bypasses terminal run state ([RUN-03](#law-run-03)).
- Absence of callable identity is a successful projection outcome, never an error. A projection whose computation fails has failed: its error, whatever its kind, `NotAnAlgorithm` and `IllegalInEval` included, keeps its kind everywhere it is observed. No consumer converts it into absence, a clause non-match, a value-receiver route, a fallback or another error. Absence reports are produced only from an absence outcome.

**Missing callable identity**
- When an invoking consumer finds no CALLABLE identity, the rejection is `NotAnAlgorithm` for every consumer: a user higher-order parameter, a builtin callback (the `map` transform, the `filter` predicate, the `reduce` reducer), a `while` or `repeat` step, and an invoking slot reached through a builtin used as a step.
- It is produced by CALLABLE projection only when an invocation is required, never by demanding VALUE. An unused invoking slot is never projected.
- A cell that has CALLABLE identity keeps its callable's ordinary binder and dispatch verdicts: a zero-parameter callable given an item is `ArityMismatch`.
- There is no value-to-thunk fallback.

**Results are calculation values**
- For the channels preserved on input see [NEED-01](#law-need-01), [NEED-07](#law-need-07) and [NEED-08](#law-need-08).
- [ALG-02](#law-alg-02) applies at every result boundary. Output rows, `if` and clause selection, sequence construction, selection, spreading a result, a loop's final state and a property's value demand VALUE. A list literal demands each ordinary slot's VALUE in order ([SEQ-02](#law-seq-02)).
- Thus a call result cannot be invoked. A callable used as a result follows [CALL-05](#law-call-05).
- An invocation must satisfy its supply contract. An undersupplied call is an arity failure, never a partially applied callable. KatLang has no implicit partial application, and collector arity keeps its own rules.
- [Bare forwarding](#law-fwd-02) (`Wrapper(x) = Target`) invokes `Target` when it synthesizes a call, even if a spread then supplies zero items. A compatible row with no argument to forward stays a bare read ([NEED-08](#law-need-08)). Either way the row yields the result and never returns `Target` itself. A bare nested callable in a closed body is bare forwarding, so a nested algorithm cannot escape its creator either.

**Dot expressions**
- Where a dot expression has a callable identity, every callable position uses that same identity (DOT-09). An argumentless structural path projects its member's callable, if any, with aliases normalized (FWD-04). An extension result, an intrinsic `.string` result or an argument-bearing result is a computed value with no identity, so calling it is `NotAnAlgorithm`.
- Invocation through the projected member is fresh. `(Box.V)()` evaluates `V` again and never reads `Box.V`'s property entry, while the bare read `Box.V` keeps that entry. A `(Box.V)()` that finds the entry empty establishes it, exactly as `Box.V()` does (NEED-10). [DOT-09](#law-dot-09) shows the reads and calls side by side.
- The intrinsic link selected under [DOT-01](#law-dot-01) uses runtime projection ([CR-14](#law-cr-14)). Member access never navigates through it.

**Examples**

```katlang
Box = { public V = 5
1 / 0 }
Inc(x) = x + 1
Apply(f, x) = f(x)
Member(f) = f.V
Member(Box), Apply(Inc, 3)
```
⇒ `S[5, 4]`

```katlang
Inc(x) = x + 1
Apply(f, x) = f(x)
ReturnF(g) = g
Apply(ReturnF(Inc), 3)
```
⇒ `NotAnAlgorithm`

`Apply(f, x) = f(x)` / `Z = 3` / `Apply(Z, 1)` is `ArityMismatch`, while `Apply(f, x) = f(x)` / `Apply(5, 3)` is `NotAnAlgorithm`.

<a id="law-need-07"></a>

### NEED-07 — Selective reads of a retained collector (`count`, `first`, `last`, `take`, postfix selection) and whole reads that build the list

- **Ordinary spread.** [SUP-02](#law-sup-02) supplies ready cells for an ordinary value operand.
- **Re-supplying a known slice.** When a single star opens a known collector slice ([VAR-03](#law-var-03)) into an argument or selector supply, transfer its original cells in order. Each keeps its identity, caller, written source, completion and all available channels, including any CALLABLE identity. Neither the collector nor its elements undergo VALUE demand. No element is opened. This includes a loop's initial arguments. A result spread instead supplies values.
- **Argument view.** [CR-11](#law-cr-11) governs the final star that opens a view and the refusal to open it into values.
- A selector supply follows these rules after the receiver supplies its retained slice or VALUE. [SEQ-05](#law-seq-05) determines which selector cells are demanded, from left to right.
- A collector's ordinary VALUE demand materializes all its cells left to right into one exact eager list, preserving nested and empty values as elements. An empty slice yields `[]`.
- Every consumer of that VALUE (`.sum`, `.skip`, `.map`, a list or capture element, a structural pattern, an output row, a result boundary) receives the complete list: `F(*xs) = xs` / `F(1, 1 / 0)` is `DivisionByZero`, and a written list holding a collector's spread items holds their values (`F(*xs) = [xs*][0]` / `F(10, 1 / 0)` is `DivisionByZero`).
- **Selective reads.** Five observers use a [retained collector slice](#law-var-03) without demanding the collector's VALUE. `count` reads its length and demands no element. `first` and `last` check that a position exists and demand only that element. Postfix selection validates each selector before it demands its one element. `take` validates its count before it demands exactly its prefix. They reach the slice through a [transparent reference](#law-fwd-03) too, while a brace carrier is a computed value that they read whole. `CountItems(*xs) = xs.count` / `CountItems(1 / 0)` is `1`, and `F(*xs) = xs[1], xs[1]` / `F(tick(), tick())` is `S[1, 1]`.
- [SEQ-02](#law-seq-02) and [COLL-04](#law-coll-04) give a complete ordinary list to every consumer. Opening that list into an argument or selector supply gives ready values. A view's collecting target produces this same kind of list upon demand ([VAR-05](#law-var-05)).
- An unspread collector passed as an argument is one computation. A reached ordinary slot in a list or capture demands it, and a spread into either construct supplies its values during construction.

**Qualifications**
- For the C# size limit on these supplies see [RUN-03](#law-run-03) and the formation order in [NEED-05](#law-need-05).

**Examples**

```katlang
Ignore(*xs) = 0
Fwd(*xs) = Ignore(xs*)
Ignore(tick()*), Fwd(1 / 0), tick()
```
⇒ `S[0, 0, 2]`

In [SEQ-05](#law-seq-05), spreading the second selector raises `DivisionByZero` during formation. Without the spread, the first selector raises `BadIndex` before the second runs.

<a id="law-need-08"></a>

### NEED-08 — Forwarding transfers supplies

- **NEED-FWD**, the short statement of this law: forwarding transfers demandable supplies. Transport itself performs no VALUE demand.
- [PAR-07](#law-par-07) selects suppliers by name and decides whether a formula lifts. [FWD-02](#law-fwd-02) checks compatibility in a closed lone row and rebuilds the arguments of a synthesized call. An unnameable family stays callable and aliasable but has neither a forwarding contract nor a lifting signature.
- As in written `F(x)`, a forwarded parameter keeps its cell, caller, channels and any completed outcome ([NEED-01](#law-need-01)). Re-supplying a retained slice as arguments transfers its original cells ([NEED-07](#law-need-07)). An alias hop adds no demand or separate cache.
- Preparing an ordinary spread ([SUP-02](#law-sup-02)) or inspecting a pattern ([NEED-04](#law-need-04)) can demand values. A demanded list or capture rebuilt from a pattern completes its slots in order ([SEQ-02](#law-seq-02), [SUP-06](#law-sup-06)).
- If a compatible closed row has no argument to forward, the reference stays a bare read ([PROP-04](#law-prop-04)). A synthesized call is fresh even if its spread supplies zero items ([PROP-06](#law-prop-06)).

**Examples**

```katlang
Collect(*xs) = xs.count
Count(x) = x.count
Open(*items) = Collect(items*)
Whole(*items) = Collect(items)
ToFixed(*x) = Count
Ignore(y) = 0
Bare(y) = Ignore
Open(1, 2, 3), Whole(1, 2, 3), ToFixed(1, 2, 3), Bare(1 / 0)
```
⇒ `S[3, 1, 3, 0]`

<a id="law-need-09"></a>

### NEED-09 — Single flight, cycles, cancellation and resources

- A cell’s VALUE and its runtime CALLABLE projection each have a single shared completion. At most one computation per cell and channel can be active. Overlapping observers join that computation and receive its outcome.
- Identity-only projections evaluate nothing, cannot be re-entered and keep their first completed outcome.
- Serial evaluation is sufficient. Speculative parallelism is forbidden.
- A cycle of demands on either channel or across channels gives `DemandCycle` before an observer waits on the closing dependency. This includes indirect cycles and independently started, overlapping chains.
- Re-entering a computation that is active in the current logical flow, through either channel, is the ordinary evaluation error `DemandCycle`, for the re-entering observation only. The re-entered computation continues without taking that error as its completion. The completed computation's outcome, a `DemandCycle` it received and returned included, is sticky, so a failed dependency chain memoizes it.
- Fresh recursive calls and cells remain ordinary recursion governed by normal limits.

**Cancellation and terminality**
- Cancellation belongs to the original run. Cancellation during evaluation completes that cell as cancelled and never restarts it, and an overlapping observer joins the same completion. A waiter acquires no separate restart or replacement cancellation policy.
- A pre-cancelled run executes no argument effect.
- Cancellation after value completion does not rewrite the stored value, but run-level cancellation observation still rejects subsequent language work.
- For a resource refusal use the retained completion in [RUN-03](#law-run-03). Cancellation and host exceptions complete the cell exceptionally. In-flight observers share this stored completion. It never becomes a callable outcome and the computation never restarts.
- Check cancellation and the run state of [RUN-03](#law-run-03) at every observation entry, including memo access. For the distinction between failure and non-match see [PAT-07](#law-pat-07).

**Charges**
- Cell allocation, cell and slice transport, in-flight joining, memo hits and pure callable-identity projection have zero additional semantic step or invocation-depth charge.
- Existing expression-read, resolution, consumer and materialization charges still apply when their operations execute. A first force charges the original expression's actual executed work exactly once. Each actual wrapper, target or callback invocation incurs its normal charge and depth. Supply opening retains its evaluation and materialization cost.
- Charges go to the run's one monotone budget. Optimization cannot spend on undemanded computations, reset a budget or bypass [RUN-03](#law-run-03).

**Qualifications**
- C#-only: overlapping flows, cancellation, host exceptions, resource terminality and all charges. Lean models the serial protocol, including `DemandCycle` on re-entry, and no host scheduling. See [Cell completion and cancellation](../design/language-rules/call-by-need.md#need-09--single-flight-cycles-cancellation-and-resources) for synchronization, transport and diagnostic context.

**Examples**

`A = A.Algorithm` / `A` is `DemandCycle`, while `F(n) = if(n == 0, 0, F(n - 1))` / `F(5)` is `0`.

<a id="law-need-10"></a>

### NEED-10 — Retained ownership and separate property cache

- A cell retains the caller's resolved lexical bindings, owning activation, run context, hosts, random stream and cancellation token for as long as it is reachable. Delayed evaluation does not re-resolve names in a receiver's later stack. Ownership, accessibility and open-provider identity are unchanged.
- **Two kinds of sharing.** Each cell retains its own completed VALUE or ordinary failure ([NEED-02](#law-need-02)). Separate cells for bare `Z` can read the same property entry ([PROP-04](#law-prop-04)). An unused cell makes no such read.
  - Each independently supplied `Z()` calls the property afresh on first demand. A qualifying call can establish the empty entry a later bare `Z` reuses, but never reads or replaces an established entry ([PROP-06](#law-prop-06)). Rereading the cell repeats neither call nor publication.
  - To identify the [publication origin](#law-prop-06), follow the cell's written source in its original caller context, even after forwarding. A supplied transparent reference keeps the target binding found there. An inline carrier forwards to the target selected when invoked. For a runtime alias use its binding cell and any recorded callee links ([FWD-04](#law-fwd-04)). No cell is completed, demanded or projected to find the binding.
- **Re-entry.** Re-entering an active cell computation on the same demand chain gives `DemandCycle` ([NEED-09](#law-need-09)). A re-entrant property read evaluates independently and cannot publish. Only a successful [owning evaluation](#law-prop-09) fills the property entry for that key. [RUN-07](#law-run-07) ends the run at the first failure without partial output.
- No cell can be used by another run. A `meta` parameter binds a call reference, a value holding an invocation plan ([ALG-02](#law-alg-02)). It has no CALLABLE identity, executes only through `R.Invoke()` and shares its run boundary with its argument view ([CR-4](#law-cr-4), [CR-6](#law-cr-6)).
- `R.Algorithm` adds no result kind. It is a CALLABLE channel of a written expression, the captured callee cell, reached through a supplied `.Algorithm` link or a callee position, and read bare it is that callee's ordinary VALUE. The callee cell keeps the captured call's lexical owner, activation and run.
- Under [ALG-02](#law-alg-02) a list, sequence, selection, `if`, call result or formula containing or computed from `R.Algorithm` yields only data. For the lone alias row `A = R.Algorithm` see [FWD-04](#law-fwd-04).

**Examples**

```katlang
Z = tick()
Show(x) = x, x
Ignore(x) = 0
Ignore(Z), Show(Z()), Z, Show(Z()), Z
```
⇒ `S[0, S[1, 1], 1, S[2, 2], 1]`

A supplied computation reads its names where it was written, even where the callee declares the same name ([NEED-01](#law-need-01)).

## REF — Call references: `meta`, `Invoke`, `Arguments`, `Algorithm`

A `meta` parameter captures the written invocation supplied to it without evaluating it. The **call reference** is an opaque run-scoped value (VAL-01) with [invocation plan identity](#law-cr-3). The plan has one **route**, which says what its written form invokes (CR-2), one sticky [supply](#sup--item-supply-slots-spread-and-capture) of argument cells (CR-9) and at most one **callee cell** (CR-13). `R.Invoke()` executes it afresh. `R.Arguments` is its **argument view**, a lazy read-only view of its [effective argument positions](#law-cr-10). `R.Algorithm` projects its callee. Capture, transport and comparison of a reference run nothing. The examples use `Capture(meta op) = op`, which hands the reference to the caller.

<a id="law-cr-1"></a>

### CR-1 — META is a binder capability

- `meta name` is a contextual modifier: `meta` followed on the same line by another pattern item. `F(meta)` and `meta = 3` keep the ordinary name.
- It may modify only a plain, fixed parameter name written once at the top level of an explicitly written ordinary parameter list.
- Collecting, nested, structural, literal, repeated and clause-family positions are `InvalidMetaParameter`. A host-built tree with an invalid placement is refused before evaluation with `IllegalInEval` (FORMAL-08). Only C# can represent a `meta` clause-family binder.
- An inferred parameter has no `meta` spelling.
- Formula lifting gives a caller an ordinary binding, which transports its cell into the callee's `meta` slot. Bare forwarding transports it the same way. A callable alias keeps its target's modes.

**Examples**

```katlang
F(meta) = meta
meta = 3
Run(meta op) = op.Invoke()
Inc(x) = x + 1
Alias = Run
Lifted = Run + 0
Forward(op) = Run
F(4), meta, Alias(Inc(1)), Lifted(Inc(2)), Forward(Inc(3))
```
⇒ `S[4, 3, 2, 3, 4]`

`F(meta *xs) = 0` / `1` is `InvalidMetaParameter`, `F((meta x, y)) = 0` / `1` is `InvalidMetaParameter`, and `F(meta x, x) = 0` / `1` is `InvalidMetaParameter`.

<a id="law-cr-2"></a>

### CR-2 — Written-order, inert capture

- After the ordinary cardinality check ([NEED-05](#law-need-05)), the one binder reaches a `meta` capture in written traversal order (NEED-04), so an earlier inspecting pattern's failure wins.
- Capture reifies the supplied cell: a pure read of its suspension, then one fresh ready cell holding the reference. Nothing executes: no target, no argument VALUE, no supply preparation, no spread, no route resolution. The original cell is not written.
- The capturable cells are the **written invocations**: a call whose callee is a name, a parameter or an argumentless dot path (every call the parser produces), and an argument-bearing dot edge `t.N(args)`, an explicitly empty list included. The decision is syntactic, total and evaluation-free, and it never asks what the form invokes.
- Every other cell is refused with `NotAnAlgorithm`: a value, a property read, a bare callable, an argumentless dot edge (`Box.G`, `5.Inc`), a computed or host-built callee, an existing reference, a collector. Nothing is evaluated to discover a call, and there is no implicit provenance.
- So `Box.Step(0)`, `Math.Abs(-3)`, `(Box.Step)(0)`, `op.Algorithm(op.Arguments*)`, `5.Add(1)` and `Box.V()` are captured, while `Box.Step`, `5.Inc` and a property read `Start` are not. Member or property access and explicit invocation stay distinct, and no cell changes kind by runtime lookup.
- A refusal to bind a `meta` parameter belongs to that binding, including a forwarded reference’s inner binding. Later route failures, cancellation, limits and other errors keep their own outcomes. See [META capture](../design/language-rules/call-by-need.md#call-references-meta-capture-and-invoke-callreference-s1-2026-10-17) for the binding diagnostic.

**The route**
- VALUE, `R.Invoke()`, reading the argument supply and obtaining a callee through `.Algorithm` when no callee is recorded classify the plan's route if needed. For loop setup and a callee established without a recorded route see [CR-9](#law-cr-9) and [CR-13](#law-cr-13). The first route established is never replaced. Capture, reference identity, obtaining or comparing the argument view and an empty selection need no route.
- The route is the ordinary decision for the written form, through the one dot decision ordinary evaluation takes ([DOT-01](#law-dot-01)). A route failure is the failure of the operation that classified, never an absent callable. It is not retained: a later route-dependent operation classifies again while no route is established (owner decision of 2026-12-04). So when a classification re-enters the same plan, the inner attempt's failure does not replace the outer attempt's own: with `Cap(meta op) = op`, `R = Cap(T.count())`, `N = R.Arguments.count` and `T = N.Algorithm`, the row `N` is `DemandCycle` either way. Only its context frames, which are presentation (Scope, item 1), show that the outer attempt's own failure is reported. See [Invocation routes](../design/language-rules/call-by-need.md#generalized-capture-the-plan-route-meta-s3-4-october-2026).
- **Call route.** A call of a name, parameter or grouped path `(t.N)(args)` other than `(t.Algorithm)(args)` has this route by syntax. Reading its supply never navigates the path. For `(t.Algorithm)(args)` distinguish the intrinsic from the call route, which applies when `t` declares `Algorithm`. On the call route a refusal of the declared member is reported when the callee is used. Both grouped forms supply just `args`.
- **Member route:** `t.N(args)` selecting a declared member. Classifying a dotted edge, including `t.Algorithm(args)`, checks the selected member's access even for a supply read. The callee is the argumentless path `t.N` and the supply is `args`.
- **`.Algorithm` route:** `t.Algorithm(args)` or `(t.Algorithm)(args)` when [DOT-01](#law-dot-01) selects the intrinsic. The callee is the link `t.Algorithm` (CR-15).
- **Extension route.** When [DOT-01](#law-dot-01) selects the extension, the call `F(t, args)` supplies the receiver first ([DOT-03](#law-dot-03)).
- **Intrinsic route:** `t.string(…)`, `t.Invoke(…)` or `t.Arguments(…)` when [DOT-01](#law-dot-01) selects one of these intrinsics. Capture is inert and legal, and the plan's VALUE is the intrinsic's ordinary evaluation. It has no callable, so every route-dependent reference operation is `NotAnAlgorithm` at that operation: `R.Invoke()`, `R.Algorithm`, `R.Algorithm(args)`, reading the supply of `R.Arguments`, and a loop over it. No intrinsic name is refused earlier than an equivalent runtime-selected intrinsic.
- The plan's original VALUE is the ordinary evaluation of the written form along its route, with the same charges and error kinds, over the plan's one supply.

**Examples**

```katlang
Ignore(meta op) = 0
Add(a, b) = a + b
Box = { public G(x) = x * 2 }
Ignore(tick()), Ignore(Box.G(1 / 0)), Ignore(5.Add(1)), Ignore(5.string()), tick()
```
⇒ `S[0, 0, 0, 0, 1]`

```katlang
Ignore(meta op) = 0
Step(x) = x
Start = Step(0)
Ignore(Start)
```
⇒ `NotAnAlgorithm`

`F((a, b), meta op) = 0` / `F(1 / 0, 5)` is `DivisionByZero`, while `F(meta op, (a, b)) = 0` / `F(5, 1 / 0)` is `NotAnAlgorithm`.

<a id="law-cr-3"></a>

### CR-3 — The supplied call cell identifies the invocation plan

- **Invocation plan identity** is the identity of the supplied call cell. It determines equality of call references. Any number of plain forwarding hops reach the original cell, so repeated `meta` observations of one cell yield one reference, before or after its VALUE completed, successfully or not.
- Distinct written calls are distinct references however alike they are spelled, for every invocation form. A rebuilt `op.Algorithm(op.Arguments*)` is a new plan, distinct from `op`'s, whose supply holds `op`'s original argument cells (CR-11).
- `==` compares plans by that cell, even when both calls select the same [callable](#law-alg-07). There is no ordering.
- A reference is generative: each evaluation of a written call cell is a new plan. So its identity follows the property cache (NEED-10): a bare property `R = Capture(F(1))` read twice is one reference, while the explicit call `R()` evaluates the body again and captures a new cell.

**Examples**

```katlang
Capture(meta op) = op
Two(meta a, meta b) = a == b
Hop(x) = Capture(x)
Both(x) = x + 0, Capture(x) == Hop(x)
F(x) = x
R = Capture(F(1))
Two(F(1), F(1)), Both(F(1)), R == R, R == R()
```
⇒ `S[false, S[1, true], true, false]`

<a id="law-cr-4"></a>

### CR-4 — The reference value

- Properties, parameters, lists, sequences, selection and `if` carry a call reference as a ready, opaque value ([VAL-01](#law-val-01)). It has no members or CALLABLE identity. Invoking it directly gives `NotAnAlgorithm`.
- For [CR-3](#law-cr-3)'s property `R = Capture(F(1))`, `R()` creates a fresh reference. The intrinsic `R.Invoke()` executes the captured call. Projection alone never does ([CR-5](#law-cr-5), [CR-16](#law-cr-16)).
- `==` compares references by plan identity. `R == 1` is `false`. `!=` negates equality ([CMP-03](#law-cmp-03)). References lack ordering and numeric, Boolean and text views. Consumers requiring one report their usual kind error.
- Recapturing the ready reference cell with `meta` gives `NotAnAlgorithm` ([CR-2](#law-cr-2)).

**Examples**

```katlang
Capture(meta op) = op
Inc(x) = x + 1
R = Capture(Inc(1))
[R][0] == R, if(true, R, 0) == R, (R, 2)[0] == R, count([R, R]), R == 1
```
⇒ `S[true, true, true, 2, false]`

`Capture(meta op) = op` / `Inc(x) = x + 1` / `R = Capture(Inc(1))` / `R + 1` is `TypeMismatch`.

```katlang
Twice(meta a) = Again(a)
Again(meta b) = b.Invoke()
Inc(x) = x + 1
Twice(Inc(1))
```
⇒ `NotAnAlgorithm`

<a id="law-cr-5"></a>

### CR-5 — `R.Invoke()` calls afresh with the plan's shared supply

- Apply [DOT-01](#law-dot-01) to the ordinary dot edge. Its member name `Invoke` never becomes an implicit parameter ([DOT-05](#law-dot-05)). The plain call `Invoke(x)` is unaffected.
- The argument list is a route fact, checked before the receiver is demanded. Bare `R.Invoke` is `IllegalInEval` and never executes. A written list forms its ordinary supply first and must supply nothing, so `R.Invoke(8)` fails with `ArityMismatch`: there are no replacement arguments.
- The receiver is read as `.string` reads it (DOT-08) and must be a reference of this run. Any other value, an argument view included, is `TypeMismatch`.
- Each `R.Invoke()` resolves the callee along the plan's route in the captured caller context, normalizes aliases and invokes afresh ([NEED-05](#law-need-05)). A member route checks access again. A family is redispatched. Normal charges and cancellation apply.
- All executions share the plan's one retained supply ([CR-9](#law-cr-9)). Preparation runs at most once, so spreads run once and each invocation binds the same argument cells.
- It never reads or writes the original cell's VALUE and is never a property read.

**Examples**

```katlang
Capture(meta op) = op
F(x) = x + tick()
H(x) = x, Capture(x).Invoke(), x
R = Capture(F(tick()))
R.Invoke(), R.Invoke(), H(F(10))
```
⇒ `S[3, 4, S[14, 15, 14]]`

`Invoke(x) = x + 1` / `5.Invoke()` is `TypeMismatch`, `Invoke(x) = x + 1` / `Invoke(2)` is `3`, and `(1 / 0).Invoke(8)` is `ArityMismatch`.

<a id="law-cr-6"></a>

### CR-6 — Call references stay within their run

- A reference never leaves its run. A reference at any depth in the materialized output gives `TypeMismatch`. In C# this check precedes automatic display reads. C# also refuses a reference anywhere in a setting after both reads (RUN-06) or in a whole host argument before the next demand (RUN-05) with `TypeMismatch`. `.string` rejects one as a non-number (DOT-08). Ordinary internal containers stay valid, and no reference display syntax exists.
- A host cannot construct a reference.

**Qualifications**
- C#-only: one ownership check guards every operation that decodes a reference, before any plan work and again after a successful invocation. A foreign run's reference is `IllegalInEval`. A run that has exited on success, failure or exception cannot execute again, and a cancelled, resource-terminal or required-source-failed run cannot be revived. A host operation that returns a reference breaks the host contract and fails loud. Serial Lean has one run per state and no cross-run channel.

**Examples**

```katlang
Capture(meta op) = op
Inc(x) = x + 1
[Capture(Inc(1))]
```
⇒ `TypeMismatch`

```katlang
Capture(meta op) = op
Inc(x) = x + 1
R = Capture(Inc(1))
[R, 2][1], (R, 1)[1]
```
⇒ `S[2, 1]`

<a id="law-cr-7"></a>

### CR-7 — Plan retention is decided once and is unobservable

*C#-only by design.*

- The run decides once, before forming any supply, whether to retain invocation plans. Every reachable capture must have its plan, including a capture in a deferred unit.
- Retention changes no outcome, effect or charge and can never cause a language refusal. See [META capture](../design/language-rules/call-by-need.md#call-references-meta-capture-and-invoke-callreference-s1-2026-10-17) for the C# retention decision (CR-7).

<a id="law-cr-8"></a>

### CR-8 — Obtaining the `R.Arguments` view does not read its supply

- Apply [DOT-01](#law-dot-01) to the ordinary dot edge. Its member name `Arguments` never becomes an implicit parameter ([DOT-05](#law-dot-05)). The plain call `Arguments(x)` is unaffected.
- It is a property: any written argument list, `R.Arguments()` included, is `IllegalInEval` before anything is formed or demanded.
- The receiver is read as `Invoke` reads it and must be a reference of this run. Any other value, an argument view included, is `TypeMismatch`.
- Obtaining the view is inert: no target or route resolution, supply preparation, argument VALUE, allocation of cells or cloning. It yields the reference's one read-only view, whether or not the original VALUE completed. For reads of the supply see [CR-9](#law-cr-9).
- A view equals only itself, never its reference, and is never invocable.

**Examples**

```katlang
Capture(meta op) = op
F(a, b) = a + b
R = Capture(F(1 / 0, (1 / 0)*))
R.Arguments == R.Arguments, R == R.Arguments
```
⇒ `S[true, false]`

<a id="law-cr-9"></a>

### CR-9 — The view's supply and loop-step timing

- Every view operation that reads the supply reads the plan's one sticky supply: the recorded preparation, or exactly one formation through the ordinary former in the plan's caller context, shared with the original VALUE and every `Invoke()`. The target is never dispatched.
- Reading the supply (for example `R.Arguments.count`) first establishes the route if needed ([CR-2](#law-cr-2)), even if loop setup already prepared the arguments. This includes the access check on a dotted member route. If selection needs a runtime receiver, it shares that receiver's one demand, with its effects or failure. A refusal stops the read before any new supply formation. The target does not run.
- For grouped `(t.N)(args)` and `(t.Algorithm)(args)`, [CR-2](#law-cr-2) explains which checks the supply read requires. Neither supplies the receiver.
- An extension's receiver is supplied: `5.Add(1)` supplies `5, 1`. A member's receiver selects the member and is not supplied. An intrinsic route has no supply (CR-2).
- Preparation demands no ordinary argument VALUE. Each ordinary spread reached under [SUP-02](#law-sup-02) runs once for the plan. All observers share the preparation, including any failure.

**Qualifications**
- **Loop-step selection and access (C2-1).** Setup decides a selection when the effective supply depends on it. Setup reuses any recorded route. For a dotted step or grouped `Algorithm` step with no recorded route it establishes the callee cell without recording the route ([CR-13](#law-cr-13)). Other steps follow [CR-2](#law-cr-2). The call route of an ordinary grouped path does not select a member.
  - **Selection at setup.** For an unrouted dotted `t.N(args)` with `N` other than `Algorithm`, a member supplies `args` and an extension supplies `t, args`. Select the edge at setup, including any required runtime receiver read. A failure of this selection stays at setup, as do checks of the step's shape that read no member and run nothing, including refusal of an intrinsic-shaped step ([CR-2](#law-cr-2)).
  - **Selection at projection.** A grouped `(t.N)(args)` and an `Algorithm` step, dotted or grouped, supply exactly `args` whatever the selection ([DOT-09](#law-dot-09)). Setup needs no member selection for them. The required receiver read and member selection wait for the first iteration's projection, whatever the receiver ([DOT-01](#law-dot-01)).
  - **Preparation and access.** Prepare the effective arguments, including their explicit spreads, before `repeat` demands its count. In every spelling check the selected member's access when the first iteration uses the edge, after that count. Zero rounds skip projection and this access check, including any selection deferred to projection. Setup refusals still apply.
  - **Static boundary.** [RES-08](#law-res-08) still refuses a statically impossible read before execution, for example `G.Algorithm(1)` or `G.F(1)` outside a `G` whose member needs `G`'s parameter.

**Examples**

```katlang
Capture(meta op) = op
Add(a, b) = a + b
Box = { public G(x) = x * 2 }
E = Capture(5.Add(1))
M = Capture(Box.G(2))
E.Arguments.count, E.Arguments[0], E.Invoke(), M.Arguments.count, M.Invoke()
```
⇒ `S[2, 5, 6, 1, 4]`

```katlang
Cap(meta r) = r
Mark(t, v) = if(t >= 0, v, v)
K(x) = x + 1
Ref = Cap(K(1))
F(y) = {
  R = y
  repeat((R.Algorithm)(1), tick()), tick()
}
F(Mark(tick(), Cap(Ref())).Algorithm)
```
⇒ `S[2, 3]`

The count's `tick()` is 1, so the step `K` runs once (`2`); the receiver's `tick()` runs at that first iteration and is 2, and the final `tick()` is 3. With a count of `0` the result is `S[1, 1]`: the receiver never runs (`loop-step-inline-algorithm-setup-projects-nothing`, `loop-step-inline-algorithm-projects-when-the-step-runs`). With `G(x) = { public F(z) = z + x ⏎ 0 }` and `Use(G)`, `Use(y) = repeat(y.F(1), 0)` is `1`, `repeat(y.F(1), 1)` is refused at the first iteration and `repeat(y.F(1), tick()), tick()` after the count's `tick()`; the member `Algorithm(z)` gives the same in every spelling (`loop-step-member-check-runtime-receiver-*`, `loop-step-algorithm-member-check-runtime-receiver-*`).

<a id="law-cr-10"></a>

### CR-10 — Selection and collection builtins on an argument view

- **Whole view as collection.** `count`, `first` and `last` read the effective supply under [CR-9](#law-cr-9). `R.Arguments.count` and `count(R.Arguments)` give its length, explicit spreads and an extension's receiver included, without demanding the supplied argument cells.
  - `first` and `last` demand only the first or last cell respectively. An empty supply gives the ordinary `BadIndex`.
  - All other collection builtins, and `atoms`, give `TypeMismatch` for the view itself. They neither materialize it nor treat it as one position. A collection containing a view remains ordinary. For nested views in `atoms` see [COLL-10](#law-coll-10).
- **Postfix selection.** Selection over a view keeps ordinary selection order and validation. An empty selection reads nothing: no supply, no route. Each selector is demanded and validated before it reads the supply. A non-number is `TypeMismatch`, and a negative or non-whole number is `BadIndex`. A valid index then reads the supply (`BadIndex` past its end) and demands only the selected cell. Its whole VALUE is selected before the next selector is demanded ([SEQ-05](#law-seq-05)).
- Repeated selection reuses the cell's memoized outcome, success or failure. Spread and unpacking follow [CR-11](#law-cr-11) and [VAR-05](#law-var-05).

**Examples**

```katlang
Capture(meta op) = op
F(*x) = 0
R = Capture(F(tick(), 1 / 0, (2, 3)*))
R.Arguments.count, R.Arguments[0], R.Arguments[0], first(R.Arguments), R.Arguments[], last(R.Arguments)
```
⇒ `S[4, 1, 1, 1, S[], 3]`

```katlang
Capture(meta op) = op
Add(a, b) = a + b
R = Capture(Add(tick(), tick()))
R.Arguments[tick(), tick() - 2]
```
⇒ `S[2, 2]`

The first tick selects index 1. Reading that cell gives 2. The next selector computes `3 - 2`, so it reads the same cached position.

```katlang
Capture(meta op) = op
F(*x) = 0
R = Capture(F((1 / 0)*))
R.Arguments[-1]
```
⇒ `BadIndex`

```katlang
Capture(meta op) = op
F(a, b) = 0
R = Capture(F(1, 2))
sum(R.Arguments)
```
⇒ `TypeMismatch`

<a id="law-cr-11"></a>

### CR-11 — The cell-preserving spread

- In an argument or selector supply, a spread slot whose last star opens a view (`F(R.Arguments*)`, `F((R.Arguments)*)`, `X[R.Arguments*]`) transports the plan's original cells, in order, each with its own written source. The transfer neither prepares the supply again nor demands a position.
- So undemanded arguments stay suspended, callable arguments stay callable, and destination and original share memoized VALUEs.
- A star that would open a view into values is `TypeMismatch`: any spread in a value position (`[R.Arguments*]`, `(R.Arguments*, 1)`, a spread row) and an inner star of a stacked spread (`F(R.Arguments**)`). Every other spread is unchanged.

**Examples**

```katlang
Capture(meta op) = op
F(a, b) = 0
Use(x, f) = f(1) + x
G(a) = a, a
Inc(z) = z + 1
R = Capture(F(5, Inc))
T = Capture(G(tick()))
Use(R.Arguments*), G(T.Arguments*), T.Arguments[0], tick()
```
⇒ `S[7, S[1, 1], 1, 2]`

```katlang
Capture(meta op) = op
F(a, b) = 0
R = Capture(F(1, 2))
[R.Arguments*]
```
⇒ `TypeMismatch`

<a id="law-cr-12"></a>

### CR-12 — Argument views can pass within a run but cannot cross the host boundary

- A view obeys CR-4 and CR-6 unchanged. It is opaque and has no text: run results and host-operation arguments and returns refuse it at any depth, and `.string` rejects it as a non-number.
- Assignment deconstruction reads a view's supply, unpacking its positions into targets ([VAR-05](#law-var-05), Q-84). For selection and collection builtins see [CR-10](#law-cr-10) and for spread see [CR-11](#law-cr-11). Everything else keeps the view whole. A plain definition retains it, a fixed parameter binds it as one value, and a list or sequence that contains it is opened as that list or sequence.

**Qualifications**
- C#-only: every view operation (obtaining, preparing, counting, selecting, spreading, unpacking) passes the run-ownership check before plan work and again after it, so foreign, ended, cancelled, resource-terminal and required-source-failed runs are refused.

**Examples**

```katlang
Capture(meta op) = op
F(a, b) = 0
R = Capture(F(1, 2))
[1, [R.Arguments]]
```
⇒ `TypeMismatch`

```katlang
Capture(meta op) = op
F(a, b) = 0
R = Capture(F(1, 2))
V = R.Arguments
saved = V
x, *rest = [V]
*all = V
saved == V, x == V, count(rest), all
```
⇒ `S[true, true, 0, L[1, 2]]`

<a id="law-cr-13"></a>

### CR-13 — The callee cell

- Every invocation plan has at most one canonical callee cell: its route's callee, supplied in the plan's captured caller context through the ordinary supply-cell construction.
- The callee is the written callee of a call route, the argumentless member path of a member route, the link `t.Algorithm` of the `.Algorithm` route, and the lexical fallback of an extension route. An intrinsic route has none.
- A parameter callee is that parameter's existing cell (NEED-01), and a name callee an identity-only cell over the name.
- In ordinary use, after route selection ([CR-2](#law-cr-2)), the first observation that successfully obtains the callee cell establishes it. Establishing the cell evaluates, prepares and demands nothing. Establishing the route itself may demand a runtime-projection receiver (CR-9).
- **A loop step's cell before its route (C2-1).** At setup under [CR-9](#law-cr-9) a dotted step other than `Algorithm` gets the selected member path or extension's lexical fallback. An `Algorithm` step gets the link `t.Algorithm` with its one receiver cell on either route. Other grouped steps get the written callee. The plan's VALUE, `Invoke()` and `.Algorithm` share this cell. A later `.Algorithm` reads the recorded cell without classifying the route (`NeedPlan.calleeCell`, `calleeCell_recorded`, `OrdinaryAlgorithmMemberTests`).
- A refused transport returns its error to the current observation. The slot stays available for a later attempt. Once the parameter becomes available, the plan can retain its original cell. Every subsequent observation (CALLABLE projection, bare VALUE, fresh invocation) uses the first successfully published cell.
- The callee cell belongs to the plan's run. It is available whether or not the plan's own VALUE completed, and using it never reads or writes that VALUE.

**Qualifications**
- C#-only: concurrent establishments may produce several candidates. The first successful publication wins. A racing refusal returns to its own caller and leaves the published cell in place. See `SuccessfulTransportPublicationTests` and correspondence ledger E-22 (v).

**Examples**

```katlang
Capture(meta op) = op
F(y) = y + tick()
H(x) = x, Capture(x).Algorithm(100), x
H(F(10))
```
⇒ `S[11, 102, 11]`

`Capture(meta op) = op` / `Add(a, b) = a + b` / `Apply(f, x) = f(x)` / `R = Capture(5.Add(1))` / `Apply(R.Algorithm, 7)` is `ArityMismatch`.

<a id="law-cr-14"></a>

### CR-14 — The `.Algorithm` intrinsic

- The `Algorithm` intrinsic selected by [DOT-01](#law-dot-01) reads its receiver exactly as `Invoke` and `Arguments` read theirs and requires a call reference of the current run. A number, text, list, argument view or ordinary computed value is `TypeMismatch`. A foreign or ended run's reference is `IllegalInEval`.
- It denotes the decoded plan's callee cell, in three uses.
- **CALLABLE use.** A supplied or forwarded argument, a callback, a loop step or a callee (`(R.Algorithm)(x)`) uses the callee cell's CALLABLE.
- **Bare read.** `R.Algorithm` is the callee cell's VALUE: the captured callee read as an ordinary value in its captured context, with its ordinary zero-supply demand, property cache, computation or arity rejection.
- **Fresh call.** `R.Algorithm(args)` is an ordinary invocation ([NEED-05](#law-need-05)) of the callee cell's CALLABLE with exactly the newly written `args`. `R.Algorithm()` supplies nothing and is never `R.Invoke()`. A callee with no CALLABLE identity is `NotAnAlgorithm`.
- A family is redispatched by the new supply, and a nested callee keeps its owner's activation, never the consumer's names. No builtin or optimizer treats a projected callee specially.
- The plain call `Algorithm(x)` is unaffected. The front end never infers the member name `Algorithm` as an implicit parameter.
- Member access does not navigate through the intrinsic edge: `R.Algorithm.n` is the extension call `n(R.Algorithm)`, and `R.Algorithm.n(args)` the extension call `n(R.Algorithm, args)`.
- Obtaining the callee cell does not form the plan's supply. Obtaining the `R.Arguments` view alone needs no route. Reading its supply, including by `R.Arguments*`, can require route selection and access checks ([CR-2](#law-cr-2), [CR-9](#law-cr-9)). For spreads during preparation see [SUP-02](#law-sup-02). Invocation is separate.
- Where the captured route supplies a callable and an argument supply, `R.Algorithm(R.Arguments*)` reconstructs the invocation by calling that callee afresh over the original argument cells shared with `R.Invoke()`. Calling `R.Algorithm` with new arguments leaves the retained supply unchanged.
- An intrinsic route (`.string`, `.Invoke` or `.Arguments` under [DOT-01](#law-dot-01), [CR-2](#law-cr-2), [CR-13](#law-cr-13)) has neither a callee nor an argument supply. Capture succeeds and the original VALUE keeps the intrinsic's behavior. `R.Algorithm`, `R.Algorithm(args)` and `R.Invoke()` each fail with `NotAnAlgorithm`. Obtaining `R.Arguments` alone is inert (CR-8). Reading its supply, as `R.Arguments.count` does, fails with `NotAnAlgorithm` (CR-9).
- A written `R.Algorithm(args)` or `(R.Algorithm)(args)` is itself a written invocation. `meta` captures it as a new plan on the `.Algorithm` route, so `R.Algorithm(R.Arguments*).while` loops the captured step from its original arguments. Its original VALUE keeps this intrinsic's semantics and accounting.
- `A = R.Algorithm` is a runtime reference to the captured callee, whatever its arity (FWD-04). Where that callee has a CALLABLE identity, `A(9)` is the fresh call `R.Algorithm(9)`, `A()` the fresh `R.Algorithm()`, and `Apply(A, 9)` passes the callee. Without one, FWD-04's value view applies: with `Capture(meta op) = op`, `Mk(g) = Capture(g(1))` and `R = Mk(5)`, `A(9)` is `ArityMismatch`, while `R.Algorithm(9)` is `NotAnAlgorithm`. Bare `A` is the link's VALUE.

**Qualifications**
- **Member and alias uses (C2-1).** [DOT-01](#law-dot-01) applies in every position and to every receiver, including a static path, parameter, computed value, runtime-target alias or alias of one. A duplicate or inaccessible member cannot yield the intrinsic. In a callable alias's row with `R = y`, `A = R.Algorithm` is `A = y.Algorithm` ([FWD-04](#law-fwd-04)). For ordinary supply reads see [CR-2](#law-cr-2) and for loop timing see [CR-9](#law-cr-9). With `Box = { public Algorithm(z) = z * 10 ⏎ 0 }` and `F(Box)`, `F(y) = { R = y ⏎ A = R.Algorithm ⏎ A(1) }` is `10`, as are `(y.Algorithm)(1)`, `A = y.Algorithm ⏎ A(1)`, `(R.Algorithm)(1)` and `R.Algorithm(1)` (`runtime-alias-algorithm-member-*`).

**Examples**

```katlang
Capture(meta op) = op
F(0) = 10
F(n) = n * 2
Apply(f, x) = f(x)
R = Capture(F(0))
Apply(R.Algorithm, 3), (R.Algorithm)(4), R.Algorithm(5), R.Algorithm(R.Arguments*), R.Invoke()
```
⇒ `S[6, 8, 10, 10, 10]`

```katlang
Capture(meta op) = op
Z = tick()
R = Capture(Z())
R.Algorithm, Z, R.Algorithm(), R.Algorithm(), R.Algorithm
```
⇒ `S[1, 1, 2, 3, 1]`

`Capture(meta op) = op` / `Square(x) = x * x` / `R = Capture(Square(5))` / `R.Algorithm` is `ArityMismatch`, and `Algorithm(x) = x + 1` / `5.Algorithm` is `TypeMismatch`.

```katlang
Capture(meta op) = op
Box = { public N = 1
7 }
N(x) = 9
R = Capture(Box())
R.Algorithm, R.Algorithm.N
```
⇒ `S[7, 9]`

<a id="law-cr-15"></a>

### CR-15 — VALUE and CALLABLE share one receiver cell for a supplied `.Algorithm` link

- A supplied `X.Algorithm` is one link cell. Its VALUE and CALLABLE share the first successfully established receiver cell. A refused transport can be retried on the same link under CR-13.
- Each channel demands that one receiver VALUE, at most once per written slot with its effects and failures shared, decodes the same reference and delegates to the same callee cell's corresponding channel.
- The link's VALUE is the callee's VALUE, passed through as the callee reports it.
- The link's CALLABLE is a runtime projection, sharing its completion and cycle checks under NEED-09. It never demands the link's own VALUE or the callee cell's VALUE.
- A plan on the `.Algorithm` route has such a link as its callee cell. Its one receiver cell is demanded at most once for the plan and is shared by the plan's VALUE, every `Invoke()`, its `.Algorithm` and a loop over it. Its first demand is the ordinary invocation receiver read, and a parameter receiver is that parameter's own cell.
- An invocation returns a receiver transport refusal immediately. After successful transport it takes the ordinary parameter receiver read, its checkpoint and error provenance included. Transporting the cell never replaces that read with an uncharged raw demand.
- A different written occurrence is a different plan with its own receiver.

**Qualifications**
- **A loop step's link (C2-1).** [CR-13](#law-cr-13) supplies this link even when the edge will call a declared member. Use [CR-9](#law-cr-9) for timing and [DOT-01](#law-dot-01) for selection.

**Examples**

```katlang
Capture(meta op) = op
Inc(x) = x + 1
Mk(k) = tick(), Capture(Inc(k))
Twice(f) = f(1), f(2)
Twice(Mk(0)[1].Algorithm), tick()
```
⇒ `S[S[2, 3], 2]`

<a id="law-cr-16"></a>

### CR-16 — What obtaining and using `R.Algorithm` does (qualified inertia)

- Obtaining it evaluates the receiver through the receiver's ordinary VALUE route, once per link, with that computation's effects, failures, dependencies and source admission, and decodes the reference through the ordinary ownership check.
- CALLABLE use then projects the callee cell's identity. This is identity-only resolution in the captured context, except that a callee route through another runtime projection demands that projection's own receiver, each such cell at most once.
- Bare VALUE use is the callee cell's VALUE, and fresh invocation is an ordinary call.
- Projection itself never executes the plan's captured invocation, prepares or reads its original argument supply, opens its original spreads, demands an argument cell as an argument, reads or writes the plan owner's VALUE, or changes the reference.
- A failure of receiver VALUE, decode (ownership included) or a projection on the callee route is the projection's failure (NEED-06). The completed link retains it as its CALLABLE outcome with its original kind, and a parameter-rooted path over it propagates it.
- A re-entry is NEED-09's flow-local `DemandCycle`.

**Qualifications**
- **Scope (C2-1).** These obligations apply to the intrinsic selected by [DOT-01](#law-dot-01). A declared `Algorithm` follows the same member rules as `N` in `R.N`. For member access during ordinary plan classification see [CR-2](#law-cr-2) and for loop steps see [CR-9](#law-cr-9).

**Examples**

```katlang
Capture(meta op) = op
Apply(f, x) = f(x)
G(o) = 7
Bad = 1 / 0
Use(p) = Apply(p.G, 0)
Use(Bad.Algorithm)
```
⇒ `DivisionByZero`

```katlang
Capture(meta op) = op
Apply(f, x) = f(x)
G(o) = 7
Use(p) = Apply(p.G, 0)
Use(5)
```
⇒ `NotAnAlgorithm`

```katlang
Capture(meta op) = op
Hold(g) = Capture(g(0))
R = Hold(R.Algorithm)
R.Algorithm(1)
```
⇒ `DemandCycle`

<a id="law-cr-17"></a>

### CR-17 — A builtin may declare META parameters

- A builtin's one fixed-arity signature may declare `meta` parameters. After supply formation and the arity check, the same binder as for a user algorithm binds the cells in written order. [CR-2](#law-cr-2) governs inert capture and refusal. The native arm runs over the bound environment with the usual run-continuation check.
- Every route to a builtin reaches it through the one builtin dispatch, with supplied cells: a direct or dot-fallback call, an alias, a higher-order parameter, a loop step, `Invoke()`. A callback's element cells are ready data, which `meta` refuses.
- A `meta` position has the CALLABLE lifting role: it transports its cell.
- `while(meta step)` and `repeat(meta step, count)` are the two META builtins. Neither dispatches the captured call itself. They use its canonical callee cell ([CR-13](#law-cr-13)) as the step and its one sticky supply as the initial state ([LOOP-01](#law-loop-01)). [CR-9](#law-cr-9) governs their setup and distinguishes it from an ordinary argument-view supply read.
- `W(step) = while(step)` forwards the supplied call. `W(meta step) = while(step)` hands on a reference, which the inner capture refuses (CR-4).

**Examples**

```katlang
Step(x) = x + 1, x < 3
Box = { public S(x) = x + 1, x < 3 }
Loop(meta op) = op.Algorithm(op.Arguments*).while
W = while
Lifted = while + 0
Step(0).while, W(Step(0)), Lifted(Step(0)), Box.S(0).while, Math.Abs(-3).repeat(2), Step(0).Loop
```
⇒ `S[3, 3, 3, 3, 3, 3]`

```katlang
Ten(x) = x * 10
repeat(Ten(tick()*), tick())
```
⇒ `100`

`Step(x) = x + 1, x < 3` / `Start = Step(0)` / `Start.while` is `NotAnAlgorithm`, and `Z(*xs) = xs.count > 5` / `Z().while` is `S[]`.

## VAR — Collecting bindings, deconstruction, and forwarding

A [collecting binding](#law-var-01) (`*name`) gathers exactly the items allocated to it, without opening or inspecting them. A collecting parameter can retain a slice of [cells](#need--call-by-need-supplied-computations-demand-and-transport) even after a [whole read](#law-var-03) builds one exact list. In this family **capture** means only SUP-06's supply-to-value operation, and a parameter pattern is called a parameter. A **lone reference body** is a non-root body whose one written row is a bare name or an argumentless dot path. See [FWD-02](#law-fwd-02) for closed bodies and [FWD-03](#law-fwd-03) and [FWD-04](#law-fwd-04) for open ones. SUP governs supplies and spread, CALL argument binding, DOT the dot receiver, PAT nested patterns and failure order, HO callbacks, and LOOP loop state.

<a id="law-var-01"></a>

### VAR-01 — A collecting binding collects exactly its allocated items as one exact list

- A collecting binding `*name` binds `name` to one list value. The operation is `collect : Supply -> ListValue`.
- The list's elements are exactly the items the binder allocated to that binding, in supply order, each unchanged: zero items give `[]`; one item gives `[item]`, never erased to `item`; several items give `[a, b, …]`.
- The collected value always has emitted count 1, `[]` included.
- A collector takes even a sequence, list, `()` or `[]` as one element under [SEQ-03](#law-seq-03). It neither normalizes nor inspects the item.
- A collector counts supplied arguments, while `x.count` on a fixed parameter counts one value's elements.
- With `Coll(*xs) = xs`, `Coll(A)` collects an ordinary value `A` as one element. `Coll(A*)` collects the items of its [one-level view](#law-seq-03). A scalar gives the same collected list in both calls.
- Count the items by [SUP-01](#law-sup-01) after elaboration. See [SUP-02](#law-sup-02) for `v*`.

**Qualifications**
- Two explicit openers act before allocation and are not collector behaviour: a nested pattern `F((*xs))` opens its one slot's value first (PAT-08), and assignment deconstruction opens its right-hand side first (VAR-05).
- A fixed-arity collection builtin applies [SEQ-03](#law-seq-03) to its one bound `collection` parameter ([COLL-03](#law-coll-03)). Thus `count((10, 7))` is `2`, while `Cnt(*xs) = xs.count` / `Cnt((10, 7))` is `1`.
- After binding, the collected value is an ordinary exact list (SEQ: `[7] != 7`, `[] != ()`).
- Callbacks supply each element as one argument (HO-02): `Coll(*xs) = xs` / `[(1, 2)].map(Coll)` is `[[(1, 2)]]`.

**Examples**

```katlang
Coll(*xs) = xs
Cnt(*xs) = xs.count
CntValue(x) = x.count
Coll(), Coll(7), Coll(()), Coll((1, 2)), Coll([1, 2]), Coll((1, 2)*), Cnt((10, 7)), Cnt((10, 7)*), CntValue((10, 7))
```
⇒ `S[L[], L[7], L[S[]], L[S[1, 2]], L[L[1, 2]], L[1, 2], 1, 2, 2]`

With `A = [7]`, `Coll(A)` gives `[[7]]` and `Coll(A*)` gives `[7]`, yet `Cnt(A)` and `Cnt(A*)` both return `1`. `Cnt` reads the length of the retained slice without demanding its elements ([NEED-07](#law-need-07)). With an empty list, `Coll([])` gives `[[]]` and `Coll([]*)` gives `[]`.

<a id="law-var-02"></a>

### VAR-02 — One collector per pattern level; fixed positions bind from both ends first and the collector takes the exact middle

- A collecting binding may appear in three positions only: an ordinary explicit parameter list; a nested structural pattern, sequence `(…)` or list `[…]` (`F([h, *t])`, `F((a, [b, *c]))`), in an ordinary definition and in a clause family alike; and a deconstruction head.
- It is never legal directly among a clause family's call arguments, multi-clause or literal-headed (`F(head, *rest)`, `F(*xs)`): a family has one fixed call arity, so such a binding is `InvalidCollectingBinding` (PAT-03, PAT-04, Q-47). The whole same-name group is classified first (PAT-01), so a single literal-free clause keeps its top-level collecting parameter. A collecting binding is never inferred from an unresolved name.
- Each pattern level (one list, or the item list of one nested group) contains at most one collecting binding, and a collecting binding's name is never repeated elsewhere in the parameter pattern list. A violation of either limit is the front-end error `InvalidCollectingBinding`.
- **Allocation.** Take a level with `n` top-level patterns and a collector at index `i`. The level accepts at least `n − 1` supplied items; without a collector it accepts exactly `n`. The first `i` items bind the prefix patterns, the last `n − i − 1` items bind the suffix patterns, and the collector collects the remaining middle exactly (VAR-01), possibly zero items.
- **Fixed positions.** Each non-collecting top-level pattern, a nested group included, consumes exactly one supplied item. A fixed name binds its item unchanged and never opens it. [Call arity](#law-call-04) counts supplied items.
- **Inferred signatures are held to the rules of written ones.** A signature the front end infers must be one a programmer could write. One validator decides every signature: no one-item sequence pattern (PAT-06), at most one collecting parameter per pattern level (this rule), and no repeated name that includes a collector (a repeated fixed name stays a constraint, PAT-09).
  - It applies to a written head and to an inferred one. Before evaluation it applies all three rules to every host-built user signature anywhere in the tree, a host-built parent scope's open targets and properties included, where each violation is `IllegalInEval`. Both engines hold every level of a host-built clause-family head to the two collector rules too, and refuse a head with a collecting binder directly among its call arguments, each as `IllegalInEval` (FORMAL-02).
  - Validity belongs to the settled signature (PAR-08). An intermediate round of a recursive inference refuses nothing; a violation the settled state keeps is the definition's error.
  - A lift that would compose an invalid signature gives `InvalidCollectingBinding` during elaboration, even for an unused definition. See [Inferred signatures](../design/language-rules/ownership-and-lookup.md#inferred-signatures-are-held-to-the-rules-of-written-ones-x-02-september-30-2026) for the diagnostic.
  - A collecting name shared by two callees is one binding. Collectors in their own groups stay legal, and a collector-only callee is never lifted (PAR-07). The loops have no collector, so `K = while + repeat` is `K(step, count)`, sharing `step` by name.

**Qualifications**
- The minimum supply also governs zero-argument value demand ([CALL-05](#law-call-05)). A named user algorithm whose only parameter is a collector accepts a bare read. If it also needs a fixed argument, the same demand gives `ArityMismatch`.
- Allocation inside a nested group happens after that group's value is opened (PAT-08): `F((*a), *b) = a, b` / `F((1, 2), 3, 4)` gives `([1, 2], [3, 4])`.
- When a binding fails and a name repeats across the collector, which error is reported first is owned by PAT-10 (the NEED-04 inspection order).
- Loop-state binding uses the same one binder and the same arithmetic (LOOP); only its cardinality failure is reported as the loop-state `ArityMismatch`.
- A callback element is one argument (HO-02), so `[(1, 2, 3)].map(F)` with `F(first, *rest)` binds `rest = []`: `F(first, *rest) = rest` / `[(1, 2, 3)].map(F)` is `[[]]`.
- `open` refuses a collecting-only provider, although it is value-demandable (MOD-04).

**Examples**

```katlang
F(x, *middle, z) = middle
G(x, *rest) = x, rest
F(0, 9), F(0, 1, 2), F(0, (1, 2), 3, 4), G((1, 2))
```
⇒ `S[L[], L[1], L[S[1, 2], 3], S[S[1, 2], L[]]]`

`F(x, *middle, z) = middle` / `F((1, 2))` is `ArityMismatch`. `F(*a, *b) = a` / `1` is `InvalidCollectingBinding`, and so are `P(x, *x) = x` / `1` and `C(0) = 0` / `C(*xs) = xs` / `1`. Inside a family's patterns the same two rules hold: `F([]) = 0` / `F([*a, *b]) = 1` / `1` and `F([]) = 0` / `F([x, *x]) = 1` / `1` are `InvalidCollectingBinding`, while `Tail([]) = []` / `Tail([head, *rest]) = rest` / `Tail([1, 2, 3])` gives `L[2, 3]` (PAT-04).

`C1(a, *p) = a` / `C2(b, *q) = b` / `K = C1 + C2` / `1` is `InvalidCollectingBinding`, whether or not `K` is called. `C1(a, *p) = a` / `C3(b, *p) = b` / `K = C1 + C3` / `K(1, 2, 3)` is `4`: the signature is `K(a, *p, b)`.

<a id="law-var-03"></a>

### VAR-03 — Which bindings retain a known slice and what a whole read demands

- A collecting binding `*name` at the top level of a parameter list retains an exact slice of the supplied argument cells (NEED-01): the cells VAR-02 allocates to it, in supply order.
- A structural collector at any pattern depth takes its slice from data that is already complete ([NEED-04](#law-need-04)). Its cells hold only values. `P([a, *rest]) = rest.count` / `P([1, 1 / 0, 5])` fails with `DivisionByZero` while obtaining the input. Reading only `a` or spreading `rest*` gives the same failure. The same applies to a sequence pattern. For `P(a, *rest) = a`, the distinct call `P(1, 1 / 0, 5)` returns `1`. Assignment and argument views follow [VAR-05](#law-var-05).
- **Collecting.** Binding the slice demands no element's VALUE and projects no element's CALLABLE identity. An unused collected argument is never evaluated, whether it is a callable that requires arguments, a failing calculation or an output-less block.
- **Known slice.** A collector cell retains its own slice of known length, including in an enclosing body or when transported whole through a fixed parameter ([NEED-01](#law-need-01)). A suspended name or accessible static member path reaching a parameter through transparent references alone (`A = xs`, `B = A`, `Box.A`, [FWD-03](#law-fwd-03)) retains whatever slice that parameter's cell retains in the captured context. Thus `Pass(A)` and `Pass(Box.A)` keep their own argument cells and still retain the slice, even after VALUE completion. A runtime-only path does not qualify. [NEED-07](#law-need-07) governs re-supply.
  - A callable passed on this way can be invoked afresh ([NEED-06](#law-need-06)). Its VALUE demands share the original computation ([NEED-02](#law-need-02)).
  - For bare forwarding from collector to collector see [FWD-02](#law-fwd-02) and [NEED-07](#law-need-07).
  - An output row `name*` constructs a result. When the row is reached, read the elements' VALUEs left to right. Its items carry no CALLABLE identity ([ALG-02](#law-alg-02)). A loop step follows the same rule in its own row order ([LOOP-02](#law-loop-02), [LOOP-03](#law-loop-03), [LOOP-06](#law-loop-06)).
- **Reading the collector as a value.** A [whole read](#law-val-06) of `name` demands every top-level item left to right to build one exact list (VAR-01), stopping at the first failure. A callable element gives the same zero-argument verdict as through a fixed parameter (CALL-05). Only the five observers in [NEED-07](#law-need-07) can read a retained slice selectively.
- **No capability is invented.** The collector itself is one collection-valued computation with no CALLABLE identity: invoking it unspread is `NotAnAlgorithm`. A value, a capture, or a computed or selected result that passes through a collector stays value-only ([ALG-02](#law-alg-02)).
- **Other operands.** Apply [CR-11](#law-cr-11) to argument views. [SUP-02](#law-sup-02) governs list literals, call results, selections, properties and member paths outside the transparent chain, structural carriers (`A = { xs }`), and fixed parameters holding ordinary lists or callables. None retains a collector slice. See [SEQ-03](#law-seq-03) for nested items.
- Each cell raises its own failure on demand. Static validation and supply formation can reject the call earlier ([NEED-05](#law-need-05), [CALL-02](#law-call-02)). Supply cardinality (VAR-02), selection by binding name ([PAR-07](#law-par-07)), compatibility in bare forwarding ([FWD-02](#law-fwd-02)), parameter ownership ([PAR-03](#law-par-03), [PAR-07](#law-par-07)) and the structural-pattern kinds (PAT-06) are unchanged.

**Qualifications**
- Collectors and fixed parameters agree on unused arguments: `Bad = 1 / 0` / `Fix(x) = 1` / `Ignore(*xs) = 1` / `Fix(Bad), Ignore(Bad)` is `S[1, 1]`. An unused output-less block is no error either, while reading it is `MissingOutput` ([VAL-05](#law-val-05)).
- With `Coll(*ys) = 0`, `F(1 / 0)` returns `0` in both C# and Lean for either definition of `F` below.
  - Through a name, `F(*xs) = { A = xs` / `Coll(A*) }`. Passing `A` unspread as `Pass(A)` supplies one argument. A later `v*` inside `Pass(v)` can still reach the slice (NEED-07).
  - Through an accessible member path, `F(*xs) = {` / `Box = { public A = xs` / `0 }` / `Coll(Box.A*)` / `}`.
- A collector of an enclosing body re-spread inside a nested block is still a known slice: `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Fwd(*fs) = { Inner = Apply(fs*)` / `Inner }` / `Fwd(Inc)` is `10`.
- A fixed parameter retaining an existing collector cell keeps that cell's known slice: `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Pass(v) = Apply(v*)` / `Outer(*fs) = Pass(fs)` / `Outer(Inc)` is `10`. Spreading a fixed parameter that holds an ordinary value or callable is an arbitrary spread, raised during supply formation although the callee never reads its collector: `Inc(x) = x + 1` / `Coll(*xs) = 1` / `Pass(f) = Coll(f*)` / `Pass(Inc)` is `ArityMismatch`.
- Callback elements are ready values too, and a reducer's accumulator is a ready VALUE-only cell (HO-02): neither has a CALLABLE identity or a retained slice.
- Effects follow first demand. One cell has one completion: `Use(*ys) = ys` / `Twice(*xs) = Use(xs*), Use(xs*)` / `Twice(trace(5))` is `S[L[5], L[5]]` after one `trace(5)`. Each invocation of a re-spread callable is fresh: `Apply(f) = f(9)` / `T(x) = trace(x) + 1` / `Twice(*fs) = Apply(fs*) + Apply(fs*)` / `Twice(T)` is `20` after two `trace(9)`.
- Bare forwarding never renames a binding: `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Use(*fs) = Apply(fs*)` / `Relay(*fs) = Use` / `Relay(Inc)` is `10`, while `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Use(*fs) = Apply(fs*)` / `Relay(*gs) = Use` / `Relay(Inc)` supplies nothing to `fs`, so it is `Apply`'s `ArityMismatch`.
- A loop's initial state is the captured call's own argument cells, so only the first iteration still receives a callable: `Zc(*xs) = 7` / `Ap(f) = f(1)` / `S(n, *g) = { Ap(g*), g* }` / `repeat(S(0, Zc), 1)` is `(7, 7)`, while `Zc(*xs) = 7` / `Ap(f) = f(1)` / `S(n, *g) = { Ap(g*), g* }` / `repeat(S(0, Zc), 2)` is `NotAnAlgorithm`.

**Examples**

```katlang
Inc(x) = x + 1
Apply(f) = f(9)
Fwd(*fs) = Apply(fs*)
ApplyFirst(*fs) = map([1, 2], fs*)
Ignore(*xs) = 1
Bad = 1 / 0
Fwd(Inc), ApplyFirst(Inc), Ignore(Inc), Ignore(Bad)
```
⇒ `S[10, L[2, 3], 1, 1]`

Reading the list demands each element by its own VALUE contract: `Coll(*xs) = xs` / `Only(*ys) = ys` / `K = 5` / `Coll(K), Coll(Only), Coll({ 3 })` is `S[L[5], L[L[]], L[3]]`. A callable that requires an argument gives its own verdict: `Inc(x) = x + 1` / `Collect(*xs) = xs` / `Collect(Inc)` is `ArityMismatch`, like `Inc(x) = x + 1` / `Id(x) = x` / `Id(Inc)` is `ArityMismatch`. `Coll(*xs) = xs` / `Coll(sum)` is `sum`'s own `ArityMismatch`, and `Coll(*xs) = xs` / `Fam(0) = 0` / `Fam(n) = n` / `Coll(Fam)` is `NoMatchingBranch`.

The unspread collector is not callable: `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Fwd(*fs) = Apply(fs)` / `Fwd(Inc)` is `NotAnAlgorithm`, and so are `Apply(fs[0])`, `Apply((fs*))` and `Fwd(5)`. The explicit `fs*` in this list demands the collector's items when the list is built (SUP-02): `Inc(x) = x + 1` / `Apply(f) = f(9)` / `Fwd(*fs) = Apply([fs*]*)` / `Fwd(Inc)` is `ArityMismatch`. [FWD-01](#law-fwd-01) shows where a read stops when a forwarded cell fails.

<a id="law-var-04"></a>

### VAR-04 — No binder carries supply provenance: binding sees only the supplied items

- No binder, collector, forwarding step or dot-call mechanism may carry or consult per-item supply provenance. What a parameter list binds is determined entirely by the ordered list of supplied items: for each supplied cell its VALUE computation and any available CALLABLE identity (NEED-01, NEED-07, NEED-08, VAR-03; owned by CALL, PAR-01).
- A spread item binds like the same item in its own slot. This includes the cells supplied under [NEED-07](#law-need-07) and [CR-11](#law-cr-11).
- A dot receiver binds exactly like the same value written as the leading argument (DOT-03).
- The round trip in [FWD-01](#law-fwd-01) adds no binding information ([NEED-07](#law-need-07)).
- The general invariant that values carry no provenance, with its list of producing routes (group, property, call result, `if`, selection, block, capture), is VAL-09.

**Qualifications**
- A suspended computation keeps its written source. Binding cannot consult that information to distinguish otherwise identical supplies. See [Blame for an output-less written argument](../design/language-rules/evaluator-and-hosting.md#blame-for-an-output-less-written-argument) and [Cell completion and cancellation](../design/language-rules/call-by-need.md#need-09--single-flight-cycles-cancellation-and-resources) for diagnostics.
- The one declared exception is a `meta` parameter: its head asks for the supplied call itself, and it binds a call reference to that written invocation (CR-1, CR-2). No other binder reads how an item was written.
- The explicit openers of [SEQ-03](#law-seq-03), including a written spread, a structural pattern and deconstruction, act by their syntax. None consults provenance.

**Examples**

```katlang
Coll(*xs) = xs
F(x, *m, z) = m
Fwd(*items) = Coll(items*)
P = 1, 2
Coll((1, 2)*, 3), Coll(1, 2, 3), P.Coll, Coll(P), Fwd(P), Fwd(P*), F(P*, 3), F(1, 2, 3)
```
⇒ `S[L[1, 2, 3], L[1, 2, 3], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[1, 2], L[2], L[2]]`

<a id="law-var-05"></a>

### VAR-05 — Assignment deconstruction is the explicit unpacking receiver

- This rule covers `t1, …, tn = RHS` (flat targets, at most one of them `*name`) and the lone form `*name = RHS`. Binding happens in three steps:
  1. The right-hand side's rows are captured into one value by ordinary capture.
  2. The captured value is opened once to the positions of its one-level view ([SEQ-03](#law-seq-03)). An [argument view](#law-cr-10) opens to its effective argument positions, in index order.
  3. The opened items are allocated by VAR-02. Without a collector the count must match exactly. Fixed targets take items from both ends, and a collecting target collects the rest exactly, never reopening an item.
- This opening belongs to deconstruction alone. A call never unpacks an argument this way: `Coll(A)` collects `[A]`, while `*all = A` binds A's items.
- The receiver is its own construct: each target elaborates to a helper whose one parameter is the unpacking receiver, one receiver shared by every target of the deconstruction, never a written sequence pattern. So the structural kind law (PAT-06) does not apply to it: it opens a lone sequence or list and takes a scalar as one item.
- It demands the right-hand side's value, so a right-hand side without output is its own `MissingOutput`.
- There is no bracketed deconstruction target (`[x, y] = …`), and none is added for symmetry: the unpacking receiver already accepts both kinds.
- A written spread on the right-hand side contributes its immediate items to the capture in step 1 (SUP-06). If it contributes the only item, capture returns that item itself and step 2 opens it: a list or sequence exposed by singleton capture supplies its immediate elements to the targets. `x, y = A*` therefore opens one level deeper than `x, y = A` when `A`'s only element is itself structured, and binds exactly what `P = A*` / `x, y = P` binds. The binding follows from the captured value (Q-51). Only step 2 unpacks it, and no receiver reopens a spread-produced item (SUP-03). Several spread items are captured as one sequence of those items, each kept whole.
- **Lean and C# unpack an argument view lazily (Q-84, issue #207).** It is neither one opaque item nor a refused right-hand side. When the captured value is an argument view `R.Arguments`, step 2 opens it to the positions `count` counts ([CR-10](#law-cr-10)): the plan's effective supplied cells, explicit spreads and an extension's receiver included. A list or sequence held in a position stays one value. The rule applies to the runtime value, so a view stored in a property, passed as an argument or returned by a call is unpacked like one written in place.
  - An unused deconstruction prepares nothing. The first target demand reads the view's effective count as `count(V)` does, without invoking the captured target. Route selection can have effects or fail before preparation (CR-2). Preparation, including its explicit spreads, runs once and all observers share its success or failure ([CR-9](#law-cr-9)).
  - A wrong target count is the usual assignment `ArityMismatch`, raised before any ordinary positional value is demanded.
  - A fixed target observes its position's VALUE as selection would (CR-10). Reading it is the original cell's one VALUE demand, so the target, `V[i]`, the original VALUE and every `Invoke()` share one memoized success or failure. The target has no CALLABLE identity.
  - A collecting target delays construction of its allocated slice. The first demand for the list reads **every** original VALUE in that slice, in index order, stopping at the first failure. Fixed targets outside the slice remain independent. All later readers share the original outcomes. Neither target kind acquires the original CALLABLE or META channel. A collecting target cannot re-supply the raw slice.

**Qualifications**
- Deconstruction heads are flat. `x, (y, z) = 1, (2, 3)` is a parse error; deeper structure needs a patterned helper such as `F((x, (y, z)))` or, for lists, `F([x, [y, z]])` (PAT-06).
- A single target `x = RHS` is an ordinary property: it captures and does not open.
- Two collecting targets are `InvalidCollectingBinding`.
- A count mismatch is an error only when a target is used. Where the written right-hand side already proves it, the C# front end also warns at the assignment ([VAR-06](#law-var-06)).
- Finish ordinary input before checking its kind or count or inspecting any field. `a, b = [trace(1), 1 / 0]` / `a` raises `DivisionByZero` after `trace(1)`. In `x, y = [1 / 0]` / `x` that same kind of failure prevents the count check. A known width alone cannot establish the warning in [VAR-06](#law-var-06).
- Unpacking a view is local to assignment deconstruction. An argument spread `Forward(V*)` still transports the original cells and their callability, and spreading the view on the right-hand side is still the value-position `TypeMismatch` ([CR-11](#law-cr-11)): `Capture(meta op) = op` / `F(a, b) = a + b` / `R = Capture(F(1, 2))` / `x, y = R.Arguments*` / `x` is `TypeMismatch`. A plain `saved = V` retains the view, and `all = [V]` is an ordinary list containing the view ([CR-10](#law-cr-10)). For example, `Capture(meta op) = op` / `F(a, b) = a + b` / `R = Capture(F(1, 2))` / `V = R.Arguments` / `all = [V]` / `count(all), all[0][1]` is `S[1, 2]`.
- In `a, *r = [1, 1 / 0, 5]`, reading `a`, counting `r`, selecting `r[1]` and spreading `r*` all fail while obtaining the right-hand side. With an argument view of those three computations, `a` is `1`, and all three uses of `r` fail while building the slice.
- C#-only: unpacking passes the view's run-ownership checks (CR-12), and the collected list reserves its positions on its first VALUE demand, as a collecting binding's list does (RUN-03).

**Examples**

```katlang
Coll(*xs) = xs
A = [1, (2, 3), 4]
x, *y, z = A
*all = A
a, *b = 7
x, y, z, all, Coll(A), a, b
```
⇒ `S[1, L[S[2, 3]], 4, L[1, S[2, 3], 4], L[L[1, S[2, 3], 4]], 7, L[]]`

`x, y = [(1, 2)]` / `x + y` is `ArityMismatch`, while `x, y = ([(1, 2)]*)` / `x + y` is `3`. With `Points = [(10, 20)]`, naming the captured value first binds the same coordinates: `Point = Points*` / `x, y = Point` / `x, y` is `S[10, 20]`, like `x, y = Points*` / `x, y`. With `Points = [(10, 20), (30, 40)]`, `x, y = Points*` / `x, y` is `S[S[10, 20], S[30, 40]]`: the two spread items are captured as one sequence, and each target binds a whole pair. `*f = [[1, 2]]` / `f` is `L[L[1, 2]]`, one level only, and `*a = ()` / `a` is `L[]`.

```katlang
Capture(meta op) = op
F(a, b) = 0
R = Capture(F(10, 1 / 0))
V = R.Arguments
firstArg, *others = V
firstArg
```
⇒ `10`

With only the final row changed to `others[0]`, the program is `DivisionByZero` from the captured second argument, as `V[1]` is. `Capture(meta op) = op` / `F(a, b, c) = 0` / `R = Capture(F(10, 1 / 0, 30))` / `first, *others = R.Arguments` / `others[1], count(others)` raises `DivisionByZero` while building `others`. `Capture(meta op) = op` / `F(a, b, c) = 0` / `R = Capture(F(1 / 0, 2, 3))` / `a, b = R.Arguments` / `a` is `ArityMismatch`, not `DivisionByZero`. `Capture(meta op) = op` / `F(a, b) = 0` / `R = Capture(F(tick(), 5))` / `V = R.Arguments` / `a, b = V` / `a, V[0], a, tick()` is `S[1, 1, 1, 2]`: the target and the view share the argument's one execution. `Capture(meta op) = op` / `Pack(*items) = 0` / `R = Capture(Pack(1, (2, 3), [4, 5], 6))` / `a, b, *rest = R.Arguments` / `a, b, rest` is `S[1, S[2, 3], L[L[4, 5], 6]]`, and `Capture(meta op) = op` / `Zero() = 7` / `R = Capture(Zero())` / `*all = R.Arguments` / `all` is `L[]`.

<a id="law-var-06"></a>

### VAR-06 — Deconstruction declares properties of the enclosing algorithm and shares one published right-hand side per owning invocation

- **Targets.** Each deconstruction target is an ordinary property declared in the enclosing algorithm. It cannot be `public`, because the grammar has no public deconstruction form. A target whose name is already declared in that scope is `DuplicateProperty`.
- **The right-hand side is a row of the enclosing body**, and the front end elaborates it that way. A synthetic source property only stores it; that property is no scope.
  - Its free names become implicit parameters of the enclosing algorithm, ordered together with the body's rows by written position.
  - Under a closed parameter list or a branch pattern, an undeclared name in it is a front-end error.
  - It never acquires parameters of its own. A lone reference there is a formula row of the enclosing body, never an alias (FWD-03).
  - An inline block in it is a block of the enclosing body: it reads that body's parameters and members exactly as a block in an output row does, on every elaboration route.
- **Evaluation.** The first demand of any target evaluates the shared source and triggers the count check and allocation to targets ([VAR-05](#law-var-05)). Neither declaring a target nor passing it to a callee that never reads it demands the source (NEED-01, NEED-03). Until a target is demanded, the right-hand side never runs and a count mismatch raises no error. The run checks the count of every deconstruction it reads, also where the front end has warned. The nearest actual call in the declaring chain owns the source binding, whether or not the source reads the call's input. Where no call owns that chain, an exported source has a separate run-scoped binding ([PROP-08](#law-prop-08)).
- A failing right-hand side creates no entry, like a failed property (PROP-09). It fails at first demand, leaving no later source read in that run ([RUN-07](#law-run-07)).
- Each target projects the source value it reads. Only the outermost successful evaluation publishes that value for later reads (PROP-09). A re-entrant read computes its own intermediate value. For example, `a, b = if(tock() < 3, (a + a, 0), (1, 1))` / `a, a` gives `S[3, 3]` after five calls to `tock()`. A count mismatch after publication leaves the source entry intact.
- Calling `a()` can cause the first demand of the shared source. Once the source has published, each fresh projection reads that same value. PROP-06 governs `a`'s own entry.

**Qualifications**
- C# may reuse one shared bind of the source across targets and consumers, and Lean may rebind the same cached source. The reuse never changes what a target computes: values, effects and their order, and non-resource errors are unchanged. Its only observable effect is resource accounting, so a run near a limit may complete, or reach the limit at a later operation (RUN-03).
- A deconstruction in a parameterless nested owner follows that owner's binding context (PROP-08): its targets share the source entry of the enclosing call of `F`, whether the owner is first read inside a callback or helper or through a member; an explicit call of the owner is a fresh calculation of its own, and two calls of `F` never share one. `F(k) = { B = { a, b = tick(), k` / `a }` / `B.a, B.a, B(), B.a }` / `F(1)` is `S[1, 1, 2, 1]`.
- C#-only: **a provable count mismatch is warned about (issue #157).** In written source the front end issues one non-blocking warning, `DeconstructionCountMismatch`, on each assignment whose right-hand side surely supplies a number of items its targets cannot take (VAR-02, VAR-05), whether or not a target is read. The count is known for literals, a number literal under one prefix minus (`-1`), `()` and combinations of these in rows, groups, lists and blocks containing only rows. A single spread of one of these forms has a known count if every position it opens is sure to succeed. Chained spreads leave the count unknown. A written width alone is insufficient. In `x, y = [1 / 0]`, a demand for `x` fails during construction, before the count check. A name, call, member path, selection or other operator leaves the count unknown. An unknown count gets no warning. The first demand of a target checks it. An assignment the parser had to recover gets its errors alone. See [Provable deconstruction count mismatches](../design/language-rules/sequences-lists-and-calls.md#provable-deconstruction-count-mismatches) for the report.
- C#-only: that warning is advisory and a static diagnostic (FORMAL-02): it blocks nothing, and the elaborated tree, the demand order, the effects and the `ArityMismatch` of a read target are those of the same source without it. A host-built tree gets none.
- Targets can be reached by structural dot access: `Obj = { a, b = 1, 2 }` / `Obj.b` is `2`.
- Targets can never be provided by `open`: they are never public, so with `open Obj` the name `b` is an unresolved implicit parameter.

**Examples**

```katlang
F = { a, b = x, 10
  a + b }
p, q = trace(1), trace(2)
F(5), q, p, q
```
⇒ `S[15, 2, 1, 2]`

Each `trace` runs once. An undemanded failing right-hand side never runs: `p, q = trace(1) / 0, 2` / `I(f) = 0` / `I(p), I(q), I(p)` is `S[0, 0, 0]` with an empty host log. Demanded, it fails once and ends the run: `p, q = trace(1) / 0, 2` / `I(f) = 0` / `I(p), q, p` is `DivisionByZero` after `trace(1)`. A count mismatch behaves the same way: `p, q = trace(1), 2, 3` / `I(f) = 0` / `I(p), I(q)` is `S[0, 0]` with an empty host log, while `p, q = trace(1), 2, 3` / `p` is `ArityMismatch` after one `trace(1)`, and `x, y = 1, 2, 3` / `7` is `7`. The front end warns about the last program, whose count is written, and not about the two before it, whose count depends on a call.

`x, y = [1 / 0]` / `7` returns `7` without building the list. With the final row `x`, list construction raises `DivisionByZero` before the count check ([VAR-05](#law-var-05)). Neither program triggers the C# `DeconstructionCountMismatch` warning. `Id(v) = v` / `x, y = Id(1)` / `7` is `7` without a warning, and with the final row `x` it is `ArityMismatch`.

Explicit target calls keep the shared source: `a, b = tick(), 5` / `x = tick()` / `a, a(), a(), x, x(), x()` is `S[1, 1, 1, 2, 3, 4]`.

A free name of the right-hand side belongs to the enclosing body, so `F(y) = { a, b = x, 10` / `a + b }` / `F(1)` is `UndeclaredIdentifier`, and a lone reference there lifts into that body: `F(a) = a, 1` / `K = { x, y = F` / `x }` / `K(5)` is `5`. In the next example the source reads no input. A callback and a direct read share its result within each call. `F(k) = { a, b = trace(1), 2` / `[0].map{ n + a }[0] + b + k }` / `F(1), F(2)` is `S[4, 5]` with two `trace(1)` events, one per call. A source that reads the input behaves the same way: `F(n) = { a, *b = n, n + 1, n + 2` / `b }` / `F(1), F(10)` is `S[L[2, 3], L[11, 12]]`.

```katlang
Sibling = 100
F(p) = {
  x, y = { p + 1 }, { Sibling + p }
  x + y * 10
}
F(2)
```
⇒ `1023`

<a id="law-fwd-01"></a>

### FWD-01 — The collector round trip `spread(collect(S)) = S`

- **The round trip.** In `Forward(*items) = Target(items*)`, equivalently `items*.Target`, `Target` receives the original supply `S` in order, including zero items, `()`, `[]` and nested structures. A collecting `Target` re-collects an equal list.
- **With the star.** A single star on a retained slice ([VAR-03](#law-var-03)) transfers the original cells into arguments or selectors, preserving CALLABLE identity without VALUE demand. [NEED-07](#law-need-07) governs this transfer and the five selective observers. For an argument view use [CR-11](#law-cr-11).
- **Without the star.** `Target(items)` supplies one argument ([NEED-01](#law-need-01)). A collector collects it as `[items]`. A fixed parameter `v` keeps the slice for a later `v*`.
- **Values.** A whole read builds one exact list and stops at the first failing cell ([VAR-01](#law-var-01), [VAR-03](#law-var-03)). At this level `spread(collect(S)) = S`, and conversely `collect(spread L) = L` for a list value `L`. Building `[items*]` demands the elements in order up to the first failure. Spreading the completed list supplies ready values without callable identity ([SUP-02](#law-sup-02)). The round trip adds no supply provenance ([VAR-04](#law-var-04)).

**Qualifications**
- `values.sum` takes the whole list ([SEQ-03](#law-seq-03)). `sum(values*)` requires exactly one cell. Zero or several give `ArityMismatch` before ordinary VALUE demand ([NEED-05](#law-need-05)). `sum` then demands the accepted cell as its collection argument. `F(*values) = sum(values*)` / `F(3)` gives `3`.
- Lists collected by a nested pattern forward the same way: `CountItems(*xs) = xs.count` / `Use((*history), last) = CountItems(history*, last)` / `Use((1, 2, 3), 4)` is `4`.

**Examples**

```katlang
Target(*xs) = xs
Forward(*items) = Target(items*)
ForwardOne(*items) = Target(items)
Forward(), Forward(7), Forward((), [], (1, 2), [()]*), ForwardOne(1, 2)
```
⇒ `S[L[], L[7], L[S[], L[], S[1, 2], S[]], L[L[1, 2]]]`

`Coll(*xs) = xs` / `L = [1, 2]` / `Coll(L*) == L` is `true`. Re-spreading demands nothing: `Target(*xs) = 0` / `Forward(*items) = Target(items*)` / `Forward(trace(1), trace(2))` is `0` with an empty host log, and `Target(*xs) = 0` / `ForwardOne(*items) = Target(items)` / `ForwardOne(trace(1))` is `0` with an empty host log. A demanded read stops at its first failing cell: `Target(*xs) = xs` / `Forward(*items) = Target(items*)` / `Forward(trace(1), trace(1) / 0, trace(3))` is `DivisionByZero` after two `trace(1)`.

<a id="law-fwd-02"></a>

### FWD-02 — When a closed lone row forwards and how a synthesized call rebuilds structural patterns

*C#-only by design.*

| Named non-root definition with one written row | Meaning for a statically resolved callable `F` | Holds when | Law |
|---|---|---|---|
| `A = F`, `A = (F)` | A transparent reference keeps `F`'s identity, members and full argument list. Redundant grouping changes nothing. | The body is open, has no inputs of its own after inference and its static target chase repeats no body. | [FWD-03](#law-fwd-03) |
| `A = { F }` | A structural forwarding carrier sends calls to `F` and exposes only its own members. | The same alias conditions hold for the braced body. | [FWD-03](#law-fwd-03) |
| `A(p) = F` | A closed lone row supplies compatible existing bindings by name. It reads a zero-parameter target. | A written list or branch head closes the body. Forwarding requires a named contract. | [PAR-07](#law-par-07), [PAR-04](#law-par-04) |
| `A(p) = F(p)` | An explicit call supplies `p` whatever `F` calls its parameter. | The written list binds the argument `p`. | FWD-02, [NEED-05](#law-need-05) |
| `A = F(p)` | The call is explicit. The enclosing body can infer `p`. | `p` becomes an input only if it is free. | [PAR-03](#law-par-03), [PAR-05](#law-par-05) |
| `A = F + 1` | An inferring formula lifts `F`. Existing parameter bindings can supply some or all names. The rest become inputs of `A`. | The reference has a value role and `F`'s lifting signature requires arguments. | [PAR-07](#law-par-07) |
| `A(p) = F + 1` | A closed formula reuses available bindings. A blocked lift leaves a bare VALUE demand that can fail at run time. | The same role and signature qualify, but lifting also requires existing bindings for the whole call. | [PAR-04](#law-par-04), [PAR-07](#law-par-07) |

| Form | When supply is missing |
| --- | --- |
| Closed bare forwarding | A missing compatible fixed or structural parameter gives `UnforwardableParameter` even in unused code, on RUN-04's schedule. A target without a named contract gives `UnforwardableCallable`. |
| Bare forwarding to a collector | An absent collector name contributes zero arguments. A row forwarding nothing stays a bare read (CALL-05), cached where eligible. |
| Closed formula | A blocked lift leaves a zero-supply VALUE demand that can fail when evaluated. |

- **Which body?** A written list closes its level, even in `A() = F`. A clause branch is closed too ([PAR-04](#law-par-04)). Braces alone cannot make a closed body a carrier. `F(q) = q * 2` / `A(p) = { F }` / `1` is `UnforwardableParameter`, as it is without the braces, while a carrier would accept it.
  - A deconstruction's right-hand side counts as a written row of its owner. Beside the bare callee it makes two rows, so the body is a formula. `P(x, x) = x` / `A = { a, b = 1, 2` / `P }` / `A(7)` is `7`, and `P(x, x) = x` / `A = { a, b = 1, 2` / `P }` / `A(7, 7)` is `ArityMismatch`.
  - A bare root output row follows [PAR-07](#law-par-07)'s root clause (PROP-04). A target known only at run time follows [FWD-04](#law-fwd-04).
- **Compatibility for a closed lone row.** Follow the selected static identity through aliases to the target, whether local, prelude, opened, dotted or loaded. A parameter or runtime-target alias supplies no static target. PAR-03, PAR-04 and RES-03 govern unresolved names and ambiguous opens.
  - Check [PAR-07](#law-par-07)'s named contract for every builtin, Math member, host operation and clause family. An unnameable family lacks a contract even through an alias, but remains explicitly callable.
  - Check a user algorithm if it has at least one completed parameter pattern. This includes a collector-only target even though it accepts zero arguments. A zero-parameter user algorithm is simply read.
  - Match top-level patterns in target order. For a capture `n`, use the body's own top-level capture `n`. If the body binds no `n`, use the enclosing parameter selected by [PAR-07](#law-par-07) when available. A name bound only inside a pattern cannot supply a whole parameter and gives `UnforwardableParameter`.
  - A structural parameter requires one of the body's own top-level patterns matching its kind, shape, names and collectors exactly. Neither matching leaves nor an enclosing binding can supply it.
  - The closed body keeps its written signature and evaluation frame. It adds or renames no binding. Unused inputs stay unused. Both forwarding errors in the table are front-end errors at the bare reference, with the row left as written.
- **Written arguments** supply their positions regardless of parameter names. Inference follows the argument expressions (PAR-03, PAR-07).
- **Reconstruction.** When bare forwarding or formula lifting synthesizes a call, it uses the selected bindings in an ordinary invocation ([NEED-05](#law-need-05)). An alias synthesizes none.
  - For both own and enclosing bindings, re-spread only a collecting source for a collecting destination. A fixed source passes one whole cell to either destination. Where a collecting source may supply a fixed destination, it passes its collector cell whole. Transport demands nothing ([NEED-08](#law-need-08)), and a re-spread transfers the original cells ([NEED-07](#law-need-07)).
  - Rebuild the callee's full groups at every depth, including groups that added no caller parameter ([PAR-05](#law-par-05)). A sequence uses `()` for no items, the item itself for one non-spread item (`C((xs))` is `C(xs)`), and a capture otherwise, including for a lone spread. A capture yielding one item becomes that item (VAL-03, PAT-06). A list literal keeps its boundary at every length, including `[]`.
- **Assembly after selection.** Apply [PAR-07](#law-par-07) to the name requested by a grouped collector. Compare formula lifting with the stricter whole-pattern requirement above.
  - For `H((*xs))` and `H([*xs])`, assemble the selected `xs` as follows. A collecting `xs` supplies `H((xs*))` or `H([xs*])` respectively, and a fixed `xs` supplies `H(xs)` or `H([xs])`.
  - With `C((*xs))`, `Use(*xs) = [C][0]` calls `C((xs*))`. `Use(*items) = [C][0]` binds no `xs`, so PAR-07 leaves its reference bare. The lone row `Use(*items) = C` requires a matching structural parameter and gives `UnforwardableParameter`.
- **Renaming.** [RES-01](#law-res-01) gives the rename guarantee (Q-44). An alias takes its target's new names with it, and a written argument keeps its position. Wherever a supplier is selected by name, a rename on either side can change it.
  - Under bare forwarding, a capture that loses its supplier follows the missing-supply table unless an enclosing parameter of its name takes over. In the nested-scope example below, renaming `Local`'s `x` to `y` changes the result from `5` to `100`. In RES-01's first pair, renaming `Coll`'s collector changes `[1, 2]` to `[]` without an error.
  - In a formula, a rename can change a lifted parameter's name, merge or separate inputs by name, or lose an enclosing parameter as supplier. RES-01's second pair shows the last case. PAR-05 and PAR-07 give the inference rules.
  - Swapping two existing names swaps the positions they supply. With the `Sub` of the example below, `G(y, x) = Sub` turns the `-7` of `G(10, 3)` into `7`.

**Qualifications**
- C# elaborates the source. Lean specifies bare forwarding and argument reconstruction as surface support and evaluates the elaborated program ([FORMAL-02](#law-formal-02)).

**Examples**

```katlang
Double(x) = x * 2
Other(y) = y * 2
Alias = Double
Forward(x) = Double
Explicit(x) = Other(x)
Formula = Double + 1
Alias(5), Forward(5), Explicit(5), Formula(5)
```
⇒ `S[10, 10, 10, 11]`

- **By name, never renamed.** `F(p) = p * 2` / `A(p) = F` / `A(5)` is `10`, while `F(q) = q * 2` / `A(p) = F` / `1` is `UnforwardableParameter`. `F(q) = q * 2` / `A(p) = F(p)` / `A(5)` is `10`.
- **A callee that declares nothing is no target.** `F = 10` / `A(p) = F` / `A(999)` is `10`.
- **Never added.** `F(p, q) = p + q` / `A(p) = F` / `1` is `UnforwardableParameter`. To supply `q`, write `A(p, q) = F` or `A(p) = F(p, 10)`. `F(p) = p * 2` / `A(p, unused) = F` / `A(5, 999)` is `10`.
- **Never positional.** `Sub(y, x) = y - x` / `G(x, y) = Sub` / `G(10, 3)` is `-7`, while `Sub(y, x) = y - x` / `G(x, y) = Sub(x, y)` / `G(10, 3)` is `7`.
- **Never reshaped.** `Single([x]) = x` / `G(x) = Single` / `1` is `UnforwardableParameter`, while `Single([x]) = x` / `G(x) = Single(x)` / `G([7])` is `7` and `Single([x]) = x` / `G([x]) = Single` / `G([7])` is `7`. `Add((x, y)) = x + y` / `G((x, y)) = Add` / `G((2, 3))` is `5`, while `Add((x, y)) = x + y` / `G(x, y) = Add` / `1` is `UnforwardableParameter`. Positions inside a pattern are never renamed: `F([a, b]) = a` / `A([x, y]) = F` / `1` is `UnforwardableParameter`. The `x` inside a pattern is an element: `F(x) = x` / `A([x]) = F` / `1` is `UnforwardableParameter`.
- **Collectors.** `Coll(*vs) = vs` / `Many(*vs) = Coll` / `Many(), Many(7), Many(1, 2)` is `S[L[], L[7], L[1, 2]]`. A fixed source is one item: `Coll(*vs) = vs` / `One(vs) = Coll` / `One((1, 2))` is `L[S[1, 2]]`. A collected list reaches a fixed parameter whole: `Id(vs) = vs` / `Many(*vs) = Id` / `Many(1, 2)` is `L[1, 2]`. `C((*xs)) = xs` / `Use(*items) = C` / `1` is `UnforwardableParameter`, while `C((*xs)) = xs` / `Use((*xs)) = C` / `Use((1, 2))` is `L[1, 2]`.
- **Nothing forwarded.** `Target(*items) = items` / `UseFixedOther(values) = Target` / `UseFixedOther([1, 2])` is `L[]`, the cached read, while `Target(*items) = items` / `Use(items) = Target` / `Use([1, 2])` is `L[L[1, 2]]`.
- **Repeated names (PAT-09).** One binding reaches both occurrences: `P(x, x) = x` / `Q(x) = P` / `Q(7)` is `7`. `F(x, y) = x * 10 + y` / `G(x, x, y) = F` / `G(3, 3, 4)` is `34`, and `F(x, y) = x * 10 + y` / `G(x, x, y) = F` / `G(3, 4, 4)` is G's own `ArityMismatch`.
- **Nested scopes.** `F(x) = x` / `Outer(x) = { Local(y) = F` / `Local(5) }` / `Outer(100)` is `100`: Local declares no `x`, so the binding a written `x` denotes there is reused. `F(x) = x` / `Outer(x) = { Local(x) = F` / `Local(5) }` / `Outer(100)` is `5`. `A = y + 1` / `G = { F(x) = A` / `F(1) + y }` / `G(10)` is `21`.
- **Clause branches.** `F(n) = n * 10` / `G(0) = 0` / `G(n) = F` / `G(0), G(3)` is `S[0, 30]`, while `F(a) = a * 10` / `G(0) = F` / `G(1) = 1` / `1` is `UnforwardableParameter`: the pattern binds no `a`.
- **Written-call formulas.** `Add((a, b)) = a + b` / `G = Add((x, y))` / `G(2, 3)` is `5`, whatever `Add` calls its binders, and `Add((a, b)) = a + b` / `G = Add((x, y))` / `G(2)` is `ArityMismatch`.
- **A grouped collector by name.** A one-item stream gives a sequence group that item itself: `C((*xs)) = xs` / `Use(*xs) = [C][0]` / `Use(7)` is `C(7)`, the sequence pattern's `TypeMismatch`, while `C((*xs)) = xs` / `Use(*xs) = [C][0]` / `Use((7, 8))` is `L[7, 8]`, like `Use(7, 8)`. A differently named collector supplies nothing: `C((*xs)) = xs` / `Use(*items) = [C][0]` / `Use(7, 8)` is `ArityMismatch`, while the written call `C((*xs)) = xs` / `Use(*items) = [C((items*))][0]` / `Use(7, 8)` is `L[7, 8]`.
- **Laziness.** `F(p) = 0` / `A(p) = F` / `A(trace(1))` is `0` with an empty host log, and `F(p) = p + p` / `A(p) = F` / `A(trace(3))` is `6` after one `trace(3)`.
- **Unnameable family.** `S(1) = 1` / `S(-1) = -1` / `SA = S` / `W(x) = SA` / `1` is `UnforwardableCallable`, while `S(1) = 1` / `S(-1) = -1` / `SA = S` / `W(x) = SA(x)` / `W(1), SA(-1)` is `S[1, -1]`.

<a id="law-fwd-03"></a>

### FWD-03 — Alias eligibility, transparent references and structural carriers

An **alias** is a body that denotes its target through a lone reference under the tests below. A **transparent reference** (`A = P`) passes on the target's [callable identity](#law-alg-07) and members. A **structural forwarding carrier** (`A = { P }`) keeps its own identity and members and forwards calls to the target. Neither form owns a [property entry](#law-prop-04). For reads and publication follow the target binding. A [runtime target](#law-fwd-04) can be value-only. [Prelude aliases](#law-op-11) have separate bindings.

For a collector, `A = xs` preserves access to the [retained slice](#law-var-03). With `A = { xs }`, reading the carrier's value requires the whole list. A written parameter list closes the body. Compare [bare forwarding and a written call](#law-fwd-02). `A(p) = F` forwards compatible bindings by name. `A(p) = F(p)` supplies `p` explicitly.

- **Eligibility.** Exclude the program root and clause branches themselves. Test any other body against all three conditions.
  1. It has no written parameter list (an open body).
  2. It has no parameter of its own after inference.
  3. It has exactly one written row, a bare reference to an algorithm of any arity.
- The reference can select a user algorithm, zero-parameter property, builtin, clause family (nameable or not), Math member or host operation directly, through an `open`, through a structural path or through other references. [FWD-04](#law-fwd-04) covers targets known only at run time.
- **Cycle test.** A qualifying body becomes an alias unless its static target chase revisits a body. In that case it remains an ordinary lazy property with its own entry in every declaration order. A demanded cycle fails by the ordinary recursion limits.
  - The target chase follows every lone reference body it reaches, a reference or a carrier alike, through the written opens of each level. So in `A = B` / `B = { public X = 1` / `A }` neither body is an alias, and `A` has no member `X`.
  - Check twice. First let open providers follow every reference. Then let them follow a reference only where the first reading found no cycle. A return in either reading prevents alias formation. Name lookup uses providers that follow exactly the references admitted by both checks, so every layer agrees with evaluation.
  - A return through a receiver's unrelated member is no target cycle: `A = B.C` / `B = Lib` / `Lib = { public C = { public X = 1 }` / `public D = A }` / `A.X` is `1`.
  - The cycle alone leaves the definitions valid. [PAR-08](#law-par-08) separately tests mutually lifting formulas for a grounded, settled signature. Host-built static alias cycles fail admission as described below.
- **Reference or carrier.** For a body that passes both tests, the written form determines its kind. A loaded module root always keeps its namespace and can form only a carrier ([MOD-08](#law-mod-08)).

| Aspect | Transparent reference | Structural forwarding carrier |
|---|---|---|
| Written form | `A = P` or `A = (P)`. Paths such as `A = B.C` or `A = B.C.D` require a structural hit to select a member. | `A = { P }`, including `A = { B.C }`, `A = { R.Algorithm }`, bodies with local declarations or opens (`A = { Helper = 0 ⏎ P }`, `A = { open L ⏎ P }`) and inline `{ P }`. |
| Structural identity ([NEED-04](#law-need-04)) | The target's. `A` retains its binding, with its own declaration, exposure and written name. | The carrier's own declaration and declaring activation. |
| Members | The target's, with the target's structure and original context. Written access through `A` navigates the target and evaluates no unrelated output. | Its own declarations only. A miss takes the ordinary dot route (DOT-01, DOT-04), and an own-member hit never resolves or executes the target. |
| `open` | A static reference opens the target's public namespace under its provider identity. A runtime reference has only its own namespace. | Its own public declarations, without evaluating its output. |
| Passed on | Its target, including the target's [publication origin](#law-prop-06) (HO-01, FWD-04). | Its own structure. |

- **Runtime targets.** Neither form supplies a static lifting signature or forwarding contract for a runtime target. [FWD-04](#law-fwd-04) identifies the rows and determines what a call does when projection finds an identity, finds none or fails.
- **Both kinds** resolve the target once in the alias's declaring activation. A nearer name, parameter or `open` at the use site cannot change it.
  - An alias hop creates no wrapper, inherited signature, call or activation and adds no step or depth.
  - A callable receives the exact supply in direct calls, dot fallback, callbacks, loop steps and calls through parameters ([NEED-05](#law-need-05)). It retains its laziness, value, effects and their order, random draws, failures, suspension and cancellation points.
  - The normalized static target supplies the lifting signature and forwarding contract. Passing or navigating an algorithm preserves its structure and lexical ownership. Invoking it still checks the target's arity and patterns. If it requires arguments, an explicit empty call gives its arity rejection and never returns the target.
  - **No alias owns a zero-argument property entry.** A bare read follows the target in its owning context ([PROP-07](#law-prop-07)). A runtime alias's binding cell is separate ([FWD-04](#law-fwd-04)). For a fresh call through either kind, including inline `{ P }`, apply [PROP-06](#law-prop-06) to the target binding and [PROP-09](#law-prop-09) to publication.
- **Static `open`.** Apply the target's provider rule to a transparent reference ([MOD-04](#law-mod-04)). A parameterized target remains ineligible. With `Alias = Lib`, `open Alias, Lib` counts one provider. Distinct providers of the same name give `AmbiguousOpen` (RES-03). Private members are never opened.
  - Resolve an open target's reference head and member chain by direct lookup and member steps only. Depending on an `open` to resolve that chain gives `UnresolvedOpenTarget` (MOD-03).

**Qualifications**
- **Not eligible.** A brace block with any other row is an ordinary algorithm (ALG-01), and an assignment whose row is anything else is an ordinary property or formula. These are not references:
  - constants, `C = 6` and `C = { 6 }`: 6 is no algorithm reference;
  - calculations: `A = P()`, `A = B.C()`, `A = P + 1`, `A = 6.abs`, selections, lists, spreads and `if`;
  - an inferred input: `A = x`, where `x` is an inferred parameter of `A`;
  - a member miss: `A = B.foo` where `B` declares no `foo` is the call `foo(B)`;
  - a block row: `A = {{ F }}` is a body whose row is a block literal, never flattened into `A = F`;
  - the root: a root row `F` is a VALUE consumer;
  - closed bodies, which FWD-02 decides;
  - a deconstruction's right-hand side, and a body with a deconstruction beside the row (VAR-06, FWD-02);
  - a name that selects no identity: an ambiguous open is `AmbiguousOpen`, and an unresolved name stays an implicit parameter ([RES-04](#law-res-04)).
- A rejected zero-argument VALUE demand of an alias follows the target's ordinary contract and reports the error as the written reference does. An inline `{ Inc }` has no name or signature of its own, so it reports exactly what `Inc` reports. A block reports `UnresolvedImplicitParams` only over parameters it infers itself ([CALL-05](#law-call-05) compares the carrier and the formula block).
- A missing output belongs to the terminal binding. At a spread, a transparent reference gives the target's own `SpreadMissingOutput`. Crossing a carrier nests its written row as a subordinate computation, so `{ G }*` keeps `G`'s `MissingOutput` (SUP-02).
- Host root-property observations report only the targets' entries for aliases.
- **Host-built trees** ([FORMAL-08](#law-formal-08)). A raw `User` with one reference row keeps its written arity. A submitted `Alias` defaults to a transparent reference. A target outside the admitted static paths and runtime rows, a static alias cycle or conflicting written content under one declaration identity gives `IllegalInEval` before evaluation.
  - One identity requires one written declaration across all sites. Changing the target, kind, own opens or own declarations requires a fresh identity. Occurrence parents and arguments can vary and give different results. Distinct declarations can share a spelling, target, body or source position.
  - Equivalent copies, including rebuilt lists, count as one provider and preserve cache identity. Opening both introduces no ambiguity. Reading the same cached member through both in one owning invocation evaluates it once. Later admission checks still apply.
  - A deferred body is checked when it joins a run, before any of its rows run (MOD-10, MOD-11). A block changed by loading has its own elaboration identity, just as a block changed by any other front-end pass does. Its unloaded form in the provisional view and its loaded form never share an identity. For every declaration that joins, an unchanged host copy runs as the elaboration it is. A copy whose written body the host changed is refused at selection. This check never reads an unselected branch's written body.
  - [Zero-argument property cache](../design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache) defines written content, including a nested block's pre-wired scope and numbers' stored representation. [Callable aliases and bare forwarding](../design/language-rules/ownership-and-lookup.md#callable-aliases-and-bare-forwarding-forwarding-preserves-bindings-and-structural-kind-fwd-02-septemberoctober-2026) details target comparisons and diagnostics.

**Examples**

```katlang
Box = {
  public Q = 99
  F(x) = x * x
  F
}
A = Box
B = { Box }
GetQ(f) = f.Q
A.Q, GetQ(A), A(3), B(3)
```
⇒ `S[99, 99, 9, 9]`

`Box = { public Q = 99` / `F(x) = x * x` / `F }` / `Box()` is `ArityMismatch`, never `F`. `Box = { public Q = 99` / `F(x) = x * x` / `F }` / `B = { Box }` / `B.Q` is `UnresolvedImplicitParams`: `B` has only its own members, so `B.Q` is the fallback `Q(B)`, and nothing declares `Q`.

```katlang
P = tick()
A = P
B = { P }
A, P, A, B(), B
```
⇒ `S[1, 1, 1, 2, 1]`

The bare reads share `P`'s one entry, and `B()` is a fresh call of `P`. A first zero-supply call establishes the target's empty entry: `P = tick()` / `A = P` / `A(), P` is `S[1, 1]`. Later calls stay fresh: `P = tick()` / `B = { P }` / `B(), B(), P()` is `S[1, 2, 3]`. A carrier's own member and its bare read are separate from a fresh call: `B = { public P = tick()` / `public Q = 99` / `P }` / `B.P, B(), B, B.P` is `S[1, 2, 1, 1]`. One evaluation serves an alias and its target: `Only(*xs) = tick()` / `A = Only` / `A, Only, A` is `S[1, 1, 1]`.

Declarations beside the row make a carrier: `F(x, y) = x - y` / `A = { k = 1` / `F }` / `B = A` / `B(10, 3), A.k` is `S[7, 1]`. A carrier's call runs at its declaring activation: `F(k) = { B = { V = trace(k)` / `V }` / `B() + B.V }` / `F(3)` is `6` after one `trace(3)`. The target is fixed where the alias is written: `F(x) = x` / `A = F` / `H = { F(x) = x * 100` / `A(2) }` / `H` is `2`. Roles are the target's: `Inc(x) = x + 1` / `A = abs` / `K = A(Inc)` / `K(-5)` is `4`. Builtin laziness survives: `I = if` / `I(true, 1, 1 / 0)` is `1`, `A = { if }` / `A(true, 1, 1 / 0)` is `1`, and `Eff(x) = trace(x)` / `M = map` / `M([], Eff)` is `[]` with an empty host log. Cardinality comes first: `C = count` / `C(1 / 0, 2)` is `ArityMismatch`, and a loop keeps its exact contract: `Inc(x) = x + 1` / `R = repeat` / `R(Inc)` is `ArityMismatch`. A family dispatches as itself: `Fact(0) = 1` / `Fact(n) = n * Fact(n - 1)` / `F = Fact` / `F(4)` is `24`, while `Fact(0) = 1` / `Fact(n) = n * Fact(n - 1)` / `F = Fact` / `F(1, 2)` is its cardinality `ArityMismatch`. An unnameable family can be aliased: `Sign(1) = 'p'` / `Sign(-1) = 'n'` / `SA = Sign` / `map([1, -1], SA)` is `['p', 'n']`.

Open through a reference: `open A` / `Lib = { public Z = 2 }` / `A = Lib` / `Z` is `2`, while a carrier exposes nothing of its target: `open A` / `L = { public X = 5 }` / `A = { L }` / `X` is `UnresolvedImplicitParams`. A self-dependent open: `Lib1 = { public X = { public X = 1` / `0 }` / `0 }` / `G = { open A, Lib1` / `A = X` / `X }` / `G` is `UnresolvedOpenTarget`.

Reference cycles: `A = B` / `B = A` / `1` is `1`, and `A = B` / `B = { public X = 1` / `A }` / `G(p) = A.X` / `1` is `UndeclaredIdentifier`, the certain fallback name.

Calculations keep their own entry: `P = tick()` / `A = P()` / `A, A, P` is `S[1, 1, 1]`. A block row is not flattened: `F(x) = x` / `A = {{ F }}` / `A(1)` is `ArityMismatch`.

Missing outputs: `G = { public X = 1 }` / `A = G` / `A*` is `SpreadMissingOutput`, while `G = { public X = 1 }` / `C = { G }` / `C*` is `MissingOutput`.

<a id="law-fwd-04"></a>

### FWD-04 — A runtime-target alias takes its callable from one binding cell in its declaring context. An identity of any arity is invoked freshly, absence leaves a value view, and a failure stays a failure

- **Classification.** A non-root open body ([FWD-03](#law-fwd-03)) is a runtime-target alias when inference and lifting leave it no input of its own and its sole written row is one of the following.
  - An enclosing parameter binding (`A = f`), whether written, inferred or bound by a branch.
  - An argumentless `.Algorithm` link whose receiver has no statically declared `Algorithm` member (`A = R.Algorithm`, `A = Mk(5).Algorithm`). Joint signature selection decides the link's class (PAR-08).
  - An argumentless member path whose head is a parameter (`A = b.G`, `A = b.H.G`).
  - An argumentless member edge over a receiver known only at run time through a transparent reference or chain of them (C2-1). With `R = y`, `A = R.Algorithm` is `A = y.Algorithm` and `A = R.Inc` is `A = y.Inc`.
  - A name or static structural path that selects another such alias, including a forward reference.
- Written unbraced it is a transparent reference whose target only the run supplies (FWD-03). Written in braces or beside its own declarations it is a carrier over a runtime row.
- The classification is a front-end fact. A runtime-target alias records no target, arity, lifting signature or forwarding contract: every front-end question is answered as for an ordinary zero-parameter property, with dynamic argument roles, so nothing static is fabricated.
- **Member paths.** Decide whether the head already denotes an enclosing parameter before inferring inputs for this body. In a lone argumentless path such as `A = b.C` or `A = b.C.D`, the member names then add no input. This exemption from [DOT-05](#law-dot-05) follows transparent references. With `p` an enclosing parameter and `x = p`, `A = x.y` is `A = p.y` and infers no `y`. With `x = { p }`, the carrier has its own structure and a missing `y` participates in ordinary fallback inference.
- **One binding cell.** Resolve the row in the alias's declaring context. A parameter row uses the supplied cell itself, even when another activation forwards it (NEED-08). An `.Algorithm` link uses CR-15's one receiver. A structural hit supplies the member's identity. For the `.Algorithm` route see [DOT-01](#law-dot-01) and [CR-14](#law-cr-14). An ordinary extension fallback computes a value and supplies no callable identity (DOT-09).
- **Lifetime.** For a row other than a parameter, establish the cell lazily without evaluating the row. The key follows [PROP-08](#law-prop-08), with one cell per declaring binding and owning invocation. The nearest actual call in the declaring chain owns it, and reads through its retained activation share it. Where no call owns that chain, an exported alias has one cell per run. An inline structural forwarding carrier ([FWD-03](#law-fwd-03)) has one cell per actual call that owns its place. Where none does, the run has one per written occurrence, whoever reads it (owner decision of 2026-12-17). Distinct runs and distinct host scope objects never share recorded cells (PROP-07).
- **Carrier members.** The row of a structural forwarding carrier and a structural read of its member use the same declaring binding for that member ([PROP-07](#law-prop-07), [PROP-08](#law-prop-08)). Naming the block preserves this sharing, even when only a property read activated its owner. Captures use their lexical owners. Reading a member alone need not demand the row.
- **Loaded module root.** When the root is a runtime-target forwarding carrier, the run owns one lazy cell for the module declaration ([MOD-08](#law-mod-08), [MOD-09](#law-mod-09)). Every load site, holder and reader shares the receiver's outcome, including a failure. Resolving the target for publication uses that same cell. A carrier declared inside the module follows the ordinary lifetime rule for its own declaration.
- **Two channels, one cell.** The alias's bare read is the cell's VALUE, with property-style provenance, and a VALUE read never initiates the CALLABLE projection. Every callable use is the cell's CALLABLE projection. For a callable target both channels share every receiver demand, whichever comes first.
- **Supplied transparent reference.** Both channels retain the original argument's binding context through parameter forwarding (NEED-08). The callable keeps its identity, members, lexical owner and [publication origin](#law-prop-06). Recovering that origin never demands the receiver again or adds an effect.
- **An identity of any arity.** When the cell projects a callable identity, that identity is the alias's callable in every callable position: direct, grouped and structural calls, lexical dot calls, higher-order arguments and forwarding, callbacks, clause dispatch, loop steps and META capture. The decision is per declaring activation and per supplied identity, so one declaration can be a callable in one activation and a value view in another.
- **Fresh invocation.** `A(args)` and `A()` on an identity are ordinary invocations ([NEED-05](#law-need-05)) with exactly the written supply, under the target's publication origin. `A = R.Algorithm` never reuses `R`'s captured arguments. The cell's sticky outcomes are its VALUE and its identity, never a call result.
- **Absence: the value view.** With no projected identity (a member path's miss or a value parameter), bare `A` and `A()` both demand the cell's VALUE. The first demand may run the row, and later demands reuse its outcome. A non-empty supply is the row's arity rejection, and a passed `A` has no callable identity (`NotAnAlgorithm` at invocation).
- **Failure is not absence.** A projection failure (receiver, decode, ownership, route, callee, `DemandCycle`, cancellation, a resource limit) stays a failure with its kind, never absence, never an ordinary property and never a retry (NEED-06). A projection that re-enters its own active cell is `DemandCycle` (NEED-09), and a completed chain that leads back into itself is the alias-cycle `IllegalInEval`.
- **Members and open.** Written member access `A.K` through a transparent runtime reference reads its target's members, and a callable passed through it is its normalized target. A carrier keeps its own members, whether written or passed. For `open`, a carrier is a namespace of its own declarations. A reference to a runtime row (`A = f`, `A = b.C`, `A = R.Algorithm`), directly or through a chain of references, declares nothing, so opening it provides nothing. A reference whose static path ends at a carrier opens that carrier's own public declarations. Nothing of a runtime target is imported or projected.

**Qualifications**
- Formula lifting runs first: `Mk(t) = …` / `A = Mk.Algorithm` is the formula `A(t) = Mk(t).Algorithm`, never a runtime alias.
- Under a closed list these rows are no aliases and no bare-forwarding targets: the row is an ordinary read (FWD-02).
- Under [DOT-01](#law-dot-01), a statically known receiver that declares `Algorithm` makes the row an ordinary static path, and over a receiver known only at run time the member-first decision is made when the alias is used, for every member name (C2-1). A target that is no name and no member path stays refused.
- A host-built alias over a runtime row is admitted before evaluation.
- The row of a cell that the run owns starts with nothing inherited from its first reader, as an exported calculation does (PROP-08). What the row gives does not depend on which use comes first, apart from the order of effects.
- A transparent reference supplied by a host without a property of its own keeps the declaring binding context. Where no level of the chain is activated, the cell belongs to the context of the evaluation that uses it. For a supplied transparent reference this is the original caller, even when another call invokes it.

**Examples**

```katlang
Square(x) = x * x
Apply(f, x) = f(x)
Use(f) = {
  A = f
  A(9), 2.A, Apply(A, 4)
}
Use(Square)
```
⇒ `S[81, 4, 16]`

```katlang
Only(*xs) = tick()
Use(f) = {
  A = f
  B = A
  A, B, B(), A()
}
Use(Only)
```
⇒ `S[1, 1, 2, 3]`

```katlang
Box = { G(x) = x * 10 }
Use(b) = {
  A = b.G
  A(3), 3.A
}
Use(Box)
```
⇒ `S[30, 30]`

`A` infers no `G`: it is a runtime reference to the member `b` provides.

```katlang
G(o) = tick()
Use(b) = {
  A = b.G
  A(), A, A(), A
}
Use(5)
```
⇒ `S[1, 1, 1, 1]`

`G` is the extension fallback here, a computed value, so every read answers one cell. With no lexical `G` the same miss is `UnknownName`: `Use(b) = { A = b.G` / `A }` / `Use(5)` is `UnknownName`, and `Use(b) = { A = b.G` / `A(3) }` / `Use(5)` is `ArityMismatch`. A value view is no callable: `Call(g) = g()` / `Use(f) = { A = f` / `Call(A) }` / `Use(5)` is `NotAnAlgorithm`.

```katlang
Capture(meta op) = op
Only(*xs) = tick()
R = Capture(Only())
A = R.Algorithm
A(), A, A(), A
```
⇒ `S[1, 1, 2, 1]`

The first call establishes `Only`'s entry and the bare reads share it. A receiver is demanded once for both channels: `Capture(meta op) = op` / `Only(*xs) = 7` / `Mk(t) = if(trace(t) > 0, Capture(Only()), 0)` / `A = Mk(5).Algorithm` / `A, A()` is `S[7, 7]` after one `trace(5)`.

The uses of an inline carrier share its receiver too, here because no call owns the place and the run does:

```katlang
Capture(meta c) = c
Only(*xs) = tick() * 100
Mk(n) = if(tick() > 0, Capture(Only(n)), 0)
Both(f) = f(), f
Both({ Mk(5).Algorithm }), tick()
```
⇒ `S[S[200, 200], 3]`

`Mk(5)` takes the first tick and the call `f()` the second, which establishes the value that the read `f` gives. Writing the carrier twice, `Both({ Mk(5).Algorithm }), Both({ Mk(5).Algorithm }), tick()`, gives `S[S[200, 200], S[400, 200], 5]`: each occurrence has its own cell. With `Use(k) = Both({ Mk(k).Algorithm })`, each call of `Use` owns the cell of its carrier.

Put `Capture`, `Only` and `Mk` from this example in a module with the single output row `Mk(5).Algorithm`. Load it as `M`. Then `Both(M), tick()` gives `S[S[200, 200], 3]`. With `Rev(f) = f, f()`, the rows `Rev(M), M, tick()` give `S[S[200, 300], 200, 4]`. The call runs `Only` again and leaves its first result available to the last read.

A carrier can use its own member to choose the target. In [the collecting-owner examples](../../conformance/features/property-cache.json) `Coll(*xs)` passes a block with `public H = count(xs) + tick()` and row `Choose(H).Algorithm` to `Both(f)`. `Choose` returns a call reference to `One()` for 1 and `Two()` otherwise. With a fresh counter, a bare `Coll` gives `S[1, 1]` for either `f(), f.H` or `f.H, f()`. The [Lean guards](../../lean/KatLangArityLaws/RuntimeAliasGuards.lean) and [cache checks](../../dotnet/tests/KatLang.Tests/CollectingPropertyOwnerContextTests.cs) cover both spellings of the block.

Members follow the target, and a carrier keeps its own:

```katlang
Lib(*xs) = {
  public K = 99
  0
}
K(v) = 7
Navigate(f) = f.K
Use(f) = {
  A = f
  C = { public K = 5
    f }
  Navigate(A), A.K, Navigate(C), C.K
}
Use(Lib)
```
⇒ `S[99, 99, 5, 5]`

A runtime alias opens as its own namespace: `Outer(n) = {` / `Lib = { public X = 10` / `n }` / `P = { open Lib` / `X }` / `P + Lib` / `}` / `Outer(1)` is `11`. Failures keep their kind: `R = 5` / `A = R.Algorithm` / `A(9)` is `TypeMismatch`, and `Capture(meta op) = op` / `A = R.Algorithm` / `R = Capture(A(1))` / `A(2)` is `DemandCycle`.

## DOT — Dot syntax: member access, the `.string` intrinsic, and extension calls

A *dot edge* is `R.n` or `R.n(args)`, with *receiver* `R`. [DOT-01](#law-dot-01) selects a *structural member*, a dot-only intrinsic or *extension fallback* (also called dot fallback or lexical fallback). The last makes `R.F(args)` the ordinary *extension call* `F(R, args)`. A *fluent receiver* (or spread receiver) `R*.F(args)` is not a dot edge: it is the written call `F(R*, args)`. The laws below fix which meaning an edge takes, how chains navigate, how the receiver reaches the callee, how dot edges take part in inference and Grace, and what a dot expression denotes on the algorithm channel.

<a id="law-dot-01"></a>

### DOT-01 — Selecting a declared member, dot intrinsic or extension

- This law covers every ordinary (non-spread) dot edge `R.n` or `R.n(args)`, whatever its member's spelling, `string` included.
- **Selection.** If the resolved receiver has algorithm identity and declares a member `n`, the edge denotes that member. "Declares" means the member is written in the receiver: `public` or not, a property or a callable. Selection is by declaration (RES-08).
- **Accessibility, checked afterwards.** A selected member that is not accessible from the site is a `LocalOnlyProperty` error, never a fallback. The main case is a member that depends on an owner activation the site does not have. A member defined only inside clause-family branches is the same error.
- **No argument list.** An argumentless structural path selects the member. A value consumer demands its zero-argument value (CALL-05, PROP-04, VAL-06). A callable consumer projects its callable identity, if any, under [DOT-09](#law-dot-09) and never demands that value. A further path step navigates its structure under DOT-02.
- **With an argument list.** Only the written arguments are supplied. A callable member is invoked under [NEED-05](#law-need-05). A value-only runtime member follows FWD-04. Neither case supplies the receiver or demands its output (DOT-02).
- **Structural miss.** When the receiver has no algorithm identity or the lookup finds no declaration even in a branch, select by spelling. `string` selects number-to-text ([DOT-08](#law-dot-08)), `Invoke` fresh invocation ([CR-5](#law-cr-5)), `Arguments` the argument view ([CR-8](#law-cr-8)) and `Algorithm` callee projection ([CR-14](#law-cr-14)). These edges never consult a lexical callable, even if the intrinsic refuses its receiver (`5.Algorithm` is `TypeMismatch`). Every other miss takes the extension route ([DOT-03](#law-dot-03)). A spread receiver follows [DOT-07](#law-dot-07) instead.
- Values without algorithm identity ([ALG-02](#law-alg-02)) include numbers, strings, Booleans, lists, captures, call results and argument-bearing dot results.

**Qualifications**
- **Aliases.** A receiver's members are those of its structure. A transparent reference has its target's members. A structural forwarding carrier has only its own declarations, never its target's. A value-only runtime reference has no structure, so it is a value receiver (FWD-04).
- **Private members are reachable.** Structural dot reaches private members, including private members of a loaded module (`M.Priv`). `open` and dotted open steps provide only public members (MOD-05).
- **Branch-only members.** A family exposes no branch members, and a branch-only member is an error, not a miss, even when a lexical callable of that name is visible.
- **Call results never navigate.** `Mk.V` navigates a parameterized container without calling it, while `Mk(3).V` is the extension call `V(Mk(3))`.
- A member named `string` is an ordinary member ([DOT-08](#law-dot-08)).

**Examples**

```katlang
V(x) = 99
Obj = {
    public V = 42
    W = 7
    0
}
B(a, c) = a * 100 + c
Lib = {
    public B(c) = c + 1
}
Obj.V, Obj.W, 5.V, Lib.B(5), 3.B(5)
```
⇒ `S[42, 7, 99, 6, 305]`

`Obj.W` reaches the private `W`, `5.V` is `V(5)`, `Lib.B(5)` calls the member with no receiver, and `3.B(5)` is `B(3, 5)`.

```katlang
F(0) = { Q = 1
    0 }
F(n) = n
Q(x) = 99
F.Q
```
⇒ `LocalOnlyProperty`

```katlang
V(x) = x + 100
Mk(x) = { public V = 7
    x + 3 }
Lib = { public Q = 1 }
Ref = Lib
Car = { Lib }
Q(x) = 99
Mk.V, Mk(3).V, Ref.Q, Car.Q
```
⇒ `S[7, 106, 1, 99]`

```katlang
Lib = { public F(x) = x + 1
    trace(9) }
Lib.F(1)
```
⇒ `2`

There is no host event: only the extension fallback supplies the receiver as an argument.

<a id="law-dot-02"></a>

### DOT-02 — Structural-first holds at every level of a chain, and navigation never evaluates an intermediate container's output

- A receiver that is itself an argumentless dot edge `X.M`, whatever `M`'s spelling (`string` included), is resolved by navigation:
  1. `X` is resolved the same way, recursively.
  2. If `X` declares `M`, the receiver is that member's algorithm, read through its structure ([DOT-01](#law-dot-01)). An accessibility or branch-only error belongs to this intermediate edge.
  3. On a structural miss, use the result of [DOT-01](#law-dot-01) as a value receiver for the next edge. With ordinary extension names, `3.A.B` is `B(A(3))`.
- Navigation reads identity. No intermediate container's output is evaluated, and a parameterized container is navigated without being called.
- A parameter head is navigated through its supplied cell's callable projection, never its own VALUE. A runtime projection may demand another cell, such as the receiver of an `.Algorithm` link. If that demand fails, navigation propagates the failure (NEED-06, CR-15, [CR-16](#law-cr-16)).
- Some receivers are never navigated: an argument-bearing edge (`Lib.Sub().Q`, `Mk(3).V`) and a capture. Each is a value.
- Navigate a member selected under [DOT-01](#law-dot-01) even for `string` (`Obj.string.Q`). The intrinsic's result takes step 3.
- For `Invoke`, `Arguments` and `Algorithm` too, navigation stops at an intrinsic. So `R.Algorithm.n` is the extension call `n(R.Algorithm)` ([CR-14](#law-cr-14)).

**Qualifications**
- **Explicit empty arguments make the receiver a value.** `Lib.Sub().Q` is `Q(Lib.Sub())`.
- **A value-only runtime member** has no structure, so the edge that reads it is a dot result and the chain continues by fallback (FWD-04).
- **The higher-order channel is separate.** A dot chain used as a callable is covered by DOT-09.

**Examples**

```katlang
Lib = {
    public Sub = {
        public Q = 1
    }
}
Q(x) = 99
A = x + 7
B = x * 5
Lib.Sub.Q, (Lib.Sub).Q, 3.A.B, B(A(3)), Lib.Sub().Q
```
⇒ `S[1, 1, 50, 50, 99]`

```katlang
F(x) = { public Sub = { public Q = 5
        tick() }
    tick() }
Q(v) = 99
F.Sub.Q, tick()
```
⇒ `S[5, 1]`

Neither inner `tick()` runs, and `F` is never called.

```katlang
G(x) = { public Sub = { public Q = 1
        x }
    0 }
Q(v) = 99
G.Sub.Q
```
⇒ `LocalOnlyProperty`

<a id="law-dot-03"></a>

### DOT-03 — Extension fallback passes the receiver as the ordinary leading argument: `R.F(args)` ≡ `F(R, args)`

- Structural dispatch and the intrinsics take priority (DOT-01, DOT-02). Only on an extension miss does `R.F(a₁, …, aₙ)` proceed as the written call `F(R, a₁, …, aₙ)`, and `R.F` as `F(R)`, from the state left by the receiver probe.
- **One call assembly.** The original receiver expression is the leading written slot of the ordinary call ([NEED-05](#law-need-05)). Fallback uses the same supply formation for every callee, with no receiver-specific binder or builtin path.
- **An ordinary supplied computation.** A non-spread receiver is evaluated at most once, on first VALUE demand in the callee's own order (CALL-02, CALL-06, NEED-03). For a spread receiver `R*` ([DOT-07](#law-dot-07)), apply [SUP-02](#law-sup-02), [NEED-07](#law-need-07) and [CR-11](#law-cr-11).
- **A non-spread receiver is one argument, whatever its value** (a scalar, a sequence, a list, `()`, `[]`, a block, a property, a call result, a selection). Its element count never determines call arity. Fixed and collecting parameters take it whole ([SEQ-03](#law-seq-03), [CALL-04](#law-call-04), [VAR-01](#law-var-01)).
  - In a builtin `collection` or value slot, it follows the same demand and property-cache rules as a written argument such as `A` in `count(A)` (COLL-02, CALL-05, PROP-05).
  - A META builtin's `meta` parameter captures it exactly as it would capture the written argument, so `Step(0).while` is `while(Step(0))`, while a property receiver `Start.while` is the ordinary META refusal (CR-2, CR-17).
- **Same observables on every path.** From that state the fallback and the written call agree on value, emitted count, inner error kind, caching and host effects (RUN-01). A rewrite that skips the receiver probe can lose its effects.
- **Static validity.** Where the fallback is statically certain (DOT-05), the dotted call also has the written call's static validity: under a closed list or in a branch body its fallback name is checked exactly like the written callee name.

**Qualifications**
- **An empty value is one argument.** `One(a) = 1` / `().One` is `1`. Only a spread of an empty value (`()*` or `[]*`) supplies nothing.
- **A receiver that names a callable** is passed on both channels, exactly as the written argument would be: `Inc(x) = x + 1` / `Apply1(f) = f(1)` / `Inc.Apply1, Apply1(Inc)` is `S[2, 2]`.
- **Both channels.** On extension fallback the result has the same value-only status as the written call ([ALG-02](#law-alg-02)). For a structural path or intrinsic `.Algorithm` projection see [DOT-09](#law-dot-09).
- **A runtime-decided receiver** (a parameter) is projected for its callable identity only, never VALUE-demanded to choose the route (NEED-06). The fallback then supplies it unevaluated: `Ign(x) = 0` / `G(p) = p.Ign` / `G(trace(1))` is `0`, with no host event.
- **Other routes.** [DOT-01](#law-dot-01) excludes structural members and dot intrinsics from extension fallback. A dot edge is never the `load` directive (MOD-07): `x.load` follows the dot route like any other member name, and `5.load`, whose fallback is certain and names nothing, is `UnboundLoadReference`, while the written `load(5)` is the directive.
- **`Algorithm` and the extension (C2-1).** Compare the miss routes in [DOT-01](#law-dot-01). With a lexical `Algorithm(x) = 99`, `5.Algorithm` is `TypeMismatch`, while `Foo(x) = 99` / `5.Foo` is `99`. The extra receiver argument on the extension route matters to loop setup ([CR-9](#law-cr-9), `dot-algorithm-miss-on-a-value-is-not-the-extension`, `dot-ordinary-name-miss-takes-the-extension`).
- **Captured extension calls.** A `meta` parameter captures an argument-bearing extension edge as the written call it is. The plan of `5.Add(1)` is that of `Add(5, 1)`, with the receiver as its first supplied cell, so `R.Arguments.count` counts it and `R.Invoke()` runs `Add(5, 1)` afresh (CR-9, CR-10).
- The equivalence is about the call. The occurrence order an inferring body reads from the two spellings differs (DOT-05).

*Evidence for Q-66.* [Ledger row E-17](../design/formal-correspondence-ledger.md#evaluator-and-heap) gives the receiver, fallback and state premises of the dot-call theorem and the additional conditions for loop calls.

**Examples**

```katlang
Add(x, y) = x + y
Coll(*xs) = xs
Sub(a, b) = a - b
10.Sub(3), Sub(10, 3)
(1, 2)*.Add
(1, 2).Coll, Coll((1, 2))
(1, 2)*.Coll
[1, 2].Coll
().Coll, ()*.Coll
(1, 2).Coll(3)
```
⇒ `S[7, 7, 3, L[S[1, 2]], L[S[1, 2]], L[1, 2], L[L[1, 2]], L[S[]], L[], L[S[1, 2], 3]]`

- `Add(x, y) = x + y` / `(1, 2).Add` is `ArityMismatch`, exactly like `Add((1, 2))`.
- `Coll(*xs) = xs` / `A = ((1, 2), 3)` / `A[0].Coll, Coll(A[0])` is `S[L[S[1, 2]], L[S[1, 2]]]`.
- `A = tick()` / `A.sum, sum(A), A` is `S[1, 1, 1]`, with one tick.
- `Second(a, b) = b` / `trace(1).Second(trace(2))` is `2`, with host log `[trace(2)]`: the receiver is never demanded.
- `Flip(a, b) = b + a` / `trace(1).Flip(trace(2))` is `3`, with host log `[trace(2), trace(1)]`: the callee's demand order, not receiver first.
- `Second(a, b) = b` / `trace(1).Second(trace(2), trace(3))` is `ArityMismatch` with no host event: cardinality is checked before any demand, the receiver's included.
- `Twice(a, b) = a + a + b` / `tick().Twice(10)` is `12` after one tick: demanded at most once.
- `Third(a, b, c) = c` / `trace((1, 2))*.Third(trace(3))` is `3`, with host log `[trace(S[1, 2]), trace(3)]`: a spread receiver is formed with the supply.
- `B = tick()` / `Ign(x, y) = y` / `B.Ign(tick()), B` is `S[1, 2]`: the argument takes the first tick and the root read of `B` the second, so an unused property receiver performs no access (NEED-10).

<a id="law-dot-04"></a>

### DOT-04 — The fallback callee is resolved by ordinary callable resolution; a missing member on a known receiver falls back like any other

- Resolve an extension callee `F` exactly as in a written `F(…)` at that site, including algorithm-valued parameters and prelude bindings ([RES-01](#law-res-01)). [RES-04](#law-res-04) governs eligibility for promotion.
- The front end decides this identity once, as a lexical name or a parameter, and the evaluator consumes that decision. Neither reconstructs it from spelling.
- A receiver that is statically known but lacks the member falls back exactly like a runtime receiver. Examples are `Math`, a block and a loaded module. The fallback is valid when a lexical callable of that name is visible. Otherwise the name is promoted like a bare name in an inferring body, and under a closed list or in a branch body it is the written callee name's `UndeclaredIdentifier` (DOT-05).
- Static receiver knowledge never shapes selection. It determines whether the fallback is statically certain ([Dot-call resolution](../design/language-rules/ownership-and-lookup.md#dot-call-resolution-and-missing-members-g-24)). No layer may branch on the receiver's spelling.

**Qualifications**
- `Math.cos(1)` gives `ArityMismatch` because `Math` has no lowercase members. The fallback `cos(Math, 1)` supplies two arguments to a one-parameter function (see [Arity error payloads](../design/language-rules/sequences-lists-and-calls.md#arity-error-payloads)).
- **Missing member without a lexical callable.** At an inferring root, `Lib.Dubel(4)` promotes `Dubel` to an implicit parameter of the root, so the run reports `UnresolvedImplicitParams` for a program that supplies none.
- **Open ambiguity.** A fallback name that reaches an open level with two providers is `AmbiguousOpen`: at the front end when the fallback must be selected, at run time when it only may be (RES-03).

**Examples**

```katlang
D(a, t) = a.t
K(a, t) = t(a)
Lib = { public Double(x) = 2 * x }
Dubel(a, b) = b * 3
Ceiling(a, b) = b * 2
D(7, {a + 1}), K(7, {a + 1}), Lib.Dubel(4), Math.Ceiling(2.1), Lib.Double(4)
```
⇒ `S[8, 8, 12, 4.2, 8]`

`Lib.Dubel(4)` is `Dubel(Lib, 4)`, and `Math.Ceiling(2.1)` is `Ceiling(Math, 2.1)`.

`0.5.cos == cos(0.5), cos(0.5) == Math.Cos(0.5)` is `S[true, true]`.

<a id="law-dot-05"></a>

### DOT-05 — In parameter inference a dot edge contributes receiver, then member (only if the fallback may be selected), then arguments; a closed list checks a certain fallback name

*C#-only by design.*

- When an algorithm's implicit signature is inferred (PAR-03, PAR-05), a dot edge contributes free-name occurrences in this order:
  1. its receiver;
  2. its member name, as the lexical-fallback occurrence, only when the fallback may be selected at run time. This holds when the receiver statically lacks the member, or when its algorithm identity is not statically known (a parameter, an unresolved name);
  3. its written arguments.
- Some members never contribute: a member the receiver statically declares, a branch-only member, a member of a receiver that statically fails, and the dot-only intrinsic edges of [DOT-01](#law-dot-01).
- The order is source order and is independent of the run-time invocation order `t(receiver, args)`. `K = a.t(b)` infers `(a, t, b)`, while `K = t(a)` infers `(t, a)`.
- The fluent receiver is no dot edge: `a*.t(args)` is the written call `t(a*, args)` (DOT-07) and contributes in call order. So `K = a*.t` infers `(t, a)`, while `K = a.t` infers `(a, t)`.
- Under a closed explicit parameter list or in a clause-branch body nothing is inferred, and the member name is checked exactly when the fallback must be selected: a value receiver, or a statically known receiver that declares neither the member nor a branch-only member. An undeclared one is `UndeclaredIdentifier` at the member token, whether or not the definition is called.
- A fallback that only may be selected is not checked. The run-time receiver may supply the member, and a run-time structural miss with no resolvable callee is a run-time error.

**Qualifications**
- **A receiver decided by inference.** A receiver's structure may depend on what inference and lifting leave a body, such as a navigated body whose head is its own input, or an `.Algorithm` link body that keeps an input (PAR-08). Such a receiver counts as known once that is decided: where it certainly lacks the member, the fallback must be selected and the closed-list check applies. This refinement turns *may* into *must*, never into *never*, so inferred signatures do not change.
- **A receiver already known.** If `A = x` gives `A` its own input `x`, `A` keeps its own structure ([FWD-03](#law-fwd-03)). In `G() = A.foo` the miss is already certain. In `G(x) = x.foo` the argument can supply `foo` at run time. [MOD-10](#law-mod-10) governs the timing in a loading clause.
- **Parameter-rooted member paths.** [FWD-04](#law-fwd-04) exempts a lone runtime member reference such as `A = b.C`, including a path through a transparent reference. With `R = y`, `A = R.Inc` is `A = y.Inc` and infers no `Inc` (C2-1). In `A = b.C + 0`, `A = b.C + 1` and `A = b.C(1)`, the ordinary rule still counts `C` when fallback may be selected.
- **`load`.** A fallback named `load` that nothing binds is never inferred. One that must be selected is `UnboundLoadReference`, and one that only may be selected stays a run-time question (MOD-07).
- **A marked receiver call.** An extension edge whose receiver is a written call to a declaration marked with `*` is no dot edge for this order: from parameter detection onward it is the lowered call `F(R*, args)`, which contributes in call order (SUP-08). With `A(x, y)* = x, y`, `H = A(x, y).F(3)` infers `(F, x, y)`.
- This is own-occurrence order, before lifting. Names lifted from callees follow it (PAR-05), and the lifting roles of a dot edge are PAR-07's.

**Examples**

```katlang
K = a.t(b)
K(7, {x - y}, 1)
```
⇒ `6`

```katlang
K = Obj.V
Obj = { public V = 42 }
Get(obj) = obj.size
Box = { public size = 3 }
K, Get(Box)
```
⇒ `S[42, 3]`

`K` takes no parameter. Under the closed list, `Box` supplies the member at run time.

- `K = a*.t` / `K({x + 1}, 5)` is `6`.
- `Get(obj) = 5.size` is `UndeclaredIdentifier`, the same verdict as `Get(obj) = size(5)`.
- `F(x) = Math.Ceiling(x)` is `UndeclaredIdentifier` (see [The static obligation of a fallback name](../design/language-rules/ownership-and-lookup.md#the-static-obligation-of-a-fallback-name-q-75-f-a-october-5-2026)).
- `Get(obj) = obj.size` / `Get(5)` is `UnknownName`, only at run time.
- `A = x` / `Get(o) = A.size` is `UndeclaredIdentifier`: `A` is a calculation with an inferred input, so it certainly has no such member.
- `5.load` is `UnboundLoadReference`, and `G = u.load` / `G(5)` is `UnknownName`: `G` infers only `u`.

```katlang
F(0) = 5.size
F(n) = n
F(1)
```
⇒ `UndeclaredIdentifier`

The branch is checked whether or not it is ever selected.

<a id="law-dot-06"></a>

### DOT-06 — Grace on a dot edge (`a~.t`, `a.~t`) only reorders inferred parameters; it never changes dispatch

*C#-only by design.*

- Grace combines with a dot edge in two ways. Each is ordinary Grace (PAR-06):
  - `a~.t` is postfix Grace on the bare receiver name, followed by an ordinary dot;
  - `a.~t` is an ordinary dot with prefix Grace on the member (fallback) occurrence.
- Both elaborate to the same executable dot edge as `a.t`. Only the enclosing algorithm's inferred parameter order may differ: from the base order `(a, t)` (DOT-05), both reach `(t, a)`. Structural-first selection, fallback and `.string` are therefore unaffected.
- Grace requires an inferred parameter (PAR-06). On a receiver or member whose binding is already fixed it is `InvalidGraceMarker`. That covers an explicit or captured parameter, a visible property, a member the receiver structurally owns, a dot-only intrinsic edge ([DOT-01](#law-dot-01)), and any occurrence on a closed level (a closed list, a clause branch's own rows).
- A free receiver that cannot move, the lone `o` in `Read = o~.V`, is valid saturation.
- Postfix Grace applies to one bare name, so on a compound receiver, a chain's second `~.` included, it is `InvalidGraceMarker`. Prefix member Grace stays eligible because it decorates the bare member occurrence.
- There is no dotless form: `a~t` is two unseparated same-line items.

**Examples**

```katlang
V(x) = 99
Obj = { public V = 42
    0 }
Read = o~.V
K = a~.t
J = a.~t
Obj.V, Read(Obj), Read(5), K({a + 1}, 7), J({a + 1}, 7)
```
⇒ `S[42, 42, 99, 8, 8]`

The graced edge still reads `Obj`'s own `V`, and a number still falls back.

These are parse failures:
- `K(a, t) = a~.t` is `InvalidGraceMarker`: `a` is an explicit parameter.
- `Obj = { public V = 42 }` / `Obj~.V` is `InvalidGraceMarker`: the receiver is a visible property.
- `Obj = { public V = 42 }` / `K = Obj.~V` is `InvalidGraceMarker`: `Obj` structurally owns the member.
- `K = a.~string` is `InvalidGraceMarker`.
- `K = a.b~.c` is `InvalidGraceMarker`, while `K = a.b.~c` is valid.
- `K = a~t` is `UnseparatedSameLineItem`.

`K = a~.string` / `K(5)` is `'5'`: the intrinsic is unchanged.

<a id="law-dot-07"></a>

### DOT-07 — A fluent receiver `R*.F(args)` is exactly the lexical call `F(R*, args)`; a grouped spread `(R*).F` is a capture receiver; a redundant group is erased

- **Fluent receiver.** `R*.F(args)` is the fluent spelling of the written lexical call `F(R*, args)`. The receiver's items are supplied as separate leading argument items under [SUP-02](#law-sup-02), [NEED-07](#law-need-07) or [CR-11](#law-cr-11). Structural lookup and the dot-only intrinsics never apply to a spread receiver: `F` is always the lexical callable `F`. Its parameter inference is the written call's: callee first, then the receiver (DOT-05).
- **Grouped spread.** The parenthesized form `(R*).F` is an ordinary dot edge on a capture: one value, with no structural members and no algorithm identity ([ALG-02](#law-alg-02), [SUP-07](#law-sup-07)). Apply [DOT-01](#law-dot-01). For an extension `F` this gives `F((R*))`.
- **Redundant group.** A redundant group (one slot, not a spread) around a receiver is erased: `(E).M` is `E.M`, and it navigates exactly as `E` does (SYN-06).

**Qualifications**
- **`R*.string` is not the intrinsic.** It is the lexical call `string(R*)`. Without a user `string`, it is an ordinary unresolved name.
- **Multi-slot group receivers.** A receiver such as `(1, 2).F` is also a capture: one value (DOT-03).

**Examples**

```katlang
Add(x, y) = x + y
Coll(*xs) = xs
A = (1, 2)
A*.Add
A*.Coll, (A*).Coll, Coll((A*)), (A)*.Coll, A.Coll
```
⇒ `S[3, L[1, 2], L[S[1, 2]], L[S[1, 2]], L[1, 2], L[S[1, 2]]]`

`Add(x, y) = x + y` / `A = (1, 2)` / `(A*).Add` is `ArityMismatch`.

```katlang
V(x) = x + 99
Obj = { public V = 7
    0 }
Obj.V, Obj*.V, (Obj*).V, (Obj).V
```
⇒ `S[7, 99, 99, 7]`

The fluent and capture receivers never see the member.

```katlang
string(x) = 99
A = 5
A.string, A*.string, string(A)
```
⇒ `S['5', 99, 99]`

`A = 5` / `A*.string` is `UnresolvedImplicitParams`.

<a id="law-dot-08"></a>

### DOT-08 — The dot-only, zero-parameter `.string` intrinsic

- Apply these rules when [DOT-01](#law-dot-01) selects the number-to-text intrinsic.
- **Receiver.** The receiver is demanded as a zero-argument value under the one zero-argument value-demand law (CALL-05). A named property is read through its binding's ordinary cached access (PROP-05), an alias through the binding it reads (FWD-03), and a parameter under [PAR-01](#law-par-01). If the demand is rejected, [CALL-05](#law-call-05) determines the report by callable kind. Thus `Fam.string` on a source family reaching this demand gives `NoMatchingBranch`.
- **Kinds.** Only a number converts. Any other value kind is `TypeMismatch`.
- **Arguments.** The intrinsic accepts exactly zero supplied arguments: `x.string` writes no argument list and `x.string()` an empty one, and neither supplies an argument. The lookup in [DOT-01](#law-dot-01) comes first. That lookup never demands the receiver's VALUE or a container's output, though a runtime projection on the receiver's path may demand another cell (DOT-02). A written argument list then follows [NEED-05](#law-need-05)'s run-time order, like every callee's. The intrinsic has no order of its own:
  - **Supply formation.** Apply [NEED-01](#law-need-01) and [SUP-02](#law-sup-02) to the written list, including any transfers under [NEED-07](#law-need-07) or [CR-11](#law-cr-11).
  - **Ordinary arguments.** The intrinsic demands none of the argument cells.
  - **Cardinality.** An admitted supply of one or more items is rejected with `ArityMismatch` before the receiver or any ordinary argument is demanded. The rejection demands neither.
  - **Receiver VALUE demand.** Only a supply of zero items (no written list, an empty one, or spreads that supply no item) reaches the intrinsic, which then demands its receiver's VALUE and converts it.
  - **Extension fallback is a different route.** `R.F(args)` is the call `F(R, args)`, whose callee demands its arguments, the receiver among them, in its own demand order (DOT-03). Neither route has an argument-first or a receiver-first rule.
- **Text.** The result is a string value holding the number's canonical positional text, which OP-14 fixes. Strings compare exactly (VAL-02), so this text is semantics, not presentation.
- **Representation.** `.string` exposes representation that `==` ignores ([VAL-11](#law-val-11)): `1.0 == 1, 1.0.string == 1.string` is `S[true, false]`.

**Qualifications**
- **Member case ([DOT-01](#law-dot-01)).** `Obj = { public string = 5 }` / `Obj.string` is `5`. A declared member without output reports its own missing output: `Obj = { public string = { X = 1 } }` / `Obj.string` is `MissingOutput`.
- **Lexical call.** The plain call can still use a lexical `string(x)`. `string(x) = 99` / `3.string, string(3)` is `S['3', 99]`.
- **Fluent receiver.** `A*.string` is the lexical call (DOT-07).

**Examples**

```katlang
A = tick()
A.string, A, A.string, 2.string, (3 + 4).string, 1.5.string
```
⇒ `S['1', 1, '1', '2', '7', '1.5']`

There is one tick.

- `Inc(x) = x + 1` / `Probe(u) = Inc.string` / `Probe(0)` is `ArityMismatch`: under a closed list the receiver is the zero-argument value demand.
- `Inc(x) = x + 1` / `Inc.string` is `UnresolvedImplicitParams`: at the inferring root the receiver has a value role, so the root lifts `Inc` and gains a parameter (PAR-07).
- `true.string` is `TypeMismatch`.
- `trace(5).string(trace(6))` is `ArityMismatch` with no host event: cardinality rejects the call before the argument or the receiver is demanded.
- `trace(5).string([trace(6)]*)` is `ArityMismatch` after `[trace(6)]`: the explicit spread is formed first.
- `trace(5).string(trace(())*)` is `'5'`, with host log `[trace(S[]), trace(5)]`: a supply of zero items is the intrinsic itself, and the receiver is demanded after formation.
- `trace(5).string` and `trace(5).string()` each give `'5'` with host log `[trace(5)]`.

<a id="law-dot-09"></a>

### DOT-09 — A dot expression has at most one callable identity, shared across callable positions

- For a dot expression eligible under [ALG-02](#law-alg-02), use one callable identity. The same identity applies to a supplied or forwarded argument, a builtin callback (`map`, `filter`, `reduce`), a loop step and a grouped callee `(R.M)(args)`. The loop step is the callee of the captured step call, so in `Lib.Step(0).repeat(2)` it is the member path `Lib.Step` (CR-13, CR-17).
- CALLABLE projection (NEED-06) obtains that identity. For a structural path it navigates without demanding the path's own VALUE or an intermediate container's output (DOT-02). The consumer determines which observation to make (ALG-10).
- **A structural path is its member.** An argumentless dot path whose every edge selects a declared structural member (DOT-02, with its accessibility check) carries that member's own callable: its identity, its parameters, its clauses and its members. A member that is a transparent reference carries its target, and a structural forwarding carrier carries itself (FWD-03). Calls use that identity ([NEED-05](#law-need-05)). Transport keeps that one identity, so every supply of one member, written dotted or opened, is the same callable, and `(R.M)(args)` is `R.M(args)`.
- **Value-only edges.** For `R.M(args)`, an extension result or an intrinsic other than `.Algorithm`, apply [ALG-02](#law-alg-02). Trying to invoke that result gives `NotAnAlgorithm` ([NEED-06](#law-need-06)).
- **Intrinsic link.** For argumentless `.Algorithm` selected under [DOT-01](#law-dot-01), [CR-14](#law-cr-14) requires a call reference of the current run. In every algorithm-capable position its identity is the runtime projection of the reference's captured callee (CR-13, CR-15), and a projection failure keeps its kind (NEED-06). Its bare VALUE is that callee's ordinary VALUE, never a callable result, and `R.Algorithm(args)` is a fresh call.
- **VALUE is separate.** Projection never demands the projected expression's VALUE. A VALUE demand of the same expression is the ordinary dot-call value (DOT-01, DOT-03), a structural member being read through its property cache. `(R.V)()` is the fresh call `R.V()`: it never reads or replaces `R.V`'s entry, and its owning success may establish an empty entry (PROP-06).
- **Parentheses never change identity** (SYN-06), and a call is written only after a callable reference (SYN-09), so `R.M(a)()` is a parse error.
- **No Math exception.** A qualified `Math.X` is an ordinary structural member reference of the prelude `Math` module, the same callable as the opened `X`. The lowercase alias stays a distinct binding (OP-11).
- **Receiver position is different.** There, DOT-02 navigation applies. A dot result used as a receiver is a value, and its use as a receiver grants no callable identity.

**Qualifications**
- A member that is a value-only runtime reference has no callable identity when passed on (FWD-04).
- A grouped call of a value-only runtime member is still that member's call: `(Box.A)()` and `(Box.A)(1)` are the member calls `Box.A()` and `Box.A(1)`, in C# as in Lean (audit finding C-1, [Whole-algorithm transport](../design/language-rules/ownership-and-lookup.md#whole-algorithm-transport-transparent-references-and-forwarding-carriers-m4-alias-unify-1-october-2026), [member and open-path cases](../../conformance/features/member-and-open-paths.json)).
- `(F)(1)` is `F(1)` for every callable reference (SYN-06), a dotted callee included.
- `X.Mk(1)()` is `UnseparatedSameLineItem` exactly like `Mk(1, 1)()`: the parser admits a call only after a name, an argumentless dot edge or Grace.
- **`Algorithm` in a callable alias (C2-1).** Apply [DOT-01](#law-dot-01) for every receiver. For ordinary route establishment see [CR-2](#law-cr-2). For loop setup and delayed access see [CR-9](#law-cr-9). A callable alias's row is classified by what it denotes, never by its spelling: with `R = y`, `A = R.Algorithm` and `A = R.Inc` are `A = y.Algorithm` and `A = y.Inc` (FWD-04).
- **META capture is a separate channel.** A `meta` parameter captures an argument-bearing edge (`Box.G(1)`, `Box.V()`, `5.Add(1)`) as a written invocation whose route is DOT-01's one dot decision. A member route's callee is the argumentless path, carrying this law's identity (CR-2, CR-13). An argumentless edge (`Box.G`, `5.Inc`) is never captured. Capture yields a call reference, not a callable identity, so the value clause above is unchanged.

**Examples**

```katlang
Box = { public G(x) = x * 10 }
Apply(f, v) = f(v)
Lib = { public F(x) = x + 1 }
Box.G(2), (Box.G)(2), Apply(Lib.F, 5), map([1, 2], Lib.F), Lib.F(0).repeat(2), Apply(Math.Abs, -5)
```
⇒ `S[20, 20, 6, L[2, 3], 2, 5]`

```katlang
Box = { public V = tick() }
Box.V, Box.V(), (Box.V)(), Box.V(), Box.V
```
⇒ `S[1, 2, 3, 4, 1]`

The grouped call is fresh, and the first read's entry survives.

```katlang
Sub3 = { public Q = 1
    0 }
Lib = { public Sub = { public Q = 1
        0 } }
Q(x) = 99
F(p) = p.Q
Inner = { public T = { public Q = 2
        0 } }
Lib2 = { public R = Inner.T
    public C = { Inner.T } }
F(Sub3), F(Lib.Sub), F(Lib2.R), F(Lib2.C)
```
⇒ `S[1, 1, 2, 99]`

A parameter bound to a structural path keeps the member's members. `Lib2.R` carries its target, while `Lib2.C` is a carrier that declares no `Q`, so the edge falls back.

- `Twice(f) = f() * 2` / `Sub(a, b) = a - b` / `Twice(10.Sub(1))` is `NotAnAlgorithm`, exactly like `Twice(Sub(10, 1))`.
- `Inc(x) = x + 1` / `(5.Inc)()` is `NotAnAlgorithm`.
- `Call0(f) = f()` / `Call0(5.string)` is `NotAnAlgorithm`.
- `Lib = { public V = tick() }` / `Call0(f) = f()` / `Call0(Lib.V), Call0(Lib.V), Lib.V` is `S[1, 2, 1]`: each supplied call is fresh, and the first establishes the empty entry.

## RES — Name resolution and ownership

A **declaration** introduces a name or specifies what to open in a scope. A parameter or property declaration can be written in source. Elaboration can also introduce a name, as with an inferred parameter. An [`open` declaration](#law-mod-01) names providers. A **binding** is an instance of a parameter or property declaration in a particular context. Binding a parameter associates it with its argument. Two parameter bindings can share one [cell](#need--call-by-need-supplied-computations-demand-and-transport). A property binding exists before any result is stored in its [entry](#law-prop-04).

KatLang decides what every written name denotes by one ordered model, the same in every layer. The **owner walk** searches outward over owning scopes, asking parameters before properties at each level, with the **prelude** as the outermost property level. For `open` **providers** see [RES-02](#law-res-02). [RES-04](#law-res-04) decides when a name is **promoted** to an implicit parameter. **Selection** picks a declaration by visibility alone, and **accessibility** of the selected member is checked afterwards. Lean models the runtime lookup chain, open ambiguity and accessibility and states the owner walk over supplied chains. C# performs front-end elaboration, exposure classification and editor analysis. [FORMAL-02](#law-formal-02) gives the Lean judgments for individual decisions.

<a id="law-res-01"></a>

### RES-01 — The owner walk: the nearest owning scope that declares a name decides

- A bare-name occurrence resolves by walking outward over its owning scopes, in this order: the body the name is written in; each enclosing algorithm body or clause-branch body; the program root; and the prelude, the outermost property level, which holds the builtins, `Math`, the Math aliases and the run's host operations.
- At each level two kinds of declaration are asked, in this order: first the parameters that level binds for name resolution (written, inferred, collecting, pattern or grouped captures, or clause-branch binders); then the properties it declares, of any visibility.
- A parameter that automatic parameter forwarding added is never asked: it belongs to the level's call interface, not to what a written name can denote (PAR-07).
- The first level that declares the name decides, and farther levels are never consulted. So a captured ancestor parameter beats a same-named property of any farther owner, root and prelude included; of several same-named enclosing parameters the nearest wins; and a nested property hides an outer one.
- Nesting depth adds no barrier to the walk. A reference written directly in an algorithm's body and one written in a body nested inside it select the same binding when the owner walk selects a declaration and no level between them, the nested body included, declares the name.
- Names compare exactly (case-sensitive), and no naming convention decides what a name is.
- **Renaming (Q-44).** A consistent rename to a fresh name preserves the calculation when, throughout the program under consideration, each written reference still selects the corresponding declaration, each implicit argument still comes from the corresponding binding, and parameter order and spelling-specific language roles are preserved. For a public declaration, this scope includes the consuming files that refer to it directly or through `open`.
- Formula lifting and bare forwarding observe names on both sides: the parameter a callee requests and the binding its caller or an enclosing scope supplies (PAR-07, FWD-02, Q-74). An alias exposes its target's parameter names (FWD-03). A written call supplies its arguments in their written positions.
- **Freshness.** Check the declarations and lookup sites affected by the new spelling, including existing uses of that spelling in client files.
  - *Lexical bindings.* Each renamed reference must still reach its declaration along the owner walk. The new spelling must keep distinct declarations distinct, including same-name clause groups (PROP-01, PAT-01), and must respect RES-05's parameter–property collision rule even for unused declarations.
  - *Newly captured references.* Check uses that already have the new spelling. A nearer declaration can capture a reference to an outer binding, displace an opened member (RES-02) or prevent promotion of a free name to a parameter (RES-04). At a dot site, a newly matching declared member takes precedence over an intrinsic or an extension that the site previously selected (DOT-01).
  - *Opened providers.* A renamed use through `open` must still select the corresponding public member. First check the whole owner walk, including the prelude (RES-02). Then check that the first open level providing the new name selects the same provider uniquely (RES-03). Also check existing uses of the new spelling that the renamed member might now supply or make ambiguous.
  - *The prelude and host operations.* The prelude owns builtins, `Math`, its aliases and the run's host operations (RES-06, RUN-05). A reference previously selecting one of these must still select it. Conversely, an open cannot supply a renamed reference if the prelude already owns the new spelling.
- A public member rename can require edits in clients of a loaded module, including qualified member reads and uses through an `open`. The guarantee applies to the uses covered by the rename. A use the rename does not cover keeps the old name and is resolved anew, so it can select another declaration or none.
- **Spelling-specific roles.** The guarantee excludes changes to the `load` directive (MOD-07), the root settings `MinDecimalPlaces` and `MaxDecimalPlaces` (RUN-06), contextual `meta` (SYN-01), and the dot intrinsics `.string`, `.Invoke`, `.Arguments` and `.Algorithm` ([DOT-01](#law-dot-01)). The role depends on the site. For example, `F(meta)` declares an ordinary parameter, whereas `F(meta op)` uses `meta` as a modifier.
- **Parameter order.** Written parameters keep their positions. PAR-05 orders a level's own inferred names by first semantic occurrence, with Grace reordering those names (PAR-06). Lifted names follow in first-callee-reference order and each callee's parameter order. A rename that merges or separates inputs, or changes the binding supplied to a lifted parameter, can change the calculation even though every occurrence stays in place.
- The guarantee concerns the calculation. Diagnostics and editor displays can show the new spelling (items 1 and 7 of § Scope).

**Qualifications**
- Opens are not levels of this walk (RES-02). If the name is left to the opens, an open of the nested level is consulted first (RES-03): `F = {` / `open { public x = 1 }` / `x + {` / `open { public x = 5 }` / `x` / `}` / `}` / `F` gives `6`. This nesting excludes inline `open` targets ([MOD-06](#law-mod-06)) and loaded modules ([MOD-08](#law-mod-08)).
- "Parameter before property" at one level matters only in invalid source, because such a pair is a declaration error (RES-05). See [The owner walk](../design/language-rules/ownership-and-lookup.md#the-owner-walk) for lookup during analysis.
- Which channel a bound parameter occupies, and that it shadows caller bindings on every channel, is PAR-01's law.
- Indentation is not nesting. `Inner = v + 1` / `Outer(v) = Inner` / `Outer(7)` is `8` because `Outer`'s lone bare row reuses its own parameter `v` by name (FWD-02), not through ownership.
- A rename can change the length of the source, which the source-length limits count. Limits are host policy (item 2 of § Scope; RUN-03).

**Examples**

```katlang
v = 99
Outer(v) = {
    Mid = {
        Inner = v + 1
        Inner
    }
    Mid
}
B(0) = 0
B(v) = {
    Inner = v + 1
    Inner
}
F(pi) = { pi + 1 }
count = 7
Outer(7), B(7), F(2), count
```
⇒ `S[8, 8, 3, 7]`

The parameter `v` beats the root `v` through two nested levels, a clause-branch binder owns its name the same way, a parameter named `pi` beats the prelude alias, and the root `count` beats the builtin. `x = 1` / `X = 2` / `F = Rate * 2` / `x + X, F(5)` gives `S[3, 10]`: names are case-sensitive, and the capitalised free name `Rate` is inferred like any other.

Each pair differs only by a rename to a fresh name. The first changes what reaches a collector. The second removes the enclosing supplier for a lifted call.

```katlang
Coll(*vs) = vs
Many(*vs) = Coll
Many(1, 2)
```
⇒ `L[1, 2]`

```katlang
Coll(*items) = items
Many(*vs) = Coll
Many(1, 2)
```
⇒ `L[]`

`Many` still receives both arguments. Its binding `vs` supplies nothing to `Coll`'s `items`, so the bare row reads `Coll`'s zero-argument value (FWD-02). No diagnostic reports the change.

```katlang
F(x) = x * 2
Outer(x) = {
  G(q) = [F][0]
  G(7)
}
Outer(10)
```
⇒ `20`

```katlang
F(x) = x * 2
Outer(amount) = {
  G(q) = [F][0]
  G(7)
}
Outer(10)
```
⇒ `ArityMismatch`

The value-position use of `F` in `G` gets its `x` from `Outer(10)` (PAR-07). The body of `Outer` contains no written reference to its own `x`, so renaming that parameter to `amount` edits no reference. It leaves `G` with no parameter named `x` in scope, and `G`'s closed list cannot gain one (PAR-04). When the formula demands `F`, the run fails with `ArityMismatch` on a zero-argument demand.

<a id="law-res-02"></a>

### RES-02 — `open` is consulted only after the whole owner walk; an opened name never overrides anything owned

- The `open` providers are consulted only when no owning level of RES-01, prelude included, declares the name.
- They are consulted level by level, from the innermost opening algorithm outward, so an inner level's opens come before an outer level's. Each target contributes only its public members.
- An opened name therefore never overrides a parameter of any enclosing owner that binds the name for name resolution (RES-01), a property of any enclosing level, the root's included, or a builtin, a Math alias or a host operation.
- A parameter that automatic parameter forwarding added binds no written name (PAR-07), so it does not stop the search: `Lib = { public v = 99 }` / `Need(v) = v` / `Outer = {` / `open Lib` / `v + Need` / `}` / `Outer(7)` is `106`.

**Qualifications**
- What an open target may be, how its head resolves, and why a provider must need no call are MOD-02 to MOD-04.
- Private members are never provided (RES-04, RES-08).
- Opened members evaluate in their own declaring chain, not the opener's (RES-07).
- A Math alias and an opened canonical Math member are distinct bindings (OP-11).

**Examples**

```katlang
V = 9
Lib = {
    public count = 101
    public trace(x) = 100
    public V = 1000
    public v = 99
    public W = 3
}
A = {
    open Lib
    count([1, 2, 3]) + W
}
Outer(v) = {
    open Lib
    Inner = v + V
    Inner + trace(0)
}
A, Outer(7)
```
⇒ `S[6, 16]`

In `A`, the prelude `count` (3) beats the opened `count`, while `W` comes from the open. In `Outer`, the parameter `v`, the root `V` and the host operation `trace` all beat the opened members of the same names.

<a id="law-res-03"></a>

### RES-03 — At the deciding open level one provider selects; two or more providers are an error, never a fall-through

- Opens are searched innermost level first, and the first level at which any target publicly provides the name decides.
- One provider selects its member, subject to RES-08.
- With two or more providers the name is the error `AmbiguousOpen`. The search does not continue to an outer level, and it never falls back to promotion.
- Written targets of one `open` list that resolve to the same provider count once, and the first occurrence names it. The same provider means the same declaration in the same declaring scope and activation, the callable identity of ALG-07. Spelling and position decide nothing: `open A, A`, `open M, (M)`, `open Sub, Lib.Sub` for one declaration, and `open 'u', 'u'` (one module, MOD-09) are one provider each. Two separately written inline blocks are two providers even when their text is identical, and so is any path headed by one (`open { ... }.S`).
- A transparent reference is its target's provider. A forwarding carrier provides only its own public declarations, and a runtime reference stays a namespace of its own (FWD-03, FWD-04).
- A written name occurrence that reaches a level with two or more providers is the front-end error `AmbiguousOpen` at the occurrence, whether or not evaluation demands it: a never-read property and an unselected `if` branch count alike. A must-selected dot-fallback name counts (DOT-05); a dot member that resolves structurally never does. The overlap itself is valid source: nothing is reported for a name nobody writes. [MOD-10](#law-mod-10) determines when the error is available in a deferred unit.
- Only a lookup the front end cannot decide, a may-selected dot fallback or a host-built tree, raises the run-time `AmbiguousOpen`.
- For a sole provider, exposure counts the selected member's requirements and the walk of every `open` target at every level consulted, including the deciding level ([RES-08](#law-res-08)). An ambiguous lookup contributes nothing. Target order cannot change the verdict.

**Qualifications**
- An owned declaration of the name at any level wins before opens are consulted (RES-02).
- Private members are not providers at all, so `open Pub, Lib`, where `Lib.X` is private, reads `Pub.X`.
- Local-only members are providers regardless of accessibility (RES-08).
- A bare `load` is checked by its own rule (MOD-07). Source cannot declare a member named `load`; in a host-built tree, two providers of one keep the run-time `AmbiguousOpen`, raised only if the name is read.

**Examples**

```katlang
A = { public X = 1 }
B = { public X = 2 }
F = {
    open A, B
    X
}
F
```
⇒ `AmbiguousOpen`

Replacing the row `X` by `5` makes the program valid. Adding a root `open C` with `C = { public X = 3 }` changes nothing, because the inner level decides.

```katlang
open A
A = { public X = 1 }
B = { public X = 2 }
Carrier = { B }
Alias = A
G = {
    open Alias, A, A
    X
}
H = {
    open B
    X
}
I = {
    open Carrier
    X
}
G, H, X, I
```
⇒ `S[1, 2, 1, 1]`

`Alias` and the duplicate `A` are one provider, and the inner `open B` beats the root's `open A`. `Carrier` provides nothing of `B`, so `X` in `I` is the one that the root's `open A` provides.

<a id="law-res-04"></a>

### RES-04 — A name becomes an implicit parameter only when nothing declares it and no open provides it

- **Lookup before promotion.** Complete the owner walk through the prelude ([RES-01](#law-res-01)), then consult `open` providers ([RES-02](#law-res-02)). At an inferring level, promote an eligible bare name exactly when both searches find nothing.
- A name that an open provides is never promoted, even ambiguously (two providers) or as a member inaccessible from the site. A written use of an ambiguous name is then the front-end ambiguity error (RES-03), and reading an inaccessible member the accessibility error (RES-08).
- A private member of an opened target is not provided, so its name is treated for promotion exactly like an undeclared one.
- Only promotion turns a written name into a new parameter. Automatic forwarding adds an input for a callee's dependency only when no parameter binding supplies it. No written name resolves to that input. In [PAR-07](#law-par-07), `Outer` receives a forwarded `v` for `Need`, yet the undeclared `v` in the closed branch still gives `UndeclaredIdentifier`.
- [PAR-03](#law-par-03) assigns ownership of a promoted name. [PAR-04](#law-par-04) and [PAT-04](#law-pat-04) give the error in a closed list or clause body. [PAR-05](#law-par-05) and [PAR-07](#law-par-07) govern inference order and lifting.
- Whether a name is an input can depend on that same answer, through a receiver or open provider whose structure depends on what the body infers. A body with such a name and no well-founded answer is the front-end error `SelfDependentInferredParameters`, one report per body, listing the undecided names in first-occurrence order. A written parameter list closes the question. Recursive signature completion is PAR-08's.

**Qualifications**
- A dot edge's member name is an occurrence under DOT-05's selection rule, which also exempts a parameter-rooted member reference.
- A bare `load` is never promoted. Source cannot declare the name, so it is `UnboundLoadReference` (MOD-07).
- A free name inside a nested block of a closed-list algorithm is promoted in the outermost list-less level below the closed list whose own rows use it (PAR-03), and the closed list never gains it (PAR-04). `F(a) = {` / `H = {` / `public G = y * 2` / `y + a` / `}` / `H.G(4)` / `}` / `F(1)` is `LocalOnlyProperty`, because `H` claims `y` (RES-08). Used in a formula, `F(a) = {` / `Inner = y + a` / `Inner + 0` / `}` / `F(1)` is `ArityMismatch`, the run-time zero-argument demand. Written as the lone bare row, `F(a) = {` / `Inner = y + a` / `Inner` / `}` / `F(1)` is `UnforwardableParameter`, because that row is bare forwarding (FWD-02).
- A promoted root name has no caller, so the root reports `UnresolvedImplicitParams` (PAR-03).

**Examples**

```katlang
F = x + 1
Lib = {
    public x = 10
}
G = {
    open Lib
    x + 1
}
Priv = {
    x = 10
    public Y = 1
}
P = {
    open Priv
    x + 1
}
F(4), G, P(4)
```
⇒ `S[5, 11, 5]`

In `F`, `x` is promoted. In `G`, the public `Lib.x` is provided, so `x` is not promoted. In `P`, the private `Priv.x` is not provided, so `x` is promoted. A closed list forbids promotion: `H(a) = a + y` / `H(1)` is `UndeclaredIdentifier`.

Ambiguity is not promotion. A lookup that only evaluation decides keeps the arity of the unpromoted signature: with `L1 = { public X(v) = v + 101 }`, `L2 = { public X(v) = v + 202 }` and `K = {` / `open L1, L2` / `p.X` / `}`, `X` was not promoted, so `K` takes one argument: calling it with two is an arity error, and calling it with one is the run-time `AmbiguousOpen`.

<a id="law-res-05"></a>

### RES-05 — A property may not share a name with a parameter of its own or of any enclosing owner

- The collision check runs after parameter signatures are completed by automatic parameter forwarding.
- A property whose name equals a parameter of its own owner or of any enclosing owner, at any depth, is the front-end declaration error `ParameterPropertyCollision`, and the program is not evaluated. The parameter may be written, inferred, forwarded (PAR-07: a forwarded parameter counts here although it is never what a written name denotes), collecting, grouped, or a clause-branch binder. Visibility, reference order, and whether the name is used at all do not matter.
- The never-called program root's completed signature is checked only against the root's own properties.
- An alias of either kind has no parameters of its own, so nothing about it can collide: a property of the alias or of a body nested in it may share a name with a parameter of its target. A formula's forwarded parameter still counts.
- Parameter-over-parameter shadowing and property-over-property shadowing (nested scopes) stay legal, and so does a parameter shadowing a farther property.

**Qualifications**
- Independent sibling scopes never collide: `F = {` / `x = 3` / `Inner = x + y` / `Inner` / `}` / `G = {` / `y = 1` / `y + 1` / `}` / `F(4), G` gives `S[7, 2]`.
- A name the root cannot resolve is the root's input, not a collision inside a nested owner: `Lib = { public Q = 1 }` / `Q + 1` is `UnresolvedImplicitParams`.
- An inline open target and a loaded module meet none of the enclosing parameters (MOD-06, MOD-08): `F(x) = {` / `open { public x = 5 }` / `x` / `}` / `F(1)` is `1`.
- Two definitions of one property name in one algorithm are PROP-01's error.
- In a loading branch, check a property against the completed parameters outside the outermost pending branch before selection. This includes parameters inferred from free names and parameters added by forwarding. Report `ParameterPropertyCollision` at the property even if the branch never runs. Inside that boundary, a written parameter, a clause binder or an inferred list no module can change also fixes the collision. A list that may change under a pending import follows [MOD-10](#law-mod-10), even if its owner encloses another loading branch.

**Examples**

```katlang
x = 10
F(x) = x + 1
G(x) = {
    H(x) = x * 2
    H(x + 1)
}
F(2), G(3)
```
⇒ `S[3, 8]`

An inner parameter legally shadows a root property and an outer parameter. By contrast `Outer(v) = {` / `Mid = {` / `v = 5` / `v + 1` / `}` / `Mid` / `}` / `Outer(1)` is `ParameterPropertyCollision`.

`F(x) = x + 1` / `A = {` / `x = 100` / `F` / `}` / `A(5)` is `6`: the call is the target's own, whose parameter `x` the carrier's property never reaches. With the formula row `F + 0`, `A` receives a forwarded `x`, and the same program is the collision.

<a id="law-res-06"></a>

### RES-06 — Builtins are ordinary, shadowable prelude bindings: the resolved identity decides, never the spelling or the argument count

- Builtin callables, `Math`, the Math aliases and host operations are ordinary properties of the prelude, the outermost owning level.
- Resolution selects one declaration independently of argument count. Spelling alone never confers builtin behavior. [NEED-05](#law-need-05) places this decision in the call order.
- A nearer property or parameter named like a builtin shadows it completely, wherever the name is visible, dot fallback included (`7.if`, `[1, 2].sum`). There is never a fallback to the builtin; arity is then CALL-01's rule, and the one-signature inventory is COLL-01.
- A builtin's intrinsic behaviour, for example `if` evaluating only its selected branch, belongs to the builtin's identity. It travels with the builtin when the builtin is passed through a parameter or named through an alias, and it is absent from a user definition of the same name.
- No builtin name is reserved. Besides the lexer keywords (SYN-01), the one name source cannot declare is `load`, the module directive's name (MOD-07, Q-62). Builtin names, `Math`, and words such as `self`, `Author` or `Version` are ordinary declarable identifiers. So is `meta`: the parser recognizes it by spelling only as a contextual parameter modifier, where it directly precedes another pattern item on the same line of a parameter list (`Capture(meta operation)`). `F(meta)` and `meta = 3` keep the ordinary name, and a misplaced modifier is `InvalidMetaParameter` (SYN-13, CR-1).
- Spelling selects behaviour only in these deliberate exceptions:
  - A call written `load(...)` is recognised by spelling as the front-end module directive, whatever a nearer scope binds (MOD-07).
  - Compare the intrinsic spellings under [DOT-01](#law-dot-01). `string(x) = 99` / `3.string` is `'3'`, and `5.Algorithm` is `TypeMismatch`.
  - The engine reads the root's own `MinDecimalPlaces` and `MaxDecimalPlaces` as the source decimal-places settings, each composed with the host setting of the same name by their minimum (RUN-06). This does not change resolution: both names resolve like any other, and a nested or opened one is ordinary and has no display effect.

**Qualifications**
- The `load` call is recognized whatever a nearer scope binds, so source may not declare the name: `F(load) = load(2)` is `ReservedLoadBinding` at the parameter, reported before the directive's own diagnostic. Only the call form is the directive, and a bare `load` is `UnboundLoadReference` (MOD-07).
- An opened member named like a builtin does not shadow it (RES-02).
- The alias `sin` and the canonical `Math.Sin` or opened `Sin` are distinct bindings of one native identity (OP-11).
- Host operations are prelude members in every layer (RUN-05).

**Examples**

```katlang
Apply(f) = f(true, trace(1), trace(2))
Pick(if, x) = if(x)
Neg(x) = -x
Apply(if), Pick(Neg, 4)
```
⇒ `S[1, -4]`

The builtin `if`, forwarded through `f`, stays lazy: `trace(2)` is never evaluated. The parameter named `if` carries `Neg`.

A user declaration `if(x) = x + 1` hides the builtin even when the argument count is wrong ([CALL-01](#law-call-01)). `self = 1` / `Author = 2` / `Math = 3` / `self + Author + Math` gives `6`.

<a id="law-res-07"></a>

### RES-07 — A name inside a declaration denotes what its declaration site sees (lexical scoping), never what the caller or opener sees

- The declaration's own lexical chain fixes what every name inside it denotes. This rule is the single owner of that law for captured parameters, closures (named algorithms and brace blocks), and opened or structurally reached members.
- **Captured parameters and closures.** The free names of a named algorithm or a brace block resolve where it is written, through the owner walk (RES-01): properties of enclosing scopes, parameters of the enclosing activation, and callables.
- A reference to an enclosing owner's parameter is fixed statically to that owner. At run time it reads the binding of the owner activation in which the referencing code was written, entered or wired: a brace block created during that activation, or a nested property of that activation's body. Each activation of the enclosing algorithm gives its own captured parameter values.
- A later invocation never rebinds such a reference to a same-named parameter of whatever callee is active when the code runs. This holds under recursion (code created in one activation keeps reading it inside a deeper one), under forwarding through callees that bind the same name, inside nested callees that shadow the name, and through callbacks.
- **Opened and structurally reached members.** A member reached through `open` or a structural dot path is evaluated in its declaring chain: its own siblings, the enclosing declarations of its declaration site (with their activations), and the prelude. It sees nothing declared by the opener or the caller: the opener's properties, parameters and prelude shadows never capture a provider's free names. Calling an opened member directly therefore means the same as the owner-qualified call, in every algorithm-capable position (DOT-09).
- **Automatic parameter forwarding changes none of this**. A written name never denotes a parameter added by forwarding. In [PAR-07](#law-par-07), `G` still uses `F`'s `y` for `A` even though `H` has its own `y`.
- A callee's body never resolves a name against the caller's environment.

**Qualifications**
- For the separate definition contexts of inline `{ … }` targets and loaded modules see [MOD-06](#law-mod-06) and [MOD-08](#law-mod-08) respectively. `F = {` / `open { public A = q * 2 }` / `q + A(100)` / `}` / `F(5)` gives `205`: `A` infers its own `q` instead of capturing `F`'s. `abs(x) = 100` / `K = {` / `open { public A = abs }` / `A(-3)` / `}` / `K` gives `3`: the target never sees the root's `abs`. A written block (`M = { … }`) keeps its definition site, so a named provider declared inside a parameterized owner sees that owner's parameter.
- A transparent reference reads its target in the target's own context, and a forwarding carrier resolves its target at its own declaring activation (FWD-03).
- Free names of a property that nothing declares are not resolved dynamically either. They become that property's implicit parameters, and elaboration forwards them as explicit arguments (PAR-03, PAR-07; a lone bare row is FWD-02's bare forwarding).
- Only the callee's own names are shadowed: its parameter names shadow inherited bindings of the same name on every channel (PAR-01), and a callable that does not bind a name still sees its lexical owner's binding: `Inc(x) = x + 1` / `Apply(f) = {` / `Inner(x) = f(x)` / `Inner(5)` / `}` / `Apply(Inc)` gives `6`.
- Whether a member that captures an ancestor parameter may be accessed from a site outside that owner's activation is RES-08 (`LocalOnlyProperty`). Caching such members per activation is PROP-08.

**Examples**

```katlang
Rec(p, cb) = {
    H = p * 10
    if(p == 1, Rec(2, H), cb())
}
Run(f, n) = if(n == 0, f(), Run(f, n - 1))
Forward(n) = Run({ n * 100 }, 3)
Shadow(n) = {
    Q = n
    Mid(n) = {
        X = Q + n
        X
    }
    Mid(7)
}
Apply(f, k) = f(1)
Callback(k) = {
    Add(x) = x + k
    Apply(Add, 1000)
}
Rec(1, 0), Forward(7), Shadow(5), Callback(5)
```
⇒ `S[10, 700, 12, 6]`

Recursion: `H` keeps reading `p = 1` inside the activation `p = 2`. Forwarding: the block reads `n = 7`, never `Run`'s `n = 0`. Shadowing: `Q` reads the outer `n = 5` inside `Mid`, which binds `n = 7`. Callback: `Add` never sees the callee's `k = 1000`.

```katlang
A = 10
Vec = {
    public Test(x) = A + x + sum((1, 2))
}
Scope = {
    open Vec
    A = 100
    sum(v) = 999
    Test(5), Vec.Test(5)
}
Scope
```
⇒ `S[18, 18]`

`Test` reads the root `A` and the prelude `sum`, never the opener's `A` or `sum`.

<a id="law-res-08"></a>

### RES-08 — Visibility selects first. Accessibility checks can give `LocalOnlyProperty` statically or at runtime (K1-08)

- **Selection.** Structural dot access `R.M` selects any declared member, private or public. An `open` provides only public members, and each written dotted step of its target requires a public member. This is the only effect of `public`.
  - Resolve selection and ambiguity independently of exposure, before checking access. An inaccessible selection gives `LocalOnlyProperty`. Even at an intermediate step, the error ends lookup. There is no retry with another candidate, outer declaration, promotion or extension fallback.
- **Static exposure.** A member is local-only if it requires a parameter or clause binder of an enclosing owner. Otherwise it is exported. Count dependencies even in unevaluated code. The classification is independent of readers and declaration order.
  - [MOD-10](#law-mod-10) classifies a family once with its on-demand modules treated as empty. Materialization checks separately for newly required enclosing bindings. It does not revise the family's exposure.
  - A member merely declared has its own classification and adds nothing to its container. A nearer declaration can shadow an input and keep a member self-contained. Transitive requirements keep their original owners through shadowing.
- **What a declaration is charged for.**
  - Count what its own output rows and alias target read, including captures and blocks written in those rows. Each selected declaration contributes its own requirements.
  - At each level its value enters, count the walk of every dotted `open` target written there that starts from a name, even if no lookup reaches it (Q-59). This extra charge excludes a lone name and a block head.
  - For a name provided by an `open`, count the provided member and the walk of every target at every consulted level, including the deciding level. An ambiguous lookup contributes nothing. A name found by the owner walk or in the prelude consults no opens. The separate charge for the level's own dotted targets still applies.
  - For a dot path that selects a member, count the members its steps select and the target walks of the transparent references it crosses. Navigation alone adds nothing for a head found by the owner walk or written as a block. A head provided by an `open` counts as a selected member.
  - When a dot edge misses or may miss at runtime, count the receiver's requirements. Count the lexical fallback's requirements only if the edge can select an extension under [DOT-01](#law-dot-01). A miss handled by an intrinsic cannot select that fallback, even if the intrinsic fails. A branch-only member stops navigation. Neither that step nor a later step whose receiver is already known to have failed can select a lexical fallback. Determine this failure from structural selection, before checking access. Calls count their callee and written arguments. Following the runtime value adds no further static requirement.
  - If a required owner lies outside the check site's static ancestry, the check can never pass. Charge the error to the path. That check contributes no requirement to the surrounding declaration or to any reader, even one inside the owner. This holds however the reader reaches the declaration, including when a fallback needs its value.
- **Access.** Check each uniquely selected member once. An exported member is accessible everywhere. A local-only member requires the declaration and matching activation of **every** required owner on the site's lexical chain. A same-named binding elsewhere cannot satisfy it.
  - **Matching activation.** Start with the selected member's container. Keep its own activation if it has one. Otherwise use the nearest matching declaration on the reading site's lexical chain if it agrees with every activation the container already carries. In either case keep the entire chain above that level.
  - If the container has no such match, keep it and walk outward through its parents. At an activated, anonymous or host level, stop and keep that level and everything above it. An activation's own context never changes, so a static owner above an activated level stays static even when the reader is inside a new call of that owner. For an identified static parent, take a compatible activation of that same declaration on the site's chain, with its enclosing levels, if one exists. Otherwise keep the parent static and continue outward.
  - Every required owner must be active on the resulting chain, and the same activation must also occur on the site's chain. The member reads its captured inputs from the resulting chain.
  - Check a path or an opened name where it is written. A path in a member's body is checked in that body's scope, never at the reader. Check an `open` target at the level writing the `open`, including every step through a transparent reference.
  - Judge an alias row at its declaration, even if it is unused. Reading through the alias as a value follows that row in the same scope. An `open` through the alias must pass independently at the opening site. Neither check can rescue the other.
- **Refusal before execution.** For a statically known receiver, report an impossible read as `LocalOnlyProperty` at the offending step before evaluation. This includes declarations reached directly, through transparent references or through a name an `open` provides.
  - Check every written site, including unused properties, untaken branches, alias rows, callees, arguments, deconstruction sources, loop steps, `.Algorithm` member steps, `open` targets and bare opened names.
  - A clause family exposes no branch members. A step naming a member declared only in branches stops the path with the same refusal, even through an opened head. In an `open` target that step instead gives `UnresolvedOpenTarget` ([MOD-03](#law-mod-03)).
  - For deferred source in C#, [MOD-10](#law-mod-10) determines which verdicts are due before selection and which must wait.
- **Runtime checks.** The evaluator checks access when the read runs for runtime receivers (parameters, call results and returned `.Algorithm` values) and host trees evaluated without the front end. The evaluator also handles structural misses and any lexical fallback. Inaccessible members and branch-only steps both stop navigation.

**Qualifications**
- A self-contained sibling stays exported. A capturing member can still be provided to the opener's own body inside its owner. A transparent reference gives no wider access than its target.
- **Values carry no requirements.** Following a call result or a returned callable adds no requirement or refusal of its own. Runtime routes through a parameter, computed head, `.Algorithm` link or runtime reference row contribute nothing further (Lean `collectExpr`, `Sel.runtime`). Ordinary lexical capture still counts. Revisit propagation only if a realistic worksheet demonstrates a need.
- **Exported calculations** use the same access check. They start with a fresh binding context and inherit no need cell or value from the reader. Following a value reads inputs through its own chain. A returned callable retains its captured activation. Even if classification misses a dependency, reading a captured parameter, calling through it or passing it as an argument uses its lexical owner's activation. Without it the operation gives `UnknownName`, even with a same-named caller binding.
- **Cache scope.** Each actual call has its own inner bindings regardless of exposure. Exposure determines access and which context the cache key names. Only exported properties can use the separate run-scoped entry when no call owns the declaring chain. A loaded module's root carrier has a run-scoped binding cell. For an inline carrier the place it is written in decides ([FWD-04](#law-fwd-04)). A retained property entry or runtime-alias binding cell is reused by key without rechecking the reader ([PROP-08](#law-prop-08)).
- **Lean judgment.** For elaborated source, `deriveExposure` computes the least requirements by name and owner depth, including each level's eager charge for its own dotted `open` targets. It ignores supplied exposure metadata. An incomplete derivation supplies no verdict ([FORMAL-02](#law-formal-02)). Lean also models access. C# must publish the same classification. Both evaluators enforce the metadata they receive. Host-built trees use the host's metadata.

*Evidence for Q-59.* [Ledger § E-18.12](../design/formal-correspondence-ledger.md#e-1812-the-static-exposure-model-f1) describes the declaration-by-declaration comparison of exposure classifications.

**Examples**

```katlang
M = {
    Hidden = 5
    public Shown = Hidden + 1
}
Outer(n) = {
    Inner = {
        public X = n
    }
    Inner.X
}
M.Hidden, M.Shown, Outer(4)
```
⇒ `S[5, 6, 4]`

The private member is structurally reachable, and a captured member is accessible inside its owner's activation. A same-named parameter of another function cannot grant access. `Loan(rate) = {` / `public MonthlyRate = rate / 12` / `MonthlyRate` / `}` / `G(rate) = Loan.MonthlyRate` / `G(12)` is `LocalOnlyProperty`.

```katlang
Outer(p) = {
    public A = { public X = p }
    A.X
}
B = { public X = 2 }
F = {
    open Outer.A, B
    X
}
F
```
⇒ `AmbiguousOpen`

Both providers count despite the capture, so the result is neither `2` nor `LocalOnlyProperty`. With `Outer.A` as the sole provider, access fails with `LocalOnlyProperty` and `X` is never promoted.

```katlang
F(y) = {
    B = { public Q = 1
        y + 0 }
    A = B.Q + 0
    A
}
F(5), F.A
```
⇒ `S[1, 1]`

`B.Q` selects `Q` without reading `B`'s output. In contrast, with `Lib = { public Sub = { public Q = 1 ⏎ y } ⏎ 0 }` and `A = Lib.Sub.Q + 0`, the path selects `Sub` too. Its requirement for `y` makes `F.A` a `LocalOnlyProperty` refusal before evaluation.

```katlang
F(string) = {
    public V = 1.string
    0
}
F.V
```
⇒ `'1'`

The miss runs the intrinsic, so `V` does not require the parameter `string`. With `F(ext)` and `1.ext`, the edge calls `ext(1)`, so `V` requires `ext` and `F.V` gives `LocalOnlyProperty` before evaluation.

```katlang
F(y) = {
    A = { open L
        1 }
    Lib = { public Sub = { public Q = 1
            y }
        0 }
    L = Lib.Sub
    A
}
F.A
```
⇒ `1`

No name in `A` consults `open L`. Replacing it with `open Lib.Sub` charges `A` for `Sub` even here, so `F.A` gives `LocalOnlyProperty` before evaluation.

```katlang
F(b, y) = {
    p = { Q = y
        1 }
    b.Q
}
F(F.p, 5), F(F.p, 9)
```
⇒ `S[5, 9]`

Merely declaring `Q` leaves `p` exported. Each call reads `F.p` with a static parent `F` that can take the activation of the reading call.

```katlang
F(b, y) = {
    p(k) = {
        c = { Q = y
            1 }
        F(c, 5)
    }
    b.Q
}
F.p(0)
```
⇒ `LocalOnlyProperty`

This time the call of `F` is active at the read. But `c` already has an active parent `p` from `F.p(0)`. That activation fixes the static `F` above it, so `Q` lacks an active owner on its container's chain and the read fails at runtime.

- **Private members.** An `open` of `M` cannot provide `Hidden`. For the same reason, `P` in [RES-04](#law-res-04) infers the otherwise unbound `x`.
- **Unevaluated capture.** In `Outer(p) = { public B = if(false, p, 5) ⏎ B }`, `B` requires `p`. Reading `Outer.B` outside gives `LocalOnlyProperty`.
- **Untaken path.** With `F(y) = { A = y + 1 ⏎ A }` and `Box = { public R = if(false, F.A, 0) }`, `R` requires nothing. Even if `F` declares `public H(k) = Box.R + k` and returns `H(1)`, `H` requires nothing. Programs reading `Box.R` or calling `F.H(1)` fail before execution at `F.A`. So does `G(x) = { Box = { public R = if(x > 100, F.A, x) } ⏎ Box.R }` for every `x`.
- **Branch-only step.** With `F(0) = 0` / `F(n) = { public Box = { public K = n` / `0 }` / `Box.K }`, `if(false, F.Box.K, 3)` is refused at `F.Box`, while `F(2)` is `2`.
- **Alias row and opening site.** `G(x) = {` / `public F = { public Q = 1` / `x }` / `B = { open A` / `Q }` / `B` / `}` with `A = G.F` is refused at `G.F` in `A`'s row, although `open A`, walked inside `G`, passes its own check there.
- **Transparent reference.** With `B = Outer.A`, `B.X` gives the same refusal as `Outer.A.X`.
- **Unread loading clause.** With `G(x) = { public F(z) = z + x` / `0 }`, `H(0) = 42` / `H(n) = { open '…'` / `G.F(n) }` / `H(0)` is refused at `G.F(n)`, and no module is fetched (MOD-10).
- **Readers and order.** With `F(x) = {` / `public G = x + 1` / `public W = F.G` / `public X = [W, 7][1]` / `X` / `}`, `W` reads `F.G` inside `F`, where the check can pass, so `W` and `X` are local-only and `F.X` is `LocalOnlyProperty` naming `X`. Adding a root declaration `R = F.W`, which reads `W` where no activation of `F` exists, leaves both classifications unchanged.
- **Returned callable.** With `Cap(meta r) = r`, `F(y) = {` / `G(k) = if(k == 0, y, P)` / `P = B(0) + 0` / `Cap(G(0))` / `}` and `B = F(1).Algorithm`, `P` selects only the root alias `B` and is exported. Structural access `F.P` and the call `B(1)` both give `1` (`exported-property-reads-through-callable-of-its-own-call`).

**Related laws**

[DOT-02](#law-dot-02) covers navigation and fallback. [Open, exposure, and accessibility](../design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility-k1-08) gives diagnostic sites, including reads inside modules.

<a id="law-res-09"></a>

### RES-09 — One resolution for every layer, position and execution path

- Every layer answers "what does this occurrence denote?" by the same six ordered rules: the owner walk (RES-01), opens after the whole walk (RES-02, RES-03), eligibility for promotion ([RES-04](#law-res-04)), structural-first dot edges (DOT-01, DOT-02), static `open` (MOD-02 to MOD-04), and identity over spelling (RES-06).
- The front end, editor and evaluator select the same declaration for each occurrence. Exposure follows static selections and their access checks. An ambiguous lookup contributes nothing (RES-03). A level's own dotted `open` targets headed by names also count when unused ([RES-08](#law-res-08)). See [The resolution model in one place](../design/language-rules/ownership-and-lookup.md#the-resolution-model-in-one-place) and [Scope visibility and module provenance](../design/language-rules/editor-semantics.md#scope-visibility-and-module-provenance).
- The VALUE and CALLABLE views of one occurrence are one decision projected onto two channels, and the consumer never changes the decision. The program the front end elaborates is therefore the program the evaluator runs.
- Module-loading configuration does not change the decision. Module elaboration replaces only `load` directives (MOD-07). For load-free source, with the same host-operation configuration, supported parses and runs select the same declarations with or without a downloader. In load-bearing source, written owner boundaries remain intact, and successfully imported declarations can legitimately change surrounding resolution and inference. The comparison assumes the same completed module environment.

**Qualifications**
- Coherence covers callable identity as well as selection. An argumentless structural dot path carries its member's own callable in every position (DOT-09), so a member passed as `Box.G` and the same member passed bare under `open Box` are one callable ([MOD-06](#law-mod-06)). A transparent reference is its target's identity, while a forwarding carrier is a structure of its own (FWD-03).
- Lean parity checks evaluation of the C#-elaborated tree, so it cannot detect a front-end elaboration error (FORMAL-02).

**Examples**

```katlang
v = 99
Lib = {
    public count(x) = 100
}
F(v) = {
    open Lib
    Inner = v(1) + count([1, 2, 3])
    Inner
}
F({a + 1})
```
⇒ `5`

In call position `v` selects the enclosing parameter, exactly as it would in value position, and `count` selects the prelude builtin over the opened `count(x)`.

<a id="law-res-10"></a>

### RES-10 — Declaration order within a scope is not observable

- Name resolution within an algorithm uses the complete set of its declarations, never their textual order. A property may be referenced anywhere in its owning scope and in nested scopes, by rows and properties written above or below its definition.
- Permuting sibling definitions, or interleaving them with output rows, must change neither which declaration a name selects, nor the inferred signatures, nor results.
- This holds on sibling dependency cycles too. Signatures are selected jointly before any body is rewritten, no read observes a provisional signature, and a lifting cycle is completed simultaneously, or refused, in every order (PAR-08).
- The only ordered declarations are the branches of one clause family, which are tried first to last (PAT-02), and the `open` declaration, which must precede every property, a clause definition included, and every output row (MOD-01).

**Qualifications**
- Order can reach only the presentation of diagnostics: their order, and the order in which a report names a refused group, follow traversal. The refused bodies and the error kinds do not change, with one exception. When a required deferred unit fails with several errors, its single `EvalFailure` takes the kind of the first one reported ([MOD-11](#law-mod-11)), and that order can follow declaration order. Diagnostic order itself stays presentation, with no general guarantee (RUN-04).
- A deconstruction's right-hand side is a row of its body (VAR-06). Moving it among that body's rows moves its first occurrences, and so can reorder the body's inferred parameters (PAR-05): `F = {` / `a, b = G` / `p + a` / `}` / `F((1, 2), 10)` gives `11`, and with the two rows swapped the same call is `ArityMismatch`.
- Output rows are not declarations: their written order is the order of the program's output (VAL-07).
- The order of implicit parameters follows first occurrence and written reference order within a body, not declaration order across siblings (PAR-05, PAR-08).
- Runtime lookup is order-free: a level's properties are searched as a set.

**Examples**

```katlang
C = B + z
A = {
    H = B + 0
    P + 1
}
B = y + A
P = p * 10
C(1, 2, 3)
```
⇒ `34`

Every ordering of these four definitions gives `34`: `C` is `C(z, y, p)`, and the helper `H` reads `B`'s selected signature.

`A = B * 10 + x` / `B = y` / `A(1, 2)` gives `21`, and so does `B = y` / `A = B * 10 + x` / `A(1, 2)`. `A = 3` / `A + B` / `B = 2` gives `5`, and so does `B = 2` / `A + B` / `A = 3`.

Clause branches are ordered: `F(0) = 2` / `F(x) = 1` / `F(0)` gives `2`, while `F(x) = 1` / `F(0) = 2` / `F(0)` gives `1`. This is first-matching-branch selection within one family (PAT-02), not a sibling-order effect.

## MOD — The `open` declaration, `load`, and modules

`open` is a static declaration that makes the public members of a named or inline algorithm available under their own names inside the opening body. `load('url')` and `open 'url'` replace a directive with a separately parsed **module**. [MOD-08](#law-mod-08) governs its scope and [MOD-09](#law-mod-09) its identity by canonical URL. Neither creates a runtime value or an activation, and the evaluator never evaluates an unresolved `load`. A **provider** is the algorithm an open target finally resolves to, and a **deferred unit** is a load-bearing clause branch (MOD-10). RES owns how provided names compete with owned declarations, the prelude and each other, and member accessibility; DOT owns structural dot access; PROP owns cache identity; RUN owns the evaluation gate and entry-point restrictions.

<a id="law-mod-01"></a>

### MOD-01 — An algorithm has at most one `open` declaration, written before its properties and output rows, with one comma-separated target list

*C#-only by design.*

- `open` is a declaration. It is never an output row or an expression.
- Each algorithm body (the root or a `{ … }` block) may contain at most one `open` declaration. Each nested block has its own single open list.
- It comes before every property definition, a clause definition included, and every output row of that body.
- It takes one comma-separated target list, and the first target starts on the `open` line. A comma, or a leading `.`, continues the list onto the next line. A plain newline ends the list. `;` and juxtaposition never separate targets. Either of them, a missing first target, or a missing target after a comma is `InvalidOpenTargetList`.
- These are front-end errors, and the program is not evaluated: a second `open` in the same body, an `open` after a property, a clause definition or an output row, an `open` between two clauses of one family, `public open`, and `open` inside parentheses.

**Qualifications**
- Declarations are allowed only in brace scopes (SYN).

**Examples**

```katlang
open Math
Math.Pi
```
⇒ `3.141592653589793238462643383279503`

The newline ended the list, so `Math.Pi` is one output row. `P(a) = a` / `open Math` / `Pi` is `InvalidOpenDeclaration`, exactly like `A = 1` / `open Math` / `Pi`.

<a id="law-mod-02"></a>

### MOD-02 — An open target names an algorithm, never a value: a name, an argumentless dotted path, a brace block, or a module

- Redundant parentheses are erased first (SYN): `open (M)` and `open ((M))` mean `open M`.
- After that, each target is exactly one of these forms:
  - a bare name;
  - an argumentless dotted path `A.B.C` whose head is a name, a `{ … }` block, or a module;
  - a `{ … }` block;
  - a direct `load('url')` directive;
  - a string literal `'url'`, which is sugar for `load('url')` (MOD-07).
- Every other shape, as the whole target or as the head of a dotted path, is `BadOpenForm`: a multi-slot group (a capture), a spread `A*`, a call `F(1)`, an argument-bearing dot edge `M.N()`, a literal, a list, an operator expression, and a Grace-marked target. The head alone disqualifies the path ([The `open` declaration](../design/language-rules/syntax.md#the-open-declaration)). For example, `open 5.N`, `open F(1).N`, `open (A, B).N`, `open [A].N` and `open ('url').N` fail like `open 5`, `open F(1)`, `open (A, B)`, `open [A]` and `open ('url')`.
- A double-quoted target is the lexical error `UnsupportedDoubleQuotedString`: its recovery text is never an open target and starts no download (SYN-15).
- Only a string written directly in the target list is load sugar, and it takes no continuation: `open 'url'.S` and `open 'url'*` are `InvalidOpenTargetList` (MOD-01). The dotted form is `open load('url').S`. A property whose value is a string is an ordinary algorithm with no members, not an alias.

**Qualifications**
- A `{ … }` block or a `load` module may head a dotted path. Its steps follow MOD-03.
- A target's validity never depends on how many public members its provider declares. A target that resolves (MOD-03) to an eligible provider (MOD-04) with no public members, because it declares no member or only private ones, is valid, contributes no names (MOD-05) and gets no diagnostic for its empty public interface (Q-58). A module may therefore gain its first public declaration or lose its last one and stay a valid target. A target that does not resolve is still `UnresolvedOpenTarget`.

**Examples**

```katlang
open (M).S
M = { public S = { public X = 7 } }
X
```
⇒ `7`

`open { public S = { public Q = 3 } }.S` / `Q` is `3`. `open Lib` / `Lib = 'https://mods.test/lib.kat'` / `1` is `1`: the string property provides nothing. `open (M, N)` / `M = 1` / `N = 2` / `1` is `BadOpenForm`. `open Settings` / `Settings = { Secret = 'private' ⏎ 1 / 0 }` / `'ready'` is `'ready'`: `Settings` resolves, its one member is private, and the open never evaluates the failing row (MOD-04).

<a id="law-mod-03"></a>

### MOD-03 — Open targets resolve statically: the head through the owner walk and the direct chain, dotted steps through public members, and every written target must resolve

- `open` never opens a runtime value. The errors below are front-end errors.
- **Head.** The target's head name is an ordinary occurrence, classified by the owner walk (RES-01).
  - If the nearest owner binds it as a parameter of any kind (written, inferred, collecting, branch binder, or captured), the target is `OpenTargetIsParameter`, and resolution never looks farther outward. A parameter that automatic forwarding added is never what a written name denotes, so it never owns the head.
  - Otherwise the head resolves through the direct lexical chain of the opening algorithm: its own and enclosing declarations (any visibility, including declarations written later) and the prelude. It never resolves through another `open`.
- **Dotted steps.** Each written step selects a public member declared by the receiver, whatever the head: a name, a `{ … }` block, or a loaded module. A private, missing, or branch-only step is an error. A static transparent reference (FWD-03) is navigated as its target; a structural forwarding carrier and a runtime reference are navigated by their own declarations.
- **References are stratified.** A transparent reference that a target reaches resolves through direct chains and member steps only, never through an `open` and never by evaluating anything. Its head follows the direct lexical chain of its own declaration, and its own member path selects declared members, each checked for accessibility from the site. A reference whose target only an `open` provides is `UnresolvedOpenTarget`, so a self-dependent open is an error, never a runtime fixed point.
- **Completeness.** Every written target must resolve, whether or not any lookup ever consults it (`UnresolvedOpenTarget`). The requirement concerns the target, not its provider's public interface: a provider that declares no public member resolves like any other (MOD-02).

**Qualifications**
- The never-called root's phantom (unresolved) names are not parameters for this decision, although they take part in ordinary name resolution (RES-01). A head naming one resolves through the direct lexical chain like any other head, and is `UnresolvedOpenTarget` if nothing declares it: `x + 1` / `F = { open x ⏎ 2 }` / `F` is `UnresolvedOpenTarget`. The collision exemption of RES-05 is the analogous rule, not this one.
- A parameterized intermediate of a dotted path is navigated by identity (MOD-04).
- Opening a reference differs from opening its target path (audit finding C-2). With `open A` / `Lib = { Sub = { public Q = 1 } }` / `A = Lib.Sub`, the reference's own path follows declared members, so `Q` is provided. A written `open Lib.Sub` requires public steps and gives `UnresolvedOpenTarget`. See [Whole-algorithm transport](../design/language-rules/ownership-and-lookup.md#whole-algorithm-transport-transparent-references-and-forwarding-carriers-m4-alias-unify-1-october-2026), [OpenReferenceProviderAdmissionTests](../../dotnet/tests/KatLang.Tests/OpenReferenceProviderAdmissionTests.cs) and the [member and open-path cases](../../conformance/features/member-and-open-paths.json).
- Whether a local-only step is accessible is a check made per site, not a static-validity question of the target (RES-08): a step whose check can never pass where the `open` is written is a read that can never pass, refused before the program runs; every other step is checked when a lookup consults the level.
- Lean evaluates the same failures lazily, when a lookup consults the level. The static `UnresolvedOpenTarget` rule exists only in the C# front end.

**Examples**

```katlang
Outer = {
  open Lib
  X + 1
}
Lib = { public X = 41 }
Outer
```
⇒ `42`

The head is private and declared later. `open Lib.Sub` / `Lib = { Sub = { public Q = 1 } }` / `Q` is `UnresolvedOpenTarget`, while `Lib = { Sub = { public Q = 1 } }` / `Lib.Sub.Q` is `1`.

- `Lib = { public X = 1 }` / `F(Lib) = { open Lib ⏎ X }` / `F(2)` is `OpenTargetIsParameter`: the root `Lib` is never reached.
- `G(Lib) = Lib + 1` / `Lib = { public X = 5 }` / `F = { open Lib ⏎ G + X }` / `F(10)` is `16`: `F`'s `Lib` is a forwarded parameter, so the head is the root `Lib`.
- `A = { open Nope ⏎ 5 }` / `A` is `UnresolvedOpenTarget`, although nothing reads through it.
- `open Base, A` / `Base = { public Found = { public X = 1 } }` / `A = Found` / `1` is `UnresolvedOpenTarget`: only an open provides `A`'s target.

<a id="law-mod-04"></a>

### MOD-04 — An open provider must need no call, and opening it neither activates nor evaluates it

- **Eligibility.** The provider is judged after signature completion. It must have an empty effective parameter list, in which every top-level parameter pattern is one input, whatever it binds. Written, inferred and lifted parameters all count. So does a collecting parameter, although it accepts zero arguments, and so does a structural pattern that binds no name. It must be neither a clause family nor a prelude builtin, whether the builtin is written bare or as the head of a dotted path. Otherwise the target is `IllegalInOpen`.
- **Aliases.** A static transparent reference is judged by its target's rule, because the provider is its target. A structural forwarding carrier and a runtime reference are namespaces of their own declarations, so they are eligible whatever their target. When [FWD-03](#law-fwd-03)'s cycle test leaves an ordinary property, apply the ordinary provider rule.
- **Intermediates.** A parameterized or inferred-parameter intermediate of a dotted path is navigated by identity and is allowed.
- **No activation.** Opening evaluates nothing. `open` never demands a provider's output rows, and it never resolves a carrier's forwarding target. Members are evaluated only when a provided name is read.

**Qualifications**
- Eligibility is stricter than the zero-argument demand, because it concerns the declaration's inputs (Q-58). An ordinary invocation can bind a collecting parameter to an empty supply (CALL-05). Opening makes no invocation. With `Only(*xs) = { public X = 1 ⏎ xs }`, `Only()` gives `[]` and `Only.X` gives `1`. Prefixing the program with `open Only` gives `IllegalInOpen` at `Only` because its effective parameter list contains `xs`.
- A lone `F([])` or `F(())` has one written input that binds no name (PAT-01), and that input counts. `open F` / `F([]) = { public X = 7 ⏎ 0 }` / `X` is `IllegalInOpen`, as it is with `F(())`. With `F()`, which declares no input, the program is `7`. [Open provider eligibility](../design/language-rules/ownership-and-lookup.md#open-exposure-and-accessibility-k1-08) covers the check and its report. [LocalMemberAccessTests](../../dotnet/tests/KatLang.Tests/LocalMemberAccessTests.cs) · [open-and-member-access](../../conformance/features/open-and-member-access.json) · [Lean guards](../../lean/CoreTests/NameOwnership.lean)
- A member of an eligible provider that captures an enclosing parameter is still selected. Its accessibility is then checked per site (RES-08).

**Examples**

```katlang
open Lib
Lib = {
  public X = 1
  trace(9)
}
X, X
```
⇒ `S[1, 1]`

`trace` is never called. With `Lib` as a third row the result is `S[1, 1, 9]`, with one call.

- `open F` / `F(p) = { public X = 1 ⏎ p }` / `X` is `IllegalInOpen`, and so is the inferred-parameter `open Lib` / `Lib = { public X = 1 ⏎ p + 1 }` / `X`. `open F()` is `BadOpenForm` whatever `F` declares: a call is no open target (MOD-02).
- `open F.S` / `F(p) = { public S = { public Q = 7 } ⏎ p }` / `Q` is `7`.
- `open A` / `Lib = { public X = 7 }` / `A = Lib` / `X` is `7`. `open A` / `F(x) = x` / `A = F` / `1` is `IllegalInOpen`, exactly as `open F` is.
- `open A` / `F(x) = x` / `A = { public X = 1 ⏎ F }` / `X` is `1`: the carrier opens its own declaration.
- `Outer(n) = { Lib = { public X = 10 ⏎ n } ⏎ P = { open Lib ⏎ X } ⏎ P, Lib, Lib.X }` / `Outer(1)` is `S[10, 1, 10]`: a runtime target leaves `Lib` a namespace of its own declarations.
- `open A` / `A = B` / `B = { public X = 1 ⏎ A }` / `X` is `UnresolvedImplicitParams`: neither body is an alias, so `A` has no member `X`.

<a id="law-mod-05"></a>

### MOD-05 — `open` provides exactly the provider's own public members, and only to the opening body and its nested scopes

- A resolved provider contributes exactly the public members that it declares itself. It never contributes its private members, names it obtains through its own `open` (no transitive re-export), or its output rows.
- A static transparent reference opens its target's public namespace under the target's provider identity. A structural forwarding carrier contributes only its own public declarations, never its forwarding target's: `{ Lib }` exposes nothing of `Lib`. A runtime reference contributes only its own declarations, so nothing is opened dynamically.
- Provided names are visible in the opening algorithm's body and in bodies nested inside it. They are invisible to the enclosing algorithm, to sibling algorithms, and to sibling branches of a clause family.
- How provided names compete is RES: they are consulted only after the whole owner walk, level by level; two different providers are ambiguous; targets count once per provider identity.
- Structural dot access still reaches private members (DOT, RES).

**Qualifications**
- A provided name never beats an owned name: `open Lib` / `Lib = { public X = 5 }` / `X = 1` / `X` is `1` (RES-02).
- An inline open in one clause branch is invisible to sibling branches, also when an enclosing `open` provides the same name: the sibling reads the enclosing provider.
- Selection is by visibility only. A public member that captures an enclosing parameter is still provided, and is then refused outside its owner (RES-08).
- A provider with no public members provides nothing, and the open is not diagnosed for it: a string-valued property opened by name, or an algorithm whose members are all private (MOD-02).

**Examples**

```katlang
open Lib
Lib = {
  public Area = 4
  Helper = Area / 2
}
Area, Lib.Helper
```
⇒ `S[4, 2]`

The same program with the row `Helper` is `UnresolvedImplicitParams`.

- `open Lib` / `Lib = { open Base ⏎ public X = Y + 1 }` / `Base = { public Y = 2 }` / `X` is `3`, and with the row `Y` it is `UnresolvedImplicitParams`: `open` is not transitive.
- `open { public V = 5 }` / `F(0) = { open { public V = 7 } ⏎ V }` / `F(1) = V` / `F(n) = 2` / `F(0), F(1), F(2)` is `S[7, 5, 2]`: the sibling branch reads the enclosing provider.
- `Lib = { public K = 7 ⏎ 0 }` / `C = { public Own = 5 ⏎ Lib }` / `P = { open C ⏎ K + Own }` / `P(1)` is `6`: `K` stays `P`'s own input.

<a id="law-mod-06"></a>

### MOD-06 — Definition sites of named providers and the separate scope of inline `open` targets

- **Named providers** keep their definition site ([RES-07](#law-res-07)). For a property holding a loaded module use [MOD-08](#law-mod-08).
- **Inline targets.** An inline `open { … }` target has no declaration site of its own. Elaborate and evaluate it as a separate region under the prelude.
  - It sees its own declarations and opens, the builtins and the run's host operations.
  - It sees none of the opener's properties, parameters, branch binders or opened names.
  - Its members infer their own free names under [RES-04](#law-res-04) and [PAR-03](#law-par-03).
- **Validation.** For both inline targets and loaded modules ([MOD-08](#law-mod-08)), rooting affects visibility alone. Every ordinary front-end rule applies there exactly as in any other body, in every phase (eager, or in a selected deferred unit, MOD-10): name resolution, bare forwarding (FWD-02), formula lifting and the rules for inferred signatures, and every validator. A declaration that is invalid as a property body is invalid as an open-target member; nothing about an open target exempts a declaration from validation.

**Qualifications**
- A named provider declared inside the opener, or inside an enclosing parameterized owner, does see that owner's declarations and parameters, because that is its definition site: `Outer(n) = { open Inner ⏎ Inner = { public X = n } ⏎ X + 0 }` / `Outer(5)` is `5`. Accessibility is then checked per RES-08.
- By RES-07(b), a directly called opened member means the same as the owner-qualified call in every position, because an argumentless structural path is its member's own callable (DOT-09): `Box = { public G(x) = x * 10 }` / `map([1, 2], Box.G)` and `open Box` / `Box = { public G(x) = x * 10 }` / `map([1, 2], G)` are both `L[10, 20]`.

**Examples**

```katlang
X = 5
Named = { public Y = X + 1 }
A = {
  open Named
  Y
}
B = {
  open { public S = sum((1, 2)) }
  sum(v) = 999
  S
}
A, B
```
⇒ `S[6, 3]`

In `A`, `Y` reads `X = 5` where `Named` was declared. In `B`, the inline target starts a separate region under the prelude. Its `S` uses the prelude `sum`, so the opener's `sum(v) = 999` has no effect.

- Moving `Y` into an inline target puts the root's `X` out of reach. In `X = 5` / `A = { open { public Y = X + 1 } ⏎ Y }` / `A`, `Y` infers its own parameter `X`. The bare demand supplies no argument and gives `ArityMismatch` ([CALL-05](#law-call-05)).
- A matching parameter name can still supply an argument. `F(p) = { open { public Y = p } ⏎ Y }` / `F(3)` gives `3` because `Y` owns its `p` and the closed body of `F` [forwards its argument by name](#law-fwd-02). Renaming only the outer parameter breaks that match. `F(q) = { open { public Y = p } ⏎ Y }` / `F(3)` gives `UnforwardableParameter`.
- `open { N(y) = y ⏎ public P(x) = N ⏎ public X = 1 }` / `X` is `UnforwardableParameter`, as for the same block written `M = { … }`.

<a id="law-mod-07"></a>

### MOD-07 — `load('url')` splices a separately parsed module and leaves other syntax intact. `open 'url'` means `open load('url')`

*C#-only by design.*

- A call written `load(<one string literal>)` is a front-end directive, not a function.
- **Source-unit admission.** Static import elaboration belongs to the required admitted compilation unit; it acquires declarations without evaluating their outputs. Configurable source limits are host policy, not KatLang syntax validity (RUN-03).
- **Recognition.** It is recognized by its call shape and spelling, after redundant-group erasure. It is the one spelling-recognized callable form, and no declaration intercepts it (RES-06), which is why source may not declare the name. Only the written call is special: a dot edge `M.load(…)`, a call through another spelling, and a callee that merely resolves to something named `load` are ordinary.
- **The reserved name (Q-62).** A source declaration that introduces a binding named exactly `load` is the front-end error `ReservedLoadBinding`, whether or not anything uses the declaration.
  - Every binding position is covered: an ordinary property or alias, an algorithm or clause name (each clause head of a family), a public, private or nested member, a parameter at any pattern depth, a collecting or `meta` parameter, and an assignment-deconstruction target, fixed or collecting.
  - The comparison is the ordinary case-sensitive one (SYN-01): `Load`, `loads` and `_load` are ordinary names. `load` is not a keyword. A use that declares nothing is not judged by this rule: the directive call, a bare reference, a dot member (`receiver.load` follows DOT-01) and the word in a string or a comment.
  - `ReservedLoadBinding` precedes the directive's own error and is never withheld. The declaration still binds its uses, so they add no further error. In the root, the declaration prevents module requests under [RUN-04](#law-run-04).
  - A loaded module is source too. A module that declares the name is refused at the load site each time its source is parsed, even when nothing reads the declaration. A deferred branch's module is judged when its unit is required (MOD-10). An unrequired unit fetches nothing.
  - A host-built tree is not judged: the rule belongs to source processing, and the evaluators run a tree as it is.
- **Bare `load`.** A written bare `load` denotes nothing, because source cannot give the name a binding. It is never inferred as a parameter. At the head of an `open` target, MOD-03 applies. Both `open load` / `1` and `open load.X` / `1` are `UnresolvedOpenTarget`. Elsewhere a bare `load` is the front-end error `UnboundLoadReference` at the occurrence, whether or not evaluation would demand it. This includes a dot edge whose fallback is certainly selected (`5.load`). A fallback only the runtime receiver decides stays a run-time question.
- **Argument.** Exactly one literal URL, a single-quoted string. A computed URL is not allowed. A double-quoted run is `UnsupportedDoubleQuotedString`, and its recovery text is never a URL (SYN-15).
- **Recovery cannot authorize acquisition.** A string the lexer rejected cannot be an `open` or `load` URL: an unterminated single-quoted string and every rejected double-quoted run fetch nothing for that directive (SYN-15). [RUN-04](#law-run-04) also covers the other directives in that document.
- **Position.** Allowed only where a definition or an open list is being built: a property or clause definition's right-hand side, an open target, and positions nested in them that inherit that context. In a runtime position (operand, call argument, selection receiver or selector, root output row) it is `InvalidLoadDirective`.
- **Splicing.** Before names are resolved and parameters inferred, the directive, and nothing else, is replaced by the fetched module, parsed as its own document with the scope of [MOD-08](#law-mod-08) and the URL identity of [MOD-09](#law-mod-09). `open 'url'` is exactly `open load('url')`.
- **Everything else is kept as written.** Module elaboration changes no construct that is not a directive. Every other block boundary, member, declaration, row and `open`, in the loading document and in the module text alike, keeps its written shape. Source without a directive therefore keeps its meaning when downloader capability is enabled (RUN-01). In load-bearing source, non-directive syntax retains its semantic boundaries; imported declarations still participate in ordinary lookup, inference, exposure and evaluation.
- **After successful materialization.** No unresolved `load` remains in that region. Deferred branches keep their directives until selection (MOD-10). A refused directive supplies nothing (MOD-11). Module acquisition evaluates no KatLang expressions. Module code then runs as ordinary code, with the run's prelude, host operations, and random stream.
- **Directive-only property bodies.** `P = load(u)` makes the module `P`'s value, as `P = { … }` makes a block `P`'s value, subject to [MOD-08](#law-mod-08). `P` itself is its own binding ([MOD-09](#law-mod-09)).
  - A body with no parameter patterns, explicit parameter list, declarations or opens, and exactly one written directive is the module, just as SYN-05 makes `P = { … }` the block itself. `P = { load(u) }` and `P = (load(u))` have the same body after the parser's one merge and redundant-group erasure.
  - The module's declared members are `P`'s members (structural dot reaches the private ones), and its output rows are `P`'s value.
  - The written directive decides this, never the elaborated shape. A written `P = { { … } }` keeps both boundaries. A directive inside a written nested block is replaced where it stands, so `P = { { load(u) } }` means `P = { { { <module text> } } }`.
- **Definitions with a written parameter list (Q-60).** `F(x) = load(u)` is legal. The module is not merged into the definition: the written definition owns `x`, and its single output row holds the loaded module as one nested block, so calling `F` returns the module's output.
  - The module keeps its own scope and members ([MOD-08](#law-mod-08)). It is the one declaration of its canonical URL, the declaration a holder of that URL holds (MOD-09).
  - Loading passes no implicit argument, establishes no parameter renaming and adds no members to `F`. An unused parameter is valid.
  - `F.Member` is therefore a structural miss and follows the ordinary dot rules (DOT-01, DOT-03).
  - The same ownership applies to the selected clause of a conditional algorithm: the clause owns the names its patterns bind, and its body holds the module (MOD-10).
  - To pass an argument to a module member, hold the module and write the call: `Catalog = load(u)` / `Catalog.Price(x)`.

**Qualifications**
- The body merge excludes explicit parameter lists and deconstruction sources; explicit definitions and clause branches retain their own bodies. `F(y) = load(u)` keeps the module as one nested block output, which is `F(y) = { { <module> } }`. The written list excludes the merge whatever it contains: an explicitly empty one (PAT-01) does too, so `F() = load(u)` is `F() = { { <module> } }`.
- A local definition can hold a module used in arithmetic. `Price(x) = { UnitPrice = load(u) ⏎ x * UnitPrice }` multiplies its output by `x`. Writing `Price(x) = x * load(u)` instead places the directive in a runtime operand and gives `InvalidLoadDirective`; beside `Price(0) = 0` the error is refused before any clause is selected, since no module can change it (MOD-10).
- `UnboundLoadReference` is judged in every elaborated unit, and in a deferred unit's written text before selection, since the reserved name reads nothing a module can change (MOD-10): a bare `load` in a branch no call selects fails the program too. A host-built tree that skipped source processing keeps the evaluator's `UnknownName`.
- A source document is checked for `ReservedLoadBinding` as soon as it is parsed, with or without a downloader. A module is checked when fetched. If its parse also reaches the structural limit, `ModuleNestingTooDeep` takes priority. See [The `load` directive and a bare `load`](../design/language-rules/ownership-and-lookup.md#the-load-directive-and-a-bare-load-mod-07-res-06-x-36--q-62) for the load-site report.
- In a host-built tree, a bare `load` that reaches two different providers at one open level keeps the run-time `AmbiguousOpen`. In source, both members are `ReservedLoadBinding`.
- Nested blocks, capture and list items, spreads, Grace and argumentless dot receivers inherit definition context.
- Target admission, URL canonicalization, limits, and async-only acquisition are host policy ([Loading modules safely](../dotnet.md#loading-modules-safely)).

**Examples**

Declarations of `load` and bare uses are judged without any module:

- `load = 5` / `load + 1` is `ReservedLoadBinding` at the property's name.
- `X = load` / `X` is `UnboundLoadReference`.
- `load(x) = x + 1` / `map([1, 2], load)` is `ReservedLoadBinding`. So is `load(x) = x + 1` / `42`, which never uses the definition.
- `Apply(load) = load(2)` / `Apply({ x + 1 })` is `ReservedLoadBinding` at the parameter. The call in the body is still the directive, so it is followed by `LoadElaborationUnavailable` without a downloader and by `InvalidLoadDirective` with one.
- `Meter = {` / `public load(x) = x + 1` / `}` / `Meter.load(2)` is `ReservedLoadBinding`.
- `Read([load]) = 1`, `Read(*load) = 1`, `Capture(meta load) = 1` and `first, *load = [1, 2]` are each `ReservedLoadBinding`.
- `Load(x) = x + 1` / `Load(2)` is `3`.
- With a module `catalog.kat` holding the row `10`, `Catalog = load('…catalog.kat')` / `Catalog` is `10`.

Written nesting. With a module `blk.kat` holding `public X = 1` and the row `5`, beside `X(a) = 100`:

- `P = load('…blk.kat')` with the row `P.X, P` means what `X(a) = 100` / `P = { public X = 1 ⏎ 5 }` / `P.X, P` means, which is `S[1, 5]`.
- `P = { { load('…blk.kat') } }` with the row `P.X, P` means what `X(a) = 100` / `P = { { { public X = 1 ⏎ 5 } } }` / `P.X, P` means, which is `S[100, 5]`: `P.X` falls back to `X(a)`.
- `F(y) = load('…pp2.kat')`, with a module holding `public P = 7` and the row `3, 4`, reads `F.P` as `F(y) = { { public P = 7 ⏎ 3, 4 } }` / `F.P` does, which is `UnresolvedImplicitParams`, while `F(y) = { public P = 7 ⏎ 3, 4 }` / `F.P` is `7`.

A holder beside a parameterized definition. With a module `catalog.kat` holding `public Currency = 'EUR'` and the row `10`:

- `Catalog = load('…catalog.kat')` / `Quote(x) = load('…catalog.kat')` / `Currency(item) = 'fallback'` with the rows `Catalog.Currency`, `Quote.Currency` and `Quote(3)` gives `'EUR'`, `'fallback'` and `10`. Reading `Catalog` and calling `Quote(3)` each yield `10`. The member rows distinguish the definitions: `Quote` declares no `Currency`, so `Quote.Currency` is the call `Currency(Quote)`. Had loading copied the module's members into `Quote`, that row would be `'EUR'`.
- `Price(0) = 0` / `Price(x) = load('…catalog.kat')` / `Price(3)` is `10`: the selected clause returns the fixed price.
- `Price(0) = 0` / `Price(x) = { UnitPrice = load('…catalog.kat') ⏎ x * UnitPrice }` / `Price(3)` is `30`: the clause that owns the quantity uses it explicitly.
- In each of the two programs, a fresh run of `Price(0)` is `0` with no download (MOD-10).

<a id="law-mod-08"></a>

### MOD-08 — A module has hygiene of its own: its free names resolve against the module itself and the prelude, never at the load site

- **Module root.** A loaded module is a separate source unit rooted at the prelude, whether opened directly by string or `load`, held by a property (`M = load('u')`) or nested in another module.
- **Lookup.** Search the module's own declarations, then the prelude (builtins, `Math` and its aliases, the run's host operations), then the module's own opens ([RES-01](#law-res-01), [RES-02](#law-res-02)).
- The load site's properties, parameters, branch binders, opened names and prelude shadows never capture a module name.
- Where [RES-04](#law-res-04) permits promotion, the module's own levels claim the input under [PAR-03](#law-par-03). A free name in the module's output rows makes the module itself parameterized: callable as `M(x)`, never an open provider (MOD-04).
- A site parameter reaches a module member only as an argument: explicit, bare forwarding by name (FWD-02) or formula lifting by name (PAR-07).
- A module text has the same meaning, signatures and validity at every load site. Where `open 'u'`, `M = load('u')` with `open M`, and `M.Member` reach the same member, its free names resolve identically. The site's ability to supply arguments to it can depend on deferred loading (MOD-10).
- A module's root is never a transparent reference. A module whose one row is a bare reference is a structural forwarding carrier with its own namespace, and it resolves that reference in the module, never in the scope that holds it. All uses of a runtime-target root share its binding cell for the run ([FWD-04](#law-fwd-04)).

**Qualifications**
- Deferred branches keep their schedule (MOD-10); a selected branch's module means what the eager module means.
- A written block `M = { … }` keeps its definition site ([RES-07](#law-res-07)). For an inline `open` target see [MOD-06](#law-mod-06).
- Lean does not load modules (FORMAL-02). Its elaborated core marks a module root and wires it at the chain root.

**Examples**

With `free.kat` holding `public V = Base + 1` and a load site that declares `Base = 10`, the row `M.V(10)` after `M = load('…free.kat')` evaluates to 11, and the bare `M.V` fails with `ArityMismatch`: the member's signature is `V(Base)`, and the site's `Base` is never seen. The written block keeps its site: `Base = 10` / `M = { public V = Base + 1 }` / `M.V` is `11`.

- A module `public V = sum((1, 2))` at a site declaring `sum(xs) = 999` evaluates to 3 in every spelling. A module that itself declares `sum(xs) = 777` evaluates to 777.
- A module whose one row is `abs`, held as `M` at a site declaring `abs(x) = 100`, evaluates `M(-3)` to 3. The written block does not: `abs(x) = 100` / `M = { abs }` / `M(-3)` is `100`.
- `F(Base) = { M = load('…free.kat') ⏎ M.V }` with the row `F(10), F(20)` evaluates to `S[11, 21]` by bare forwarding of `F`'s `Base`. A module member `public a = 3`, read in `F(a) = { M = load(…) ⏎ M.a + a }` with the row `F(1)`, evaluates to 4: a holder's parameter never collides with a module declaration.

<a id="law-mod-09"></a>

### MOD-09 — One module per canonical URL per compiled program: every load and every open of it is the same declaration

*C#-only for acquisition, canonical URL handling, assigning module identities and charging splices. Lean models the supplied declaration identity and its root wiring on elaborated trees (`PropertyIdentity.module`, `Algorithm.withParent`).*

- **Identity.** A load target's identity is its canonical module URL. Host policy fixes the canonical form.
- **Single fetch.** Within one operation, a canonical URL is fetched and elaborated at most once after it succeeds, so two sites can never see different module text.
- **One declaration.** Within one compiled program, one canonical URL denotes one module declaration; every load and every `open 'u'` of it, in any scope, at any position, eager or in a selected deferred unit (MOD-10), denotes it. Each member has one declaration and callable identity (NEED-04). No load site, holder or importing scope supplies its owning invocation. Reads of a zero-parameter member through these paths share one run-scoped entry when no call owns its declaring chain (PROP-04, PROP-07, PROP-08).
- **Holders.** A property holding a module (`P = load(u)`) is its own binding, and a bare read of `P` (the module's output) caches under `P`. For a carrier root ([MOD-08](#law-mod-08)), use the target read in [FWD-03](#law-fwd-03). Two holders of the same declaration share the root's runtime receiver ([FWD-04](#law-fwd-04)).
- **Distinct URLs.** Distinct canonical URLs are distinct sources and declarations, even when they serve identical bytes.
- **Open providers.** They are counted by identity (RES-03): `open 'u', 'u'` and `open A, B` over two loads of one URL are one provider. A reference to a holder opens the holder's module under that identity.

**Qualifications**
- Declarations are per compiled program, values per run; there is no module cache across parses.
- Failed loads are never cached. They are retried and charged again. Each cache-hit splice charges the distinct modules the cached view actually resolved, once per canonical URL (C# host policy, owner decision of 2026-11-30). With `t.kat` loading `a.kat` and `b.kat`, which each load `c.kat`, a second load of `t.kat` is charged the four texts once each. [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) defines the charge under SPLICES CHARGE THE AGGREGATE.
- The canonicalization rules are host policy ([Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules)).

**Examples**

Two written declarations are two bindings: `A = { public R = randomInt(0, 1000000) }` / `B = { public R = randomInt(0, 1000000) }` / `A.R, B.R` is `S[109699, 550292]`. A module `r.kat` holding the same `public R` makes one binding of `A = load('…r.kat')` and `C = { public B = load('…r.kat') }`, so `A.R, C.B.R` shows one draw twice. A module holding `public T = tock()`, loaded as `A` and `B`, evaluates `A.T, B.T, A.T()` to `S[1, 1, 2]` with two host calls. A module with the member `R` and a drawing output row, held by `A` and `B`, gives different `A` and `B` (holder bindings) and equal `A.R` and `B.R` (one member binding). Two distinct canonical URLs serving identical bytes give two draws, and a written name opened from both is `AmbiguousOpen`.

<a id="law-mod-10"></a>

### MOD-10 — In a branch that owns a `load`, parser errors and fixed verdicts precede selection. Other checks wait for materialization

*C#-only by design.*

With loading available, a clause-family branch that owns an unresolved `load` forms one deferred compilation unit with the modules it loads. The parser reads the branch with the program. Each nested loading branch has its own selection boundary. A document with only deferred imports keeps its ordinary initial checks even when the root has a syntax error ([RUN-04](#law-run-04)).

| Situation | Required behavior |
| --- | --- |
| Parser error or fixed verdict | Report in check order before selection. The branch triggers no fetch or module charge. |
| An initial check reaches a static-structure limit | Refuse the program with `StaticStructureLimitExceeded` ([RUN-03](#law-run-03)). Nothing is fetched to settle the check. |
| A reason below requires waiting | Keep the verdict with the relevant unit. Report independent fixed errors now. |
| Execution or identity needs source information | Acquire and admit the required source before use. Earlier effects stand on refusal. |
| No operation requires the unit | Perform no speculative module work. Initial checks still apply. |

- **Before selection.** Parser errors and fixed errors block entry. The parser checks for duplicate declarations or clause patterns, disagreement in clause arity, output arity or `public`, misplaced `meta` and a written parameter list without output. One criterion governs every further check and diagnostic kind. A verdict is **fixed** exactly when the check establishes that it reads only written facts no module of the unit can change. The verdict on a Grace marker includes the reason why its name is ineligible ([PAR-06](#law-par-06)). It waits while a module can change that reason, even if every module leaves the marker invalid. It does not wait for facts the reason leaves out, such as which provider supplies an opened name (**Lookups** below). One certain use of an undeclared name fixes the error, even beside uses that wait (**First certain use** below).
- **Required analysis.** Deciding whether the written text fixes a verdict or gives a reason to wait is part of the initial checks. This analysis must complete even for a clause that no call selects. If it reaches a static-structure limit first, the answer stays unknown, and an unknown answer is no reason to wait. The operation then stops under [RUN-03](#law-run-03). No module is fetched and no clause is compiled to find the answer. Once the written text gives a reason to wait, the verdict waits and nothing more has to be done to settle it early.
- **Fixed facts.** Modules enter only through `load`, as `open` targets or values. An `open` can supply only names no level declares (RES-02). Inference binds only otherwise unbound names (PAR-03). Automatic forwarding passes on existing bindings of written names and never an opened name (Q-04).
  - **Names.** Count names found by the owner walk without consulting an `open`, including written parameters and clause binders, and the reserved `load`, which no source declares (Q-62).
  - **Lookups.** The absence of an undeclared name, written bare or reached as a dot fallback, is fixed if no consulted level has a possible module `open` and no enclosing inferred list can gain the name (**Enclosing inference** below). The answer is the same for every use in one closed body. The program's own `open` declarations outside the outermost loading branch are already resolved and do not count. Value loads and module opens confined to another block cannot supply the name to this lookup. They can still change an enclosing list. Two written providers at one level settle ambiguity if no module `open` can intervene up to and including that level and no inferred list farther out can gain the name. A module `open` farther out cannot displace a nearer provider by itself, because the innermost level that provides the name decides ([RES-03](#law-res-03)).
    - *Continued supply.* The reason of a Grace marker on an opened name needs less than a fixed provider. It is fixed if some `open` the lookup can reach is certain to keep supplying the name and no inferred list farther out than the nearest supplying level can gain it. An `open` is certain to do so if it stands outside the outermost loading branch, if written facts settle where its target leads, or if no module can change a reference on its path. A module `open` can then come before that provider or join it at its level, but the name stays an opened property. This settles the reason alone. An ambiguity, and any check that reads the provider, needs its own evidence.
  - **Declarations.** Declarations outside the outermost pending branch are fixed, including completed inferred and forwarded parameters ([RES-05](#law-res-05)). Within it, count written members, their visibility and written parameter lists. An inferred list is fixed if, from its declaration up to and including the branch, no level opens a module and no level inferring a list reads a load or a name whose declaration may read one.
  - **Enclosing inference.** A closed body infers no name of its own but reads the parameters an enclosing algorithm infers ([PAR-03](#law-par-03), [PAR-04](#law-par-04)). A module in any block of the unit can therefore bind a name here by changing an enclosing list. A list fixed under **Declarations** cannot gain the name, and neither can the lists around it. If no `open` provides the name to an inferring list, a direct read in its own rows would already have bound it. Such a list can gain the name only through a dot edge in those rows that has the name as its member and does not fall back to it now ([DOT-05](#law-dot-05)). The name stays absent if every such edge keeps its route. An edge keeps its route if written facts, or a module the program has loaded outside the outermost pending branch, settle every step to its receiver, or if the receiver is a name that stays a parameter. Every edge keeps its route in a unit that only holds its loads and never reads them (**Forwarding** below).
    - *Past nearer providers.* The owner walk finds a parameter before it consults any `open` ([RES-02](#law-res-02)). A list that gains the name therefore decides the read, even over fixed providers nearer to the use. This removes an ambiguity. It also changes the reason of a Grace marker on the name from an opened property to an enclosing parameter. Only lists outside the level of a provider that is certain to stay can do this. From the use through that level the `open` declaration already provides the name, and a provided name is never inferred ([RES-04](#law-res-04)).
    - *Behind another `open`.* A farther list cannot gain the name if any `open` on its own chain is certain to supply it, even when a nearer provider disappears. If a module can end all such provision (reason 5 under **What waits**), any use of the name in the list's rows can become the parameter, except a step to a member that the receiver certainly has.
  - **Structure.** Follow fixed names and steps into receivers and `open` targets, including inline blocks. Written structure settles missing steps too. An undeclared `open` head resolves through no `open` ([MOD-03](#law-mod-03)). Its absence is fixed if no module can reach a list that could gain it as a parameter.
  - **Dot fallback in a closed body.** A dot use certainly reads its fallback name if the member certainly misses, the dot route requires lexical fallback ([DOT-04](#law-dot-04), [DOT-05](#law-dot-05)) and no module can change that miss. The last condition holds if the edge keeps its route (**Enclosing inference** above) or if the receiver is a computed value, which declares no member. A literal is one, and so is the result of an operator, a call or a selection. Such a use gives `UndeclaredIdentifier` before selection if the name's absence is fixed under **Lookups**.
    - *Other errors at a dot edge.* If the receiver's binding owner and structure are fixed too, report `AmbiguousOpen` for an ambiguity fixed under **Lookups** and `UnboundLoadReference` for `load`. A Grace marker on the member waits while a module can change the receiver, because its reason depends on whether the receiver has that member.
    - *Receivers.* A fixed input inferred by the receiver declaration itself rules out a transparent reference ([FWD-03](#law-fwd-03)). Grace changes only parameter order ([PAR-06](#law-par-06)). A known parameter list alone says nothing about the members of a parameter used as a receiver.
  - **First certain use.** The check of one closed body ([PAR-04](#law-par-04), [PAT-04](#law-pat-04)) reports each undeclared name once. Before selection the report stands at the first use that is certain to be undeclared, in the order in which the check meets the uses ([DOT-05](#law-dot-05)). A bare use is certain if the name's absence is fixed under **Lookups**. A dot use must also certainly read its fallback name. The report takes its position, wording and suggestion from that use. A use that is not certain gives the name no place and holds back no later certain use. If no use is certain, the name waits.
  - **Forwarding.** Even a path through references is fixed if every load is held directly by a property of the branch body and the unit reads none of those names. A module can enter that text only through its holder.
  - **Directive form.** Check position, argument count and whether the argument is a string literal (MOD-07). Invalid form gives `InvalidLoadDirective`. Host admission of the URL waits.
- **Impossible reads.** Apply [RES-08](#law-res-08) without acquiring, fetching or elaborating a module. A path is fixed under all the following conditions.
  - For a named head, the owner walk finds it without consulting any `open`. Check the targets of transparent references too. No step crosses an opened name or an unresolved load value.
  - The selected declarations and their requirements must all be fixed. This includes a module body already loaded outside the clause, as in root `E = load('…')` followed by `E.G.F(n)` in the clause. A path through the clause's own load value still waits even if the program loaded that URL elsewhere.
  - For a declaration inside the clause, follow its reads through declarations and `open` lists. It must read no name a module may supply, no inferred parameter a module may add or remove, and no load value. A branch-only step needs only the written family once the path reaches it.
- **What waits.** Only the following reasons can delay a verdict until materialization.
  1. **A module can change the answer.** It may change which provider supplies a name, supply a missing head (`M.F(n)`), decide a step through an opened name or a load value (`Tmp.G.F(n)`), change an inferred list or determine structure behind a reference whose target the text leaves unknown. A module can change inference by supplying a name or by deciding whether a dot edge selects a member or falls back to a name. A name in a closed body can then become a parameter of an enclosing algorithm, even if no `open` could supply it or two providers compete for it. The same change can give a Grace marker on an opened name another reason. A change of provider alone cannot.
  2. **A dependency is provisional.** A verdict reading a declaration that reads a changeable name waits even if its answer would stay the same. When only implicit-argument resolution can decide a dot miss (M4★), hold the closed body's fallback diagnostic for that use and any Grace diagnostic whose wording depends on the decision (`A = Mk(F + 0).Algorithm ⏎ H = A.~string`). A later certain use of the same name does not wait with it. Report every fixed name in its usual order. A fixed parameter stays a runtime receiver, so `K = x.~string` beside an unread value load already has its conditional wording and fails before selection.
  3. **The check lacks evidence.** A transparent reference hides an opened name or reserved `load`, or a provisional signature failure leaves references that may gain implicit arguments. An unrelated signature failure still permits checking written captures. Exhausting a structural allowance stops the operation under **Required analysis** above.
  4. **No unique site.** A host places one body at several sites in the unit, leaving its declarations without a unique written site.
  5. **A reference or target is uncertain.** Following or opening a reference written in the unit waits if its chase can reach a module anywhere in the unit. The chase follows lone reference rows through the written opens of each level to decide whether a reference forms (OD-D). A transparent reference opens its target. A chase returning to a body already visited leaves an ordinary property that opens only its own public members ([FWD-03](#law-fwd-03)).
     - Wait when a body's single row reads a name its inferred parameter list may lose. In `Tmp = M`, a module supplying `M` can turn a parameter read into a reference to an opened name that an `open` target cannot follow.
     - A Grace marker on an opened name waits if every `open` that supplies the name follows a reference a module can undo. Without a provider the name can become the body's own input and the marker valid.
     - An `open` through a reference to a member path (`A = L.P`) waits if the text cannot establish the target. An undeclared `open` head waits if a module `open` can reach the body's inferred list, since the head could become a parameter. Also wait if the parser recovered a target as something other than a name, path or block.
     - For an edge in an enclosing list or in the closed body itself, follow the dependencies of its receiver. A reference can depend on the lone row of a structural carrier, and that row's path on a member that only the first reading of the cycle test finds ([FWD-03](#law-fwd-03)). An opened name can become a parameter of a farther list. A parameter inferred only from a fallback can disappear. Wait if these dependencies remain uncertain. A reference chain that ends at a constant or returns to itself, an edge that keeps its member, or a fixed miss that keeps the parameter can settle the question before selection.
  6. **An unresolved load lies on the path.** Judging it would require a fetch, even if the directive belongs to another deferred branch.
  7. **An impossible-read check crosses an opened name.** This includes a step hidden by a transparent reference, even if no module can change that lookup. The delay applies only to this path check.
  8. **Only acquisition, admission or composition can decide.** This includes host URL admission (`InvalidLoadUrl`), cycles (`LoadCycle`), source and module budgets, the fetch (`LoadFetchFailed`), module parsing and declarations (`InvalidLoadedSource`, `ReservedLoadBinding`), the enclosing-binding comparison and the run's depth check on the composed body.
- **Several errors.** Across clauses, report fixed errors in check order, which can differ from source order. Skip waiting verdicts. Within a check, keep the order and diagnostic sites of the same text without the load, except for undeclared names as stated below. Directive form follows parser errors and precedes later checks. Check impossible reads only if earlier checks permit entry ([RUN-04](#law-run-04)). A static-structure limit ends the checks. Its refusal follows the errors found before it, and no later error is reported.
  - *Undeclared names.* In eager source the report can stand at an earlier use, one that waits here. The initial report can then differ from it in position, wording and order, but not in its kind or in the name. A diagnostic limit counts the reports as they are made. A use that waits takes no place in it, so a different error can survive a small limit.
  - Under a module `open`, report the fixed `LocalOnlyProperty` at `S.W(n)` while `Missing` waits. Without that `open`, the earlier `Missing` error prevents the read check. An eager module supplying `Missing` leaves the refusal of `S.W(n)` intact.
  - At materialization a load failure or earlier refusal can prevent a later check. A fixed error reported initially can therefore be absent from the report at selection.
- **Nested branches.** Initially check all the outer branch's written text, including nested clauses. A bare `load` there gives `UnboundLoadReference`. An inner undeclared name under the outer module `open` waits. Judge imported text when it first becomes available. At outer materialization, recheck inner paths under RES-08. Refuse newly fixed impossible reads before the outer body runs, without selecting the inner branch. If either check reaches a static-structure limit there, the outer materialization fails. Other waiting diagnostics of the inner branch stay with it.
- **When selected.** After supply formation, cardinality checking and the pattern demands that select the branch, require the entire unit. It must pass admission before the body runs. Acquire every static import, even if unused. Apply ordinary front-end checks in the original context to every declaration, including undemanded declarations and those in `open` targets (NEED-05, MOD-06).
  - Replace only directives. Preserve every other written boundary, including load-free blocks. A directive body such as `P = load(u)` is the module just as in eager loading (MOD-07). Every load of a canonical URL in the program denotes the same declaration (MOD-09). Imports may affect lookup and inference.
  - Determine the family's exposure once, treating on-demand modules as empty. A selected branch requiring an enclosing binding absent from that classification, by identity and owner, fails before execution with `DeferredBranchForwardsEnclosingParameter`. Only deferred units undergo this extra check. Access and results can therefore differ from eager elaboration.
- **Required source information.** An undemanded supplied computation selects no branch (NEED-03). If no operation requires a unit, errors discoverable only at materialization cannot affect the run.
  - CALLABLE projection may need compilation for identity alone, without demanding a member's zero-argument VALUE. `Apply(M.Inc, 3)` needs `M`'s compiled member identity. `Ignore(F)` transports a known family identity without compiling its deferred body.
  - Even an ignoring callee needs the VALUE of `F(1)` in `F(1)*` ([SUP-02](#law-sup-02)). For a known slice see [NEED-07](#law-need-07).
- **Required refusal.** A load or front-end error at materialization ends the run before the body starts. Keep any written or import site of the error and preserve earlier effects ([MOD-11](#law-mod-11)). A static-structure refusal belongs to the whole operation and has no site of its own. When a call requires the body, the run can report that refusal at the call. A required source refusal is distinct from an evaluation resource limit (RUN-03). Neither a clause non-match nor a successful alternative can replace it. A META receiver cannot absorb the original failure or cancellation.
- **Reuse and cancellation.** Concurrent selections share one materialization. Later runs of the same parse reuse completed bodies even after source cancellation. Failed materialization leaves no reusable body. This is separate from a cell's retained outcome within one run (NEED-09).
  - Where compilation remains necessary, source cancellation precedes evaluation cancellation even for cached module text. Further compilation after source cancellation requires a new parse with a live token.
  - A cancelled evaluation withdraws with its own token. While the source token remains live, work continues for other consumers. Losing the last consumer cancels unfinished work and permits retry.
- **Evaluator admission.** *(C# host policy.)* Each consuming run admits the fresh or cached body as part of the composed tree. As for eager source, structural refusal precedes the declaration and duplicate checks of [FORMAL-08](#law-formal-08). Both `AstDepthLimitExceeded` and `AstCycleDetected` end this run. Only the former is a RUN-03 resource limit. The shared body remains available for another run under its own limit.
  - For each joining declaration, compare a host's copy from the provisional view with the form its identity names ([FWD-03](#law-fwd-03)). Loading gives distinct identities to the unloaded and loaded forms of any block it changes. Admit an unchanged copy. For a changed copy, report what the host changed in admission's usual rank order.
- **Reentrant selection.** *(C# host policy, B16.)* During a deferred load, including parsing and elaboration, an evaluation in the downloader's execution context selecting an unloaded branch of the same parsed program fails immediately with `LoadCycle`. This includes continuations and nested loads while that context flows, whether or not the downloader waits. Serve a completed body first. Otherwise source cancellation, then evaluation cancellation, precede this refusal. The original load and a later selection can still succeed. Eager parsing, independent contexts and finished loads lie outside this rule.

**Qualifications**
- **Exceptions.** A family-owned `open` list (host trees only) loads eagerly. So does a single literal-free binder, sequence-pattern or list-pattern clause that elaborates to an ordinary algorithm (PAT-01). A literal anywhere in a single clause's head makes a one-branch family with the usual deferral.
- A synchronous evaluator refuses a tree carrying a deferred unit (RUN-01 exception 4). Without a downloader every directive is unavailable up front (MOD-11).
- For `ParameterPropertyCollision`, an inference inside the pending unit can depend on an outer module `open` even when the owner lies outside a nested clause. Apply the same boundary to the entire initial check. For example, if `Outer` infers `v` from its own row `v + 1`, a property `v = 5` in a loading clause inside `Outer` already conflicts before selection.

**Examples**

The branch below owns no load, so it runs without a downloader.

```katlang
F(0) = 0
F(n) = {
  open { public X = 41 }
  X + n
}
F(0), F(1)
```
⇒ `S[0, 42]`

- **Selection.** Replacing the inline `open` with `open 'https://mods.test/lib.kat'` and module `public X = 41` gives the same result. `F(0)` alone acquires nothing. With `bad.kat` holding `public E = 1 +` and `F(n) = { open '…bad.kat' ⏎ E + n }`, `F(0), trace(5)` gives `S[0, 5]` with one trace. `F(0), F(1)` gives `InvalidLoadedSource` during the second call.
- **Written boundaries.** Beside `L = load(…)`, `P = { { public X = 1 ⏎ 5 } }` keeps its inner block. `P.X` still falls back to a lexical `X(a)`.
- **Fixed errors.** `H(0) = 42 ⏎ H(n) = { Tmp = load('lib') ⏎ Tmp + Missing } ⏎ H(0)` gives `UndeclaredIdentifier` without fetching. With `H(n) = { open 'lib' ⏎ Missing }` instead, `H(0)` gives `42`. The module could supply `Missing`.
  - In `Tmp = load('…') ⏎ A = E ⏎ A`, the unread holder leaves forwarding of `E` fixed. The same criterion fixes `InvalidGraceMarker` for `~n` on a clause's own binder and `InvalidLoadDirective` in `Price(0) = 0 ⏎ Price(x) = x * load(u) ⏎ Price(0)`.
- **A clause too large to check.** Beside `H(0) = 42`, take `H(n) = { open '…' ⏎ S(x) = { public W(z) = z + x ⏎ 0 } ⏎ S.W(n) }`. Both `H(0)` and `H(1)` give `LocalOnlyProperty` at `S.W(n)` with no request. Now add declarations to the clause until the analysis of its text needs more than the default limits allow. Both calls then give `StaticStructureLimitExceeded`, again with no request. The skipped clause was never found to be valid, so `H(0)` does not return `42`. An imported module can contain such a clause too, and its text is checked once the module is loaded. If the root opens the module, the program gives `ParseFailure`. If a clause loads it, selecting that clause gives `EvalFailure` before its body starts. Neither program requests the module that the skipped clause loads. [RequiredClauseAnalysisBudgetTests](../../dotnet/tests/KatLang.Tests/RequiredClauseAnalysisBudgetTests.cs) holds these programs.
- **Fixed fallback.** With loading enabled, either final call, `H(0)` or `H(1)`, gives the same error at `foo` before a clause runs. The unread `Tmp` supplies neither `x` nor `foo`. The result holds for `A = ~x` and `A = x~` too.

```katlang
H(0) = 42
H(n) = {
    Tmp = load('https://katlang.org/fixed-verdicts/a.kat')
    A = x
    G() = A.foo
    n
}
H(0)
```
⇒ `UndeclaredIdentifier` at `foo` with no request or module charge.

- **Waiting for a module.** Replace the `Tmp` line with `open 'https://katlang.org/fixed-verdicts/a.kat'`. Now `H(0)` gives `42` without fetching. `H(1)` loads once and gives `1` with `public foo(v) = v` or `UndeclaredIdentifier` at selection with only `public unrelated = 1`. The module could also supply `public x = { public foo = 7 }`, making `A` a reference to a receiver with that member.
- **Waiting for inference.** Keep the unread holder and replace `A = x` with `Mk(t) = t + 1 ⏎ F(z) = z ⏎ A = Mk(F + 0).Algorithm`. Only lifting `F`'s input settles the miss. `H(0)` gives `42` without fetching and `H(1)` reports the missing `foo` at selection after one successful fetch. With `G() = A.foo + foo` both calls fail before a clause runs, at the bare `foo`.
- **A certain use after an uncertain one.** The module below can supply a `k` with the member `foo`, so `Y.X.foo` waits. No module can bind the bare `foo` after it.

```katlang
open { public k = { public bar = 1 } }
H(0) = 42
H(n) = {
    Y = {
        open 'https://katlang.org/fixed-verdicts/a.kat'
        public X = k
    }
    Y.X.foo + foo
}
H(0)
```
⇒ `UndeclaredIdentifier` at the last `foo` with no request.

- `H(1)` gives the same error. So does either call with `public foo = 1` in place of `public bar = 1`. There `Y.X.foo` has its member until a module's `k` displaces that one.
- **An eager program can report another use.** Write `open { public k = 5 }` in place of the module line. The error then stands at the first `foo` and says that `Y.X` has no such property. In the row `Y.X.foo + missing + foo` that program reports the first `foo` and then `missing`. The loading program reports `missing` and then the last `foo`. With a limit of one diagnostic `foo` survives in the first and `missing` in the second.
- **A certain dot use.** The row `Y.X.foo + 5.foo + foo` gives one error, at the `foo` of `5.foo`. A number declares no member.
- **No certain use.** Write `Y.X.foo` as the whole row. `H(0)` gives `42` with no request. `H(1)` gives `7` after one request with the module `public k = { public foo = 7 }`. With only `public unrelated = 1` it gives `UndeclaredIdentifier` at `foo` at selection.
- **Waiting for an enclosing list.** No `open` can supply `foo` to `G` below, and nothing binds it now. Yet the module may supply a `k` nearer to `Y` than `P.k`. Then `Y.X.foo` loses its member and falls back to `foo`, which `Outer` infers and `G` reads.

```katlang
open P
P = { public k = { public foo = 1 } }
H(0) = 42
H(n) = {
    Outer = {
        Y = {
            open 'https://katlang.org/fixed-verdicts/a.kat'
            public X = k
        }
        G() = foo
        G() + Y.X.foo
    }
    n
}
H(0)
```
⇒ `42` with no request.

- With the module `public k = 5`, `H(1)` gives `1` after one request. With only `public unrelated = 1` the edge keeps its member, and `H(1)` gives `UndeclaredIdentifier` at the `foo` in `G` at selection. Both results also hold for `G() = A.foo` if `H(n)` declares `A = x`, `A = ~x` or `A = x~`.
- **An enclosing list that cannot gain the name.** Write `P.k.foo` in place of `Y.X.foo` above. That edge keeps its member under every module. Both `H(0)` and `H(1)` give `UndeclaredIdentifier` at the `foo` in `G` before a clause runs, with no request.
- **Two providers under an enclosing list.** `U` and `V` compete for the `foo` in `G`, and no module `open` lies between them and that use. The module can still make `Outer` infer `foo`, which `G` then reads instead of either provider.

```katlang
open P
P = { public k = { public foo = 1 } }
H(0) = 42
H(n) = {
    U = { public foo = 2 }
    V = { public foo = 3 }
    Outer = {
        Y = {
            open 'https://katlang.org/fixed-verdicts/a.kat'
            public X = k
        }
        G() = {
            open U, V
            foo
        }
        G() + Y.X.foo
    }
    n
}
H(0)
```
⇒ `42` with no request.

- With the module `public k = 5`, `H(1)` gives `1` after one request. With only `public unrelated = 1`, `H(1)` gives `AmbiguousOpen` at the `foo` in `G` at selection. Both results also hold for the row `A.foo` in `G` if `H(n)` declares `A = x`, `A = ~x` or `A = x~`.
- **A fixed ambiguity.** Write `P.k.foo` in place of `Y.X.foo` above. `Outer` cannot gain `foo`, so both calls give `AmbiguousOpen` at the `foo` in `G` before a clause runs, with no request.
- **A module opened farther out.** Beside `A1 = { public X = 1 }`, `B1 = { public X = 2 }` and `H(0) = 42`, take `H(n) = { open '…' ⏎ C = { open A1, B1 ⏎ X } ⏎ C }`. Both calls give `AmbiguousOpen` at the `X` in `C` with no request. A module that exports `X` would provide it one level farther out than `A1` and `B1`.
- **A Grace marker whose reason a module decides.** In the program of **Two providers under an enclosing list**, let `G` open only `U` and hold the row `~foo`. The marker is invalid under every module, but not for the same reason. With `public k = 5`, `foo` is a parameter of an enclosing algorithm. With only `public unrelated = 1` it is an opened property. `H(0)` gives `42` with no request. `H(1)` gives `InvalidGraceMarker` with the module's reason at selection after one request.
- **A Grace marker whose reason is fixed.** Beside `H(0) = 42`, take `H(n) = { U = { public foo = 2 } ⏎ G() = { open U, '…' ⏎ ~foo } ⏎ G() }`. Both calls give `InvalidGraceMarker` at `~foo` before a clause runs, with no request. `U` supplies `foo` under every module, so the reason is always an opened property. A module that exports `foo` would make the name ambiguous as well. The pending program does not report that. The outcomes are the same if the module is opened nearer than `U` or farther out, as in `Outer = { open U ⏎ G() = { open '…' ⏎ ~foo } ⏎ G() }` and `Outer = { open '…' ⏎ G() = { open U ⏎ ~foo } ⏎ G() }`.
- **A Grace marker that can lose its last provider.** In the branch of **A chase the module can change** below, let `K` be `{ open Ref ⏎ ~Q + 0 }` and return `K(7)`. `H(0)` gives `42` with no request. With only `public A = 1`, `H(1)` gives `InvalidGraceMarker` at `~Q` at selection. With `public X = 1`, `open Ref` provides nothing, `K` infers `Q` and `H(1)` gives `7`. If `K` opens `Ref, Other`, then `Other` supplies `Q` in any case and both calls are refused at `~Q` before a clause runs.
- The programs of these three items give the same outcomes for `foo~` and `Q~`.
- [FixedVerdictTests](../../dotnet/tests/KatLang.Tests/FixedVerdictTests.cs) checks the outcomes of the first certain uses, of these enclosing lists, of the farther module and of these Grace markers against eager source.
- **Missing head.** Beside `H(0) = 42`, with no `M` on the owner walk, `H(n) = { open '…' ⏎ M.F(n) }` leaves `H(0)` at `42` with no fetch.
- **Inferred list.** Suppose a branch opens a module, declares `T = x * 2` and `S(x) = { public W = T + 1 ⏎ 0 }`, and reads `S.W`. With `public x = 3`, `x` drops out of `T`'s list and `S.W` gives `7`. With only `public y = 3`, `W` requires `S`'s `x` and the read fails with `LocalOnlyProperty`.
- **A chase the module can change.** Beside `H(0) = 42`, the `H(n)` branch starts with `open '…', Back`, declares the following and returns `K`.
  - `Back = { public N = G.R }` and `G = { public R = C ⏎ C = { public X = Ref ⏎ N } ⏎ 0 }`
  - `F = { open G.R ⏎ X }`, `P = { public Q = 42 ⏎ F }`, `Ref = P` and `Other = { public Q = 1 }`
  - `K = { open Ref, Other ⏎ Q + 0 }`

  With a module containing only `public A = 1` (no `X`), `H(1)` gives `AmbiguousOpen` at `Q` in `K`. With `public X = 1`, `open Ref` provides nothing. Only `Other` provides `Q` and `H(1)` gives `1`.

**Related laws**

[NEED-03](#law-need-03) and [NEED-07](#law-need-07) govern demand and spread. See [Required source information](../design/language-rules/call-by-need.md#required-source-information) for compilation to establish identity. [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) covers diagnostic limits, depth checks and downloader cycles. [Zero-argument property cache](../design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache) describes the comparison when a body joins a run.

<a id="law-mod-11"></a>

### MOD-11 — A missing module supplies no value. Eager refusal blocks evaluation and deferred refusal ends the run when the unit is required

*C#-only by design.*

- A directive is unavailable without a downloader or refused for a root syntax error ([RUN-04](#law-run-04)), its position, argument, target, a cycle, a limit, a failed fetch or invalid module source. With loading available, a valid directive in a deferred branch waits until the unit is required. Waiting is no error ([MOD-10](#law-mod-10)).
- **Module parse.** A loaded module is parsed as its own document. A failed parse refuses the load at its import site. A structural budget refusal takes precedence (`ModuleNestingTooDeep`), then a reserved binding (`ReservedLoadBinding`). Other parse errors, including a repeated declaration, give `InvalidLoadedSource`. An error found after the module has parsed keeps its own kind.
- **Module diagnostics.** A parse or elaboration diagnostic from a loaded module identifies the innermost unit containing the fault by its canonical URL. The primary span stays at the caller's import site, including the first site reached for a shared unit. Nested imports and required deferred branches follow the same rule. The related location is separate and changes neither the code nor the number or order of reports.
  - A failed parse relates the first error reported, with its message and its span in the module when known. Lexer reports precede parser reports. Truncation does not replace that error with a list marker. The summary includes the error and its module line and column when known, even if a later error determines the code.
  - Elaboration names the module in the message and supplies only its URL as the related location. Imported declarations carry no module positions. Display text may abbreviate a URL after 200 UTF-16 code units. The structured URL is complete.
  - A static-structure limit applies to the operation that admits the text ([RUN-03](#law-run-03)). Its diagnostic has no module location or import site, even when the check was reading imported text ([MOD-10](#law-mod-10)).
- An unavailable or refused directive stays as written. No stand-in value is ever substituted for the module.
- An initial refusal prevents all evaluation effects, including host-operation calls and random draws.
- **Load cycles.** Count eager imports and the static imports of required branches, including unused imports. Each nested branch waits for its own selection. Knowing a module's URL or having its source in the cache does not require a branch that mentions it.
  - An eager cycle gives `ParseFailure` with `LoadCycle`. When a selection would close a cycle, refuse that selection with `EvalFailure` and `LoadCycle` before its body starts. Keep earlier effects. Report the closing load's canonical URL at the written directive or its import site.
  - Successfully installed bodies and their imports belong to the parsed program across runs. A failed, cancelled or abandoned attempt installs no branch imports. A module it successfully loaded keeps its own eager imports. A fresh parse starts independently.
- **Failure phases.** Apply [RUN-04](#law-run-04) to eager loads and to the initial checks of written branch text, including a limit they reach. An unrequired deferred unit acquires no modules and the program can succeed without it. If a required unit fails to materialize, the engine returns `EvalFailure` with the underlying error, the first reported when there are several ([RES-10](#law-res-10)). The branch body never starts and earlier effects stand. A required source refusal ends the run even where a clause mismatch would allow another attempt (RUN-03).

**Qualifications**
- [MOD-10](#law-mod-10) decides which errors precede selection. [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) covers failure reports and import sites. See [Scope visibility and module provenance](../design/language-rules/editor-semantics.md#scope-visibility-and-module-provenance) for analysis of incomplete programs.
- [RUN-04](#law-run-04) gives the general rule for front-end errors.

**Examples**

Without a downloader:

```katlang
M = load('https://mods.test/nosuch.kat')
trace(1)
F(n) = {
  n = 1
  n
}
F(2)
```
⇒ `LoadElaborationUnavailable`

On an asynchronous run whose host admits the URL and whose downloader cannot serve it, the only error is `LoadFetchFailed`. Either way the `ParameterPropertyCollision` in `F` is withheld and `trace` is never called. Two modules that eagerly load each other fail with `LoadCycle`, and a module with a syntax error fails with `InvalidLoadedSource`.

Suppose the root opens `b.kat` and `c.kat` and calls `G(0)`. Module `c` eagerly opens `b` and exports `Z = 1`. In `b`, `G(0)` opens `a` and calls `H(5)`. In `a`, `H(0)` opens `c` and reads `Z`, while `H(n) = n`.

- `H(5)` returns `5`. Only `c → b` and `b → a` are required. If the root opens only `b`, only `b` and `a` are fetched.
- Change the call to `H(0)`. Selecting it fails with `LoadCycle` before reading `Z`. With `c` already loaded, the import of `c` closes `a → c → b → a`. If the root opened only `b`, fetching `c` encounters its eager import of `b` as the closing load. In both cases the report points to the root's import of `b`.

`public X = 1` / `public X = 2` gives `DuplicateProperty` in the root document. Importing the same text gives `InvalidLoadedSource` at the directive. With two directives, one whose fetch fails and one whose module has a syntax error, the root reports both errors. In a selected loading branch the run reports only the first, `LoadFetchFailed` or `InvalidLoadedSource` according to the order of the directives.

## PROP — Properties: declarations, demand, and one value per binding per owning invocation

A property is a named algorithm declared by its owner. The [declaration](#res--name-resolution-and-ownership) is immutable and its body runs only on demand. A **property-style read** asks for the value by name (`A`, `Obj.A`, an opened `A`). It can reuse a [property entry](#law-prop-04). An [explicit call](#law-prop-06) executes afresh. The [owning invocation](#law-prop-08) determines which local bindings are shared. The [owning evaluation](#law-prop-09) determines which result can fill the entry. `tick()`, random draws and host operations make these differences observable.

An **exported** property depends on no input that an enclosing owner's call binds, and a **local-only** property depends on such an input (PROP-08). For transparent references and forwarding carriers see [FWD-03](#law-fwd-03).

<a id="law-prop-01"></a>

### PROP-01 — Each name is bound once per algorithm; a property is never redefined or reassigned

- Within one algorithm's declarations, a name is declared by at most one definition. The forms are a simple property (`A = …`, `public A = …`), a callable definition or clause family (`A(…) = …`; the repeated heads of one family count as one definition, PAT-01), and an assignment-deconstruction target (`a, b = …`, VAR-05).
- Any second definition blocks evaluation of its compilation unit, whatever the mix of forms or visibilities (RUN-04). The root document reports `DuplicateProperty`. For the error at the import site of a module that fails to parse, see [MOD-11](#law-mod-11).
- There is no reassignment: once published, the result for that binding never changes (PROP-08, PROP-09).
- A property declared in a nested scope with the name of an outer property is legal. It is a new binding that shadows the outer one (RES-01).
- A property may not share its name with a parameter of its own owner or of an enclosing one (RES-05).

**Qualifications**
- Duplicate branch patterns inside one clause family are a separate error, `DuplicateBranchPattern` (PAT-02). A repeated name inside one parameter pattern is not a duplicate declaration (NEED-04, PAT-09).
- The C# front end rejects every source duplicate statically, even in algorithms never evaluated. Both evaluators enforce the same rule on submitted trees before any of their rows run (owner decision of 2026-12-10, option A-1). Visibility and demand make no difference. The initial parse already checks the written declarations. The evaluator checks the materialized body when it joins a run ([FORMAL-08](#law-formal-08)). No lookup judges a duplicate or chooses between two declarations of a name.

**Examples**

```katlang
Rate = 5
Rate = 6
Rate
```
⇒ `DuplicateProperty`

`A = 5` / `A(x) = 6` / `A` is `DuplicateProperty`, and so is `a, b = 1, 2` / `b = 3` / `a`. A nested redeclaration is a new binding:

```katlang
A = 1
B = {
  A = 2
  A
}
A, B
```
⇒ `S[1, 2]`

<a id="law-prop-02"></a>

### PROP-02 — A declaration evaluates nothing: a property body runs only when demanded

- Declaring a property evaluates nothing.
- A property's body is evaluated only when a value read or a call demands it. Demands occur in the order evaluation reaches them, not in declaration order.
- A property that is never demanded is never evaluated, so its runtime failures and effects (random draws, host operations, `tick()`) never happen. A failure is not a value and surfaces only where it is demanded (VAL-10).
- Front-end errors inside an undemanded property still reject its compilation unit on RUN-04's schedule. Static validation (duplicates, branch-arity invariants, collisions) covers unused declarations too.

**Qualifications**
- Laziness belongs to property bodies and to a few other demand points, such as the builtin-owned laziness of `if` branches, loop iterations and callbacks, and the supplied arguments of every call. RUN-08 holds the complete, closed list.
- A property named in a call is a supplied computation ([NEED-01](#law-need-01), [NEED-10](#law-need-10)), so these uses differ:
  - A value access (`A`, `Obj.A`, a builtin value slot) looks up its binding's entry (PROP-08) and reuses the result if published (PROP-04, PROP-09).
  - Passing it as an argument is no access. A parameter that reads it demands the property's cached read once.
  - Invoking it with arguments runs its body afresh each time (PROP-06).
  - An explicit call `A()` stays fresh and never reads or replaces an entry. Its owning successful zero-supply invocation may establish an empty entry (PROP-06).
  - Caching keeps one successful value per binding. A failure is never cached (PROP-09), and [RUN-07](#law-run-07) governs propagation.

**Examples**

```katlang
B, A
A = trace(1)
Unused = 1 / 0
B = trace(2)
```
⇒ `S[2, 1]`

`Unused` never runs, and `B` is evaluated first because the output row demands it first. `A = trace(1)` / `Ignore(x) = 0` / `Ignore(A), A` is `S[0, 1]` with one `trace(1)`, made by the root read. `A = tick()` / `Use(x) = x + x` / `Use(A), A` is `S[2, 1]` after one tick.

<a id="law-prop-03"></a>

### PROP-03 — (retired: merged into RES-10)

<a id="law-prop-04"></a>

### PROP-04 — A property accepting zero arguments can publish one result per binding in each owning invocation, or once per run where no call owns it

- A property **entry** is the successful result stored for a [property-entry key](#law-prop-07). **Publication** establishes that result for later reads. Until then the entry is empty.
- A property-style read uses the resolved binding's entry if the callable accepts zero supplied arguments ([CALL-05](#law-call-05)). This includes a collecting-only `Only(*xs)` and a zero-argument host operation. The rule applies equally to constant, random-backed and host-backed bodies.
- [PAR-07](#law-par-07) preserves this read in every value position. [PROP-07](#law-prop-07) identifies the binding. Under [PROP-08](#law-prop-08), each owning invocation has its own key. Where no call owns the declaring chain, the entry lasts for the run. Separate runs never share entries.
- Once published, the result serves every later read of that binding. [PROP-09](#law-prop-09) governs publication and reads while the key is active. [PROP-06](#law-prop-06) specifies which fresh calls can establish an empty entry.
- This cache stores only property results. A [cell](#law-need-02) retains its own completion, even an ordinary failure. A failed property evaluation creates no entry ([PROP-09](#law-prop-09)). Separate cells can read the same property entry ([NEED-10](#law-need-10)).

**Qualifications**
- [FWD-02](#law-fwd-02) and [FWD-03](#law-fwd-03) decide how to interpret a lone reference in a non-root body. A bare root row is a value read.
  - With `A = Only`, bare `A` and `Only` share `Only`'s value.
  - Under a written list, `A(xs) = Only` is bare forwarding, the explicit call `Only(xs)`, fresh on every call of `A` (PROP-06).
  - A lone row that forwards nothing (`B(p) = Only`) is this cached read of `Only`.
- A callable that requires supplied arguments has no cached zero-argument value. [CALL-05](#law-call-05) gives the rejection for each form, including the separate case of a source clause family. Builtins have their own rules.
- Reusing a deterministic result preserves its value. Fresh capture can create a distinct call reference even without host effects (CR-3).

**Examples**

```katlang
Roll = randomInt(1, 1000000)
Roll == Roll, Roll() == Roll(), Roll == Roll()
```
⇒ `S[true, false, false]`

Eligibility follows actual call arity: `Only(*xs) = xs.count + tick() * 10` / `Only, Only, sum(Only), Only(), Only(1)` is `S[10, 10, 10, 20, 31]` after three ticks. No value position lifts it: `Only(*xs) = tick()` / `Only + Only, [Only], Only[0], abs(Only)` is `S[2, L[1], 1, 1]` after one tick. For an alias ([FWD-03](#law-fwd-03)), `Only(*xs) = randomInt(1, 1000000)` / `A = Only` / `A == Only` is `true`. Bare forwarding calls and a lone row that forwards nothing reads: `Only(*xs) = xs` / `A(xs) = Only` / `A(5)` is `L[5]`, and `Only(*xs) = tick()` / `B(p) = Only` / `B(0), B(1), Only` is `S[1, 1, 1]`.

<a id="law-prop-05"></a>

### PROP-05 — How a property's value is consumed never causes its body to run again

- [PROP-04](#law-prop-04) decides reuse at the property access. Every value consumer gets the result of that access. This includes operator and comparison operands, list and capture elements, selection `A[i]`, spread `A*`, a callback body reading the property and the `.string` receiver (`A.string`, `Obj.A.string`, a parameter's `v.string`).
- In `F(A)` and the extension call `A.F`, the parameter's VALUE demand reaches the same property ([NEED-01](#law-need-01)). Forwarding preserves the cell ([NEED-08](#law-need-08)), including any failure it retains ([NEED-02](#law-need-02)).
- Builtin value slots follow the same rule in every spelling (`sum(A)`, `A.sum`, `sum((A))`, `(A).count`). It covers `take`, `first`, `range` and `atoms` arguments, the condition and selected branch of `if`, `repeat`'s count and `reduce`'s initial accumulator. A loop's initial state is the captured call's own arguments, which keep that call's roles ([LOOP-01](#law-loop-01)). [PAR-07](#law-par-07) preserves eligible reads even in lifting positions, including arguments to Math functions, host operations and clause families.

**Qualifications**
- Slots that invoke the property (callbacks, loop steps, `f()` through a parameter) are not value consumers. Each invocation calls it afresh, and passing it to such a slot makes no demand on its VALUE ([NEED-06](#law-need-06)). [HO-04](#law-ho-04) describes invoking slots. [PROP-06](#law-prop-06) distinguishes an explicit `f()` through a parameter from callbacks and loop steps when deciding publication.

**Examples**

```katlang
A = tick() * 10
Two(v) = v + v
A, sum(A), A.sum, if(true, A, 0), A.string, Two(A), A.Two, A[0], [A, A]
```
⇒ `S[10, 10, 10, 10, '10', 20, 20, 10, L[10, 10]]`

All four uses share one evaluation of `Data`. `Data = randomInt(1, 10), randomInt(1, 10), randomInt(1, 10)` / `Stats(xs) = xs.sum, xs.max` / `Data, Data.sum, Data.max, Stats(Data)` is `S[S[9, 1, 2], 12, 9, S[12, 9]]`.

`A = tick()` / `Call0(f) = f()` / `Apply(f) = f + 1` / `Call0(A), Call0(A), Apply(A), A` is `S[1, 2, 2, 1]`. Each `f()` is fresh. The first call establishes `A`'s empty entry ([PROP-06](#law-prop-06)).

<a id="law-prop-06"></a>

### PROP-06 — Only property-style reads reuse the entry: an explicit call invokes afresh and never reads or replaces it, a zero-supply call may only establish an empty one, and freshness is local

- An **explicit call** (`A()`, `Obj.A()`, `(Obj.A)()`, an opened `A()`, any call with arguments `F(args)`, every invocation made by an invoking slot) invokes the selected callable afresh. It never reads or replaces the callee's entry.
- A call's **publication origin**, when it has one, is the target property binding whose [entry](#law-prop-04) the call may establish. For [aliases](#law-fwd-03) follow the binding where the target was resolved. A supplied transparent reference keeps the original caller's binding. A carrier uses the target selected on invocation ([FWD-04](#law-fwd-04), [NEED-10](#law-need-10)).
- A property invocation **qualifies** when it has a publication origin, its effective supply after formation is empty and its callee accepts zero supplied arguments. The binding can be reached through a name, a structural or grouped path, a parameter's supplied cell, a selected member, a captured callee cell or an inline forwarding carrier.
- A qualifying call such as `A()` runs afresh. It can fill an empty entry only if it is the [owning evaluation](#law-prop-09) and succeeds.
- A qualifying invocation never obtains its result from an established entry. A failing invocation propagates its own failure, even when an entry exists.
- A call with supplied arguments, a builtin, host-operation or Math-member call, an anonymous calculation block, a computed callee and a callback invocation never establish an entry.
- A loop consumes the step's rows to form state ([LOOP-03](#law-loop-03)). The step invocation neither claims nor fills the callee's entry, even with no incoming state slots ([LOOP-07](#law-loop-07)). Local properties inside the round keep their own entries under [LOOP-02](#law-loop-02).
- Freshness is local. `A()` invokes `A` afresh. Nested property reads follow their own keys and the ordinary rules for first demand, re-entry and reuse (PROP-08, PROP-09).
- A fresh invocation of a property can create a new call reference even without a host operation, tick or random draw. With `R = Capture(F(1))` as in [CR-3](#law-cr-3), `R == R, R == R()` gives `S[true, false]`.

**Qualifications**
- An explicit spread that contributes no items leaves the supply empty. One unspread `()` or `[]` supplies one item.
- When the owning evaluation is a call, it publishes that execution's property-level result on success, the result a read would publish. Its caller receives the result at the ordinary call boundary.
- Through either kind of alias ([FWD-03](#law-fwd-03)), apply the publication conditions above to the target binding. A supplied transparent reference preserves this binding through the original argument's cell ([FWD-04](#law-fwd-04)).
- A carrier written inline publishes exactly as the same carrier under a name (owner decision of 2026-12-16, Option B): `Call0({ A })` and, with `B = { A }`, `Call0(B)` are the same call of `A`. The inline carrier supplies no separate publication binding ([FWD-03](#law-fwd-03)). Passing the carrier, projecting the carrier itself and identifying the publication origin from the resolved route evaluate nothing and establish no entry. Resolving a runtime route can demand a prerequisite ([NEED-06](#law-need-06)).
- An anonymous calculation block is any other inline block (FWD-03 decides which block is a carrier). It names no binding, so its call establishes nothing for the block. A property that its rows read follows that property's own rules.
- A runtime reference whose target has a callable identity behaves the same way. A value-only runtime reference has nothing to invoke: its zero-supply call answers its binding cell's one value, never a rerun, and publishes nothing ([FWD-04](#law-fwd-04)).
- An explicit deconstruction-target call `a()` freshly invokes the projection wrapper. It never reads the target's entry. A successful call that owns the empty entry establishes it. The wrapper reads the shared source under [VAR-06](#law-var-06) and [PROP-08](#law-prop-08).
- A parameterless owner called explicitly binds a fresh activation, with fresh bindings for its inner properties, including those that read no enclosing input ([PROP-08](#law-prop-08)). They run only on demand. For example, `B = { T = tick() ⏎ T + T }` / `B, B(), B(), B` is `S[2, 4, 6, 2]`. This holds however the zero-supply call is reached, a META `R.Algorithm()` from a root row included. A property-style read of the owner instead inherits its declaring activation (PROP-08), so for a `B` whose formula reads its member `V` as below, `B + B.V` evaluates `V` once and `B() + B.V` evaluates it twice.
- An entry that such a call establishes holds the call's output (Q-83). A later bare read returns that output. A structural read of a member in the declaring invocation (`B.V` in the call of `F` that declares `B`) reads the declaring invocation's own value, which every such read there shares, so it can differ from the output (the example below). Publishing the call's output publishes none of the call's local entries into the declaring invocation, and another call of `F`, even with the same argument, is a new owning invocation (PROP-08).
- A forwarding carrier starts no invocation of its own. `B() + B.V` evaluates `V` once when `V` is its forwarding target. If the carrier's row reads a helper to select a target, the helper keeps its declaring binding's entry even outside a call ([PROP-08](#law-prop-08)). Each explicit call invokes the selected target afresh. An explicit call of the helper also runs afresh.

**Examples**

```katlang
A = tick()
A(), A, A(), A
```
⇒ `S[1, 1, 2, 1]`

The first `A()` finds the entry empty and establishes `1`, both reads reuse it, and the second `A()` is fresh and replaces nothing. Grouping changes nothing ([DOT-09](#law-dot-09)): `Box = { public V = tick() }` / `(Box.V)(), Box.V` is `S[1, 1]`.

Freshness is local, and a reference is its target: `A = tick()` / `B = A, A` / `B(), B(), A` is `S[S[1, 1], S[1, 1], 1]` after one tick. `A = tock + 0` / `A, A(), tock, tock()` is `S[1, 1, 1, 2]`: `A()` re-runs the formula, whose `tock` read hits that entry. `A = tock` / `A(), A, tock` is `S[1, 2, 2]`: `A()` is `tock`'s own fresh call, which establishes nothing, and `A` and `tock` then share one read. Calls with arguments are never memoized: `F(x) = x + tick()` / `F(0), F(0)` is `S[1, 2]`.

For an ordinary constant result the two forms give the same value. `A = 1, 2` / `Cnt(*xs) = xs.count` / `A, A(), Cnt(A), Cnt(A())` is `S[S[1, 2], S[1, 2], 1, 1]`.

Aliases publish under their target: `P = tick()` / `A = P` / `B = { P }` / `A(), P, B(), B` is `S[1, 1, 2, 1]`, and `Capture(meta c) = c` / `Only(*xs) = tick()` / `R = Capture(Only())` / `A = R.Algorithm` / `A(), Only` is `S[1, 1]`.

An inline carrier publishes as the named one does:

```katlang
A = tick()
Call0(f) = f()
Call0({ A }), A
```
⇒ `S[1, 1]`

The call through `{ A }` is `A`'s fresh call. It establishes `A`'s empty entry, which the bare `A` reuses after one tick. The named carrier gives the same result: `A = tick()` / `B = { A }` / `Call0(f) = f()` / `Call0(B), A` is `S[1, 1]`. Each program below gives the same result when its inline block is declared under a name and passed by that name.
- Only the first call can establish the entry: `A = tick()` / `Twice0(f) = f(), f()` / `Twice0({ A }), A` is `S[S[1, 2], 1]` after two ticks.
- An established entry is never read or replaced: `A = tick()` / `Call0(f) = f()` / `A, Call0({ A }), A` is `S[1, 2, 1]`.
- A calculation block is no carrier: `A = tick()` / `Call0(f) = f()` / `Call0({ A + 10 }), A` is `S[11, 1]` after one tick. The block's call establishes nothing for the block, and its row reads `A`.
- A local target keeps its owning call through further forwarding: `Call0(f) = f()` / `Forward(g) = Call0(g)` / `F(x) = { L = x * 100 + tick() ⏎ Forward({ L }), L }` / `F(1), F(2), F(1)` is `S[S[101, 101], S[202, 202], S[103, 103]]` after three ticks.
- A supplied argument establishes nothing: `Only(*xs) = tick()` / `Call1(f) = f(5)` / `Call1({ Only }), Only` is `S[1, 2]`.

The [property-cache cases](../../conformance/features/property-cache.json) include these examples under `cache-inline-carrier-*`, `cache-named-carrier-*` and `cache-anonymous-calculation-block-has-no-publication-binding`. [ExplicitCallPublicationTests](../../dotnet/tests/KatLang.Tests/ExplicitCallPublicationTests.cs) runs each inline program, with the host operation `tock()` in place of `tick()`, beside its named counterpart on six routes.

A target call shares the cached right-hand side: `a, b = tick(), tick()` / `a, b, a, b, a()` is `S[1, 2, 1, 2, 1]`. [VAR-06](#law-var-06) compares target calls with an ordinary property's calls.

An explicit call of an owner is a fresh activation:

```katlang
F(x) = {
  Inner = {
    P = x + tick()
    P, P
  }
  Inner, Inner, Inner()
}
F(0)
```
⇒ `S[S[1, 1], S[1, 1], S[2, 2]]`

A call establishes its output, and its locals stay its own (Q-83). The first `B.V` establishes `1` for `V` in this call of `F`. The fresh `B()` obtains `2` from its own `V` and establishes `2` for `B`. The bare `B` reads `2`, and the final `B.V` still reads `1`:

```katlang
F(k) = {
  B = {
    V = k + tick()
    V + 0
  }
  B.V, B(), B, B.V
}
F(0)
```
⇒ `S[1, 2, 2, 1]`

[ParameterlessOwnerEntryContextTests](../../dotnet/tests/KatLang.Tests/ParameterlessOwnerEntryContextTests.cs) and the [Lean guard](../../lean/CoreTests/PropertyCacheConsumers.lean) in § Q83 pin this example. The [property-cache cases](../../conformance/features/property-cache.json) cover the same program (`cache-member-first-explicit-owner-call-keeps-its-locals`) and its call-first and carrier controls.

The call-first order is the canonical case `hunt-cache-explicit-owner-call-binds-fresh-activation`: `F(y) = { O = { public V = y * 0 + tick() ⏎ V + 0 } ⏎ O(), O, O.V }` / `F(1)` is `S[1, 1, 2]`, since `O()` establishes `O`'s entry from its own `V` and `O.V` then evaluates `V` in the declaring invocation. With `V` as the lone row, `B` is a structural forwarding carrier of `V` ([FWD-03](#law-fwd-03)), and `B(), B, B.V` gives `S[1, 1, 1]`: `B()` is `V`'s fresh call at `B`'s declaring activation, and it establishes the entry that the bare `B` and `B.V` read (the canonical case `hunt-cache-carrier-call-uses-declaring-activation`).

<a id="law-prop-07"></a>

### PROP-07 — Cache identity is the resolved binding, never the spelling or the access path

- In source the **property-entry key** identifies the resolved property binding by its declaration, declaring scope and [owning invocation](#law-prop-08), with the run as fallback. Two reads of a cacheable property share an entry exactly when their keys agree.
- A read of one binding shares its entry whether it is spelled lexically (`V`), structurally (`M.V`, `o.V` through a parameter bound to the container) or through `open`, and whichever spelling reads first. This includes a forwarding row reading its own `H` and a consumer reading `f.H` through the same carrier ([FWD-04](#law-fwd-04)).
- A shadowing declaration is a different binding with its own entry. Two separately written declarations are different bindings, even when their names and bodies are textually identical.
- For the target read in [FWD-03](#law-fwd-03), identify the binding by the target's owner and activation.
- A loaded module is one declaration per canonical URL per program (MOD-09), so every path to a member reaches the same declaration, subject to the same owning-invocation rule, while a property holding the module is a binding of its own.

**Qualifications**
- This key governs reuse on the value channel. See [ALG-07](#law-alg-07) and [DOT-09](#law-dot-09) for callable identity and [CR-3](#law-cr-3) for call reference equality.
- *Host contract (FORMAL-08).* A property declared in a host-built scope with no evaluator owner, such as the parent an opened inline block keeps or the head of a dotted open target, is owned by that scope object, compared by reference. Every such host level on a declaring chain counts by reference too, an empty or opens-only level and any ancestor included. Record-equal or `with`-copied host scopes are therefore different owners, and a host level never equals an evaluator-owned one. Rebuilt evaluator-owned levels keep their structural identity, so equivalent rebuilt owners share an entry. Lean represents host-object identity by one supplied token per object, an input contract it checks for consistency but cannot derive. No ordinary source program reaches these scopes.

**Examples**

```katlang
open M
M = {
  public V = tick()
}
Get(o) = o.V
V, M.V, Get(M), V.string
```
⇒ `S[1, 1, 1, '1']`

Shadowing:

```katlang
A = tick()
Inner = {
  A = tick()
  A, A
}
A, Inner, A
```
⇒ `S[1, S[2, 2], 1]`

Identical text, distinct declarations:

```katlang
F(x) = {
  P = tick()
  P + x
}
G(x) = {
  P = tick()
  P + x
}
F.P, G.P, F.P, G.P
```
⇒ `S[1, 2, 1, 2]`

Read from outside every call, each declaration has its own run-scoped entry. (Inside calls the two are distinct too, and every call has its own: `F(0), G(0), F(0), G(0)` is `S[1, 2, 3, 4]`, PROP-08.)

<a id="law-prop-08"></a>

### PROP-08 — Storage follows the declaring binding and its owning invocation: every actual call of an owner has fresh inner bindings, reads in one call share them, and an exported binding no call owns is one value per run; exposure decides accessibility and cache scope

- The **owning invocation** is the nearest [actual call](#call--calls-argument-binding-and-parameters) on the property's declaring chain. Its locals determine which binding and lifetime a read reaches. Where there is no such call the run owns the binding. Skip activations recorded by property-style reads.
- Every actual call of an owner has fresh bindings for the properties and runtime aliases declared under it, whether their definitions use the call's arguments or are self-contained.
- Reads inside one owning invocation share its entry, whoever reads: the owner's own rows, a callback, a helper, an opened name, a structural path. The name `A` and the path `F.A` are one binding when they resolve to the same active one. No consumer gives a binding another lifetime.
- A declaring chain no actual call entered — a root or module property, a member read from OUTSIDE its owner's call — has the separate run-scoped binding: one entry per run per declaring scope, which no call supplies and no call replaces. Outside every call an explicit `F.A()` is fresh, may establish the empty outside entry and never reads or replaces an established one (PROP-06).
- An exported property differs from a local-only one in accessibility and cache scope: it may be read from outside its owner's call, where it is the run-scoped binding, and its key names its owning invocation, or the run where no call owns the declaring chain. A local-only property keeps its declaring binding context and its access requirements (below; RES-08).
- A local-only property reads an input that an enclosing owner's call binds: a captured parameter or a clause-branch binder of an enclosing owner, directly or transitively. It has one entry per activation of its declaring owner, taken from that owner's retained activation and never from the consumer's context.
- Consumers nested inside that activation (calls, callbacks, loops, builtins, `.string`) share the entry. Two actual calls of that owner never share a local entry, even when their argument values are equal, and a recursive call never reuses its caller's local entry.
- On a property-style read of a parameterless owner, the recorded binding context comes from the nearest activated level of its declaring chain. If none exists (as at the root or in an unactivated host-built scope), use the context entering the calculation. For an exported calculation this is its own fresh context, never the outside reader's. A local-only calculation enters with the access context.
- So a callback, helper, loop step, branch or `R.Invoke()` that reads the owner, and the owner's structural (`B.V`) or opened (`V`) members, select one entry in either order (PROP-07).
- A property-style read of a collecting-only owner (`Only(*xs)`) also inherits the declaring context. The ordinary binder binds `xs` to an empty slice, so its value is exactly `[]` and it shadows any outer `xs`. The read records the same context as a parameterless owner would. When no declaring level is activated, use the entering context from before the empty binding. A block evaluated for its value inherits that identity. Its output and a structural read through a parameter share the same member entry in either order (PROP-07).
- Eligibility is the binder's actual cardinality: `Fix(x, *xs)` and a grouped `Grp((*xs))` still refuse the empty supply.
- An explicit call of the owner (`B()`, `Only()`, `Only(1, 2)`, a META `R.Algorithm()`, a qualifying invocation of PROP-06) binds a fresh activation whose locals are its own. Every call binding boundary is a fresh activation, however many cells it binds.
- The classification is the front end's static dependency summary, which Lean specifies for elaborated source (`deriveExposure`, RES-08, Q-59), and both evaluators enforce the classification they receive. A syntactically present but dead read of an owner's parameter therefore makes the property local-only: inaccessible from outside its owner's call. It does not change how often a call evaluates it.
- A calculation reads what it lexically reaches. Every calculation of a binding — a property-style read's miss, a re-entrant calculation (Q-37), a qualifying zero-supply invocation (PROP-06), the row of a runtime-alias binding cell — runs under the binding's key. It reads a captured parameter through its lexical owner's activation, a member through RES-08's one check, and a callable or value through the chain it carries. When the lexical owner of a captured parameter has no activation on the declaring chain determined by [RES-08](#law-res-08) at the reading site — it is static, reached by navigation from outside its call — every executed operation on the written parameter is refused with `UnknownName`: its value read, a call through it, and its direct transport as a supplied argument, which fails while the supply is formed even when the callee ignores the argument. It never falls back to a caller's bindings.
- A structural carrier owned by a call uses the declaring binding context for its row, even when its own property is exported ([FWD-04](#law-fwd-04)). A local-only carrier also uses the nearest declaring activation's identity when no call owns it. In particular, a bare `Coll` with a collecting parameter activates that level. In both cases the row starts with empty inherited tiers. Its local member reads share entries with structural reads in either order. Separate owner calls have separate entries, including recursive calls and calls with equal arguments.
- An exported calculation inherits nothing from its reader (owner decision of 2026-12-12, option B with B1 (ii)): it starts with no inherited need cell, no value and a fresh binding context, minted as at every binding boundary, here one that binds nothing. A name no level of its chain binds therefore finds nothing (`UnknownName`), and a key computed inside it on a declaring chain with no activated level names that fresh context, never the reader's. Its call stack, head scope and lexical activations are the reader's: a captured parameter is read through the activation its lexical owner has on the chain that reached the property, and is `UnknownName` where that chain has none. The row of a run-owned forwarding carrier — named exported, inline or loaded module root — starts in the same way and inherits any declaring binding identity for its own member reads ([FWD-04](#law-fwd-04)).
- A retained binding — a property entry or a runtime-alias binding cell — is reused by its key, whoever reads it. There is no record of a calculation's reads and no reuse judgment: no reuse is refused, no refusal names a property whose calculation was in progress, and a `LocalOnlyProperty` refusal carries no reason, so its exposure explains it (owner sub-decision B2; owner decision of 2026-12-14, option (b)). The cell of a local-only alias is established at its declaring level, whichever reader reaches it first.
- Following a call result or a returned `.Algorithm` value adds no requirement and no refusal: the callable's own chain supplies its inputs, whoever calls it (RES-08). With `Cap(meta r) = r`, `Build(z) = { G(x) = x + z ⏎ Cap(G(0)) }`, `B = Build(5).Algorithm` and `Observe = B(1) + 0`, `B(2), Observe` gives `S[7, 6]` and `Observe, B(2)` gives `S[6, 7]`. Both calls read the retained `z = 5`. With the same `Cap`, `F(y) = { G(k) = if(k == 0, y, P) ⏎ P = B(0) + 0 ⏎ Cap(G(0)) }` and `B = F(1).Algorithm`, `B(1)` is `1`: `G(1)` demands `P` inside `F(1)`, and `P`'s call `B(0)` returns into that `F(1)` and reads its `y`; with the last row `F.P`, or with `C = F(2).Algorithm` and `C(1)`, the run returns `1` too. In the tracked replay `docs/design/experiments/receiver-head/`, whose root aliases `B = F(1).Algorithm` and `A = B(0).Algorithm` lead the exported `P` and `Q` back into `F(1)`, every source answers in both engines: its witness W is `(7, [6], [6], 1, 6)`, and its controls WC1 and WC4 are `(7, [6], [6], [6], 6)` and `(7, [6], 1, [6], 6)`.
- A held member call `t.N(args)` selects `t.N` again at every execution — its value and each `Invoke()` — in the call's captured context, and a refusal there ends the call before its arguments are prepared (owner decision of 2026-12-05). No reader is detached, so every execution of one held call is decided alike: in W, the row `A(0)` executes the held `Box.Mk(5)` of `F(1)` while it completes the list `[v]`, and is admitted. `A(1)` then reads only the held call's argument count, and `Q` reads the finished item.

**Qualifications**
- A forwarding carrier starts no owning invocation. Resolve its target at the carrier's declaring activation ([FWD-03](#law-fwd-03)).
- No module member is local-only with respect to a load site ([MOD-08](#law-mod-08)): a site parameter reaches a member only as an argument, so such a dependency is a call, fresh per evaluation (PROP-06).
- Loops follow the same law: each round owns fresh step-local bindings, even for properties that read no state. Undemanded properties do no work, and later reads share the published result (LOOP-02, PROP-09).
- The accessibility of a local-only member from outside its owner is a separate rule (RES-08).
- *Host contract (FORMAL-08).* A captured parameter read requires its own lexical activation: a host-built AST that declares a parameter-reading property exported is refused where its calculation reads, calls or transports the parameter on a chain where the parameter's owner has no activation (`UnknownName`; `LocalOnlyProperty` where it reaches a local-only member outside its owner), and inside the owner's call the read takes that call's binding. An exported calculation starts with empty inherited tiers and a fresh binding context, so an exported host property that reads a name no level binds is refused (`UnknownName`) whichever row reads it first, and a key computed inside the calculation on a chain with no activated level never names a reader's binding context. A free host parameter of a local-only property can otherwise read the caller's binding: a host-built local-only property that requires a name no enclosing level declares keeps the order-dependent outcomes measured on 2026-12-13 (`(7, 7)` or `(9, 9)`, by which reader comes first), a limit of this contract that no rule covers. [Exported calculations](../design/language-rules/evaluator-and-hosting.md#exported-calculations) gives the program. The host supplies the exposure metadata, and the evaluator enforces it as supplied. A host level that names a parameter it never activates makes that parameter unavailable too. A property declared in an ownerless host-built scope follows PROP-04 to PROP-09, owned by the host scope object (PROP-07). A local-only host property has no declaring activation and keys on the access binding context.

**Examples**

```katlang
F(x) = {
  B = tick()
  B + x
}
G(x) = {
  C = tick() + x
  C + C
}
F(10), F(20), G(1), G(1)
```
⇒ `S[11, 22, 8, 10]`

`B` is exported and `C` reads `x`; each call evaluates its own either way, so equal arguments are still two entries. Read from outside every call, `B` is the run's own:

```katlang
F(x) = {
  B = tick()
  B + x
}
F(10), F.B, F(20), F.B
```
⇒ `S[11, 2, 23, 2]`

A consumer never splits the owner's entry, in either order:

```katlang
F(k) = {
  B = {
    V = k + tick()
    V + 0
  }
  [1].map{ n * 0 + B }[0] == B.V
}
F(0), tick()
```
⇒ `S[true, 2]`

A collecting-only owner reads the same way:

```katlang
F(k) = {
  Only(*xs) = {
    V = k + tick()
    V
  }
  Only == Only.V
}
F(0), tick()
```
⇒ `S[true, 2]`

A recursive activation keeps its own value:

```katlang
F(n) = {
  P = n * 10 + tick() * 0
  if(n == 0, P, P + F(n - 1))
}
F(2)
```
⇒ `30`

A dead read changes accessibility, not how often a call evaluates the property; with or without the `x` in the branch the two calls below evaluate `B` once each, and with it `F.B` from outside is `LocalOnlyProperty`:

```katlang
F(x) = {
  B = if(false, x, tick())
  B + x * 0
}
F(0), F(0)
```
⇒ `S[1, 2]`

Step-local properties, each once per iteration:

```katlang
Step(s) = {
  E = tick()
  L = s + tick()
  L + E * 0 + L * 0
}
repeat(Step(0), 3), tick()
```
⇒ `S[9, 7]`

<a id="law-prop-09"></a>

### PROP-09 — A binding's entry is created only by its outermost evaluation, and only if it succeeds; the entry is final for the run

- The **owning evaluation** is the qualifying evaluation that begins while no evaluation of the same [key](#law-prop-07) is running. It can be a property-style read that misses or a [qualifying zero-supply call](#law-prop-06) that finds the entry empty. Only the owning evaluation may publish.
- A failed property evaluation leaves the entry unchanged. If the entry was empty, a later read would evaluate again.
- While the owning evaluation runs, the key is **active**. A qualifying evaluation of the same key, a read or an invocation, directly or through other properties and calls, an explicit call's frame included, is **re-entrant**. It evaluates and returns its own, possibly intermediate, result, and it must not create, replace or otherwise affect the entry.
- When the owner completes successfully, its result becomes the entry, every later read of the binding in the run reuses it, and nothing replaces it.
- A failed owner creates no entry for its key: no same-key result computed during the failed attempt becomes the entry. The key stops being active on every exit.
- A failure of an enclosing evaluation does not roll back entries that the owning evaluations of other keys created.
- A qualifying explicit zero-supply call owns a key exactly as a read does: `A()` on an empty, inactive key is its owner, and a read or call of `A` nested inside it is re-entrant.

**Qualifications**
- Under [RUN-07](#law-run-07) no source program reads a property again after its evaluation failed, and "a failed evaluation is never stored" and "no rollback" are unobservable from source. A host can observe both through passive root-property observations for exported root properties. By [FWD-03](#law-fwd-03) a forwarding binding is never observed under its own name.
- Ownership is observable through re-entrancy. Two ordinary reads of one binding always agree. Re-entrant reads made while the owner runs are evaluations, not reads of the entry, and may return intermediate values.
- Ownership is per key: another binding, or the same binding under another owning invocation, has its own owner. When `B` is entered by a property-style read, its lexical `V` and a structural `B.V` in the same declaring context are one key, so a read through either path while that key is active is re-entrant (PROP-08).
- Within one run evaluation is serial, so the active owners are the evaluations on the current chain, and a re-entrant read never waits for its owner.

**Examples**

```katlang
A = if(tick() < 3, A + 1, 0)
A, A
```
⇒ `S[2, 2]`

The first root read owns the key. Its body reads `A` again (re-entrant, second tick), which reads `A` again (re-entrant, third tick) and returns `0`; the middle read returns `1`; the owner returns `2` and publishes it, so the second root read returns the published `2` after three ticks.

Siblings each evaluate, since neither publishes: `A = if(tick() < 3, A + A, 1)` / `A, A` is `S[3, 3]` after five ticks. Each key's owner publishes what it computed: `A = if(tick() < 3, B + 1, 0)` / `B = A + 1` / `A, A, B, B` is `S[4, 4, 3, 3]`. An explicit call owns an empty key: `A = if(tick() < 3, A + 1, 0)` / `A(), A` is `S[2, 2]`, and `A = if(tick() < 3, A() + 1, 0)` / `A(), A` is `S[2, 2]` after three ticks.

For example, under [RUN-07](#law-run-07), `B = if(tick() < 2, 1 / 0, 7)` / `K(f) = 5` / `K(B), B, B` is `DivisionByZero` after one tick. `K` never demands `B`; the first root read fails.

Ownership per key, by activation:

```katlang
F(x) = {
  P = if(x == 0, tick(), F(x - 1) + 10)
  P + P
}
F(1), tick()
```
⇒ `S[24, 2]`

One key through two spellings:

```katlang
F(k) = {
  B = {
    V = if(tick() < 3, B.V + 1, k)
    V
  }
  [0].map{ n + B }[0] + B.V
}
F(10), tick()
```
⇒ `S[24, 4]`

## BOOLCMP — Booleans, truth, comparison chains, and builtin `if`

KatLang has a Boolean value kind. Only that kind has a truth value, and Booleans and numbers never convert into each other. The six comparison operators share one tier and form **chains** whose meaning is the conjunction of adjacent links. A chain evaluates every operand exactly once, left to right, goes on past a `false` link and stops at the first error. `==`/`!=` is total structural equality, while ordering is defined only on numeric scalars. Builtin `if` is the language's one lazy selector: it demands its Boolean condition, then only the selected branch. `and` and `or` evaluate their right operand only when their left operand does not decide the result (BOOL-04).

<a id="law-bool-01"></a>

### BOOL-01 — `true`/`false` are a scalar kind of their own, written only as reserved literals, with no Boolean-specific structural rules

- `true` and `false` are the two values of the Boolean kind, a scalar kind distinct from numbers, strings, sequence values and list values.
- Booleans are written only as the reserved literals `true`/`false` (SYN-01). In clause heads they are literal patterns (PAT-05).
- Booleans come from the literals, comparison chains (CMP-01), `and`/`or`/`xor`/`not` (BOOL-04) and `contains`. Host operations may also return them.
- Apart from their kind, Booleans obey the structural rules of every other scalar. There is no Boolean-specific rule for normalization, sequencing, lists, binding, collecting, callbacks, caching or selection.
- A Boolean displays as lowercase `true`/`false`.

**Qualifications**
- `true = 1` followed by a row `2` is the front-end `UnexpectedToken`: a reserved literal cannot be declared, shadowed or inferred as an implicit parameter. In `G = true and x` only `x` becomes a parameter, so `G(false), G(true)` is `S[false, true]`.
- `(true)` is `true` by redundant grouping (SYN-06). `[true]` is a one-element list, not a Boolean (SEQ-01).
- The list of all value kinds is VAL-01.

**Examples**

```katlang
F(true) = 'yes'
F(false) = 'no'
F(1) = 'one'
F(1 < 2), F(false), F(1), true == 1, [true, 1], (true), count((true, false))
```
⇒ `S['yes', 'no', 'one', false, L[true, 1], true, 2]`

<a id="law-bool-02"></a>

### BOOL-02 — Only a Boolean has a truth value

- Every position that needs a condition reads the one Boolean view, which accepts a Boolean value and nothing else. The positions are the builtin `if` condition, each `filter` predicate result, the `while` continuation flag (the step's last output), every operand of `not` and `xor`, the left operand of `and` and `or`, and their right operand when it is evaluated (BOOL-04).
- Everything else is rejected with `TypeMismatch`: numbers (0, nonzero, NaN), strings, `()`, lists (`[true]` included) and multi-item sequence values (`(true, true)` and `(true, ())` included).
- There is no 0/nonzero truth, no first-atom flattening and no truth for collections. A predicate or flag must be exactly one Boolean value.

**Qualifications**
- In `lean/KatLang.lean`, `Result.asBool?` also reads a redundant singleton sequence around a Boolean as that Boolean. That clause is defensive: it serves values built directly. Every operand a public run of the Lean evaluator hands to the truth view is canonical ([VAL-03](#law-val-03)), so an operand with a truth value is that Boolean itself ([ledger row E-40](../design/formal-correspondence-ledger.md#evaluator-and-heap)).
- `(true)` is accepted because it is the same node as `true`.
- Where the flag sits and what `while` returns is LOOP-06. The callback shape of `filter` is HO-02 and HO-03.

**Examples**

```katlang
Sign(x) = if(x < 0, 'negative', 'non-negative')
Sign(-2), Sign(0), range(1, 6).filter{x mod 2 == 0}
```
⇒ `S['negative', 'non-negative', L[2, 4, 6]]`

Each of these is a `TypeMismatch`: `if(1, 10, 20)`, `if([true], 10, 20)`, `if((), 1, 2)`, `if('true', 1, 2)`, `range(1, 4).filter{x mod 2}`, `not 0`, `if(sqrt(-1), 1, 2)`, and `Step(x) = x - 1` / `Step(3).while` (the flag is the number 2). With `P(x) = true, true`, `range(1, 3).filter(P)` is a `TypeMismatch` too, because the result is a two-item sequence.

<a id="law-bool-03"></a>

### BOOL-03 — A Boolean is never a number: no numeric projection, no implicit conversion

- Booleans and numbers never convert implicitly in either direction ([BOOL-02](#law-bool-02)). Write `if(b, 1, 0)` or `x != 0` for explicit conversions.
- Numeric consumers reject Booleans with `TypeMismatch`. This covers arithmetic (including unary `-`), ordered comparisons, Math arguments, `range` bounds and `take`, `skip` and `repeat` counts ([OP-04](#law-op-04), [CMP-04](#law-cmp-04)). It also covers each item of `sum`, `avg`, `min`, `max`, `order` and `orderDesc` ([COLL-05](#law-coll-05)).
- Booleans display as `true` or `false` ([BOOL-01](#law-bool-01)). The language has no Boolean-to-text conversion. `true.string` gives `TypeMismatch` ([DOT-08](#law-dot-08)).

**Qualifications**

- Equality is total. `true == 1` is `false` ([CMP-03](#law-cmp-03)). `count` counts Boolean items ([COLL-03](#law-coll-03)) and `atoms` omits them ([COLL-10](#law-coll-10)).

**Examples**

```katlang
ToNum(b) = if(b, 1, 0)
sum(map([3 > 1, 2 > 5, true], ToNum)), atoms((true, 1, [2, false])), count((true, false, 1))
```
⇒ `S[2, L[1, 2], 3]`

`true + 1`, `-true`, `true < false`, `range(1, true)`, `sqrt(true)`, `sum((1, true))`, `max((true, 1))`, `take((1, 2, 3), true)` and, with `Inc(x) = x + 1`, `Inc(0).repeat(true)` are all `TypeMismatch`. So is `Flag.string` for `Flag = 3 > 2`.

<a id="law-bool-04"></a>

### BOOL-04 — `and` and `or` evaluate their right operand only when their Boolean left operand does not decide; `xor` evaluates both operands, left to right, before validating either; `not` takes one Boolean

- **`and` and `or`** (issue #202). The left operand is evaluated once and must be a Boolean (BOOL-02). Its failure, or its rejection, is the expression's outcome before any work on the right operand.
- When the left operand decides the operator — `false and _` is `false`, `true or _` is `true` — that Boolean is the result and the right operand is not evaluated: it runs no effect, draw or host call, raises no failure, is never checked for a Boolean, charges nothing, and demands no parameter or property that only it reads.
- Otherwise the right operand is evaluated once and must be a Boolean, and it is the result.
- **`xor`** needs both operands. It evaluates the left and then the right operand, and only then requires the left and then the right one to be a Boolean, so an error while evaluating its right operand takes precedence over a non-Boolean left one (OP-03).
- **`not`** evaluates its operand, which must be a Boolean.
- Every result is a Boolean. Only evaluation skips: both operands of each binary logical operator are parsed, resolved and elaborated as written, so a skipped operand still takes part in parameter inference, forwarding and lifting, and still reports its front-end errors (NEED-05).

**Qualifications**
- The short circuit belongs to `and` and `or` only. Arithmetic operators never short-circuit (OP-03), a comparison chain evaluates every operand past a `false` link (CMP-02), and builtin `if` stays the one lazy selector (BOOL-05). A guard can be written with `and` as well as with `if`: `Safe(n, d) = d != 0 and n / d > 1` never divides by zero.
- A loop step short-circuits like any other code: `Step(s) = s + 1, s < 5 and 60 / (5 - s) > 0` / `while(Step(0))` is `5`, and with `60 / (4 - s)` it is `DivisionByZero`.
- Where `not` sits on the precedence ladder and the parse error for a misplaced `not` are OP-01 and OP-02. `()` is never an operator identity (OP-04, VAL-04); as an evaluated logical operand it is a non-Boolean rejected by BOOL-02.

**Examples**

```katlang
false and tick() == 1, true or tick() == 1, tick()
```
⇒ `S[false, true, 1]`

Neither right operand runs, so the last row takes the run's first tick. `tick() == 1 and tick() == 9 and tick() == 3, tick()` is `S[false, 3]`: the chain stops at its first `false`. `true xor tick() == 1, tick()` is `S[false, 2]`: `xor` evaluates its right operand whatever the left one is.

`Safe(n, d) = d != 0 and n / d > 1` / `Safe(10, 0), Safe(10, 2)` is `S[false, true]`. `false and 1 / 0 > 0` is `false` and `true or 1 / 0 > 0` is `true`, while `true and 1 / 0 > 0` and `false or 1 / 0 > 0` are `DivisionByZero`. A parameter that only a skipped operand reads is never demanded: `F(a, b) = a and b` / `F(false, 1 / 0 > 0)` is `false`, and with `or` in place of `and` it is `DivisionByZero`.

The left operand is judged first: `1 and 1 / 0 > 0` is `TypeMismatch` and the division never runs, while `1 / 0 > 0 and 1` is `DivisionByZero`. `1 and true`, `true and 1` and `'x' and true` are `TypeMismatch`, naming the left, the right and the left operand respectively, while `false and 1`, `true or 'x'` and `false and ()` are `false`, `true` and `false`: a skipped operand's kind is never checked. `false xor 1 / 0 > 0` is `DivisionByZero`, and `true xor 1` is `TypeMismatch`. `F = false and missing` makes `missing` a parameter of `F`, and `F(x) = false and missing` / `F(1)` is `UndeclaredIdentifier`.

<a id="law-bool-05"></a>

### BOOL-05 — Builtin `if` demands its Boolean condition first, then exactly the selected branch; the unselected branch is never demanded

When the name resolves to the prelude builtin `if(condition, whenTrue, whenFalse)`:

- Supply formation precedes the three-argument check (CALL-02, CALL-03). A wrong-arity `if` demands no supplied cell. `if(trace(true), trace(1))` is `ArityMismatch` with no host trace. For spread effects even on a wrong count see [SUP-02](#law-sup-02).
- The condition is demanded as a value and must be a Boolean (BOOL-02). It is always demanded, through a wrapper too.
- The builtin demands exactly the selected branch as a value. It makes no demand on the unselected slot and invokes no callable there.
- The result is the selected value as ONE value (VAL-06): with `X = 1, 2, 3`, `if(true, X, 0), if(true, X, 0)*` is `S[S[1, 2, 3], 1, 2, 3]`.
- The rule belongs to the resolved builtin identity and holds for every spelling that reaches it: `if(c, t, e)`, `c.if(t, e)`, an alias of `if`, and a parameter bound to `if` and called with written arguments.

**Qualifications**
- Spreads precede demand of the condition. A branch received through [NEED-07](#law-need-07) or [CR-11](#law-cr-11) can stay undemanded. Compare ordinary spreads under [SUP-02](#law-sup-02). For example, `A = trace(7)` / `if(trace(false), A*, 9)` is `9` after `trace(7), trace(false)`, and `T = true, 10, trace(20)` / `if(T*)` is `10` after `trace(20)`. A non-spread slot beside a spread stays lazy: with `A = true, trace(1)`, `if(A*, trace(2))` is `1` and `trace(2)` never runs.
- A wrapper keeps the selection, because its parameters are suspended computations passed on unevaluated: `MyIf(c, t, e) = if(c, t, e)` / `MyIf(true, trace(1), trace(2))` traces only `trace(1)`. `Apply3(f, a, b, c) = f(a, b, c)` / `Apply3(if, true, 10, 1 / 0)` is `10`.
- Shadowing `if` replaces the rule with the user callee's own demands: `if(a, b, c) = b + c` / `if(true, 1, 1 / 0)` is `DivisionByZero`, while `if(a, b, c) = b` demands only `b`. A clause family selects by inspection: `Choose(true, yes, no) = yes` / `Choose(false, yes, no) = no` / `Choose(true, trace(1), trace(2) / 0)` is `1` after `trace(1)`.
- A zero-argument value demand (CALL-05) applies only to the selected slot. With `Inc(x) = x + 1`, `K(z) = if(false, Inc, 7), if(true, 7, Inc)` / `K(0)` is `S[7, 7]`, while `K2(z) = if(true, Inc, 7)` / `K2(0)` is `ArityMismatch`. The same rows at the program root are formulas that lift `Inc` (PAR-07) and give `UnresolvedImplicitParams`.
- Laziness covers value demand, not name resolution. A written name that reaches an open level with two providers is `AmbiguousOpen` whether or not its slot is selected (RES).
- A named zero-parameter property in a slot is read through the run cache (PROP-05, PROP-06): `A = tick()` / `A, if(true, A, 0), if(false, 0, A), A()` is `S[1, 1, 1, 2]`.
- Other lazy builtin slots (loop steps, `atoms`/`range` arity after supply formation and before slot demand) belong to LOOP, COLL and CALL.

**Examples**

```katlang
SafeDivide(n, d) = if(d == 0, 0, n / d)
SafeDivide(10, 4), SafeDivide(1, 0), if(trace(false), trace(1), trace(2))
```
⇒ `S[2.5, 0, 2]`

The host log is `trace(false), trace(2)`.

<a id="law-cmp-01"></a>

### CMP-01 — The six comparison operators form one chain of adjacent links; a chain is one Boolean, `true` iff every link holds; parentheses end a chain

- `<`, `>`, `<=`, `>=`, `==` and `!=` share one precedence tier.
- Consecutive unparenthesized comparison operators at one syntactic level form ONE chain `e0 op1 e1 op2 e2 … opn en`, meaning the conjunction of the adjacent links `e(i-1) opi ei`. Its value is a single Boolean, `true` iff every link holds.
- Operators mix freely, and `!=` constrains adjacent pairs only (`1 != 2 != 1` is `true`).
- A parenthesized comparison is an ordinary operand and never merges into an enclosing chain: `(a < b) == c` compares a Boolean, and `a < (b == c)` orders against a Boolean.
- A chain's running Boolean never becomes the operand of its next link, so the C-style left-associative reading exists only through written parentheses.

**Qualifications**
- `1 < 2` followed on the next line by `== true` is one chain (SYN-08): its links are `1 < 2` and `2 == true`, so the value is `false`.
- A spread is never a chain operand: `A* == A*` is the parse failure `MisplacedSpread` (SUP-05).
- `not` negates the whole chain, and arithmetic binds inside operands (OP-01, OP-02).

**Examples**

```katlang
1 < 2 < 3, 1 != 2 != 1, 1 == 1 == 1, 1 < 2 == true, (1 < 2) == true, 3 < 2 < 1, 1 == 1 < 2
```
⇒ `S[true, true, true, false, true, false, true]`

`IsTeen = 13 <= age <= 19` / `IsTeen(15), IsTeen(21)` is `S[true, false]`. `1 < (2 == 2)` is `TypeMismatch`. `not 1 < 2 < 3, 1 < 2 < 3 and 4 < 5, 1 + 1 < 3 * 1 <= 4 - 1` is `S[false, true, true]`.

<a id="law-cmp-02"></a>

### CMP-02 — A chain evaluates every operand exactly once, left to right and incrementally; a `false` link never stops it; the first error does

- A chain evaluates `e0`. Then, for each link in written order, it evaluates that link's operand once and immediately applies the link to the previous operand's value and the new value.
- Every operand is evaluated exactly once. The chain is never re-read as `a < b and b < c`.
- A `false` link does not stop the chain: every later operand is still evaluated and every later link applied.
- The first error, whether an operand's evaluation or a link's rejection, ends the chain, and no later operand is evaluated.

**Qualifications**
- Resource-limit errors and host cancellation also end a chain (RUN-03).

**Examples**

```katlang
trace(1) < trace(3) < trace(2) < trace(5)
```
⇒ `false`

The host log is `trace(1), trace(3), trace(2), trace(5)`: every operand once, even after the false link `3 < 2`. `0 < tick() < 2, tick()` is `S[true, 2]`, so the middle operand is read once. `trace(3) < trace(2) < trace(true)` is `TypeMismatch` at the link `2 < true`, after all three traces. `trace(1) < trace(true) < trace(5)` is `TypeMismatch` after `trace(1), trace(true)`, and `5` is never evaluated. `3 < 2 < 1 / 0` is `DivisionByZero`. In `trace(1 / 0) < trace(true) < trace(1)` the first operand's error wins and nothing is traced.

A loop step agrees: `W(n) = n + 1, 0 <= trace(n) < 3` / `W(0).while` is `3`, with `trace(0)` to `trace(3)` once each. So does a `filter` predicate that feeds `count`: `range(1, 5).filter{1 < trace(x) < 4}.count` is `2`, tracing each of 1 to 5 once.

<a id="law-cmp-03"></a>

### CMP-03 — `==` and `!=` are total, kind-exact structural equality over every value

- `a == b` is defined for every pair of values and never raises an error of its own. `!=` is its negation.
- Two values are equal when they are the same kind and structurally equal:
  - numbers by numeric value ([CMP-05](#law-cmp-05) on the runtime tier);
  - strings by exact ordinal text;
  - Booleans by value;
  - sequence values and list values by length plus pairwise equality, recursively, with the kind checked at every level;
  - call references exactly when they denote the same invocation plan, and an argument view only equals the same plan's view, never its reference (`R == R.Arguments` is `false`).
- Values of different kinds are simply unequal: a Boolean never equals a number, a list never equals a sequence, and `[] != ()`.
- Equality compares canonical values: redundant grouping has already normalized (`(7) == 7`, `(()) == ()`). It never opens a value; there is no element-wise comparison.
- [VAL-11](#law-val-11) specifies which consumers share this relation. For the extra emitted-count check on repeated names see [NEED-04](#law-need-04).
- Equality obtains both operands, left first. A failing item aborts construction even where earlier items already differ. `[1, 1 / 0] == [2, 3]` is `DivisionByZero`, and `[trace(1)] == [trace(2)]` is `false` after `[trace(1), trace(2)]`.

**Qualifications**
- Only values can be compared. `A = {}` / `A == ()` is `MissingOutput`, because `{}` has no output (VAL-05). `A* == A*` is the parse failure `MisplacedSpread` (SUP-05), while the grouped `(A*) == A` is `true` for `A = 1, 2` and `false` for `A = [1, 2]` because capture produces a sequence (SUP-06).
- In C# the structural and long-string work of an equality is charged as host resource policy and observes host cancellation ([RUN-03](#law-run-03)). A refused charge never counts as inequality.

**Examples**

```katlang
(1, (2, 3)) == (1, (2, 3)), [1, 2] == (1, 2), [7] == 7, (7) == 7, true == 1, 'a' == 1, () == (()), [] == (), 'a' != 'A', [[1], 2] == [[1], 2]
```
⇒ `S[true, false, false, true, false, false, true, false, true, true]`

`[1, 2].contains(2)` is `true`, and `distinct((1, (1), [1], true, 1))` is `L[1, L[1], true]`.

<a id="law-cmp-04"></a>

### CMP-04 — Ordering (`<`, `>`, `<=`, `>=`) is defined only between numeric scalars

- An ordering link requires both operands to be numeric scalars.
- Each of these is a `TypeMismatch`: a string operand, a Boolean, `()`, a multi-item sequence value, and a list value (`[1]` included).
- No other value kind is ordered: there is no Boolean order (`false < true` is an error), no string order, and no structural or lexicographic order on collections.

**Qualifications**
- `order`/`orderDesc` sort stably under a separate relation, COLL-06's total preorder. `min`/`max` use IEEE minimum/maximum (OP-13).

**Examples**

```katlang
2 < 3, -1 >= -1, 0.5 <= 1 / 2, 10 > 9.99
```
⇒ `S[true, true, true, true]`

`'a' < 'b'`, `'a' < 1`, `(1, 2) < (1, 3)`, `() < 1`, `[1] < 2` and `false < true` are `TypeMismatch`.

<a id="law-cmp-05"></a>

### CMP-05 — On the Decimal128 runtime tier, numeric equality is value equality — representation is not part of it — while ordering is IEEE

*C#-only by design.*

- Number leaves compare with `Decimal128.Equals` value semantics, so `==` is a reflexive equivalence relation: NaN equals NaN, `-0 == 0`, and quantum (trailing zeros) is ignored (`1 == 1.0 == 1.00`).
- The ordering operators follow IEEE: every ordering comparison involving NaN is `false`, and `-0 < 0` is `false`.
- Consequently `N == N` is `true` while `N <= N` is `false` for a NaN `N`. For consumers of equality see [VAL-11](#law-val-11).
- [VAL-11](#law-val-11) governs the representation a value carries. See [OP-14](#law-op-14) for what `.string` can reveal.

**Qualifications**
- Lean's `Int` numbers have no NaN, no signed zero and no quantum, so on the exact-integer tier CMP-03 alone applies (FORMAL-04).
- `order` uses a third relation (COLL-06). `min`/`max` decide `-0`/`0` by sign, while `==` does not (OP-13).

**Examples**

```katlang
N = (-2) ^ 0.5
M = (-3) ^ 0.5
N, N == M, N != M, N < M, N >= M, N <= N, 0 == -0, -0 < 0, 1.0 == 1.00, [N] == [M]
```
⇒ `S[NaN, true, false, false, false, false, true, false, true, true]`

The two NaNs are computed independently, so the result does not come from reference identity.

## OP — Operators and numerics

This section covers how operator expressions group, the order in which their operands are evaluated, the operand kinds they accept, what a number is, and the text a number converts to. In the runtime a number is an IEEE 754 Decimal128 value (34 significant decimal digits); the Lean model uses unbounded `Int`, and which numeric laws the two share is FORMAL-04's two-tier rule. A **quantum** is the trailing-zero scale a number carries. OP-07 specifies mathematical domain results, OP-09 governs powers and OP-11 covers every spelling of a Math member. Scope 6 covers the library inventory and approximation accuracy.

Owned elsewhere and not restated here: the two-tier correspondence (FORMAL-04); comparison chains, total `==`/`!=` and IEEE ordering (BOOLCMP); the Boolean-only logical operators (BOOL-04); prelude shadowing (RES); random members (RAND); numeric collection-builtin elements and `order` (COLL, COLL-06); the error-kind taxonomy (FORMAL-06); literal spelling and line continuation (SYN-02, SYN-08); a spread as an operand (SUP-05); value and representation identity (VAL-11).

<a id="law-op-01"></a>

### OP-01 — Operators group by one fixed precedence ladder; `^` is right-associative and binds tighter than prefix minus

*C#-only by design.*

- From loosest to tightest: `or`, `xor`, `and`, prefix `not` (OP-02), the ONE comparison tier (`<` `>` `<=` `>=` `==` `!=`), `+` `-`, `*` `/` `div` `mod`, prefix `-`, `^`, and the postfix forms: member access `.`, postfix selection `[…]`, call application and the postfix spread marker `*`.
- `xor` binds less tightly than `and` so each side of an exclusive choice can express a conjunction. It binds more tightly than `or` so the whole exclusive choice can serve as one alternative in a larger disjunction. Thus `a or b and c xor d and e` groups as `a or ((b and c) xor (d and e))` (Q-57).
- The only prefix operators are `not` and `-`. There is no unary `+`: `+1` is the parse error `UnexpectedToken`.
- `or`, `xor`, `and`, `+`, `-`, `*`, `/`, `div` and `mod` are left-associative (`10 - 4 - 3` is `(10 - 4) - 3`). Consecutive comparisons form one chain (BOOLCMP).
- `^` is right-associative. Its base is parsed at the postfix level and its exponent re-enters the prefix-minus level, so `-a ^ b` is `-(a ^ b)`, `a ^ -b` is legal and `a ^ b ^ c` is `a ^ (b ^ c)`.
- Postfix forms apply left to right in written order, each to the whole postfix expression before it: `A[0].G` is `G(A[0])`, `A.count[0]` selects from the result of `A.count`, and `A[0]*` selects and then spreads.
- Prefix minus binds looser than every postfix form, and there are no negative numeric tokens: `-2.abs` is `-(2.abs)` and `-A[1]` is `-(A[1])`.
- **Minus attachment.** Unary `-` must directly adjoin its operand, and the sign of a negative literal pattern must directly adjoin its number. `-2`, `--2`, `2 ^ -2` and the head `F(-2)` are eligible. Detached `- 2` without a left operand, `2 ^ - 2` and the head `F(- 2)` are syntax errors. Binary subtraction keeps ordinary spacing. See [SYN-08](#law-syn-08) for continuation across lines.
- Explicit parentheses override the ladder (SYN-06). Postfix Grace `~` is a marker on a bare name, not a tier (SYN-12).

**Qualifications**
- OP-03 governs arithmetic operand evaluation. Even though `^` groups to the right, `trace(2) ^ trace(3) ^ trace(2)` traces 2, 3, 2 in source order.
- BOOL-04 and issue #202 govern Boolean operand evaluation. `and` skips its right operand when its left is `false`, and `or` skips its right operand when its left is `true`. `xor` needs both Boolean operands.
- `(-2) ^ 2` is 4: the group makes the negation the base.
- A spread is not an operand. `A = (1, 2)` / `-A*, 0` is the parse failure `MisplacedSpread` at the closed `A*`, and so are `not A*, 0` and the attached line-final `-A*` and `not A*`. Only a detached `-A *` leaves line-final multiplication missing its operand (SYN-11).
- Newline and line-final-star classification belong to SYN-08 and SYN-11.

**Examples**

```katlang
true or false and false, true xor true and false, 2 + 3 * 4, 10 - 4 - 3, 2 * 3 ^ 2, -2 ^ 2, 2 ^ 3 ^ 2, 2 ^ -2
```
⇒ `S[true, true, 14, 3, 18, -4, 512, 0.25]`

`A = (10, 20)` / `G(x) = x + 1` / `A[0].G, A.count[0], G(A[1]), [5, 6].count[0], A[1].string` is `S[11, 2, 21, 2, '20']`. `2 ^ -2 ^ 2` is `0.0625`.

```katlang
Ready(testMode, mainOn, mainHealthy, backupOn, backupHealthy) = testMode or mainOn and mainHealthy xor backupOn and backupHealthy
Ready(true, true, true, true, true)
```
⇒ `true`

The body groups as `testMode or ((mainOn and mainHealthy) xor (backupOn and backupHealthy))`. Each conjunction describes one usable source. In normal mode exactly one source must be usable. A true `testMode` suffices on its own. Each boundary can be observed: `true or false xor true` is `true or (false xor true)`, which is `true`, while `(true or false) xor true` is `false`; and `true xor true and false` is `true xor (true and false)`, which is `true`, while `(true xor true) and false` is `false`.

<a id="law-op-02"></a>

### OP-02 — Prefix `not` sits between the logical operators and the comparisons, and is never silently regrouped

*C#-only by design.*

- `not` binds looser than every comparison, arithmetic and power operator, and tighter than `and`, `xor` and `or`: `not x > 3` is `not (x > 3)`, `not a < b < c` negates the whole chain, `not 0 ^ 0 == 1` is `not ((0 ^ 0) == 1)`, `not a and b` is `(not a) and b`, and `not not x` nests.
- A `not` written where a comparison, arithmetic, power or prefix-minus operand is required is a front-end syntax error at the keyword (`1 + not x`, `a == not b`, `2 ^ not x`, `-not x`). It is never reinterpreted with another grouping, and the affected source unit never runs (RUN-04). The parser reports `UnexpectedToken`.
- Written parentheses make the operand legal: `(not x) > 3` compares the negation itself.
- What `not` accepts (Booleans only) is BOOL-02.

**Qualifications**
- Same-line `x * not y` reports `InvalidSpreadMarker` under the malformed-spread recovery classification. After an attached line-final star the spread is complete and a later-line `not` is its own row; after a detached one SYN-11 diagnoses the missing multiplication operand.
- A line ending in `not` continues onto the next line (SYN-08).

**Examples**

```katlang
x = 1
not x > 3, not true and false, not 1 < 2 < 3
```
⇒ `S[true, false, false]`

`1 + not x` and `-not true` are the parse failure `UnexpectedToken`. With `x = 2`, `(not x) > 3` is `TypeMismatch`.

<a id="law-op-03"></a>

### OP-03 — Arithmetic operators evaluate operands in source order before checking their kinds

- Scope: the arithmetic operators `+ - * / div mod ^` and prefix `-`. `xor` follows the same evaluate-then-validate order, while `and` and `or` judge their left operand before the right one is evaluated (BOOL-04). Comparison chains have their own incremental rule (CMP-02).
- A binary arithmetic application evaluates its left operand to a value, then its right operand, each at its value boundary (VAL). Only then does it validate the operand kinds (OP-04): the string checks first, then the left operand, then the right. Then it applies the zero-divisor rule (OP-06) and computes the result.
- Evaluation follows the source order of the operands whatever the associativity or precedence. A subexpression's operator is applied as soon as both of its operands are available.
- Every operand is evaluated exactly once. The first error, in an operand's evaluation, in validation or in the application, ends the expression; operands not yet evaluated are never evaluated.
- Arithmetic operators never short-circuit; of the logical operators, only `and` and `or` do (BOOL-04).

**Qualifications**
- Builtin argument slots are not operators. Their order follows CALL (argument assembly) and the builtin's own laziness (`if` demands only the selected branch).

**Examples**

```katlang
trace(1) + trace(2) * trace(3)
```
⇒ `7`

The host log is `trace(1), trace(2), trace(3)`. `trace(1) / trace(0) + trace(5)` is `DivisionByZero` after `trace(1), trace(0)`; `trace(5)` is never evaluated. `trace('x') + trace(1) / 0` is `DivisionByZero` after both traces: the right operand's own error precedes the string rejection of `+`. `(1, 2) / 0` is `TypeMismatch`: validation precedes the zero-divisor check. As a loop step, `S(s) = trace(s) - trace(s * 10) / trace(2)` / `S(1).repeat(2)` is `16`.

<a id="law-op-04"></a>

### OP-04 — Arithmetic operators and Math functions take numeric scalars only: no vectorization, no identity element, no concatenation, no coercion

- `+ - * / div mod ^`, prefix `-`, and every Math function argument require a numeric scalar value.
- These operands are rejected with `TypeMismatch`: a Boolean; a string (strings support only `==`/`!=`, and `'a' + 'b'` is not concatenation: nothing joins text, VAL-02); the empty sequence `()` (never an identity, VAL-04); a multi-item sequence value, including a multi-output call result; a list value; a call reference or its argument view, which has no number view.
- An operator never maps over a collection. Element-wise work is written explicitly, for example `map(xs, sqrt)`.
- There is no conversion between Booleans or strings and numbers in either direction. `.string`'s rendering of a number is no coercion of an operand: it constructs a new string (DOT-08).
- A redundant singleton structure that normalizes to one number is that number (VAL).
- The kind of every rejected operand is the same: unary `-` (`-()`, `-(1, 2)`, `-[1]`), binary operators and Math arguments (`sqrt([4])`, `sqrt((4, 9))`) all report `TypeMismatch` (FORMAL-06).

**Qualifications**
- `==` and `!=` accept every kind (CMP-03). The ordering comparisons share the numeric-scalar rule (CMP-04).
- Empty neutrality belongs only to the supply operations capture, collect and spread (SUP).
- The operator kinds are Lean-modeled; the Math-argument kinds are C#-only (Math is not modeled).

**Examples**

`map([4, 9], sqrt)` is `L[2, 3]`, the explicit element-wise form.

```katlang
A = 1, 2
A + 1
```
⇒ `TypeMismatch`

`(1, 2) + 1`, `[1] + 1`, `() + 1`, `true + 1`, `'a' + 'b'`, `'a' + 1`, `-true`, `-'x'`, `sqrt(true)` and `F(x) = x, 0` / `F(1) * 2` are all `TypeMismatch`.

<a id="law-op-05"></a>

### OP-05 — A number is a 34-digit decimal floating-point value, and every arithmetic result is rounded once

*C#-only for the Decimal128 value model (FORMAL-04); the exact-integer instance is shared with the Lean `Int` core.*

- A KatLang number in the runtime is an IEEE 754 Decimal128 value: 34 significant decimal digits, exponent about ±6144.
- `+`, `-`, `*` and `/` give the exact mathematical result rounded once to 34 significant digits (round-half-even). `div` and `mod` follow OP-08, `^` follows OP-09. Hence decimal fractions are exact (`0.1 + 0.2 == 0.3`), non-terminating quotients are rounded (`1 / 3` has 34 threes) and `/` is ordinary rounded division (`7 / 2` is `3.5`).
- No binary floating-point stage exists anywhere in core numerics or in Math.
- A number carries its quantum: a literal keeps its written quantum where Decimal128 can hold it (OP-10), and a result of `+`, `-`, `*`, `/` or prefix minus carries the quantum IEEE Decimal128 assigns to it. The quantum is not part of numeric equality (CMP-05) but is observable through `.string` (OP-14) and display.

**Qualifications**
- Beyond the rule above and the quanta other laws state (OP-12, COLL-09, VAL-11), which quantum an operation produces is not constitutional. In particular, for an integral exponent the trailing zeros of a `^` result are not promised, except that an exact non-negative integer power of a canonical integer (FORMAL-04) is a canonical integer (`2 ^ 10` is `1024`). That a number's quantum survives into `.string` is OP-14.
- Where Lean's `Int` core answers differently (its `/` truncates, `7 / 2 = 3`), that is a documented model limitation, not the runtime contract (FORMAL-04).

**Examples**

```katlang
0.1 + 0.2 == 0.3, 1 / 3, 7 / 2, -7 div 2, 2 ^ 100
```
⇒ `S[true, 0.3333333333333333333333333333333333, 3.5, -3, 1267650600228229401496703205376]`

`0.5 + 0.5` is `1.0`, and `(0.5 + 0.5).string` is `'1.0'`.

<a id="law-op-06"></a>

### OP-06 — Division, `div` and `mod` by an evaluated zero-valued divisor is an error, never an IEEE infinity or NaN

- `/`, `div` and `mod` reject a divisor whose EVALUATED value is zero with `DivisionByZero`. The zero may be a literal `0`, a computed `1 - 1`, `-0`, `0.000`, or a product that underflowed to zero.
- The check happens after both operands are evaluated and validated (OP-03), and whatever the dividend is: `0 / 0` and an infinite dividend are errors too.
- An infinite divisor is not zero: `1 / (1e6144 * 10) == 0` is `true`.

**Qualifications**
- Validation comes first: `(1, 2) / 0` is `TypeMismatch`.
- The analogous zero-base rule for `^` is OP-09 and reports `IllegalInEval`.
- Lean has one zero, so it expresses only the literal and computed-zero cases. The `-0` and underflow instances are the C# extension of the same rule.

**Examples**

```katlang
1 / (1 - 1)
```
⇒ `DivisionByZero`

`1 / 0`, `1 mod 0`, `5 div 0`, `1 / -0`, `1 / 0.000`, `0 / 0`, `(1e6144 * 10) / 0` and `1 / (1e-6000 * 1e-6000)` are all `DivisionByZero`, as is `x = 0.0` / `2 mod x`. As a loop step, `S(s) = 1 / (1 - s)` / `S(0).repeat(2)` is `DivisionByZero`.

<a id="law-op-07"></a>

### OP-07 — Special values are numbers, overflow gives signed infinity and logarithms invert exact integral powers

*C#-only by design.*

Every implementation of the Decimal128 tier guarantees these results for every spelling (OP-11). Apply them to the evaluated numbers, including computed zeros and values rounded onto a boundary.

- Every numeric operation, including Math, gives infinity of the appropriate sign when its exact result exceeds the finite Decimal128 range under the operation's rounding rule. This includes [OP-05](#law-op-05) arithmetic, powers and `exp`. Invalid arithmetic such as `Infinity - Infinity` gives `NaN`. Zero may carry either sign.
- For negative inputs, `sqrt`, `ln` and `lg` give `NaN`. At either zero, `ln` and `lg` give `-Infinity`. Outside `[-1, 1]`, `asin` and `acos` give `NaN`.
- In `log(x, b)`, the base must be finite, positive and different from one. Every other base gives `NaN` for **every** numeric `x`, including one. This covers both infinities, NaN, both zeros, negative numbers and every representation of one.
- For finite `b > 0` other than one, negative `x` gives `NaN`. With a finite `b > 1`, either zero gives `-Infinity` and one gives `0`. With `0 < b < 1`, either zero gives `Infinity` and one gives `-0`.
- For a valid base, if `x` equals the exact, representable power `b ^ n` for an integer `n` ([OP-09](#law-op-09)), `log(x, b)` gives exactly `n`. This includes negative exponents and `lg(x)` with base ten. At `n = 0` the zero signs above apply. Equality to a rounded power alone does not establish exactness.
- A finite negative base raised to a finite non-integral exponent gives `NaN` (OP-09). `sign` applied to NaN gives `NaN`.
- `atan2(y, x)` follows the IEEE 754 special cases. Either NaN gives NaN. Otherwise the result has the sign of `y`, even at zero. The table gives its magnitude in radians. Angles involving π are approximations (Scope 6).

  | `y` | `x` | Magnitude |
  | --- | --- | --- |
  | Either zero | Positive or positive zero | 0 |
  | Either zero | Negative or negative zero | π |
  | Finite nonzero | Either zero | π/2 |
  | Finite | Positive infinity | 0 |
  | Finite | Negative infinity | π |
  | Either infinity | Finite | π/2 |
  | Either infinity | Positive infinity | π/4 |
  | Either infinity | Negative infinity | 3π/4 |

- Apart from the errors under **Qualifications**, every other arithmetic or Math operation on numbers also gives a number. Where this law names no result, as for `sin` of an infinity, it does not fix which number.

**Qualifications**
- Argument demand, arity and type checks still apply. OP-06 governs zero divisors, OP-09 power identities, zero-base errors and certification limits, and RAND-03 random bounds. Invalid `round` digits (anything other than a nonnegative whole number) give `IllegalInEval`.
- NaN, infinities and signed zeros are numbers with no truth value (BOOL-02). Each subsequent operation applies its own rule. CMP-05 governs equality and ordering, VAL-11 representation, OP-13 extrema and OP-14 text.
- Implementations may choose numerical algorithms within the accuracy and representation contracts. Approximate final digits in examples are illustrative (Scope 6). Lean has no model of these specials (FORMAL-04). See the [portable cases](../../conformance/features/decimal-arithmetic.json) and [domain tests](../../dotnet/tests/KatLang.Tests/MathDomainTests.cs).

**Examples**

```katlang
Big = 1e6144 * 10
Big, -Big, Big - Big, sqrt(-1), ln(0), -0, 0 * -1, 1 / Big == 0
```
⇒ `S[Infinity, -Infinity, NaN, NaN, -Infinity, -0, -0, true]`

`log(1, 0), Math.Log(1.00, 1 - 1), log(1, 0.5), sign(sqrt(-1))` gives `S[NaN, NaN, -0, NaN]`.

`exp(20000), log(1, exp(20000)), log(8, 2), lg(0.001), log(4, 0.5)` gives `S[Infinity, NaN, 3, -3, -2]`.

`atan2(0, 0)` and `atan2(-0, 0)` give `0` and `-0`. With `-0` as the second argument they approximate π and −π respectively.

<a id="law-op-08"></a>

### OP-08 — `div` truncates the exact quotient toward zero, and `mod` is the matching remainder

- `x div y` is the EXACT mathematical quotient truncated toward zero, never a quotient first rounded to 34 digits and then truncated.
- `x mod y` is the exact remainder with the sign of the dividend, so `x == y * (x div y) + (x mod y)` whenever the truncated quotient is representable and the intermediate arithmetic is exact.
- Both operators accept fractional operands (`7.5 div 2` is `3`, `7.5 mod 2` is `1.5`).
- A truncated quotient needing more than 34 significant digits keeps its leading 34 digits, still rounded toward zero (C#-only).

**Qualifications**
- `/` is ordinary rounded division (`-7 / 2` is `-3.5`), not truncation.
- Specials keep IEEE behavior: `-7 div 8` is `-0`, and an overflowing quotient is a signed infinity.
- A zero divisor: OP-06.

**Examples**

```katlang
-7 div 2, -7 mod 2, 7 mod -2, 7.5 div 2, 7.5 mod 2, 8999999999999999999999999999999999 div 3
```
⇒ `S[-3, -1, 1, 3, 1.5, 2999999999999999999999999999999999]`

A loop step agrees: `S(s) = s div 2, s mod 3` / `S(-7).repeat(1)` is `S[-3, -1]`.

<a id="law-op-09"></a>

### OP-09 — `^`, `pow` and `Math.Pow` are one operation; a zero base with any negative exponent is an error

- `x ^ y`, `pow(x, y)` and `Math.Pow(x, y)` are the same operation: once both operands have been demanded and are numbers, every spelling gives the same value or the same domain error.
- The arithmetic operator `^` evaluates both operands left to right before checking either kind ([OP-03](#law-op-03)). After supply formation and the count check, the Math wrappers `pow` and `Math.Pow` demand and check each argument in parameter order before demanding the next ([CALL-03](#law-call-03)).
- An integral exponent gives the exact power when it is representable (`2 ^ 10` is `1024`), otherwise the exact power rounded once. A negative integral exponent gives the reciprocal (`2 ^ -2` is `0.25`).
- A zero-valued base (either sign) raised to ANY exponent below zero, integral or not, is `IllegalInEval`. `0 ^ 0.5` is `0`, and `x ^ 0` is `1` for every base, NaN and the infinities included.
- Apart from that zero-base rule, fractional and non-finite exponents follow IEEE Decimal128. For a finite negative base and a finite non-integral exponent the result is NaN ([OP-07](#law-op-07)).

**Qualifications**
- Lean models only the integer instance: `0 ^ negative` is the same error, bases ±1 are exact, and every other negative exponent is an explicit Lean-only "fractional result" error, a documented limitation; the runtime returns the decimal.
- In C#, if an integral power requires certified rounding and the result cannot be certified within the working precision limit, the operation fails with `IllegalInEval`. See [Numerics](../design/language-rules/evaluator-and-hosting.md#numerics) for precision and delegation.
- Correct rounding of an integral power is not promised for a negative exponent whose positive power overflows, or for an exponent whose magnitude exceeds the largest signed 64-bit integer. The last digits of these approximations are not constitutional.
- Precedence: OP-01.

**Examples**

```katlang
0 ^ 0, 0 ^ 0.5, 2 ^ 10, 2 ^ -2, (-2) ^ 3, (-8) ^ (1 / 3), 2 ^ 10 == pow(2, 10), pow(2, -2) == Math.Pow(2, -2)
```
⇒ `S[1, 0, 1024, 0.25, -8, NaN, true, true]`

`0 ^ -1`, `0 ^ -0.5`, `pow(0, -1)` and `Math.Pow(0, -2.5)` are `IllegalInEval`, as is the loop step `S(s) = s ^ -1` / `S(0).repeat(2)`.

| Expression | Evaluation and kind checks | First error |
| --- | --- | --- |
| `'a' ^ (1 / 0)` | After `'a'`, the operator evaluates `1 / 0`. The division fails before `^` checks either kind. | `DivisionByZero` |
| `pow('a', 1 / 0)` | The call supplies two cells. The wrapper demands `'a'` and rejects it before demanding `1 / 0`. | `TypeMismatch` |

An explicit spread can already fail while the call [forms its supply](#law-call-02). After formation an ordinary user call follows [NEED-05](#law-need-05). Compare the rules for [`range`](#law-coll-09), [`and`, `or` and `xor`](#law-bool-04) and [comparison chains](#law-cmp-02).

<a id="law-op-10"></a>

### OP-10 — Numeric literals round to Decimal128 before the overflow and underflow checks

*C#-only by design.*

- A number literal (lexical form: SYN-02) parses directly to Decimal128. It keeps its written quantum when Decimal128 can hold the written digits at that exponent (`1.50` stays `1.50`).
- Otherwise the literal is rounded once, half-even. Subject to the range and underflow errors below, this gives no diagnostic even for more than 34 significant digits or digits below the smallest subnormal (`6e-6177` is `1e-6176`). A written zero with an out-of-range exponent takes the nearest exponent Decimal128 has, so `0e-7000.string == 0e-6176.string` is `true`.
- The range check uses the rounded value. `9.9999999999999999999999999999999994e6144` rounds to the largest finite value `9.999999999999999999999999999999999e6144` and is valid. Rounding to infinity (`9.9999999999999999999999999999999996e6144`) gives the front-end diagnostic `NumberLiteralTooLarge` and the affected source unit never runs (RUN-04). Digit text that cannot be parsed (non-ASCII digits) is `InvalidNumberLiteral`.
- Literals are unsigned (SYN-02); `-0` is the negated zero, and OP-01 holds uniformly (`-2 ^ 2` is `-(2 ^ 2)`).

**Qualifications**
- A written nonzero significand that rounds to Decimal128 zero is a front-end `InvalidNumberLiteral` error at the literal. For example, `1e-7000` is rejected, `0e-7000` denotes zero, and `1e-6176` is a valid subnormal. Arithmetic such as `1e-6176 / 10` can still underflow to zero. See [literal boundary cases](../../dotnet/tests/KatLang.Tests/LexerNumericLiteralConversionTests.cs).
- Positive-exponent quanta are not written by `.string` (OP-14 and below): `1e3.string` is `'1000'`.

**Examples**

```katlang
1_000.string, 1e3.string, 1.5e-2.string, 2e30.string, 12345678901234567890123456789012345678.string, 1.50.string, (-0).string
```
⇒ `S['1000', '1000', '0.015', '2000000000000000000000000000000', '12345678901234567890123456789012350000', '1.50', '-0']`

`1e7000` is the parse failure `NumberLiteralTooLarge`. `+1` is `UnexpectedToken`. `1E3` is `UnseparatedSameLineItem`, because uppercase `E` is not an exponent (SYN-02).

<a id="law-op-11"></a>

### OP-11 — A Math member and its prelude alias expose one native function through distinct bindings

*C#-only by design.*

- `Math.X` and `X` provided by `open Math` reach the same canonical member. The lower-camel spelling `x` names the prelude alias.
- The prelude alias and the canonical member expose the same native function in different declaring scopes. Every spelling therefore gives identical results, signatures, arity errors and domain behavior as a direct call, a dot-call fallback (`16.sqrt`) and a callback argument (`map(xs, abs)`, `map(xs, Math.Abs)`, `reduce(xs, pow, init)`).
- Unlike a transparent user reference ([FWD-03](#law-fwd-03)), the prelude alias and the canonical member are distinct property bindings (RES-06): they have separate zero-argument cache entries where they accept zero arguments, and distinct callable identities for repeated-name binding (`P(pi, Pi)` is rejected under `open Math`).
- Each spelling is shadowed independently by ordinary lookup (RES): a user `abs` shadows only the alias, a user `Math` only the qualified spelling.

**Qualifications**
- A qualified `Math.X` is the member's callable because every argumentless structural path is (DOT-09).
- `Math.cos(1)` is the dot fallback `cos(Math, 1)` and gives `ArityMismatch` (DOT).
- There is no `Math.E` and no `e`: `e` is an implicit parameter, and Euler's number is `exp(1)`.
- The library inventory is not constitutional. That Math arguments are value-role positions for implicit lifting is PAR-07.
- Lean models no Math member and no native call (FORMAL-03).

**Examples**

```katlang
sqrt(16) == Math.Sqrt(16), map([-1, 2], Math.Abs), map([-1, 2], abs), (-1).abs, reduce([2, 3], pow, 1)
```
⇒ `S[true, L[1, 2], L[1, 2], 1, 9]`

With `open Math` and `P(x, x) = x`, `map([-1, 2], Abs), Pi == pi, P(pi, pi)` is `S[L[1, 2], true, 3.141592653589793238462643383279503]`, while `P(pi, Pi)` is `TypeMismatch`. `abs = { x * 10 }` / `abs(2), Math.Abs(-2)` is `S[20, 2]`, and `Math = { public Abs(x) = 99 }` / `Math.Abs(-1), abs(-1)` is `S[99, 1]`.

<a id="law-op-12"></a>

### OP-12 — `avg` is the correctly rounded exact mean, independent of element order

*C#-only for the Decimal128 refinement (FORMAL-04); integer elements whose exact mean is an integer are shared with Lean.*

- `avg(collection)` is the exact mathematical mean of its numeric elements (exact total divided by count), rounded ONCE to Decimal128.
- Its value therefore depends only on the multiset of elements, never on their order or on intermediate rounding of a running sum.
- While every left-to-right addition is exact, the result is bit-for-bit `sum / count`, quantum and zero sign included. A NaN or infinite element gives the ordinary IEEE result.
- `sum` stays the left-to-right Decimal128 sum, which can round along the way and is order-sensitive.

**Qualifications**
- Lean's `evalAvgCounted` truncates (`avg((1, 2))` would be 1), a documented `Int` limitation. Where the exact mean of integer elements is an integer both models agree: `avg((1, 3)), avg((2, 4))` is `S[2, 3]`.
- Empty or non-numeric collections are errors (COLL).

**Examples**

```katlang
avg((1, 1e34, -1e34)), avg((1e34, -1e34, 1)), sum((1, 1e34, -1e34)).string, sum((1e34, -1e34, 1)).string, avg((1, 2))
```
⇒ `S[0.3333333333333333333333333333333333, 0.3333333333333333333333333333333333, '0', '1', 1.5]`

The two `avg` values agree, while the two `sum` values differ by order.

<a id="law-op-13"></a>

### OP-13 — `min`/`max` are IEEE minimum/maximum: they return an input element, propagate NaN, and order the two zeros by sign

*C#-only for the Decimal128 refinement (FORMAL-04); the `Int` instance is shared with Lean.*

- `min(collection)` and `max(collection)` fold with IEEE 754 `minimum`/`maximum`. The result is always one of the elements, so no value or sign is manufactured; any NaN element makes the result NaN; a tie between `0` and `-0` is decided by sign in every element order: `min` returns `-0` whenever a negative zero takes part in a zero minimum, and `max` returns `0` whenever a positive zero takes part in a zero maximum.
- On every `Int` value this agrees with Lean's `evalMinCounted`/`evalMaxCounted`.
- Which of several same-signed equal values with different quanta is returned (`1` versus `1.0`, `-0` versus `-0.0`) is unspecified, and is not governed by the retained-contribution rule of repeated names (PAT-09).

**Qualifications**
- `==` and the ordering operators still treat the two zeros as one value (CMP-05).
- `order` is a different relation (COLL-06). On Decimal128 the `Int` identities `min = first ∘ order` and `max = last ∘ order` do not hold: `first(order((0, -0)))` is `0` while `min` gives `-0`, and with NaN present `max((2, N, 1))` is `NaN` while `last(order((2, N, 1)))` is `2`.
- The current runtime picks the first of same-signed ties for non-negative values and the last for negative ones (`min((1, 1.0))` is `1`, `min((-1, -1.0))` is `-1.0`). This is observation, not law.

**Examples**

```katlang
N = (1e6144 * 10) - (1e6144 * 10)
min((0, -0)), min((-0, 0)), max((0, -0)), max((-0, 0)), min((-1, -0, 0)), max((-0, -0)), min((1, N)), first(order((0, -0)))
```
⇒ `S[-0, -0, 0, 0, -1, -0, NaN, 0]`

As a loop step, `S(s) = min((s, -0))` / `S(0).repeat(1)` is `-0`.

<a id="law-op-14"></a>

### OP-14 — `.string` renders a number as its canonical positional text; quantum, sign and specials are part of that string value

*C#-only for quantum, signed zero, fractions and specials (FORMAL-04); the text of an integer carrying no fractional quantum is Lean-modeled.*

- How `.string` is selected, how it demands its receiver and which kinds it accepts are DOT-08. This rule fixes the text it produces for a number.
- The text is culture-independent positional notation, never exponent notation.
- Every trailing fractional zero the quantum carries is written (`1.50` gives `'1.50'`, `0.5 + 0.5` gives `'1.0'`, `0.000` gives `'0.000'`), and the sign is written, a negative zero included (`0 * -1` gives `'-0'`, `-0.0` gives `'-0.0'`).
- Specials are spelled `NaN`, `Infinity` and `-Infinity`.
- No display setting affects the text: neither `MinDecimalPlaces` nor `MaxDecimalPlaces`, from the program or from the host (RUN-06).
- The result is a string VALUE, so quantum and sign become observable through `==`, string literal patterns, `distinct` and `contains`: `1.50.string == 1.5.string` is `false` although `1.50 == 1.5` is `true`.

**Qualifications**
- Positional notation cannot show a positive-exponent quantum, so `1e3.string == 1000.string` is `true` and a zero with a positive exponent is written `0` or `-0` according to sign. For finite numbers the text reparses to the same value and sign, and to the same quantum whenever the exponent is at most zero. The spellings of NaN and infinities are text only ([SYN-02](#law-syn-02)).
- `.string` keeps its canonical spelling under every display setting. With no setting, display uses that same spelling ([Decimal places](../design/language-rules/evaluator-and-hosting.md#decimal-places-minimum-and-maximum-source-and-host)).
- `.string` is VAL-11's in-language observer of a number's representation.
- Lean `resultToString` writes `toString` of an `Int`; it agrees with the runtime on integers other than `-0` whose quantum exponent is 0 or positive. `2.50e1` and `3 - 1.0` are exact integers whose runtime text (`'25.0'`, `'2.0'`) differs from Lean's. The test encoder refuses quantum-bearing numbers, so no differential case observes the difference.

**Examples**

```katlang
1.50.string, (0.5 + 0.5).string, (0 * -1).string, sqrt(-1).string, ln(0).string, (2^200).string
```
⇒ `S['1.50', '1.0', '-0', 'NaN', '-Infinity', '1606938044258990275541962092341163000000000000000000000000000']`

With `MaxDecimalPlaces = 2`, `(1/3).string` stays `'0.3333333333333333333333333333333333'` while the number `1/3` is displayed as `0.33`.

## ALGHO — Algorithms and the higher-order channel

[ALG-02](#law-alg-02) defines the forms that reach the **algorithm channel**, the CALLABLE capability a supplied cell has beside its VALUE capability (NEED-01, NEED-06). A **callable** is anything with an algorithm identity on that channel, and **projection** obtains that identity without demanding the projected computation's VALUE. An **alias** is either a **transparent reference** or a **structural forwarding carrier**, whose law FWD-03 and FWD-04 own. An **invoking slot** is a builtin position that calls its argument: the `map` transform, the `filter` predicate, the `reduce` step, or a `while`/`repeat` step. Parameter channels and shadowing belong to PAR-01, patterns to PAT, and loop steps to LOOP.

<a id="law-alg-01"></a>

### ALG-01 — A brace block is a scope-owning algorithm in every expression position

- A brace block `{ … }` written in any expression position (a call argument, an operand, an output row, a list element, a receiver) denotes one scope-owning user algorithm.
- On the algorithm channel ([ALG-02](#law-alg-02)) it always provides that algorithm, whatever its parameter, declaration or output count.
- In a value position it is demanded with zero supplied arguments. A block that accepts zero arguments yields its output. A block that has inferred parameters is `UnresolvedImplicitParams`, except where it is written as `reduce`'s `initial` (CALL-05).
- A block whose one row is a bare reference to an algorithm of any arity is a structural forwarding carrier of that algorithm (FWD-03). The channel provides the carrier itself, with its own identity and members, and an explicit call of it forwards to the target. It has no parameters of its own: its bare value read delegates to the target, and a rejected demand reports as its written target reference reports it (CALL-05). `{ Inc }` with `Inc(x)` is Inc's `ArityMismatch`, never `UnresolvedImplicitParams`.
- Declarations written inside the block are owned by the block and are never lexically visible outside it. No name lookup outside the block selects them, except through an `open` of the block (an inline `{ … }` target, or a name holding the block), which provides its public members to the opening body and its nested scopes (MOD-05, RES-02). Structural dot access is a different route: it reaches a block's declared members from outside, private ones included (DOT-01, SYN-05).
- A name promoted under [RES-04](#law-res-04) that occurs only inside the block becomes the block's own implicit parameter, in first-appearance order. A name that resolves outside the block is captured, never re-parameterized: a visible property, a parameter of an enclosing owner, or a name promoted to the enclosing algorithm because it also occurs there, whatever the order (RES-07, PAR-03).

**Qualifications**
- A brace inside a string literal is text, never a block: a string is raw (SYN-15).
- Parentheses are not blocks. `(n + 1)` is computed in place with the surrounding `n`, and a surviving capture has no algorithm identity ([ALG-02](#law-alg-02), [SUP-07](#law-sup-07)). A redundant group is erased, so `({…})` is `{…}` and `Apply(({y * 2}))` is `Apply({y * 2})` (SYN-06).
- A block with several rows is one value in a value position, and one argument or state slot: `S(*xs) = xs.count` / `count({1, 2, 3}), {1, 2, 3}.count, S({1, 2}).repeat(1), (1, 2, 3) == {1, 2, 3}` gives `S[3, 3, 1, true]`. In the `repeat` the block is an argument of the captured step call, one state slot (LOOP-01).
- A name free both inside a block and elsewhere in the enclosing algorithm belongs to the enclosing algorithm, whatever the order: `Apply(f) = f(1)` / `Mk = Apply({x + k}) + k` / `Mk(5)` is `11`, and so is `Apply(f) = f(1)` / `Mk = k + Apply({x + k})` / `Mk(5)`.
- A name free only inside a block becomes a block parameter, so a callback block can have more parameters than the one element it receives: `Scale = values.map{n * factor}` / `Scale([1, 2])` is `ArityMismatch`.
- A name that resolves to a property is no parameter, so the block can take no element: `x = 3` / `[1, 2].map{x * 2}` is `ArityMismatch`.

**Examples**

```katlang
Call0(g) = g()
Apply(f) = f(4)
Use(f) = f.X
Call0({42}), Apply({x * 10}), {1, 2}, Apply({ Sq(y) = y * y
  Sq(x) + 1 }), Use({ X = 2
  0 }), { X = 3
  0 }.X
```
⇒ `S[42, 40, S[1, 2], 17, 2, 3]`

A zero-parameter block crosses the channel, a one-parameter block is called, a block in a row position is its output, a block owns its helper `Sq`, and dot edges reach non-public members. `1, {x + 1}` is `UnresolvedImplicitParams`. `A = { Local = 5` / `  Local + 1 }` / `A, Local` is `UnresolvedImplicitParams`, while `A = { Local = 5` / `  Local + 1 }` / `A.Local, A` is `S[5, 6]`.

<a id="law-alg-02"></a>

### ALG-02 — Algorithms are not values: only naming forms reach the algorithm channel, and no value is ever callable

- **Callable identity.** Only the following forms can yield an algorithm in algorithm position.
  - A name that resolves to a callable qualifies. This includes a user property of any arity whatever it computes, a clause family, a prelude builtin, a Math member, a host operation or a parameter whose cell has callable identity.
  - A brace block supplies its own algorithm ([ALG-01](#law-alg-01)).
  - An argumentless structural dot path projects its selected member's callable identity if present ([DOT-09](#law-dot-09)).
  - An argumentless `.Algorithm` intrinsic edge on a call reference of the current run projects the reference's captured callee at run time ([DOT-01](#law-dot-01), [CR-14](#law-cr-14)).
- A name that resolves to an alias yields what the alias's kind decides: a transparent reference yields its target, and a carrier yields itself, whose invocation forwards to its target (FWD-03).
- A redundantly grouped naming form is that form, because the group is erased (SYN-06): `Apply((Inc))` is `Apply(Inc)`.
- Every computed form yields no algorithm: a call result, any other dot expression (a lexical-fallback edge, an intrinsic `.string`, an argument-bearing edge), an operator or comparison, a literal, a list literal, an index or selection, or a multi-slot capture (SUP-07).
  - As a callee, a computed form is `NotAnAlgorithm`. In source, `F(1)(2)` and `R.F(1)(2)` are already parse errors.
  - As a user-call argument, a computed form binds the value channel only.
- A spread creates no identity. Existing capabilities can survive cell transport under [NEED-01](#law-need-01), [NEED-07](#law-need-07) or [CR-11](#law-cr-11). An ordinary value spread supplies only values ([SUP-02](#law-sup-02)).
- The value domain has no algorithm kind. An algorithm therefore can never be returned by a call, stored in a list, or produced by selection. A callable read as a result is its zero-argument value demand ([CALL-05](#law-call-05)), never a callable result. [NEED-06](#law-need-06) distinguishes absent identity from failed projection.

**Qualifications**
- A parameter bound to a value is not callable, even if a same-named caller callable exists (PAR-01).
- A call reference is a value, not an algorithm (VAL-01). A bare value read of `R.Algorithm` is the captured callee's ordinary VALUE, never a callable result.
- A runtime reference whose target has no callable identity is no callable when passed on (FWD-04).

**Examples**

```katlang
Inc(x) = x + 1
Apply(f) = f(4)
Twice(f, x) = f(f(x))
Apply(Inc), Twice(Inc, 10), Twice({y * 3}, 1)
```
⇒ `S[5, 12, 9]`

`Inc(x) = x + 1` / `Apply(f) = f(4)` / `Apply(Inc(0))` is `NotAnAlgorithm`. `Inc(x) = x + 1` / `Apply(f) = f(4)` / `R(z) = Apply([Inc])` / `R(0)` is `NotAnAlgorithm`: a list literal is a computed value, and `[Inc]` is never demanded. Written at the inferring root, `Inc(x) = x + 1` / `Apply(f) = f(4)` / `Apply([Inc])` is `UnresolvedImplicitParams`: a list element is a value role, so `Inc` lifts (PAR-07). `Mk(x) = x` / `Mk(1)()` is `UnseparatedSameLineItem`, and `Inc(x) = x + 1` / `(5.Inc)()` is `NotAnAlgorithm`.

<a id="law-alg-03"></a>

### ALG-03 — (retired: merged into SUP-07)

<a id="law-alg-04"></a>

### ALG-04 — (retired: merged into SYN-06)

<a id="law-alg-05"></a>

### ALG-05 — Trailing-brace call: `F{…}` is exactly `F({…})`

*C#-only by design.*

- A brace block that follows a callable target (a name, an argumentless dot edge, or a Grace name) on the same physical line is that call's complete argument list. It is ONE argument slot holding the block, whatever the block's row count: `F{e}` is `F({e})`, `R.F{e}` is `R.F({e})`, and `F{a, b}` is `F({a, b})`.
- Same-line whitespace before `{` does not matter. A newline ends the expression, so `F` newline `{e}` is two rows.
- A completed call is not a callable target, whether it was written on a name or on a dot edge (DOT-09). So `F(x){e}`, `F{e}{e2}`, `R.F(x){e}` and `R.F{e}{e2}` are parse errors (`UnseparatedSameLineItem`).

**Qualifications**
- The call gate admits only a name, an argumentless dot edge or a Grace name before `{`. A redundant group of one is erased to its content (SYN-06). `2 {x}` is the same-line separator error, not a call (SYN-07, SYN-09).

**Examples**

```katlang
Algo = func(9)
Algo{a + 1}, Algo {a + 1}, Algo({a + 1}), Algo{a + 1, 5}, [1, 2].map{x * 2}, [1, 2].map {x * 2}
```
⇒ `S[10, 10, 10, S[10, 5], L[2, 4], L[2, 4]]`

`Two(y) = y` / `Two(3){y + 1}` is `UnseparatedSameLineItem`. `Box = { public G(x) = x * 10 }` / `Box.G(1){2}` is `UnseparatedSameLineItem`, while `Box = { public G(x) = x * 10 }` / `Box.G{2}, Box.G(2)` is `S[20, 20]`. `K = 1` / `K` / `{2}` is `S[1, 2]`.

<a id="law-alg-06"></a>

### ALG-06 — (retired: merged into DOT-09)

<a id="law-alg-07"></a>

### ALG-07 — Callable identity includes the written declaration and every activation on its declaring chain

- Each written user algorithm or clause family has one **declaration identity**. Copies of it keep that identity, and so does forwarding it through parameters.
- Two declarations with identical bodies are distinct.
- A transparent reference has no callable identity of its own: every observation of it, identity included, is its target's, at any target arity. It keeps only its own binding: declaration, exposure and written name. A carrier is a declaration with its own identity, never its target's (FWD-03).
- **Callable identity** includes the declaration and every [activation](#call--calls-argument-binding-and-parameters) on its declaring chain, whether or not the callable reads that owner's parameters. If no owner on the chain was activated, there are no activations to include. This identity is independent of which inputs exposure requires (RES-08) and which reads can reuse a cached value (PROP-06).
- Callable sameness is decided by this identity, never by body equality or spelling. It governs two comparisons here, for repeated names (NEED-04, PAT-09) and for open providers (RES-03). The property entry has its own key ([PROP-07](#law-prop-07), [PROP-08](#law-prop-08)). An eligible outside read uses the distinct run-scoped entry when no actual call owns the declaring chain.

**Qualifications**
- A capture has no callable identity ([ALG-02](#law-alg-02), [SUP-07](#law-sup-07)). A dot result used as a receiver gains none merely by being a receiver (DOT-09, [Dot-call resolution](../design/language-rules/ownership-and-lookup.md#dot-call-resolution-and-missing-members-g-24)).
- Captures are value-only at user calls, so they never take part in identity comparison. Clause-family binders apply this comparison under [NEED-04](#law-need-04). [PAT-07](#law-pat-07) governs the outcome.

**Examples**

```katlang
P(f, f) = f
A = 5
Q(g) = P(g, g)
P(A, A), Q({5})
```
⇒ `S[5, 5]`

`P(f, f) = f` / `P({5}, {5})` is `TypeMismatch`, and so is `P(f, f) = f` / `A = 5` / `B = 5` / `P(A, B)`. `P(f, f) = f` / `A(*xs) = 5` / `B = A` / `P(A, B)` is `5`: the reference is its target.

<a id="law-alg-08"></a>

### ALG-08 — (retired: merged into RES-07)

<a id="law-alg-09"></a>

### ALG-09 — (retired: merged into VAL-05)

<a id="law-alg-10"></a>

### ALG-10 — Consumer-directed observation: a name resolves to one binding, and its consumer decides what to observe

Each resolved occurrence of a name has one binding ([RES-09](#law-res-09)). Its immediate consumer chooses one observation. Reading `F` and calling `F()` can have different effects. The cited laws govern the exceptions too.

| Case | What happens | Governing laws |
| --- | --- | --- |
| CDO-R1 · Resolve a name | Select its declaration without running its output. Argument count, demand and formula lifting never change the selection. | [RES-01](#law-res-01), [RES-06](#law-res-06), [RES-09](#law-res-09), [PAR-07](#law-par-07) |
| CDO-R2 · Project CALLABLE | Project identity and lexical ownership without demanding the cell's VALUE. A parameter-rooted path or `R.Algorithm` link may demand other cells. Failure keeps its kind. Absence means projection succeeded but found no identity. Calculated values have none. | [ALG-02](#law-alg-02), [NEED-06](#law-need-06), [CR-16](#law-cr-16) |
| CDO-R3 · Read VALUE | After elaboration, operators (including `==` and `!=`), selection, builtin value slots, the chosen `if` branch and root rows follow their own demand, emitted-count and caching rules. A whole argument to an ordinary user algorithm stays neutral. | [VAL-06](#law-val-06), [VAL-07](#law-val-07), [VAL-08](#law-val-08), [NEED-03](#law-need-03), [CALL-03](#law-call-03), [PAR-01](#law-par-01), [PAR-04](#law-par-04), [PAR-07](#law-par-07) |
| CDO-R4 · Invoke | `F(args)` binds exactly the supplied items without guessing or partial application. Calls through a parameter `f(args)` or the intrinsic `R.Algorithm` project CALLABLE. Callbacks (`map`, `filter`, `reduce`) and loop steps do so only when invoked. Every invocation, including `F()`, runs afresh without reading or replacing the callee's entry. Among invocations, only a qualifying zero-supply call can establish an empty entry. | [CALL-01](#law-call-01), [NEED-05](#law-need-05), [NEED-06](#law-need-06), [HO-04](#law-ho-04), [PROP-06](#law-prop-06), [PROP-09](#law-prop-09) |
| CDO-R5 · Read a bare callable | An unlifted bare read of a user algorithm passes the arity check exactly when its ordinary binder accepts zero items. `Only(*xs)` qualifies for a cached read. `Head(x, *rest)` gives `ArityMismatch`. Source clause families give `NoMatchingBranch`. Builtins keep their own rules. Bare builtin `tick` gives `IllegalInEval`. | [CALL-05](#law-call-05), [PAR-03](#law-par-03), [PAR-07](#law-par-07), [RUN-09](#law-run-09) |
| CDO-R6 · Pass an argument | Plain binding, forwarding, alias hops and retained-slice transfer preserve available channels without demanding VALUE. Spreads and inspecting patterns have their own demand rules. `Apply(F)` can pass a callable. `Apply(F())` passes a computation. Invoking that argument gives `NotAnAlgorithm` without evaluating `F()`. Demanding VALUE gives `ArityMismatch` if `F` requires arguments. | [NEED-01](#law-need-01), [NEED-04](#law-need-04), [NEED-07](#law-need-07), [NEED-08](#law-need-08), [SUP-02](#law-sup-02) |
| CDO-R7 · Define a name | The front end classifies definitions without evaluating them. `A = 7` defines a constant. An eligible open `A = F` is a transparent reference at any arity. It preserves the target's identity, members, call behavior, VALUE and cache origin. An eligible `A = { F }` is a structural forwarding carrier with its own identity and members. It delegates bare reads and forwards calls freshly. Neither alias owns a property entry. The formula `A = F + 1` may lift `F`'s required parameters by name. A bare root row `F` demands VALUE without lifting. | [FWD-02](#law-fwd-02), [FWD-03](#law-fwd-03), [PAR-07](#law-par-07) |
| CDO-R8 · Reuse a result | Resolution, transport and identity-only projection create no activation, observable value effect or cache entry. A cell completes VALUE at most once, retaining success or failure. Separately, property reads share an entry per binding and owning invocation, or per run when no call owns it. Only the outermost qualifying evaluation can fill an empty entry, and only on success. | [NEED-02](#law-need-02), [NEED-10](#law-need-10), [PROP-04](#law-prop-04), [PROP-08](#law-prop-08), [PROP-09](#law-prop-09) |

**Qualifications**

- Closed `A(p) = F` forwards compatible bindings by name to a statically resolved callable. A missing required supplier gives `UnforwardableParameter` at elaboration. A target without a forwarding contract gives `UnforwardableCallable`. A top-level collector with no supplier receives zero items. If elaboration forwards nothing, a valid row stays a bare read. `A(p) = F(p)` writes a call ([FWD-02](#law-fwd-02)).
- A `meta` parameter captures a written invocation without executing it ([CR-2](#law-cr-2)). The intrinsic `R.Algorithm` exposes its callee. `R.Invoke()` executes the plan with its retained supply ([CR-14](#law-cr-14), [CR-5](#law-cr-5)).
- Freshness applies to the invocation. A deconstruction target's `a()` can reuse the separately cached right-hand side ([VAR-06](#law-var-06)). A value-only runtime alias answers an empty call from its cell and rejects nonempty supply ([FWD-04](#law-fwd-04)). Callback, loop-step, host, native and builtin invocations never publish a callee entry ([PROP-06](#law-prop-06)).
- [NEED-04](#law-need-04) governs repeated-name matching and representative selection. [NEED-09](#law-need-09) governs cell re-entry and [PROP-09](#law-prop-09) property re-entry. No observation bypasses terminal failure ([RUN-03](#law-run-03), [RUN-07](#law-run-07)).

**Examples**

```katlang
F = tick()
F, F(), F + 0, F == 1, F
```
⇒ `S[1, 2, 1, true, 1]`

```katlang
F = tick()
A = F
B = { F }
C = F + 0
A(), B(), C(), F
```
⇒ `S[1, 2, 1, 1]`

`A()` is `F`'s fresh call and establishes `F`'s empty entry, `B()` forwards freshly, and the formula reads `F`'s entry.

`Bad = 1 / 0` / `Ignore(f) = 0` / `Ignore(Bad)` is `0`, while `Bad = 1 / 0` / `Read(f) = f + 1` / `Read(Bad)` is `DivisionByZero`. `Square(x) = x * x` / `Apply(f) = f(3)` / `Apply(Square)` is `9`, while `Square(x) = x * x` / `Apply(f) = f(3)` / `Apply(Square())` is `NotAnAlgorithm` and `Square(x) = x * x` / `Read(f) = f + 1` / `Read(Square())` is `ArityMismatch`. `Only(*xs) = tick()` / `Only, Only(), Only, Only(9)` is `S[1, 2, 1, 3]`, and `Head(x, *rest) = x` / `Head` is `ArityMismatch`. `Seven = 7` / `Apply0(f) = f()` / `Apply0(Seven)` is `7`, while `Apply0(f) = f()` / `Apply0(7)` is `NotAnAlgorithm`.

<a id="law-ho-01"></a>

### HO-01 — A callable passed by name is the same callable at the receiver

- The callable forms of [ALG-02](#law-alg-02) can supply a user parameter `f`, including prelude `if`, Math functions under canonical or lowercase names, host operations and callable aliases.
- **Binding.** A plain, unrepeated parameter receives the cell without demanding it ([NEED-01](#law-need-01)). [NEED-04](#law-need-04) covers inspecting patterns and repeated names. Passing `f` on preserves that cell ([NEED-08](#law-need-08)).
- **Members.** The receiver can navigate `f.X` under the original lexical ownership ([RES-07](#law-res-07)). A transparent reference passes the target's identity and members. A carrier passes its own identity and only its own members ([FWD-03](#law-fwd-03)).
- **Value.** Reading `f` asks for the written argument's VALUE ([PAR-01](#law-par-01), [CALL-06](#law-call-06)). A bare callable gives its zero-argument verdict ([CALL-05](#law-call-05)), with a property read where eligible ([PROP-04](#law-prop-04)).
- **Invocation.** `f(args)`, dot fallback `a.f` and a builtin invoking slot use CALLABLE alone ([NEED-06](#law-need-06)). Each invocation is fresh and uses the consumer's exact supply, even through a carrier ([NEED-05](#law-need-05)). [FWD-04](#law-fwd-04) covers a runtime target's binding cell. [PROP-06](#law-prop-06) determines the publication origin.

**Qualifications**
- A value-bound parameter is not callable, and the same holds in a builtin invoking slot (HO-04): `Apply(f) = f(4)` / `Apply(7)` is `NotAnAlgorithm`.
- Transport does not make an empty call valid: `Pair(x) = x, x + 1` / `Use(p) = p()` / `Use(Pair)` is `ArityMismatch`, and `Inc(x) = x + 1` / `F(g) = g` / `F(Inc)` is `ArityMismatch`, the zero-argument demand made at the read.
- A member that depends on a parameter needs that parameter's activation, which transport alone does not supply (RES-08): `Pair(x) = { public K = x` / `  x, x + 1 }` / `Use(p) = p.K` / `Use(Pair)` is `LocalOnlyProperty`.
- A capture has no callable identity, so it passes none ([ALG-02](#law-alg-02), [SUP-07](#law-sup-07)).
- A clause-family binder keeps a supplied callable as an ordinary binder does. Family arguments have a value role (PAR-07), so lifting can turn the reference into a call before binding. [PAT-07](#law-pat-07) compares `App(Inc, 5)` in a closed wrapper and at the inferring root.

**Examples**

```katlang
Fact(0) = 1
Fact(n) = n * Fact(n - 1)
Inc(x) = x + 1
Apply(f, x) = f(x)
Apply(Inc, 4), Inc(4), Apply(Fact, 4), Fact(4), Apply(count, [7, 8]), count([7, 8]), Apply(abs, -3), abs(-3), Apply({y * 2}, 4), Apply(trace, 9)
```
⇒ `S[5, 5, 24, 24, 2, 2, 3, 3, 8, 9]`, with host log `[trace(9)]`.

```katlang
B = { public W = 3
  public H(x) = x + W
  10, 20 }
Use(p) = p.W, p.H(1), p, p.count
Use(B)
```
⇒ `S[3, 4, S[10, 20], 2]`

```katlang
Lib = { public X = 1 }
A = Lib
Get(p) = p.X
F(x) = x + 1
C = { public M = 2
  F }
Nav(p) = p.M
Call(p) = p(1)
Get(A), Get(Lib), Nav(C), Call(C)
```
⇒ `S[1, 1, 2, 2]`

`Lib = { public X = 1 }` / `C = { Lib }` / `Get(p) = p.X` / `Get(C)` is `UnknownName`: a carrier inherits no member. `Pick(f) = f(true, trace(1), trace(2))` / `Pick(if), if(true, trace(1), trace(2))` is `S[1, 1]`, with host log `[trace(1), trace(1)]`: `if`'s laziness survives the channel. `Inc(x) = x + 1` / `Apply(f) = 2.f, [1, 2].map(f), Pass(f)` / `Pass(g) = g(10)` / `Apply(Inc)` is `S[3, L[2, 3], 11]`. `A = tick()` / `Twice(f) = f() + f()` / `Twice(A), A` is `S[3, 1]`: each `f()` is fresh, and the first establishes `A`'s empty entry (PROP-06).

<a id="law-ho-02"></a>

### HO-02 — The callback law: ordinary calls over ready values and an eager `reduce`

- `map(c, F)` and `filter(c, F)` call `F(element)` with one whole element of the collection's one-level view (COLL-03). Both stages invoke once for every input in order until the first failure or incompletion. Empty input needs no invocation (COLL-04).
- `reduce(c, F, initial)` supplies the completed element and the current accumulator as two ready values in `F(element, accumulator)`. Each call returns the entire next accumulator ([HO-03](#law-ho-03)).
- Each callback invocation uses those cells ([NEED-05](#law-need-05)). HO-03 specifies how each consumer uses the result.
- A callback may be a user algorithm, block, clause family, builtin, Math function, host operation or alias of any of these.
- **`reduce` order.** After supply formation ([SUP-02](#law-sup-02)) and the three-argument check ([NEED-05](#law-need-05)), complete the collection, then evaluate `initial` once. [CALL-05](#law-call-05) governs the initial-accumulator report.
  - Empty input returns `initial` without projecting the reducer.
  - For nonempty input, project the reducer once. Invoke it once per item from left to right. The first failure ends the operation. Only work reached before termination is charged.
  - The accumulator is VALUE-only. It carries no callable identity, invocation plan or retained slice. Ordinary patterns and forwarding act on the computed value. Ignoring it leaves the order unchanged, and reading it several times never repeats a step.

**Qualifications**
- Callback parameters bind values only. A collection element carries no algorithm channel ([ALG-02](#law-alg-02)).
- An element is one argument whatever its value, `()` included: `Cnt(*xs) = xs.count` / `K(x) = 7` / `P(x) = true` / `filter([(), 1], P), map([()], K), map([(), 5], Cnt)` is `S[L[S[], 1], L[7], L[1, 1]]`. Inside the callee the element behaves as in the direct call: `W(x) = (x, 1).count` / `W(()), map([()], W)` is `S[2, L[2]]`.
- During binding only a structural pattern of the element's kind can open it (PAT-06). `LF([a, b]) = a * b` / `LF(n) = n` / `map([[2, 3], 4], LF)` is `L[6, 4]`.
- A callback returns one value (HO-03). A loop step receives the current state slots and supplies rows to the loop (LOOP-02, LOOP-03). Both admit families and builtins (LOOP-08).
- See [Eager `reduce`](../design/language-rules/sequences-lists-and-calls.md#eager-reduce) for fold execution and failure reports.

**Examples**

```katlang
AddPair((x, y)) = x + y
Cnt(*xs) = xs.count
Acc(x, *acc) = acc
Coll(*xs) = xs
map([(1, 2), (3, 4)], AddPair), map([(10, 7), 20], Cnt), reduce([9], Acc, ((1, 2), 3)), [(1, 2)].map(Coll), filter([(1, 2), 3], {x == 3})
```
⇒ `S[L[3, 7], L[1, 1], L[S[S[1, 2], 3]], L[L[S[1, 2]]], L[3]]`

```katlang
Only(*xs) = tick() + xs.count
map([1, 2], Only), Only
```
⇒ `S[L[2, 3], 3]`

The callbacks take ticks 1 and 2. Each adds 1 for its single argument. The bare `Only` then takes tick 3 and adds 0 for its empty collector.

`filter([1, 2, 3], { x + tick() * 0 > 1 }).count, tick()` is `S[2, 4]`: the stage completes before counting, with one predicate call per candidate. With `Pick(item, acc) = item`, both `reduce([1, 2], Pick, 1 / 0)` and `reduce([1 / 0, 2], Pick, 0)` give `DivisionByZero` before any reducer call. With `R(item, acc) = if(item == 1, 1 / 0, item)`, `reduce([1, 2], R, 0)` fails on the first step. `reduce([], 1 / 0, 7)` gives `7`. With `Zero() = 0` and `Call(item, acc) = acc()`, `reduce([1], Call, Zero)` gives `NotAnAlgorithm` because the accumulator is the value `0`.

`Add(x, y) = x + y` / `map([(1, 2)], Add)` is `ArityMismatch`, exactly as `Add(x, y) = x + y` / `Add((1, 2))` is `ArityMismatch`. `Sub(e, acc) = acc - e` / `reduce([1, 2, 3], Sub, 100), Sub(3, Sub(2, Sub(1, 100)))` is `S[94, 94]`.

<a id="law-ho-03"></a>

### HO-03 — A callback returns its ordinary call result: `map` stores it as one element, `reduce` passes it as the next accumulator; `filter` needs a Boolean

- **Callback results.** Apply ordinary binding and dispatch to the ready values in [HO-02](#law-ho-02) for every callable, including a clause family ([PAT-11](#law-pat-11)), alias, builtin, Math member or host operation. The call boundary delivers one whole value ([VAL-06](#law-val-06)). If the rows supply several items, including through a spread, they form one sequence. `()` and `[]` are ordinary results. Neither `map` nor `reduce` opens the result or checks its cardinality.
- **`map`.** After the input completes, invoke the transform once per completed element in order. Store each whole result as one list element.
- **`reduce`.** Fold from left to right. After the input completes, evaluate `initial` once. Empty input returns that value without projecting the reducer. Otherwise project the reducer once. At each step pass two ready values, the completed item first and the previous completed accumulator second. The whole result becomes the next accumulator. Return the final accumulator.
- **Failure.** The first failure ends the operation. This includes binding, dispatch, a failed value demand, output-less invocation (VAL-05) and a resource refusal. A later candidate or downstream reader never runs (RUN-03, RUN-07).
- **`filter`.** A `filter` predicate result must be a Boolean (BOOL-02).
- **Written arguments.** Even for pure, deterministic, total computations, equal element values alone cannot justify rewriting a fold as nested source calls. A written argument can carry callable identity, a capturable invocation or a retained collector slice. Repeated names can distinguish a callable from its value ([NEED-04](#law-need-04), [NEED-05](#law-need-05)).

**Qualifications**
- Expanding callbacks into source calls can change argument demand, effect order, random draws, resource consumption and error timing. A map obtains its complete input before the first transform runs, while an expanded ordinary call can skip an unused argument: `L = [1 / 0, 2]` / `F(x) = 0` / `map(L, F)` is `DivisionByZero`, while `[F(L[0]), F(L[1])]` is `L[0, 0]`. With `R(x, acc) = x`, `reduce([1, 2], R, 1 / 0)` gives `DivisionByZero` and `R(2, R(1, 1 / 0))` gives `2`. With `Sub(x, acc) = x - acc`, `[tick(), tick()].reduce(Sub, 0), Sub(tick(), Sub(tick(), 0))` gives `S[1, -1]`.
- `()` is an ordinary element and accumulator. It never means "skip this element" or "keep the previous accumulator", and `filter` is the way to omit elements.
- A callback with an unintended extra output row is valid and yields a sequence value the author did not mean, exactly as its direct call would. An error, if any, arises where that value is used: `Net(x) = x, x * 2` / `sum(map([1, 2], Net))` is `TypeMismatch`.
- `initial` follows the ordinary value-slot rules ([HO-04](#law-ho-04)). With `Sub(e, acc) = acc - e`, `reduce([], Sub, 7)` is `7`.
- A loop step's rows are its next state, not a call result (LOOP-03). With `Step(x) = x, x`, `map([5], Step)` is `L[S[5, 5]]`, while `Step(5).repeat(2)` is `ArityMismatch`: the first round leaves two state slots, which the one-parameter step cannot bind.
- A callback body whose row is a completed loop returns that loop's one value (LOOP-07), and so does its spread: `Fib(x, y) = y, x + y` / `[0, 1].map({ Fib(x, 1).repeat(2) }), [0, 1].map({ Fib(x, 1).repeat(2)* })` is `S[L[S[1, 2], S[2, 3]], L[S[1, 2], S[2, 3]]]`.

**Examples**

```katlang
D(x) = x, x
G(x) = D(x)
H(x) = (x, x)
Id(x) = x
R(x, acc) = x, acc
[D(1)], map([1], D), map([1], G), map([1], H), map([(), 1, [], 2], Id), reduce([1, 2], R, 0)
```
⇒ `S[L[S[1, 1]], L[S[1, 1]], L[S[1, 1]], L[S[1, 1]], L[S[], 1, L[], 2], S[2, S[1, 0]]]`

With `A = 7` / `Same(x, x) = true` / `Same(x, y) = false` / `R(n, a) = Same(n, 7)`, `reduce([7, A], R, 0)` gives `true` because both list elements are completed sevens. `R(A, R(7, 0))` gives `false` because `n` passes on `A`'s callable identity. `R(A(), R(7, 0))` gives `true` because the call result matches `7`. With `R(n, a) = a + if(Same(n, 7), 1, 0)` the same three programs use every accumulator and give `2`, `1` and `2`.

```katlang
R(x, acc) = tick() * x + acc
reduce([1, 2], R, 0)
```
⇒ `5`. The two steps draw `1` then `2`. In a fresh run `R(2, R(1, 0))` gives `4` because the outer call draws `1` before it asks for the inner call.

`L = [tick(), tick()]` / `F(x) = tick()` / `map(L, F)` is `L[3, 4]`. Both source ticks precede the calls to `F`. With the same `L` and `F`, `[F(L[0]), F(L[1])]` is `L[1, 2]`, and the elements of `L` never run. `Lib = { public V = 1 }` / `F(x) = Lib` / `map([1], F)` is `MissingOutput`: an algorithm without output is never `()`. `filter([1, 2], {x})` is `TypeMismatch`, and so is `P(x) = x > 1, x < 5` / `filter([2], P)`.

<a id="law-ho-04"></a>

### HO-04 — Forwarding preserves the algorithm channel: invoking slots call the named callable, value slots read its value

- **Invoking slots.** An invoking slot uses the forwarded callable ([HO-01](#law-ho-01)). With `Apply(f, xs) = map(xs, f)`, `Apply(F, xs)` and `map(xs, F)` select the same callable when needed, even if `F` accepts zero arguments. Forwarding the cell invokes nothing ([NEED-08](#law-need-08)).
- **Callbacks.** `map` and `filter` complete the collection and check controls even on empty input ([COLL-04](#law-coll-04)). Project CALLABLE only for the first invocation. Empty input skips projection, so an unused callback performs no work and cannot fail.
  - A missing identity at invocation gives `NotAnAlgorithm`. Projection never demands the projected cell's own VALUE but may demand a runtime receiver. A failed projection keeps its error kind ([NEED-06](#law-need-06), [CR-16](#law-cr-16)).
  - `map([trace(1), 2], 5)` is `NotAnAlgorithm` after `trace(1)`. `map([1], 7).count` is also `NotAnAlgorithm`.
- **Value slots.** A value slot reads the forwarded parameter's VALUE when needed ([PAR-01](#law-par-01), [CALL-06](#law-call-06)), including an eligible property read ([PROP-04](#law-prop-04)). In `reduce`, [HO-02](#law-ho-02) places the one demand for `initial` after the collection completes and before any reducer projection. [CALL-05](#law-call-05) governs rejection of the initial accumulator.
- **Loop steps.** The `meta` slot captures a written invocation ([CR-2](#law-cr-2)). The loop prepares its initial cells without demanding ordinary argument VALUE ([LOOP-01](#law-loop-01)) before `repeat` demands its count ([CR-9](#law-cr-9)). Only an iteration needs the captured callee's CALLABLE ([CR-13](#law-cr-13), [LOOP-08](#law-loop-08)). Completion can still demand initial values after zero rounds ([LOOP-07](#law-loop-07)).

**Qualifications**
- Each callback or step invocation is fresh and neither reads, claims nor fills the callee's entry. An explicit `f()` through a forwarded parameter can qualify for publication ([PROP-06](#law-prop-06), [LOOP-07](#law-loop-07)).
- A forwarded clause family returns its ordinary call result as a callback, exactly as when it is passed directly ([HO-03](#law-ho-03), [PAT-11](#law-pat-11)).

**Examples**

```katlang
OnlyCount(*xs) = count(xs)
ApplyMap(f, xs) = map(xs, f)
ApplyMap(OnlyCount, [1, 2]), map([1, 2], OnlyCount), OnlyCount
```
⇒ `S[L[1, 1], L[1, 1], 0]`

```katlang
Init = tick() * 10
Step(x, acc) = x + acc
R(f, xs, i) = reduce(xs, f, i)
R(Step, [1, 2], Init), Init, reduce([1, 2], Step, Init)
```
⇒ `S[13, 10, 13]`: the value slot shares the cache, with one tick.

`OccurrenceCount = filter(values, predicate).count` / `OccurrenceCount((1, 2), {n mod 2 == 0})` is `1`. `A = tick()` / `map([], A), A` is `S[L[], 1]`, and an unused step never ticks either: `A = tick()` / `A(5).repeat(0)` is `5`. A callback slot's invocations are fresh and never read the callee's entry ([PROP-06](#law-prop-06)). `F(0) = 10` / `F(n) = n` / `Fwd(f, xs) = map(xs, f)` / `Fwd(F, [0, 5])` is `L[10, 5]`.

`N = randomInt(1, 50)` / `S(x) = x + 1` / `S(0).repeat(N) == N` is `true`. `Step(x) = 5` / `Step(1 / 0).repeat(1)` is `5`, while `Step(x) = 5` / `Step(1 / 0).repeat(0)` is `DivisionByZero`. `Run(f) = repeat(f(0), 1)` / `Run(5)` is `NotAnAlgorithm`, at the first iteration. `Bad = trace(1) / 0` / `Add(x, y) = x + y` / `G(v) = reduce([1], Add, v)` / `G(Bad)` is `DivisionByZero` with host log `[trace(1)]`.

`A = 7` / `ApplyMap(f, xs) = map(xs, f)` / `ApplyMap(A, [1, 2])` is `ArityMismatch`: `A` has callable identity and declares no parameters. `Through(xs, f) = map(xs, f)` / `Through([1], 5)` is `NotAnAlgorithm`, and `Through(xs, f) = map(xs, f)` / `Through([], trace(1))` is `L[]` with an empty host log. `map([1, 2], 5)` is `NotAnAlgorithm`, and so are `map([1, 2], 1 / 0)`, `filter([1], 1 / 0)` and `reduce([1], 5, 7)`: the division is never evaluated. `map([], 5), filter([], 5), reduce([], 5, 7)` is `S[L[], L[], 7]`.

<a id="law-ho-05"></a>

### HO-05 — Recursion is by name, and every call is a fresh activation whose parameters shadow inherited bindings

- **Recursion by name.** A named algorithm or clause family may call itself or its siblings by name, including mutually. Declaration order is irrelevant: the owner walk resolves the name to the declaration (RES-01, RES-10).
- **Fresh activations.** Every call, whether direct, dotted (`x.F`), through a callback, or through a forwarded parameter, is a fresh activation. Its parameters shadow every inherited binding of the same name on every channel, so an outer callback or caller binding never leaks into the recursive call (PAR-01). The properties declared under it are that call's own, whether or not they read its parameters ([PROP-08](#law-prop-08)).
- **Anonymous blocks.** A brace block has no name of its own. It recurses only by receiving a callable, for example itself, as an argument.
- **Depth.** Recursion depth is bounded only by host policy (RUN-03). The language guarantees no particular depth.

**Qualifications**
- Runaway recursion such as `Loop(n) = Loop(n + 1)` ends in a structured resource error (`EvaluationDepthExceeded` or `EvaluationStackExhausted`), never a crash. Which limit fires, and at what depth, is host policy (RUN-03, RUN-01).
- An alias hop is no call, so it adds no activation (FWD-03).
- Recursion through loop steps is outside the depth protocol. The loop-nesting limit bounds it (`EvaluationLoopNestingExceeded`; LOOP-08, RUN-03).

**Examples**

```katlang
Factorial = if(n == 0, 1, Factorial(n - 1) * n)
IsEven(n) = if(n == 0, true, IsOdd(n - 1))
IsOdd(n) = if(n == 0, false, IsEven(n - 1))
Fix(f, n) = f(n, f)
Outer(n) = map([3, 4], Factorial), n
Factorial(5), map([0, 1, 2], Factorial), IsEven(10), IsOdd(7), Fix({if(k == 0, 1, k * s(k - 1, s))}, 5), Outer(100)
```
⇒ `S[120, L[1, 1, 2], true, true, 120, S[L[6, 24], 100]]`

A recursive dot call binds the current activation: `R(values) = { list = atoms(values)` / `  if(list.count <= 1, list, list.skip(1).R) }` / `R((1, 2, 3, 4))` is `L[4]`. A local belongs to its activation: `Sum(n) = { Here = n` / `  if(n == 0, 0, Here + Sum(n - 1) + Here * 0) }` / `Sum(4)` is `10`.

## COLL — Collection builtins: one collection argument, one-level view, exact-list results

The prelude has 22 builtins: `if while repeat atoms range filter map order orderDesc count contains first last distinct take skip min max sum avg reduce tick`, plus the C#-only Math surface (OP). A **collection builtin** is one of `filter map order orderDesc count contains first last distinct take skip min max sum avg reduce`; it binds one `collection` argument plus fixed **controls** (its other arguments) and reads the bound value through the **view** (COLL-03). This family also owns `atoms` and `range`, which produce collections. `if` is BOOLCMP's, `while` and `repeat` are LOOP's, and `tick` is RUN-09's. Callback binding in `map`/`filter`/`reduce` is HO-02 and HO-03, `first`/`last` as selection is SEQ, shadowing of builtin names is RES-06, dotted spelling is DOT, the value demand and property cache in value slots are CALL and PROP, and the Decimal128 specifics of `min`/`max` (OP-13) and `avg` (OP-12) are OP.

<a id="law-coll-01"></a>

### COLL-01 — Each builtin has exactly one signature and one behavior contract; none is overloaded by the kind of its input

- Every prelude builtin is a fixed-arity callable with exactly one signature and no optional parameters:
  - `if(condition, whenTrue, whenFalse)`, `atoms(value)`, `range(start, stop)` and `tick()`;
  - the collection builtins' signatures (COLL-02), including `reduce(collection, reducer, initial)`, whose `initial` is never optional;
  - `while(meta step)` (1 argument) and `repeat(meta step, count)` (2), whose `step` is a META parameter capturing the supplied call whose arguments are the initial state (LOOP).
- No builtin is overloaded by the kind of its input. Each has one behavior and one result contract, whatever it receives:
  - a sequence, a list and a scalar are read through the same view (COLL-03), which is one interpretation of the bound value, not an overload;
  - the result kind never follows the input kind (COLL-04);
  - a string is one opaque item, never a character collection.
- Evaluation-time arity and the absence of count-based overloading are CALL-01. A builtin passed by name is the same callable at the receiver (HO-01).

**Qualifications**
- Shadowing a builtin name is RES-06's: a nearer property or parameter replaces it completely.
- `.string` is a dot-only intrinsic, not a prelude callable (DOT); `load` is a directive (MOD); Math members have their own signatures (OP).

**Examples**

```katlang
order((3, 1, 2)), order([3, 1, 2]), order(5), count('abc'), take('abc', 1), contains('abc', 'a'), contains(('abc', 'a'), 'a')
```
⇒ `S[L[1, 2, 3], L[1, 2, 3], L[5], 1, L['abc'], false, true]`

Bare `count` at the root and `reduce([1, 2], {x + y})` are `ArityMismatch`, each reporting its one signature; `tick(1)` is `ArityMismatch`.

<a id="law-coll-02"></a>

### COLL-02 — A collection builtin binds exactly one `collection` argument plus fixed controls; argument boundaries are never altered before binding

| Builtins | Signature |
|---|---|
| `count`, `sum`, `avg`, `min`, `max`, `first`, `last`, `order`, `orderDesc`, `distinct` | `(collection)` |
| `take`, `skip` | `(collection, count)` |
| `contains` | `(collection, item)` |
| `map` | `(collection, mapper)` |
| `filter` | `(collection, predicate)` |
| `reduce` | `(collection, reducer, initial)` |

- Each is an ordinary fixed-arity callable. Assemble written and dot-injected arguments as for any call. The [supplied item count](#law-val-08) must be exactly 1 plus the number of controls.
- Apply [SUP-01](#law-sup-01) and [SEQ-03](#law-seq-03) to an unspread literal group, property, call or builtin result, selection or collecting parameter's list. Sibling arguments are never merged into one collection.
- Items supplied by a spread count toward the same arity ([NEED-05](#law-need-05)). To pass the items of several values as one collection, the caller re-groups them: `sum((A*, B*))`. For a formation failure under [SUP-02](#law-sup-02), `Bad = 1 / 0` / `take(Bad*)` is `DivisionByZero`.
- This is where a collection builtin differs from a user collecting parameter: `G(*v) = v.sum` accepts `G(3, 4)`, but `sum(3, 4)` is an arity error.

**Qualifications**
- A dotted receiver fills `collection` as an ordinary leading argument: `A.take(2)` is `take(A, 2)` (DOT). A collecting parameter's list passed unspread is the one collection: `Q(*args) = args.sum / args.count` / `Q(1, 2, 3), Q((1, 2)*)` is `S[2, 1.5]`, while `M(*values) = map(values*, {x})` / `M(1, 2)` is an arity error (three arguments).
- `if`, `atoms` and `range` are fixed-arity with no collection view. The initial state of `while` and `repeat` is the captured step call's own supply (LOOP).
- The `collection` slot and the value controls (`contains`'s `item`, `take`/`skip`'s `count`, `reduce`'s `initial`) are value positions: each is demanded at most once through the zero-argument value-demand law (CALL), `reduce`'s `initial` after the collection completes (HO-02); a named property is read through the property cache (PROP), and a failure is final. Callback controls receive the callable, are never VALUE-demanded, and are projected only when the builtin invokes them, so empty input skips projection (HO-02, COLL-04, NEED-06).
- The cardinality of the formed supply is checked before any non-spread demand, for builtins and user callables alike; each builtin then obtains its collection or retained slice (NEED-07). Ordinary data precedes value controls. On a retained collector, `take` validates its count before any slice demand, and `reduce` completes its input before `initial` ([COLL-04](#law-coll-04), [HO-02](#law-ho-02)). `count(1 / 0, 2)` is `ArityMismatch`, while `take('a', 1 / 0)` is `DivisionByZero`: `'a'` is a valid one-item collection, so the count is demanded next.

**Examples**

```katlang
A = 1, 2
B = 3, 4
sum((A*, B*)), sum((1, 2, 3)), [1, 2, 3].sum, A.count, count(A)
```
⇒ `S[10, 6, 6, 2, 2]`

`count(1, 2, 3)`, `count([1, 2, 3]*)`, `sum(A, B)` and `take((1, 2, 3))` are `ArityMismatch`.

<a id="law-coll-03"></a>

### COLL-03 — The bound collection is read through ONE post-binding level; `count` counts exactly those items

- After binding, a collection builtin reads the positions of its `collection` argument through the one-level view ([SEQ-03](#law-seq-03)). For a retained collector, [NEED-07](#law-need-07) specifies which builtins read the slice directly.
- `count(c)` is the number of those positions, so a nested sequence or list counts once. There is no `arity` or `length` builtin, and [VAL-08](#law-val-08) distinguishes element count from call and output arity.
- The view applies only to the bound collection. It is never applied to an argument before binding, to a control, or to a user parameter: a parameter receives the value whole, and only its later use as a builtin's collection is viewed.
- An argument view `R.Arguments` is a facet of a call reference ([VAL-01](#law-val-01)). For the view as the whole collection or as an element, apply [CR-10](#law-cr-10).

**Qualifications**
- A collecting parameter makes one list item per argument: `Cnt(*xs) = xs.count` / `Cnt((10, 7)), Cnt((10, 7)*), count((10, 7))` is `S[1, 2, 2]` (VAR).
- A control is one value compared whole, never viewed: `contains([(1, 2), 3], (1, 2))` is `true`, but `contains((1, 2), (1, 2))` is `false`, because the collection `(1, 2)` views as the items `1` and `2`.
- `count({})` is `MissingOutput` blamed at the argument (CALL).
- A parameter holds the value whole: `L(xs) = xs.count` / `L(range(1, 10)), L((1, 2, 3))` is `S[10, 3]`.
- `count` returns the one-level length of an ordinary value. `[trace(1), trace(2)].count` is `2` after both calls. A retained collector or argument view has a supply length independent of ordinary argument VALUE demands (NEED-07, CR-10).
- A `filter` that feeds `count` reads the same view: `7.filter{x > 1}.count` is `1` and `().filter{x > 1}.count` is `0`.

**Examples**

```katlang
count((1, [2], 3)), count([1, 2, 3]), count(7), count('abc'), count(true), count(()), count([]), count(((1, 2), (3, 4))), count(([], []))
```
⇒ `S[3, 3, 1, 1, 1, 0, 0, 2, 2]`

```katlang
G(a, b) = a + b
F(meta c) = count(c.Arguments), first(c.Arguments)
F(G(7, 1 / 0))
```
⇒ `S[2, 7]`

In the same `F`, `sum(c.Arguments)` is `TypeMismatch`.

<a id="law-coll-04"></a>

### COLL-04 — Collection stages finish their ordinary results in order

- `filter`, `map`, `order`, `orderDesc`, `distinct`, `take`, `skip`, `range` and `atoms` each return ONE exact list value with emitted count 1: no items give `[]`, one item gives `[item]` (never erased to the item), many give `[a, b, …]`.
- Kept elements are stored exactly: nested sequences and lists stay elements. The result kind never depends on the input kind or the input's element count.
- `count`, `sum`, `avg`, `min` and `max` return one number, and `contains` returns one Boolean, each with emitted count 1. `first` and `last` select one stored element (SEQ-05).
- A builtin result re-enters every receiver as one value ([SEQ-03](#law-seq-03)). To supply a list's items use an explicit spread ([SUP-02](#law-sup-02)). A list never equals a sequence ([CMP-03](#law-cmp-03)).
- Obtain the complete ordinary input and prepare controls in builtin order. A `map` or `filter` checks prepared controls against its metadata even on empty input. An empty input does not require the callback's callable identity. On nonempty input project it before the first call.
- `map` calls its mapper once per input, in order. Each successful call contributes one whole result, including a sequence or `()`. A successful map has exactly the input length.
- `filter` applies its predicate in order and requires a Boolean after every call. It keeps exactly the accepted inputs in their original order.
- A failure or incompletion prevents later work. On success the next stage receives the complete result. `take` returns the first items up to its count, clamped to the available length, with an empty result for a nonpositive count. A subsequent `take`, selection or `count` cannot suppress an earlier call.

**Qualifications**
- `reduce` returns its final accumulator as one value, not necessarily a list. Its callback results, like `map`'s, are ordinary call results (HO-03).
- Over a retained collector, `take` instead demands the kept cells in order when called and returns an exact list of those values (NEED-07, COLL-08).
- `M = [1, 2, 3].map{trace(x)}` / `M[1], M[1], M.count` logs 1, 2 and 3 once each, before the first selection. All readers reuse the same property entry (PROP-04). Explicit calls retain their fresh bindings.
- C# reserves the known map length before any mapper call and the exact filter length after the last successful verdict (RUN-03).

**Examples**

```katlang
take((1, 2, 3), 2) == [1, 2], take((1, 2, 3), 2) == (1, 2), take(((1, 2), (3, 4)), 1), range(3, 3), filter([1, 2], {x > 5}), map((1, 2), {x * 10}), distinct(((), ())), order(5)
```
⇒ `S[true, false, L[S[1, 2]], L[3], L[], L[10, 20], L[S[]], L[5]]`

```katlang
G(*a) = a
G(take((1, 2, 3), 2)), G(take((1, 2, 3), 2)*), take((1, 2, 3), 2)*
```
⇒ `S[L[L[1, 2]], L[1, 2], 1, 2]`

`[1, 2].map{if(n == 1, 10, 1 / 0)}.first` and `[1, 0].filter{1 / n > 0}.take(1)` both raise `DivisionByZero`. `count(map([1, 2], 7))` raises `NotAnAlgorithm`. Both `map([], 7)` and `filter([], 7)` return `L[]`. With `Draw(x) = x + tick()`, `map(map([0, 0], Draw), Draw)` yields `L[4, 6]`.

<a id="law-coll-05"></a>

### COLL-05 — Numeric collection builtins accept only single numbers; the empty-collection policy is fixed per builtin

- Once the input completes successfully ([COLL-04](#law-coll-04)), `sum`, `avg`, `min`, `max`, `order` and `orderDesc` check the items of the bound one-level view in input order. The first item that is not a single number raises `TypeMismatch`. No item is converted, flattened or skipped.
- The error exposes four fields as structured data independently of its displayed message. They are the canonical builtin that performed the check, the item's zero-based index in that view, the expected kind `Number` and the actual [VAL-01](#law-val-01) kind (`String`, `Boolean`, `Sequence`, `List` or `CallReference`). Indexing follows any transformation or spread and precedes sorting. A scalar has index zero.
- Only this check supplies those fields. A failure during construction keeps its original error, including any inner builtin's detail. Refusing a whole argument view ([CR-10](#law-cr-10)) precedes item checking. As an item, a reference or its argument view has kind `CallReference`. Reporting the kind inspects no nested items and demands no captured argument.
- The empty-collection policy is fixed per builtin:

| Builtins | Result for an empty collection |
|---|---|
| `count`, `sum` | `0` |
| `order`, `orderDesc`, `distinct`, `take`, `skip`, `filter`, `map` | `[]` |
| `contains` | `false` |
| `reduce` | The empty fold's result comes from `initial` ([HO-02](#law-ho-02)). See [CALL-05](#law-call-05) for its rejection report. |
| `min`, `max`, `avg` | `IllegalInEval`: at least one item is required, and there is no default such as `0` or `()` |
| `first`, `last` | `BadIndex`, exactly as `()[0]` (SEQ-04) |

- An empty collection SUPPLIED as the argument (`()` or `[]`) is not an omitted argument: `count(())` is `0`, while `count()` is an arity error (COLL-02).

**Qualifications**
- `count`, `distinct`, `contains`, `first`, `last`, `take`, `skip`, `filter` and `map` accept any item kind.
- IEEE specials are numbers: with `N = sqrt(-1)`, `sum((1, N))` is `NaN` (OP).

**Examples**

```katlang
sum(()), sum([]), count([]), order(()), orderDesc([]), distinct(()), take([], 3), skip((), 1), contains([], 1), filter([], {x > 0}), map((), {x})
```
⇒ `S[0, 0, 0, L[], L[], L[], L[], L[], false, L[], L[]]`

`sum([10, 20, 'hello', 40])` raises `TypeMismatch` for `sum` at index `2`, with expected kind `Number` and actual kind `String`.

`min(())`, `max([])` and `avg([])` are `IllegalInEval`; `first([])` and `last(())` are `BadIndex`; `sum((1, true))`, `sum((1, 'a'))`, `sum(((1, 2), (3, 4)))`, `order((3, [1]))`, `avg((1, ()))` and `sum(true)` are `TypeMismatch`; `sum(5)` is `5`.

<a id="law-coll-06"></a>

### COLL-06 — Aggregates and sorts are defined over the viewed numbers: `order` sorts ascending, `orderDesc` sorts descending, and both keep equal numbers in input order

- Over the numeric items of the view (COLL-05):
  - `sum` is their total, accumulated left to right from `0`;
  - `avg` is their mean (OP-12);
  - `min` and `max` return the smallest and the largest item, always an item of the collection (OP-13);
  - `order` sorts the items in ascending order;
  - `orderDesc` sorts the items in descending order.
- Both sorts preserve the original relative order of equal-valued items. That is the order in which the collection presents its items to the sort, including after a transformation such as `map`. Of two positions that compare equal, the earlier one always comes first.
- The direction changes only the ordering of unequal values. Sorting a result again in the same direction preserves every position's representation.
- Both sorts keep duplicates and every input element with its exact numeric representation (VAL-11): a tie never replaces or canonicalizes a representative. The arrangement never depends on the host's sort algorithm.
- The comparison relation of `order` and `orderDesc` is a total preorder on numbers (not the IEEE `totalOrder` predicate). `-Infinity` and `Infinity` take the extremes. `0` and `-0`, and equal values written with different quanta (`1`, `1.0`, `1.00`), compare equal and so tie. NaN sorts before every other value: first in `order`, last in `orderDesc`.
- This relation is neither the ordering operators' (IEEE, where every comparison with NaN is `false`; CMP-05) nor `min`/`max`'s (IEEE minimum and maximum with the zero-sign rule; OP-13). So `min`/`max` are not always `first(order(…))`/`last(order(…))` on signed zeros and NaN.

**Qualifications**
- Equal numbers are those equal under `==` (VAL-11). No representation is preferred among them: `orderDesc((0, -0))` is `[0, -0]` and `orderDesc((-0, 0))` is `[-0, 0]`.
- Zero sign, quantum ties and NaN exist only on the Decimal128 tier (C#-only; spec `order-is-stable`, `nan-equality-vs-ordering`). Lean models the integer shadow (`sortIntsAsc` and `sortIntsDesc`, one stable insertion sort in two directions), where ties and NaN are unobservable.
- The position of NaN is the comparison convention of the C# numeric type and is not a chosen language law.

**Examples**

```katlang
N = (1e6144 * 10) - (1e6144 * 10)
order((1.0, 1, 0.5)), orderDesc((1.0, 1)), order((0, -0)), orderDesc((0, -0)), order((1, N, -1)), orderDesc((1, N, -1))
```
⇒ `S[L[0.5, 1.0, 1], L[1.0, 1], L[0, -0], L[0, -0], L[NaN, -1, 1], L[1, -1, NaN]]`

```katlang
Numbers = [2.0, 1, 2.00, 3]
Once = orderDesc(Numbers)
order(Numbers), Once, orderDesc(Once), first(orderDesc([2.0, 1, 2.00])).string
```
⇒ `S[L[1, 2.0, 2.00, 3], L[3, 2.0, 2.00, 1], L[3, 2.0, 2.00, 1], '2.0']`

<a id="law-coll-07"></a>

### COLL-07 — `contains` tests membership and `distinct` keeps first representatives at the top level

- `contains(collection, item)` is `true` if and only if some item of the view equals `item` under [VAL-11](#law-val-11). Otherwise it is `false`.
- `distinct(collection)` keeps the first occurrence of each class of equal view items ([VAL-11](#law-val-11)), in written order, as one exact list.
- Both compare at the top level of the view only; there is no recursive search. A nested item is compared as a whole value. Items of different kinds are unequal and never an error, so a sequence never equals a list and `true` never equals `1`. Neither requires numeric items.

**Qualifications**
- When two numbers compare equal under [CMP-05](#law-cmp-05), `distinct` keeps the first number's representation. For example, `distinct((1.0, 1))` is `[1.0]` and `distinct((1, 1.0))` is `[1]`.
- Both read the collection's top-level positions in order at binding. Only `contains` then demands an `item` argument ([CALL-03](#law-call-03), [COLL-02](#law-coll-02)).
- `contains` completes its collection and then its item (CMP-03), even for an empty collection. Only then does it compare. Every element has finished, including those beyond a possible match. Likewise `distinct` receives the complete input. For example, `contains([[trace(1)], 2], [1])` is `true` after `[trace(1)]`.
- NaN equals NaN under `==`, so `distinct` collapses NaNs and `contains((1, N), (-3) ^ 0.5)` is `true` with `N = (-2) ^ 0.5` (C#-only, spec `nan-equality-vs-ordering`).

**Examples**

```katlang
distinct((1, 2, 1, (1, 2), (1, 2), [1, 2], 'a', 'a', true, true)), contains([(1, 2)], (1, 2)), contains([[1, 2]], (1, 2)), contains([1.0], 1), distinct((1.0, 1)), contains((1, 2, 3), 2), contains([1, [2]], 2), contains([true], 1)
```
⇒ `S[L[1, 2, S[1, 2], L[1, 2], 'a', true], true, false, true, L[1.0], true, false, false]`

<a id="law-coll-08"></a>

### COLL-08 — `take`/`skip` split the view at a whole-number count and saturate at both ends

- `take(collection, n)` returns the first `n` items of the view, and `skip(collection, n)` the items after the first `n`. Both keep written order and return exact lists.
- `n` must be one whole number: a numeric value with an integral value, so `2.0` is accepted. A count that is not a number is `TypeMismatch`, and a number that is not whole is `IllegalInEval`, the same whole-number control rule as `range` and `repeat` (LOOP-05). NaN and ±Infinity have no integral value and never saturate: `take(xs, 1e6000 * 1e6000)` is `IllegalInEval`.
- Counts saturate, without host overflow (`take([1, 2, 3], 1e40), skip([1, 2, 3], 1e40)` is `S[L[1, 2, 3], L[]]`):

| Count | `take` returns | `skip` returns |
|---|---|---|
| `n` at most `0` | `[]` | all items |
| `n` at least the input's element count | all items | `[]` |

- So for every valid `n`, `[take(xs, n)*, skip(xs, n)*]` equals the view of `xs` as a list.

**Qualifications**
- A scalar collection is one item: `take(5, 1)` is `[5]`.
- Ordinary input precedes the count, even when no items will be kept. `[1 / 0, 2].take(0)` fails with `DivisionByZero`. `L = [tick(), tick()]` / `P = L.take(1)` / `P[0], L[0], tick()` yields `S[1, 1, 3]`. Over a retained collector, `Prefix(*xs) = xs.take(0)` / `Prefix(1 / 0)` is `L[]` (NEED-07).
- Lean models the saturation over `Int` (`evalTakeCounted`, `evalSkipCounted`). It cannot write a fractional count, so whole-number validation is C#-only.

**Examples**

```katlang
Xs = [1, (2, 3), 4]
take(Xs, 2), skip(Xs, 2), take(Xs, -1), skip(Xs, -1), take(Xs, 10), skip(Xs, 10), take(Xs, 0), [take(Xs, 2)*, skip(Xs, 2)*] == Xs, take(Xs, 2.0)
```
⇒ `S[L[1, S[2, 3]], L[4], L[], L[1, S[2, 3], 4], L[1, S[2, 3], 4], L[], L[], true, L[1, S[2, 3]]]`

`take([1, 2, 3], '2')`, `take([1, 2, 3], true)` and `skip([1, 2, 3], [1])` are `TypeMismatch`; `take([1, 2, 3], 2.5)` is `IllegalInEval`.

<a id="law-coll-09"></a>

### COLL-09 — `range(start, stop)` is the inclusive run of integers in either direction, as one exact list

- `range(start, stop)` is a fixed two-argument builtin; there is no step or transform argument. Both bounds must be whole numbers. It returns ONE exact list of every integer from `start` to `stop` inclusive, ascending when `start <= stop` and descending when `start > stop`. `range(a, a)` is `[a]`, so a range is never empty.
- A bound that is not a number is `TypeMismatch` (`range(1, 'a')`, `range(true, 3)`, `range([1], 3)`), and a non-whole number is `IllegalInEval` (`range(1.5, 3)`).
- For written (non-spread) bounds, `start` is demanded and validated before `stop` is demanded. So `range('a', 1 / 0)` is `TypeMismatch` and `stop` is never evaluated: `range(trace('a'), trace(1) / 0)` logs only `trace('a')`. A binary arithmetic operator evaluates both operands before it validates either (OP-03). Math wrappers check each numeric type on demand ([CALL-03](#law-call-03)). Random wrappers also check each bound individually, but require an increasing half-open interval ([RAND-03](#law-rand-03)). Collection builtins demand the collection first, then its controls (COLL-02). For ordinary spreads see [SUP-02](#law-sup-02). Bounds received through [NEED-07](#law-need-07) or [CR-11](#law-cr-11) keep the demand order of non-spread bounds.

**Qualifications**
- `range((1, 5))` is an arity error because it is one argument, while `B = 1, 3` / `range(B*)` is `[1, 2, 3]`, because the spread supplies two slots (SUP). `range(1, 5, 2)` is `ArityMismatch`.
- On the Decimal128 tier the elements are written in canonical integer form whatever the spelling of the bounds: `range(1.0, 3)` is `[1, 2, 3]` (C#-only, spec `range-integral-bound-quantum`). A bound beyond 1e34 in magnitude and a result beyond the collection limit are host policy (RUN); only their error kinds are visible. Lean models `inclusiveRange` over `Int`.
- `range(…).filter(…).count` preserves range order: `range(5, 1).filter{trace(x) > 2}.count` traces 5, 4, 3, 2, 1.

**Examples**

```katlang
range(1, 5), range(5, 1), range(3, 3), range(-2, 2), range(1.0, 3), range(1, 4).count, range(1, 100).sum
```
⇒ `S[L[1, 2, 3, 4, 5], L[5, 4, 3, 2, 1], L[3], L[-2, -1, 0, 1, 2], L[1, 2, 3], 4, 5050]`

<a id="law-coll-10"></a>

### COLL-10 — `atoms` is the only recursive flattener and always returns one exact list of numbers

- `atoms(value)` takes exactly one argument. It collects every number reachable through sequence AND list boundaries, depth-first and left to right, into ONE exact list. Strings, Booleans and call references contribute nothing, and neither does an argument view nested inside the value. For a view as the whole argument apply [CR-10](#law-cr-10).
- It is the only builtin that opens values recursively: every other collection builtin opens exactly one level (COLL-03), and the spread marker opens one (SUP).
- It reads the whole value: every position of every list in it, depth-first (COLL-04). `atoms([[trace(1)], trace(2)])` is `L[1, 2]` after `[trace(1), trace(2)]`.
- The result is a list even for a single number (`atoms(7)` is `[7]`, never `7`), and `[]` when there are no numbers. Its content equals the host's numeric flattening of the same value; the two remain separate contracts.

**Qualifications**
- `atoms(1, 2)`, `atoms()` and `A = 1, 2` / `atoms(A*)` are arity errors.
- `atoms` is not a truth view and not a numeric coercion (BOOLCMP). Its output size is bounded by the host collection limit (RUN).

**Examples**

```katlang
atoms(7), atoms([(1, 2), [3, [4]], 5]), atoms(('a', true, 1, [2, (3)])), atoms(()), atoms([]), atoms(((1, (2, 3)), 4)), count(atoms([[1, 2], [3]])), atoms(7) == 7
```
⇒ `S[L[7], L[1, 2, 3, 4, 5], L[1, 2, 3], L[], L[], L[1, 2, 3, 4], 3, false]`

## PAT — Clause families and parameter patterns

KatLang has two pattern languages that share one surface syntax, `Name(pattern) = body`. The **family pattern language** (binders; number, string and Boolean literals; sequence patterns `(…)` and list patterns `[…]`, inside which a collecting binder may stand) is used by **clause families**, which Lean calls conditional algorithms. The **ordinary parameter-pattern language** (fixed, collecting and `meta` binders; sequence and list patterns) is used by every ordinary parameter list: single-clause definitions, callbacks and loop state. Both languages share one structural kind law and one singleton rule (PAT-06), and one classification decides which language a whole clause group gets (PAT-01). A **clause** is one `Name(pattern) = body` definition, its **head** is `Name(pattern)`, and its body is a **branch** of the family.

<a id="law-pat-01"></a>

### PAT-01 — A same-name clause group is classified as a whole: one literal-free binder/group clause is an ordinary algorithm, anything else is a clause family

- **One group.** All clause definitions `Name(pattern) = body` with the same name in one algorithm body form one clause group, whether or not they are contiguous and whatever declarations or rows sit between them. The group is one declaration with one visibility: its clauses must agree on `public` (SYN-04).
- **Ordinary algorithm.** The group elaborates to an ordinary algorithm if and only if it has exactly one clause whose head consists only of binders (fixed `x`, collecting `*xs` or `meta x`) and nested structural patterns, sequence `(…)` or list `[…]` alike (PAT-06). That head becomes the algorithm's closed explicit parameter-pattern list (PAR-04). A head with no item qualifies: it holds no literal, and its list is empty.
- **Clause family.** Every other group is a clause family as a whole: a group of two or more clauses, or a single clause with a number, string or Boolean literal anywhere in its head. A clause is never classified on its own.
- **Empty head (Q-46).** A written parameter list is complete and may be empty: `F()` is a clause head whose argument list has no item. A lone `F() = body` is an ordinary algorithm with zero parameters and a closed list (PAR-04). It accepts exactly zero arguments: `F` requests its property value and `F()` invokes it freshly (SYN-09, PROP-06). `F = body` is the same kind of definition with inference left on (PAR-03).
- **No zero-arity family in source.** Two `F()` clauses have match-equivalent heads, which is `DuplicateBranchPattern` (PAT-02), and `F()` beside a clause of another arity is `BranchArityMismatch` (PAT-03). A family needs a second clause or a literal; a head with no item holds no literal, and a second clause either repeats the head or changes the arity. So no valid source family is selected with zero arguments. A family with a zero-arity clause exists only as a host-built tree, where it keeps accepting the empty supply (CALL-05).
- **An empty list is no pattern.** `F(())` and `F([])` each have one input pattern, the empty sequence or the empty list (PAT-05, PAT-06).

**Qualifications**
- Classification is observable: adding a clause, or a literal, to a definition changes how its existing clause behaves. These aspects differ:

| Aspect | Single literal-free clause | Clause family |
| --- | --- | --- |
| Value of the wrong structural kind or length | `TypeMismatch` or `ArityMismatch` (PAT-06) | structural incompatibility ([PAT-07](#law-pat-07)) |
| Repeated-name incompatibility | `ArityMismatch` or `TypeMismatch` (NEED-04) | binding incompatibility ([PAT-07](#law-pat-07)) |
| Collecting binder directly among the call arguments, or `meta` binder | allowed | `InvalidCollectingBinding`, `InvalidMetaParameter` (PAT-04) |
| Bare zero-argument value demand | the ordinary `ArityMismatch`, unless the head accepts an empty supply (CALL-05) | source family rejection ([CALL-05](#law-call-05)) |
| Bare callable argument in an inferring formula | neutral, stays a callable | a VALUE role, lifted when it requires supplied arguments (PAR-07, PAT-07) |

- The two kinds share the kind law and singleton rule (PAT-06), collecting bindings inside a sequence or list pattern (PAT-04, VAR-02), closed inputs (PAT-04, PAR-04), one argument supply whose wrong count is `ArityMismatch` before any ordinary demand ([CALL-02](#law-call-02), [NEED-05](#law-need-05)), demand only by inspection and plain binders that keep both channels ([PAT-07](#law-pat-07)), the one-value result (VAL-06), and eligibility as a loop step (LOOP-08).

**Examples**

```katlang
Area((w, h)) = w * h
Kind(0) = 'zero'
B = 5
Kind(n) = 'other'
Area((2, 3)), Kind(0), Kind(B)
```
⇒ `S[6, 'zero', 'other']`

`Area` is ordinary, and `Kind` is one family even though `B` separates its clauses. `Area((w, h)) = w * h` / `Area([2, 3])` is `TypeMismatch`, while `Area((w, h)) = w * h` / `Area(0) = 0` / `Area([2, 3])` is `NoMatchingBranch`. A literal anywhere makes a single clause a family: `F((0, y)) = y` / `F((0, 5))` gives `5`, and `F((0, y)) = y` / `F([0, 5])` is `NoMatchingBranch`.

`F() = 1` / `F() = 2` / `F()` is `DuplicateBranchPattern`, and `F() = 0` / `F(x) = x` / `F(1)` is `BranchArityMismatch`. `S(()) = 'sequence'` / `L([]) = 'list'` / `Z() = 'none'` / `S(()), L([]), Z()` gives `S['sequence', 'list', 'none']`, and `S(()) = 'sequence'` / `S()` and `Z() = 'none'` / `Z(())` are `ArityMismatch`.

<a id="law-pat-02"></a>

### PAT-02 — A family call selects the first matching clause in written order; no match is NoMatchingBranch

- **First match.** At an accepted count ([NEED-05](#law-need-05)), the family tries its clauses in source order over one shared supply ([PAT-07](#law-pat-07)). It enters the first matching clause's body and tries no later clause.
- **No match.** Exhausting the clauses gives `NoMatchingBranch`. A wrong count rejects the call before the first attempt (PAT-03).
- **Duplicates.** Two clauses whose heads are match-equivalent are the front-end error `DuplicateBranchPattern`. Match-equivalent means structurally identical up to a consistent renaming of binders, with literals compared by value ([VAL-11](#law-val-11), [PAT-05](#law-pat-05)), structural kinds compared (PAT-06), a fixed binder distinguished from a collecting one (PAT-04) and repeated-binder positions significant.
- **Unreachable clauses after a catch-all (Q-49).** A clause written after an unconditional catch-all of its family is selected by no call. In written source the front end keeps such a clause, with its order and its body, and issues one non-blocking warning, `UnreachableClauseAfterCatchAll`, on each later, nonduplicate clause of the same arity. An unconditional catch-all has a plain binder in every top-level argument position, with each name occurring exactly once, and it is recognized from the written head alone. See [Unreachable clauses after a catch-all](../design/language-rules/sequences-lists-and-calls.md#unreachable-clauses-after-a-catch-all) for the report. A head match-equivalent to an earlier one reports `DuplicateBranchPattern` and gets no warning on that clause, even when a catch-all precedes both copies; independent errors still apply. No other reachability analysis is made.

**Qualifications**
- Only inspected positions are demanded before `NoMatchingBranch` (NEED-03, NEED-04, PAT-07). Each clause inspects its patterns left to right over the same cells and stops at its first mismatch, so an earlier mismatch can leave later cells suspended. Once a clause matches, its body may demand those cells (PAT-07).
- Duplicate detection is structural. `F(x)`/`F(y)`, `M(a, b)`/`M(x, y)`, `F(x, x)`/`F(y, y)` and `F([head, *rest])`/`F([first, *others])` are duplicates; `F(x, x)`/`F(x, y)` and `F([x])`/`F([*xs])` are distinct heads.
- The warning is advisory, and it is a static diagnostic of the C# front end (FORMAL-02): parsing succeeds, the elaborated tree and dispatch are those of the same source without it, and the program runs. Nothing is reordered, because reordering changes argument demand (PAT-07): a catch-all inspects nothing, while a literal clause written before it demands its argument.
- A head that inspects its arguments is no catch-all. A repeated name imposes a compatibility check (PAT-09), and a literal, a list pattern or a sequence pattern constrains its argument (PAT-05, PAT-06), so `F(x, x)`, `F([x])` and `F((a, b))` each leave a following plain-binder fallback reachable when written first. A collecting binding nested in a list or sequence pattern is legal in a family (PAT-04) and leaves that pattern a constraint: `Tail([head, *rest])` consumes one list argument and can fall through to a later clause, while a collector directly among a family's call arguments and a `meta` binder are rejected. A clause of another arity keeps `BranchArityMismatch` (PAT-03) and receives no warning, and independent errors still apply: in `F(x)` / `F(0, 1)` / `F(0, 1)` both later heads have the wrong arity and the last is also `DuplicateBranchPattern`. A head that needed error recovery neither establishes a catch-all nor receives the warning.
- General pattern-coverage analysis is outside the rule: a clause that several earlier clauses shadow together, or that a head other than a catch-all shadows (`K([x, *r])` before `K([*r, x])`), gets no diagnostic. Automatic reordering and run-time diagnostics for host-built trees are outside it too.

**Examples**

```katlang
Describe(0) = 'zero'
Describe(n) = if(n > 0, 'positive', 'negative')
Loose(n) = 'any'
Loose(0) = 'zero'
Describe(0), Describe(-4), Describe(7), Loose(0)
```
⇒ `S['zero', 'negative', 'positive', 'any']`

The catch-all written first in `Loose` shadows `Loose(0)`, which gets the warning "This clause is unreachable because the earlier 'Loose(n)' clause on line 3 matches every argument." The program runs as shown, and `Loose(n) = 'any'` / `Loose(0) = 'zero'` / `Loose(1 / 0)` gives `'any'`, because the catch-all inspects nothing. With the two `Loose` clauses reversed there is no warning: `Loose(0) = 'zero'` / `Loose(n) = 'any'` / `Loose(0)` gives `'zero'`, while `Loose(0) = 'zero'` / `Loose(n) = 'any'` / `Loose(1 / 0)` is `DivisionByZero`, raised while the literal is matched. `F(x, y) = 0` / `F(0, 1) = 1` / `F(1, 0) = 2` warns on both later heads, and `F(x) = 1` / `F(0) = 2` / `F(0) = 3` warns on the first literal clause and reports only `DuplicateBranchPattern` on the second. `G(0) = 'a'` / `G(1) = 'b'` / `G(2)` is `NoMatchingBranch`. So is `G(0, 0) = 1` / `G(1, 1) = 2` / `G(5, 1 / 0)`, whose second slot is never demanded, while `G(x, 0) = 1` / `G(x, 1) = 2` / `G(5, 1 / 0)` is `DivisionByZero`.

<a id="law-pat-03"></a>

### PAT-03 — A family has one outer call interface: every clause takes the same number of argument slots and writes the same number of output rows

- **(a) Same pattern arity.** Every clause head of a family has the same top-level pattern arity. `F(p1, …, pn)` has pattern arity n. The head's own parentheses are the call's parentheses, so `F((x, y))` has pattern arity 1. A mismatch is the front-end error `BranchArityMismatch`, reported before anything runs.
- **(b) Fixed [call arity](#law-call-04).** A head of pattern arity n matches only a call supplying exactly n items. Each top-level pattern consumes one item. Surplus arguments are never dropped and missing ones never defaulted, so a wrong argument count selects no clause: the call's cardinality is rejected as `ArityMismatch` before any clause is tried or any non-spread argument demanded (NEED-05). Call arity therefore never distinguishes clauses.
- **(c) Ordinary supply.** The argument supply is the ordinary call supply (CALL-02, SUP). A spread `A*` supplies A's items as separate arguments before any clause is tried.
- **(d) Same [output arity](#law-val-08).** Every clause body declares the same number of top-level output rows. A mismatch is the front-end error `BranchOutputArityMismatch`. Rows are counted as written: `a, b` declares two rows, `(a, b)` declares one row containing a pair, and one spread row counts as one written row even when it contributes a different number of items during evaluation. Each row may produce a value of any kind or internal structure.
- **Why (d) counts written rows (Q-48).** The declared outer layout is part of the algorithm's structure, for outputs as for inputs. `F((x, y))` and `F(z)` both declare one input slot; similarly, `(1, 2)` and `0` each occupy one written output slot. This symmetry with input parameters helps authors present a consistent interface ("one algorithm, one output interface", #25) and allows an omitted row to be diagnosed at the declaration. Runtime result kinds and the number of items a value contains may vary between clauses.

**Qualifications**
- (d) counts written rows, not value shapes: `F(0) = 1` / `F(x) = (2, 3)` / `F(0), F(1)` gives `S[1, S[2, 3]]`.
- An ordinary call does not observe the row count, because a family call result is one value (VAL-06): `F(0) = 0, 0` / `F(x) = x, x` / `Coll(*xs) = xs` / `Coll(F(1))` gives `L[S[1, 1]]`. A family used as a loop step supplies the selected clause's rows directly. `repeat` uses that supply as its next state (LOOP-03, LOOP-08). `while` reads its continuation flag first and returns the incoming state on `false` (LOOP-06). `Countdown(0) = 0, false` / `Countdown(n) = n - 1, true` / `Countdown(3).while` gives `0`, with two rows declared on both paths. VAL-08 lists the places where callables with equal call results and different written row counts differ.
- A clause family marks its alternatives with clause heads, and builtin `if` takes exactly three arguments, a condition and two alternatives (BOOL-05). In `if` the parentheses tell the reader where each alternative begins and ends: `if(flag, (1, 2), 0)` and `if(flag, 1, (2, 0))` are two distinct groupings, and `if(flag, 1, 2, 0)` supplies four arguments and is `ArityMismatch`. A pair occupies one argument slot in `if` and one output row in a clause: `Choose(true) = (1, 2)` / `Choose(false) = 0` / `F(x) = Choose(x > 0)` / `F(1)` gives `S[1, 2]`, and so does `F(x) = if(x > 0, (1, 2), 0)` / `F(1)`. `Choose(true) = 1, 2` / `Choose(false) = 0` is `BranchOutputArityMismatch`: the clauses declare two rows and one row.
- Nested structure may differ between clauses. `Area(('rect', w, h))` beside `Area(('sq', s))` is legal, and both heads of `M((a, b, c)) = 1` / `M(x) = 0` have arity 1: `M((a, b, c)) = 1` / `M(x) = 0` / `M((1, 2, 3)), M(5)` gives `S[1, 0]`.

**Examples**

```katlang
Pick(0, y) = y
Pick(x, y) = x
A = 0, 5
Pick(A*), Pick(3, 4), Pick((0, 5)*)
```
⇒ `S[5, 3, 5]`

`Pick(0, y) = y` / `Pick(x, y) = x` / `Pick(1, 2, 3)` is `ArityMismatch`, and so is `Pick(0, y) = y` / `Pick(x, y) = x` / `Pick(7)`. `F(0) = 1` / `F(x, y) = 2` is `BranchArityMismatch`. `F(0) = 1` / `F(x) = 2, 3` is `BranchOutputArityMismatch`.

<a id="law-pat-04"></a>

### PAT-04 — A clause head is the complete input specification of its branch

- **Binders are the only inputs.** The binders of a family clause's pattern are the only parameters of that branch. Any other free name in a branch body must resolve through ordinary lexical, property, open or prelude lookup.
- **Closed at the front end.** A free name that does not resolve is the front-end error `UndeclaredIdentifier`. It is reported for every clause at the phase MOD-10 specifies, including before selection where the verdict is fixed. A branch never acquires implicit parameters, and the front end never lifts a hidden argument into a branch.
- **The branch's own level is closed to Grace.** The branch's own level infers nothing, so a Grace marker in its head patterns or in any row the branch writes (its output rows and its deconstruction right-hand sides, through every transparent construct) is `InvalidGraceMarker` (PAR-06).
- **Family binders (Q-47).** A clause family has one fixed call arity (PAT-03). Within any argument, a list or sequence pattern may contain collecting bindings under the ordinary structural-pattern rules (VAR-02, PAT-06, PAT-08): `F([head, *rest])` inspects one list argument and `F((head, *rest))` one sequence argument, in a family of several clauses and in a single literal-bearing clause alike. A collecting binding directly among a family's call arguments, as in `F(head, *rest)` or `F(*xs)`, is `InvalidCollectingBinding`. The whole same-name group is classified before this restriction applies (PAT-01), so a single literal-free clause is an ordinary definition and keeps its top-level collecting parameter. `meta` parameters are rejected in family heads (CR-1): `F(0) = 0` / `F(meta x) = 1` and the single literal-bearing clause `F(meta x, 0) = 1` are `InvalidMetaParameter`.
- **Why a family collects inside a pattern only.** Adding an empty-list clause to an existing list-processing definition preserves the meaning of its nonempty-list pattern: both clauses consume exactly one argument. A caller that wants to gather separate arguments uses an ordinary entry point such as `TailArgs(*items) = Tail(items)`.
- **Nested owners are ordinary.** An algorithm written inside a branch body (a brace block in any position, a property, a nested family's nested owners, at any depth) is an owner of its own. One that infers its own signature infers it and may use Grace (PAR-06). Its inferred parameters are supplied by whoever calls it; none is ever added to the branch, and a branch binder seen from it is an enclosing parameter.
- **Otherwise an ordinary body.** Apart from these rules a branch body is an ordinary scope-owning body. It sees sibling and ancestor properties and has its own local definitions, opens and nested clause families. A nested family binds its own binders. Branch-local definitions do not leak to sibling branches or outside the family.

**Qualifications**
- Every written list is closed: `G(n) = n + z` is `UndeclaredIdentifier` too (PAR-04).
- A callee parameter that a binder of the same name does not supply gets nothing. With `A = x + 1`, the formula branch `F(0) = A + 0` keeps `A` as its zero-argument demand, which fails with the ordinary arity error at run time (NEED-05), and the lone row `F(0) = A` is bare forwarding, the front-end `UnforwardableParameter` (FWD-02). A binder of that name does supply it: `A = n + 1` / `F(0) = 0` / `F(n) = A` / `F(4)` gives `5`.
- A branch-local member reached from outside is an accessibility failure (DOT-01, RES-08): `F(0) = { P = 10` / `P }` / `F.P` is `LocalOnlyProperty`.
- A definition body written as one brace block is the branch body: `G(0) = 0` / `G(k) = { y - ~x }` reports `UndeclaredIdentifier` and `InvalidGraceMarker`, while `G(k) = { { y - ~x } }` holds a nested owner.
- A load-bearing branch is one deferred compilation unit (MOD-10): its elaboration errors, these and its own-level Grace verdict included, are reported when the unit is selected, except its fixed verdicts, which MOD-10 judges before selection: an undeclared name that no module can bind is one, reported at its first certain use, so `H(0) = 42` / `H(n) = { Tmp = load('lib')` / `Tmp + Missing }` / `H(0)` is refused at `Missing` before any fetch, while with `open 'lib'` in place of the value load `Missing` waits for the selection. A Grace marker on the clause's own binder is fixed too (`~n + 1` in `H(n) = { open 'lib'` / `~n + 1 }` is refused before any clause is selected, owner decision of 2026-12-14, option (c)), while a marker waits if a module of the unit may change whether or why it is refused (PAR-06).
- A nested collecting name belongs to its branch. Family lifting and bare forwarding still see whole outer argument slots (PAR-07, FWD-02): a position that one clause destructures and another names plainly is one slot of that plain name, so `First([head, *rest]) = head` / `First(xs) = 0` / `K = First + 1` / `K([7, 8])` gives `8` with `K(xs)`.
- Apply [PAT-07](#law-pat-07) to a wrong kind or too few elements inside a collecting pattern ([PAT-06](#law-pat-06)). A wrong argument count is the family call's `ArityMismatch` before any clause is tried (PAT-03).

**Examples**

```katlang
Rate = 10
Tax(0) = 0
Tax(amount) = amount * Rate / 100
Tax(0), Tax(250)
```
⇒ `S[0, 25]`

```katlang
Outer(n) = {
  Inner(0) = 100
  Inner(m) = m + n
  Inner(n)
}
Outer(4)
```
⇒ `8`

```katlang
Apply(f) = f(1, 10)
F(0) = Apply({ y - ~x })
F(0)
```
⇒ `9`

```katlang
Tail([]) = []
Tail([head, *rest]) = rest
Tail(['a', ['b', 'c'], 'd']), Tail([]), Tail(['a']), Tail([1, 'b'])
```
⇒ `S[L[L['b', 'c'], 'd'], L[], L[], L['b']]`

The empty list takes the first clause, and `Tail(['a'])` collects an empty slice. The last call would raise `DivisionByZero` with `Tail([1 / 0, 'b'])` because the input list completes even when the clause ignores `head`. `Tail([]) = []` / `Tail([head, *rest]) = rest` / `Tail(('a', 'b'))` is `NoMatchingBranch`: one argument was supplied, and neither list pattern matches a sequence. With the same two clauses, `Tail('a', 'b')` is `ArityMismatch` at the family call, before branch selection.

```katlang
Payload(('packet', *fields, 'end')) = fields
Payload(('packet', 10, [20, 30], 'end')), Payload(('packet', 'end'))
```
⇒ `S[L[10, L[20, 30]], L[]]`

This single literal-bearing clause is a family, and its sequence pattern consumes one argument however many elements go into `fields`. `Payload(('packet', *fields, 'end')) = fields` / `Payload(('packet', 10, 'stop'))` is `NoMatchingBranch`. `F(0, 0) = 0` / `F(head, *rest) = rest` / `1`, `F(0) = 0` / `F(*xs) = xs` / `1` and the single clause `F(0, *rest) = rest` / `1` are `InvalidCollectingBinding`, while the ordinary `Rest(head, *rest) = rest` / `Rest(1, 2, 3)` gives `L[2, 3]`.

The named spelling agrees: `Apply(f) = f(1, 10)` / `F(0) = { B = y - ~x` / `Apply(B) }` / `F(0)` gives `9`. `F(0) = 0` / `F(n) = n + z` / `F(0)` is `UndeclaredIdentifier` even though only the first clause is selected. `Apply(f) = f(1, 10)` / `F(0) = 0` / `F(n) = Apply({ x - ~n })` is `InvalidGraceMarker`, and so is `F(0) = 0` / `F(n) = { a, b = (~n, 1)` / `a + b }`.

<a id="law-pat-05"></a>

### PAT-05 — A literal pattern matches only an equal value of its own kind

- **Numbers.** A number literal pattern, optionally with a leading `-` ([OP-01](#law-op-01)), matches only a number equal to it under `==` ([VAL-11](#law-val-11)), whatever either Decimal128 representation: `F(1.5)` matches `1.50` and `3 / 2`, `F(0)` matches `-0` and `0.0`, and two `==`-equal literals are one clause head (PAT-02). The literal binds nothing.
- **Strings.** A string literal pattern matches only a string with exactly the same characters: ordinal and case-sensitive. A double-quoted run in a clause head or a parameter pattern, at any depth, is `UnsupportedDoubleQuotedString`, never a pattern (SYN-15).
- **Booleans.** `true`/`false` in a head are Boolean literal patterns and match only that Boolean.
- **No cross-kind match.** A literal never matches a value of another kind: `1` matches neither `true`, `'1'` nor `[1]`. No coercion is applied.
- **Binders.** A binder matches any value.
- **No expressions.** Patterns use the pattern grammar, not general expression syntax: a pattern is a binder, a collecting binder where VAR-02 allows one, a number (optionally with a leading `-`), string or Boolean literal, or a structural pattern, which may be empty. An arithmetic expression, a call or any other expression is not a pattern: `F(1 + 1) = 2`, `F(x + 1) = x`, `F([1 + 1]) = 1` and `F(f(1)) = 1` are rejected at the first token the pattern grammar cannot take.
- **Classification.** A literal anywhere in a head makes its group a family ([PAT-01](#law-pat-01)). For literal equality use [VAL-11](#law-val-11) and for the outcome of inspection use [PAT-07](#law-pat-07).

**Qualifications**
- The decimal and signed-zero cases of the number clause are a reviewed C#-only instance of the value rule. Lean's only number literal patterns are integers, so `F(1.5)` beside `F(1.50)` being `DuplicateBranchPattern` is C#-only too (FORMAL-04).
- Inside a structural pattern, literals are matched element-wise.
- The empty patterns `()` and `[]` are valid, distinct structural patterns, each matching only the empty value of its own kind (PAT-06): `F(()) = 1` / `F(x) = 2` / `F(()), F([])` gives `S[1, 2]`.

**Examples**

```katlang
Kind(true) = 'bool'
Kind(1) = 'one'
Kind('1') = 'text'
Kind(x) = 'other'
Kind(true), Kind(1), Kind('1'), Kind(false), Kind(2)
```
⇒ `S['bool', 'one', 'text', 'other', 'other']`

`F(1.5) = 'y'` / `F(x) = 'n'` / `F(1.50), F(3 / 2), F(1.25)` gives `S['y', 'y', 'n']`. `F(0) = 'y'` / `F(x) = 'n'` / `F(-0), F(0.0), F(true), F('0')` gives `S['y', 'y', 'n', 'n']`. `F(1) = 'y'` / `F(x) = 'n'` / `F(1.0), F((1)), F([1])` gives `S['y', 'y', 'n']`. `F(-1) = 'y'` / `F(x) = 'n'` / `F(0 - 1)` gives `'y'`. `F('a') = 0` / `F(x) = 1` / `F('a'), F('A')` gives `S[0, 1]`.

<a id="law-pat-06"></a>

### PAT-06 — Structural pattern delimiters select the value kind they destructure: a parenthesized pattern matches sequence values only, a bracketed pattern list values only, and a one-item sequence pattern is invalid

This rule owns the structural kind law for both pattern languages (PAT-01).

- **Two structural kinds.** A parenthesized pattern `(p1, …, pn)` is a sequence pattern and a bracketed pattern `[p1, …, pn]` is a list pattern. A sequence pattern matches sequence values only; a list pattern matches list values only. Neither structurally matches the other kind, and neither treats a scalar (number, string, Boolean) as a one-item structure.
- **Whole values.** A bare binder `x` is the only pattern that takes a value whole, whatever its kind.
- **Length.** A pattern without a collector matches exactly its number of elements. A pattern with a collector (`(x, *rest)`, `[*xs]`; in both pattern languages, PAT-04) matches at least its fixed ones, and the collector collects the rest as one exact list (VAR-01).
- **Empties.** `()` matches the empty sequence only and `[]` the empty list only.
- **Singleton rule.** A sequence pattern with exactly one item, where that item is not a collecting binder (`(x)`, `((x))`, `(([x]))`, `(((x, y)))`, `(((true)))`), at any depth, in a parameter list or a clause head, is invalid source: the front end rejects it (`SingletonSequencePattern`) and never normalizes it to `x`. KatLang has no one-item sequence value (`(7)` is `7`, VAL-03), so the pattern describes a boundary no value has. The collector-only `(*xs)` is not a singleton: in both pattern languages it is valid and matches every sequence, `()` included (PAT-04), while a group written around it, `((*xs))`, has exactly one item, which is a group and not a collecting binder, and is invalid. Lists have the one-element pattern `[x]` because a one-element list is a value (SEQ-01).
- **Nesting.** Every level is checked against its own delimiter: `F(([x, y], z))` takes a sequence whose first element is a two-element list, and `G([(x, y), z])` a list whose first element is a pair.
- **Outer arity is not structural shape.** Every top-level pattern consumes one argument whatever it destructures (PAT-08), so `F((x, y))` and `F([x, y])` are one-parameter callables.
- **Failures use existing categories.** In the ordinary language a value of the wrong kind fails the binding with `TypeMismatch` naming the written pattern and the value received, and a value of the right kind with the wrong number of elements is the group's `ArityMismatch`. In a family apply [PAT-07](#law-pat-07) to both incompatibilities.
- **Equivalence.** Duplicate-clause detection (PAT-02) compares kinds: `F((a, b))` and `F([a, b])` are different heads, as are `F(())` and `F([])`. It compares collecting too: `F([x])` and `F([*xs])` are different heads.

**Qualifications**
- A host-built tree carrying a singleton sequence pattern is `IllegalInEval` before evaluation (FORMAL-08). The whole-value spelling is `F(x)`; the one-element-list spelling is `F([x])`.
- Assignment deconstruction is not a written pattern. `x, *y, z = RHS` is the unpacking receiver (VAR-05): it opens a lone sequence or list right-hand side, unpacks an argument view into its positions and treats a scalar as one item. It is not subject to this rule, and there is no bracketed deconstruction target.

**Examples**

```katlang
Kind([]) = 0
Kind([x]) = 1
Kind(()) = 10
Kind(xs) = 2
Kind([]), Kind([5]), Kind(()), Kind((5, 6)), Kind(5)
```
⇒ `S[0, 1, 10, 2, 2]`

List patterns distinguish list cardinalities in a family, and `()` and `[]` are different heads.

```katlang
Only([x]) = x
ListSum([x, y]) = x + y
S = 2, 3
Only([7]), Only([[1, 2]]), ListSum([S*])
```
⇒ `S[7, L[1, 2], 5]`

`PairSum((x, y)) = x + y` / `PairSum([2, 3])` is `TypeMismatch`, and so is `PairSum((x, y)) = x + y` / `PairSum(7)`. `F(([x, y], z)) = x + y + z` / `F(((1, 2), 3))` is `TypeMismatch`, and `F(([x, y], z)) = x + y + z` / `F(([1, 2], 3))` gives `6`. `P((x, *rest)) = x` / `P(())` is `ArityMismatch`, and so is `Only([x]) = x` / `Only([1, 2])`. For the same mismatches in a family ([PAT-07](#law-pat-07)), `Area(('rect', w, h)) = w * h` / `Area(other) = 0` / `Area(['rect', 2, 3]), Area(('rect', 2, 3))` gives `S[0, 6]`. `F((x)) = x` is `SingletonSequencePattern`, and so is `F(0) = 0` / `F((x)) = x`.

<a id="law-pat-07"></a>

### PAT-07 — A clause family demands what its attempted patterns inspect and its selected body reads. Binders keep both channels of their cells

A written call forms its supply under CALL-02. Once the family accepts the count ([NEED-05](#law-need-05)), all attempts share the same cells.

- **Ordered inspection.** The clauses are tried in written order (PAT-02), each against the same supply cells (NEED-04). A clause head is inspected left to right, recursively in written order: a literal pattern demands its argument's VALUE and compares it (PAT-05), a structural pattern demands its argument's value and checks its kind and shape (PAT-06, PAT-08), with every ordinary position complete before inspection (NEED-04), each occurrence of a repeated name follows NEED-04 (PAT-09), and a plain binder whose name does not repeat demands nothing. A collecting binder inside a structural pattern binds a slice of the completed elements (VAR-03).
- **Selective demand.** A family therefore demands exactly what the inspected patterns need and, after selection, what the selected body reads. An argument that no inspected pattern and no selected body demands is never evaluated, so it cannot fail, run an effect or draw. A cell demanded during one clause attempt keeps its completed outcome for the later attempts.
- **Mismatch versus failure.** After cardinality is accepted, a literal, kind, shape (including length) or repeated-name incompatibility is a non-match. Try the next clause. A failure from a required demand or projection aborts dispatch with that failure. Exhausting the clauses without a match gives `NoMatchingBranch` ([PAT-02](#law-pat-02)).
- **Both channels.** A successful clause binds each plain binder to its cell with both channels (NEED-04), so a family receives callables. A binder still shadows same-named outer bindings on every channel, and calling a binder whose argument has no callable identity is `NotAnAlgorithm`.
- **Elaboration role.** For formula lifting a family's arguments remain VALUE positions (PAR-07, NEED-05), so an inferring formula still lifts a bare callable written there into a call when that callable requires supplied arguments, and the call's result, a value, reaches the binder. Only an argument that is not lifted, such as a definition that needs no argument or one under a closed parameter list, reaches the binder as a callable.

**Qualifications**
- Passing a family as an argument to an ordinary callee is unaffected (PAT-11).
- Turning a one-clause definition into a family makes none of its uninspected arguments strict and removes no callable identity at run time.

**Examples**

```katlang
Ten = 10
F(x, 0) = x
F(x, y) = y
F(Ten, 0), F({ 3 }, 0), F(0, trace(8))
```
⇒ `S[10, 3, 8]`

The literal `0` demands each call's second argument, and no pattern demands the first. In `F(0, trace(8))` the first clause's literal demands `trace(8)` once and the second clause reuses that outcome, so the host log holds one `trace(8)`.

```katlang
Inc(x) = x + 1
App(f, 0) = 0
App(f, n) = f(n)
R(z) = App(Inc, 5)
R(0)
```
⇒ `6`

Written at the inferring root the same call lifts `Inc`: `Inc(x) = x + 1` / `App(f, 0) = 0` / `App(f, n) = f(n)` / `App(Inc, 5)` is `UnresolvedImplicitParams`, and `Inc(x) = x + 1` / `App(f, 0) = 0` / `App(f, n) = f(n)` / `R = App(Inc, 5)` / `R(7)` is `NotAnAlgorithm`.

- Unused failing argument: `F(0, y) = 'zero'` / `F(x, y) = y` / `F(0, 1 / 0)` gives `'zero'`. A failure an inspecting pattern demands aborts dispatch: `F(0, y) = 'zero'` / `F(x, y) = y` / `F(1 / 0, 2)` is `DivisionByZero`.
- Both `P([a]) = 1` / `P(x) = 2` / `P([1 / 0, 2])` and `P(0) = 1` / `P(x) = 2` / `P([1 / 0])` raise `DivisionByZero`. The first pattern demands the list. Construction fails before the list pattern can reject its length or the literal can reject its kind ([NEED-04](#law-need-04)). Dispatch never reaches `P(x)`.
- For `Tail([]) = []` / `Tail([head, *rest]) = rest`, the call `Tail([1 / 0, 'b'])` raises `DivisionByZero` for the same reason.
- Output-less argument: `F(x, 0) = 1` / `F(x, y) = 2` / `F({ }, 0)` gives `1`, because the binder `x` never demands the block.
- Binder shadowing: `f(x) = x + 1` / `F(f, 0) = f(2)` / `F(f, n) = n` / `F(7, 0)` is `NotAnAlgorithm`.
- Demand order: `F(0, y) = 'zero'` / `F(x, y) = y` / `F(trace(0), trace(1))` gives `'zero'` after `[trace(0)]`, and `F(0, y) = 'zero'` / `F(x, y) = y` / `F(trace(5), trace(1))` gives `1` after `[trace(5), trace(1)]`. `F((a, b), 0) = a` / `F(x, y) = y` / `F(trace((1, 2)), 5)` gives `5` after `[trace(S[1, 2])]`. `F(0) = 1` / `F(1) = 2` / `F(trace(5))` is `NoMatchingBranch` after one `trace(5)`. `F(0) = 1` / `F(1) = 2` / `F(trace(1), trace(2))` is `ArityMismatch` with no host event.

<a id="law-pat-08"></a>

### PAT-08 — An ordinary structural parameter pattern consumes one argument and opens that argument's value exactly one level, through its own kind

- **Where it applies.** Every ordinary parameter-pattern list: a single literal-free clause head, callback binding, loop-state binding, and the zero-argument demand's empty supply. The deconstruction helper binds through the unpacking receiver instead (VAR-05).
- **One argument, opened once.** A structural pattern, a sequence pattern `(p1, …, pn)` or a list pattern `[p1, …, pn]`, consumes exactly one supplied argument. It binds its items against that cell's VALUE, opened once, and only if that value has the pattern's own kind (PAT-06):
  - a sequence pattern opens a sequence value to its immediate elements, `()` to zero;
  - a list pattern opens an ordinary list to its complete elements, `[]` to zero (SEQ-02),
  - any other value is the pattern's kind mismatch (PAT-06), never a one-item supply.
- **Ordinary binder inside.** The opened items are bound by the ordinary prefix/collector/suffix binder. A nested `*rest` collects exactly the remaining opened items as one list (VAR-01, VAR-02). A nested pattern opens its own item once more, again through its own kind.
- **Call-shape syntax.** Pattern delimiters never create a runtime value boundary, and no pattern is ever unwrapped (a one-item sequence pattern is invalid, PAT-06). How the argument was written (`F(S)`, `F((S))`, `F({S})`, `F((S*))`) never matters; only its value does (SYN).
- **Call arity.** A structural pattern requires one supplied item whatever it contains, and a nested collector never lowers the outer minimum (CALL-05): even `P((*xs))` and `P([*xs])` need one supplied value.
- **Only openers.** Structural patterns (and deconstruction, VAR-05) are the only binders that open an argument. Without one, a sequence or list argument stays one value.

**Qualifications**
- A structural pattern demands its argument. `Bad = 1 / 0` / `P((a, b)) = 1` / `P(Bad)` is `DivisionByZero`. An unused plain binder would leave `Bad` undemanded (CALL-06).
- Both `P([a, b]) = b` / `P([1 / 0, 2])` and `P([a, b]) = a` / `P([1 / 0])` raise `DivisionByZero`. The list must finish before the pattern can check its length or bind either field ([NEED-04](#law-need-04)).
- Callbacks bind the same way (HO-01): `P((x, *rest)) = (x, rest)` / `map([(7, 8), (1, 2)], P)` gives `L[S[7, L[8]], S[1, L[2]]]`, and `P((x, *rest)) = (x, rest)` / `map([7], P)` is `TypeMismatch`.
- In a family, keep the same kind checks ([PAT-06](#law-pat-06)) and nested collection ([PAT-04](#law-pat-04)). Apply [PAT-07](#law-pat-07) to the outcome.

**Examples**

```katlang
PairSum((x, y)) = x + y
S = 2, 3
PairSum((2, 3)), PairSum(S), PairSum((S)), PairSum({ S }), PairSum((S*))
```
⇒ `S[5, 5, 5, 5, 5]`

```katlang
Split((x, *rest)) = x, rest
LSplit([x, *rest]) = x, rest
Split((1, 2, 3)), Split((1, (2, 3))), LSplit([1, 2, 3]), LSplit([1])
```
⇒ `S[S[1, L[2, 3]], S[1, L[S[2, 3]]], S[1, L[2, 3]], S[1, L[]]]`

`Split((x, *rest)) = x, rest` / `Split(7)` is `TypeMismatch`.

<a id="law-pat-09"></a>

### PAT-09 — A repeated name is a compatibility constraint over independently supplied arguments, never a merge or a rebinding

Parameter names establish binding relationships between argument positions. Different names establish independent bindings. Repeated names establish a single binding constrained by all corresponding arguments.

In `F(x, y) = x + y`, the two positions are independent. With `A = 1`, both `F(1, 1)` and `F(A, A)` give `2`. In the head `G(x, y, x)`, only the first and third positions must agree. The middle position may receive the very same argument.

The pattern determines what it inspects. With `A = 7` / `IsSeven(7) = true` / `IsSeven(x) = false`, the [literal pattern](#law-pat-05) asks for a value, so `IsSeven(A)` gives `true`. In the [NEED-04 example](#law-need-04), the `7` in `Same(A, 7)` supplies an argument. The repeated `x` in the first clause determines how the two arguments must agree: the definition `A` and the number `7` do not, so the call gives `false`. To compare calculated values, pass the result (`Same(A(), 7)` gives `true`) or use `Equal(x, y) = x == y`.

- [NEED-04](#law-need-04) governs inspection, compatibility, the retained binding and ordinary errors. See [VAL-11](#law-val-11) for the value relation and [PAT-07](#law-pat-07) for family dispatch.
- [PAT-02](#law-pat-02) governs structural equivalence of clause heads. Consistent renaming preserves repeated positions, so `F(x, x)` and `F(y, y)` are duplicates, while `F(x, x)` and `F(x, y)` are distinct.
- For restrictions on collecting and `meta` names, see [VAR-02](#law-var-02) and [CR-1](#law-cr-1).

<a id="law-pat-10"></a>

### PAT-10 — A pattern list is inspected in written order after its cardinality check, and the first failure or conflict that inspection meets is reported

In every invocation ([NEED-05](#law-need-05)), an ordinary pattern list reports the first failure or conflict in NEED-04's inspection order.

1. **The cardinality check** of the list, before any non-spread argument is demanded. See [SUP-02](#law-sup-02) and [NEED-05](#law-need-05) for formation.
2. **Ordered inspection.** The patterns are visited left to right, recursively in written order (a nested group's patterns before the next pattern of its level). With a collector, the fixed prefix and suffix are allocated from both ends (VAR-02) and visited in written order, prefix, collector, suffix, and binding the collector demands none of its slice (NEED-07). At each visit:
   - a plain binder whose name does not repeat demands nothing;
   - a `meta` binder demands nothing either: it reifies its supplied cell's invocation plan into the bound reference, evaluating nothing, and an argument outside the capture domain fails there with `NotAnAlgorithm` (CR-2), so an earlier inspecting pattern's failure wins;
   - a literal and a structural pattern demand their argument's VALUE when visited, so a failing argument fails there, as its own failure;
   - a structural pattern then checks its kind and length (PAT-06, PAT-08);
   - each occurrence of a repeated name, the first included, projects its cell's CALLABLE first and demands VALUE only as NEED-04 requires (PAT-09).
3. **The first failure or conflict ends the binding.** Later patterns are not visited, and their arguments are not demanded.

A clause family uses this traversal. Apply [PAT-07](#law-pat-07) at the first incompatibility or failure.

**Qualifications**
- A whole VALUE read of a collector materializes its slice. For example, `P(x, *r, (a, b)) = r` / `P(trace(1), trace(2), trace((3, 4)))` gives `L[2]` after `[trace(S[3, 4]), trace(2)]`.
- Which contribution a successful repeated name binds, and what permuting its contributions preserves, is NEED-04's. The first failing contribution and the error kind follow this order, so they may change under permutation when different incompatibilities coexist.

**Examples**

```katlang
Bad = 1 / 0
P(x, x, (a, b)) = a
P(1, 2, Bad)
```
⇒ `ArityMismatch`

The second `x` conflicts as soon as it is visited, so `(a, b)` is never inspected and `Bad` is never evaluated.

- Cardinality first: `P((a, b)) = a` / `P(1 / 0, 2)` is `ArityMismatch`. Explicit spreads come earlier still: `P(x) = x` / `P(1, (1 / 0)*)` is `DivisionByZero`.
- Plain binders are silent: `P(x, y, (a, b)) = a` / `P(trace(1), trace(2), trace((3, 4)))` gives `3` after `[trace(S[3, 4])]`.
- Depth first, and the first failure stops: `P((a, (b, c)), (d, e)) = a` / `P((1, 2), 1 / 0)` is `TypeMismatch`, and `P((a, b), (c, d)) = a` / `P((1, 2, 3), 1 / 0)` is `ArityMismatch`.
- A `meta` binder keeps its written place: `F((a, b), meta m) = a` / `F(1 / 0, 5)` is `DivisionByZero`, and `F(a, meta m) = a` / `F(1 / 0, 5)` is `NotAnAlgorithm`.
- Families use the same order: `F(0, 0) = 1` / `F(x, y) = 2` / `F(1, 1 / 0)` gives `2`, because the first literal rejects the clause before the second demands `1 / 0`.

<a id="law-pat-11"></a>

### PAT-11 — Passing, invoking and reading a clause family

- **Algorithm channel.** A family name denotes one callable. Its invocations follow [NEED-05](#law-need-05) and PAT-02. It can be:
  - passed to an ordinary callee and invoked there;
  - used as a `map`/`filter`/`reduce` callback (HO-02, HO-03);
  - reached by dot fallback: `5.Fact` is `Fact(5)` (DOT-03).
- **One value.** A family call result, direct or as a `map`/`reduce` callback (HO-03), crosses the call value boundary and is one value (VAL-06).
- **Zero-argument demand.** Apply [CALL-05](#law-call-05) when a family reaches bare VALUE demand. Such a demand is a bare root row (the root clause of PAR-07), a value slot under a closed parameter list or in a clause branch whose bindings do not supply the family's parameter names (NEED-05, PAR-07), or a parameter or collected item bound to the family and read as a value.
- **Formula lifting.** In an inferring formula a bare family in a VALUE role is not demanded but lifted (PAR-07): a nameable family becomes a call that forwards its binder names (at the root, an unresolved implicit parameter), and an unnameable one is `UnliftableClauseFamily`.
- **Explicit call.** `Fact()` submits zero slots to the source family's cardinality check ([NEED-05](#law-need-05)).
- **A collector slot.** Collection alone makes no demand ([VAR-03](#law-var-03)). Re-supply under [NEED-07](#law-need-07) permits invocation. Reading the list instead reaches [CALL-05](#law-call-05).
- **Not an open provider.** A family is not a valid `open` provider (`IllegalInOpen`, MOD-04).
- **A loop step.** A family is a valid `repeat` or `while` step. The loop reads the selected clause's rows (LOOP-03, LOOP-06, LOOP-08). `NoMatchingBranch` fails the loop.

**Qualifications**
- An unused fixed parameter never demands the family's value (CALL-06): `Fam(0) = 0` / `Fam(n) = n` / `K(x) = 7` / `K(Fam)` gives `7`.
- Aliases of a family and bare forwarding to one, unnameable families included, are FWD-02's and FWD-03's.
- A callback element is one argument, matched by the family's patterns under the kind law (HO-02, PAT-06): `Swap((0, b)) = (b, 0)` / `Swap((a, b)) = (b, a)` / `map([(1, 2)], Swap)` gives `L[S[2, 1]]`, and `Swap((0, b)) = (b, 0)` / `Swap((a, b)) = (b, a)` / `map([[1, 2]], Swap)` is `NoMatchingBranch`.

**Examples**

```katlang
Fact(0) = 1
Fact(n) = n * Fact(n - 1)
IsZero(0) = true
IsZero(n) = false
map([0, 3, 5], Fact), filter([0, 1, 0], IsZero), 5.Fact
```
⇒ `S[L[1, 6, 120], L[0, 0], 120]`

Zero-argument demand:

- `Fam(0) = 0` / `Fam(n) = n` / `Fam` is `NoMatchingBranch`, and `Fam(0) = 0` / `Fam(n) = n` / `Fam()` is `ArityMismatch`.
- Under a closed list: `Fam(0) = 0` / `Fam(n) = n` / `K(z) = count(Fam)` / `K(0)` is `NoMatchingBranch`, and `Fam(0) = 0` / `Fam(n) = n` / `K(z) = Fam + 0` / `K(1)` is `NoMatchingBranch`.
- In a clause branch: `Fam(0) = 0` / `Fam(n) = n` / `G(0) = count(Fam)` / `G(1) = 1` / `G(0)` is `NoMatchingBranch`.
- A closed list or branch whose bindings supply every parameter name forwards them: `Fam(0) = 0` / `Fam(n) = n + 1` / `K(n) = Fam + 0` / `K(4)` gives `5`. One that supplies only some does not: `Fam(0, y) = y` / `Fam(x, y) = x` / `K(x) = Fam + 0` / `K(1)` is `NoMatchingBranch`.
- Through a parameter, even at the root: `Fam(0) = 0` / `Fam(n) = n` / `F(x) = x + 1` / `F(Fam)` is `NoMatchingBranch`, and `Fam(0) = 0` / `Fam(n) = n` / `P((x, y)) = x` / `P(Fam)` is `NoMatchingBranch`.
- Lifted at the root: `Fam(0) = 0` / `Fam(n) = n` / `count(Fam)` is `UnresolvedImplicitParams`, and `Fam(0) = 0` / `Fam(1) = 1` / `count(Fam)` is `UnliftableClauseFamily`.

Collector slot:

- `Fam(0) = 0` / `Fam(n) = n` / `Coll(*xs) = xs` / `Coll(Fam)` is `NoMatchingBranch`.
- `Fam(0) = 0` / `Fam(n) = n` / `Ignore(*xs) = 1` / `Ignore(Fam)` gives `1`.
- `Fam(0) = 100` / `Fam(n) = n + 1` / `Apply(f) = f(9)` / `Fwd(*fs) = Apply(fs*)` / `Fwd(Fam)` gives `10`.

Results and steps:

- `Tag(0) = 'z'` / `Tag(n) = 'n'` / `Apply(f, x) = f(x)` / `Apply(Tag, 0)` gives `'z'`, and `Add(0, y) = y` / `Add(x, y) = x + y` / `reduce([1, 2, 3], Add, 0)` gives `6`.
- `Pair(0) = (0, 0)` / `Pair(n) = (n, n)` / `C(*xs) = xs.count` / `C(Pair(1))` gives `1`.
- `F(0) = 1, 2` / `F(n) = n, n` / `map([0, 3], F)` gives `L[S[1, 2], S[3, 3]]`.
- A family is a `while` step ([LOOP-08](#law-loop-08)), and a state no clause matches fails the loop: `Step(1) = 0, true` / `Step(0) = 5, true` / `Step(3).while` is `NoMatchingBranch`.

## LOOP — `repeat` and `while`: stepping an explicit multi-slot state

`repeat` and `while` are ordinary prelude builtins (resolution and shadowing: RES, CALL-01) of fixed arity: `while(meta step)` and `repeat(meta step, count)` (a builtin may declare a `meta` parameter: REF CR-17). The argument bound to `meta step` is the **step call**, a written invocation such as `Step(0)`: its callee is the **step** and its supplied arguments are the **initial state**. Each **state slot** is one position in the ordered loop **state**. The initial state holds the supplied [argument cells](#law-loop-01). Later states hold values. The state is neither a value boundary nor a callback element. Each iteration invokes the step on the current state. [LOOP-03](#law-loop-03) and [LOOP-06](#law-loop-06) determine how its **row supply** controls the next state.

<a id="law-loop-01"></a>

### LOOP-01 — The initial state is one state slot per supplied argument of the captured step call

- **Outer call.** After spread expansion, `while(meta step)` takes one argument and `repeat(meta step, count)` takes two. A mismatch gives `ArityMismatch` against the registry signature before binding ([CR-17](#law-cr-17)). This rules out `while(step, s1, …)` and `repeat(step, count, s1, …)`.
- **Capture.** [CR-2](#law-cr-2) requires a written invocation with an argument list. Calls through a name, parameter, member, module, grouped path or extension and rebuilt projections qualify (`Box.Step(0).while`, `Math.Abs(-3).repeat(2)`, `op.Algorithm(op.Arguments*).while`). Capture evaluates nothing. A value, bare callable or member path (`while(S)`, `S.repeat(2)`, `Box.Step.while`), property read, existing reference or block gives `NotAnAlgorithm` at binding, before the count and whatever the count.
- **Initial state.** Each cell of the captured call's effective supply occupies one slot. Setup makes the selections needed to determine that supply and prepares its spreads before `repeat` demands the count ([CR-9](#law-cr-9)). Zero cells give the empty state. `Z = false` / `Z().while` is `()`, and `C(*xs) = xs*` / `C().repeat(3)` is `()`.
  - A non-spread argument occupies one slot whatever its value ([SUP-01](#law-sup-01)). For `v*` use [SUP-02](#law-sup-02), including the cell transfers of [NEED-07](#law-need-07) and [CR-11](#law-cr-11).
  - Setup demands no ordinary argument VALUE. The arguments keep the captured call's roles. The step demands what its patterns inspect and its rows read ([CALL-06](#law-call-06)). Final demand follows [LOOP-07](#law-loop-07). An unread slot never runs.
  - An initial cell can carry CALLABLE identity for the first iteration ([NEED-06](#law-need-06)). Reading that callable as a value follows [CALL-05](#law-call-05). Later states contain only the values supplied by the step's rows ([LOOP-03](#law-loop-03)).

**Qualifications**
- A property read recovers no call: `Start = Step(0)` / `Start.while` is the META refusal.
- `Step(a, b).repeat(n)` is `repeat(Step(a, b), n)` through the ordinary extension fallback (DOT-03); a structural member named `repeat` would win (DOT-01). `Algo(1, 2, 0).while` is `while(Algo(1, 2, 0))`. Redundant parentheses are erased first: `S(((1, 2))).repeat(1)` is `S((1, 2)).repeat(1)`.
- A step that needs a state fails through its own binding when the state is empty: `Inc().repeat(1)` is the loop-state `ArityMismatch`.
- A spread in the step call is opened before earlier non-spread slots and before the count. `S(a, b) = a, b` / `S(trace(2), trace(3)*).repeat(trace(1))` logs `trace(3)`, `trace(1)`, `trace(2)`; without the `*` the order is 1, 2, 3.
- A step row that reads a callable slot as a value demands its zero-argument value: `Inc(x) = x + 1` / `T(f, y) = f, y` / `K(z) = T(Inc, z).repeat(1)` / `K(0)` is `ArityMismatch`.

**Examples**

```katlang
Step(*xs) = xs.count
Pair = 1, 2
Step((1, 2)).repeat(1), Step(1, 2).repeat(1), Step(Pair).repeat(1), Step(Pair*).repeat(1), Step({1, 2}).repeat(1), Step([1, 2]).repeat(1), Step(()).repeat(1), Step([]).repeat(1)
```
⇒ `S[1, 2, 1, 2, 1, 1, 1, 1]`

The collecting step counts its slots: two only for `1, 2` and for `Pair*`.

```katlang
Inc(x) = x + 1
S(g, y) = g(y), y
K(z) = S(Inc, z).repeat(1)
K(0), S(Inc, 0)
```
⇒ `S[S[1, 0], S[1, 0]]`

With `.repeat(2)` the second iteration is `NotAnAlgorithm`: the state is then `S`'s rows, which carry no callable. `S(f) = f()` / `S(5).repeat(1)` is `NotAnAlgorithm`: a value slot has no callable (PAR-01).

`K(a, b) = 7, b` / `K(1 / 0, 2).repeat(1)` is `S[7, 2]` and `K(a, b) = 7, 8` / `K(trace(1), trace(2)).repeat(1)` logs nothing. The step decides the demand order: `S(a, b) = b, a` / `S(trace(1), trace(2)).repeat(1)` logs `trace(2)`, `trace(1)`; with `.repeat(0)` the completed loop demands left to right, `trace(1)`, `trace(2)`.

<a id="law-loop-02"></a>

### LOOP-02 — Each round uses ordinary binding and dispatch on the current state

- Each round invokes the projected step exactly once in a fresh activation (HO-05, LOOP-08). Its ordered supply is the current state, one argument per slot. The loop passes those cells on without reopening, re-counting or demanding them.
- The step binds the slots as in `Step(s1, …, sk)` with that supply ([NEED-05](#law-need-05)). For example, `S([a, b]) = [b, a]` / `S([3, 4]).repeat(1)` is `L[4, 3]` (PAT-06).
- A user step's wrong count is the loop-state `ArityMismatch`. Arguments of a repeated name that do not agree in a user step keep the binder's own error: `ArityMismatch` for unequal values, `TypeMismatch` for two different definitions or a definition beside a value. For a family step use [PAT-07](#law-pat-07) with [NEED-04](#law-need-04).
- Initial cells may carry CALLABLE identity (LOOP-01). Later rounds receive values only (LOOP-03), so only the first round can compare a repeated name by identity. With `A = 1` / `Dup(x, x) = x + 1, x + 1`, `Dup(A, A).repeat(2)` is `S[3, 3]` and `Dup(A, 1).repeat(1)` is `TypeMismatch`. The step's parameter names shadow every inherited binding on every channel (PAR-01, HO-05), so a same-named outer callback or caller binding is never visible inside the step.
- The step body uses its lexical environment (RES-07). Each round is an actual call with fresh step-local bindings, whether or not they depend on the state. A property runs on demand, and subsequent reads in that round reuse its published value ([PROP-08](#law-prop-08), PROP-09). A property declared outside the step keeps its own owner. A root property's entry lasts for the run.

**Qualifications**
- [LOOP-01](#law-loop-01) and [LOOP-08](#law-loop-08) govern setup and projection. Ordinary binding and dispatch on the prepared cells do not imply that a round can be replaced by a written call ([LOOP-07](#law-loop-07)).
- A step is not a callback. A step receives k slots and may return any number of slots (HO-02, HO-03).
- Inferred parameters are in first-occurrence order (PAR-05): `Step = b, a` has parameters `(b, a)` and is the identity; write `Step(a, b) = b, a` or `Step = b, ~a` to swap.

**Examples**

```katlang
Head((x, *rest)) = x
Same(x, x) = x + 1, x + 1
Mixed(first, *middle, last) = first + 1, middle*, last + 1
Head((4, 5)).repeat(1), Head((4, 5)), Same(1, 1).repeat(2), Mixed(0, 5, 5, 10).repeat(2)
```
⇒ `S[4, 4, S[3, 3], S[2, 5, 5, 12]]`

`Same(1, 2).repeat(1)` is `ArityMismatch`, exactly like the direct call `Same(1, 2)`.

```katlang
Twice = {
  Step = n * 2
  Step(x).repeat(1)
}
G = n + Twice(n + 1)
map([3], G), G(3)
```
⇒ `S[L[11], 11]`

The step binds its own `n = 4`; reading the callback's `n = 3` would give 9.

`A = tick()` / `S(x) = { T = x + tick() ⏎ x + 1 + A - A + T - T }` / `S(0).repeat(3), A` gives `S[3, 1]`: `A` is evaluated once in the run and `T` once in each round. The same sharing holds for a state-independent `T` in each round. `Step(s) = { T = tick() ⏎ s + T + T }` / `Step(0).repeat(3)` gives `12` after three ticks, each round reading its own `T` twice and adding 2, 4 and 6.

<a id="law-loop-03"></a>

### LOOP-03 — The step's emitted row supply becomes the next state; patterns bind, they never produce

- Form each required row at most once in the activation that bound the incoming state ([LOOP-02](#law-loop-02)). `repeat` forms all rows left to right and replaces the state with their complete supply. For `while`, [LOOP-06](#law-loop-06) decides which rows run, in what order and which items, if any, become the next state.
- The step contributes items under [VAL-07](#law-val-07). For a user algorithm or block use its own rows, and for a family use the selected clause's rows.
  - A non-spread row contributes one state slot holding its value, including `()` and every call, property, selection or completed loop result ([LOOP-07](#law-loop-07)).
  - A spread row contributes its spread items, possibly none ([SUP-02](#law-sup-02)).
  - A builtin step has no written rows. Its one result counts as one non-spread row, including `()` and lists, just as in `W(p…) = builtin(p…)`.
- Patterns constrain only the incoming state ([LOOP-02](#law-loop-02), NEED-04). The category or identity of the expression that produced a row never adds or removes slots. A structured value stays one slot only when the step writes it as one value, for example a capture `(h*, next)` or a list `[h*, next]`.
- Slot count and value kinds may change, and the next round binds whatever results, even zero slots. In `repeat`, replacing several step rows with one non-spread call returning their combined value gives the next round just one slot and can change whether it binds.

**Qualifications**
- A `repeat` iteration runs row effects in written order. `S(a, b) = trace(b), trace(a)` / `S(1, 2).repeat(2)` logs `trace(2)`, `trace(1)`, `trace(1)`, `trace(2)`.
- A single parenthesized row is one slot: `S(x) = (x + 1, x < 3)` as a `while` step has the pair as its flag, a `TypeMismatch` (LOOP-06). `G(a, b) = (b, a + b)` produces one slot holding a sequence, so `G(0, 1).repeat(2)` is `ArityMismatch`, where `Fib(a, b) = b, a + b` produces two slots.
- Builtin steps: `repeat(take([1, 2, 3], 2), 1)` is `L[1, 2]`, one slot, so `repeat(take([1, 2, 3], 2), 2)` is `take`'s own `ArityMismatch`. `while(first([()]))` is `TypeMismatch`: the `()` result is one slot, hence the flag, like its wrapper `Fi(c) = first(c)`.

**Examples**

```katlang
A = (1, 2), 9
E(x, y) = (), y + 1
Sel(x, y) = A[0], y + 1
Spr(x, y) = (x, y)*, 7
Fib(a, b) = b, a + b
Nest(x) = Fib(0, 1).repeat(1), x
E(0, 0).repeat(1), Sel(0, 0).repeat(1), Spr(3, 4).repeat(1), Nest(5).repeat(1)
```
⇒ `S[S[S[], 1], S[S[1, 2], 1], S[3, 4, 7], S[S[1, 1], 5]]`

The `()` row, the selected pair and the nested loop row are one slot each; the spread row is two. With `Nest(x) = { Fib(0, 1).repeat(1)*, x }`, `Nest(5).repeat(1)` is `S[1, 1, 5]`.

Patterns bind, rows produce:
- `Dup(x, x) = { x + 1, x + 1 }` and `Dup(x, x) = { (x + 1, x + 1)* }` both give `Dup(1, 1).repeat(2)` as `S[3, 3]`. With diverging rows `x + 1, x + 2`, `Dup(1, 1).repeat(1)` is `S[2, 3]` and `Dup(1, 1).repeat(2)` is `ArityMismatch`, the repeated-name failure of the next binding (NEED-04), like the direct call `Dup(2, 3)`.
- `Step((a, b)) = (b, a + b)` / `Step((0, 1)).repeat(3)` is `S[2, 3]`: one sequence value is one slot, re-bound by `(a, b)`. `Step2((a, b)) = { (b, a + b)* }` supplies two items: `Step2((0, 1)).repeat(1)` is `S[1, 1]`, and `Step2((0, 1)).repeat(3)` is `ArityMismatch` because its one pattern cannot bind two state slots.
- Histories: `P((*h), n) = (h*), n + 1` / `P((1, 2), 0).repeat(2)` is `S[S[1, 2], 2]`; `Grow([*h], n) = [h*, n], n + 1` / `Grow([], 0).repeat(3)[0]` is `L[0, 1, 2]`. Without the capture, `P((*h), n) = h*, n + 1` supplies the history's items: `P((1, 2), 0).repeat(1)` is `S[1, 2, 1]`, and `.repeat(2)` is `ArityMismatch`.
- Kind and size changes: `Grow(*h) = h*, h.count` / `Grow(0).repeat(3)` is `S[0, 1, 2, 3]`; `B = {[x]}` / `B(1).repeat(2)` is `L[L[1]]`; `Drop(*xs) = { ()* }` / `Drop(1).repeat(2)` is `()`: zero slots, still bound by the collecting step. A brace block is named to be a step (`repeat({[x]}, 2)` is the META refusal).

<a id="law-loop-04"></a>

### LOOP-04 — (retired: merged into LOOP-03)

<a id="law-loop-05"></a>

### LOOP-05 — `repeat` invokes the step exactly `count` times, and `count` is a non-negative whole number

*C#-only by design: the rejection of a non-integral count (Decimal128 tier; Lean's count is an `Int`).*

- Demand the count once as a value ([CALL-05](#law-call-05)) after preparing the captured supply and before demanding ordinary initial slots ([CR-9](#law-cr-9)). Thus `Inc([1][5]*).repeat(1 / 0)` is `BadIndex`, and `Inc(1 / 0).repeat(-1)` is the count's `IllegalInEval` with the non-spread cell unevaluated.
- Its value must be a whole number:
  - a string, Boolean, sequence, list or `()` gives `TypeMismatch`.
  - a non-integral number gives `IllegalInEval`.
  - a negative whole number also gives `IllegalInEval`.
  - a whole number written with a fractional quantum, such as `2.0`, is accepted.
- `repeat(Step(s…), n)` invokes the step exactly n times. Each round binds the current state ([LOOP-02](#law-loop-02)) and produces the next ([LOOP-03](#law-loop-03)). [LOOP-07](#law-loop-07) forms the result from the final state.
- **Zero rounds.** Setup still runs. Binding `meta step` refuses a non-invocation whatever the count ([LOOP-01](#law-loop-01)). [CR-9](#law-cr-9)'s setup checks still apply: supply preparation, any selection made at setup and the refusal of an intrinsic-shaped step (`NotAnAlgorithm`). The loop skips step projection, any selection deferred to it and the selected member's access check. It never binds the state to the step or invokes it. The initial state is final, so [LOOP-07](#law-loop-07) still demands its values.
  - With `o` supplied a `G2` whose `F` is local-only, `o.F(1).repeat(0)` gives `1`. The static reads `G2.F(1).repeat(0)` and `G.Algorithm(1).repeat(0)` outside the owner are refused before execution ([RES-08](#law-res-08)).

**Qualifications**
- C# uses its largest supported iteration count for any larger valid count. See [Loop execution](../design/language-rules/sequences-lists-and-calls.md#loops-patterns-bind-rows-produce-spread-opens) for the bound and diagnostics.

*Evidence.* [Ledger rows E-14 and E-15](../design/formal-correspondence-ledger.md#evaluator-and-heap) separate the Lean `repeat` driver from the comparison of one step with an ordinary call and give the premises of each.

**Examples**

```katlang
S(x) = trace(x) + 1
repeat(S(0), 3)
```
⇒ `3`

The host logs `trace(0)`, `trace(1)`, `trace(2)`.

```katlang
Run(f, s) = repeat(f(s), 0)
count(5).repeat(0), Run(1 / 0, 5)
```
⇒ `S[5, 5]`

A value can stand in the step position only through a parameter, and zero iterations never project it. Written directly, `repeat(1 / 0, 0)` is the META refusal. A family that would not match is never projected either: `F(0) = 1` / `repeat(F(5), 0)` is `5`.

With `S(x) = x + 1`: `repeat(S(0), -1)` and `repeat(S(0), 2.5)` are `IllegalInEval`; `repeat(S(0), true)`, `repeat(S(0), [1])` and `repeat(S(0), ())` are `TypeMismatch`; `repeat(S(0), 2.0)` is `2`. The count is demanded as soon as the captured supply is prepared, while a non-spread initial cell stays suspended: `repeat(S(trace(0)), trace(2))` is `2`, logging `trace(2)` then `trace(0)`.

<a id="law-loop-06"></a>

### LOOP-06 — `while` reads its continuation flag first: the last effective output item is a Boolean flag, and `false` returns the state that entered the round

- Each round charges one loop step ([LOOP-08](#law-loop-08)). Every row formed in the round shares its one activation, parameter cells and local-property entries ([LOOP-02](#law-loop-02)).
- **Flag discovery runs right to left.** Form one complete row at a time ([LOOP-03](#law-loop-03)) until a row supplies at least one item. Its last item is the continuation flag. A trailing spread row that supplies nothing is formed (effects included) and passed over. `Tail(n) = ()` / `Step(n) = n + 1, n < 2, Tail(n)*` reads its flag from `n < 2`.
- Only a Boolean flag is valid (BOOL-02). A number, string, sequence (including a parenthesized pair), list or `()` gives `TypeMismatch`. If the written rows supply no items, the step gives `ArityMismatch`. A step with no written output gives `MissingOutput`. See [Loop execution](../design/language-rules/sequences-lists-and-calls.md#loops-patterns-bind-rows-produce-spread-opens) for the reports.
- `false` stops. The loop returns the state that entered the round, without forming the remaining earlier rows: they are never evaluated, so their effects do not happen and their errors are not reported. On the first round this is the initial state, still lazy until the loop's final materialization (LOOP-07).
- `true` continues. Form the remaining earlier rows left to right, each at most once. If the complete supply has several items, the next state contains all but the last in written order. If it has just one item, that item serves as both flag and next state. The next round's binding checks the new state's arity.
- Protection is row-granular. Each row is one ordinary value: a call or spread inside a row runs its own rows left to right before any of its items exists. A flag produced inside the same row as the transition (`Step(x) = Pack(x)*`, a builtin, host or wrapper step) gets no early exit, and whatever the flag row itself needs (a shared local property, a division it reads) is computed first by ordinary call-by-need.
- Only `while` reads its rows this way. Ordinary calls and `repeat` form every row left to right (LOOP-03); the order belongs to the `while` receiver, not to a callable kind (LOOP-08).

**Qualifications**
- The flag row's failure, or its non-Boolean value, is reported before any earlier row is formed.
- The flag row's effects, host calls, random draws and lazy initial-cell demands precede the transition rows'; on the stopping round the transition rows do not happen. Writing the flag to read a local that holds the transition forces the transition first.
- "While the condition holds" is exact when the flag is computed from the step's inputs. A flag computed from a candidate tests the candidate, and the returned state is still the one that entered the round.
- A loop whose flag never becomes `false` never ends by itself. A failing step, a host limit or cancellation can stop it (LOOP-08, RUN-03).
- A flag written as a capture that normalizes to a Boolean, such as `(x < 3, ()*)`, `([x < 3]*)` or `((x < 3))`, is accepted (BOOL-02).

**Examples**

```katlang
S(i, acc) = i + 1, acc + i, i < 5
while(S(0, 0))
```
⇒ `S[5, 10]`

At state `(5, 10)` the flag `5 < 5` is `false`, so the loop returns `(5, 10)` without forming `i + 1` or `acc + i`.

```katlang
S(x) = not x
S(false).while
```
⇒ `true`

The first round emits only `true`, which serves as both continuation flag and next state. The second round emits `false` and returns its incoming state, `true`.

```katlang
Step(x) = 10 / (x - 1), x > 1
Step(1).while
```
⇒ `1`

`S(x) = trace(x) + 1, x < 0` / `while(S(5))` is `5` with nothing logged. `S(x) = trace(x + 1), trace(x < 3)` / `S(2).while` is `3` and logs `trace(true)`, `trace(3)`, `trace(false)`: the flag first. `S(x) = 1 / 0, trace(false)` / `S(1).while` is `1`.

What the flag needs still runs: `Step(x) = 10 / (x - 1), 10 / (x - 1) > 0` / `Step(1).while` is `DivisionByZero`, as is the same step with a shared local `Q = 10 / (x - 1)`; `Pack(x) = 10 / (x - 1), x > 1` / `Step(x) = Pack(x)*` / `Step(1).while` is `DivisionByZero`.

Flag failures: `S(x) = x + 1, 1`, `S(x) = 1 / 0, 5` and `S(x) = x + 1, 'a'` are `TypeMismatch`, the second before `1 / 0` is formed. From `S(0)`, `S(x) = x < 3` fails on its second iteration, when its state `true` reaches `x < 3`. `S(x) = { ()* }` is `ArityMismatch`.

The state may change kind: `S(x) = if(x == true, 0, true), x != 0` / `S(true).while` is `0`.

<a id="law-loop-07"></a>

### LOOP-07 — The loop result is ONE value: the canonical capture of the final state's slots, one item at every receiver

- At completion, demand the VALUE of the remaining final-state slots from left to right, reusing completed cells and stopping at the first failure. This includes the initial state after zero rounds of `repeat` or a first `false` flag in `while` ([LOOP-01](#law-loop-01), [LOOP-06](#law-loop-06)).
- Capture the final values under [VAL-03](#law-val-03). Zero slots give `()`, one gives that value and several give one sequence. The emitted count at this value boundary is `Result.valueCount`, zero for `()` and one otherwise ([VAL-06](#law-val-06)).
- With no slots there is nothing to demand. `Z = false` / `Z().while` returns `()`. With `T = true` / `T().while`, the sole item is both flag and next state, so the next round supplies one item to a zero-parameter step and fails with `ArityMismatch`.
- An unspread loop result contributes **one item at every receiver**, even when the value is `()`. This holds for root and body rows ([VAL-07](#law-val-07), [Root output-row counts](../design/language-rules/evaluator-and-hosting.md#root-output-row-counts-2026-11-20)), captures, lists and arguments ([SUP-01](#law-sup-01)) and step rows ([LOOP-03](#law-loop-03)). Only an explicit spread such as `repeat(…)*` supplies the value's immediate items, zero for `()` ([SUP-02](#law-sup-02)).
- A callback returns its ordinary call result to `map` or `reduce` ([HO-03](#law-ho-03)). Thus `N(x) = ()` / `E(x) = repeat(N(x), 1)` / `map([1], E)` is `L[S[]]`.
- In `Step(a…).repeat(1)`, bind and dispatch the projected step on the prepared cells ([LOOP-02](#law-loop-02)). Form its rows from left to right. Their complete supply is the final state ([LOOP-03](#law-loop-03)). Capture those slots and count the resulting value as above.
- The step invocation neither claims nor fills the callee's property entry. A qualifying direct call that finds the entry empty and inactive owns it while its body runs ([PROP-06](#law-prop-06), [PROP-09](#law-prop-09)). This can change reads inside the body as well as later reads. Nested reads and calls follow the ordinary ownership rules, and step-local properties keep their per-round entries.
- In `S(s…).repeat(2)` the second round receives the first round's slots ([LOOP-03](#law-loop-03)). For one slot, `S(S(s…))` supplies the same number of items, whether the row is a pair (`Pair(x) = (x, x)`), a list (`W(x) = [x, x]`) or `()`. For zero or several slots the corresponding spelling is `S(S(s…)*)` (`Fib(a, b) = b, a + b`). Both spellings supply one item for a scalar. Matching the count alone cannot justify a rewrite. A nested call can stay unevaluated or be captured by `meta` ([NEED-05](#law-need-05), [CR-2](#law-cr-2)).

**Qualifications**
- The slot count stays inside the loop. `count(repeat(…))` counts the elements of the resulting value ([COLL-03](#law-coll-03)). One slot holding a pair and two slots holding its elements both give a count of two.

**Examples**

```katlang
Fib(a, b) = b, a + b
Coll(*xs) = xs
X = repeat(Fib(0, 1), 3)
repeat(Fib(0, 1), 3).Coll, repeat(Fib(0, 1), 3)*.Coll, count(repeat(Fib(0, 1), 3)), X.Coll, repeat(Fib(0, 1), 3)[0]
```
⇒ `S[L[S[2, 3]], L[2, 3], 2, L[S[2, 3]], 2]`

With `T = if(tick() == 1, T + T, tick())`, compare fresh runs. `T().repeat(1)` gives `6` because the first nested read publishes `3` and the second reuses it. `T()` gives `8` because the two re-entrant reads compute `3` and `5` independently. Only the outer call publishes `8`. Appending `, T, tick()` gives `S[6, 3, 4]` and `S[8, 8, 6]` respectively.

`Fibonacci(a, b) = b, a + b` / `Fibonacci(0, 1).repeat(10)` is the one row `(55, 89)`; with a trailing `*` it is the two rows `55` and `89`; `Fibonacci(0, 1).repeat(10), 7` is `S[S[55, 89], 7]`.

A nested loop as a step row is one slot: `Two(a, b) = repeat(Fibonacci(a, b), 2)` / `Two(0, 1).repeat(3)` is `ArityMismatch`, like its helper form `Inner(a, b) = repeat(Fibonacci(a, b), 2)` / `Two(a, b) = Inner(a, b)`; the spread forms `Two(a, b) = { repeat(Fibonacci(a, b), 2)* }` and `Two(a, b) = { Inner(a, b)* }` give `S[8, 13]`. In [HO-03](#law-ho-03) the loop in the callback returns one value per element, just as the helper `H(x) = repeat(Fib(x, 1), 2)` would.

The slot count stays inside the loop: `P1(p) = (p[0] + 10, p[1] + 10)` / `repeat(P1((10, 20)), 1)` (one slot holding a pair) and `P2(a, b) = a + 10, b + 10` / `repeat(P2(10, 20), 1)` (two slots) are both `S[20, 30]`, and `==` gives `true`.

```katlang
Pair(x) = (x, x)
Fib(a, b) = b, a + b
repeat(Pair(1), 2) == Pair(Pair(1)), repeat(Fib(0, 1), 2) == Fib(Fib(0, 1)*), repeat(Fib(0, 1), 1) == Fib(0, 1)
```
⇒ `S[true, true, true]`

The mismatched nestings `Pair(Pair(1)*)` and `Fib(Fib(0, 1))` are `ArityMismatch`.

<a id="law-loop-08"></a>

### LOOP-08 — A loop step is an ordinary callable invoked over the current state supply

- **Projection.** The first iteration projects CALLABLE from the canonical callee cell ([CR-13](#law-cr-13)). [CR-9](#law-cr-9) determines when the loop selects a member and checks access. Projection follows ordinary lookup through owners, the prelude and opens, structural paths ([DOT-09](#law-dot-09)), aliases ([FWD-03](#law-fwd-03)) and forwarded parameters ([HO-01](#law-ho-01)). It demands no VALUE of that cell ([NEED-06](#law-need-06)). A step invocation neither reads, claims nor fills the callee's property entry ([PROP-06](#law-prop-06), [LOOP-07](#law-loop-07)).
- [LOOP-02](#law-loop-02) binds the current state afresh. [LOOP-03](#law-loop-03) determines each row's contribution and [LOOP-06](#law-loop-06) governs the flag and stopping rule for `while`. Effects, random draws, cancellation and failures follow the work actually performed ([NEED-03](#law-need-03), [RUN-03](#law-run-03)).
- Every callable is a valid step: user algorithms and blocks, clause families, prelude builtins (`if`, `map`, `while` and `repeat` included), Math functions, host operations, aliases of any of these, opened, qualified and dotted members, and forwarded callables. Validity never depends on the callable's category or representation, its number of clauses or the spelling that reached it.
- An absent CALLABLE identity gives `NotAnAlgorithm` only when an iteration needs the step. A projection failure keeps its kind ([NEED-06](#law-need-06)). A genuinely zero-parameter callable can be projected but rejects a nonempty state with the loop-state `ArityMismatch`.
- A failing step keeps its ordinary failure. Neither `ArityMismatch` nor `NoMatchingBranch` ends a loop successfully. Only a `false` flag stops `while`.

**Qualifications**
- An intrinsic-shaped invocation such as `5.string().repeat(1)` is captured, but loop setup refuses it with `NotAnAlgorithm` ([CR-2](#law-cr-2), [CR-9](#law-cr-9)).
- A builtin's callback slot can invoke only a state slot that carries CALLABLE identity, an initial slot written as a callable: `repeat(map([1, 2], { x + 1 }), 1)` is `L[2, 3]`, `repeat(map([1, 2], 5), 1)` is `map`'s own `NotAnAlgorithm`, and `repeat(map([1, 2], { x + 1 }), 2)` is `map`'s own `ArityMismatch` at iteration 2, since results carry no callable identity.
- Builtins keep their argument roles: `repeat(if(false, 1 / 0, 2), 1)` is `2`.
- Loops are steps like any builtin: with `Step = { x + 1 }`, `repeat(repeat(Step(0), 2), 1)` is `2` (in the first round the cell `Step(0)` of the captured call is the `meta step` of that inner `repeat`), a second iteration is `repeat`'s own `ArityMismatch`, and `while(repeat(Step(0), 1))` is a `TypeMismatch` flag.
- [RUN-01](#law-run-01) applies to every kind of step. See [Loop execution](../design/language-rules/sequences-lists-and-calls.md#loops-patterns-bind-rows-produce-spread-opens) for planning and step diagnostics.
- A loop-step invocation charges one step and no dynamic depth (Q-39, RUN-03). A step whose invocation starts a loop nests loops: the outer loop is still running while the inner one runs. A host bounds how many loops run at once instead (RUN-03, loop nesting). A loop counts from its first round until it has returned its value, however many rounds it runs. A `repeat` of zero rounds never counts (LOOP-05), and a `while` whose first flag is `false` counts, because reading the flag is a round (LOOP-06). The limit is host policy and changes nothing about what a step may be or what an admitted loop computes.

**Examples**

```katlang
Step(0) = 0
Step(n) = n - 1
repeat(Step(3), 2), Step(3).repeat(5), Step(Step(3))
```
⇒ `S[1, 0, 1]`

Each iteration is the ordinary family call.

```katlang
Countdown(0) = 0, false
Countdown(n) = n - 1, true
Countdown(3).while
```
⇒ `0`

A family is a `while` step with a base case, and the selected clause's last row is the flag.

```katlang
C(c) = count(c)
repeat(count([1, 2]), 1), repeat(C([1, 2]), 1), count([1, 2]).repeat(1)
```
⇒ `S[2, 2, 2]`

A builtin step is its one-row wrapper.

- Multi-slot family: `Gcd(a, 0) = a, 0, false` / `Gcd(a, b) = b, a mod b, true` / `Gcd(48, 18).while[0]` is `6`.
- Spellings: with `Inc = { x + 1 }` and `Swap = { b, a }`, `repeat(abs(-3), 2), repeat(Math.Abs(-4), 1), repeat(Inc(0), 3), repeat(Swap(5, 6), 1)` is `S[3, 4, 3, S[5, 6]]`. A brace block is not a callable reference, so it is named to be a step; `{ x + 1 }(0)` is `UnseparatedSameLineItem` (SYN-07A). A block reaches a loop unnamed through a parameter: `Apply(f, x) = repeat(f(x), 1)` / `Apply({x * 2}, 21)` is `42`.
- Opened and qualified: `open Lib` / `Lib = { public Step(x) = x + 1 }` / `repeat(Step(0), 2)` is `2`; `open Math` / `repeat(Abs(-4), 1)` is `4`; with a family member, `Lib = { public Step(0) = 0 ⏎ public Step(n) = n - 1 }` / `repeat(Lib.Step(3), 2), Lib.Step(3).repeat(2)` is `S[1, 1]`, while the bare path `repeat(Lib.Step, 2)` is the META refusal.
- Aliases and forwarding: with the family `Step` above, `A = Step` / `repeat(A(3), 2)` is `1`, and `Run(f, *s) = repeat(f(s*), 2)` / `Run(Step, 3)` is `1`. `Loop(g) = while(g(0))` / `Loop(SumWhile)` with `SumWhile(x) = x + 1, x < 2` is `2`.
- Failures: `F(0) = 1` / `F(1) = 2` / `repeat(F(5), 1)` is `NoMatchingBranch` exactly as `F(5)`; `repeat(Step(1, 2), 1)` and `repeat(take([1, 2]), 1)` are the callee's `ArityMismatch`; `Run(f) = repeat(f(0), 1)` / `Run(5)` is `NotAnAlgorithm`; `Z = 5` / `repeat(Z(0), 1)` is the loop-state `ArityMismatch`.
- A step as a forwarded reference: with `S(x) = x + 1, x < 3`, `W(step) = while(step)` forwards the original call, so `W(S(0))` loops and gives `3`; `W(meta step) = while(step)` hands on a captured reference, which the META binder refuses (REF CR-4).

## SYN — Syntax and layout: vocabulary, rows, delimiters, separators, lines, and markers

This section fixes how source text becomes a program: the reserved vocabulary and literals, comments and physical lines, declarations and output rows, the three delimiters and grouping, separators and line continuation, line-anchored declaration heads, the star roles and marker attachment, and strings. Lean has no lexer or parser and sees only the elaborated AST, so these rules are C#-only by design: the C# parser is the sole implementation, and the constitution states the grammar's reading of valid programs. See [SUP-01](#law-sup-01) for written slots and [VAL-07](#law-val-07) for output rows. A **physical line** ends at a line feed. Parsing never consults meaning (SYN-13). See [SYN-14](#law-syn-14) for parser recovery and [RUN-04](#law-run-04) for source entry. Recovery shapes, diagnostic wording and spans are tooling and outside this section.

<a id="law-syn-01"></a>

### SYN-01 — Exactly ten words are keywords. Names are exact and source cannot declare `load`

*C#-only by design.*

- Exactly ten spellings are keywords, never identifiers: `div mod and or xor not public open true false`. Reservation is exact and case-sensitive, so `True`, `Open` and `NOT` are ordinary identifiers.
- `true` and `false` can never be declared, shadowed, used as a parameter, or inferred as an implicit parameter. In a clause head they are literal patterns (PAT).
- Other identifiers follow ordinary name resolution except for the special uses below. These ordinary names include every builtin (`if`, `count`, `sum`, `map`, …), `tick`, `Output`/`output`, `self`, `when`, `empty`, `content`, `spread` and `string`. The prelude is shadowable (RES-06).
- An identifier is a maximal run that starts with `_` or a letter and continues with `_`, letters or digits. A letter is a code unit of Unicode category Lu, Ll, Lt, Lm or Lo, and a digit is one of category Nd. An identifier is classified whole: a keyword spelling is always the keyword. Characters are classified per UTF-16 code unit, so surrogate pairs and combining marks are not identifier characters.
- Two identifiers are the same name if and only if their UTF-16 code units are identical: comparison is case-sensitive and ordinal, with no normalization. `Rate` and `rate` are different names, and a user `IF` never shadows the prelude `if`. No casing convention decides inference, visibility or kind.

**Qualifications**
- A few spellings are recognized by the implementation without being keywords: the call `load(...)` during load elaboration (MOD-07), the dot intrinsics `.string`, `.Invoke`, `.Arguments` and `.Algorithm` ([DOT-01](#law-dot-01)), the root's own `MinDecimalPlaces` and `MaxDecimalPlaces` properties, which the engine reads after output (RUN-06), and the contextual modifier `meta`. `load` lexes as an identifier, but source may neither declare it nor use it as a bare reference (MOD-07). `load = 5` is `ReservedLoadBinding`, while `Load = 5` / `Load` is `5`.
- `meta` modifies a parameter only when it is directly followed on the same line by another pattern item: `Capture(meta operation) = operation`. `F(meta)`, `F(meta, x)` and `meta = 3` keep the ordinary name, and a misplaced modifier is `InvalidMetaParameter` (PAR-01).
- A near match differing in case never resolves the name (RES-01).

**Examples**

```katlang
True = 1
self = 2
empty = 3
Open = 4
when = 5
π2 = 6
True + self + empty + Open + when + π2, not false
```
⇒ `S[21, true]`

- `true = 1` and `not = 1` are `UnexpectedToken`; `x = !true` is `UnexpectedCharacter` (`!` is not a token; write `not`).
- `F(true) = 1` / `F(false) = 0` / `F(true), F(false)` gives `S[1, 0]`: the reserved literals are patterns, not binders.
- `K = X + y` / `K(2, 3)` gives `5`: casing never decides inference.
- `rate = 1` / `Rate = 2` / `IF(x) = x * 100` / `rate, Rate, IF(3), if(true, 4, 5)` gives `S[1, 2, 300, 4]`.
- Nothing is normalized: `ﬁ = 1` / `fi = 2` / `ﬁ, fi` (the U+FB01 ligature is a letter) gives `S[1, 2]`.
- `F(MaxDecimalPlaces) = MaxDecimalPlaces + 1` / `F(1)` is `2`: a parameter with that name is ordinary.

<a id="law-syn-02"></a>

### SYN-02 — Literal forms: unsigned decimal numbers, raw single-quoted strings, and the two Boolean keywords

*C#-only by design.*

- A number literal is ASCII digits with `_` allowed only between digits, an optional `.digits` fraction, and an optional lower-case exponent `e` with an optional sign and digits. It never starts or ends with `.`, and `E` is not an exponent marker.
- A literal never carries a sign: `-2` is prefix minus applied to `2` (OP). The numeric value a literal denotes (Decimal128, rounding, out-of-range rejection) belongs to OP.
- A string literal is raw single-quoted text, `'…'`, with no escape mechanism and nothing evaluated inside it: it cannot contain `'`, CR or LF (SYN-15). It is one `StringLiteral` token carrying the text. A `"` never starts a literal: it is `UnsupportedDoubleQuotedString` (SYN-15).
- The only Boolean literals are the keywords `true` and `false`.
- Lexing is greedy and maximal: a literal never absorbs a following letter, and what it cannot absorb starts a new token.

**Examples**

```katlang
1_000, 1.5e-2, 'it is', true, -2, 0.1 + 0.2
```
⇒ `S[1000, 0.015, 'it is', true, -2, 0.3]`

- `1E3` is `UnseparatedSameLineItem` (the literal `1`, then the name `E3`). `.5` and `1.` are `UnexpectedToken`. `'it''s'` is two strings, `UnseparatedSameLineItem`: no literal holds an apostrophe.
- `1__0, 1_0.0_1` gives `S[10, 10.01]`: several underscores may separate digits. `1e7000` is `NumberLiteralTooLarge`.
- `'a # not a comment', 'x' == 'x'` gives `S['a # not a comment', true]`.
- With `x = 5`, `-x ^ 2` is `-25`: minus applies to the power because literals and names are unsigned.

<a id="law-syn-03"></a>

### SYN-03 — The lexer skips Unicode White_Space between tokens. The grammar ignores comments and only LF ends a line

*C#-only by design.*

- Between tokens the lexer skips precisely Unicode `White_Space` (U+0009–U+000D, U+0020, U+0085, U+00A0, U+1680, U+2000–U+200A, U+2028, U+2029, U+202F, U+205F and U+3000). U+200B is an unexpected character there. Whitespace can separate tokens or break direct attachment. It supplies no comma. The physical line and adjacency rules still govern selection, unary minus and stars.
- A `#` outside a string literal starts a comment that runs to the next CR, LF or end of input; no whitespace is needed before it. `//` is not a comment: it is two division tokens, so `1 // 2` is `UnexpectedToken`. A `#` in the text of a string literal is text, and so is one inside a rejected double-quoted run, which the lexer never interprets (SYN-15).
- Comments are invisible to every grammar decision: continuation, slot separation, declaration-head lookahead and star classification. A CR can end a comment or a rejected double-quoted run without starting a row. A terminating LF keeps its row and continuation meaning.
- A physical line break is LF alone. `\r\n` breaks the line through its `\n`; a lone `\r` is whitespace that separates no rows. Backslash is no continuation. Every line rule in this section (SYN-07, SYN-08, SYN-10, SYN-11) is stated over these physical lines.

**Examples**

```katlang
# a leading comment
A = 5 # five
A # the next line is a new row, not A - 1
-1
value=6#7
value
```
⇒ `S[5, -1, 6]`

- Without the comments the same program gives the same rows.
- `A = 5 -  # comment` newline `1` / `A` gives `4`: a trailing operator still continues past a comment. `1 # comment` newline `+ 2` gives `3`.
- `Foo(x) # comment` newline `= x` is `UnexpectedToken`: a comment cannot help a head span lines (SYN-10).
- `A = 1\rB = 2\rA + B` (CR-only line endings) is `UnseparatedSameLineItem`, because it is one physical line. The same text with `\r\n` gives `3`.

<a id="law-syn-04"></a>

### SYN-04 — An algorithm body is a set of declarations plus an ordered list of output rows; there is no output keyword

- Every item of a body, the root included, is a declaration or an output row. Declarations are `open …` (MOD), a named definition, or a flat deconstruction such as `x, *y, z = body` or `*xs = body` (VAR).
- A named definition has the form `[public] Name = body` or `[public] Name(patterns) = body`. The written list may be empty (`F() = body`, [SYN-09](#law-syn-09)). [PAT-01](#law-pat-01) classifies the whole same-name group.
- Where [SUP-08](#law-sup-08) permits, one output-spreading marker attaches directly to the name without a list (`A* = 1, 2`) or to the closing parenthesis (`F()* = 1, 2`, `F(x)* = x, x`). A family marks every clause or none. Neither `open` nor a deconstruction target takes that marker (SYN-11, SYN-12).
- Every other item is an output row and contributes to the algorithm's output in written order (VAL-07).
- Rows and declarations interleave freely. Declaration order is unobservable (RES-10). The positional rules are the placement of `open` (MOD-01), the written order of a clause family's clauses, which is its selection order (PAT-02), and the row position of a deconstruction's right-hand side, which can reorder inferred parameters (RES-10).
- `=` only ends a declaration head; it is never an expression operator. Equality is `==` (CMP), and `A = x = 1` is malformed.
- There is no output keyword: `Output` and `output` are ordinary names.
- `public` prefixes only a property or clause definition, on the same line as the name, and a same-name clause family must be uniformly public or private. It never applies to `open`, a deconstruction or a row. Its only meaning is visibility to `open`: which names an `open` provides and which steps a dotted `open` target may take (RES-08, MOD-03, MOD-05). It affects neither exposure (RES-08, PROP-08) nor structural access.

**Qualifications**
- A program with no rows (`A = 1` / `B = 2`) has no program output. The engine reports it as no output and the raw evaluator as `MissingOutput`; that difference is host layering (VAL-05, RUN), not syntax.

**Examples**

```katlang
Total = Price * Count
Output = 5
Total
Price = 3
Output + output
output = 1
Count = 2
```
⇒ `S[6, 6]`

- These are parse failures: `A = x = 1` (`UnexpectedToken`; `x == 1` is an expression row, failing later as `UnresolvedImplicitParams`); `Algo(x, y) = { Prop = 7 }` (`ExplicitParametersRequireOutput`, a Lean-modeled constraint, VAL-05); `Rate = 5` / `Rate = 6` (`DuplicateProperty`, PROP-01); `public x, y = 1, 2` and `public 1` (`UnexpectedToken`); `X = { public open M … }` (`InvalidOpenDeclaration`); a clause family with a `public` first clause and a private second one (`ClauseVisibilityMismatch`).
- `open Lib` / `Lib = { public A = 1 ⏎ B = 2 ⏎ public F(0) = 10 ⏎ public F(n) = n + A ⏎ 0 }` / `A, F(0), F(5), Lib.B` gives `S[1, 10, 6, 2]`: structural access `Lib.B` reaches a private member (DOT-01).
- `F(n) = n` / `F(0) = 100` / `G(0) = 100` / `G(n) = n` / `F(0), G(0)` gives `S[0, 100]`: clause order is selection order.

<a id="law-syn-05"></a>

### SYN-05 — Only a brace block (and the root) creates a scope; parentheses group and capture, brackets build lists, and indentation means nothing

- `( … )` groups an expression, captures several slots or a lone spread into one value (SUP-06), and delimits call arguments. `[ … ]` constructs one list (SEQ-02) or, on the same physical line after a completed receiver expression, delimits that receiver's selector list (SEQ-05). `{ … }` is an algorithm with its own lexical scope (ALGHO).
- A brace inside a string literal is text, never that brace: a string is raw (SYN-15).
- Only `{ … }` and the program root may contain declarations. `open`, property and clause definitions, and deconstructions inside `( … )` (a group or an argument list) or `[ … ]` are parse errors.
- A brace block's declarations, its `open` included, never leak outward, and a brace block is legal in any expression position.
- The three empties differ: `()` is the empty sequence value, `[]` the empty list, and `{}` an algorithm with no output, which is not a value (VAL-04, VAL-05).
- In a parameter list or clause head, `( … )` is a sequence pattern and `[ … ]` a list pattern (PAT-06); neither delimiter groups inside a pattern. `[` is contextual: it begins a list pattern there, a selector list after a same-line receiver expression (SEQ-05), and a list expression everywhere else.
- A definition whose entire body is one brace block (after redundant-group erasure) is that block, so its members are the definition's members.
- Indentation and blank lines never create or close a scope.

**Examples**

```katlang
A = 10
X = { A = 1
  A + 1 }
Outer(v) = v + Inner
  Inner = 100
X
{ A = 5
  A * 2 }
A, Inner, Outer(1)
(), [], [()]
```
⇒ `S[2, 10, 10, 100, 101, S[], L[], L[S[]]]`

The block-local `A` values (1 and 5) never leak, and the indented `Inner` is a root property, so the root can read it.

- `(A = 1)`, `F(x = 1)` and `(open Math)` are `DeclarationInParentheses`; `[A = 1]` is `UnexpectedToken`.
- `{}` and `X = {}` / `X` are `MissingOutput` errors.
- `Y(x) = 99` / `X = { Y = 1 ⏎ 0 }` / `Z = ({ Y = 2 ⏎ 0 })` / `W = { Y = 3 ⏎ 0 }, 5` / `X.Y, Z.Y, W.Y` gives `S[1, 2, 99]`. `Z` is the block, because its redundant group is erased (SYN-06). `W` has two slots, so it has no member `Y`, and `W.Y` is the extension call `Y(W)` (DOT-01).
- `X = { A = 1 ⏎ A }` / `X.A` is `1`: structural access reaches a non-public block member.
- `Twice(f) = f(f(1))` / `Twice({ x * 3 })` is `9`: a block in argument position.

<a id="law-syn-06"></a>

### SYN-06 — A valid one-slot, non-spread expression group IS its content (`E ≡ (E) ≡ ((E))`)

*C#-only by design.*

- A parenthesized group with no declarations, exactly one slot, and a slot that is not a spread elaborates to the very node inside it, whatever that node's kind: a name, a call, a dot edge, a selection, a list, a block, a capture, `()`, or a graced name.
- Wherever both spellings occupy the same expression position, no observer can tell the grouped spelling from the bare one: value, emitted count, normalization, every binding form, storage, caching and value demand, selection, dot receiver, spread, callable target, algorithm identity on the higher-order channel, open target, evaluation count and order, error kind, and every execution strategy.
- Parentheses never create, remove or change algorithm identity, at any nesting depth: `Apply((F))` ≡ `Apply(F)`, `(F)(x)` ≡ `F(x)`, `({…})` ≡ `{…}`, and `map(xs, (F))` ≡ `map(xs, F)`.
- Only a group whose parentheses do something survives, as a capture: several slots `(a, b)`, or a lone spread `(A*)` (SUP-06, SUP-07).
- Pattern parentheses are different. In a parameter pattern, parentheses are a sequence pattern, never grouping: `F((x))` is the invalid one-item sequence pattern, not `F(x)`, and `(…)` / `[…]` select the value kind they destructure (PAT-06). Grouping applies to call arguments (`F((A))` is `F(A)`), never to patterns.

**Qualifications**
- Grouping does not satisfy a requirement on the written form. `open (M)` groups a name, but only a direct string literal gets load sugar. `open ('url')` is `BadOpenForm` ([MOD-02](#law-mod-02)). Grace attaches to a bare name, so `(a~)` groups a marked name while `(a)~` is invalid ([SYN-12](#law-syn-12)).
- A grouped dotted callee erases to the dot node, so `(Box.G)(2)` is a call on the argumentless edge `Box.G` while `Box.G(2)` attaches the arguments to the edge. A structural path carries its member's identity in callee position (DOT-09), so both are the member call. On a structural miss the grouped callee is a computed value, and calling it is `NotAnAlgorithm` except for the callable `.Algorithm` link ([DOT-09](#law-dot-09)). `(Box.V)()` is fresh, like `Box.V()`.
- A redundant group leaves no semantic distinction. See [Parentheses group syntax](../design/language-rules/syntax.md#parentheses-group-syntax) for source locations.

**Examples**

```katlang
A = (1, 2)
Coll(*xs) = xs
F(x) = x * 10
Coll(A), Coll((A)), Coll(((A))), Coll((A*)), Coll(A*)
(F)(3), ((7)), (()), ((1, 2)), (A).count
```
⇒ `S[L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[S[1, 2]], L[1, 2], 30, 7, S[], S[1, 2], 2]`

`(A*)` is a real capture (one value); only the unparenthesized `A*` supplies two items.

```katlang
T = tick()
(T), ((T)), T, (T).count, count((T)), (T)()
```
⇒ `S[1, 1, 1, 1, 1, 2]`

Every grouped read is the one cached read; only the explicit call `(T)()` evaluates afresh (PROP-06).

- With `Obj = { public V = 7 ⏎ 0 }` and a lexical `V = 99`, `Obj.V, (Obj).V, ((Obj)).V` gives `S[7, 7, 7]`.
- With `Inc(x) = x + 1` and `Apply(f) = f(10)`, `Apply((Inc)), Apply(Inc), Apply(((Inc))), (Inc)(1), map([1, 2], (Inc)), Apply(({ y * 2 })), Apply({ y * 2 })` gives `S[11, 11, 11, 2, L[2, 3], 20, 20]`.
- A capture has no algorithm identity ([ALG-02](#law-alg-02), [SUP-07](#law-sup-07)): with `Dec(x) = x - 1`, `G(z) = Apply((Inc, Dec))` / `G(0)` is `NotAnAlgorithm`, and at the root, where the capture's elements are value positions, formula lifting makes the root `Apply((Inc, Dec))` fail as `UnresolvedImplicitParams`.
- `K = y - ((~x))` / `K(1, 2)` is `1`, the same as `y - ~x`.
- With `F((x, y)) = x + y` and `A = (1, 2)`, `F(A), F((A)), F(((1, 2))), F({ A })` gives `S[3, 3, 3, 3]`.
- `Step(x) = (x) + ((1)), ((x)) < 3` / `Step(0).while` is `3`.
- `Box = { public G(x) = x * 10 ⏎ 0 }` / `(Box.G)(2), Box.G(2)` gives `S[20, 20]`; `Inc(x) = x + 1` / `(5.Inc)()` is `NotAnAlgorithm`.

<a id="law-syn-07"></a>

### SYN-07 — On one physical line only a comma separates slots; a newline separates slots only where a list is open across lines; `;` is not KatLang syntax

*C#-only by design.*

- In every expression list (root and body rows, groups, argument lists, list literals, definition bodies), `,` is the explicit slot separator.
- Whitespace never separates. Two complete expressions on one physical line without a comma are `UnseparatedSameLineItem`. A same-line `[` after a completed expression is no second expression but that expression's postfix selection (SEQ-02, SEQ-05): `A [1]` is one expression.
- A comma is also required between a spread slot and a following item on the same line, because `A* B` multiplies (SYN-11).
- A physical newline separates slots only in the contexts that stay open across lines: root output, a brace body, and an open `(`, `[` or argument list. An independent next-line expression or declaration ends a simple definition body or an open target list; continuation grammar crosses LF under SYN-08. A newline is never a separator inside a parameter-pattern list.
- A comma separates slots within its owning expression list. A trailing comma keeps the list open onto the next line, but a trailing comma before a closer is an error. A leading comma continues the owning expression list across LF, simple property, clause and deconstruction bodies included: `P = 1` newline `, 2` has two slots. Pattern lists and the open-target list keep their own separators. After the slot a comma introduced, ordinary grammar priority applies again: an independent next-line item ends a simple definition body.
- In an expression list, `;` is never a separator, joiner or continuation (`UnsupportedSemicolon`).
- An expression that continues (for example `1 -2`) is one slot, never two.

**Examples**

```katlang
F(x) = x
P = 1,
  2
Q = 3
4
P
Q, F(1 -2)
[5,
 6
 7]
```
⇒ `S[4, S[1, 2], 3, -1, L[5, 6, 7]]`

`P = 1,` continues across the newline, so `P` is the pair; `F(1 -2)` is the one argument `1 - 2`; inside the open `[`, a comma and a newline both separate.

- These are parse failures: `1 2`, `F(1 2)`, `2(3)`, `2 (3)`, `A[0](1)`, `x = 3 y = 4` and `1E3` (`UnseparatedSameLineItem`; `A[1]` and `A [1]` are selections); `1; 2` (`UnsupportedSemicolon`); `(3,)` (`UnexpectedToken`); `F(a` newline `b) = a + b` (`UnexpectedToken`, plus `UndeclaredIdentifier` from the front end: a pattern list has no newline separator).
- `P = 1` newline `2` / `P` gives rows `S[2, 1]`: the body ended at the newline. `2` newline `(3)` gives `S[2, 3]`.
- `F(a, b) = a - b` / `F(10` newline `3)` is `7`: a newline inside an open argument list.
- `P = 1` newline `, 2` / `P` gives `S[1, 2]`, as `P = 1, 2` does.

<a id="law-syn-08"></a>

### SYN-08 — Grammar role has priority across physical newlines

*C#-only by design.*

- The canonical newline rule: "Newlines separate complete expressions by default. An incomplete expression continues when valid syntax permits it, without consuming a new declaration. Otherwise, an independent expression or declaration begins a new construct. Syntax that cannot stand alone but can legally continue the preceding expression attaches backward. All decisions are syntactic, never based on evaluated values." No indentation, value, type, arity or resolution participates.
- A dot continues member chains. A comma continues only its expression-list grammar, simple definition, clause and deconstruction bodies included; independent next-line slots still end those bodies.
- Under [OP-01](#law-op-01), `10` newline `-2` starts a second row, while `10` newline `- 2` continues the first row as subtraction. `not`, Grace, and group, block and list openers keep independent expression roles; calls and selection stay same-line.
- Binary `+`, `-`, `*`, `/`, `div`, `mod`, `^`, the comparisons and `and`/`or`/`xor` continue according to grammar role, with the ordinary precedence and a single comparison chain. A collecting declaration on a star-led line remains a declaration.
- A line-final star is classified by attachment first (SYN-11): an attached `A*` completes the expression, a detached `A *` is incomplete multiplication, including before EOF, a later-line closer or a declaration. Missing operands are diagnosed; declarations and closers keep their owners (SYN-10).
- Comments, reported characters and blank lines are transparent to significant-token lookup but cannot reconstruct direct attachment.

**Qualifications**
- Design note: a complete line ends by default, and a continuing token announces itself on its own line; the previous line alone does not always settle whether an expression has ended.
- The canonical role table is [Lexical identity and physical lines](../design/language-rules/syntax.md#lexical-identity-and-physical-lines-q-65).

**Examples**

```katlang
10
+ 2
```
⇒ `12`

```katlang
10
-2
```
⇒ `S[10, -2]`

- `10` newline `- 2` gives `8`; `10` newline `* 2` gives `20`; `10 -2, 10- 2, 10 - 2, 10-2` gives `S[8, 8, 8, 8]`; `A` newline `.string` with `A = 2` is `'2'`.
- `Data = [10, 20]` / `Data` newline `[0]` gives `S[L[10, 20], L[0]]`: a later-line `[` begins a new list.
- `1 +` newline `Good = 41` / `Good` reports the dangling operator and preserves `Good`.
- `F(-2) = 1` / `F(n) = n` / `F(-2), F(5)` gives `S[1, 5]`.

<a id="law-syn-09"></a>

### SYN-09 — A call is written only as a same-line `(` or `{` after a callable name or argumentless dot edge; juxtaposition never calls and never multiplies

*C#-only by design.*

- A `(` or `{` on the same physical line directly after a callable target starts that target's argument list; whitespace between them is allowed. The callable targets are a name, a graced name, an argumentless dot edge (a member reference), and a redundantly grouped one of these (SYN-06).
- Nothing else is callable in syntax. After a number, a call result (a dot call with arguments included), an operator expression, a selection (`A[0](1)`), a list, a capture or a block, a same-line `(` or `{` is an unseparated item (SYN-07): never a call, never implicit multiplication.
- `F { e }` passes exactly one brace-algorithm argument: `F{e}` is `F({e})` (ALGHO).
- `A` (a property read) and `A()` (an explicit zero-argument call) are distinct forms (PROP-06).
- A written parameter list may be empty (Q-46). `F() = …` is a declaration head with no parameter, recognized where every clause head is (SYN-10): the name and `(` share a line, `)` and `=` share a line, and only whitespace, a newline or a comment may stand between the parentheses. What it declares is PAT-01's classification. The parentheses of a declaration do not choose the observation: `A` and `A()` remain the two distinct forms of the previous bullet, whichever way a definition that accepts zero arguments was written.

**Examples**

```katlang
F(x) = x * 2
Sub(a, b) = a - b
F (3), F{ 4 }, (F)(5), 10.Sub (4)
F {
  6 }
```
⇒ `S[6, 8, 10, 6, 12]`

- `Mk(1)()`, `F(1)(2)` and `(1 + 2)(3)` are `UnseparatedSameLineItem`: a call result is not callable in syntax. `2(3)` is the same error. `F(,) = 1` and `F(x,) = x` are `UnexpectedToken`: a separator with a missing item is not an empty list.
- `A = 3` / `A(), A` gives `S[3, 3]`, and so does `A() = 3` / `A(), A`.
- `Next() = tick()` / `Next, Next, Next()` gives `S[1, 1, 2]`: the two reads observe one tick and the call a fresh one (PROP-06). `Next() = tick()` / `Next(1)` is `ArityMismatch`.
- `F()` newline `= 1` is `UnexpectedToken`, a split head (SYN-10), and `F() == 1` is a comparison of a call, never a declaration.
- With `Mk(k) = k + 1` and `a = 1`, `a.Mk()` gives `2` and `a.Mk()()` is `UnseparatedSameLineItem`, like `Mk(1)()`: an argument-bearing dot result is not callable in syntax (DOT-09).
- `(Box.G)(2)` is a call on the argumentless edge `Box.G`, so it is the member call `Box.G(2)` (SYN-06, DOT-09).

<a id="law-syn-10"></a>

### SYN-10 — Declarations are line-anchored: each begins a line, its head never spans lines, and a head is never an operand

*C#-only by design.*

- A declaration begins a physical line, or is the first item directly after the `{` that opens a body.
- Heads are line-local. A simple property head or deconstruction head is written on one line. A clause head's name and `(` share a line, and its `)` and `=` share a line; only the pattern list inside the open parentheses may span lines. `public` shares its name's line. A newline, comment, blank line or indentation never assembles a head after the fact.
- Once a head is recognized, its body after `=` may begin on the next line.
- A head is never an operand: a line that ends incomplete never takes the next line's declaration head as its missing operand, slot, member or body. The head stays a declaration.

**Qualifications**
- The detached `A *` newline `B = 5` reports the dangling multiplication and preserves `B`; the attached `A*` newline `B = 5` is a completed spread row followed by the declaration (SYN-11).

**Examples**

```katlang
Add(a,
    b) = a + b
A =
  5
x, y = 1, 2
Add(A, x + y)
```
⇒ `8`

The pattern list spans lines inside the open head, and `A`'s body begins on the line after `=`.

- Split heads are `UnexpectedToken`. The stray token is the `=` in `A` newline `= 1`; `Foo` newline `(x) = x + 1`; `Foo(x)` newline `= x + 1`; and `x, y` newline `= 1, 2`. It is the `public` in `Lib = { public` newline `A = 1 }`, whose second line is a complete head.
- A declaration after content on the same line is `UnseparatedSameLineItem`: `1 P = 3` and `x = 3 y = 4`.
- A dangling line before a declaration is `UnexpectedToken` at the dangling token, and the declaration survives: `1 +` newline `Other = 2`, and `A =` newline `B = 1`.
- `A = 1 +` newline `B` newline `B = 2` / `A` gives `3`: the next line `B` is not a head (no `=` follows on that line), so it is the operand.

<a id="law-syn-11"></a>

### SYN-11 — Star roles are syntactic; a line-final star is classified by attachment

*C#-only by design.*

- The star has four roles. Prefix attached `*name` is the collect marker in binding positions, infix `*` is multiplication, directly attached postfix `expr*` is spread when explicit same-line syntax closes it or when it is the final significant token of its physical line, and a `*` directly attached to a declaration head's name or to its parameter list's `)`, before the `=`, is the declaration's output-spreading marker (`A* = x, y`, `A(x, y)* = x, y`). No spread VALUE semantics are introduced here (SUP; the marker's elaboration is SUP-08).
- A marked head stays line-local (SYN-10): `Name*` and `=` share a line, and a clause head's `)`, `*` and `=` share a line. `A*` newline `= 1` is a spread row and a stray `=`, a parse error, never a marked declaration. Declaration recognition sees the marked heads through the same lookahead, so a marked declaration is never taken as an operand: `X = 2 *` newline `A* = 3` reports the missing operand and keeps the declaration `A`.
- When `*` follows a completed expression and is the final significant token of its physical line (EOF, a later-line token, closer or declaration next; comments and blank lines change nothing), attachment decides: an attached `expr*` is the spread marker and completes the expression, while a detached `expr *` is multiplication and leaves it incomplete. The canonical newline rule (SYN-08) then applies unchanged.
- Attachment is exact source adjacency. A reported character between operand and star leaves it detached. Nothing about values, names, types or arity participates, and there is no evaluate-then-fall-back reading.
- With a same-line follower the classification is spacing-independent: a same-line operand multiplies (`A*B`, `A* B`, `A *B`, `A * B`, `A*[0]`), while an explicit same-line comma, closing delimiter, fluent dot or further spread layer permits spread: `F(A*)`, `[A*]`, `Data[Indexes*]`, `A*, B`, `A*.F`, `(A**)`. For a same-line-closed spread classification precedes attachment: `F(A *)` is `InvalidSpreadMarker`. Prefix collect and Grace keep their own attachment rules (SYN-12).
- A leading star with a right operand continues multiplication under SYN-08 unless it starts a collecting declaration. Before a same-line comma, closing delimiter, fluent dot or further star it is a detached spread marker (SYN-12).
- After a completed spread, syntax that cannot stand alone still attaches backward: `A*` newline `.F` is the fluent `F(A*)`, and `A*` newline `+ B` is `MisplacedSpread`.
- A root-final bare `Values*` is valid. A capture or brace creates one value and does not preserve root row cardinality: `X = (A*)` and `X = { A* }` are explicit closures.

**Examples**

```katlang
A = 3
B = 10
A*
B
```
⇒ `S[3, 10]`

```katlang
A = 3
B = 10
A *
B
```
⇒ `30`

- `A = 1, 2, 3` newline `A*` emits three rows. `A**` at EOF is two spread layers. `X = A*` newline `X` is the spread definition and the row `X`. `7*` at EOF spreads the scalar `7`; `7 *` at EOF is a missing operand.
- `A*` newline `B = 5` keeps the declaration, while `A *` newline `B = 5` reports the missing operand and preserves it.
- `A*` newline `-2` is two rows, and `A *` newline `-2` is `A * -2`. `A` newline `* B` multiplies.
- With `A = 3` and `B = 2`, `A*B, A* B, A *B, A * B` gives `S[6, 6, 6, 6]`.

<a id="law-syn-12"></a>

### SYN-12 — Markers and special prefix roles require attachment; binary operators retain ordinary spacing

*C#-only by design.*

- The markers are the collect marker `*name`, the spread marker `expr*`, the declaration's output-spreading marker `Name*` / `Name(…)*` (SYN-11, SUP-08), and Grace `~name`/`name~`.
- Attachment is exact source adjacency: each marker must touch the syntax it modifies, and any whitespace, comment or newline breaks attachment.
- A detached marker is a parse error (`InvalidCollectMarker`, `InvalidSpreadMarker`, `InvalidGraceMarker`, `DetachedOutputSpreadMarker`), never a reinterpretation as another operation.
- Attachment is checked after classification, except for a line-final star: a star with a same-line follower is classified without attachment, a line-final star by attachment (SYN-11).
- A collect marker attaches to exactly one binding name (`**x` is an error), and a declaration takes exactly one output-spreading marker (`A** = 1` is `RepeatedOutputSpreadMarker`). Grace attaches to a bare name occurrence only, so `(a)~`, `f(x)~` and `5~` are errors. The weights and eligibility of Grace belong to PAR-06 (see also DOT-06).
- Binary operators, `.` and the selection bracket `[` accept any same-line spacing.

**Qualifications**
- Changing the attachment of a line-final star can change whether an expression is complete (SYN-11, [The spread marker and attachment](../design/language-rules/syntax.md#the-spread-marker-syn-07b-and-the-marker-attachment-law)).

**Examples**

```katlang
Coll(*xs) = xs
K = a - ~b
A = (1, 2)
N = 3
Coll(A*), K(10, 3), N * 2, N*2
```
⇒ `S[L[1, 2], -7, 6, 6]`

`~b` moves `b` first, so `K(10, 3)` is `3 - 10`.

- These are parse failures: `Coll(A *)` (`InvalidSpreadMarker`); `F(* xs) = xs` and `F(**xs) = xs` (`InvalidCollectMarker`); `K = a - ~ b` and `K = (a)~ - b` (`InvalidGraceMarker`); `A * = 1` (`DetachedOutputSpreadMarker`).
- `K = a~ - b` / `K(10, 3)` gives `-7`.
- A line-final Grace marker after a call is rejected, never moved to the next row: `Q = {` / `b` / `F(1)~` / `a` / `}` / `F(z) = z` / `Q(10, 20)` is `InvalidGraceMarker` (the one-name eligibility rule).
- Comments neither manufacture nor destroy attachment: `A*# comment` at EOF is an attached line-final spread, while `A *# comment` leaves a multiplication without its operand.
- With `Sub(a, b) = a - b` and `A = 10`, `A . Sub(1), A .Sub(2), A. Sub(3)` gives `S[9, 8, 7]`; with `A = (10, 20)`, `A [1], A[0]` gives `S[20, 10]`.

<a id="law-syn-13"></a>

### SYN-13 — The grammar never consults meaning: no parse depends on arity, values, types, name resolution, or callee spelling, except MOD-07's `load(...)` open-target form check

*C#-only by design.*

- Every parse decision is made from tokens, physical lines and exact source adjacency. This covers slot separation, continuation, star classification, call formation, declaration recognition and redundant-group erasure. At line end `A*` completes a spread while `A *` leaves multiplication incomplete (SYN-11, SYN-12, OP-01).
- No parse decision looks at the arity of any callable, runtime values, inferred types, what a name resolves to, or a callee's spelling.
- A wrong-arity call still parses. Evaluation gives `ArityMismatch` for any callee, including a builtin or family ([CALL-04](#law-call-04)). For an accepted count with no matching clause see [PAT-07](#law-pat-07). The parser need not know whether a builtin's name denotes a user property or parameter, or how many items a spread argument will supply.

**Qualifications**
- The parser recognizes two special spellings syntactically. The `load(...)` directive (MOD-07): the open-target form check admits a written `load(...)` call as a surface open form, so `open Load('u')` is a parse-time `BadOpenForm` while `open load('u')` is left to load elaboration. That check decides only whether an open target is a valid form. And the contextual modifier `meta` (SYN-01), which modifies the next pattern item on the same line.
- The dot intrinsics `.string`, `.Invoke`, `.Arguments` and `.Algorithm` ([DOT-01](#law-dot-01)) and the reads of the root `MinDecimalPlaces` and `MaxDecimalPlaces` (RUN-06) are evaluator and engine decisions, not parse decisions.
- Declaration recognition is purely syntactic lookahead: `Name =`, `Name(…) =`, either with an output-spreading marker before the `=` (`Name* =`, `Name(…)* =`), a binding-pattern head, `open`, `public`.

**Examples**

```katlang
T = true, 10, 20
Twice(if) = if(if(1))
if(T*), true.if(10, 20), Twice({ x + 3 })
```
⇒ `S[10, 10, 7]`

The spread expands to three arguments at evaluation, and the parameter named `if` is an ordinary callable.

- These are evaluation errors, not parse failures: `if(true, 2)` is `ArityMismatch` (the builtin's arity is checked on the resolved identity, RES); `F(a, b) = a + b` / `F(1 -2)` is `ArityMismatch` (the text is one argument whatever `F` expects).
- A clause family reports a wrong count as `ArityMismatch`, never a parse error: `Fam(0) = 0` / `Fam(n) = n` / `Fam(1, 2)` (too many) and `Fam(0, y) = 0` / `Fam(n, y) = n` / `Fam(5)` (too few).

<a id="law-syn-14"></a>

### SYN-14 — Parser recovery for diagnostics and editor analysis

*C#-only by design.*

- SYN-01 through SYN-13 describe valid source. After a lexical or syntax error, the parser builds a recovery tree for diagnostics and editor analysis only. Filling gaps, repairing delimiters or separators and recovering clause heads cannot make malformed source valid. See [Delimiter recovery](../design/language-rules/syntax.md#delimiters-grouping-extent-and-unary-spans) and [Line rules and declaration heads](../design/language-rules/syntax.md#line-rules-and-declaration-heads-f7).
- At engine source entry points, initial front-end errors block evaluation ([RUN-04](#law-run-04)). [MOD-10](#law-mod-10) governs checks deferred to materialization.

**Qualifications**

- Recovery shapes, diagnostic counts and wording belong to tooling. Hosts using the low-level evaluator must check the parse for errors first ([RUN-04](#law-run-04)).

**Examples**

```katlang
A @= 1
A, tick()
```
⇒ `UnexpectedCharacter`

The recovery tree contains the declaration `A = 1`, but the program has no value and `tick` is never called. Likewise `X = { A = (1, 2]` newline `Later = 5 }` / `X.Later, tick()` is `UnexpectedToken`: the delimiter repair keeps `Later` inside `X` for the editor, and the program still has no value.

<a id="law-syn-15"></a>

### SYN-15 — A string has one spelling, raw single-quoted text; a double quote is the targeted front-end error `UnsupportedDoubleQuotedString`

*C#-only by design.*

- A string literal is raw single-quoted text, `'…'`: its text is exactly the code units between the quotes, on one physical line, with no escapes and nothing evaluated inside it. `'a\nb'` keeps its backslash, `'{x}'` is the text `{x}`, `'C:\temp'` is that path, and `'say "hi"'` holds two double quotes.
- A string cannot contain `'`, a line feed or a carriage return: a line feed ends it, and so does a lone carriage return. There is no prefix form, no verbatim form and no multiline string. An unclosed `'` gives `UnterminatedStringLiteral` at the line boundary. The next line lexes independently.
- Double-quoted strings and string interpolation are not KatLang syntax, and nothing replaces them: no escape, no doubled brace, no hole, no concatenation, no `format` or `print` builtin, no other quotation and no implicit conversion of a value to text (VAL-02).
- A `"` outside a comment or single-quoted string starts a rejected run (`UnsupportedDoubleQuotedString`). It ends at the next `"` or just before a carriage return or line feed, whichever comes first. If none occurs, it runs to the end of the source. The run leaves any carriage return or line feed intact. Nothing inside the run is interpreted, including a backslash, a brace or a `#`. See [Strings](../design/language-rules/syntax.md#strings) and [String text and rejected double quotes](../design/language-rules/editor-semantics.md#string-text-and-rejected-double-quotes-str-03-november-2026) for recovery.
- An unterminated single-quoted string or a rejected double-quoted run can never authorize an `open` or `load` fetch, even if the lexical error is omitted from the report. For other imports in the same source, see [RUN-04](#law-run-04).
- A program holding a double-quoted run has a front-end error under [RUN-04](#law-run-04). Later declarations are still parsed as written, and a clause head holding a rejected run is a recovered head, compared with no other clause (SYN-14).

**Qualifications**
- One line can contain several rejected runs. For example, `"a \"b\" c"` is the run `"a \"`, the code `b\` and the run `" c"`.
- The rejection is a recovery rule, not a supported spelling: the recovered text is never a string value, a pattern, an open target or a URL.

**Examples**

```katlang
'{x}', 'C:\new', 'say "hi"', 'a' == 'a', 'a # not a comment'
```
⇒ `S['{x}', 'C:\new', 'say "hi"', true, 'a # not a comment']`

- These are front-end failures, each `UnsupportedDoubleQuotedString`: `"abc"`; `x = 1` / `"Total: {x}"`; `A = "abc` newline `A, 5` (unclosed, with the next line parsed as written); `F("a") = 1` / `F('a')`.
- `A = 'abc` newline `A` is `UnterminatedStringLiteral`.
- `'it''s'` is two strings, `UnseparatedSameLineItem` (SYN-02): no literal holds an apostrophe.

## RUN — Runtime transparency, evaluation outcome, host policy, and seeded randomness

A **route** is one way the C# runtime evaluates a program. A **run** is one top-level evaluation with its own state (RUN-02), and its **observation** is what every route must agree on (RUN-01). A **resource limit** is host protection that can stop a run and never redefines it (RUN-03). A **demand point** is a place where written code may go unevaluated (RUN-08). Lean models almost none of this machinery: RUN-07, RUN-08 and RUN-09 restate what its evaluator fixes, and RUN-02 is partly modeled.

<a id="law-run-01"></a>

### RUN-01 — The meaning of a program is independent of the execution route

*C#-only by design.*

- Fix the program, module inputs and acquisition outcomes, host-operation configuration and behaviour, seed and limits. Subject to the exceptions below, every supported route must produce the same observation. This covers generic and optimized execution, synchronous and asynchronous execution (including suspension), plain and counted evaluation, and the engine and low-level evaluator. The synchronous generic evaluator is the oracle.
- The observation is the value, the emitted count, the error kind (RUN-07 (d)), the sequence of host-operation invocations (count, order and arguments), the sequence of random draws (RAND-01), and the number of times each property body is evaluated.
- **Sharing expression nodes.** Each occurrence of an immutable expression is evaluated in its own lexical context, as if the occurrences were separate copies. Sharing a node changes no value, demand, effect, evaluation count, charge or resource verdict.
- An expression node never identifies a binding or a cached value. Declarations and activations identify bindings (ALG-07, PROP-07). A call reference has its invocation plan’s identity (CR-3). Paths to one module member share its entry because they reach the same binding (MOD-09, PROP-08). See [Shared expressions](../design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee) for the implementation.
- **Loading capability.** A downloader and its policy make loading available ([Loading modules safely](../dotnet.md#loading-modules-safely), [Loading modules](../cli.md#loading-modules)).
  - With host operations, seed and limits held fixed, a program without a `load` directive elaborates to the same semantic structure and gives the same observation with or without a downloader, on supported entry points and subject to the exceptions below.
  - In a program that does load, module elaboration preserves every non-directive boundary (MOD-07). Actual imported declarations may change surrounding binding, signatures and results; that is the effect of loading source, not of merely configuring the capability.
  - The downloader and policy determine whether acquisition succeeds and what module source is supplied (MOD-11), and the configuration determines which entry points are supported (exception 4). No equivalence between different host-operation configurations or different downloaded source is asserted.
- The zero-argument property cache is not a route. It is language semantics (PROP-04 to PROP-09), and every route applies that one cache law. Even without host effects, reuse of a captured reference is observable through plan identity (CR-3, PROP-06).

**Permitted exceptions.** There are exactly four:

1. **Strategy use.** A count of how often an optimization ran may differ. The evaluation charges and peak depth for the same work must agree (RUN-03).
2. **Resource limits.** Deterministic limits give the same verdict at the same point. Available host stack is environmental and can stop one route first. Runs that succeed must still agree (RUN-03).
3. **Engine outcomes.** Only the engine automatically reads and checks the root’s source display settings after the whole output passes export (RUN-06). It reports the root’s own `MissingOutput` as `NoProgramOutput` only when the root has zero output rows. This outcome is neither success nor failure. A `MissingOutput` demanded by a row remains an `EvalFailure`. A later request for flat numbers has its own outcome (RUN-06). See [Running a program](../dotnet.md#running-a-program) and [root evaluation](../design/language-rules/evaluator-and-hosting.md#missing-root-inputs-follow-output-row-order-q-42-2026-11-28).
4. **Entry restrictions.** Synchronous source entry refuses a configured downloader before parsing. Synchronous evaluation refuses a tree carrying a deferred unit (MOD-10) or a configuration containing an asynchronous host operation (RUN-05), even if neither would be used. See [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) and [Async evaluation and host operations](../design/language-rules/evaluator-and-hosting.md#async-evaluation-and-host-operations).

**Qualifications**
- The C# routes also agree on diagnostic presentation. [Limits observe a run](../design/language-rules/evaluator-and-hosting.md#limits-observe-a-run-host-stack-headroom-is-not-semantic) covers that engineering contract and the execution strategies.
- Identical accounting includes work before an ordinary failure (Q-09b, Q-41). `range(1, 10).filter({ 10 / (x - 4) > 0 }).count` gives `DivisionByZero` at the fourth candidate, after the same charges on every strategy. A step limit reached first gives `EvaluationStepLimitExceeded` at the same point. Limits never select a strategy (RUN-03).
- The nearest look-alike is `A` versus `A()`. That is no route difference: `A()` is a different call shape with different semantics (PROP-06). Programs that differ only in spelling are other rules' laws: `(E)` and `E` (SYN-06), `x.F` and `F(x)` (DOT-03).
- Passive observation reads only published root properties. It charges nothing, makes no draw and observes no cancellation. A call reference or argument view at any depth withholds the value (CR-6, CR-12). `Part = [1 + 1, 3]` / `Part.count` publishes `L[2, 3]`. Replacing `3` by `1 / 0` fails before publication. See [Passive root-property observations](../design/language-rules/evaluator-and-hosting.md#passive-root-property-observations-iv-1iv-2-2026-10-21).
- A program without output is recognized from the root's own output rows (exception 3). `Rate = 7` is `NoProgramOutput`. `()` is a `Success` whose value is the empty sequence. `{}` is an `EvalFailure` with `MissingOutput`: the root has one output row, and it demands the empty body. `Settings = {` / `Rate = 7` / `}` / `Settings` is an `EvalFailure` with `MissingOutput` when that row demands `Settings` (VAL-05).
- Lean terms are trees, so the sharing clause has no Lean counterpart. The plain/counted route is FORMAL-05.

**Examples**

```katlang
A = tock()
Step(i, acc) = i + 1, acc + trace(i) + A
P(x) = trace(x) > 2
repeat(Step(0, 0), 3), count(filter(range(1, 5), P)), A, A()
```
⇒ `S[S[3, 6], 3, 1, 2]`, with host log `[trace(0), tock#1, trace(1), trace(2), trace(1), trace(2), trace(3), trace(4), trace(5), tock#2]` on every route.

Each occurrence of a shared argument bundle draws and traces on its own:

```katlang
G = randomInt(0, 1000) + trace(a)
H = G, G, G
H(1)
```
⇒ `S[700, 293, 63]`, with three `trace(1)` events, exactly like the written form `H(a) = G(a), G(a), G(a)`.

Load-free source keeps every written boundary, with or without a downloader: `X(a) = 100` / `A = { { public X = 1` / `5 } }` / `A.X, A` is `S[100, 5]`. The written inner block owns `X`, so `A.X` falls back to `X(a)`.

<a id="law-run-02"></a>

### RUN-02 — The run is the unit of evaluation state

- Each evaluation run starts from fresh run-scoped state:
  - an empty zero-argument property cache;
  - fresh activation and binding contexts;
  - a fresh budget;
  - a fresh random stream (RAND-01);
  - a `tick()` counter at zero (RUN-09).
- That state is shared by everything inside the run: nested calls, callbacks, loop frames, suspension and resumption, and the engine's `MinDecimalPlaces` and `MaxDecimalPlaces` reads. It never outlives the run.
- That includes the invocation plans call references denote. Run results and host-operation arguments refuse any value containing a reference or argument view (`TypeMismatch`). In C#, a reference used by another run or after its own run ended is `IllegalInEval`; serial Lean has no cross-run channel.
- Each run owns its evaluation state even when earlier, concurrent or nested runs share a parsed tree, limits or host configuration.
- For a fixed program, options with a fixed seed, source-acquisition outcomes and host-operation behaviour, every run that completes, with a value or with an ordinary failure, yields the identical observation.
- With source acquisition held fixed, the only nondeterminism is an unseeded random stream (RAND-02), host operations' own results, and whether the machine-dependent host-stack backstop stops a run. That outcome can differ between processes, threads, routes, builds, runtimes and JIT states, even between two runs in one process as its code tiers up, but never because of which limits are configured (RUN-03).
- For a resource refusal within this run see [RUN-03](#law-run-03).

**Qualifications**
- Within a run, sharing is intended. A root or module property that no call owns, such as `A` below, is one entry for the whole run, whoever reads it. For a property declared inside an algorithm, the nearest actual call in the declaring chain owns its entry, even for an exported property. An exported property has a separate run-scoped entry when no call owns the chain ([PROP-08](#law-prop-08)).
- A deconstruction’s shared source is an ordinary cached property (PROP-04, VAR-06). See [Zero-argument property cache](../design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache) for reuse of the binding calculation.
- Concurrent and later runs of one parsed program reuse loaded modules and successfully compiled branches. They share no evaluation state. A failed load or materialization can be retried (MOD-09, MOD-10). See [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) for the caches and charges.
- Unseeded runs are deliberately not reproducible (RAND-02).

**Examples**

```katlang
A = tock()
R = randomInt(0, 1000)
A, A, R, R, randomInt(0, 1000)
```
⇒ `S[1, 1, 699, 699, 292]`, with one `tock` event. Evaluating the same source again invokes the host again for `A` and restarts the seeded stream at `699`: no cache entry crosses runs.

<a id="law-run-03"></a>

### RUN-03 — Runtime protection is host policy: it may stop a run, never redefine it

- **A reached C# resource-limit failure is terminal for the run.** A host limit can prevent a result. It can never turn one successful value into another.
- Every observation entry checks the run's terminal state before further work. Nothing evaluates after the refusal. No later argument, callee body, iteration, output row, memo read, CALLABLE projection, random draw or host operation runs. Neither forwarding, an arity verdict, an earlier ordinary failure nor a consumer’s choice can absorb or replace it.
- A demanded cell keeps the refusal as its terminal completion, and the run retains the error. The cell never restarts (NEED-02, NEED-09).
- Neither a resource refusal nor an ordinary failure can serve as an argument value or clause mismatch or enter the success-only property cache ([VAL-10](#law-val-10), [PAT-07](#law-pat-07), [NEED-10](#law-need-10)). [RUN-07](#law-run-07) governs ordinary failure propagation.
- **No new eagerness.** A limit never causes a demand. Code left unevaluated under RUN-08 reaches no limit.
- **The limit law.** Fix the program, KatLang version, seed, host-operation behavior, module sources and entry point. A run that returns a value or an ordinary failure under a limit agrees with the run without that limit. Raising it can reveal the unlimited outcome. No limit can turn ordinary failure or divergence into success. Unlimited evaluation is a reference, even where defaults always apply. Lean supplies that reference only on its modeled fragment, which excludes seeded draws, host operations and full Decimal128 behavior (FORMAL-03, FORMAL-04).
- **Scope.** The [hosting rules](../design/language-rules/evaluator-and-hosting.md#resource-limits-are-terminal-for-the-run) define the resource-limit kinds. Structural admission can refuse the initial tree or a required deferred body before it runs (MOD-10). Display overflow after evaluation leaves an existing success and its value intact. [Configuring a run](../dotnet.md#configuring-a-run) gives the host settings.
- **Expanded supplies (C# only).** The effective `MaxCollectionItems` bounds the entire expanded supply, including written prefix and suffix slots. This covers call arguments, selectors, loop rows and list, capture and group accumulators. A purely written argument supply has no expansion to check. Detecting excess size switches formation to counting only, without a refusal or materialization charge at that point.
  - Apply the failure precedence of [NEED-05](#law-need-05) steps 2–3 in each construct's own formation order (including [LOOP-06](#law-loop-06)). Refuse before binding. Ordinary argument and selector slots stay suspended. Reached spreads retain their effects and their own charges.
  - The terminal size refusal for a call, selection or loop round is `CollectionSizeLimitExceeded`, even for an ignored collector. A list, capture or group whose size passes the limit reports the same kind at its own reservation. [Budgets and cancellation](../design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation) gives the accounting for transient supplies.
- **Host returns.** A size refusal ends the run before a consumer or cache sees the value (RUN-05). Only what the run constructs counts toward cumulative materialization (Q-40).
- **Structural work.** A comparison or hash can reach a limit or observe cancellation. Reference sharing can affect cost without changing completed values, hashes or demand order. Lean has no corresponding cost model.
  - A refused required comparison returns the retained resource error directly, never inequality, a repeated-name arity verdict or a clause non-match, and no later clause, demand or effect runs.
  - Inspecting a completed result for export observes cancellation without spending the run’s budget. [Budgets and cancellation](../design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation) covers comparisons and host-boundary checks.
- **Source admission.** Required source must be admitted before use. Fixed diagnostics in a branch precede selection (RUN-04, MOD-10). [Source loading and deferred modules](../design/language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) defines the host limits.
  - No module is fetched speculatively. An operation that needs a deferred unit, even for identity information, requires its compilation. The selected body must pass admission before it runs. An unused deferred unit incurs no such admission. Its written text is still checked with the program (MOD-10).
  - Source-size and acquisition refusals are distinct from evaluation resource limits. A required refusal stops the operation and its run. It cannot count as a non-match or lead to another successful value.
  - For initial and required deferred refusals see [RUN-04](#law-run-04) and [MOD-11](#law-mod-11).
- **Static-structure admission.** Static structure analysis, signature selection included (PAR-08), runs inside a deterministic per-operation resource envelope that a host may only lower. Machine or GC memory never changes it. Exhausting it is the front-end error `StaticStructureLimitExceeded`: a resource refusal, never an inference rule and never `SelfDependentInferredParameters`. It is distinct from an evaluation resource limit, and no partial completion is published ([Static structure queries](../design/language-rules/ownership-and-lookup.md#static-structure-queries-alias-unify-1-b3-octobernovember-2026)).
  - **Required checks.** A check that must precede selection ([MOD-10](#law-mod-10)) belongs to the operation that admits the text. That is the initial compilation, or the materialization that first makes the text available. The analysis behind the check can have limits of its own. Reaching one of them fails the whole operation with the same error, and nothing is published.
  - **No admission by exhaustion.** A limit can keep a program from being admitted. It can never admit one by leaving a required check undone. With all other inputs fixed, lowering the static-structure allowance cannot turn refusal into admission.
- **Further host-protection guarantees.**
  - A limit never crashes the process and never becomes a KatLang value.
  - **Limits never choose an execution strategy.** The program, requested optimizations and host capabilities determine how it runs. An explicit default has the same effect as leaving the limit unset.
  - Accounting is per run. Changing a limit that remains unreached leaves the value, effects, random draws, accounting, strategy and completion unchanged on the same host.
  - A fixed-width list reserves once before its items. A map reserves after input and metadata checks, before mapper execution. A view collector reserves its known slice on first demand. An expanding list and a filter process contributions once and reserve the exact count after successful formation. During transient expansion overflow only the count continues to grow. A formation failure wins, otherwise report the full requested size. A terminal refusal ends work. Children keep their own charges. See [Budgets and cancellation](../design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation).
  - Recursive list construction uses the ordinary recursion bound. Increasing the number of items in a `reduce` adds no nesting between steps. Recursion inside the reducer still counts. See [Eager `reduce`](../design/language-rules/sequences-lists-and-calls.md#eager-reduce).
  - **Loop nesting** (Q-39). Each round counts as work. Each unfinished loop counts once, even while waiting for another calculation. A loop counts until it has returned its value, so a completed loop still counts while it demands what remains of its final state (LOOP-01). A zero-round `repeat` never counts. Consecutive loops reuse the allowance. Running a loop takes no depth. A loop over the nesting limit fails with `EvaluationLoopNestingExceeded` before projecting, planning or invoking its step, with no step charge or step effect. A pending host exception, cancellation or retained failure takes priority, in that order (RUN-05). The synchronous host stack can run out first.
  - **Deterministic limits.** With the same inputs and configuration, all routes and strategies agree on the verdict and failure point for depth, loop nesting, steps, collection size, cumulative items, string length and cumulative string units (`StringSizeLimitExceeded` and `StringMaterializationLimitExceeded` for strings) unless the host stack intervenes first. The error kind belongs to the language. Thresholds belong to the host.
  - **Host-stack headroom is environmental.** `EvaluationStackExhausted` can pre-empt a deterministic limit or stop a run that completes on another route (RUN-01 exception 2). The firing depth is never promised. [Limits observe a run](../design/language-rules/evaluator-and-hosting.md#limits-observe-a-run-host-stack-headroom-is-not-semantic) explains the accounting and the effect of the host environment.
- **Host cancellation** throws the original `OperationCanceledException` with the supplied token. KatLang cannot observe it as a value, error or binding verdict. A cancelled computation never restarts. A later demand rethrows the same cancellation (NEED-02, NEED-09). An uncancelled token changes nothing. [Budgets and cancellation](../design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation) describes how the asynchronous evaluator propagates host exceptions.
- **Each token governs its own phase** (Q-41). The source token covers deferred compilation during evaluation (MOD-10). The evaluation token covers evaluation and completion. A host may use one token for both. The engine's run entries observe these boundaries ([Configuring a run](../dotnet.md#configuring-a-run)).
  - **Entry.** With a live source-processing token, a front-end error returns `ParseFailure` before the engine checks the evaluation token ([RUN-04](#law-run-04)). After a successful front end, a pre-cancelled evaluation token throws `OperationCanceledException` carrying that token before evaluation starts.
  - **Exit.** Once evaluation has started, cancellation observed at a completion check throws `OperationCanceledException` carrying the evaluation token before the engine can return a computed `Success`, `EvalFailure` or `NoProgramOutput`.
  - **Later projection.** A host’s request for flat numbers can fail independently of the completed run and observes its caller’s token (Q-40, RUN-06).

**Qualifications**
- These examples illustrate different amounts of stack headroom. For `A = A.string` / `A`, a run that reaches the depth limit gives `EvaluationDepthExceeded`, and a run whose host stack ends first gives `EvaluationStackExhausted`. For `F(x) = if(x < 40, F(x + 1), x)` / `F(0)`, a run with enough stack gives `40`, and a run whose host stack ends first gives `EvaluationStackExhausted`. Neither outcome is tied to a route.
- **Incomplete evaluation in Lean is no failure.** Lean has no resource limit. One attempt of its evaluator core runs at a fuel, a proof index that no program or host can observe. Lean represents incomplete evaluation separately from language errors. A completed evaluation produces a value or an ordinary error. Incompletion means that the current evaluation attempt established neither. Increasing fuel preserves every completed outcome and its final state. Incompletion at a finite fuel establishes no claim of divergence. Lean fuel has no corresponding KatLang error or C# resource limit.
- The per-collection limit also bounds the flat numeric projection a host requests from a successful result, and it can refuse only that request (Q-40, [RUN-06](#law-run-06)). A refused request is an answer to the host, like display overflow, and never an evaluation failure.
- Source-processing limits are not among the resource-limit kinds. Per-source and aggregate length, module count, import depth and module-elaboration stack protection stay host and source policy, under the source-admission law above.

**Examples**

- Loop nesting: `Descend(0) = 0` / `Descend(n) = Descend(n - 1).repeat(1)` / `Descend(4)` is `0` with four loops running at once, and under a host limit of three it is `EvaluationLoopNestingExceeded` where the fourth loop would start. `Advance(x) = x + 1` / `Advance(0).repeat(1000)` needs a limit of one: a thousand rounds of one loop are one running loop.
- With `MaxCollectionItems = 5`, `A = [1, 2, 3]` and `F(*xs) = 1`, the call `F(A*, A*, (1 / 0)*)` gives `DivisionByZero`. The first two spreads exceed the limit, but the third still runs. `F(A*, A*, trace(7)*)` performs one trace and is then refused with `CollectionSizeLimitExceeded`, and `F(A*, A*, trace(7))` is the same refusal with no trace, because an ordinary argument stays undemanded ([TransientSupplyBoundTests](../../dotnet/tests/KatLang.Tests/TransientSupplyBoundTests.cs)).
- With `F(x) = [x].map(F)`, both `F(1)` and `F(1).count` reach `EvaluationDepthExceeded` in the [bounded C# test](../../dotnet/tests/KatLang.Tests/CompleteCollectionTests.cs) (`MaxDepth = 12`), given enough host stack and no earlier refusal. Counting requires the map to finish ([COLL-04](#law-coll-04)).

The next examples use the default limits and enough stack to reach the deterministic verdict.

```katlang
range(1, 200000).count
```
⇒ `CollectionSizeLimitExceeded` on every route.

Only evaluation that occurs can reach a limit. In the traced variant discussed below, the first argument puts the draw before the recursion, as in [ResourceLimitTerminalityTests](../../dotnet/tests/KatLang.Tests/ResourceLimitTerminalityTests.cs). The call in that variant is `G({trace(randomInt(0, 1000)) + Deep(1000)}, trace(randomInt(0, 1000)))`.

```katlang
Deep(n) = if(n == 0, 0, 1 + Deep(n - 1))
G(x, y) = y
G({Deep(1000) + randomInt(0, 1000)}, randomInt(0, 1000))
```
⇒ `699`: `G` never demands `x`, so its computation never runs and reaches no limit, and `y` draws the stream's first word. With `G(x, y) = x + y` and a `trace` around each draw, `x` is demanded first, its limit ends the run after `[trace(699)]`, and `y` never runs. An ordinary failure in the same position stays undemanded too: `G(x, y) = y` / `G({1 / 0 + randomInt(0, 1000)}, randomInt(0, 1000))` is `699`.

Each token governs its own phase: with only the evaluation token cancelled, `A @= 1` / `A, tick()` is `ParseFailure` with `UnexpectedCharacter`, while `A = 1` / `A, tick()` throws `OperationCanceledException` carrying that token. Neither reaches `tick()`.

<a id="law-run-04"></a>

### RUN-04 — Initial front-end errors block evaluation. Deferred errors stop the run at materialization. Recovery gives malformed text no meaning

*C#-only by design.*

- At every engine source entry, an error in the original or imported source during initial processing stops the program before evaluation (Q-41). This covers lexing, parsing, loading and elaboration.
- When such an error exists:
  - there is no evaluation, no host-operation call, no random draw, no evaluation-budget charge and no evaluation-cancellation check (RUN-03, the entry and exit boundaries);
  - the outcome is a `ParseFailure`;
  - a front-end error inside a property or function that would never be demanded still rejects the whole program.
- **Deferred units.** A branch’s written syntax errors and fixed verdicts block entry even if it is never selected. So does a static-structure limit that the checks of its written text reach ([RUN-03](#law-run-03)). Other errors of that unit can stop the run only when the unit is required, before its body starts (`EvalFailure`, [MOD-10](#law-mod-10), MOD-11). Without a downloader every directive is unavailable up front.
- Within every unit that is elaborated, no front-end error is exempt because the declaration it concerns is never demanded or because of where it is written, open targets included (MOD-06).
- **Recovery gives no meaning.** A recovery from a lexical, syntax or elaboration error cannot produce a partial value or allow a source run to continue. The front end can still analyse the program for diagnostics ([SYN-14](#law-syn-14)).

**Qualifications**
- For failures during evaluation see [RUN-07](#law-run-07). [RUN-08](#law-run-08) identifies work that can stay undemanded.
- Evaluator admission can still reject the initial tree with `EvalFailure` before any row, host call or step, even for an undemanded declaration (VAL-05, PROP-02, RUN-07 (e)). It checks a deferred body only once required, before it runs, preserving earlier effects (MOD-10).
- **Module acquisition.** Acquisition belongs to front-end processing. If the root's initial lexing or parsing reports any error, neither execution nor analysis requests a module. This includes `ReservedLoadBinding` and errors omitted from a bounded list. Warnings alone permit loading. Errors found later during loading or elaboration do not change this decision. A module whose own text fails to parse is refused at its import site and none of its own directives is fetched ([MOD-11](#law-mod-11)).
- The front end still checks written directives. With a downloader, skipping an eager import adds no error of its own and leaves the document provisionally elaborated. The directive stays as written, imported names can remain unresolved, and the elaboration passes withhold their diagnostics. Imports confined to deferred branches do not by themselves make the document provisional ([MOD-10](#law-mod-10)).
- Missing modules, unavailable or refused, are a front-end error state. [MOD-11](#law-mod-11) also identifies the origin of module parse and elaboration errors.
- The low-level evaluator applies its own admission rules to a tree as supplied, including a recovery tree. A host using it directly must check the parse for errors first (Q-41, [Elaboration boundary](../design/language-rules/evaluator-and-hosting.md#elaboration-boundary), [Parsing, editor tooling and the evaluator layer](../dotnet.md#parsing-editor-tooling-and-the-evaluator-layer)).
- The front end rejects an unbound bare `load` under MOD-07, so it never reaches evaluation.
- A `ParseFailure` can carry several errors, in reporting order. Where this document names an error kind for a program refused before evaluation, that kind is among them, unless the bounded list omits it (Scope, item 1). Unless a rule says otherwise, which further errors appear, their order and their number are presentation. RUN-07's single error is the error of an evaluation.
- Recovery shapes, diagnostic multiplicity and wording are not part of this law (SYN-14).

**Examples**

```katlang
trace(1), randomInt(0, 10)
X = 1 2
```
⇒ `UnseparatedSameLineItem`, with an empty host log: `trace(1)` never runs.

The same holds for an error in code that would never run:

```katlang
F(x) = { x = 1
x }
trace(5), tock()
```
⇒ `ParameterPropertyCollision`, with an empty host log.

Recovery is never evaluated either ([SYN-14](#law-syn-14)).

<a id="law-run-05"></a>

### RUN-05 — Host operations are prelude members. Each call checks whole arguments in order before invoking the host once

*C#-only by design.*

- A configured host operation enters a program only as one ambient prelude property. Every language rule applies to it unchanged:
  - lookup, with the prelude outermost (RES-01, RES-06), so any nearer property or parameter with the same name shadows it completely;
  - arity (a wrong count is `ArityMismatch`);
  - use as a callback or loop step;
  - the zero-argument cache law: bare `op` is read once per run, while `op()` is fresh (PROP-04, PROP-06).
- After its arguments succeed and pass the host boundary, each executed call invokes the host exactly once. Suspending an asynchronous operation never invokes it again. Its arguments are the ordinary bound parameter values: callback-bound values, never same-named ambient values.
- The wrapper demands arguments in parameter order ([CALL-03](#law-call-03)). It reads each one whole, including every list position depth first. A failure, limit or cancellation during that read precedes the check of that argument. `trace([trace(1)].map{x + 1})` is `L[2]` after `[trace(1), trace(L[2])]`.
- The wrapper then checks that whole argument before demanding the next. A call reference or argument view at any depth gives `TypeMismatch`, skipping later demands and the host invocation.
- A successful host return is normalized and admitted before any consumer or cache sees it. Apply [RUN-03](#law-run-03) to an oversized collection or string anywhere in the value. Returning it adds nothing to cumulative materialization, while subsequent KatLang constructions count as usual (Q-40, RUN-03). [Budgets and cancellation](../design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation) defines admission and the work it charges.
- A host exception ends the run and reaches the host as the original exception. A simultaneous resource refusal cannot replace it. At a full loop-nesting limit a pending host exception or cancellation wins and no limit failure is retained behind it (RUN-03).
- Without a configured operation, the name follows ordinary lookup, including `open` (RES-04). If still unbound, it can become a parameter in an inferring body ([PAR-03](#law-par-03)) or give `UndeclaredIdentifier` under a closed list ([PAR-04](#law-par-04)). Configuring the operation captures a free occurrence of that name, even if the author intended an implicit parameter ([FORMAL-03](#law-formal-03)). Nearer bindings still win.

**Qualifications**
- A host operation names no binding for publication, so `op()` never establishes the entry (PROP-06): `tock(), tock` is `S[1, 2]`.
- `A = tock` is a transparent reference to the operation (FWD-03). A bare `A` is the operation's own cached read, and `A()` is the operation's fresh call: `A = tock` / `A, A()` is `S[1, 2]`, and `A = tock` / `A(), A` is `S[1, 2]`. `A = tock()` is a property with its own entry: `A = tock()` / `A(), A` is `S[1, 1]`.
- Outcome neutrality of an unused configuration is pinned only for names that do not occur in the source. The same capture-by-spelling effect applies to every C#-only prelude member (Math aliases, `random`), which is why FORMAL-03's conservative extension holds only for elaborated core programs.
- Even an unused asynchronous operation can change whether the available host stack suffices. That environmental exception permits a resource refusal, never a different successful answer (RUN-01 exception 2).
- Host-returned values are the host's responsibility. They are outside seeded reproducibility, and KatLang cannot bound what the host allocates before returning. The cumulative materialization budgets count what evaluation constructs, so they never charge a return (Q-40, RUN-03). With a per-collection limit of 3 and a cumulative item budget of 2, a host `Make` that returns `[1, 2, 3]` gives `Make(1).count` = `3`, while `[Make(1)*]` is `MaterializationLimitExceeded`, because the run builds the new three-item list; a four-item return is `CollectionSizeLimitExceeded` even when only its count is asked for. A returned argument keeps the one charge of its construction: with a host identity `Id`, `Id([1, 2, 3])` charges what `[1, 2, 3]` alone charges.
- RUN-01 exception 4 covers entry restrictions. See [Async evaluation and host operations](../design/language-rules/evaluator-and-hosting.md#async-evaluation-and-host-operations) for registration, dispatch, suspension and propagation of exceptions.

**Examples**

```katlang
tock, tock(), tock, map([1, 2, 3], trace)
```
⇒ `S[1, 2, 1, L[1, 2, 3]]`, with host log `[tock#1, tock#2, trace(1), trace(2), trace(3)]`.

A nearer binding shadows an operation completely:

```katlang
F(tock) = tock + 1
G = { tock = 5
tock * 2 }
F(10), G, tock
```
⇒ `S[11, 10, 1]`, with host log `[tock#1]`.

`trace()` and `trace(1, 2)` are `ArityMismatch`. Capture by spelling: `F = tock + 1` / `F(5)` is `ArityMismatch`, because `tock` is the prelude operation and `F` has no parameter, while `F = tocks + 1` / `F(5)` is `6`, because `tocks` is an implicit parameter. With the closed list `F() = tocks + 1`, the same unbound `tocks` gives `UndeclaredIdentifier`.

<a id="law-run-06"></a>

### RUN-06 — Rendering affects only presentation. Automatic display reads follow output export and can fail the run

*C#-only by design.*

- Rendering a finished result never changes semantic values, Decimal128 representations (VAL-11), `.string` text (OP-14), program output cardinality, errors, effects, random draws or any other previously determined program behavior. This covers the decimal-places settings below and the output formatters.
- **Decimal places.** A run has two independent presentation settings: `MinDecimalPlaces`, the fewest digits shown after the decimal point, and `MaxDecimalPlaces`, the most. Each is one integer from 0 through 99.
  - Each setting has two origins. The program root's own property of that name is the source setting. A value the host configures for the run is the host setting ([.NET](../dotnet.md#decimal-places-minimum-maximum-source-and-host), [CLI](../cli.md#decimal-places)).
  - Each setting composes independently. With one value present, use it. With both origins present, use the smaller value.
  - A setting absent at both origins stays absent. Neither setting supplies the other. An explicit `0` from either origin counts as a value.
- **Consistency.** An effective minimum above the effective maximum is an error. It is never repaired by clamping, swapping or dropping a value.
  - A host pair inconsistent with itself is refused by the host interface before the source is parsed or evaluated, never as a source diagnostic.
  - A source pair inconsistent with itself is `IllegalInEval`, whatever the host settings are: a host setting never excuses an invalid source configuration.
  - An effective pair inconsistent only across origins is `IllegalInEval`.
- **Source settings are evaluated.**
  - The engine assembles the output, reads it whole and refuses a call reference or argument view at any depth with `TypeMismatch` at the output (RUN-07(g)). Only then does it automatically read the root’s own `MinDecimalPlaces` and then `MaxDecimalPlaces`, wherever declared and whatever the host settings. It materializes each as it reads it. Each automatic read is an ordinary cached zero-supply VALUE read in the same run (RUN-02). A setting demanded by an output expression follows the ordinary rules at that demand.
  - A read can consume steps and random draws, perform host effects, observe cancellation or fail. Under [RUN-07](#law-run-07) a failed minimum read prevents the maximum read.
  - After both reads succeed the engine checks the settings in that order for escaping references and views at any depth (`TypeMismatch` at the offending setting). Only after both pass does it validate their numeric values, minimum first. A present value other than one integer from 0 through 99 gives `IllegalInEval`. A successfully read but invalid minimum cannot suppress the maximum read or mask its failure. The engine checks the source pair before composition and the effective pair afterwards.
  - The low-level evaluator skips these automatic reads and checks (RUN-01 exception 3).
- **Display.** Rendering is inert. The program cannot observe the displayed text. `.string` reads neither setting (OP-14). See [Decimal places](../design/language-rules/evaluator-and-hosting.md#decimal-places-minimum-and-maximum-source-and-host) for validation reports and display rules, and [Plain-text output formatting](../dotnet.md#plain-text-output-formatting) for formatters.
- The host settings are host configuration: never evaluated, never injected as source, no binding, no step, no draw, no effect.
- **Flat numbers are a separate request.** A successful run returns its structured value. A later request for its numbers can fail independently with `CollectionSizeLimitExceeded` at the first excess item. It returns no partial list.
  - The request evaluates nothing, repeats no effect and draws nothing. Only the request’s own cancellation applies. A refusal leaves the success, its value, output rows and renderings intact (Q-40, RUN-03). See [The host-atom projection is a request](../design/language-rules/evaluator-and-hosting.md#the-host-atom-projection-is-a-request-q-40-2026-11-30).

**Qualifications**
- `MinDecimalPlaces` and `MaxDecimalPlaces` are otherwise ordinary identifiers: reading one undeclared makes an implicit parameter. The engine's read of them is one of three spelling-selected behaviours (RES-06). No other spelling is a setting: a root `DisplayDecimals` is an ordinary property with no display effect.
- Only the engine reads them automatically. `MaxDecimalPlaces = 1 / 0` / `5` is `DivisionByZero` on the engine, while the low-level evaluator returns 5. Likewise `MaxDecimalPlaces = 100` / `5`, `MinDecimalPlaces = 'a'` / `5` and `MinDecimalPlaces = 3` / `MaxDecimalPlaces = 1` / `5` are `IllegalInEval` on the engine only.
- An output failure always precedes the automatic settings reads. A setting failure leaves the output’s earlier effects intact.
- Cache: each read reuses an entry established by an earlier read or by an owning successful zero-supply call such as `MaxDecimalPlaces()` (PROP-06). Explicit calls stay fresh and never replace an established entry.
- Scope: only the root's own declaration is a setting. Nested, opened, inline-opened, member, module, module-root and parameter declarations are ordinary bindings. A root declaration that is an alias reads its target (FWD-03). A declaration that cannot accept zero supplied arguments fails the run with its ordinary rejection: `MaxDecimalPlaces(x) = x` / `5` is `ArityMismatch`.
- `L = range(1, 60000)` / `[L, L]` succeeds as one output row holding a two-entry list. Asking for its 120,000 numbers under the default limit gives `CollectionSizeLimitExceeded`. An invalid setting fails the run itself, and display overflow refuses only the rendering. See [The structured value and its flat numbers](../dotnet.md#the-structured-value-and-its-flat-numbers).

**Examples**

```katlang
MaxDecimalPlaces = 2
X = 1.555
X, X * 2 == 3.11
```
⇒ `S[1.555, true]`. The engine displays `1.56` and `true`: the comparison uses the unrounded value.

```katlang
MaxDecimalPlaces = trace(1)
A = trace(10)
A / 3, A
```
⇒ `S[3.333333333333333333333333333333333, 10]`, with host log `[trace(10), trace(1)]`, and the engine displays `3.3` and `10`. The output rows run first, and `MaxDecimalPlaces` is read afterwards. The low-level evaluator logs only `trace(10)`.

- `MaxDecimalPlaces = tick()` / `MinDecimalPlaces = tick()` / `tick()` displays `1.00`: the output takes the first tick, the minimum is read next (2) and the maximum last (3), whatever the declaration order.
- `MaxDecimalPlaces = 7` / `1 / 3` gives an effective maximum of 7 without a host setting, 5 with a host maximum of 5 and 7 with a host maximum of 10.
- `MinDecimalPlaces = 4` / `5` run with a host maximum of 2 is `IllegalInEval`: the minimum is the program's and the maximum the host's.

<a id="law-run-07"></a>

### RUN-07 — The first failure in evaluation order ends the run without partial output (timing and error kinds)

- **(a) One value or one error.** [VAL-10](#law-val-10) distinguishes an expression's value from its failure and rules out recovery.
- **(b) Propagation.** An ordinary failure belongs to the computation that raises it. The first failure actually raised in evaluation order propagates through every enclosing evaluation and becomes the run's single error. First demand determines when a supplied computation starts (NEED-03). Ordinary data finishes in written order (SEQ-02). Each construct fixes its own order (OP-03, BOOL-04, CMP-02, PAT-10). No later work starts, including later operands, selectors, supply slots, callback invocations, loop iterations or output rows (SEQ-05, SUP-01, CALL-02, HO-02, COLL-04, LOOP-03, VAL-07). The run discards completed output rows. It cannot undo earlier host effects.
- **(c) No place defers a failure.** A computation can stay undemanded only where [RUN-08](#law-run-08) permits. Once it fails, (b) applies immediately. For resource-limit refusals see [RUN-03](#law-run-03).
  - [SUP-02](#law-sup-02) governs failure during spread formation, including the distinction between the operand's own missing output and a nested one. A demanded `reduce` initializer has the specific zero-argument rejection report in [CALL-05](#law-call-05). Context frames wrap an error without changing its kind.
  - Lookups that fail inside resolution (an argument with no algorithm channel, a receiver that is not a structural provider, the implicit-parameter promotion test) are resolution decisions, not failures of evaluated source.
- **(d) The error's category is part of meaning.** The observable category is FORMAL-06's granularity: the innermost error, with the arity family collapsed for Lean parity. Changing a category is a Lean and C# change. Wording, span and context frames are presentation for Lean parity. FORMAL-06 stays category-only, with selected shared structured fields compared separately. See [RUN-01](#law-run-01) for C# route agreement.
- **(e) Static versus dynamic errors.** Static errors apply regardless of demand, subject to [RUN-04](#law-run-04)'s schedule for load-bearing clauses ([MOD-10](#law-mod-10), [MOD-11](#law-mod-11)). The static errors are the following.
  - the RUN-04 front-end families, reported as `ParseFailure`: `DuplicateProperty` (PROP-01), `DuplicateBranchPattern`, `BranchArityMismatch` and `BranchOutputArityMismatch` (PAT-02, PAT-03), `ExplicitParametersRequireOutput` for written and inferred parameters (VAL-05), `ParameterPropertyCollision` (RES-05), `UnresolvedOpenTarget`, `OpenTargetIsParameter` and `IllegalInOpen` (MOD-03, MOD-04), `AmbiguousOpen` for a written name occurrence (RES-03), `UndeclaredIdentifier` (PAR-04) and `LocalOnlyProperty` for a provably impossible read (RES-08); and every other front-end error (RUN-04), among them `UnforwardableParameter` and `UnforwardableCallable` (FWD-02), `UnliftableClauseFamily` (PAR-07), `InvalidCollectingBinding` (VAR-02), `SingletonSequencePattern` (PAT-06), `SelfDependentInferredParameters` (PAR-08), `UnboundLoadReference` and `ReservedLoadBinding` (MOD-07) and `StaticStructureLimitExceeded` (RUN-03);
  - the evaluator's pre-evaluation gate, reported as `EvalFailure` before any row: `ExplicitParametersRequireOutput` and branch-arity violations of host-built trees, and, as `IllegalInEval`, a singleton sequence pattern, more than one collecting capture per pattern level, a repeated name that includes a collector, a collecting binder directly among a clause family's call arguments (PAT-04), a misplaced `meta` parameter, an alias target that is neither a static path nor a runtime row, and an alias cycle. Only C# can also refuse a `meta` clause-family binder here (`IllegalInEval`). The gate never judges a deferred unit that no call has selected (MOD-10), while an attached complete host-built parent scope is validated before evaluation;
  - admission of a submitted tree, including declaration conflicts and duplicate names, before the gate’s walk ([FORMAL-08](#law-formal-08)). No row can fail earlier than admission. Over the host-built `Mid = { D = 1 ⏎ D = 2 ⏎ 0 }`, the rows `(1 / 0), Mid.D` give `DuplicateProperty` before the division can raise `DivisionByZero`. A deferred body is checked when it joins a run, before it executes (MOD-10, MOD-11);
  - the root's `UnresolvedImplicitParams` report where no output row requires a root input, made before any row: a host-built root that requires a supplied argument, and an elaborated root whose missing input no output row requires (PAR-03).
- Under [MOD-10](#law-mod-10), fixed impossible reads in a deferred unit are reported before selection. A check that must wait is made at materialization, before the body runs.
- Every other evaluation-error kind is dynamic and is raised only when reached. `LocalOnlyProperty` can also arise dynamically, when a read of a runtime receiver or a read in a host-built tree fails its access check ([RES-08](#law-res-08)). `AmbiguousOpen` is also raised at run time for a lookup the front end cannot decide (a MAY-selected dot fallback, a host-built tree). A root's missing inferred input that some output row requires is dynamic too: `UnresolvedImplicitParams` is raised on entry to the first such row, after the earlier rows ran (PAR-03, Q-42).
- **(f) The evaluation-error taxonomy.** An evaluation error names the first semantic contract the executed operation cannot satisfy, in that operation's ordinary evaluation order, never the helper that noticed the failure. The same demand under the same contract has the same report across routes. For written calls, dot calls, aliases and forwarded parameters, preserve the distinctions in [CALL-05](#law-call-05) and [CALL-06](#law-call-06).
  - An invoking position reports `NotAnAlgorithm` when projection succeeds without a CALLABLE identity. A failed projection propagates its own error. [NEED-06](#law-need-06) lists the invoking positions and specifies when they project. Loop setup still checks the capture and determines the initial supply (LOOP-01, LOOP-05).
  - A present VALUE of the wrong kind is `TypeMismatch`: every non-number operand of unary `-`, a Math argument, a selector, a `range` bound, a `repeat`, `take` or `skip` count that is not a number, a non-numeric element of `sum`, `avg`, `min`, `max`, `order` or `orderDesc`, every Boolean position, and an ordinary parameter's structural pattern given the other kind (PAT-06).
  - Supply or output cardinality is `ArityMismatch`: a call or builtin given the wrong number of arguments, an ordinary parameter's right-kind structural pattern of the wrong length, a `while` step that emits no slot, or a zero-parameter callable given an item. A bare VALUE demand follows [CALL-05](#law-call-05), including through an alias. An ordinary named algorithm requiring arguments gives `ArityMismatch`, and a written block with its own unsupplied inferred inputs gives `UnresolvedImplicitParams` except for CALL-05's `reduce` initializer rejection. For a source family distinguish that demand from the wrong-count call `Fam()`. A `map` transform or `reduce` step returning `()` or several rows is no cardinality failure (HO-03).
  - A selection naming no position is `BadIndex`, `first` and `last` of an empty collection included.
  - A zero divisor is `DivisionByZero`.
  - The numeric results of [OP-07](#law-op-07) are successful evaluations. Other domain failures of valid-kind values give `IllegalInEval`, including a non-whole count or bound, a negative `repeat` count, an invalid random interval (RAND-03), `0 ^ -1` and an empty `min`, `max` or `avg`.
  - Refused forms include a bare VALUE demand of `tick` ([RUN-09](#law-run-09)) and the bare `R.Invoke` intrinsic ([CR-5](#law-cr-5)). Both give `IllegalInEval` without executing the operation.
  - A failed member accessibility check gives `LocalOnlyProperty` (RES-08). A captured parameter with no available lexical activation gives `UnknownName` ([PROP-08](#law-prop-08)). An undeclared name in a closed source body is the front end's `UndeclaredIdentifier` (PAR-04).
  - For a family apply [PAT-07](#law-pat-07) to incompatibility (including structural kind or length) and to failed demands or projections. Exhaustion gives `NoMatchingBranch` ([PAT-02](#law-pat-02)).
  - Demanding an output-less algorithm as a value gives `MissingOutput` (VAL-05). A spread operand's own missing output gives `SpreadMissingOutput` ([SUP-02](#law-sup-02)).
  - A cyclic active dependency is `DemandCycle` (NEED-09). Fresh recursion is not a cycle and obeys ordinary limits.
  - NEED-04's repeated-name categories are that binder rule's own.
- **(g) Run output.** Each reached ordinary row completes before the next row begins (VAL-07). There is no later evaluation of list items during export. Check the combined output for escaping call references or views (`TypeMismatch`, CR-6, CR-12), then read both automatic settings before checking either for export (RUN-06). Host wrappers check each complete argument before demanding the next (RUN-05). `L = [tick()]` / `L, tick()` yields `S[L[1], 2]`. With `[1 / 0]` / `x + 1` the first row raises `DivisionByZero` before the second row's input gate. In reverse order `UnresolvedImplicitParams` comes first. This leaves Q-42 unchanged.

**Qualifications**
- For direct calls follow [NEED-05](#law-need-05), with written-order inspection under [PAT-10](#law-pat-10).
- Host exceptions and host cancellation are not KatLang errors. They propagate to the host (RUN-05, RUN-03).
- The host-stack backstop can change which resource-limit error fires or whether one fires at all (RUN-01 exception 2).
- A need cell retains its completed failure (NEED-02). A failed property evaluation publishes nothing and leaves other bindings' entries intact (NEED-10, PROP-09). No later source read can observe this state because the failure ends the run.
- The category rule does not settle every assignment by itself. With `A = x + 1`, the bare root row `A` gives `ArityMismatch` on a zero-argument demand (CALL-05), while the root formula `A + 0` gives `UnresolvedImplicitParams` for the missing root input (PAR-03, Q-42).

**Examples**

```katlang
A = trace(1) / 0
Ok = trace(2)
if(false, A, Ok), trace(3), 1 / 0, trace(4)
```
⇒ `DivisionByZero`, with host log `[trace(2), trace(3)]`: the undemanded failure is harmless, the demanded one is not, the completed rows are discarded and the last row never runs.

Later work never starts: `map([1, 2, 3], {trace(x) / (x - 2)})` is `DivisionByZero` with host log `[trace(1), trace(2)]`, and `S(x) = x + 1 + 0 * (1 / (2 - trace(x)))` / `repeat(S(0), 5), trace(9)` is `DivisionByZero` with host log `[trace(0), trace(1.0), trace(2.0)]`.

Demand order decides the failure: `F(a, b) = a` / `F(1 / trace(0), trace(2))` is `DivisionByZero` with host log `[trace(0)]`, and `count(1 / trace(0), trace(2))` is `ArityMismatch` with an empty host log. A pattern list stops at its first conflict in the same way ([PAT-10](#law-pat-10)).

A completed outcome is final: `Twice(x) = x + trace(x)` / `Twice(trace(1) / 0)` is `DivisionByZero` with one `trace(1)`.

Static checks precede every row: `trace(1)` / `F = { a, b = x, 1 }` / `trace(2)` is `ExplicitParametersRequireOutput` with an empty host log, although `F` is never demanded. A root's missing input does not: `trace(1), x + 1` is `UnresolvedImplicitParams` after `trace(1)`, when evaluation reaches the row that requires `x` (PAR-03), and `trace(1), {z}` reaches the same error after `trace(1)` too, at the block's value demand.

The taxonomy, one witness each: `map([1, 2], 1 / 0)` is `NotAnAlgorithm`, with the division never evaluated; `[1, 2]['x']` is `TypeMismatch`; `Add(x, y) = x + y` / `Add((1, 2))` is `ArityMismatch`; `first(())` is `BadIndex`; `5 mod (1 - 1)` is `DivisionByZero`; `0 ^ -1` is `IllegalInEval`; `F(0) = 1` / `F(2)` is `NoMatchingBranch`; `X = { Y = 1 }` / `X` is `MissingOutput`; `A = B.Algorithm` / `B = A` / `A` is `DemandCycle`.

<a id="law-run-08"></a>

### RUN-08 — Evaluation is strict except at a closed set of demand points, and "exactly once" has enumerated exceptions

- A demanded expression evaluates its subexpressions eagerly, in the orders fixed by OP-03, BOOL-04, CMP-02, SEQ-05 and the consuming construct, except at the demand points below. A supplied call argument is not such a subexpression: it is a computation of the caller that runs only when demanded (CALL-02).
- Written code may go unevaluated only at these points, and nowhere else:
  - a supplied argument computation of any call (a user callee, a clause family, a builtin, a Math function, random function or host operation, a dot-call receiver), until its VALUE is first demanded; one never demanded is never evaluated ([NEED-01](#law-need-01), [NEED-03](#law-need-03), [PAR-01](#law-par-01), [CALL-03](#law-call-03)). Binding it to a plain parameter, transporting or forwarding it, collecting it, re-supplying it under [NEED-07](#law-need-07) or [CR-11](#law-cr-11), capturing it as a `meta` parameter's call reference and projecting its callable identity do not demand that argument's VALUE. A runtime projection (a reference's `.Algorithm` link, or navigation through a parameter whose cell is a runtime projection) may demand the VALUE of other cells on its callee route, never the projected cell's own (NEED-01, NEED-06, NEED-07, NEED-08);
  - a property body, until it is demanded; a cache hit re-runs nothing (PROP-02, PROP-04);
  - a deconstruction right-hand side, until one of its targets is demanded (VAR-06). An ordinary list or sequence then completes before the count check and allocation ([VAR-05](#law-var-05)).
  - the unselected branch of builtin `if` (BOOL-05);
  - the right operand of an `and` whose left operand is `false`, and of an `or` whose left operand is `true` (BOOL-04);
  - the original argument cells behind a view, except as requested (CR-10). Each fixed target requests only its own VALUE. A collecting target can wait as a whole (VAR-05).
  - builtin slots after an earlier failure in that builtin's required order of demands and validations (CALL-03, COLL-02);
  - invoking slots receive callable identity without an ordinary value demand. Empty inputs to `map`, `filter` and `reduce` require no callback. A loop step runs once per iteration (HO-02, HO-04, LOOP-05, LOOP-06, LOOP-08).
  - the step of a zero-count `repeat` (LOOP-05);
  - the earlier transition rows of a condition-first `while` round whose discovered flag is false (LOOP-06). Discovery still reads rows right to left to find the last effective item, so trailing empty rows and dependencies needed by the flag may run;
  - the ordinary selectors of a postfix selection after its first failure: once the receiver is in hand, each ordinary selector is a supplied computation demanded only when the selection reaches it, left to right, so the selection stops at its first failure (SEQ-05);
  - unselected clause bodies (PAT-02), and supplied cells that neither the attempted patterns nor the selected body demand (NEED-04);
  - deferred module branches, whose modules are fetched and elaborated only when the unit is required (MOD-10);
  - `open` providers, which opening neither activates nor evaluates (MOD-04);
  - an intermediate container's output during structural dot navigation (DOT-02). A runtime projection on the path may still demand another cell, such as the receiver of an `.Algorithm` link (NEED-06, CR-16);
  - the receiver of the `.string` intrinsic (and, on the same template, of the call-reference intrinsics `Invoke` and `Arguments`, whose argument-list check precedes the receiver demand), which is demanded only once its written argument list, if any, has formed a supply of zero items. An admitted supply of one or more items is rejected with `ArityMismatch` before the receiver or any non-spread argument is demanded ([DOT-08](#law-dot-08), [NEED-05](#law-need-05)). The call-reference intrinsics refuse their argument form before demanding the receiver too: bare `R.Invoke` is `IllegalInEval`, `R.Invoke(args)` forms its list like `.string` and rejects an admitted nonempty supply with `ArityMismatch`, and any argument list on `R.Arguments`, `R.Arguments()` included, is `IllegalInEval` with nothing formed.
- For ordinary failures see [RUN-07](#law-run-07), for resource refusals [RUN-03](#law-run-03) and for cell retention [NEED-02](#law-need-02).
- Everything else is strict:
  - both operands of every binary arithmetic operator and of `xor`, the operand of unary minus, and the left operand of `and` and `or` (OP-03, BOOL-04);
  - every comparison operand, eagerly past a `false` link (CMP-02);
  - capture, list and reached output slots in written order, including explicit spreads (SUP-01, SUP-06, VAL-07, SEQ-02),
  - ordinary explicit spreads in calls and selector lists, including `.string`'s written arguments ([DOT-08](#law-dot-08), [SEQ-05](#law-seq-05)), at formation under [SUP-02](#law-sup-02) and [NEED-05](#law-need-05).
  - literal and structural patterns demand their argument when visited (PAT-07). An ordinary list must finish first. A list pattern then checks kind and length before inspecting fields ([NEED-04](#law-need-04)). Occurrences of a repeated name are inspected as NEED-04 states (PAT-09).
  - a collector's VALUE, which demands every collected computation, left to right (VAR-03, NEED-07);
  - ordinary collection stages finish before downstream use (COLL-04). A fold completes its input and evaluates `initial` once, even on empty input ([HO-02](#law-ho-02)).
  - the whole-value reads: equality, `contains`, `distinct`, a repeated name's counted VALUE comparison and `atoms` (CMP-03, COLL-07, COLL-10, NEED-04), the run's output, the engine's named top-level reads, and a host-operation argument (RUN-07, RUN-05).
- No optimizer, route or future builtin may add a deferral point or evaluate a computation that was not demanded: either would be a language change, not an optimization (RUN-01, NEED-03).
- Reads of a property within one owning invocation reuse its published value. When no actual call owns the declaring chain, an eligible exported binding has a separate run-scoped entry ([PROP-08](#law-prop-08)). The same body can therefore run for both entries.
- A re-entrant read can evaluate the same property again while the owner runs (PROP-09). Separate invocations can also run the same body repeatedly within a run, including through
  - an explicit call: `A()`, `f()` on a parameter, `R.Invoke()`, which executes the captured call afresh over the same memoized argument cells, and `R.Algorithm(args)`, a fresh ordinary call of the captured callee with exactly `args`. Each of these is fresh (PROP-06, NEED-06). The one call that is not is a zero-supply call through a runtime alias whose target has no callable identity: it answers with the alias's binding-cell VALUE and never reruns the row (FWD-04);
  - one mapper, predicate or reducer invocation per item reached, in input order until the first failure (HO-02), and one loop-step invocation per iteration.
- Repeated parameter reads follow [PAR-01](#law-par-01) and [NEED-02](#law-need-02). Reusing an ordinary value runs none of its construction again.
- A failed property and a failed deconstruction right-hand side are never cached (PROP-09, VAR-06). Under [RUN-07](#law-run-07) neither is read again in that run.

**Qualifications**
- Invoking a callable is not a value demand: an invoking slot receives the algorithm and calls it per position, candidate, step or iteration. Whether a bare name in a VALUE slot is read through the cache is PROP-05's rule.
- In `if(true, Risky*)`, [SUP-02](#law-sup-02) requires `Risky` before the condition is demanded.
- PROP-02 names some of these points. This rule is the complete list and supersedes it.
- Static validation is not evaluation: static errors in undemanded code still reject the program ([RUN-04](#law-run-04), [NEED-05](#law-need-05), [RUN-07](#law-run-07) (e)).
- Apply [NEED-03](#law-need-03) to first demands after the formation step of [NEED-05](#law-need-05). For ordinary spreads and cell transfers see [SUP-02](#law-sup-02).

**Examples**

```katlang
Bad = trace(1) / 0
Unused = trace(2)
F(x, y) = x
S(x) = trace(x)
F(3, trace(4)), if(true, 5, trace(6)), repeat(S(7), 0)
```
⇒ `S[3, 5, 7]`, with an empty host log. `Bad` and `Unused` never run, nor do the unread argument, the unselected branch and the zero-count step.

The later demand points, each pinned on its own: `false and tick() == 1, true or tick() == 1, tick()` is `S[false, true, 1]` (BOOL-04); `[trace(1), trace(2)].first` is `1` after `[trace(1), trace(2)]`, and `[1, 2, 3].map{trace(x)}.last` is `3` after `[trace(1), trace(2), trace(3)]` (SEQ-02, COLL-04); `Pick(item, acc) = item` / `reduce([1, 2], Pick, 1 / 0)` is `DivisionByZero`, and so is `reduce([1], 42, 1 / 0)`: `initial` is demanded before the first reducer call, which would give `NotAnAlgorithm` for `42` (HO-02).

```katlang
Bad = trace(1) / 0
I(f) = 0
A = trace(2)
I(Bad), I(Bad), A, A, A()
```
⇒ `S[0, 0, 2, 2, 2]`, with host log `[trace(2), trace(2)]`. Neither call demands `Bad`, and the successful `A` runs once for both bare reads and once more for `A()`.

Further points, each with the host log shown:
- `Bad = trace(1) / 0` / `F(v) = v` / `F(Bad)` is `DivisionByZero` with `[trace(1)]`: reading `v` demands the slot once.
- `p, q = trace(1), trace(2)` / `p` is `1` with `[trace(1), trace(2)]`. Demanding a target evaluates the whole sequence ([VAR-05](#law-var-05)).
- `a, b = [trace(1), 1 / 0]` / `a` logs exactly one `trace(1)`, then raises `DivisionByZero` during list construction. No value is returned.
- `p, q = trace(1) / 0, 2` / `q` is `DivisionByZero` with `[trace(1)]`.
- `F(x, y) = y, x` / `F(trace(randomInt(0, 1000)), randomInt(0, 1000))` is `S[699, 292]` with `[trace(292)]`: `y` is demanded first and draws first.
- `open M` / `M = { public A = trace(1)` / `public B = 2 }` / `B` is `2` with an empty log.
- `3 < 2 < trace(1), 3 < trace(2)` is `S[false, false]` with both traces.
- `(trace(1)).string(2)` is `ArityMismatch` with an empty log.
- `Ign(x) = 0` / `G(z) = Ign(Undeclared)` / `G(1)` is `UndeclaredIdentifier`, `F(q) = q` / `A(p) = F` / `5` is `UnforwardableParameter`, and `Ign(x) = 0` / `Ign({ X = 1` / `X = 2` / `3 })` is `DuplicateProperty`, all before anything runs.

<a id="law-run-09"></a>

### RUN-09 — `tick()` counts actual executions: one counter per run, advanced only when the primitive executes

- `tick` is an ordinary zero-arity prelude builtin. A nearer binding named `tick` shadows it completely (RES-06). It adds no syntax, value kind or cache of its own.
- Each run owns one counter that starts at zero (RUN-02). Every actual execution of the primitive advances it by exactly one and returns the new value as one number with emitted count 1. Nested calls, callbacks, aliases, call references and every evaluation context of the run share it. A separately started run has its own.
- The counter advances only when dispatch reaches the primitive, after the route's ordinary arity, step, depth, cancellation and terminal-state checks. Parsing, elaboration, static structure resolution, callable identity inspection, editor analysis and optimization never execute it. No optimizer folds, merges, hoists, removes or duplicates a demanded `tick()`.
- There is no reset, read, naming, timestamp or configuration API. The counter is independent of steps, depth, item and string budgets, property-cache statistics, time and the random stream. It resets only by starting a new run. A later failure rolls nothing back.
- `tick()` is the only executing form, and it accepts exactly zero effective supplied arguments. A surplus argument is the ordinary `ArityMismatch` before any argument is demanded (`tick(1 / 0)`). Under [SUP-02](#law-sup-02) and [NEED-05](#law-need-05), `tick(trace(5)*)` traces and then rejects. An extension call supplies its receiver, so `5.tick` is `tick(5)`.
- A bare `tick` is the builtin's CALLABLE identity. Obtaining or transporting it executes nothing: `T = tick` and `Apply(tick)` run no primitive until a call does.
- A bare VALUE demand of `tick` is `IllegalInEval`, invocation required, never an arity report. A bare `tick` is never lifted, because its signature requires nothing (PAR-07), so the refusal is a runtime demand in every value position, through an alias too.
- The largest value is 2^63 − 1. At that limit a call fails with `IllegalInEval` and the counter does not move: it never wraps, rounds or saturates into a duplicate value. This is a domain failure, not a resource limit.
- `tick` composes with the existing CALL, VALUE and cell machinery. An undemanded argument and an unselected branch run nothing, one supplied `tick()` demanded twice runs once (NEED-02), `A = tick()` is an ordinary property (PROP-04, PROP-06), aliases and carriers keep their targets' behavior (FWD-03), and `R.Invoke()` is a fresh execution of the captured call.

**Qualifications**
- `tick` is a reserved prelude name: a host operation cannot take it (RUN-05). Host counters use another name.
- In C#, concurrent demands of one run, if any, still return distinct values. No new ordering guarantee is introduced for them.
- The Lean laws are serial. C# routes, suspension and cancellation rest on C# evidence.

**Examples**

Declaring `A = tick()` executes nothing. In the first example of [PROP-06](#law-prop-06), only the two `A()` calls reach the primitive. The first establishes the entry and the second leaves it unchanged.

Sharing and freshness: `A = tick()` / `A + A` is `2`, `A = tick()` / `A() + A()` is `3`, and `A = tick()` / `A, A(), A` is `S[1, 2, 1]`. One cell runs once: `Twice(x) = x + x` / `Twice(tick())` is `2`. Nothing undemanded runs: `Ign(x) = 0` / `Ign(tick()), if(false, tick(), 0), tick()` is `S[0, 0, 1]`.

Forms: `tick` is `IllegalInEval`; `T = tick` / `T(), T()` is `S[1, 2]`; `tick(1 / 0)` is `ArityMismatch`; `5.tick` is `ArityMismatch`; `F(tick) = tick` / `F(7)` is `7`.

<a id="law-rand-01"></a>

### RAND-01 — One run-scoped random stream, consumed exactly where evaluation executes a random call

*C#-only by design.*

- `random`/`Math.Random` and `randomInt`/`Math.RandomInt`, in every spelling, draw from one mutable stream owned by the run (RUN-02). It belongs to no other run and to no configuration, and it is never duplicated or reset by nested calls, callbacks, loops, suspension, or the engine's `MinDecimalPlaces` and `MaxDecimalPlaces` reads.
- The ordinary evaluation rules govern which random calls execute and in what order, given the values computed so far:
  - supply formation ([SUP-02](#law-sup-02), [NEED-07](#law-need-07), [CR-11](#law-cr-11)), then the first demands in the order the callee makes them. An argument nothing demands never draws ([NEED-03](#law-need-03)).
  - the strictness law and its demand points (RUN-08), including lazy `if` branches (BOOL-05), the skipped right operand of `and` and `or` (BOOL-04), undemanded arguments (NEED-02) and the input, initial value and steps of `reduce` in order (HO-02);
  - the zero-argument property cache: a cache hit draws nothing, while `R()` draws afresh (PROP-04, PROP-06);
  - list slots and ordinary stage calls in order, followed by any downstream stage, along with fold demand and loop iteration order (COLL-04, HO-02),
  - whole output and its export check before the automatic read of `MinDecimalPlaces`, and that read before the automatic read of `MaxDecimalPlaces` (RUN-06).
- Every execution route that completes without a resource-limit failure (RUN-01) must therefore consume the same draws in the same order. A route stopped by a limit may have executed only an initial part of that draw sequence. Optimizers are never disabled because a seed is present.
- Under [RUN-03](#law-run-03) a resource refusal can prevent later draws but cannot change the draws of a successful run. Only the available host stack can make the point where a resource limit stops a run depend on the route (RUN-01 exception 2).

**Qualifications**
- Draw order follows evaluation order, which is not always written order. Every callee forms its supply the same way, and a demanded failing argument never draws again when its parameter is read (CALL-06): the slot's one evaluation consumed its draws, and every read reuses its outcome.
- One module, one draw: with one canonical URL `r`, `A = load(r)` / `C = { public B = load(r) }` / `A.R, C.B.R` reads one module binding and makes one draw (MOD-09).

**Examples**

```katlang
R = randomInt(0, 1000)
S(x) = x + randomInt(0, 10), x < 20
P(x) = randomInt(0, 2) == 1
R, R, R(), S(0).while, count(filter(range(1, 8), P)), if(false, R(), randomInt(0, 1000))
```
⇒ `S[699, 699, 292, 22, 6, 19]` on every route. Replacing the `if` row with a bare `randomInt(0, 1000)` still ends in `19`: the unselected `R()` drew nothing.

An empty entry is established by a zero-supply call: `R = randomInt(0, 1000)` / `R(), R, R(), R` is `S[699, 699, 292, 699]`.

With seed 42, two calls to `randomInt(0, 1000)` at the start of a run return `699` and `292` in draw order.
- `if(randomInt(0, 1000) >= 0, randomInt(0, 1000)*, 0)` is `699`: the spread slot draws first, at supply formation, and the condition draws next.
- `F(c, a, b) = if(c, a, b)` / `F(randomInt(0, 1000) >= 0, randomInt(0, 1000)*, 0)` is `699`, and without the spread `F(c, a, b) = if(c, a, b)` / `F(randomInt(0, 1000) >= 0, randomInt(0, 1000), 0)` is `292`: `c` is demanded first.
- `F(x, y) = y * 10000 + x` / `F(randomInt(0, 1000), randomInt(0, 1000))` is `6990292`: `y` draws first.
- `Ignore(x) = 0` / `Ignore(randomInt(0, 1000)), randomInt(0, 1000)` is `S[0, 699]`: the unused argument draws nothing.
- `F(x) = x + x` / `F({1 / (trace(randomInt(0, 2)) - 1)})` is `DivisionByZero` with host log `[trace(1)]`: the one evaluation made one draw, and its failure is final.

<a id="law-rand-02"></a>

### RAND-02 — A seed is host configuration: it reproduces the stream, never memoizes, and has no source syntax

*C#-only by design.*

- A run is seeded only through host configuration ([.NET](../dotnet.md#reproducible-randomness), [CLI](../cli.md#reproducible-randomness)).
- A seed selects the run's random stream. It neither changes the evaluation rules ([RAND-01](#law-rand-01)) nor memoizes results. A sampled value can determine which branch runs and therefore which later calls execute. Each new draw continues from the current stream position. Skipping a draw can change later results.
- Every `long` is valid, and distinct seeds are distinct streams. For a given KatLang version the same program, seed and executed path must produce the same values on every platform.
- There is no seeding syntax. A source property named `RandomSeed` is an ordinary property that seeds nothing.
- An unseeded run is nondeterministic: it takes its entropy once at run start. Parsing ignores the seed.
- The exact stream is not promised across KatLang versions.
- A limit never shifts the stream of a successful run. Under [RUN-03](#law-run-03) a seeded run that succeeds made exactly the draws of the same run under no limit. Whether and where a limit stops a run is not part of this guarantee (RUN-03, RUN-01 exception 2).

**Qualifications**
- Equivalent spellings of a supplied computation preserve stream positions when they preserve supply formation and demand order. An arbitrary spread can draw during formation where an ordinary slot draws only on demand ([RAND-01](#law-rand-01), [SUP-02](#law-sup-02)). Rereading the same cell never repeats its draws (CALL-06).
- Host-operation results are outside the guarantee.
- The stream offers no cryptographic guarantee. See [Seeded randomness](../design/language-rules/evaluator-and-hosting.md#seeded-randomness) for the generator and entropy source.

**Examples**

In `if(randomInt(0, 2) == 1, tick(), 0)`, a draw of `1` reaches `tick()` and a draw of `0` skips it. In both cases [`if`](#law-bool-05) demands only the selected branch after testing the condition.

The two calls in `randomInt(0, 1000), randomInt(0, 1000)` make separate draws and give `S[699, 292]`. `RandomSeed = 7` / `randomInt(0, 1000), randomInt(0, 1000)` is `S[699, 292]` too because the declared property seeds nothing. A different host seed gives a different, equally reproducible stream.

```katlang
Pair(x) = x, x
Pair(randomInt(0, 1000)), Pair({ randomInt(0, 1000) })
```
⇒ `S[S[699, 699], S[292, 292]]` with one draw per spelling, however often the callee reads its parameter.

<a id="law-rand-03"></a>

### RAND-03 — `random` and `randomInt` check each bound in turn before checking the half-open interval and drawing

*C#-only by design.*

- The two random operations are two-argument calls. There is no zero-argument random member. After supply formation and arity checking ([CALL-03](#law-call-03)), demand `start` and check its type and domain before demanding and checking `end`. A non-number gives `TypeMismatch`. Both operations require finite bounds. Only `randomInt` requires whole numbers with absolute value at most `1e34`, inclusive.
- Once both pass, require `start < end` and, for `random` only, finite width `end − start`. Each numeric domain or interval failure gives `IllegalInEval`. Unlike these calls, [COLL-09](#law-coll-09)'s `range` includes both endpoints in either direction.
- `random(start, end)` / `Math.Random` draws a unit fraction `u` uniformly from the lattice `{k·10^-34 | 0 ≤ k < 10^34}` and returns `start + u·(end − start)` in Decimal128 arithmetic. A result that rounds up to `end` folds back to `start`, so every result lies in `[start, end)`.
- `randomInt(start, end)` / `Math.RandomInt` returns a uniform whole number in `[start, end)`.
- An invalid call draws no word from the stream. Every valid call consumes at least one word, even when its interval has one member. A single draw can consume several words.
- The lowercase alias and the canonical `Math.` member are the same operation on the same stream (OP-11).

**Qualifications**
- `Math.Rand`, a zero-argument spelling, is just an unresolved member (`Math.Rand` is `UnresolvedImplicitParams`). A random value that is read repeatedly is spelled as a user property `R = random(0, 1)`, whose reads share the first published draw in the owning invocation or, at the root, in the run (RAND-01, [PROP-08](#law-prop-08)).
- The `|bound| ≤ 1e34` restriction for `randomInt` (`randomInt(0, 1e35)` is `IllegalInEval`) comes from the representability limit of consecutive Decimal128 integers.
- The sampling algorithms are internal.
- `randomInt(trace('a'), trace(1))` is `TypeMismatch` with host log `[trace('a')]`. Both `randomInt(1.5, 1 / 0)` and `random(ln(0), trace(3))` give `IllegalInEval` with no host calls.

**Examples**

`F(x, y) = y` / `F({randomInt(5, 1)}, randomInt(0, 1000))` is `699`, like `F(x, y) = y` / `F({1}, randomInt(0, 1000))`: `x` is never demanded, so the invalid call never executes (NEED-03). `F(x, y) = y` / `F({randomInt(0, 5)}, randomInt(0, 1000))` is `699` too: the valid call is never demanded either. When the callee demands `x` first, `G(x, y) = x * 0 + y` / `G({randomInt(0, 5)}, randomInt(0, 1000))` is `292`, because `randomInt(0, 5)` made the first draw, and `G(x, y) = x * 0 + y` / `G({randomInt(5, 1)}, randomInt(0, 1000))` is `IllegalInEval`, which ends the run.

`randomInt(5, 1)`, `randomInt(1.5, 3)` and `random(1, 1)` are `IllegalInEval`.

```katlang
randomInt(0, 1), randomInt(-3, -2), Math.RandomInt(0, 1000), randomInt(0, 1000)
```
⇒ `S[0, -3, 62, 708]` because the one-member intervals still take the first two draws. Two calls to `randomInt(0, 1000)` in their place would give `699` and `292`.

## FORMAL — Lean/C# correspondence: authority, model coverage, and what is proved

KatLang has two implementations of one meaning. The Lean model `lean/KatLang.lean` is the normative semantics of the constructs it models. The C# implementation in `dotnet/src/KatLang/` adds what the model deliberately leaves out. This family states which side decides what, the observation on which they must agree, how strong the evidence for that agreement is, and the domain of trees over which every law here is stated. The per-construct laws are owned by the other families.

<a id="law-formal-01"></a>

### FORMAL-01 — `lean/KatLang.lean` is the normative semantics of every construct it models

- For every construct the Lean model represents (FORMAL-02), the meaning of a program is what `lean/KatLang.lean` computes on its elaborated core AST. That meaning is the observation of FORMAL-06, and the C# implementation must produce the same observation.
- If the two disagree, the Lean model decides, unless the model itself is changed first and explicitly. If Lean is silent or ambiguous about a behavior, that behavior is undecided and must be clarified before C# fixes it.
- An observable change to a modeled construct is made in Lean and C# together.
- Every other artifact is subordinate: `CoreArityAlgebra.lean`, the prose documents, `AGENTS.md` and the tutorial. When one of them disagrees with `KatLang.lean`, the artifact is wrong.

**Qualifications**
- Authority covers the modeled fragment only. C#-only constructs are normative through the hand-written expectations in [the canonical conformance corpus](../../conformance/features/) and through the design rules in `docs/design/language-rules/`, never through tutorial prose (FORMAL-03, FORMAL-04).
- Lean exercises its authority over the tree the C# front end produces, which is the source-reachable elaborated core (FORMAL-08). Front-end decisions are not checked by the Lean evaluator (FORMAL-02).
- Hand-written executable specifications check both engines against intent. A guard comparing Lean with an observation recorded from C# checks agreement on that input. A shared change can escape that comparison when observations are regenerated.

*Evidence.* [Ledger row E-10](../design/formal-correspondence-ledger.md#evaluator-and-heap) describes the evaluation corpora. [Front-end decisions](../design/formal-correspondence-ledger.md#front-end-decisions-fd) records comparisons of individual decisions, separately from evaluation.

<a id="law-formal-02"></a>

### FORMAL-02 — Lean models the elaborated core; surface syntax and front-end elaboration are C#-only, and both sides run the same elaborated program

- The Lean model's domain is the post-elaboration core:
  - the constructors of `inductive Expr` in `lean/KatLang.lean`, including `dotMember`. The helper `Expr.dotCall` builds a `dotMember`.
  - six value kinds: `Int` atom, string, Boolean, sequence, list, and the call reference with its argument-view facet;
  - four algorithm kinds: user, conditional (clause family), builtin, and alias, a transparent reference or a structural forwarding carrier (FWD-03);
  - the 22 prelude builtins;
  - parameter and branch patterns, and the semantic error kinds;
  - run state: need cells with their invocation plans, routes and canonical callee and receiver cells, the zero-argument property cache and its active owners, runtime-alias binding cells, binding-context and lexical-activation identities, declaration identities, and the run's `tick()` counter (RUN-09). View projections delay the demand of original addresses. Ordinary lists contain only completed values (E-24).
- Strings are modeled: exact equality only, no ordering or arithmetic, string literal patterns, and `.string` on canonical integer atoms. The string spelling and the rejection of a double quote are C#-only surface syntax (SYN-15): Lean has no lexer.
- C#-only: lexing, parsing, layout, redundant-grouping erasure, recovery, and the front-end passes (implicit-parameter inference and its order, signature selection, Grace, forwarding and lifting, exposure classification, clause grouping, deconstruction lowering, load elaboration, every static diagnostic). Lean evaluates their output. The [scope marker](#how-to-read) applies to performing these passes. Lean has no front end. The C# front end issues exactly two warnings, `DeconstructionCountMismatch` (VAR-06) and `UnreachableClauseAfterCatchAll` (PAT-02). They are diagnostics of the parse, and no run result carries them. Some front-end decisions nonetheless have a normative Lean specification, which C# must implement. The next bullet names each one with its domain.
- **How much Lean's front-end helpers govern** *(Q-35)*. *Normative* names the result C# must implement on the same admissible inputs. The evidence for that agreement may still be a finite comparison, and the [formal correspondence ledger](../design/formal-correspondence-ledger.md#front-end-decisions-fd) states each claim at the strength its evidence supports.
  - `selectOwnedDeclaration` is normative for a supplied owner chain. Given the same name and the same ordered levels, C# must select the same declaration kind, parameter or property, and the same owning level, or report that no level owns the name (RES-01, [The owner walk](../design/language-rules/ownership-and-lookup.md#the-owner-walk)). How the chain is built, open lookup (RES-02, RES-03) and promotion (RES-04, PAR-03) have their own rules.
  - `Algorithm.elaborateClauseGroup` is normative for a complete ordered group of clauses representable in both models. The whole group's heads decide ordinary algorithm versus clause family (PAT-01). An ordinary head installs its parameter patterns. A family keeps the clause order, owns no `open`, and leaves each `open` on the branch that wrote it (MOD-05). The comparison observes the entire grouped algorithm representable in Lean. Source spans, C#'s written-list flag, a recovered head, the family's visibility and output-spreading marker, how the parser forms the group and the group's diagnostics fall outside it, and a META binder, a recovery placeholder, a literal the Lean core cannot spell and a body that still holds a Grace marker have no Lean spelling.
  - `shouldTreatAsImplicitParam` is a partial executable reference model of promotion. It answers whether a candidate name resolves in the supplied lookup environment at an inferring level. The caller determines eligibility, excludes established parameter bindings and supplies the declarations visible at detection. A C#-only prelude member is outside it (FORMAL-03), and so is an invalid open target: the probe propagates the target's failed lookup with its open context, while the C# front end reports `UnresolvedOpenTarget` statically.
  - `deriveExposure`, THE EXPOSURE JUDGMENT, is normative for elaborated source *(Q-59)*. It gives exactly the bindings, by name and owner depth, that each declared member requires: an empty set is exported, a nonempty set local-only (RES-08). C# must publish the same classification; both evaluators enforce the metadata they receive, and a host-built tree is evaluated as supplied. The judgment reads no exposure field of the tree it judges, and `exposureAgrees` compares its answer with the tree's, declaration by declaration.
  - `neverPassingReads` is also normative for elaborated source. When `deriveExposure` completes, `neverPassingReads` lists the reads whose access checks can never pass where they are written. C# reports `LocalOnlyProperty` at those reads before the program runs (RES-08). An incomplete derivation establishes no verdict. For deferred source, MOD-10 governs which checks C# makes before selection and which wait for materialization. Lean has no deferred source. Agreement between this executable judgment and C# has been checked only on a finite set of cases. The claim that it refuses no read that can pass assumes that the static model and the evaluator select the same declarations, which remains unproved (ledger E-18.15).
  - The load prose is descriptive (Q-63). C# owns load elaboration. Lean keeps its structural predicates (`postElabInvariant`) and their stated guarantees, without an executable load elaborator.
- Evaluator comparisons start from the same C#-elaborated program where Lean can represent it. Agreement on that program alone cannot verify the front end. Each front-end decision check compares the C# decision with the corresponding Lean helper's result on shared inputs. A surface law (SYN) is pinned only as C# behavior plus the core AST it elaborates to.

**Qualifications**
- Lean also models aspects of lifting, forwarding and signature validity. The signature completion kernel is a separate reference model (FORMAL-07). Evaluation of an already elaborated tree cannot establish that the front end made the right decisions.
- Some errors C# reports statically are also checked by Lean:
  - Before evaluation, with the same whole-program verdict: `explicitParamsRequireOutput`, `branchArityMismatch`, `branchOutputArityMismatch`, and the `illegalInEval` refusals of a singleton sequence pattern, more than one collector at a pattern level, a repeated name that includes a collector, a collecting binder directly among a clause family's call arguments, a misplaced `meta` parameter, and an alias target that is neither a static path nor a runtime row, or that closes a cycle. C#'s refusal of a `meta` clause-family binder has no Lean counterpart, because Lean's clause binder carries only its collecting flag. `duplicateProperty` belongs here too (owner decision of 2026-12-10, option A-1): both admission checks refuse a tree in which any level declares a name more than once (PROP-01, [FORMAL-08](#law-formal-08)).
  - During evaluation Lean checks `duplicateBranchPattern`, `badOpenForm`, `illegalInOpen`, and `OpenTargetIsParameter` as a run-time `badOpenForm`. The C# front end can reject a construct that evaluation never reaches. Such source programs fall outside the elaborated-program comparison.
- A front-end mistake that yields a well-formed but wrong core tree is accepted by both evaluators. Checks of the front end itself can catch it, for example hand-written canonical expectations, the ownership table, a `FrontEndDecisionCases` guard for the decisions the front-end decision differential covers (ledger FD-1..FD-5, FD-7..FD-11), an `exposureAgrees` guard for exposure classification (Q-59) or the signature-completion bridge for selected signatures.
- C# has two `Expr` variants Lean lacks: `Grace`, stripped by elaboration, and `NativeCall`, the body of Math and host wrappers (FORMAL-03). The encoder refuses both.

*Evidence.* [Ledger rows FD-1 through FD-11](../design/formal-correspondence-ledger.md#front-end-decisions-fd) give the finite comparisons and the gaps, including alias formation in FD-6. See [SC-1](../design/formal-correspondence-ledger.md#signature-completion-sc-1) for signature selection, [E-18.12](../design/formal-correspondence-ledger.md#e-1812-the-static-exposure-model-f1) for exposure and [E-18.15](../design/formal-correspondence-ledger.md#e-1815-reads-that-can-never-pass) for reads that can never pass.

<a id="law-formal-03"></a>

### FORMAL-03 — Everything outside the Lean model is C#-only by design and must extend the modeled core conservatively

*C#-only by design.*

- The [C#-only marker](#how-to-read) covers the front-end work in [FORMAL-02](#law-formal-02), including passes with separately specified decisions. The following extensions also lie outside the Lean model.
  - Language-visible surface: the `Math` module, its native bodies and lowercase prelude aliases; `random`/`randomInt` and the seeded stream; public host operations; `MinDecimalPlaces`, `MaxDecimalPlaces` and all output formatting; the Decimal128 numeric tier (FORMAL-04), including the `.string` text of every number that is not a canonical integer.
  - Execution and tooling outside the model include C# execution strategies, resource protection, cancellation, module acquisition and deferral, diagnostic presentation, editor analysis and host interfaces.
- A C#-only feature introduced as a name follows the modeled rules for resolving, shadowing, binding, caching and demanding an ordinary prelude or root binding. The prelude supplies `Math` with its members, their lowercase aliases, `random`/`randomInt` and host operations. The source decimal-places settings are the root's own `MinDecimalPlaces` and `MaxDecimalPlaces` properties.
- Decimal128 arithmetic (FORMAL-04), cancellation (RUN-03) and diagnostic presentation (RUN-06, FORMAL-06) each have their own rules, separate from name binding.
- No C#-only construct may change the meaning (value, structure, emitted count, semantic error kind) of any ELABORATED core program made of modeled constructs. FORMAL-04 fixes the numeric domain on which Lean's laws bind C#, and FORMAL-06 the observation on which the two must agree.
- For the C#-only execution strategies, the generic synchronous C# evaluator is the executable oracle, and that evaluator is itself checked against Lean (RUN-01).
- When a C#-only feature makes a modeled rule observable for the first time, the rule belongs in the Lean model.

**Qualifications**
- C#-only constructs are normative through their hand-written canonical cases and the design rules, not through tutorial prose. These are the parse-level LanguageSpec cases and the C#-only cases carrying a `LeanExclusionReason`.
- Resource-limit outcomes fall outside this law, because they are not part of the shared observation (FORMAL-06). Their route dependence is RUN-03's.
- **Source-level capture by the prelude.** The conservative-extension guarantee holds for elaborated core programs only. A C#-only prelude member is an ordinary prelude binding, so its spelling stops being a free name and is captured away from implicit-parameter promotion (RES-04). Adding a prelude member or configuring a host operation therefore changes the source-level meaning of every program that uses that spelling as a free name, and the Lean correspondence cannot see this, because it compares elaborated trees. `F = sign + 1` / `G = signs + 1` / `G(5), F(5)` is `S[6, 2]`: the alias `sign` is resolved and lifted, while the free name `signs` becomes an implicit parameter. At a site with only the Lean core prelude in scope, the promotion probe finds no Math member and promotes `sign` (`CoreTests/NameOwnership.lean`); the front-end decision differential never asks it about a C#-only prelude member (FORMAL-02, Q-35). In `Direction = sign(change)` / `Direction(-8)` / `Direction(0)` / `Direction(8)` only `change` becomes an input, and the rows are `-1`, `0` and `1` ([FrontEndHelperAuthorityTests](../../dotnet/tests/KatLang.Tests/FrontEndHelperAuthorityTests.cs)).
- Modeled rules that C#-only features rely on include the property cache, ownership-first lookup and the parameter channels.

**Examples**

```katlang
abs(x) = 100
abs(-3), Math.Abs(-3)
```
⇒ `S[100, 3]`

<a id="law-formal-04"></a>

### FORMAL-04 — Numerics are two-tier: Lean's `Int` laws bind C# on the common exact integer subdomain, and Decimal128-only behavior has no Lean witness

- Lean models numbers as unbounded `Int`. C# computes in IEEE 754 Decimal128 (OP-05). The [C#-only scope](#how-to-read) applies to Decimal128 behavior beyond the shared tier. This rule is the single statement of how the two numeric models correspond and how a numeric change is routed.
- The **shared tier** is the common exact integer subdomain: operands and results that are integers, exactly representable in Decimal128, and carried in canonical integer representation (no fractional digits, not `-0`). There the Lean-modeled laws are normative for C#. They cover:
  - exact in-range integer `+`, `-`, `*` and unary minus;
  - `div` and `mod` truncating toward zero, with `div` exact wherever the truncated quotient is representable (`x == y * (x div y) + (x mod y)`; OP-08);
  - the comparisons on integer values, and structural equality;
  - Boolean-only condition consumption (BOOL-02);
  - the evaluated-zero divisor error (OP-06), and the zero-base negative-exponent error at its integer instance (OP-09);
  - non-negative integer powers, and the exact reciprocals of the bases `1` and `-1`, while the result stays exact and finite.
- Everything else is the **Decimal128 tier**:
  - 34-digit precision and range, including rounding or overflow of integral operands, and a `div` quotient beyond 34 digits rounded toward zero;
  - fractional values and the quantum, including exactly integral values that carry one (`1.0`, `2.50e1`, `3 - 1.0`);
  - non-exact `/`, and the decimal `avg` mean (OP-12);
  - negative powers of every base other than `0`, `1` and `-1` (`2 ^ -1` is `0.5`), fractional exponents, and integer powers whose exact value exceeds 34 digits;
  - NaN, ±Infinity, signed zero, overflow, gradual underflow, and the IEEE ordering of these specials as opposed to structural equality;
  - transcendental Math;
  - the `.string` and display text of every number that is not a canonical integer.
- **Routing.** Shared-tier changes require Lean and C# together, with Lean-comparable coverage. C# is the reference implementation for the Decimal128 tier. Its [canonical cases](../design/executable-language-spec.md#0-the-rules-in-brief) are surface evidence with no Lean witness. Every implementation of this tier must satisfy [OP-07](#law-op-07).
- Where Lean's `Int` core answers differently inside that tier, the Lean answer is a documented model limitation, never the runtime contract: for example the truncating `7 / 2 = 3` and the `illegalInEval` "cannot represent" error for `2 ^ -1`. This is the explicit numeric scoping of FORMAL-01's "Lean decides".
- **Tier membership** is decided by the values' exact integrality AND their canonical integer representation, never by how the source is spelled:
  - Integer literals do not keep a program in the shared tier once an operation rounds, overflows or produces a fraction.
  - An exactly integral value with a non-canonical quantum is Decimal128 tier for every observer that sees representation: `.string`, display, the neutral differential observation (FORMAL-06), and the representative that `distinct` or a repeated-name binding keeps.
  - For value-only observers, such as `==` against the canonical integer, that value still obeys the `Int` laws.

**Qualifications**
- A fractional, non-finite, negative-zero or quantum-bearing literal excludes a case from the Lean comparison. A result can also leave the shared tier, for example through a quotient, overflow or `-0` from unary minus. See [The two-tier numeric model](../../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md#the-two-tier-numeric-model) for the comparison boundary.

**Examples**

```katlang
-7 div 2, -7 mod 2, 2 ^ 10, 3 < 5
7 / 2, avg((1, 2)), 0.1 + 0.2 == 0.3, (1e40 div 7).string
```
⇒ `S[-3, -1, 1024, true, 3.5, 1.5, true, '1428571428571428571428571428571428000000']`

The first row is shared tier. The second is Decimal128 tier.

<a id="law-formal-05"></a>

### FORMAL-05 — Counted evaluation is the one meaning of an expression; plain evaluation is its value projection

- Every expression has exactly one semantic definition, its counted evaluation. The **emitted count** is the number carried alongside the resulting value. At a [value boundary](#law-val-06) it is `valueCount`, zero for `()` and one otherwise. For a [spread](#law-sup-02) it counts the items supplied. For [row accumulation](#law-val-07) it counts the output items contributed by the rows. Both can exceed one. [VAL-08](#law-val-08) compares these counts with element count and output arity.
- The plain value of an expression is, by definition, the value component of its counted result. A value therefore never depends on whether a consumer reads it through the plain view or the counted view. The emitted count is part of the meaning, not an implementation detail.
- In C# as in Lean, the counted definition determines the plain result.

**Qualifications**
- Lean’s `eval` projects the value from `evalCounted` for every expression. Walks that return lists of items have no such pair.
- See [Plain/counted ownership](../design/language-rules/evaluator-and-hosting.md#plaincounted-ownership) and the [alignment manifest](../../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md#plaincounted-evaluator-ownership-and-its-deliberate-exceptions) for the C# implementation and its exceptions.

*Evidence.* [Ledger row E-1](../design/formal-correspondence-ledger.md#evaluator-and-heap) records the Lean value projections.

**Examples**

```katlang
F(x) = x, x
[F(1), F(1)*], count((F(1), F(1)*))
```
⇒ `S[L[S[1, 1], 1, 1], 3]`

<a id="law-formal-06"></a>

### FORMAL-06 — Lean/C# agreement is defined on the neutral observation: structure, emitted count, and innermost error kind

- The observation on which the two implementations must agree, and so the content of "language semantics" for correspondence, is:
  - success or failure;
  - on success, the raw value structure (atoms, strings, Booleans, sequences, lists, the empty sequence) and the root emitted count;
  - on failure, the innermost semantic error category. Context frames are discarded, and the arity kinds collapse into one `arity` category.
- Outside this observation, and never required to match Lean: diagnostic wording, source spans, context frames, notes and suggestions, structured public codes; resource-limit outcomes; operational counters; display text.
- Evaluation effects are semantic but are not part of this observation. The property-cache and evaluation-count laws are Lean-modeled. Selected corpora compare them directly ([Differential observations](../design/differential-observations.md)), and the rest is pinned on each side separately. The order of host-operation calls and random draws is C#-only (RUN, PROP).
- **Constitutional status of error kinds, one policy for every family.**
  1. Invariance is constitutional. Lean and C# must agree on the error category of every failure within this observation. C# routes must also agree on the error kind under [RUN-01](#law-run-01). With the same inputs and configuration, deterministic limits give the same verdict at the same point unless environmental `EvaluationStackExhausted` intervenes first ([RUN-03](#law-run-03)).
  2. A specific category is constitutional only where a rule commits to it explicitly: for example `TypeMismatch` in a truth position (BOOL-02) and for a non-numeric ordering operand (CMP-04), `DivisionByZero` (OP-06), `NoMatchingBranch` (PAT-02), `AmbiguousOpen` (RES-03), `MissingOutput` and `SpreadMissingOutput` (VAL-05), and the evaluation-error taxonomy of RUN-07. NEED-04's repeated-name categories are that binder rule's own. Lazy and unused roles are not validated until execution demands their semantic role.
  3. Elsewhere only the verdict "fails" is constitutional. The current category is Current semantics: the corpora pin it, and it may change through a coordinated Lean, C# and canonical-case change without a constitutional amendment.

**Qualifications**
- The public-failure checks distinguish success, dynamic failure and parse rejection, and shared payload guards exist for reviewed fields, including the separate requirements of [COLL-05](#law-coll-05). Exact messages and frames, host limits and universal demand traces stay outside this observation.
- The category collapse also hides C#-only arity variants (`EvalError.VariadicArityMismatch` maps to `arity`).
- A non-terminating program has no Lean result: the Lean evaluator has no budget, and a compiled run never returns an incomplete outcome. An incomplete attempt is no error and satisfies no neutral observation ([RUN-03](#law-run-03)). The C# resource limit that stops such a run follows the same route agreement and host-stack exception as above. Its verdict lies outside Lean correspondence.

**Examples**

```katlang
Add(x, y) = x + y
Add((1, 2))
```
⇒ `ArityMismatch`

<a id="law-formal-07"></a>

### FORMAL-07 — Proofs cover total helpers and operation-level laws of the fuel-indexed evaluator core; whole-program evaluation is checked executably on bounded corpora

- The [formal-correspondence ledger](../design/formal-correspondence-ledger.md) records each claim, its premises and what remains open. A proof gap does not reopen a settled language decision.
- A Lean theorem is about Lean. There is no machine-checked bridge from any C# source to any Lean term: no extraction, no formal C# semantics, no translator. Every claim that reaches C# is therefore tested correspondence over a trusted boundary, and universal agreement of the two evaluators is open.
- The classes of evidence are:
  1. **Production Lean** results concern definitions in `lean/KatLang.lean` with the production instance discharged.
  2. **Conditional** results depend on named premises that have yet to be established for production. A suspended argument and its Ready value can differ by design.
  3. **Reference models** establish results about their own definitions. For example, the [signature completion kernel (SC-1)](../design/formal-correspondence-ledger.md#signature-completion-sc-1) models the equations supplied to the selector. Extraction from the AST lies outside it.
  4. **Executable specifications** state required answers on their domain, such as the exposure judgment in FORMAL-02. A **guard** checks a particular assertion in Lean. Its force depends on what supplies the expected answer (FORMAL-01).
  5. **C# differentials** compare C# with Lean on a finite corpus. Native tests also compare execution routes and cover C#-only behavior alongside canonical cases (FORMAL-03, FORMAL-04).
  6. **Source inspection** supports claims made by reading. **Open** claims are specified but unproved.
- Scope limits on what a theorem establishes:
  - Theorems over the Lean SPECIFICATION functions of C#-only front-end passes, which the evaluator never calls, prove that specification, not the C# passes that decide the elaborated program.
  - `CoreArityAlgebra` is a non-authoritative extraction. For distinct names and at most one collector, its argument binder agrees with the production binder on rejected counts and, for Ready cells of represented values, on the names and counted values read back. The allocation theorem also covers repeated names under its cardinality and single-collector conditions. Binding results can differ for repeated names. Multiple collectors at one level fail admission (E-9).
- The Lean sources use no escape hatch: no `sorry`, `admit`, user `axiom` or `native_decide`. The theorem dependency audits report only `propext`, `Quot.sound` and `Classical.choice`. A successful `lake build` shows that the checked development builds, and nothing more about correspondence. `#eval` output and `-- EXPECTED:` comments are not verification.

**Qualifications**
- "Lean-modeled" never means "proved correct". Evaluator-level laws that ordinary programs depend on may be only executably checked on finite inputs.
- Evidence labels in `docs/design/language-rules/` and in dated reports are history unless the ledger confirms them. Where they differ, the ledger is current.

*Evidence.* See [Evaluator and heap](../design/formal-correspondence-ledger.md#evaluator-and-heap) for the production core and state invariants (E-1 to E-5), public admission and execution (E-6), binder premises and binding results (E-8 and E-9), and lazy and canonical values (E-24 and E-25). [E-18](../design/formal-correspondence-ledger.md#e-18-plan-conservativity) covers plan conservativity.

<a id="law-formal-08"></a>

### FORMAL-08 — The constitution is stated over the source-reachable elaborated core; host-built shapes outside it are not constitutional

- Every tree produced by a successful parse and front-end elaboration of source satisfies (the letters (a) and (f) are not used):
  - (b) no surviving `Expr.Grace`;
  - (c) `Expr.Param` appears only as elaboration output, never from the parser;
  - (d) no `Expr.NativeCall`, which exists only as the body of a prelude Math member or configured host operation;
  - (e) a parenthesized group survives only as a `Capture` of at least two slots or of one spread slot; `()` is `EmptySequence`, however many parentheses enclose it; no `Capture` carries declarations; and a `Capture` that elaboration synthesizes has the same two shapes (FWD-02);
  - (g) every `Comparison` has at least one link;
  - (h) a `SequenceSpread` appears only as a whole slot or as the operand of another spread; the lowered fluent leading argument of `A*.F(…)` counts as a whole slot, and `(A*)` is the spread slot of a capture;
  - (i) a `Call`'s function is `Resolve`, `Param` or an ARGUMENTLESS `DotCall` (SYN-09, DOT-09), with one exception: the synthesized assignment-deconstruction helper call, whose callee is an `AlgorithmExpr`;
  - (j) every `DotCall` fallback is exactly `Resolve` or `Param` with the member's own name;
  - (k) no unresolved `load` outside unmaterialized deferred branches. Each such branch may retain its directives until its own materialization ([MOD-07](#law-mod-07), [MOD-10](#law-mod-10));
  - (l) at most one collector per pattern level;
  - (m) `Algorithm.Conditional` comes only from clause-group elaboration, and never as a single-clause family whose head is an ordinary binder pattern, which elaborates to `Algorithm.User`;
  - (n) no parameter or branch pattern contains a one-item sequence pattern (PAT-06);
  - (o) the unpacking receiver appears only as the one parameter of a synthesized deconstruction helper (VAR-05);
  - (p) a `meta` capture is only a plain, fixed name written once at the top level of an ordinary explicit parameter list, never inside a structural pattern and never a clause-family binder (CR-1).
- Every law in the other families is a law over such trees. The behavior of the low-level evaluator and of the Lean model on host-built shapes outside this core is evaluator or model totality. Lean guards and defensive-branch tests pin it, but it is not constitutional. Examples: a single-row or empty `capture`; a capture or number callee; a zero-link comparison chain; a surviving Grace, which is `IllegalInEval`; a hand-built single-branch conditional with an ordinary binder head; an unpacking receiver written by a host outside a deconstruction helper.
- A host-built tree that violates (l) or (n), or that nests a `meta` capture in a structural pattern or repeats its name, is refused before evaluation as `IllegalInEval`, never given a meaning. In C# only, so is a `meta` clause-family binder.
- **Admission covers compiled and host-built trees alike.** Successful elaboration keeps the one-declaration rule (FWD-03) and rejects duplicate names (PROP-01). Refusal of the submitted tree precedes every row, `tick()`, host call and publication (RUN-07 (e)).
  - *Both engines* compare every occurrence of a declaration identity with the first as a whole written declaration. A conflict gives `IllegalInEval`. After the applicable host token and declaration checks, the first repeated name at the first offending level gives `DuplicateProperty`, even in unread bodies or host-supplied parents. These checks precede the validation walk.
  - *Lean only.* Before identification, the public entry refuses a scope with both a host token and a runtime activation. Either alone passes this incoming check. On the identified tree Lean checks token placement and consistency first. A host-token violation gives `illegalInEval` before declaration conflicts.
  - *C# only.* [Structural preflight](../design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets) checks depth and cycles first. The consuming run checks a materialized deferred body when it joins that run, before it executes (MOD-10).
- [Zero-argument property cache](../design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache) gives the fields, wiring, traversal, defensive checks and diagnostic precedence under THE ONE DECLARATION RULE (ORDER) and THE DUPLICATE NAME RULE. [SEMANTIC-ALIGNMENT](../../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md) distinguishes the two engines.

**Qualifications**
- The rule concerns successful elaborations. A result with errors may retain recovery shapes or a refused `load` as written. [RUN-04](#law-run-04) distinguishes source entry from a host's use of the low-level evaluator.
- Clauses (b), (j), (k), (l) and (n), and the placement part of (p), have dedicated checkers, in Lean and C# or in C# alone. The others hold by construction and are pinned by inspecting their construction sites. Lean's `postElabInvariant` checks (j) and absence of unresolved loads throughout the tree it receives. It neither models deferred loading nor proves that the front end establishes these conditions.

*Evidence.* [Ledger row E-6](../design/formal-correspondence-ledger.md#evaluator-and-heap) covers public admission, its premises and the host-parent comparisons.

**Examples**

```katlang
x, y = 1, 2
((x)), (y), 1 < 2 < 3
```
⇒ `S[1, 2, true]`

`F(*a, *b) = a` is `InvalidCollectingBinding`. `(A = 1)` is `DeclarationInParentheses`. `{ x + 1 }(2)` and `(1, 2)(3)` are `UnseparatedSameLineItem`: a block or capture is never a written callee.
