# KatLang Semantic Constitution: law index

This index lists every law by family in the order of the [KatLang Semantic Constitution](constitution.md). Follow an identifier to the law's obligations, qualifications and examples in the Constitution, the one maintained edition.

**[Start with the fourteen principles](reading-guide.md)** for a first prediction about a program. Look up unfamiliar terms in the [glossary](constitution.md#glossary).

- **Markers.** An entry's suffixes repeat the notes of its law, as [How to read](constitution.md#how-to-read) in the Constitution explains. Scope and *Open* status are independent, so an entry can carry either suffix, both or neither. An entry with neither is Current. A retired identifier keeps its entry, linked to its stub.
  - *(C#-only)* marks work performed only by C#. [Lean helpers](constitution.md#law-formal-02) can still specify individual decisions. Follow the link for the precise scope, even when the label is short. A retired stub can retain this label in the index alone. Absence of the label makes no claim about proof coverage.
  - *(Open)* limits uncertainty to the question named in the law. The stated current behavior still applies. Only a plain `Q-n` or `FD-Fn` identifier before a spaced em dash at the start of the question gives a numbered suffix such as *(Open Q-54)* or *(Open FD-F2)*. Other mentions are contextual.
  - The suffixes follow the exact Markdown title in the order of the law's notes.

    | Law notes in order | Index suffixes |
    | --- | --- |
    | Neither | None |
    | `*C#-only by design.*` | `*(C#-only)*` |
    | `*Open: whether …*` | `*(Open)*` |
    | `*C#-only by design.*` then `*Open: FD-F2 — …*` | `*(C#-only)* *(Open FD-F2)*` |

- **Upkeep.** Keep titles and both suffixes in sync with the Constitution in the same edit. Links use the stable identifier, so a change of title leaves the link intact.
- **History.** The [review log](constitution-review-log.md) includes the [former opening notes](constitution-review-log.md#history-moved-2026-12-15). The companion records refer to this index as the summary.

**Suggested reading order**

[Values](constitution.md#law-val-01) and [collections](constitution.md#law-seq-01) → [supplies](constitution.md#law-sup-01) and [results](constitution.md#law-val-07) → [names](constitution.md#law-res-01) and [declarations](constitution.md#law-prop-01) → [callable identity](constitution.md#law-alg-07) and [uses](constitution.md#law-alg-10)

[Argument cells](constitution.md#law-need-01) and [calls](constitution.md#law-call-04) → [failures](constitution.md#law-run-07) and [evaluation order](constitution.md#law-run-08) → [patterns](constitution.md#law-need-04) → [collectors](constitution.md#law-need-07) and [deconstruction](constitution.md#law-var-05) → [property entries](constitution.md#law-prop-08) and [fresh calls](constitution.md#law-prop-06)

[Inference](constitution.md#law-par-07) and [forwarding](constitution.md#law-fwd-02) → [validation](constitution.md#law-run-04) and [loop steps](constitution.md#law-loop-01) → [syntax](constitution.md#law-syn-13), [library numerics and model coverage](constitution.md#law-formal-04)

**Find an error**

This selection of public `KatLangErrorCode` names covers front-end diagnostics (`DiagnosticCode`) and evaluation failures. A public code need not be reachable from source or modeled in Lean. [FORMAL-06](constitution.md#law-formal-06) groups arity errors for comparison.

See [RUN-07(e)](constitution.md#law-run-07) for timing and [RUN-07(f)](constitution.md#law-run-07) for evaluation error categories. Warnings alone allow evaluation. Initial front-end errors give `ParseFailure`. Evaluator admission can give `EvalFailure` before any row. For a branch that owns a `load`, [MOD-10](constitution.md#law-mod-10) separates fixed verdicts before selection from checks that wait for materialization. Failure there gives `EvalFailure` before the branch body runs ([RUN-04](constitution.md#law-run-04)).

| Public name | Where to look |
| --- | --- |
| `ArityMismatch` | [CALL-04](constitution.md#law-call-04) for the wrong supplied count, [PAT-06](constitution.md#law-pat-06) for an ordinary structural pattern with the right kind but wrong length, [NEED-04](constitution.md#law-need-04) for unequal counted values of a repeated name. [NEED-05](constitution.md#law-need-05) for when the count is checked, [PAT-03](constitution.md#law-pat-03) for families, [VAR-02](constitution.md#law-var-02) for collectors, [COLL-02](constitution.md#law-coll-02) for collection builtins, [HO-02](constitution.md#law-ho-02) for callbacks and [RUN-05](constitution.md#law-run-05) for host operations. |
| `ArityMismatch` | [VAR-05](constitution.md#law-var-05) for an assignment count mismatch, including unpacking an argument view (compare the warning in [VAR-06](constitution.md#law-var-06)). [LOOP-02](constitution.md#law-loop-02) and [LOOP-03](constitution.md#law-loop-03) for a state count the step cannot accept, [LOOP-06](constitution.md#law-loop-06) for a `while` step whose written rows supply no items. |
| `ArityMismatch` | [CALL-05](constitution.md#law-call-05) for a bare reference to an ordinary algorithm requiring arguments, an explicit `Fam()` on a source family and the `reduce` initializer exception. [COLL-01](constitution.md#law-coll-01) for a bare builtin requiring arguments. A zero-argument demand can also fail through a forwarding carrier ([FWD-03](constitution.md#law-fwd-03)), a bare `R.Algorithm` ([CR-14](constitution.md#law-cr-14)) or an automatic display setting ([RUN-06](constitution.md#law-run-06)). |
| `ArityMismatch` | A nonempty supply to `R.Invoke` ([CR-5](constitution.md#law-cr-5)), `.string` ([DOT-08](constitution.md#law-dot-08)), `tick` ([RUN-09](constitution.md#law-run-09)) or an alias of a value ([FWD-04](constitution.md#law-fwd-04)). |
| `NoMatchingBranch` | [CALL-05](constitution.md#law-call-05) for a bare value demand of a family, such as a root `Fam` (compare [formula lifting](constitution.md#law-pat-11)). [PAT-02](constitution.md#law-pat-02) for exhausted clauses. A failed demand or projection aborts the search with its own error ([PAT-07](constitution.md#law-pat-07)). See [DOT-08](constitution.md#law-dot-08) for `Fam.string` and [LOOP-08](constitution.md#law-loop-08) for loop steps. |
| `NotAnAlgorithm` | [NEED-06](constitution.md#law-need-06) when invocation needs a callable and projection finds none. A failed projection keeps its own error. See [CALL-01](constitution.md#law-call-01) for value-only arguments, [ALG-02](constitution.md#law-alg-02) for computed forms, [SUP-07](constitution.md#law-sup-07) for captures, [VAR-03](constitution.md#law-var-03) for unspread collectors, [DOT-09](constitution.md#law-dot-09) for computed dot results, [FWD-04](constitution.md#law-fwd-04) for value aliases and [HO-04](constitution.md#law-ho-04) for callbacks. |
| `NotAnAlgorithm` | [CR-2](constitution.md#law-cr-2) for a `meta` argument outside the capture domain or a route-dependent operation on a captured intrinsic. [CR-4](constitution.md#law-cr-4) for calling a reference directly, [CR-14](constitution.md#law-cr-14) for a missing callee identity. [LOOP-01](constitution.md#law-loop-01), [LOOP-05](constitution.md#law-loop-05) and [LOOP-08](constitution.md#law-loop-08) distinguish step capture, setup and invocation. |
| `UnresolvedImplicitParams` | [PAR-03](constitution.md#law-par-03) for missing root inputs (on entry to the first row that needs them, or for the whole root before any row if none needs them). [CALL-05](constitution.md#law-call-05) for a block's own inputs and the `reduce` initializer exception. [RES-04](constitution.md#law-res-04) for promoted names and [DOT-04](constitution.md#law-dot-04) for an inferred fallback. [PAR-07](constitution.md#law-par-07) and [PAT-11](constitution.md#law-pat-11) cover formula lifting at the root. [ALG-01](constitution.md#law-alg-01) and [FWD-03](constitution.md#law-fwd-03) distinguish a block's own inputs from a forwarded reference. |
| `UndeclaredIdentifier` | [PAR-04](constitution.md#law-par-04) for an undeclared name in a closed body. [PAT-04](constitution.md#law-pat-04) includes unselected clauses. [DOT-05](constitution.md#law-dot-05) covers a required dot fallback. [MOD-10](constitution.md#law-mod-10) reports a fixed error before selection at the name's first certain use, a missing fallback included. A lookup a module can change, directly or through an enclosing inferred list, waits. So does a miss only later inference can decide. [MOD-11](constitution.md#law-mod-11) identifies the module for a static error in imported text. |
| `UnknownName` | [PROP-08](constitution.md#law-prop-08) for a captured parameter whose lexical activation is unavailable. This includes calls and direct argument transport even into unused slots ([RES-08](constitution.md#law-res-08), [NEED-01](constitution.md#law-need-01)). An exported calculation also starts without the reader's bindings. |
| `UnknownName` | [DOT-05](constitution.md#law-dot-05) when a runtime receiver supplies no member and the fallback cannot resolve, as in `Get(obj) = obj.size` / `Get(5)` and `G = u.load` / `G(5)`. See [FWD-04](constitution.md#law-fwd-04) for an alias, [HO-01](constitution.md#law-ho-01) for a carrier and [MOD-07](constitution.md#law-mod-07) for unbound bare `load` in a host-built tree. |
| `LocalOnlyProperty` | [RES-08](constitution.md#law-res-08) for a statically impossible read ([MOD-10](constitution.md#law-mod-10) for deferred checks). A runtime receiver or host-built tree can fail the access check when the read runs. See [DOT-01](constitution.md#law-dot-01) for a selected but inaccessible member, [PAT-04](constitution.md#law-pat-04) for a branch-only member, [HO-01](constitution.md#law-ho-01) for a parameter receiver and [PROP-08](constitution.md#law-prop-08) for access outside the owner's activation. [MOD-11](constitution.md#law-mod-11) identifies the module for a static error in imported text. |
| `AmbiguousOpen` | [RES-03](constitution.md#law-res-03) for competing providers at one level. A written use can fail statically. In a deferred unit [MOD-10](constitution.md#law-mod-10) reports only fixed ambiguities before selection. The providers, any required dot fallback and the absence of an enclosing parameter that could bypass the providers must all be settled. A possible dot fallback or host-built lookup can fail at runtime. See [DOT-04](constitution.md#law-dot-04) for fallback timing, [FWD-03](constitution.md#law-fwd-03) for aliases, [MOD-09](constitution.md#law-mod-09) for distinct module providers and [MOD-07](constitution.md#law-mod-07) for bare `load` in host-built trees. [MOD-11](constitution.md#law-mod-11) identifies the module for a static error in imported text. |
| `MissingOutput` | [VAL-05](constitution.md#law-val-05) for a value demand on an output-less algorithm. [SUP-02](constitution.md#law-sup-02) if the failure is nested inside a spread operand. [FWD-03](constitution.md#law-fwd-03) distinguishes a carrier from a transparent reference. |
| `MissingOutput` | See [SEQ-02](constitution.md#law-seq-02) for a list slot, [CALL-02](constitution.md#law-call-02) for a demanded argument, [VAR-05](constitution.md#law-var-05) for an assignment, [DOT-08](constitution.md#law-dot-08) for a declared `string` member, [CMP-03](constitution.md#law-cmp-03) for comparison, [HO-03](constitution.md#law-ho-03) for a callback and [LOOP-06](constitution.md#law-loop-06) for a `while` step with no written output. [RUN-01](constitution.md#law-run-01) explains when the engine reports `NoProgramOutput`. |
| `SpreadMissingOutput` | [SUP-02](constitution.md#law-sup-02) for the spread operand's own missing output. [VAL-05](constitution.md#law-val-05) for spreading an output-less algorithm. [FWD-03](constitution.md#law-fwd-03) includes a transparent reference to that operand. |
| `TypeMismatch` | [RUN-07(f)](constitution.md#law-run-07) for a wrong kind, [NEED-04](constitution.md#law-need-04) for callable conflicts on a repeated name, [OP-09](constitution.md#law-op-09) for `pow` checking its first argument before demanding the second. [PAT-06](constitution.md#law-pat-06) for an ordinary pattern of the wrong structural kind. See [LOOP-02](constitution.md#law-loop-02) for repeated names in a loop step. |
| `TypeMismatch` | [OP-04](constitution.md#law-op-04) for arithmetic and Math arguments, [CMP-04](constitution.md#law-cmp-04) for ordering, [DOT-08](constitution.md#law-dot-08) for `.string` and [SEQ-05](constitution.md#law-seq-05) for selectors. [BOOL-02](constitution.md#law-bool-02) for Boolean positions, including a `filter` predicate's result ([HO-03](constitution.md#law-ho-03)) and a `while` flag ([LOOP-06](constitution.md#law-loop-06)). |
| `TypeMismatch` | [CR-5](constitution.md#law-cr-5), [CR-8](constitution.md#law-cr-8) and [CR-14](constitution.md#law-cr-14) for a non-reference receiver of `.Invoke()`, `.Arguments` or `.Algorithm`. [CR-10](constitution.md#law-cr-10) for unsupported collection operations on an argument view and [CR-11](constitution.md#law-cr-11) for spreading a view into values. |
| `TypeMismatch` | [CR-6](constitution.md#law-cr-6) and [CR-12](constitution.md#law-cr-12) for references or argument views crossing the host boundary, including nested ones. See [RUN-05](constitution.md#law-run-05) for host arguments and [RUN-06](constitution.md#law-run-06) for output and display settings. |
| `TypeMismatch` | [COLL-05](constitution.md#law-coll-05) for the first nonnumeric item after input completes. The error records the builtin, zero-based view index, expected kind and actual kind. See [COLL-08](constitution.md#law-coll-08) and [LOOP-05](constitution.md#law-loop-05) for nonnumeric counts and [COLL-09](constitution.md#law-coll-09) and [RAND-03](constitution.md#law-rand-03) for nonnumeric bounds. |
| `BadIndex` | [SEQ-05](constitution.md#law-seq-05) when a numeric selector names no position. [SEQ-04](constitution.md#law-seq-04) and [COLL-05](constitution.md#law-coll-05) for `first` and `last` on empty input. [CR-10](constitution.md#law-cr-10) covers selectors and empty supplies on argument views. |
| `DivisionByZero` | [OP-06](constitution.md#law-op-06) for a zero divisor. [OP-09](constitution.md#law-op-09) for the division reached by `^` and skipped by `pow` in the power example. |
| `IllegalInEval` | [RUN-07(f)](constitution.md#law-run-07) for rejected domains. [OP-07](constitution.md#law-op-07) for invalid `round` digits and the distinction from successful results such as `NaN`. [OP-09](constitution.md#law-op-09) for zero to a negative power or failure to certify rounding of an integral power. [RAND-03](constitution.md#law-rand-03) for invalid random bounds or intervals. |
| `IllegalInEval` | [COLL-05](constitution.md#law-coll-05) for empty `min`, `max` or `avg`. [COLL-08](constitution.md#law-coll-08) and [COLL-09](constitution.md#law-coll-09) for non-whole counts or bounds, [LOOP-05](constitution.md#law-loop-05) for a negative or non-whole `repeat` count and [RUN-06](constitution.md#law-run-06) for invalid source or combined decimal-place settings. |
| `IllegalInEval` | [CR-5](constitution.md#law-cr-5) for bare `R.Invoke`, [CR-8](constitution.md#law-cr-8) for any argument list on `R.Arguments`, [CR-6](constitution.md#law-cr-6), [CR-14](constitution.md#law-cr-14) and [RUN-02](constitution.md#law-run-02) for a foreign or expired reference. [RUN-09](constitution.md#law-run-09) for bare `tick` or an exhausted counter. |
| `IllegalInEval` | [FWD-03](constitution.md#law-fwd-03) for an invalid alias target or static cycle, [FWD-04](constitution.md#law-fwd-04) for a cycle of completed alias links. [FORMAL-08](constitution.md#law-formal-08) for conflicting definitions under one declaration identity and specific host-built forms, including misplaced `meta` ([CR-1](constitution.md#law-cr-1)), invalid collectors ([VAR-02](constitution.md#law-var-02)) and singleton sequence patterns ([PAT-06](constitution.md#law-pat-06)). |
| `DemandCycle` | [NEED-09](constitution.md#law-need-09) for a cycle of active demands. Compare property re-entry under [PROP-09](constitution.md#law-prop-09). See [NEED-10](constitution.md#law-need-10) for cell re-entry, [CR-2](constitution.md#law-cr-2) for route selection, [CR-16](constitution.md#law-cr-16) for projection and [FWD-04](constitution.md#law-fwd-04) for an active alias. |
| `EvaluationDepthExceeded` | [RUN-03](constitution.md#law-run-03) for the C# invocation depth limit. See [HO-05](constitution.md#law-ho-05) for runaway recursion. |
| `EvaluationStackExhausted` | [RUN-03](constitution.md#law-run-03) for the host stack check, which can stop evaluation earlier. See [HO-05](constitution.md#law-ho-05) for runaway recursion. |
| `StaticStructureLimitExceeded` | [RUN-03](constitution.md#law-run-03) for the limits of static structure analysis. A limit that the initial checks of a loading branch reach refuses the program, even if no call selects the branch ([MOD-10](constitution.md#law-mod-10)). A limit reached when a required branch is materialized gives `EvalFailure` ([RUN-04](constitution.md#law-run-04)). |
| `BadOpenForm` | [MOD-02](constitution.md#law-mod-02) for invalid target syntax, including the head of a dotted path. See [SUP-05](constitution.md#law-sup-05) for a spread, [SUP-07](constitution.md#law-sup-07) for a capture, [MOD-04](constitution.md#law-mod-04) for an ordinary call, [SYN-06](constitution.md#law-syn-06) for a grouped string and [SYN-13](constitution.md#law-syn-13) for `Load` versus `load`. |
| `UnresolvedOpenTarget` | [MOD-03](constitution.md#law-mod-03) for a target that cannot resolve, including a missing public step. [FWD-03](constitution.md#law-fwd-03) for an alias that depends on an `open`, [RES-08](constitution.md#law-res-08) for a branch-only member and [MOD-07](constitution.md#law-mod-07) for `load` as the head. [MOD-11](constitution.md#law-mod-11) identifies the module for a static error in imported text. |
| `UnreachableClauseAfterCatchAll`, `DeconstructionCountMismatch` | Forwarded module warnings retain their own related location under [MOD-11](constitution.md#law-mod-11). Warnings permit evaluation under [RUN-04](constitution.md#law-run-04). |
| `InvalidLoadedSource` | [MOD-11](constitution.md#law-mod-11) for a failed module parse. The caller's directive is primary. The module URL, first error and available module span are related. |
| `ReservedLoadBinding` | [MOD-07](constitution.md#law-mod-07) reserves the name. For imported text [MOD-11](constitution.md#law-mod-11) preserves this classification over ordinary syntax errors while relating the first reported error. |
| `ModuleNestingTooDeep` | [MOD-11](constitution.md#law-mod-11) gives a parser nesting refusal precedence. A failed parse still identifies the module and first error. |
| `InvalidGraceMarker` | [PAR-06](constitution.md#law-par-06) for a marked name that is not one of its owner's own inferred parameters. In a deferred unit [MOD-10](constitution.md#law-mod-10) reports the error before selection only if the reason is fixed too. On an opened name the marker waits if a module may take away its last provider or make an enclosing algorithm infer the name. A possible change of provider alone does not delay it. See [DOT-06](constitution.md#law-dot-06) for dot edges and [SYN-12](constitution.md#law-syn-12) for a detached marker or one on a compound expression. [MOD-11](constitution.md#law-mod-11) identifies the module for a static error in imported text. |
| `SelfDependentInferredParameters`, `OpenTargetIsParameter`, `UnboundLoadReference` | [MOD-11](constitution.md#law-mod-11) identifies the innermost module for name and signature errors, with no position inside it. |
| `SingletonSequencePattern`, `InvalidCollectingBinding`, `UnforwardableParameter`, `UnforwardableCallable`, `UnliftableClauseFamily`, `OutputSpreadReferenceNeedsCall`, `OutputSpreadMarkerOnAlias` | [MOD-11](constitution.md#law-mod-11) names the module for resolution errors in imported text. A failure during parsing instead follows the module parse rule. |
| `ParameterPropertyCollision`, `IllegalInOpen`, `ExplicitParametersRequireOutput` | [MOD-11](constitution.md#law-mod-11) names the module for validation of an imported declaration, open provider or inferred output. |
| `DeferredBranchForwardsEnclosingParameter` | [MOD-10](constitution.md#law-mod-10) for a refusal on selection. [MOD-11](constitution.md#law-mod-11) identifies the module containing the branch when imported. |
| `LoadCycle` | [MOD-11](constitution.md#law-mod-11) for a cycle closed by an eager import or a required branch. [MOD-10](constitution.md#law-mod-10) also covers re-entry from a downloader's execution context into an unloaded branch of the same parsed program during a deferred load. |
| `LoadFetchFailed` | [MOD-11](constitution.md#law-mod-11) for a failed fetch. [RUN-04](constitution.md#law-run-04) distinguishes initial loading from failure at materialization. See [MOD-10](constitution.md#law-mod-10) for the fetch that waits for branch selection. |

## VAL — Value model: kinds, canonical forms, value boundaries and counts

- **[VAL-01](constitution.md#law-val-01)** Every value is exactly one of six kinds, and kinds never convert
- **[VAL-02](constitution.md#law-val-02)** Strings are opaque scalar values with exact equality, produced only by literals, `.string` and the host
- **[VAL-03](constitution.md#law-val-03)** Sequences are canonical: there is no one-item sequence
- **[VAL-04](constitution.md#law-val-04)** `()` is a real value, never an absence and never an identity
- **[VAL-05](constitution.md#law-val-05)** An output-less algorithm is a container, not a value: "no output" is never the empty value
- **[VAL-06](constitution.md#law-val-06)** Every value boundary delivers exactly one value
- **[VAL-07](constitution.md#law-val-07)** Output rows are an item supply, not a value boundary
- **[VAL-08](constitution.md#law-val-08)** Element count, supplied items and emitted count are distinct measures
- **[VAL-09](constitution.md#law-val-09)** Values carry no provenance
- **[VAL-10](constitution.md#law-val-10)** Failures are outside the value domain and cannot be caught
- **[VAL-11](constitution.md#law-val-11)** A numeric datum carries value and representation: equality ignores representation, observers may not *(C#-only)*
- **[VAL-12](constitution.md#law-val-12)** (retired: string interpolation was removed, STR-03)

## SEQ — Sequences, lists, and selection

- **[SEQ-01](constitution.md#law-seq-01)** A list is a second collection kind whose own boundary is never normalized
- **[SEQ-02](constitution.md#law-seq-02)** A list literal completes its items in written order and yields one exact list
- **[SEQ-03](constitution.md#law-seq-03)** Collections are opened only by explicit openers, one boundary at a time: the kind-blind openers open both kinds alike, and a structural pattern opens only its own kind
- **[SEQ-04](constitution.md#law-seq-04)** Selection chooses stored values and never opens them
- **[SEQ-05](constitution.md#law-seq-05)** Selection positions are the target's zero-based one-level positions, and a missing position is an error

## SUP — Item supply: slots, spread, and capture

- **[SUP-01](constitution.md#law-sup-01)** A supply is built slot by slot: each non-spread slot supplies exactly one item, each spread slot supplies its spread items
- **[SUP-02](constitution.md#law-sup-02)** Spread supplies one item per immediate position, including one for a scalar. An argument view spreads only into argument or selector cells
- **[SUP-03](constitution.md#law-sup-03)** How receivers use spread items
- **[SUP-04](constitution.md#law-sup-04)** Stacked spread is composition through capture, never recursive flattening: `E**` means `(E*)*`
- **[SUP-05](constitution.md#law-sup-05)** A spread is a slot-level construct, not a value: legal only as a whole slot, as a spread operand, or as the fluent receiver *(C#-only)*
- **[SUP-06](constitution.md#law-sup-06)** Capture turns a supply into one canonical value: `()` for no items, the item itself for one, one sequence for several
- **[SUP-07](constitution.md#law-sup-07)** A capture is a value, never an algorithm identity: no callable, no structural members, no open target
- **[SUP-08](constitution.md#law-sup-08)** A declaration's output-spreading marker changes no algorithm: every eligible call that resolves statically to a marked declaration is elaborated as its written-`*` counterpart *(C#-only)*

## CALL — Calls, argument binding, and parameters

- **[CALL-01](constitution.md#law-call-01)** Only the selected callee's signature governs a call
- **[CALL-02](constitution.md#law-call-02)** How a user call binds the caller's supply
- **[CALL-03](constitution.md#law-call-03)** A builtin forms its supply like every call and decides which supplied cells it demands and in what order
- **[CALL-04](constitution.md#law-call-04)** Arity counts supplied items, and a fixed parameter binds its item unchanged in every call form
- **[CALL-05](constitution.md#law-call-05)** A zero-argument value demand is accepted exactly when an ordinary zero-argument call can bind the callable
- **[CALL-06](constitution.md#law-call-06)** Reading, sharing and invoking a supplied argument
- **[PAR-01](constitution.md#law-par-01)** A parameter binds on the value channel, the algorithm channel, or both, and owns its name on every channel
- **[PAR-02](constitution.md#law-par-02)** (retired: merged into RES-07)
- **[PAR-03](constitution.md#law-par-03)** A promoted free name belongs to the outermost inferring level whose own rows use it *(C#-only: source inference and row analysis)*
- **[PAR-04](constitution.md#law-par-04)** An explicit parameter list is closed for its own level: nothing is inferred there, and forwarding never adds a parameter to it *(C#-only)*
- **[PAR-05](constitution.md#law-par-05)** An inferred signature lists the level's own names by first semantic occurrence, followed by the names it forwards *(C#-only)*
- **[PAR-06](constitution.md#law-par-06)** Grace `~` moves the OWN inferred parameters of the owner whose rows contain it; saturation is never an error *(C#-only)*
- **[PAR-07](constitution.md#law-par-07)** In a formula, a value-role reference to a callable that requires supplied arguments becomes a call that forwards the parameter bindings its site already sees; automatic forwarding never changes what an existing name refers to *(C#-only: source elaboration and rewriting)*
- **[PAR-08](constitution.md#law-par-08)** Inferred signatures are selected jointly before any rewrite: a recursive inference that settles completes, and only a group with no unique grounded settled answer is refused *(C#-only)*

## NEED — Call by need: supplied computations, demand and transport

- **[NEED-01](constitution.md#law-need-01)** Supply computations in the caller environment
- **[NEED-02](constitution.md#law-need-02)** One immutable completed VALUE outcome
- **[NEED-03](constitution.md#law-need-03)** Executed demands determine effects
- **[NEED-04](constitution.md#law-need-04)** Ordered pattern inspection and shared clause supply
- **[NEED-05](constitution.md#law-need-05)** Whole-source validation, then runtime demand phases
- **[NEED-06](constitution.md#law-need-06)** CALLABLE projection and fresh invocation
- **[NEED-07](constitution.md#law-need-07)** Selective reads of a retained collector (`count`, `first`, `last`, `take`, postfix selection) and whole reads that build the list
- **[NEED-08](constitution.md#law-need-08)** Forwarding transfers supplies
- **[NEED-09](constitution.md#law-need-09)** Single flight, cycles, cancellation and resources
- **[NEED-10](constitution.md#law-need-10)** Retained ownership and separate property cache

## REF — Call references: `meta`, `Invoke`, `Arguments`, `Algorithm`

- **[CR-1](constitution.md#law-cr-1)** META is a binder capability
- **[CR-2](constitution.md#law-cr-2)** Written-order, inert capture
- **[CR-3](constitution.md#law-cr-3)** The supplied call cell identifies the invocation plan
- **[CR-4](constitution.md#law-cr-4)** The reference value
- **[CR-5](constitution.md#law-cr-5)** `R.Invoke()` calls afresh with the plan's shared supply
- **[CR-6](constitution.md#law-cr-6)** Call references stay within their run
- **[CR-7](constitution.md#law-cr-7)** Plan retention is decided once and is unobservable *(C#-only)*
- **[CR-8](constitution.md#law-cr-8)** Obtaining the `R.Arguments` view does not read its supply
- **[CR-9](constitution.md#law-cr-9)** The view's supply and loop-step timing
- **[CR-10](constitution.md#law-cr-10)** Selection and collection builtins on an argument view
- **[CR-11](constitution.md#law-cr-11)** The cell-preserving spread
- **[CR-12](constitution.md#law-cr-12)** Argument views can pass within a run but cannot cross the host boundary
- **[CR-13](constitution.md#law-cr-13)** The callee cell
- **[CR-14](constitution.md#law-cr-14)** The `.Algorithm` intrinsic
- **[CR-15](constitution.md#law-cr-15)** VALUE and CALLABLE share one receiver cell for a supplied `.Algorithm` link
- **[CR-16](constitution.md#law-cr-16)** What obtaining and using `R.Algorithm` does (qualified inertia)
- **[CR-17](constitution.md#law-cr-17)** A builtin may declare META parameters

## VAR — Collecting bindings, deconstruction, and forwarding

- **[VAR-01](constitution.md#law-var-01)** A collecting binding collects exactly its allocated items as one exact list
- **[VAR-02](constitution.md#law-var-02)** One collector per pattern level; fixed positions bind from both ends first and the collector takes the exact middle
- **[VAR-03](constitution.md#law-var-03)** Which bindings retain a known slice and what a whole read demands
- **[VAR-04](constitution.md#law-var-04)** No binder carries supply provenance: binding sees only the supplied items
- **[VAR-05](constitution.md#law-var-05)** Assignment deconstruction is the explicit unpacking receiver
- **[VAR-06](constitution.md#law-var-06)** Deconstruction declares properties of the enclosing algorithm and shares one published right-hand side per owning invocation
- **[FWD-01](constitution.md#law-fwd-01)** The collector round trip `spread(collect(S)) = S`
- **[FWD-02](constitution.md#law-fwd-02)** When a closed lone row forwards and how a synthesized call rebuilds structural patterns *(C#-only)*
- **[FWD-03](constitution.md#law-fwd-03)** Alias eligibility, transparent references and structural carriers
- **[FWD-04](constitution.md#law-fwd-04)** A runtime-target alias takes its callable from one binding cell in its declaring context. An identity of any arity is invoked freshly, absence leaves a value view, and a failure stays a failure

## DOT — Dot syntax: member access, the `.string` intrinsic, and extension calls

- **[DOT-01](constitution.md#law-dot-01)** Selecting a declared member, dot intrinsic or extension
- **[DOT-02](constitution.md#law-dot-02)** Structural-first holds at every level of a chain, and navigation never evaluates an intermediate container's output
- **[DOT-03](constitution.md#law-dot-03)** Extension fallback passes the receiver as the ordinary leading argument: `R.F(args)` ≡ `F(R, args)`
- **[DOT-04](constitution.md#law-dot-04)** The fallback callee is resolved by ordinary callable resolution; a missing member on a known receiver falls back like any other
- **[DOT-05](constitution.md#law-dot-05)** In parameter inference a dot edge contributes receiver, then member (only if the fallback may be selected), then arguments; a closed list checks a certain fallback name *(C#-only)*
- **[DOT-06](constitution.md#law-dot-06)** Grace on a dot edge (`a~.t`, `a.~t`) only reorders inferred parameters; it never changes dispatch *(C#-only)*
- **[DOT-07](constitution.md#law-dot-07)** A fluent receiver `R*.F(args)` is exactly the lexical call `F(R*, args)`; a grouped spread `(R*).F` is a capture receiver; a redundant group is erased
- **[DOT-08](constitution.md#law-dot-08)** The dot-only, zero-parameter `.string` intrinsic
- **[DOT-09](constitution.md#law-dot-09)** A dot expression has at most one callable identity, shared across callable positions

## RES — Name resolution and ownership

- **[RES-01](constitution.md#law-res-01)** The owner walk: the nearest owning scope that declares a name decides
- **[RES-02](constitution.md#law-res-02)** `open` is consulted only after the whole owner walk; an opened name never overrides anything owned
- **[RES-03](constitution.md#law-res-03)** At the deciding open level one provider selects; two or more providers are an error, never a fall-through
- **[RES-04](constitution.md#law-res-04)** A name becomes an implicit parameter only when nothing declares it and no open provides it
- **[RES-05](constitution.md#law-res-05)** A property may not share a name with a parameter of its own or of any enclosing owner
- **[RES-06](constitution.md#law-res-06)** Builtins are ordinary, shadowable prelude bindings: the resolved identity decides, never the spelling or the argument count
- **[RES-07](constitution.md#law-res-07)** A name inside a declaration denotes what its declaration site sees (lexical scoping), never what the caller or opener sees
- **[RES-08](constitution.md#law-res-08)** Visibility selects first. Accessibility checks can give `LocalOnlyProperty` statically or at runtime (K1-08)
- **[RES-09](constitution.md#law-res-09)** One resolution for every layer, position and execution path
- **[RES-10](constitution.md#law-res-10)** Declaration order within a scope is not observable

## MOD — The `open` declaration, `load`, and modules

- **[MOD-01](constitution.md#law-mod-01)** An algorithm has at most one `open` declaration, written before its properties and output rows, with one comma-separated target list *(C#-only)*
- **[MOD-02](constitution.md#law-mod-02)** An open target names an algorithm, never a value: a name, an argumentless dotted path, a brace block, or a module
- **[MOD-03](constitution.md#law-mod-03)** Open targets resolve statically: the head through the owner walk and the direct chain, dotted steps through public members, and every written target must resolve
- **[MOD-04](constitution.md#law-mod-04)** An open provider must need no call, and opening it neither activates nor evaluates it
- **[MOD-05](constitution.md#law-mod-05)** `open` provides exactly the provider's own public members, and only to the opening body and its nested scopes
- **[MOD-06](constitution.md#law-mod-06)** Definition sites of named providers and the separate scope of inline `open` targets
- **[MOD-07](constitution.md#law-mod-07)** `load('url')` splices a separately parsed module and leaves other syntax intact. `open 'url'` means `open load('url')` *(C#-only)*
- **[MOD-08](constitution.md#law-mod-08)** A module has hygiene of its own: its free names resolve against the module itself and the prelude, never at the load site
- **[MOD-09](constitution.md#law-mod-09)** One module per canonical URL per compiled program: every load and every open of it is the same declaration *(C#-only: acquisition, URL handling, identity assignment and splice charges)*
- **[MOD-10](constitution.md#law-mod-10)** In a branch that owns a `load`, parser errors and fixed verdicts precede selection. Other checks wait for materialization *(C#-only)*
- **[MOD-11](constitution.md#law-mod-11)** A missing module supplies no value. Eager refusal blocks evaluation and deferred refusal ends the run when the unit is required *(C#-only)*

## PROP — Properties: declarations, demand, and one value per binding per owning invocation

- **[PROP-01](constitution.md#law-prop-01)** Each name is bound once per algorithm; a property is never redefined or reassigned
- **[PROP-02](constitution.md#law-prop-02)** A declaration evaluates nothing: a property body runs only when demanded
- **[PROP-03](constitution.md#law-prop-03)** (retired: merged into RES-10)
- **[PROP-04](constitution.md#law-prop-04)** A property accepting zero arguments can publish one result per binding in each owning invocation, or once per run where no call owns it
- **[PROP-05](constitution.md#law-prop-05)** How a property's value is consumed never causes its body to run again
- **[PROP-06](constitution.md#law-prop-06)** Only property-style reads reuse the entry: an explicit call invokes afresh and never reads or replaces it, a zero-supply call may only establish an empty one, and freshness is local
- **[PROP-07](constitution.md#law-prop-07)** Cache identity is the resolved binding, never the spelling or the access path
- **[PROP-08](constitution.md#law-prop-08)** Storage follows the declaring binding and its owning invocation: every actual call of an owner has fresh inner bindings, reads in one call share them, and an exported binding no call owns is one value per run; exposure decides accessibility and cache scope
- **[PROP-09](constitution.md#law-prop-09)** A binding's entry is created only by its outermost evaluation, and only if it succeeds; the entry is final for the run

## BOOLCMP — Booleans, truth, comparison chains, and builtin `if`

- **[BOOL-01](constitution.md#law-bool-01)** `true`/`false` are a scalar kind of their own, written only as reserved literals, with no Boolean-specific structural rules
- **[BOOL-02](constitution.md#law-bool-02)** Only a Boolean has a truth value
- **[BOOL-03](constitution.md#law-bool-03)** A Boolean is never a number: no numeric projection, no implicit conversion
- **[BOOL-04](constitution.md#law-bool-04)** `and` and `or` evaluate their right operand only when their Boolean left operand does not decide; `xor` evaluates both operands, left to right, before validating either; `not` takes one Boolean
- **[BOOL-05](constitution.md#law-bool-05)** Builtin `if` demands its Boolean condition first, then exactly the selected branch; the unselected branch is never demanded
- **[CMP-01](constitution.md#law-cmp-01)** The six comparison operators form one chain of adjacent links; a chain is one Boolean, `true` iff every link holds; parentheses end a chain
- **[CMP-02](constitution.md#law-cmp-02)** A chain evaluates every operand exactly once, left to right and incrementally; a `false` link never stops it; the first error does
- **[CMP-03](constitution.md#law-cmp-03)** `==` and `!=` are total, kind-exact structural equality over every value
- **[CMP-04](constitution.md#law-cmp-04)** Ordering (`<`, `>`, `<=`, `>=`) is defined only between numeric scalars
- **[CMP-05](constitution.md#law-cmp-05)** On the Decimal128 runtime tier, numeric equality is value equality — representation is not part of it — while ordering is IEEE *(C#-only)*

## OP — Operators and numerics

- **[OP-01](constitution.md#law-op-01)** Operators group by one fixed precedence ladder; `^` is right-associative and binds tighter than prefix minus *(C#-only)*
- **[OP-02](constitution.md#law-op-02)** Prefix `not` sits between the logical operators and the comparisons, and is never silently regrouped *(C#-only)*
- **[OP-03](constitution.md#law-op-03)** Arithmetic operators evaluate operands in source order before checking their kinds
- **[OP-04](constitution.md#law-op-04)** Arithmetic operators and Math functions take numeric scalars only: no vectorization, no identity element, no concatenation, no coercion
- **[OP-05](constitution.md#law-op-05)** A number is a 34-digit decimal floating-point value, and every arithmetic result is rounded once *(C#-only)*
- **[OP-06](constitution.md#law-op-06)** Division, `div` and `mod` by an evaluated zero-valued divisor is an error, never an IEEE infinity or NaN
- **[OP-07](constitution.md#law-op-07)** Special values are numbers, overflow gives signed infinity and logarithms invert exact integral powers *(C#-only)*
- **[OP-08](constitution.md#law-op-08)** `div` truncates the exact quotient toward zero, and `mod` is the matching remainder
- **[OP-09](constitution.md#law-op-09)** `^`, `pow` and `Math.Pow` are one operation; a zero base with any negative exponent is an error
- **[OP-10](constitution.md#law-op-10)** Numeric literals round to Decimal128 before the overflow and underflow checks *(C#-only)*
- **[OP-11](constitution.md#law-op-11)** A Math member and its prelude alias expose one native function through distinct bindings *(C#-only)*
- **[OP-12](constitution.md#law-op-12)** `avg` is the correctly rounded exact mean, independent of element order *(C#-only)*
- **[OP-13](constitution.md#law-op-13)** `min`/`max` are IEEE minimum/maximum: they return an input element, propagate NaN, and order the two zeros by sign *(C#-only)*
- **[OP-14](constitution.md#law-op-14)** `.string` renders a number as its canonical positional text; quantum, sign and specials are part of that string value *(C#-only)*

## ALGHO — Algorithms and the higher-order channel

- **[ALG-01](constitution.md#law-alg-01)** A brace block is a scope-owning algorithm in every expression position
- **[ALG-02](constitution.md#law-alg-02)** Algorithms are not values: only naming forms reach the algorithm channel, and no value is ever callable
- **[ALG-03](constitution.md#law-alg-03)** (retired: merged into SUP-07)
- **[ALG-04](constitution.md#law-alg-04)** (retired: merged into SYN-06) *(C#-only)*
- **[ALG-05](constitution.md#law-alg-05)** Trailing-brace call: `F{…}` is exactly `F({…})` *(C#-only)*
- **[ALG-06](constitution.md#law-alg-06)** (retired: merged into DOT-09)
- **[ALG-07](constitution.md#law-alg-07)** Callable identity includes the written declaration and every activation on its declaring chain
- **[ALG-08](constitution.md#law-alg-08)** (retired: merged into RES-07)
- **[ALG-09](constitution.md#law-alg-09)** (retired: merged into VAL-05)
- **[ALG-10](constitution.md#law-alg-10)** Consumer-directed observation: a name resolves to one binding, and its consumer decides what to observe
- **[HO-01](constitution.md#law-ho-01)** A callable passed by name is the same callable at the receiver
- **[HO-02](constitution.md#law-ho-02)** The callback law: ordinary calls over ready values and an eager `reduce`
- **[HO-03](constitution.md#law-ho-03)** A callback returns its ordinary call result: `map` stores it as one element, `reduce` passes it as the next accumulator; `filter` needs a Boolean
- **[HO-04](constitution.md#law-ho-04)** Forwarding preserves the algorithm channel: invoking slots call the named callable, value slots read its value
- **[HO-05](constitution.md#law-ho-05)** Recursion is by name, and every call is a fresh activation whose parameters shadow inherited bindings

## COLL — Collection builtins: one collection argument, one-level view, exact-list results

- **[COLL-01](constitution.md#law-coll-01)** Each builtin has exactly one signature and one behavior contract; none is overloaded by the kind of its input
- **[COLL-02](constitution.md#law-coll-02)** A collection builtin binds exactly one `collection` argument plus fixed controls; argument boundaries are never altered before binding
- **[COLL-03](constitution.md#law-coll-03)** The bound collection is read through ONE post-binding level; `count` counts exactly those items
- **[COLL-04](constitution.md#law-coll-04)** Collection stages finish their ordinary results in order
- **[COLL-05](constitution.md#law-coll-05)** Numeric collection builtins accept only single numbers; the empty-collection policy is fixed per builtin
- **[COLL-06](constitution.md#law-coll-06)** Aggregates and sorts are defined over the viewed numbers: `order` sorts ascending, `orderDesc` sorts descending, and both keep equal numbers in input order
- **[COLL-07](constitution.md#law-coll-07)** `contains` tests membership and `distinct` keeps first representatives at the top level
- **[COLL-08](constitution.md#law-coll-08)** `take`/`skip` split the view at a whole-number count and saturate at both ends
- **[COLL-09](constitution.md#law-coll-09)** `range(start, stop)` is the inclusive run of integers in either direction, as one exact list
- **[COLL-10](constitution.md#law-coll-10)** `atoms` is the only recursive flattener and always returns one exact list of numbers

## PAT — Clause families and parameter patterns

- **[PAT-01](constitution.md#law-pat-01)** A same-name clause group is classified as a whole: one literal-free binder/group clause is an ordinary algorithm, anything else is a clause family
- **[PAT-02](constitution.md#law-pat-02)** A family call selects the first matching clause in written order; no match is NoMatchingBranch
- **[PAT-03](constitution.md#law-pat-03)** A family has one outer call interface: every clause takes the same number of argument slots and writes the same number of output rows
- **[PAT-04](constitution.md#law-pat-04)** A clause head is the complete input specification of its branch
- **[PAT-05](constitution.md#law-pat-05)** A literal pattern matches only an equal value of its own kind
- **[PAT-06](constitution.md#law-pat-06)** Structural pattern delimiters select the value kind they destructure: a parenthesized pattern matches sequence values only, a bracketed pattern list values only, and a one-item sequence pattern is invalid
- **[PAT-07](constitution.md#law-pat-07)** A clause family demands what its attempted patterns inspect and its selected body reads. Binders keep both channels of their cells
- **[PAT-08](constitution.md#law-pat-08)** An ordinary structural parameter pattern consumes one argument and opens that argument's value exactly one level, through its own kind
- **[PAT-09](constitution.md#law-pat-09)** A repeated name is a compatibility constraint over independently supplied arguments, never a merge or a rebinding
- **[PAT-10](constitution.md#law-pat-10)** A pattern list is inspected in written order after its cardinality check, and the first failure or conflict that inspection meets is reported
- **[PAT-11](constitution.md#law-pat-11)** Passing, invoking and reading a clause family

## LOOP — `repeat` and `while`: stepping an explicit multi-slot state

- **[LOOP-01](constitution.md#law-loop-01)** The initial state is one state slot per supplied argument of the captured step call
- **[LOOP-02](constitution.md#law-loop-02)** Each round uses ordinary binding and dispatch on the current state
- **[LOOP-03](constitution.md#law-loop-03)** The step's emitted row supply becomes the next state; patterns bind, they never produce
- **[LOOP-04](constitution.md#law-loop-04)** (retired: merged into LOOP-03) *(C#-only)*
- **[LOOP-05](constitution.md#law-loop-05)** `repeat` invokes the step exactly `count` times, and `count` is a non-negative whole number *(C#-only: non-integral count rejection)*
- **[LOOP-06](constitution.md#law-loop-06)** `while` reads its continuation flag first: the last effective output item is a Boolean flag, and `false` returns the state that entered the round
- **[LOOP-07](constitution.md#law-loop-07)** The loop result is ONE value: the canonical capture of the final state's slots, one item at every receiver
- **[LOOP-08](constitution.md#law-loop-08)** A loop step is an ordinary callable invoked over the current state supply

## SYN — Syntax and layout: vocabulary, rows, delimiters, separators, lines, and markers

- **[SYN-01](constitution.md#law-syn-01)** Exactly ten words are keywords. Names are exact and source cannot declare `load` *(C#-only)*
- **[SYN-02](constitution.md#law-syn-02)** Literal forms: unsigned decimal numbers, raw single-quoted strings, and the two Boolean keywords *(C#-only)*
- **[SYN-03](constitution.md#law-syn-03)** The lexer skips Unicode White_Space between tokens. The grammar ignores comments and only LF ends a line *(C#-only)*
- **[SYN-04](constitution.md#law-syn-04)** An algorithm body is a set of declarations plus an ordered list of output rows; there is no output keyword
- **[SYN-05](constitution.md#law-syn-05)** Only a brace block (and the root) creates a scope; parentheses group and capture, brackets build lists, and indentation means nothing
- **[SYN-06](constitution.md#law-syn-06)** A valid one-slot, non-spread expression group IS its content (`E ≡ (E) ≡ ((E))`) *(C#-only)*
- **[SYN-07](constitution.md#law-syn-07)** On one physical line only a comma separates slots; a newline separates slots only where a list is open across lines; `;` is not KatLang syntax *(C#-only)*
- **[SYN-08](constitution.md#law-syn-08)** Grammar role has priority across physical newlines *(C#-only)*
- **[SYN-09](constitution.md#law-syn-09)** A call is written only as a same-line `(` or `{` after a callable name or argumentless dot edge; juxtaposition never calls and never multiplies *(C#-only)*
- **[SYN-10](constitution.md#law-syn-10)** Declarations are line-anchored: each begins a line, its head never spans lines, and a head is never an operand *(C#-only)*
- **[SYN-11](constitution.md#law-syn-11)** Star roles are syntactic; a line-final star is classified by attachment *(C#-only)*
- **[SYN-12](constitution.md#law-syn-12)** Markers and special prefix roles require attachment; binary operators retain ordinary spacing *(C#-only)*
- **[SYN-13](constitution.md#law-syn-13)** The grammar never consults meaning: no parse depends on arity, values, types, name resolution, or callee spelling, except MOD-07's `load(...)` open-target form check *(C#-only)*
- **[SYN-14](constitution.md#law-syn-14)** Parser recovery for diagnostics and editor analysis *(C#-only)*
- **[SYN-15](constitution.md#law-syn-15)** A string has one spelling, raw single-quoted text; a double quote is the targeted front-end error `UnsupportedDoubleQuotedString` *(C#-only)*

## RUN — Runtime transparency, evaluation outcome, host policy, and seeded randomness

- **[RUN-01](constitution.md#law-run-01)** The meaning of a program is independent of the execution route *(C#-only)*
- **[RUN-02](constitution.md#law-run-02)** The run is the unit of evaluation state
- **[RUN-03](constitution.md#law-run-03)** Runtime protection is host policy: it may stop a run, never redefine it
- **[RUN-04](constitution.md#law-run-04)** Initial front-end errors block evaluation. Deferred errors stop the run at materialization. Recovery gives malformed text no meaning *(C#-only)*
- **[RUN-05](constitution.md#law-run-05)** Host operations are prelude members. Each call checks whole arguments in order before invoking the host once *(C#-only)*
- **[RUN-06](constitution.md#law-run-06)** Rendering affects only presentation. Automatic display reads follow output export and can fail the run *(C#-only)*
- **[RUN-07](constitution.md#law-run-07)** The first failure in evaluation order ends the run without partial output (timing and error kinds)
- **[RUN-08](constitution.md#law-run-08)** Evaluation is strict except at a closed set of demand points, and "exactly once" has enumerated exceptions
- **[RUN-09](constitution.md#law-run-09)** `tick()` counts actual executions: one counter per run, advanced only when the primitive executes
- **[RAND-01](constitution.md#law-rand-01)** One run-scoped random stream, consumed exactly where evaluation executes a random call *(C#-only)*
- **[RAND-02](constitution.md#law-rand-02)** A seed is host configuration: it reproduces the stream, never memoizes, and has no source syntax *(C#-only)*
- **[RAND-03](constitution.md#law-rand-03)** `random` and `randomInt` check each bound in turn before checking the half-open interval and drawing *(C#-only)*

## FORMAL — Lean/C# correspondence: authority, model coverage, and what is proved

- **[FORMAL-01](constitution.md#law-formal-01)** `lean/KatLang.lean` is the normative semantics of every construct it models
- **[FORMAL-02](constitution.md#law-formal-02)** Lean models the elaborated core; surface syntax and front-end elaboration are C#-only, and both sides run the same elaborated program
- **[FORMAL-03](constitution.md#law-formal-03)** Everything outside the Lean model is C#-only by design and must extend the modeled core conservatively *(C#-only)*
- **[FORMAL-04](constitution.md#law-formal-04)** Numerics are two-tier: Lean's `Int` laws bind C# on the common exact integer subdomain, and Decimal128-only behavior has no Lean witness
- **[FORMAL-05](constitution.md#law-formal-05)** Counted evaluation is the one meaning of an expression; plain evaluation is its value projection
- **[FORMAL-06](constitution.md#law-formal-06)** Lean/C# agreement is defined on the neutral observation: structure, emitted count, and innermost error kind
- **[FORMAL-07](constitution.md#law-formal-07)** Proofs cover total helpers and operation-level laws of the fuel-indexed evaluator core; whole-program evaluation is checked executably on bounded corpora
- **[FORMAL-08](constitution.md#law-formal-08)** The constitution is stated over the source-reachable elaborated core; host-built shapes outside it are not constitutional
