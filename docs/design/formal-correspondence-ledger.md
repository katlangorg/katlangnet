# Formal correspondence ledger

The one tracked status of what is proved, about what. Older labels (R4, R6, CF-4, R7, FG-H1) are kept only where they name a
live claim. A theorem name is not a proof of a broader claim, and a stale paragraph is not evidence that a theorem is missing:
read the statement. No other document restates a row's status: it links here.

The dated change log and the former E-18 row are in git, last present in commit `fa6287b8` (`git show fa6287b8:docs/design/formal-correspondence-ledger.md`). The former rows E-31 and R-1 are in git, last present in commit `8483ed50`; § Retired frozen claims lists the laws retired with them (2026-12-13).

**Evidence categories.** *Production Lean*: a kernel theorem about the definitions of `lean/KatLang.lean`, with its production
instance discharged. *Conditional*: a kernel theorem whose named premises are not all discharged for production. *Reference
kernel*: a kernel theorem about `KatLangArityLaws/SignatureCompletion.lean`, a front-end model, not the evaluator and not C#.
*Guard*: an executable Lean check. *C# differential*: native code compared with Lean on a stated finite corpus. *C# test*:
native tests with no Lean counterpart. *Source*: inspection only. *Open*: well specified and unproved. § E-18 also uses
*Static model*: a kernel theorem, or a kernel-checked verdict, about the static selection model of member exposure (`lean/KatLang.lean`
§ Static exposure, with its source domain in `KatLangArityLaws/NavigationSourceDomain.lean`); like the reference kernel it is a model, not
the evaluator and not C#. *Executable specification*: a normative Lean function whose answer C# must compute, THE EXPOSURE JUDGMENT
`deriveExposure` (Q-59); its agreement with C# is a finite comparison.

**The boundary.** A Lean theorem is about Lean. Agreement with C# is finite executable evidence. There is NO machine-checked
bridge from any C# source to any Lean term in this repository: no extraction, no formal C# semantics, no translator. Every row
that reaches C# is therefore tested correspondence over a trusted boundary. Universal verification of the C# compiler and
runtime is not established and is not claimed by anything here.

## Rust one-level binder

**Evidence category for RS-1 through RS-8 — extracted Rust model.** Lean checks the
[generated definitions](../../rust/proofs/Generated/KatlangKernel.lean) against the live
[KatLang definitions](https://github.com/katlangorg/katlangnet/blob/c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5/lean/KatLang.lean#L8152)
and [binder laws](https://github.com/katlangorg/katlangnet/blob/c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5/lean/KatLangArityLaws.lean#L4374)
at `c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5`. The [Rust entries](../../rust/katlang-kernel/src/binder.rs)
in `katlang_kernel::binder` have the corresponding names under `katlang_kernel.binder`
in Lean. The links in the table give the formal statements in namespace `RustBinder`.

**Domain shared by the rows.** A [level](../../rust/proofs/Relations/Level.lean) is a list of
`NeedPattern`s represented by a slice of their immediate tags, in order. Only `.bind _ true`
collects. Normal, META, literal, list, sequence and unpacking positions each count once.
`Valid` means at most one collector here. Let `n` be any `Usize`, read as a natural number
in KatLang. A [decision](../../rust/proofs/Relations/Gate.lean) uses ordinary mode or a single
clause attempt. A [source](../../rust/proofs/Relations/Sources.lean) selects an index or a
half-open interval in the original supply. Each stated Rust return includes an outer
Aeneas `.ok`, ruling out `fail` and `div`. An inner Rust error is an ordinary return.

| Id | Definition and exact claims | Premises and conclusions |
| --- | --- | --- |
| RS-1 | [`total`, `none_fixed`, `some_collects`, `validate`, `every_slice`](../../rust/proofs/Proofs/Layout.lean) · `Layout.new` and its generated loop | A total WP gives an `.ok` witness satisfying the postcondition. An absent collector index implies zero collectors, a present index lies in the level and implies a positive count. For every represented level the scan returns a layout with the exact length, `needMinimumSuppliedSlots` and first collector index iff valid. Otherwise it returns `Err MultipleCollectors`. Every tag slice represents some level. The shrinking suffix and slice bound discharge termination and each increment. |
| RS-2 | [`signature_bridge`, `parameter_level`, `fixed_gate`, `collecting_gate`, `signature_gate`](../../rust/proofs/Proofs/Count.lean#L33) · live specifications | Mapping a signature through capture and `NeedPattern.ofParameter` preserves tags, collector count, required normal count (including META) and collector index. For every natural count, `needAcceptsCardinality` tests equality to the level length without a collector and the minimum lower bound with one. On the capture level it equals `CallableSignature.acceptsItemCount`. With at most one current-level collecting capture, the parameter level is valid and its minimum is `ParameterPattern.minimumSuppliedSlots` by `binder_minimum_is_the_signature_minimum`. |
| RS-3 | [`accepts_eq`, `level_count`, `signature_count`, `parameter_count`](../../rust/proofs/Proofs/Count.lean#L89) · `Layout.minimum`, `Layout.accepts` | On a describing layout, acceptance equals `needAcceptsCardinality` for every `n`. Construction from any valid represented level gives that answer and its exact minimum. For signatures with `hasAtMostOneCollecting` the two answers are `requiredNormalParameterCount` and `acceptsItemCount`, regardless of names. For parameter lists with `signatureViolation? = none`, admission gives the collector bound and the answers use the parameter minimum and live patterned gate. |
| RS-4 | [`allocate_eq`, `plan_checked`, `plan_total`, `plan_valid`](../../rust/proofs/Proofs/Gate.lean) · `Layout.allocate`, `plan_level` | A describing layout gives exactly `Decides` in either mode. Acceptance yields a plan with the level length, collector index and width `n - minimum` after establishing the lower bound. Refusal yields `ArityMismatch minimum n` or `NoMatch` respectively. The combined entry validates first, returns the separate layout error on invalid levels, and completes on **all** slices, counts and modes. |
| RS-5 | [`gate_eq`, `production_gate`, `rejected`](../../rust/proofs/Proofs/Gate.lean#L71) · `plan_level` interpreted in the live gates | For any monad with KatLang errors, interpreting a correct decision equals `NeedBinder.cardinalityGate` if the continuation returns the accepted action on every allocating plan. The combined entry on valid levels specializes to `needCardinalityGate` for any accepted `EvalM` action. On refusal, **every** plan continuation and initial state give the same untouched state and either `Error.arityMismatch` with both exact counts or a successful `none`. No accepted continuation is needed on that path. |
| RS-6 | [`outside`, `source_at`, `source_agrees`, `level_sources`](../../rust/proofs/Proofs/Sources.lean#L30) · `Plan.source` | Any index at or beyond the stored length returns `none`. On an allocating plan for a representable supply, every earlier index gives a bounded source. With no collector or before it, position `i` takes cell `i`. At collector `c` it takes `[c,c+w)`, then cell `i+w-1` for each later position, where `w = n+1-length` in **Nat**. Machine operations subtract before adding. Each located source reads as `needSourceAt`. Querying all positions for any corresponding list equals `needLevelSources`, with exactly the ordered prefix, possibly empty slice and suffix, no missing cells and flattened items equal to the original list. Uses `need_level_sources_without_collector`, `need_level_sources_around_the_collector` and `need_level_sources_conserve_the_supply`. |
| RS-7 | [`accepted_plan`, `allocation`, `gate_and_sources`, `bind_level`](../../rust/proofs/Proofs/Composition.lean#L19) · `plan_level` followed by `Plan.source` | On acceptance one returned plan satisfies RS-6 simultaneously for every machine index, including counts without a materialized list. For either outcome on a valid level, given already formed cells of length `n`, interpreting the entry with any source continuation equals the generic gate applied to that continuation on the live sources. For natural-number addresses, arbitrary channels, repeated names and binding state, using the live `bindNeedSources` continuation gives exactly `bindNeedLevel` by `KatLang.BinderCore.bindNeedLevel_eq`. |
| RS-8 | [`structural_heads`, `collecting_minimum_arity`, `zero_rejections`, `invalid_layout`, `lone_collector`](../../rust/proofs/Proofs/Witnesses.lean) · represented witnesses | Structural parameter children stay inside their tag. A clause's outer sequence maps its elements through `NeedPattern.ofClause`, including nested list, sequence and literal tags. The middle collector receives `[]` on cells `[1,2]` and `[2]` on `[1,2,3]`, retaining both ends. One fixed tag at zero gives `ArityMismatch 1 0` or the family non-match. Two collectors give the layout error in either mode at every count. A lone collector takes `[0,n)` for every `n`. |

**Trusted base for RS-1 through RS-8.** The logical base is the Lean kernel with
`propext`, `Quot.sound` and, except for `signature_bridge`, `parameter_level`,
`collecting_gate`, `gate_eq` and `structural_heads`, `Classical.choice`.
[The proof target](../../rust/proofs/KatLangRust.lean) prints transitive axioms per claim
and separately walks computational bodies from the entries, relations and one-level specifications.
The reviewed opaque primitives are `System.Platform.getNumBits` (32 or 64) and
`String.Internal.append` on the unused `get!` panic-message path of the list dictionary.
`needSourceAt` uses optional lookup. The generated header disables selected linters for generated code. No proof obligation is suppressed.
The loop uses `partial_fixpoint` with termination proved in RS-1.

Reaching the Rust source additionally trusts the [locked translation and build tools](../../rust/README.md#reference-and-tools),
rustc MIR, Charon, Aeneas, the input and observation mappings, and the backend models of
slices, iteration, `Option`, `Result`, machine comparisons and arithmetic. The cursor steps are
proved from the model of `next`. There are no added external models. The replay check compares the dev and release
translations byte for byte. Equivalence of the stable and nightly compilers, the tool binaries
and their sources, and the correspondence of generated machine code with the model remain trusted.
Native checks use 64-bit Windows. The arithmetic proofs use the platform bound without fixing it to 64 bits.

**Scope of RS-1 through RS-8.** These results by themselves start with
tags and counts. Their [tests](../../rust/katlang-kernel/tests/binder.rs)
also exercise inputs beyond the source language. The following rows discharge
the caller obligations for the M2 fragment. General family admission and
dispatch, recursive patterns and the unrestricted continuation remain open.

## Rust source execution

**Evidence category.** These are theorems about the extracted model. They refer to
the [same Git revision and toolchain](../../rust/README.md#reference-and-tools)
as RS-1 through RS-8. The symbol links below give the exact Lean statements,
including all local quantifiers, for each group of results in `RustM2`.
All its supporting lemmas share the trusted base below. The
[proof target](../../rust/proofs/KatLangRust.lean) lists public claims by
module, fully qualified name and statement line with their actual transitive
axioms. [Inventory checking](../../rust/scripts/ProofInventory.ps1) matches
that list to the sources independently. All original binder claims remain
required. The projection in these statements is now an inductive trace of
parser, fragment and execution operations. See RS-38 for the additional
premises connecting it to an integrated delivery.

**Domain.** [The grammar](../../rust/proofs/Relations/Fragment.lean) and
[observation relations](../../rust/proofs/Relations/Observation.lean) define
the domain and its observations independently of the algorithms. `Input t p`
requires at most 4,096 UTF-16 units, a `Spells` partition, a `Rows` derivation
and the lexical constraints in `scope`. The fragment's `Terminal` and `Tok`
include LF. `Parsed` uses the extracted spans and worksheet as data carriers.
Inductive constructors define the possible partitions, spans and trees. No hypothesis refers to the result of a parser, binder or execution.
[The source contract](../../rust/FRAGMENT.md) gives the restrictions and the
two malformed families. Eligibility of a head for zero arguments and its
selected sources come from KatLang. Each outer Aeneas `.ok` excludes model
failure and divergence, including arithmetic and indexing failures.
`.Err limit` and `.Ok report` are ordinary Rust results inside that return.

| Id | Definitions and statements | Premises and conclusions |
| --- | --- | --- |
| RS-9 | [`supply_binding`, `invalid_layout`, `readAt`, `readRange`](../../rust/proofs/Proofs/Binding.lean) · [`evaluation.enter`](../../rust/katlang-kernel/src/evaluation.rs) | For any valid level, matching procedure tags and an in-bounds body choice, the actual slice length is the count. The ordinary gate is `needAcceptsCardinality`. A constant selects its literal. A parameter selects the original cell or precisely the ordered half-open slice given by `needLevelSources` at that parameter. Refusal preserves `needMinimumSuppliedSlots`, actual length, site and the root or nested `CallLevel`. On matching tags an invalid layout instead returns `InvalidLayout`. There is one supply argument, with no count or plan parameter. |
| RS-10 | [Primitives](../../rust/proofs/Proofs/Primitives.lean), [characters](../../rust/proofs/Proofs/Characters.lean), [spelling](../../rust/proofs/Proofs/Spelling.lean), [alphabet and line transfer](../../rust/proofs/Proofs/Fragment/Tokens.lean), [`Fragment.prepared`](../../rust/proofs/Proofs/Fragment/Tape.lean) | For every `Input t p`, the full lexer and layout pass supply a clean page with the fragment's spelling, significant tokens, offsets and LF line stamps. The proof uses the actual text, including skipped whitespace, and excludes accidental token fusion. |
| RS-11 | [`admittedLiteral`](../../rust/proofs/Proofs/Fragment/Source.lean), [`admittedCall` and `preservation`](../../rust/proofs/Proofs/Admitted.lean) · [`parser.parse`](../../rust/katlang-kernel/src/parser.rs) | The same input yields a raw document satisfying [`Image`](../../rust/proofs/Relations/Embedding.lean) under the native policy. The proof follows the frame stack, argument grouping and declaration path, includes the missing item before a closer and repair of excess collectors, and checks the resulting tree against the structural budget. |
| RS-12 | [Source facts](../../rust/proofs/Proofs/SourceFacts.lean), [lookup](../../rust/proofs/Proofs/Lookup.lean), [`Elab.checked_call`](../../rust/proofs/Proofs/Elaboration.lean), [`Front.front`, `checked` and `refused`](../../rust/proofs/Proofs/FrontEnd.lean) · [`elaboration.application`](../../rust/katlang-kernel/src/elaboration.rs) | Inside `Input`, `issueFor` selects `InvalidCollectingBinding` on the declaration name or `UnexpectedToken` at the closer. `Front.refused` has no executable program. `Refusal` has no procedure, events or publication. Otherwise a prepared literal or call has the declared name, exact parameter order and tags, collector flag, resolved body and the original written arguments. |
| RS-13 | [Production folds](../../rust/proofs/Proofs/Production.lean), [ground expressions](../../rust/proofs/Proofs/Ground.lean), [head admission](../../rust/proofs/Proofs/AdmissionHead.lean), [`admission`, `call_admitted`, `literal_admitted`](../../rust/proofs/Proofs/Admission.lean), [outputs](../../rust/proofs/Proofs/Output.lean), [`public_ok`, `public_error`, `literal_execution`](../../rust/proofs/Proofs/Root.lean) | For the specified `root`, live `withAdmittedProgram` accepts and identifies the declarations. The sole row requires no root inputs. Success and failure of the production counted row give the corresponding outcomes and exit state of both `runResultM e [[]]` and the corpus's `LanguageSpecCases.runCountedM e [[]]`, including export. The induction uses `EvaluatorCore.production_folds` for completed steps of the unbounded production evaluator. |
| RS-14 | [Invocation](../../rust/proofs/Proofs/Invocation.lean), [heap](../../rust/proofs/Proofs/Heap.lean), [plain levels](../../rust/proofs/Proofs/Plain.lean), [entry](../../rust/proofs/Proofs/Enter.lean), [dispatch](../../rust/proofs/Proofs/Dispatch.lean), [publication](../../rust/proofs/Proofs/Publication.lean), [need cells](../../rust/proofs/Proofs/Demand.lean), [selection](../../rust/proofs/Proofs/Selection.lean), [empty calls](../../rust/proofs/Proofs/EmptyCall.lean) | Under the prepared signature, resolution reaches the declared member. Accepted binding installs the indicated addresses and any fresh collector. A failed gate supplies no activation. Empty calls invoke afresh, including on a publication hit. The live owner key, publication result, activation and cell revisions are related to the actual Rust choice and state. |
| RS-15 | [Operands](../../rust/proofs/Proofs/Operand.lean), [events](../../rust/proofs/Proofs/Events.lean), [slots](../../rust/proofs/Proofs/Slots.lean), [spread](../../rust/proofs/Proofs/Spread.lean), [steps](../../rust/proofs/Proofs/FormationStep.lean), [`form_loop`, `formation`](../../rust/proofs/Proofs/Formation.lean) · `evaluation.form` | From a fresh state, every ordinary leaf contributes one suspended computation. Successful spreads contribute a ready Boolean or no positions. A common ordered sequence projects to the Rust cells and live supplied addresses. At the first failing spread both computations stop, preserving earlier effects and the failing expression's site. |
| RS-16 | [Plans](../../rust/proofs/Proofs/Planning.lean), [reads](../../rust/proofs/Proofs/Reads.lean), [collector loop](../../rust/proofs/Proofs/CollectionLoop.lean), [materialization](../../rust/proofs/Proofs/Collect.lean), [continuation](../../rust/proofs/Proofs/Continuation.lean), [`applied`, `rejected`](../../rust/proofs/Proofs/Application.lean), [`Invocation.execution`](../../rust/proofs/Proofs/Answer.lean) · `evaluation.call` and `evaluation.execute` | For a prepared call, composition with RS-9 and the live gate, demand and user invocation gives `Live` for the real report. The choice follows the body's parameter name and selected index. Collection preserves order and stops at the first failing cell. The arity minimum is that of the live patterns. |
| RS-17 | [`source_observation`, `integrated`, `limit_outside`, `malformed_source`, `admitted_source` and `literal_source`](../../rust/proofs/Proofs/Theorems.lean) · [`Projected`](../../rust/proofs/Relations/Observation.lean) | Every `Input t p` has the specified projected refusal or a projected `Live` observation. A projected limit excludes `Input`. A literal emits one value even for `()`. The real M4 run has an additional admission boundary. See RS-29, RS-38 and the [claim map](../../rust/proofs/M2-claims.tsv). |
| RS-18 | [`Application.minimum`, `successful`, `ordinary_rejection`, `failed_spread`, `failed_demand`](../../rust/proofs/Proofs/Theorems.lean) and [`once`, `early_rejection`](../../rust/proofs/Proofs/EarlyExit.lean) | On a clean call, the independent formation, cardinality and selected-demand conditions distinguish success and all three refusal paths. `Live` requires exact result structure and count or the complete error with both counts and nested contexts. The first failing site, ordered events, ordinary completions in the returned heap, publications, tick count and cleared active claims agree. Every ordinary demand identity occurs at most once. A failed formation or gate has neither outer body entry nor ordinary demands or completions. |
| RS-19 | [`coordinates`](../../rust/proofs/Proofs/Coordinates.lean), [`Locations.reported`](../../rust/proofs/Proofs/Locations.lean), [`Encoding.represents`, `overlength`, `beyond_source`, `worksheet`](../../rust/proofs/Proofs/Encoding.lean), [Examples](../../rust/proofs/Proofs/Examples.lean) | Inside `Input`, reports have the required names and position preconditions. On a string the adapter model takes at most 2,097,153 UTF-16 units. Fragment membership requires the whole spelling. Above 4,096 units a returned result is a length limit or a diagnostic refusal. Above the source ceiling it is a rootless source-length refusal. Fifteen constructive derivations include collector order, grouped literals and Unicode whitespace. |

**Trusted base for RS-9 through RS-19.** The translation, compiler, host,
machine-width and Lean assumptions of RS-1 through RS-8 apply here.
The axiom ceiling is `propext`, `Quot.sound` and `Classical.choice`. There are no
handwritten external function models. The extracted computations also use
the locked Aeneas models of vectors, slice iteration, indexing, ranges,
slice equality, checked operations, shared borrows and sequential mutation.
The [definition audit](../../rust/proofs/KatLangRust.lean) follows logical
bodies, types and opaque values. It lists the allowed Lean runtime primitives
and compiler replacements separately. The additional opaque dependencies are
the `Usize` and `U32` width and maximum equality wrappers, the general
`UScalar.max` wrapper used by the source proofs below, Lean's internal
string length, fold, emptiness and repeated push operations and the formatter
`Std.Format.be`. This conservative walk includes dictionary methods and
error rendering even where execution cannot reach them. No theorem uses
native evaluation for a proof step.

**Boundary.** The grammar, lexical binding relation, `root` map and UTF-16
diagnostic conventions supplement KatLang's core model. `root` constructs a
one-row algorithm, a private user declaration for a call, parameter uses
by name and explicit spread expressions. The theorem quantifies over those
specifications. Agreement of that interpretation with the wider language,
the C# front end and diagnostics is supported by rules and tests. The
observation of state compares the named projections in `Live` and `Traced`.
The two Lean runs must return the same whole exit state. There is no claim
of a Rust representation of every field of that state.

Rust enforces the lifetime of the single immutable supply used in `enter`.
Extraction represents references by their values. Original address identity
is also checked by [pointer tests](../../rust/katlang-kernel/src/evaluation/tests.rs).
The standard library's `str::encode_utf16` and name conversion, public enum
and error-code adapters, message and value formatting (including the
[512-unit diagnostic name bound](../../rust/FRAGMENT.md)), process encoding,
streams and exit status have [executable evidence](../../rust/README.md#portable-conformance).
They are outside extraction. Allocation availability, OS limits and
toolchain correctness remain assumptions. The execution correspondence in
RS-9 through RS-19 covers the fragment. General Decimal128 operations,
evaluation of multiple declarations or rows, general recursion, clause
dispatch, repeated binders, arbitrary effects and host-built trees remain
outside that result. RS-20 through RS-29 cover source syntax and the
boundary with execution.

## Rust source syntax and recovery

**Evidence category.** These theorems use the extracted production kernel
in [the Rust proof package](../../rust/proofs/KatLangRust.lean). The
inductive [grammar](../../rust/proofs/Relations/ScopeGrammar.lean),
[layout](../../rust/proofs/Relations/Roles.lean) and
[raw tree](../../rust/proofs/Relations/RawSyntax.lean) supplement the live
core. A [derivation](../../rust/proofs/Relations/Inference.lean) consists
of finite rule applications. It has no search bound. The only caller
inputs to [`source_parser`](../../rust/proofs/Proofs/WholeSource.lean)
are a slice of UTF-16 units, a representable diagnostic cap and a
profile. The driver constructs the tokens and indices, runs from the
root frame and proves the final observations. `Native` and `Reference`
select the documented parser budgets. See [the decision inventory](../../rust/SYNTAX.md)
for the rule owners and the limits used by the comparison.

| Id | Definitions and statements in `RustM3` | Premises and conclusions |
| --- | --- | --- |
| RS-20 | [`byte_map`, `byte_boundary` and `interior`](../../rust/proofs/Proofs/Bytes.lean), [`half_open` and `adjacency`](../../rust/proofs/Proofs/Coordinates.lean), [`Location.aligned`](../../rust/proofs/Proofs/PagePosition.lean) | Within the source and offset limits, the byte mapper returns an index exactly for a complete UTF-16 scalar prefix. The index is its UTF-8 byte length. Malformed prefixes and the interior of a supplementary scalar have no byte boundary. Locations count UTF-16 columns with LF and CR rules. Attachment compares the actual exclusive end to the next start. |
| RS-21 | [Unicode](../../rust/proofs/Proofs/Unicode.lean), [`Lex.tokenize`](../../rust/proofs/Proofs/Scanner.lean), [`Lex.unique`](../../rust/proofs/Proofs/Unique.lean), [`Origin.origins` and `recovered`](../../rust/proofs/Proofs/LiteralOrigin.lean) · [lexer](../../rust/katlang-kernel/src/lexer.rs) | Tokenization returns the unique specified partition, magnitudes and ordered lexical log, with the size refusal before scanning. The partition accounts for skipped units, faults, rejected literals and EOF. Through the rooted tree, numeric indices name real entries and quoted content has its exact source and delimiters. A recovered string expression precludes execution. Lookup uses a checked interval representation of the supplied unit categories. Their external provenance remains a trust boundary. |
| RS-22 | [`Decimal.conversion`](../../rust/proofs/Proofs/DecimalConversion.lean), [`Decimal.equality`](../../rust/proofs/Proofs/DecimalComparison.lean), [`keyAgreement`](../../rust/proofs/Proofs/Driver/KeyProof.lean) | The decimal reader on the bounded domain agrees with the digit and exponent specification under rounding. Admitted literals satisfy the finite bounds. Pattern keys compare finite magnitudes at a common scale. This covers the syntax decisions that consume numeric values. General arithmetic and display remain separate. |
| RS-23 | [`Layout.prepared`](../../rust/proofs/Proofs/Index.lean), [recovery](../../rust/proofs/Proofs/Finish.lean), [`allRows`](../../rust/proofs/Proofs/Driver/Recursion.lean) · [parser](../../rust/katlang-kernel/src/parser.rs) | Lookahead agrees with significant-word positions, balanced regions and declaration roles. The tracked closer obligations determine who consumes a mismatched closer. The driver simulation proves progress using the cursor and the offset of the last substituted bad unit, restores outstanding obligations and accounts for stack and arena growth. |
| RS-24 | [`Depth.preflight`](../../rust/proofs/Proofs/Depth/Visit.lean), [`capturedCount`](../../rust/proofs/Proofs/Driver/CountLoop.lean), [`finalTree`](../../rust/proofs/Relations/SyntaxLanguage.lean) | Preflight consumes finite paths in order on the represented root with its binding anchors. It agrees on the height or the first over-depth blame site and on missing outputs. Written right-hand-side counts use the structural prediction, including unknown results. The parser supplies these representations. |
| RS-25 | [`source_parser`, `source_complete`, `source_acceptance` and `source_rejection`](../../rust/proofs/Proofs/WholeSource.lean), [`sameOut`](../../rust/proofs/Proofs/Determinacy.lean), [`Storage.unique`](../../rust/proofs/Proofs/ReadUnique.lean) | For all inputs there is an outer `.ok` document with the [specified observations](../../rust/proofs/Relations/Contract.lean). Conversely every derivable partition and outcome is realized for every cap. A clean retained root is equivalent to acceptance. Rejection produces a positive error count. The raw tree, first reserved offset, height and ordered history are related structurally, independent of arena numbering. |
| RS-26 | [`record` and `blocking`](../../rust/proofs/Proofs/Notices.lean), [`Host.reports`](../../rust/proofs/Proofs/Host.lean), [`report_positions`](../../rust/proofs/Proofs/TraceReports.lean), [`no_execution` and `omitted`](../../rust/proofs/Proofs/Blocking.lean) | Every reported primary endpoint in the lexical and parser history resolves to the same position as the UTF-16 prefix fold, before and after capping. Absent locations stay absent. The first `min(cap, 1000)` messages survive, with overflow state tracking omitted errors. The verdict and the four host-limit flags read the uncapped history. A missing root has exactly one flag and a stored root none. Only errors block. A rejected native input has no projected execution. RS-35 and RS-38 cover the acquisition and execution guards of M4. |
| RS-27 | [`Clauses.fromSource`](../../rust/proofs/Proofs/FromSource.lean), [`Branch`](../../rust/proofs/Relations/Clauses.lean), [three source witnesses](../../rust/proofs/Proofs/ClauseWitness.lean) · `KatLang.Algorithm.elaborateClauseGroup` | Every reached clause group of a retained root has the specified tag. If a sequence of live branches corresponds to its written arms, the live classifier produces that kind with the corresponding parameters and bodies. Three closed instances use an explicit empty output row with no parameters, one empty sequence pattern or one empty string pattern. General lowering of bodies, unsupported literal kinds and later elaboration remain outside this theorem. |
| RS-28 | [`Projection.exact_view`](../../rust/proofs/Proofs/Projection/Procedures.lean), [`project_total`](../../rust/proofs/Proofs/Projection/Total.lean), [`projected_classification`](../../rust/proofs/Proofs/ExecutionCases.lean), [execution witnesses](../../rust/proofs/Proofs/ProjectionWitness.lean) | On an arbitrary document the fragment projection succeeds exactly for [`View`](../../rust/proofs/Relations/Projection.lean). A represented finite root suffices for total projection, including ordinary limits. Each projected result is classified by the corresponding raw parse, distinguishing rejection, implementation limits and admitted execution. |
| RS-29 | [`run_coverage`](../../rust/proofs/Proofs/RunCoverage.lean), [`paidRoot`](../../rust/proofs/Proofs/Safety/FromSource.lean), [`retired_dichotomy`](../../rust/proofs/Proofs/AboveLimit.lean) | Every UTF-16 slice returns an [observed raw parse and a classified projection](../../rust/proofs/Relations/TotalExecution.lean) without an invariant failure in that projection. Every returned integrated delivery has a [case](../../rust/proofs/Relations/Reports.lean), including a later refusal on clean syntax. The original unconditional existence claim is now limited to parsing and projection. See RS-38 for the remaining proof gap. Source-size refusal refutes `RustM2.ExactDomain`. The closed example `# c\n()` projects to execution outside the old grammar with the same correspondence. The clean `[]+[]*[]` example projects to an implementation limit. |

**Trust and interpretation.** The assumptions of RS-9 through RS-19
apply, including the host allocation and compiler assumptions. The
[translation inventory](../../rust/scripts/KernelFunctions.txt) and
[proof audit](../../rust/proofs/KatLangRust.lean) cover the production
kernel. The proofs use the interval data as supplied. Unicode version,
adapter encoding, terminal escaping, presentation of diagnostic payloads,
stack sizes, allocator behavior, public library plumbing and CLI I/O have
native checks. The [syntax comparison](../../rust/scripts/syntax/Compare.py)
checks C# correspondence on the supplied corpus and generated inputs.
Agreement with the language documents and C# beyond those observations
requires an interpretation of the supplemental specifications. No full
source grammar is assumed to exist in `KatLang.lean`. The proof of
recovery and refusal gives no semantics to a recovered tree.

## Rust elaboration and admission

The [M4 entry theorems](../../rust/proofs/Proofs/M4/Entry.lean) have the
[closed statements](../../rust/proofs/Relations/M4/Obligations.lean) under
`RustM4`. Quantification over an input is distinct from a hypothesis
about an intermediate result. In particular `run t = .ok out` is a
condition on a returned result. It cannot establish termination. The
[public name map](../../rust/proofs/M3-claims.tsv) accounts for the
2,731 M3 claims, alongside the 424-entry [earlier map](../../rust/proofs/M2-claims.tsv).

| Id | Definitions and statements | Premises and conclusions |
| --- | --- | --- |
| RS-30 | `sourced`, `literal_records`, [projection to clauses](../../rust/proofs/Relations/M4/CoreBridge.lean), [lowering](../../rust/katlang-kernel/src/lower.rs) | Every input, capacity and profile has the actual RS-25 parser result. Given `Lowering.Budget`, append and root use that result. `CoreView.SeparateUses` checks row uses at the document root, blocks, ordinary properties and clause arms. A discarded grouping body can remain in storage. [The braced-clause witnesses](../../rust/proofs/Proofs/M4/ClauseWrapper.lean) cover zero, one and two enclosing groups and reject a second output use of the clause block. [ParserRoom](../../rust/proofs/Proofs/M4/ParserRoom.lean) discharges both obligations for empty token vectors, including all slices over 2,097,152 units. The reduction still requires every nonempty token vector within that bound, including parses with errors for storage. Under that premise and `CoreView.Domain`, projections of corresponding groups use `elaborateClauseGroup`. [`CoreView.view_one`](../../rust/proofs/Proofs/M4/CoreUnique.lean) gives a unique decoded view. The arm and kind checks separate ordinary properties, single written heads and families. The [assignment relation](../../rust/proofs/Relations/M4/CoreBridge.lean) pairs the written binding sites with their projection members in order. Each projection calls a helper on the shared holder and reads the corresponding bound name. The [source image](../../rust/proofs/Relations/M4/SourceImage.lean) requires parsed resource text, preservation of earlier regions, imports, reuse and the destination of each replacement. Given a valid site, source record, root and space, [`SourceImage.splice`](../../rust/proofs/Proofs/M4/SpliceSite.lean) derives the single replacement and receipt. [The initial storage proof](../../rust/proofs/Proofs/M4/ParserLedger.lean) discharges numeric representation for every bounded parser result and reduces storage at the actual initial offsets. [ParserRoom.entries](../../rust/proofs/Proofs/M4/ParserRecords.lean) covers every expression, pattern and scope in the returned arena, including discarded records, for all profiles, source lengths and diagnostic capacities. It follows the [actual handler sequence](../../rust/proofs/Proofs/M4/ParserSteps.lean) and the [active stack](../../rust/proofs/Proofs/M4/ParserStack.lean) through recovery. For bounded input, `ParserRoom.requirements` reduces the remaining budget exactly to the combined allocation bound, member validity and distinct edited body addresses. [Targets.targets](../../rust/proofs/Proofs/M4/AssignmentTargets.lean) proves distinct, binder-only assignment lists for every returned parse. [Shells.links](../../rust/proofs/Proofs/M4/ShellRecords.lean) proves the distinct nonzero holder addresses are in range and separate from assignment writers, the root, property bodies, blocks and clause bodies. [Shells.requirements](../../rust/proofs/Proofs/M4/ShellBudget.lean) discharges assignment validity and the other body bounds. [Registry.records and written](../../rust/proofs/Proofs/M4/FamilyRecords.lean) discharge clause parameter offsets, names and family shape. Pending scopes hold disjoint group indices until publication, even under nested callbacks. A published group cannot be edited again or published twice. [Blocks.owned](../../rust/proofs/Proofs/M4/BlockReached.lean) proves distinct addresses across all properties and all arms, including unfinished groups on a stop. The register follows an available block through copies and recovery until it is consumed. [Blocks.edits, declarations, allocation and storage](../../rust/proofs/Proofs/M4/BlockBudget.lean) establish distinct lowering edits, bound declarations by bodies and reduce ParserStorage exactly to the allocation bound and separation from ordinary uses on clean parses. [Journal.each](../../rust/proofs/Proofs/M4/JournalDispatch.lean) and [Journal.clean_parse](../../rust/proofs/Proofs/M4/JournalTrace.lean) recover the actual clean reader at every step of a clean parse, including at a zero notice limit. [Uses.Intact.separate](../../rust/proofs/Proofs/M4/UseFree.lean) derives separate uses under the ordinary-edge invariant. [UsePut](../../rust/proofs/Proofs/M4/UsePut.lean) and [UseGroup](../../rust/proofs/Proofs/M4/UseGroup.lean) preserve these conditions on row writes and group completion. [UseTrace](../../rust/proofs/Proofs/M4/UseTrace.lean) and [Uses.actions](../../rust/proofs/Proofs/M4/UseBudget.lean) prove preservation for every action on the clean trace. [Uses.separate](../../rust/proofs/Proofs/M4/UseBudget.lean) excludes adopted property and clause blocks from ordinary use at every region offset. [Uses.storage](../../rust/proofs/Proofs/M4/UseBudget.lean) reduces ParserStorage exactly to the allocation bound on bounded nonempty token returns, including errors and stops. The target proof gives [an allocation bound](../../rust/proofs/Proofs/M4/AssignmentCost.lean) in terms of actual table, pattern and declaration counts. [Journal.history](../../rust/proofs/Proofs/M4/JournalDispatch.lean) strengthens reader preservation with the original tape and its bound. [Meter.actions](../../rust/proofs/Proofs/M4/MeterStorage.lean) charges patterns, open normalization, recovery and pending frames to actual cursor advances. [Meter.allocated](../../rust/proofs/Proofs/M4/MeterRoute.lean) retains its 2,936,013,796 bound. The [partition of significant and skipped tokens](../../rust/proofs/Proofs/M4/MeterGaps.lean) bounds the [clock](../../rust/proofs/Proofs/M4/MeterClock.lean) by source length. [Meter.narrow_cells](../../rust/proofs/Proofs/M4/MeterDocument.lean) bounds the count by 380 per UTF-16 unit plus 296, at most 796,918,056 on every parsed document, including recovery and the tokenless refusal. [Meter.parser_storage](../../rust/proofs/Proofs/M4/MeterStorage.lean) proves the entire ParserStorage proposition including oversize refusals, every profile and every cap. [SourceImage.allocation_room](../../rust/proofs/Proofs/M4/MeterSource.lean) proves the extra room for prelude installation. [Preflight](../../rust/proofs/Proofs/M4/ParserTrace.lean) preserves the parser stack's final arena even on an early stop. [Appending a document](../../rust/proofs/Proofs/M4/Lowering.lean) preserves every preceding row and signature slot under the lowering budget. [Prelude construction](../../rust/proofs/Proofs/M4/PreludeOrigin.lean) carries both empty slots through acquisition and gives the outer namespaces from parser storage, caller bounds and acquisition history. On the no-table route [visitor_room](../../rust/proofs/Proofs/M4/AbsentFinal.lean) proves space from the actual parse, initial graph and caller bound. [Absent.closed](../../rust/proofs/Proofs/M4/AbsentFinal.lean) produces the acquisition and [untruncated unavailable writes](../../rust/proofs/Proofs/M4/AbsentEvents.lean) given [raw indices and widths](../../rust/proofs/Proofs/M4/AbsentIndex.lean). [Extent.indices and Extent.parse_acquire](../../rust/proofs/Proofs/M4/ExtentComplete.lean) now discharge these for every parsed document and compose the production parse and no-table acquisition for fitting operations, including stops with unfinished [frames](../../rust/proofs/Proofs/M4/ExtentFrames.lean). [Absent.submission_space](../../rust/proofs/Proofs/M4/AbsentCoverage.lean) derives structural storage capacity for that loaded graph from the same inputs, including [published arms and assignment targets](../../rust/proofs/Proofs/M4/AbsentCharges.lean), [all comparison chains](../../rust/proofs/Proofs/M4/AbsentChains.lean), native operations and the recovery body. [Addressed.source](../../rust/proofs/Proofs/M4/SourceWalk.lean) proves the source depth decision given graph addresses and a valid root. [Operands.parsed](../../rust/proofs/Proofs/M4/OperandReached.lean) proves that each raw expression operand, row entry and comparison link has an allocated node, including stored dot fallbacks, recovered expressions and unfinished parses. [Source sections](../../rust/proofs/Proofs/M4/SourceOrigins.lean) retain translated indices. [Available](../../rust/proofs/Proofs/M4/AbsentAvailable.lean) covers the acquired root, rows, links and expression operands without a module table. [The source check](../../rust/proofs/Proofs/M4/AbsentPreflight.lean) uses `Declarations`. [PatternSlots.parsed](../../rust/proofs/Proofs/M4/PatternSlotReached.lean) bounds nested lists and clause parameters even during recovery. [Wiring.connected](../../rust/proofs/Proofs/M4/WiringConnected.lean) proves the body parameters, parent and alias fields, arms and member targets for a no-table acquisition. [Absent.submission_walk](../../rust/proofs/Proofs/M4/WiringWalk.lean) derives the first structural walk directly from a submitted slice without a module table and with the caller operation bound. Nested pattern edges survive deconstruction and native registration. Read names and stored patterns remain open in the full address relation. [Prepared.withheld](../../rust/proofs/Proofs/M4/AbsentEmpty.lean) reaches both prelude scopes and proves their lookup facts when no source root enters the builder. [Ownership.safe_iff](../../rust/proofs/Proofs/M4/ScopeLimits.lean) proves that, given the structural and prelude facts, the remaining space and expansion conditions exactly characterize the traversal bound. [The no-table traversal](../../rust/proofs/Proofs/M4/AbsentRoom.lean) discharges property capacity and child list width, and uses the absence of pending bodies to bypass deferred inspection after a successful traversal. [The generated scope loop](../../rust/proofs/Proofs/M4/ScopeRun.lean) charges shared unpack signatures once and produces every original event. [Construction from the submission](../../rust/proofs/Proofs/M4/AbsentStatic.lean) still requires total work and expanded signature bounds on an active graph. With no module table, [cancellation at entry](../../rust/proofs/Proofs/M4/CancelledSource.lean) and [initial size refusal](../../rust/proofs/Proofs/M4/SourceStops.lean) reach the actual returned analysis and delivery with the original diagnostic sink and no execution. [The remaining source progress requirements](../../rust/proofs/Proofs/M4/ActiveProgress.lean) retain active analyses, regular supplied tables, clause requests and all support cases. [Structural refusal with a clear meter](../../rust/proofs/Proofs/M4/StructuralSource.lean) now reaches the actual returned analysis without a table. [The request gate](../../rust/proofs/Proofs/M4/RequestedClause.lean) requires admission and the first matching pending record of an entered arm. With either table configuration [rootless inputs](../../rust/proofs/Proofs/M4/RootlessResult.lean) cannot issue a request. Initial meter failures reach a result, and [active rootless resolution](../../rust/proofs/Proofs/M4/RootlessResolve.lean) preserves the graph and reports. [The active rootless return](../../rust/proofs/Proofs/M4/RootlessSource.lean) now includes exposure, validation, publication and delivery. [Rootless reports](../../rust/proofs/Proofs/M4/RootlessReport.lean) need a spare parser count only when a static-limit notice is added, established for every oversized source. [The native rootless entry](../../rust/proofs/Proofs/M4/RootlessRun.lean) yields the diagnosed case. [Source progress](../../rust/proofs/Proofs/M4/RootProgress.lean) retains scheduled no-table sources, regular table submissions with roots, support cases and eligible clause requests with their host joins. [Successful preparation](../../rust/proofs/Proofs/M4/RunPlan.lean) suffices for execution progress after the gate on a clean native parse. [The graph reads](../../rust/proofs/Proofs/M4/ProjectionPlan.lean) have progress under admission address and source place bounds. [Fragment entrance](../../rust/proofs/Proofs/M4/FragmentEntrance.lean) supplies the raw worksheet and initial graph from the actual parse. Preservation and admission on clean inputs remain open. [Production composition](../../rust/proofs/Proofs/M4/ProductionEntry.lean) needs scheduled progress, those bounds and fragment agreement. [The padded identity](../../rust/proofs/Proofs/M4/IdentityBoundary.lean) then has the required results at 4,095 and 4,096 units. The 4,097-unit case still needs admission and a ready gate on that input. Without a parsed root, [lookup](../../rust/proofs/Proofs/M4/RootlessLookup.lean) and [signature construction](../../rust/proofs/Proofs/M4/RootlessSignature.lean) hold on normal submissions, including retained Grace expressions. [The remaining lookup work](../../rust/proofs/Proofs/M4/RootedLookup.lean) includes loaded input acquisition and the scope and index invariants. [The remaining signature work](../../rust/proofs/Proofs/M4/RootedSignatures.lean) includes the rooted surveys. Both still require progress and the concrete witnesses. [Rank and declaration indexes](../../rust/proofs/Proofs/M4/RankedScope.lean) follow from scope origins and initial tables along successful rewriting. [Active lookup](../../rust/proofs/Proofs/M4/ActiveIndexes.lean) uses the [census and solver](../../rust/proofs/Proofs/M4/SolverKeys.lean) to [derive summary coverage and physical index alignment](../../rust/proofs/Proofs/M4/ActiveKeys.lean) from the real acquisition and rewrite. [The actual solver](../../rust/proofs/Proofs/M4/PostedSource.lean) retains the original declaration vectors, and every listed provider occurs once in its list and is posted. [Acquisition](../../rust/proofs/Proofs/M4/MemberSource.lean) preserves distinct member slots through module loading. [The declaring bodies](../../rust/proofs/Proofs/M4/DeclaredTable.lean) occur at most once per spelling and cover all visible offers, including a public duplicate after a private member. [No-table scope space](../../rust/proofs/Proofs/M4/ScopeLayout.lean) follows from the actual entry meter and separate uses of row, arm and pattern slots. [Pending flags](../../rust/proofs/Proofs/M4/UnloadedSupport.lean) preserve the physical bounds when no module root is imported. [Parser list usage](../../rust/proofs/Proofs/M4/PatternClaimReached.lean), [lowering and registration](../../rust/proofs/Proofs/M4/ForestLoaded.lean) and [pending flags](../../rust/proofs/Proofs/M4/ForestLookup.lean) establish the pattern forest from source in that case. [The parser](../../rust/proofs/Proofs/M4/BundleReached.lean) gives each raw scope its own open and output bundles. [Declaration order](../../rust/proofs/Proofs/M4/BundleBodies.lean) uses each raw body at most once as a property, a holder or an arm. [Lowering](../../rust/proofs/Proofs/M4/BillSource.lean) charges members and arms separately. [Each nonempty splice](../../rust/proofs/Proofs/M4/BillSeparate.lean) determines a unique body and member. The shared Math targets have empty outputs. [Pending flags and recovery](../../rust/proofs/Proofs/M4/BillHistory.lean) preserve these bounds. [Unloaded.initial_local](../../rust/proofs/Proofs/M4/BillLookup.lean) gives initial lookup evidence on either pointer width after an entry check succeeds when no module root is imported. [Absent.submission_start](../../rust/proofs/Proofs/M4/BillStart.lean) constructs the actual initial scopes and queries for every no-table submission, including recovery and stopped entries. [The enrollment trace](../../rust/proofs/Proofs/M4/FlagTraversal.lean) orders the parent reads of the [final fixed-list scan](../../rust/proofs/Proofs/M4/FlagInspection.lean), whose result agrees with the flags on the returned table given the preceding scans and seed preservation. [The seed scan](../../rust/proofs/Proofs/M4/FlagReserve.lean) returns and preserves the scope data given readable edges, traversal space, scope origins and [routes from the enrolled property lists](../../rust/proofs/Proofs/M4/FlagRoutes.lean). The initial work and total reader count each fit the node table. [Propagation and inspection](../../rust/proofs/Proofs/M4/FlagWork.lean) terminate under the same structural bounds and a clear initial meter. Each fresh forward consumes a distinct reader list when present. [Unloaded.local_scopes and local_entry](../../rust/proofs/Proofs/M4/FlagLocal.lean) construct the scope table and initial queries from a parser result and bounded acquisition image with no imported root, including pending clauses. They require a clear initial meter and, for the entry result, successful entry checks. [Imported.place](../../rust/proofs/Proofs/M4/ImportBudget.lean) proves append and root translation for a parsed module on a prepared graph with sufficient arena and link space. [Placed.install](../../rust/proofs/Proofs/M4/ImportInstall.lean) extends the history through the source and graph writes when the recorded unit had no root. [ImportAccept](../../rust/proofs/Proofs/M4/ImportAccept.lean) identifies the saved response after the two size checks, even on a syntax error. [Placed.schedule](../../rust/proofs/Proofs/M4/ImportScheduled.lean) proves the source update and visit order for a fitting child given successful discovery and space on the stack. [Imported.fetch](../../rust/proofs/Proofs/M4/ImportFetch.lean) covers fresh requests on indexed, registered inputs with valid holders and room for the response. [Fetch.falls](../../rust/proofs/Proofs/M4/ImportRank.lean) discharges their rank decrease. [Imported.execute](../../rust/proofs/Proofs/M4/ImportLoop.lean) requires a preserving, decreasing step on every live task. [Fetch.funds](../../rust/proofs/Proofs/M4/ImportFunds.lean) preserves a reserve for fresh requests. [Imported.clean_start](../../rust/proofs/Proofs/M4/ImportBoot.lean) composes actual acquisition under space, discovery and walk premises. The space estimate covers the full 64-bit domain and aggregate limits up to 4,600,000 UTF-16 units on both widths. An [empty scan](../../rust/proofs/Proofs/M4/ImportWithout.lean) needs no import reserve. [Waiting addresses](../../rust/proofs/Proofs/M4/ImportLocations.lean) refer to bodies reached by the scan. [Imported.without_requests](../../rust/proofs/Proofs/M4/ImportSkipping.lean) proves acquisition through pending writes on a successful scan when syntax blocks requests or all directives are confined to clauses. [Unloaded.quiet_start](../../rust/proofs/Proofs/M4/ImportEntry.lean) obtains an entry refusal or actual initial lookup under these conditions. It also covers a missing root without a scan. [Discovery.discover](../../rust/proofs/Proofs/M4/DiscoverLoop.lean) proves scan termination and bounds output by the size of a finite occurrence forest, including all cursors. [Discovery.quiet](../../rust/proofs/Proofs/M4/DiscoverEntry.lean) checks the addresses before recovery and requires only the forest bound for discovery at the initial root. [Discovery.finite](../../rust/proofs/Proofs/M4/DiscoverSupply.lean) derives termination and live storage bounds from a balance of stored occurrences with their children and roots. [Discovery.local_entry](../../rust/proofs/Proofs/M4/DiscoverSource.lean) needs this count on the lowered graph before installing native bodies. A row reuses its slot for its operand cursor. The number of iterations may exceed the machine limit. [Discovery.entry](../../rust/proofs/Proofs/M4/DiscoverOrigin.lean) reduces the count to distinct addresses among the root and incoming edges from reachable records in the lowered graph. A disconnected dot left by open normalization contributes no edges. [Discovery.local_count](../../rust/proofs/Proofs/M4/DiscoverSuffix.lean) restricts the count to fresh addresses when all reachable records lie in the new module. [Discovery.region](../../rust/proofs/Proofs/M4/DiscoverGrowth.lean) bounds the increase in stored bodies and expressions from an actual saved response and its placement. [Discovery.fresh_request](../../rust/proofs/Proofs/M4/DiscoverAcquire.lean) derives the real fetch, its graph and work stack reserves and a decrease in rank given the resource and inactivity facts, budget and structure of fresh regions. [Discovery.clean_entry](../../rust/proofs/Proofs/M4/DiscoverAcquire.lean) supplies the initial scan and reserve given the root address condition and price bounds. [Imported.reuse](../../rust/proofs/Proofs/M4/ImportReuse.lean) proves the exact cache hit given a completed rooted unit with a prior receipt, the literal and destination facts, space and an aggregate limit below saturation. Both refusal and paid splicing preserve the files and reserves and decrease the rank. [Imported.complete_unit](../../rust/proofs/Proofs/M4/ImportFinish.lean) proves the first splice and clearing of the active slot given the rooted record, literal, destination, active and first-use facts and space. Only unchanged error counts publish a closure and parent edge. This requires a free slot, URL uniqueness among completed units, recorded child and closure handles and source and parent capacity. [Imported.resolve](../../rust/proofs/Proofs/M4/ImportWeight.lean) proves the distinct union and saturated text weight for those stored child closures. [Files.weight_bound](../../rust/proofs/Proofs/M4/ImportPayload.lean) bounds distinct completed texts by caller resources under name identity. [resolved_closure](../../rust/proofs/Proofs/M4/ImportTransitive.lean) proves reachability and the exact sum after completion from these facts, the recorded source, file history, URL freshness, room and exact completed child closures. [Closures](../../rust/proofs/Proofs/M4/ImportClosed.lean) ties direct imports to completed children and records the exact closure and charge of every completed source. [close_unit and reuse_unit](../../rust/proofs/Proofs/M4/ImportCompletion.lean) preserve it across completion and reuse under the step hypotheses. The loop must still establish these hypotheses, including that a parent receiving a child is unfinished. [ExactImports](../../rust/proofs/Proofs/M4/ImportReceipt.lean) preserves the order and multiplicity of completed children at publication and reuse. [SpliceSites.imports](../../rust/proofs/Proofs/M4/ImportOrdering.lean) combines the direct lists and closures with a strict splice order and source addresses. The order extends when the parent is distinct and has no earlier splice. The loop must establish these conditions and the addresses. The region conditions for arbitrary parser outputs and imports, preservation of the aggregate reserve through the general load walk including reuse and splicing, traversal after successful imports and completed analysis still need proofs. [Entry failure](../../rust/proofs/Proofs/M4/LoadedMeter.lean) completes for every acquired graph with valid edges. [Open work](../../rust/proofs/Proofs/M4/EntryProof.lean) includes acquisition with a caller table, imported edges and traversal, scheduled completions, the converse for earlier postings and cached answers. [Placement from source lookup](../../rust/proofs/Proofs/M4/AccessByLookup.lean) leaves the witnesses and eligible submissions containing a deconstruction holder. Deriving all sites and the complete history from `with_modules`, including the two-module witness in both table orders, remains open. Identification of the prelude and complete consumer is conditional on the returned `with_modules` result. Literal records and stored equality remain separate from any interpretation as integers. |
| RS-31 | `outer_lookup`, `eager_lookup`, `provider_order`, `zero_supply`, `physical_owners`, [owner construction](../../rust/proofs/Proofs/M4/ScopeVisit.lean) | The actual scope traversal builds the owner chains under graph, prelude, spelling and capacity conditions. The eager result excludes pending bodies. [Construction before inspection](../../rust/proofs/Proofs/M4/EagerScope.lean) also recovers the prelude and complete traversal prefix for pending inputs under the same graph and storage hypotheses. [Inspection](../../rust/proofs/Proofs/M4/RootInspect.lean) preserves every site, all registration tables and all level fields except `reaches`, `opens_module` and `fixed_list`. [`returned_origins` and `empty_origins`](../../rust/proofs/Proofs/M4/Origins.lean) give the directory and `ScopeOrigins` through the actual builder, including when a waiting clause marks module dependencies. The root case assumes successful return, prelude and traversal bounds. The empty case requires the prelude. Deriving these conditions and progress from acquisition remains open. Provider enumeration needs addressed targets, valid paths, order and space for the reverse index. The resulting [provider index](../../rust/proofs/Relations/M4/IndexLayout.lean) records each newly offered target at its level. The zero-supply decision uses the live cardinality test on corresponding heads. [The initial query table](../../rust/proofs/Proofs/M4/OriginLookup.lean) handles both pending and eager graphs under the initial traversal bounds. It derives scope origins and the rank used to compare every name and mode with `KatLang.selectOwnedDeclaration`. [The loaded root](../../rust/proofs/Proofs/M4/LoadedScopes.lean) precedes the outer namespaces. For the [native catalogue](../../rust/proofs/Relations/M4/NativeContents.lean) the owner approved the two-stage binder check. [Registration](../../rust/proofs/Proofs/M4/NativePosition.lean) requires exact `New` inputs, then [publication](../../rust/proofs/Proofs/M4/NativeSlot.lean) reads back the exact signature ID and each ordinal as `Formal`. [The stored vector](../../rust/proofs/Proofs/M4/NativeCoordinates.lean) fixes the incoming vector uniquely. The old check would fail on every nonempty registered list. This correction changes the dependencies of `Completion.SourceLookup`. [Installation](../../rust/proofs/Proofs/M4/NativeInstall.lean) returns and preserves the earlier graph under the stated initial capacity. [Initial metering](../../rust/proofs/Proofs/M4/InitialCharge.lean) returns under any policy. With the reserved empty vectors at zero as well, `Allocation.catalogue` proves the complete native catalogue for that installation. This covers [incoming arguments](../../rust/proofs/Proofs/M4/NativeArguments.lean), [all 22 builtins](../../rust/proofs/Proofs/M4/FixedPrelude.lean), the load directive, [both names for each of the 21 Math bodies](../../rust/proofs/Proofs/M4/NativeMath.lean), arbitrary caller operations and [their distinct body IDs](../../rust/proofs/Proofs/M4/NativeInstalled.lean). [Lowering](../../rust/proofs/Proofs/M4/Lowering.lean) carries a specified amount of spare room through declaration processing. [Initial construction](../../rust/proofs/Proofs/M4/InitialImage.lean) supplies the catalogue from the raw lowering and joint capacity bounds. [Standalone acquisition](../../rust/proofs/Proofs/M4/StandaloneImage.lean) and [no_table_image](../../rust/proofs/Proofs/M4/MeterSource.lean) prove the full `Acquired` image on an actual return without a module table for fitting caller operations. [Aggregate rejection](../../rust/proofs/Proofs/M4/AggregateProgress.lean) proves progress and the specified refusal on every over-aggregate root in the source size limit. [Resource registration](../../rust/proofs/Proofs/M4/ResourceStart.lean) and [lookup](../../rust/proofs/Proofs/M4/ResourceLookup.lean) construct the loader index and prove alias and canonical selection by the earliest advertiser, with absence in both directions. [Rootless acquisition](../../rust/proofs/Proofs/M4/IdleSource.lean) proves the source image from the raw budget and joint bound. [Tokenless inputs](../../rust/proofs/Proofs/M4/Tokenless.lean) derive both, including for all overlong slices. Acquisition and the initial analysis return with no requests or pending clauses. [The discovery proof](../../rust/proofs/Proofs/M4/RowlessSites.lean) excludes every [catalogued body](../../rust/proofs/Proofs/M4/RowlessCatalogue.lean) from the exact list of [pending writes](../../rust/proofs/Proofs/M4/FlagLoad.lean). [Acquisition](../../rust/proofs/Proofs/M4/Unfetched.lean) gives the full source image for a returned loader with blocked syntax or only clause-local directives, from the initial graph and URL capacity. [Configured analysis](../../rust/proofs/Proofs/M4/InactiveAnalysis.lean) supplies the acquisition part of lookup on actual returns with an absent table, absent root or parser errors. [inactive_image](../../rust/proofs/Proofs/M4/MeterSource.lean) derives acquisition there given the caller bound on the ordinary route. [standalone_queries](../../rust/proofs/Proofs/M4/MeterConsumers.lean) still requires traversal safety. Later passes, eager imports and splice history, settled query tables and context-sensitive sharing from arbitrary documents remain open. |
| RS-32 | `signature_reads`, `link_domain`, `complete_guards`, `grounded_selection`, `selection_rule`, `lifting_plans`, [rewrite composition](../../rust/proofs/Proofs/M4/Coherent.lean) | Given role paths, valid tables, component and per-key reading contracts, the extracted consumers enumerate reads, masks, support and selected or refused outcomes. The comparison uses the [signature kernel](../../lean/KatLangArityLaws/SignatureCompletion.lean), with defined reference readings where required. It does not import a fuel bound as a production rule. [Role inputs](../../rust/proofs/Relations/M4/RoleInputs.lean) use written heads across the current inference operation for D2. A later selection inherits earlier answers. [`Support.choose_position`](../../rust/proofs/Proofs/M4/Split.lean) preserves a vacant position when the search consults a guard first. This establishes the precondition for splitting. It gives no bound on search cost. [The closed-body proofs](../../rust/proofs/Proofs/M4/ClosedRows.lean) follow the consumer order of written functions and branch bodies with reading, safety and funding hypotheses. Deriving `WrittenSurvey` from the actual source remains open. `SourceProgress` and `ReportHistory` additionally require the [bounded families of irrelevant links and independent recursive groups](../../rust/proofs/Relations/M4/RequiredViews.lean) in both orders through `with_modules` and `analyze` respectively. [Guard projection](../../rust/proofs/Proofs/M4/GuardProjection.lean) preserves the reference groundedness verdict under termination, consistency of active links and stability of withdrawn answers. Connecting those conditions to the extracted influence scan, establishing the bounded source decisions and composing independent outcomes remain open. [The implementation](../../rust/katlang-kernel/src/reports.rs) requires every member of a rejected group to be fixed before reporting the group. Completed rewriting consumes the chosen table. [Forwarding](../../rust/katlang-kernel/src/rewrite/forward.rs) shares ordered missing names among eligible sibling reads. [Prefix checks](../../rust/katlang-kernel/tests/work.rs) exercise a capped sink, retained counts and an interrupted rewrite. [The resolution receipt](../../rust/proofs/Proofs/M4/SelectionReceipt.lean) follows every returned nonaggregate source analysis. A complete rewrite retains the actual settled facts and finished selection, including on a later refusal. The general derivation of the exact prefix and its resource cost remains open. Construction of all these premises from the original source, including all alias, lifting and output-spread decisions, remains open. |
| RS-33 | `exposure_setup`, `exposure_rounds`, `access_reports`, `row_ownership`, [member propagation](../../rust/proofs/Proofs/M4/PublishMembers.lean), [root requirements](../../rust/proofs/Proofs/M4/Necessary.lean) | For a routed network and the stated initial frontier, worklist settlement gives the exact reachable requirements or a terminal resource failure. [Checked denials](../../rust/proofs/Proofs/M4/NoticeOrder.lean) preserve order and multiplicity through a resource stop. Cancellation suppresses publication. The proof assumes readable denial sites and room for the history. The bridge to `deriveExposure` requires one-step agreement. It derives convergence on that domain. Publication relates occurrences by slot, including [siblings and distinct arms with the same display path](../../rust/proofs/Proofs/M4/ExposureOccurrences.lean). For a source verdict, [the source proof](../../rust/proofs/Proofs/M4/SourceGate.lean) connects the parsed document, acquired root and pre-admission graph to the returned exposure. [Admission](../../rust/proofs/Proofs/M4/GateAdmission.lean) appends a wrapper and may update the parent table. It preserves the gate on the published graph. [The caller proof](../../rust/proofs/Proofs/M4/RootPasses.lean) follows the initial root through scope construction, signature completion and collection. [The collection proof](../../rust/proofs/Proofs/M4/RootRows.lean) obtains the queue, reader bounds and distinct slots for the actual output occurrences, even for repeated nodes. [The layout proof](../../rust/proofs/Proofs/M4/LayoutRead.lean) recovers the table bounds from the builder and [counts ancestors](../../rust/proofs/Proofs/M4/RankOrder.lean) to bound the height. [Pattern stack depth](../../rust/proofs/Proofs/M4/PatternDepth.lean) is bounded by the stored lists. [The returned signature](../../rust/proofs/Proofs/M4/ReturnedSignature.lean) determines the first-occurrence order of the stored binders. [Rows.saved](../../rust/proofs/Proofs/M4/ActualRows.lean) starts at a returned source analysis with an admission verdict and a row table. [The collector and solver](../../rust/proofs/Proofs/M4/RowRetention.lean) preserve one distinct slot per output occurrence. [The transpose](../../rust/proofs/Proofs/M4/MinimumRow.lean) selects the least occupied index. The published table length matches the actual output, and `rootRowGate?` takes that prefix on any wired root of the same length for any spelling map. These conclusions require no decoding or forest. For an inferred root [Access.reached_rows](../../rust/proofs/Proofs/M4/ReachedRows.lean) also recovers the signature and the layout bounds. Under valid acyclic physical parents, every row contains exactly the root binders reachable from its slot, in signature order, when supply is required. An omitted table then means every such list is empty. [The delivery proof](../../rust/proofs/Proofs/M4/SourceDelivery.lean) needs neither decoding nor parent premises to show that a saved row table still matches. For an admitted native analysis with that table, `run_before` returns the M2 binding limit before projection. `source_gate` assumes a saved row table. `source_rows` handles all three outcomes for an inferred root. When a nonempty supply is required but the table is absent it rules out reachability for each root binder at every output occurrence. [Observation](../../rust/proofs/Proofs/M4/RootObservation.lean) relates the actual empty-supply test and missing-input branch to the wired root, parametrically in earlier-row evaluation, state changes, failures and incompleteness. `source_gate` and `source_rows` assume a returned source verdict, valid acyclic physical parent links and a decoding of the pre-admission root. The [four-row controls](../../rust/proofs/Proofs/M4/MovedRow.lean) reject reordering and replacement at unchanged length. [The actual access records](../../rust/proofs/Proofs/M4/AccessRecords.lean) give the layout and all stored row claims of `AccessConstruction` on any eligible source return with a root. [Lineage](../../rust/proofs/Proofs/M4/AccessLineage.lean) transports lexical levels and sites through settlement and completion. [Resolution](../../rust/proofs/Proofs/M4/ResolutionPlacement.lean) preserves the assignment and module fields, original written identity, members, spellings and host levels through selection, rewriting and identification. [Every source verdict](../../rust/proofs/Proofs/M4/MemberPublication.lean) has an empty host table and each listed key names its owner. [Physical placement](../../rust/proofs/Proofs/M4/AccessSource.lean) uses acquisition, traversal and holder facts on the original loaded graph. [standalone_records](../../rust/proofs/Proofs/M4/MeterConsumers.lean) supplies storage and acquisition from the configured return without a module table and the caller bound. Extracting the entire dependency network from arbitrary rewritten expressions remains open. |
| RS-34 | `intrinsic_miss`, [`Lookup.canonical_miss` and controls](../../rust/proofs/Proofs/M4/Intrinsic.lean), [decision and witness](../../rust/ELABORATION.md#intrinsic-misses-and-canonical-exposure) | Q-17 and RES-08 keep the stored binding and charge it only on extension dispatch. For either miss kind, `Lookup.canonical_miss` proves the extracted route and fallback predicate pick exactly the canonical `dotRequirements` list, given the name identity, catalogue, spelling and canonical miss or runtime result. `Lookup.failed_path` proves that a branch-only lookup and every next lookup on its failed receiver skip the fallback given aligned member and branch tables and the branch-only entry. [The collector steps](../../rust/proofs/Proofs/M4/DotExposure.lean) show how the route controls the fallback work item given the graph reads. At `c7bf4f8a` the canonical guards check four intrinsic names directly and inside a list, `Fam.Q` and `Fam.Hidden.Q` without a second refusal of `G.P`, and a genuine extension that still requires `x`. The earlier Lean revision charged unreachable fallbacks. The C6 comparisons, [binding test](../../rust/katlang-kernel/tests/consumers.rs) and [node and span checks](../../rust/katlang/tests/roles/required.rs) exercise these examples. The general round hypotheses in RS-33 remain. |
| RS-35 | `source_guards`, [handoff](../../rust/proofs/Proofs/M4/Route.lean), [provisional branch checks](../../rust/katlang/tests/materialization.rs) | For all text, caps, profiles, operations, policies and finite module tables, a returned analysis distinguishes a [root reservation refusal](../../rust/proofs/Proofs/M4/RootReservation.lean) from the path retaining the actual parser document. A root within the individual source limit that exceeds a configured aggregate has no tokens, pass results, requests or admission. `Route.refused_root` relates its counted report and drop marker to capacity. A raw error prevents requests, publication, admission and execution. On the enabled path the [exterior relation](../../rust/proofs/Relations/M4/OutsideClauses.lean) starts at the parsed root in the graph presented to discovery. Under `OnlyInClauses`, all discovered loads have a pending branch ([`deferred_sites`](../../rust/proofs/Proofs/M4/DeferredSites.lean)). [`pending_offer`](../../rust/proofs/Proofs/M4/PendingOffer.lean) derives the initial cache, queue and eligibility result from the production calls. A scan of such a graph makes no request and leaves no missing eager import. Admission is attempted exactly on a root with clean reports, no structural or meter failure and completed rewrites and exposure. The [family criterion](../../rust/proofs/Proofs/M4/FamilySites.lean) permits arbitrary arms. [`Clauses.requests`, `plain`, `paired`, `invalid`, `refused_host` and `unchanged`](../../rust/proofs/Proofs/M4/ClauseRequest.lean) identify the actual request and the ordered calls at both selection entries. Invalid requests make no selection. A selection that returns without admission preserves the admitted host submission. For every returned initial analysis [the loader proof](../../rust/proofs/Proofs/M4/PendingSource.lean) rules out any saved verdict on an initial pending item, including after reuse, cancellation and syntax rejection. [Selection](../../rust/proofs/Proofs/M4/ClauseResult.lean) preserves the document and written clause address. Every returned admission is published. [Joining](../../rust/proofs/Proofs/M4/ClauseJoin.lean) removes all pending entries for the admitted body and retains the others in order. The [progress equivalence](../../rust/proofs/Proofs/M4/ConfiguredProgress.lean) leaves the support families, total initial analysis and actual requested computations open. The latter include comparison on a host join when both parties were admitted. For a direct receiver whose one written row reads its own inferred input, [`FixedMiss.Receiver.miss`](../../rust/proofs/Proofs/M4/FixedMiss.lean) checks the receiver and consulted opens against [the MOD-10 criterion](../../rust/proofs/Relations/M4/FixedMiss.lean), given graph, scope and detection records. The owner decision of 2026-12-27 requires a closed body's fixed miss before selection with or without Grace. A fixed signature alone is insufficient. [The historical C# difference and merged alignment](../../rust/ELABORATION.md#mod-10-and-grace) concern the unmarked `A = x`, `G() = A.foo` in a loading clause. The historical `3db93d45` observer reports only on selection. The merged comparison requires the initial report. That comparison is finite evidence. An enclosing inferred parameter can supply a missing fallback after selection even when the reader has no pending open. [The detection check](../../rust/katlang-kernel/src/reports/detection.rs) uses [`Gains::settled`](../../rust/katlang-kernel/src/structure/gain.rs) for this dot miss and for bare names. The receiver lemma alone does not establish that fact. In [the settlement control](../../rust/katlang-kernel/tests/work.rs) with a 64 KiB budget, both implementations report only `StaticStructureLimitExceeded`. The 2026-12-28 decision extends fixed absence to bare names. [`FixedMiss.lookup`](../../rust/proofs/Proofs/M4/FixedMiss.lean) checks the consulted opens and the initial occurrence filter given the recorded chain flags and aligned candidate index. [`FixedMiss.immediate`, `residual` and `all_roots`](../../rust/proofs/Proofs/M4/FixedGain.lean) cover the immediate outcomes, the full sequence of potential owners sent to each dependency solver given room for its questions, and the final conjunctive test on propagated answers. A possible name above two providers matters even when neither provider changes. The same test applies to a bare name and an extension fallback. The report-site theorem takes the participation and receiver decisions as inputs. Given [the initial graph and counts](../../rust/proofs/Relations/M4/Propagation.lean), [`Propagation.closure`](../../rust/proofs/Proofs/M4/GainDrain.lean) proves termination and least closure of the worklist, including [repeated dependencies and an unsupported cycle](../../rust/proofs/Proofs/M4/GainExample.lean). [`Propagation.settle` and `ambiguity`](../../rust/proofs/Proofs/M4/GainAnswer.lean) carry that result to the residual questions at the bare and dot report site given the construction calls, graph, lookup and participation facts. Deriving the graph and counters from source, including reuse, and proving correspondence with possible gains remain open. [`FixedMiss.candidates`](../../rust/proofs/Proofs/M4/PromotionIndex.lean) proves which entries an inferred owner's occurrence scan contributes, given valid nodes, aligned storage and room. For both bare names and dot fallbacks, a potential owner above the deciding level can displace an open ambiguity. [`FixedMiss.ambiguity`](../../rust/proofs/Proofs/M4/FixedGain.lean) checks the report site for the immediate cases under the participation and receiver hypotheses. The owner decision agrees with [the later C# comparison](../../rust/ELABORATION.md#when-an-enclosing-owner-can-resolve-an-ambiguity). [`FirstUse.history`](../../rust/proofs/Proofs/M4/FirstUse.lean) reconstructs the scan order and deduplicated diagnostics from a returned closed-body check. A provisional occurrence leaves the name available. [`FirstUse.reported`](../../rust/proofs/Proofs/M4/FirstNotices.lean) derives the exact counts, prefix and overflow state from the prior report summary and counter headroom at any capacity. Construction of the occurrence list and correctness of the individual receiver and owner answers from source remain open. [`FixedMiss.fixed_lists`](../../rust/proofs/Proofs/M4/FixedLists.lean) derives those flags in the last inspection scan given valid slots in parent-before-child order. Establishing that order and computing the preceding module-dependency marks from the parser are separate obligations. Fixed ambiguity and reserved `load` also report before selection across Grace spellings. [The additional historical C# differences](../../rust/ELABORATION.md#mod-10-and-grace) cover both outcomes of a name in an enclosing inferred list and the two lexical errors. [Grace on an opened name](../../rust/ELABORATION.md#when-grace-names-an-opened-property) uses the fixed reason for either spelling. [`GraceReason.fixed` and `decision`](../../rust/proofs/Proofs/M4/GraceReason.lean) derive the immediate report with no potentially intervening owner and the answer of the least closure for a nonempty owner list, given the occurrence and lookup facts and, in the latter case, the two construction calls and initial graph invariants. `supply` requires a surviving provider as well when an open can intervene. [`FixedMiss.can_promote`](../../rust/proofs/Proofs/M4/FixedGain.lean) excludes a member fallback of the four intrinsics and admits a bare use. [`calculation_receiver` and `Receiver.retains`](../../rust/proofs/Proofs/M4/FixedMiss.lean) cover the summary test and the retaining miss on the specified direct input. The required `Early`, `afterOwner`, `StableAbsent`, `AmbiguityTiming`, `GraceTiming`, `afterGrace` and `IntrinsicTiming` outcomes from source remain open. The open `ReportHistory` obligation requires [`ClosedTiming`](../../rust/proofs/Relations/M4/RequiredViews.lean) from the submitted text at each capacity for the three spellings and the load-dependent control. Canonical Lean has no deferred module form. [The reporting trace](../../rust/proofs/Proofs/M4/NoticeSource.lean) composes the actual parser history, acquisition, resolution, recovery, validation, withheld reports and final writes through publication on returning ordinary calls. It includes a static-limit notice even when hidden and proves that syntax errors prevent admission and module requests. [The bulk counter proof](../../rust/proofs/Proofs/M4/NoticeBulk.lean) covers saturation. [The forwarding count](../../rust/proofs/Proofs/M4/NoticeRows.lean) accounts for duplicate binders and shared sibling ranges given the written capture directory, absence of inferred entries there and a valid incoming index. [The rewrite passes](../../rust/proofs/Proofs/M4/NoticeStages.lean) establish the index invariant given the written directories and absence of inferred entries on written rows at the solver outputs, including interrupted recovery. [The returned trace](../../rust/proofs/Proofs/M4/NoticeWitness.lean) needs that solver premise only for nonprovisional results with an unsupplied argument in the rewrite log. It still requires a final count below the machine maximum. Establishing these conditions, general progress, source witnesses, conditional acquisition, deferred verdicts, reuse and materialization remains open. |
| RS-36 | `structural_children`, `structural_budget`, `host_bounds`, `registered_levels`, `parent_order`, `incoming_tokens`, `host_preflight`, [host route](../../rust/proofs/Proofs/M4/HostPassage.lean) | With the stated address space and builder invariants the adapter registers levels and checks handles. The weighted walk decides the inductive finite path bound for a valid layout. [The ordered relation](../../rust/proofs/Relations/M4/FirstRefusal.lean) and [uniqueness proof](../../rust/proofs/Proofs/M4/RefusalOrder.lean) distinguish cycle and depth with their first site, the depth cap and the first offending row on reuse. The composed source check uses 640, the ordinary source and evaluation checks use 300 with distinct weights. The parent walk checks a token beside an activation before identification. Host registration gives each parent handle a distinct token. A parent contributes its opens, properties and parent edge to [structural depth](../../rust/proofs/Relations/M4/StructuralEdges.lean). Its parameter names add no depth. [Registration](../../rust/proofs/Proofs/M4/PrivateViews.lean) establishes that these synthetic views have written heads. The public builder cannot supply fabricated tokens. `host_preflight` reaches the last admission stage. Its [rules](../../rust/proofs/Relations/M4/HostRules.lean) are stated on the unfolded tree and give one verdict. The final walk meters alias contexts and visits. [The alias name index](../../rust/proofs/Proofs/M4/AliasNames.lean) contains precisely the property names with an alias body in the arena. [A bare lexical read outside it](../../rust/proofs/Proofs/M4/AliasTransfer.lean) ends a chain in every context. Excluding that dependency preserves successful checks. Dotted receivers keep their heads. [Host.progress](../../rust/proofs/Proofs/M4/SubmittedMeter.lean) establishes that every request sequence satisfying `Room` and `FitsKeys` returns a decision. A stop follows a successful conflict and duplicate check on that packed graph. [Measured](../../rust/proofs/Proofs/M4/HostValidation.lean) ties the stop to the failure field of the actual loop result, starting with the empty stack and the initial root push. For stops outside the sufficient bounds, an independent derivation of the exact charge sequence for reachable bodies remains open. The [region names](../../rust/proofs/Proofs/M4/RegionExact.lean) of each reached part equal its [external alias heads](../../rust/proofs/Relations/M4/ExternalHeads.lean) when region construction finishes with a clear meter. For a directly shared part, [the visit key](../../rust/proofs/Proofs/M4/RegionKey.lean) cuts an incoming path at its first owner declaring one of those names. [A memoized single edge](../../rust/proofs/Proofs/M4/HostMemo.lean) keeps the entire incoming path when external names remain. Without external names the key uses the empty path across all contexts. The [dotted request families](../../rust/proofs/Relations/M4/DottedRequests.lean) additionally require successful decisions at both entries on the two large shared graphs. With a shared part, an earlier saved entry and intervening completed visits, two paths that differ only by irrelevant inner owners reuse that key (`Calm.diamond`). [Two distinct declaring owners](../../rust/proofs/Proofs/M4/RegionPair.lean) can give opposite alias decisions. These statements require the structural table and the walk invariants. They give no polynomial bound on distinct relevant regions. For every host verdict after the structural check, [`AfterStructure`](../../rust/proofs/Relations/M4/ChargeLimits.lean) separates earlier declaration and duplicate refusals. At the final stage the source limit is equivalent to exceeding one of the two graph bounds. The only other possible limits carry the configured work or storage bound. That fact alone does not establish a first failed charge. [The shared-alias pair](../../rust/proofs/Proofs/M4/AliasChecked.lean) builds two submissions, checks both lexical paths and calculates both admission results, including the cycle site. A resource stop is a separate outcome. For entries that reach algorithm bodies the charge history alone does not establish which limit fails first. [`Regions.screen_flags`](../../rust/proofs/Proofs/M4/RegionScreen.lean) uses every submitted property to justify cutting a free-name list at the empty path when none of its names occurs. The separate [`FitsContexts` obligation](../../rust/proofs/Relations/M4/ContextCost.lean) counts relevant incoming contexts, outgoing positions and alias paths. [Data entries](../../rust/proofs/Proofs/M4/DataContexts.lean) fit the allowance and [the minimum size guarantee](../../rust/proofs/Proofs/M4/DataBytes.lean) separately. [Actual submissions](../../rust/proofs/Proofs/M4/HostDecisions.lean) determine a result on every in-domain request list. [The dotted families](../../rust/proofs/Proofs/M4/DottedSubmission.lean) have unique input requests and successful construction for both entry kinds. For well-formed submissions under the request and key bounds, [cover_safe](../../rust/proofs/Proofs/M4/HostCovered.lean) excludes limits under `FitsContexts`. It composes [the allowance after initialization](../../rust/proofs/Proofs/M4/HostAllowanceSubmit.lean) with the [validation loop](../../rust/proofs/Proofs/M4/HostLoopCost.lean), including [memo reuse](../../rust/proofs/Proofs/M4/HostProbeCost.lean) and the [alias chase](../../rust/proofs/Proofs/M4/HostChaseCost.lean). For every matching request list, entry and trace in both dotted families, [dotted_family_admitted](../../rust/proofs/Proofs/M4/DottedAdmission.lean) proves `FamilyAnswers` on the actual submission, including the region and stack charges. [Small.fits](../../rust/proofs/Proofs/M4/HostSmallFits.lean) obtains the same context bound after structural success at size at most eight. It uses [at most 24 reached parts](../../rust/proofs/Proofs/M4/HostSmallSlots.lean), [two possible contexts per part](../../rust/proofs/Proofs/M4/HostSmallFrames.lean) and [closure under alias steps](../../rust/proofs/Proofs/M4/HostSmallPlaces.lean). [metered_answers and host_decision_bound](../../rust/proofs/Proofs/M4/HostDecisionProof.lean) discharge `MeteredAnswers` and compose both conjuncts of `HostRules.decisions` to prove `Completion.HostDecisionBound`. The bound permits a semantic refusal. RS-37 covers the exact charges for data. |
| RS-37 | `submission_verdict`, `host_verdict`, `host_literal`, `stored_representations`, `admission_errors`, [request record](../../rust/proofs/Relations/M4/SubmissionRecord.lean), [closed example](../../rust/proofs/Proofs/M4/HostExample.lean), [priority](../../rust/proofs/Relations/M4/Priority.lean), [differences](../../rust/proofs/Proofs/M4/Differences.lean), [nested wiring](../../rust/proofs/Proofs/M4/Wiring.lean) | The caller supplies requests within `Host.Input.Room`. The builder theorem relates the calls, returned handles and recorded fields and supplies the bounds for `host_verdict` on built, compact submissions. The verdict field after the handle and depth checks needs space for names and either distinct identities or space for declaration tapes. `FitsKeys` suffices for tape space. The [written field](../../rust/proofs/Relations/M4/Obligations.lean) of `HostAnswer` carries the first conflict under the full stored-number rule on that same packed graph through `submission_verdict`. [The Boolean pair](../../rust/proofs/Proofs/M4/BooleanConflict.lean) uses it from the caller requests. A [representable entry](../../rust/proofs/Relations/M4/HostImage.lean) has a unique canonical image. Subject to the numeric condition below and absent a resource stop, the incoming check succeeds, identification preserves the image, and admission agrees with `checkProgramAdmission` for programs or `checkAlgorithmAdmission` for labeled algorithms. Only the program case gives the `withAdmittedProgram` guarantee, including unchanged evaluator state on refusal. On a declaration refusal with repeated identities, `HostTree.Plain` requires one stored form per integer across numeric expressions and clause patterns. The separate written rule compares all stored bits. [The builder and verdict proofs](../../rust/proofs/Proofs/M4/SubmittedVerdict.lean) share one submission. For an entry that [reaches only expressions and bundles](../../rust/proofs/Relations/M4/DataRoot.lean), [the final meter check](../../rust/proofs/Proofs/M4/HostSpace.lean) gives exactly the verdict of [the independent charge sequence](../../rust/proofs/Relations/M4/PlainLedger.lean), including which limit fails first. [The shared literal](../../rust/proofs/Proofs/M4/SharedBill.lean) exercises repeated visits. [The data submission theorem](../../rust/proofs/Proofs/M4/DataSubmission.lean) starts at body-free requests, covers invalid handles and the structural limit, and characterizes admission by [the distinct-part and incoming-edge charges](../../rust/proofs/Relations/M4/DataEntry.lean). [`graph_iff`](../../rust/proofs/Proofs/M4/DataBill.lean) relates the sequence to two work units plus one per distinct reached part and two per outgoing position, with three storage units per distinct shared part. The shared literal uses eleven work units and three storage units. Repeated visits pay for work and reuse the stored key. `reachable_submission` also allows unused declarations. They count toward size. [One submission](../../rust/proofs/Proofs/M4/UnusedConflict.lean) admits a boolean entry and rejects the list entry that reaches two conflicting declarations. The two outputs `1` and `1.0` of declaration 14 violate `Plain` despite being integers. At `c7bf4f8a` [`HostTree.structural_agreement`](../../rust/proofs/Proofs/M4/TreeCompared.lean) proves `StructuralAgreement` without premises using [`WrittenTargetView.agree_iff`](../../lean/KatLangArityLaws/WrittenTargetView.lean) and [`WrittenDeclarationLaws.parameterPatternListsAgree_iff` and `clausePatternsAgree_iff`](../../lean/KatLangArityLaws/WrittenDeclarationLaws.lean). A nested block is compared by identity in the expression view and its wiring is checked separately. No declaration comparison assumes injectivity of a printer. [Canonical controls](../../rust/proofs/Proofs/M4/HostWitness.lean) compare `true` and `false` at identity 14, single binders and clause heads, with equality controls. See [E-18.13](#e-1813-provability-boundary). Translation agrees with `AdmissionViolation.toError` for translatable violations. Unpaired surrogates, noninteger numbers, literals in ordinary parameter lists and `meta` or unpacking in clause heads lie outside the canonical image domain. [SourceAdmission.check_root](../../rust/proofs/Proofs/M4/SourceAdmission.lean) proves the wrapper and first decision on a bounded graph without pending bodies or host levels. It checks structure, conflicting declarations, duplicate names and the remaining rules in order. [SourceAdmission.published](../../rust/proofs/Proofs/M4/PublicationDecision.lean) provides the same meter trace on a stop under `Prepared` and connects a returned configured analysis to this same graph under `Prepared`. Eligibility and suppression of execution on refusal need no storage premise. [The source entry](../../rust/proofs/Proofs/M4/AdmissionRecords.lean) fixes the final wrapper and the empty access and host tables for all admission verdicts. [Structural edges](../../rust/proofs/Proofs/M4/HostTermsRead.lean) also cover retained Grace nodes and holes. [SourceAdmission.source_declaration_order](../../rust/proofs/Proofs/M4/SourceDeclOrder.lean) proves the declaration order of a returned scan under the wrapper and remaining bounds. It marks skipped pending bodies, stops before their children and rules out any parent level. [Filtering that tour](../../rust/proofs/Proofs/M4/ActiveNetwork.lean) gives the written sequence, the equivalence of a clear repeated flag with distinct identities, and the first same-level duplicate. [SourceAdmission.ordered](../../rust/proofs/Proofs/M4/AdmissionSequence.lean) supplies `Stages.order` to [the original source coverage proof](../../rust/proofs/Proofs/M4/AdmissionCoverage.lean). [The same scan](../../rust/proofs/Proofs/M4/SourceSequence.lean) finishes each active part after its children and has precisely the filtered first encounters in its postorder log. [Distinct identities](../../rust/proofs/Proofs/M4/SourceDistinct.lean) give a faithful inventory and no conflict without running the tracker. [A successful tracker insertion](../../rust/proofs/Proofs/M4/SourceTracker.lean) preserves earlier labels and their field descriptions. [The returned fill loop](../../rust/proofs/Proofs/M4/SourceKeyFill.lean) gives exact classes for the active postorder, including family keys with pending arms. [SourceAdmission.source_first_conflict](../../rust/proofs/Proofs/M4/SourceFirstConflict.lean) gives the first conflict on either path. [SourceAdmission.checked](../../rust/proofs/Proofs/M4/SourceChecks.lean) supplies `Checks.inventory` from the original scan premises with validation separate. [SourceAdmission.source_alias_index](../../rust/proofs/Proofs/M4/SourceAliasIndex.lean) proves alignment and exact membership of the returned active index on the selected network. The submitted alias and the body declaring its leading name are independent witnesses. [SourceAdmission.validated_iff_judges](../../rust/proofs/Proofs/M4/SourceSelection.lean) identifies selection for the validator's actual marks. The validation judgment remains separate. The same module supplies both fields of `Checks` given a decision on those marks and proves them for graphs without pending bodies under `DirectSpace`. [path_submitted](../../rust/proofs/Proofs/M4/SourceKeptPath.lean) proves submission of the owners on a path of marked handles. Descent, module reset, region cuts, [alias traversal and production extension](../../rust/proofs/Proofs/M4/SourcePathStep.lean) preserve this path invariant. [The scan length](../../rust/proofs/Proofs/M4/SourceScanBound.lean) is bounded by the part count. With no pending body and sufficient capacity for parts, property occurrences and names, [the host walk](../../rust/proofs/Proofs/M4/SourceDirectDecision.lean) gives a decision using the active marks. [SourceAdmission.limit_direct](../../rust/proofs/Proofs/M4/SourceStopTable.lean) and [coverage_pending_iff](../../rust/proofs/Proofs/M4/SourcePendingLimits.lean) characterize the historical specification `SourceOutcomes SourceDecision`. It excludes every limit on a graph with a pending body. [The ordinary-source regression](../../rust/katlang-kernel/tests/work.rs) reaches the work limit with one pending clause. [PendingValidation](../../rust/proofs/Relations/M4/PendingValidation.lean) permits only the exact stop of the standard source validator, after full preflight and both naming checks. It requires the returned clock, the initial meter, the charge accounts and the same reason. [pending_meter and unchanged_decision](../../rust/proofs/Proofs/M4/SourcePendingVerdict.lean) prove necessity and preserve the original decision on every nonpending graph and every non-limit result. The host claims are unchanged. [validation_start](../../rust/proofs/Proofs/M4/SourceRegionTrace.lean) treats the region scan. [loop_charge](../../rust/proofs/Proofs/M4/SourceLoopCharges.lean) follows the actual validator transitions given the charges of the alias check. [pending_checks_iff](../../rust/proofs/Proofs/M4/SourcePendingChecks.lean) still characterizes the clean path. [source_threshold](../../rust/proofs/Proofs/M4/SourceMeterThreshold.lean) identifies the source-size stop on a final graph above the threshold after the preceding checks. [wrapper_boundary](../../rust/proofs/Proofs/M4/SourceWrapperUnits.lean) counts one additional node and link. Under the physical child bounds, [pending_headroom](../../rust/proofs/Proofs/M4/SourceHeadroom.lean) derives strict bounds before wrapping from pending safety and successful preceding checks. [Caller storage](../../rust/proofs/Proofs/M4/SourceLinkBudget.lean) permits a single operation with as many parameters as the link cap. This leaves reachability after elaboration open. [probe_at](../../rust/proofs/Proofs/M4/SourceProbe.lean) obtains the exact per-part sharing and postorder facts for [priced_first_at](../../rust/proofs/Proofs/M4/HostMemo.lean). The registered host theorem keeps its survey premise. [source_member_index](../../rust/proofs/Proofs/M4/SourceMemberIndex.lean) proves alignment and agreement with the first declared body or absence on the same returned scan at each submitted owner. [source_region and source_first](../../rust/proofs/Proofs/M4/SourceRegionMembers.lean) use this pointwise on submitted paths and derive submission for paths retained by the actual marks. The live state, region storage, width, free names and path code remain explicit. [region_inputs](../../rust/proofs/Proofs/M4/SourceRegionChildren.lean) proves that a skipped child adds no inputs on a recorded prefix. [entry_regions](../../rust/proofs/Proofs/M4/SourceRegionRows.lean) derives valid storage and exact external names for all reached parts from the real postorder and clean entry, conditional on RegionStep for each successful record. [put_region](../../rust/proofs/Proofs/M4/SourceRegionPut.lean) handles the actual write, including the zero slot for a module or parent level, given the returned collector's list invariant. [region_step](../../rust/proofs/Proofs/M4/SourceRegionCollectors.lean) supplies the member row for the current level. [source_region_collectors](../../rust/proofs/Proofs/M4/SourceRegionGather.lean) discharges both collector cases on a returned scan. It follows physical reads in order, preserves the earlier rows and meter accounting even on a failed meter, and establishes the guarded name equivalence for the selected graph. [wrapper_turn](../../rust/proofs/Proofs/M4/SourceWrapperTurn.lean) proves the wrapper enters on a fresh catalog in a returned clean walk. [walk_with_collectors](../../rust/proofs/Proofs/M4/SourceGatheredWalk.lean) supplies that proof to [walk_after_wrapper](../../rust/proofs/Proofs/M4/SourceWalkContinuation.lean), leaving the original continuation from the first More frame. [wrapper_next](../../rust/proofs/Proofs/M4/SourceWrapperChild.lean) schedules the physical child before resumption. [wrapper_height](../../rust/proofs/Proofs/M4/SourceWrapperHeight.lean) excludes a catalog hit on the unfinished wrapper at the smaller height. [walk_from_body](../../rust/proofs/Proofs/M4/SourceBodyVisit.lean) handles a pending root and reduces the remaining walk to a nonpending body visit. [VisitNames.reuse](../../rust/proofs/Proofs/M4/SourceVisitReuse.lean) transports a passing visit to a matching region given the selected free names, marks, parent and source bounds and availability of every alias definition. [targets_from_rewrite](../../rust/proofs/Proofs/M4/SourceRewriteWalk.lean) proves availability from [the returned rewrite](../../rust/proofs/Proofs/M4/SourceAliasAvailability.lean), identity stamping and the wrapper, given the branch and summary facts before rewrite. [initial_branches](../../rust/proofs/Proofs/M4/SourceBranchInitial.lean) uses [the initial summary](../../rust/proofs/Proofs/M4/SourceBranchSummary.lean). [The last input ordering pass](../../rust/proofs/Proofs/M4/SourceBranchOrder.lean) preserves both fields. [settled_branches](../../rust/proofs/Proofs/M4/SourceBranchRounds.lean) proves both summary facts for the returned settlement using [the primary step](../../rust/proofs/Proofs/M4/SourceLayerBranches.lean) and [the final projection and recovery](../../rust/proofs/Proofs/M4/SourceFinalBranches.lean). [Signature completion](../../rust/proofs/Proofs/M4/SignaturePlacement.lean) preserves kind and pending flags in order. [The discovery proof](../../rust/proofs/Proofs/M4/SourceDiscoveryArms.lean) identifies the conditional family and arm for each waiting site. [The deferred visit](../../rust/proofs/Proofs/M4/SourceBranchVisit.lean) preserves the classification of waiting and queued handles given their corresponding branch facts. [visit_entry](../../rust/proofs/Proofs/M4/SourceVisitEntry.lean) handles selected frames, including module resets and memo hits, given [AlgorithmChecks](../../rust/proofs/Proofs/M4/SourceVisitBody.lean) for the actual head and alias calls. [algorithm_checks](../../rust/proofs/Proofs/M4/SourceAlgorithmChecks.lean) supplies the local contract under the source graph bounds, name count bound and alias availability. It uses [the physical order](../../rust/proofs/Proofs/M4/SourcePhysicalOrder.lean) for heads and [the selected field](../../rust/proofs/Proofs/M4/SourceAlgorithmField.lean) for alias checks. [walk_from_algorithms](../../rust/proofs/Proofs/M4/SourceWalkLocal.lean) reduces the continuation to those local checks and alias availability. It uses [ordered child visits](../../rust/proofs/Proofs/M4/SourceVisitChildren.lean) and [induction on selected height](../../rust/proofs/Proofs/M4/SourceVisitAll.lean) under a clean final meter. [walk_with_algorithms](../../rust/proofs/Proofs/M4/SourceGatheredWalk.lean) composes those reductions with the collector proof. A full survey of skipped parts does not follow. [Waiting.step](../../rust/proofs/Proofs/M4/SourceWaitingStep.lean) handles the pending frame in isolation given aligned shared marks, region storage and a live validator. A new key uses region zero. The meter can still fail. [SourceAdmission.source_sharing](../../rust/proofs/Proofs/M4/SourceSharing.lean) supplies alignment and proves that marks on available parts agree with multiplicity after filtering. [SourceAdmission.pending_child](../../rust/proofs/Proofs/M4/SourceWaitingChild.lean) removes a pending frame from a returned validation loop with a clean final meter, using region storage and a live validator. [coverage_from_rewrite](../../rust/proofs/Proofs/M4/SourceTargetCoverage.lean) combines the filtered walk with the separate direct decision. [coverage_from_selection](../../rust/proofs/Proofs/M4/SourceChargedCoverage.lean) supplies the remaining [alias charges](../../rust/proofs/Proofs/M4/SourceAliasCharges.lean). [Detection](../../rust/proofs/Proofs/M4/SourceDetectedBranches.lean) preserves every body kind and pending flag. [The rewrite input proof](../../rust/proofs/Proofs/M4/SourceSettledRewrite.lean) uses the acquired branch kind to identify the original solver slot. [coverage_from_acquisition](../../rust/proofs/Proofs/M4/SourceWaitingCoverage.lean) reduces the rewrite premise to the acquired graph. [Document append](../../rust/proofs/Proofs/M4/SourceAppendPending.lean) and [the prelude](../../rust/proofs/Proofs/M4/SourcePreludeBranches.lean) initialise new slots with a clear pending flag. [Assignments](../../rust/proofs/Proofs/M4/SourceAssignmentBranches.lean) preserve old kinds and arms. [The owner loops](../../rust/proofs/Proofs/M4/SourceBranchOwners.lean) establish a stored branch for every new conditional arm. [The initial graph](../../rust/proofs/Proofs/M4/SourceBranchStart.lean), [marking](../../rust/proofs/Proofs/M4/SourceBranchMarks.lean) and [recovery](../../rust/proofs/Proofs/M4/SourceBranchLoad.lean) account for these branch facts. [The tighter allocation and scan rates](../../rust/proofs/Proofs/M4/SourceNarrowRates.lean) satisfy the aggregate ceiling on both widths. [Fresh requests](../../rust/proofs/Proofs/M4/SourceLoadFresh.lean), [postponement](../../rust/proofs/Proofs/M4/SourceLoadChanges.lean), [completion and reuse](../../rust/proofs/Proofs/M4/SourceLoadPublication.lean) preserve the return invariant under their respective step hypotheses. [SiteReads](../../rust/proofs/Proofs/M4/SourceLoadSites.lean) ties the stored member and static spelling to the scan. [ScanRows.of_scan](../../rust/proofs/Proofs/M4/SourceScanRows.lean) uses reachability and single use to prove the node bounds and distinctness. [BeforeTag.regions](../../rust/proofs/Proofs/M4/SourceScanChild.lean) carries child discovery through the module tag. [OnStack.fetch](../../rust/proofs/Proofs/M4/SourceSiteEntry.lean) preserves physical reads through fresh requests. [Walking.take](../../rust/proofs/Proofs/M4/SourceLoadStep.lean) establishes step progress and rank decrease under the current site conditions. [root_scan](../../rust/proofs/Proofs/M4/SourceRootScan.lean) extends source separation over native installation and later names. [Journey.locations](../../rust/proofs/Proofs/M4/SourceChildAddress.lean) places static loads in the requesting document. [Journey.files](../../rust/proofs/Proofs/M4/SourceChildRecord.lean) and [Journey.frames](../../rust/proofs/Proofs/M4/SourceWaitingFrames.lean) retain the child's source, canonical target and first-splice condition. [file_root](../../rust/proofs/Proofs/M4/SourceInstalledRoot.lean) bounds an installed root by the current body table. [physical_sites](../../rust/proofs/Proofs/M4/SourcePhysicalSites.lean) proves that other waiting calls retain their reads across both kinds of splice. [Journey.access](../../rust/proofs/Proofs/M4/SourceGraphAccess.lean) uses the recorded root at both splice sites to preserve addressability. [Journey.outputs](../../rust/proofs/Proofs/M4/SourceRootOwners.lean) identifies the owner of a pending directive in an inferred root's output. [Both splice cases](../../rust/proofs/Proofs/M4/SourceHolderEvents.lean) rule out this owner for the remaining tasks. [holders_from_scans](../../rust/proofs/Proofs/M4/SourceHolderRun.lean) derives the converse holder test given the rate, clean-root separation, the two initial scan facts and the output bound for new members. [walk_at_sites, supplied_at_sites and acquire_at_sites](../../rust/proofs/Proofs/M4/SourceWalkSites.lean) instantiate [plan_from_heads](../../rust/proofs/Proofs/M4/SourceLoadStart.lean) at rate 380 subject to clean-root separation, the converse holder test and discovery regions for fresh children. [document_walk](../../rust/proofs/Proofs/M4/SourceDocumentWalk.lean) now applies the [holder proofs](../../rust/proofs/Proofs/M4/SourceHolderReport.lean) and excludes [native members](../../rust/proofs/Proofs/M4/SourcePreludeHolder.lean). [Journey.slots](../../rust/proofs/Proofs/M4/SourceSlotSteps.lean) maintains the structural reserve through loader transitions given a document price and append bound. [supplied_from_documents and acquire_from_documents](../../rust/proofs/Proofs/M4/SourceDocumentLoad.lean) discharge the append bound with [source_child_footprint](../../rust/proofs/Proofs/M4/SourceChildFootprint.lean). The [parser footprint](../../rust/proofs/Proofs/M4/MeterDocument.lean) pays for [slot_price](../../rust/proofs/Proofs/M4/SourceSlotPrice.lean) without changing the 380 per unit and 296 fixed bound. [supplied_of_occurrences](../../rust/proofs/Proofs/M4/SourceDiscoveryCount.lean) constructs the discovery requests for families and deconstructions and obtains child addresses on the actual loader path. It still needs `Expansion.Documents` and `LiveDeclarations` from the parser. [Journey.recovered](../../rust/proofs/Proofs/M4/SourceRecoveredSpace.lean) pays for the recovery slot and traversal from the loader history, including the [fresh module step](../../rust/proofs/Proofs/M4/SourceRowMount.lean) and cache hits. [Expansion.progress](../../rust/proofs/Proofs/M4/SourceBlockedScan.lean) still requires occurrence balance for partial parses with a root as well as the two clean parser facts. The remaining progress obligations include support, completion at a scheduled root and arm progress. [Initial lookup after loading](../../rust/proofs/Proofs/M4/SourceLoadedLookup.lean) leaves provider answers, totality and lookup witnesses open. [Placement.appends](../../rust/proofs/Proofs/M4/SourceTranslatedSites.lean) derives member, arm, block and generated-slot origins. [Placement.access_from_documents](../../rust/proofs/Proofs/M4/SourceActualSites.lean) supplies prelude placement and leaves the clean parser facts, lookup and access witnesses open. [Incoming.balanced](../../rust/proofs/Proofs/M4/SourceBalancedJobs.lean) proves occurrence balance from unique uses of live rows and blocks, including recovered parses with roots. It derives declaration uses from the actual scope positions. [Scan.declarations](../../rust/proofs/Proofs/M4/SourceScanZone.lean) proves termination for a bounded subtree with local property ownership and no parent levels. [scanned_copy](../../rust/proofs/Proofs/M4/SourceCopyCatalog.lean) uses both bounds from the original comparison table. [Distinct postorder](../../rust/proofs/Proofs/M4/SourceJoinFinishedOnce.lean) and [incoming row edges](../../rust/proofs/Proofs/M4/SourceJoinRowUse.lean) now follow from the returned scan itself. [progress_of_resume](../../rust/proofs/Proofs/M4/SourceClauseSelect.lean) obtains fresh selection and initialization. [resume_after_load](../../rust/proofs/Proofs/M4/SourceHearing.lean) separates failure before compilation from the attached root check. [at_family](../../rust/proofs/Proofs/M4/SourceClauseJudge.lean) proves both writes and refusal recording given the root check, depth, admitted view, recording and rollback conditions. [finite_from](../../rust/proofs/Proofs/M4/SourceDepthPath.lean) bounds the retry on a reachable acyclic diagram with twelve units per vertex. [at_renewal](../../rust/proofs/Proofs/M4/SourceRenewalInputs.lean) gives membership and length of the requested roots. [Grouping](../../rust/proofs/Proofs/M4/SourceFrontierGroup.lean) preserves the live use count even when the parser copies a block form. [Properties](../../rust/proofs/Proofs/M4/SourceFrontierProperty.lean) and [calls](../../rust/proofs/Proofs/M4/SourceFrontierCall.lean) transfer the live roots to the enclosing scope and the result expression respectively, with the stopped call handled separately. [progress_of_actions](../../rust/proofs/Proofs/M4/SourceParserApply.lean) derives the document and reachability conditions from preservation at each parser action. [patterns_of_frame](../../rust/proofs/Proofs/M4/SourceParserTail.lean) reduces the pattern case to the tables and stack frames changed by the pattern parser. Recovery of an [open](../../rust/proofs/Proofs/M4/SourceFrontierOpen.lean) preserves the live use count. [Comparison](../../rust/proofs/Proofs/M4/SourceCompareBodies.lean) preserves the declaring paths of its operands on clean returns, including suspended chains. [renew_after_copy](../../rust/proofs/Proofs/M4/SourceRemapped.lean) uses both remapping loops on the actual vectors, given a returned copy with aligned indexes and recorded origins. Support, scheduling, parser actions, copying, loading, compilation, the remaining admission and renewal premises and subtree bounds remain open. [coverage_from_loads](../../rust/proofs/Proofs/M4/SourceBranchCoverage.lean) still requires the resulting supplied-table proof for clean parses, configured totality, graph and storage bounds and the strict name bound on pending graphs. Admission when a body joins a run remains open. |
| RS-38 | `admitted_execution`, [`RustM3.Projection.classification`, `run_rejection`, `result_from_graph` and `integrated_observation`](../../rust/proofs/Proofs/M4/Handoff.lean) | A reported execution requires admission and the ready gate on the actual root, the executable program reconstructed from that graph and its executed result. An argument position must agree with the selected binding in the admitted program ([position proof](../../rust/proofs/Proofs/M4/ResolvedPosition.lean)). Uniqueness of the projection gives RS-17 and RS-18 on matching in-domain executions. In the forward direction, [`Sheet.source_worksheet`](../../rust/proofs/Proofs/M4/SourceWorksheet.lean) uses the actual M3 image, document, lowered graph and admitted native analysis. Given the lowering budget and the [frame for the preserved fragment](../../rust/proofs/Relations/M4/SheetFrame.lean), it gives a successful public run and the M2 result, trace and state. [`capture_index`](../../rust/proofs/Proofs/M4/SourceReady.lean) derives consistency of the capture index from that analysis. [`run_diagnosed`](../../rust/proofs/Proofs/M4/ForwardHandoff.lean) needs only M2 input, an original diagnosis and a returned analysis. It retains the diagnostic image and proves absence of admission and execution. [`run_cutoff`](../../rust/proofs/Proofs/M4/SourceCutoff.lean) distinguishes a blocked analysis, a missing input and a source over the limit after the gate for an inferred root. [`beyond`](../../rust/proofs/Proofs/M4/Threshold.lean) classifies every returned delivery above 4,096 units for any root kind. [`RunCoverage`](../../rust/proofs/Relations/TotalExecution.lean) guarantees a projected result and classifies a production delivery conditional on its return. [`DeliveryProof.no_invariant`](../../rust/proofs/Proofs/M4/DeliveredLimit.lean) excludes a returned invariant limit for every source slice. The [two indexed traversals](../../rust/proofs/Proofs/M4/Slots.lean) and [property read](../../rust/proofs/Proofs/M4/Program.lean) exclude extra invariant limits in the integrated projection. `DeliveryProof.coverage` retains the need to prove analysis and each admitted execution total as well as all three boundary witnesses. The [M3 map](../../rust/proofs/M3-claims.tsv) uses both [statement and dependency digests](../../rust/scripts/ClaimSurface.py). Its 15 `Covered` witnesses and three `Rejected` witnesses concern `Projected`. The [required claims](../../rust/proofs/Relations/M4/Completion.lean) include production progress, agreement on the M2 domain, selected body requests, settled lookup queries and signature read and layout conditions. The [required examples](../../rust/proofs/Relations/M4/RequiredViews.lean) require a public provider, a lifted read, three stored dot paths with the failed read identified, the canonical captured-member refusal, a late root input and the complete two-error history on a double-quoted open target at every cap. These obligations remain open and do not exhaust the required construction proofs. The configured goals assume a [necessary input storage bound](../../rust/proofs/Relations/M4/CallerTables.lean) on the operation and resource tables. [`CallerTables.room`](../../rust/proofs/Proofs/M4/CallerTables.lean) shows arithmetic headroom for their counts. `ProductionCoverage` includes the actual result and admission at 4,095, 4,096 and 4,097 units for the padded identity. The default [audit](../../rust/scripts/ProofInventory.ps1) requires the structural proof and all ten end-to-end goals. [ParserStorage](../../rust/proofs/Proofs/M4/MeterStorage.lean) and [HostDecisionBound](../../rust/proofs/Proofs/M4/HostDecisionProof.lean) are proved. The other eight goals remain open. [Statement digests](../../rust/scripts/GoalSurface.py) track all 45 compiled propositions and their transitive local dependencies. The [required list](../../rust/proofs/KatLangRust.lean) now names 4727 M4 theorem types. The [historical table](../../rust/proofs/M4-theorems.tsv) still has 376 entries. Reviewing and pinning the new statements and their transitive dependencies remains a required gate. The controls weaken a goal directly, remove a diagnostic site, exchange the two imported destinations, weaken a structural equivalence, make the numeric condition impossible and add a false premise to a required theorem. The baseline pins the terms for review and cannot attest to their adequacy. Its list alone cannot certify M4. Justifying actual resource charges, a sufficient host bound and admission of joined or selected bodies remain open. [Fragment agreement](../../rust/proofs/Proofs/M4/FragmentDelivery.lean) is equivalent to analyzer progress on the M2 domain and successful admission and elaboration on clean inputs. The empty signature, exposure gate and execution conclusion then follow. The full construction of the frame, the inferred kind of the root, integrated existence and admission for every eligible input, and general post-syntax safety remain open. |

**Trust and interpretation.** RS-1 through RS-29 apply. The inputs include
pre-authorized host signatures, canonical resource identities, grants,
responses and budgets. The [differential checks](../../rust/ELABORATION.md#comparing-the-stages)
are executable evidence only. They neither specify the language nor supply
a theorem premise. Native string and graph adapters outside the extracted
kernel, process I/O, allocation, stack and compiler behavior require
separate evidence. The [extraction](../../rust/scripts/Extract.ps1) and
[proof inventory](../../rust/scripts/ProofInventory.ps1) distinguish
production calls, supplemental definitions and executable observations.
The M4 regeneration on the merged tree produced the same development
and release kernel bytes with SHA-256
`10eada1dc4cc95e85f5a9f8060b0600e6f21070113d6619baecf04e19cfac306`.
The proof dependency stays at `c7bf4f8a`. The [focused comparison](../../rust/scripts/semantic/Current.py)
uses C# `b9e8299c` and keeps `4438a02e` separately. The merged compiler
agrees on all 12 previously differing provider-only Grace cases. Two
[marked-receiver controls](../../rust/ELABORATION.md#when-grace-names-an-opened-property)
still differ in diagnostic timing. These observations leave the
source-level `ReportHistory` obligation open.
No general evaluator correspondence beyond the fragment is claimed.

## Evaluator and heap

| Id | Proposition, domain | Definition concerned | Result | Premises and their status | Category | Remaining bridge |
| --- | --- | --- | --- | --- | --- | --- |
| E-1 | Production operation completes with `r` iff the fuel core does; a completed outcome is its body over production, and a completed body run over production is production's outcome. All calls, all entry states | `evalUnbounded`, `evalFuel`, `evalStep` | `production_completes_iff`, `production_unfolds`, `invariant_transfer` (`EvaluatorCore.lean`). The fuel laws they rest on use `evalStep_monotone`, which is derived from the ordered-dialogue witness of E-26 (`evalStep_sequential`, `Sequential.monotone`). The same witness gives finite use (`EvaluatorCore.lean` § Finite use). Every large enough fuel iterate answers a completed production request exactly (`evalFuel_eventually`), so every sequential computation that completes over production is exactly its run over every large enough fuel iterate (`Sequential.fuel_eventually`, an instance of E-26's `Dialogue.run_eventually`). `WhileRoundProduction.lean` states this as `Sequential.fuelReached` and `Sequential.finite`. For a body given by a step equation, `finite_of_step` derives finiteness from the evaluator call's dialogue. Concrete callers use `production_eq_of_step` for a completed outcome and exit state, `production_completes_iff_of_step` for completion in either direction, and `FiniteLoopSurface.production_ok_of_step` for success. Concrete computations take their finiteness from `finite_of_step` or from `Sequential.finite` of their dialogue; [§ Retired finite-use names](#retired-finite-use-names) maps the retired per-computation lemmas to these replacements. The converse of unfolding, for every call: `production_folds`, with `production_completes_iff_step`. With no premise: the equation up to the normalization of incompleteness, `production_fixpoint`, and production's exact outcome read off its body, `production_eq_step_or_entry`. Kernel counterexamples mark the limits (`FiniteUseBoundaries.lean`): no fuel serves every call or every entry state (`no_uniform_bound_over_calls`, `no_uniform_bound_over_states`), `FuelReached` needs its completion premise (`premise_free_fuelReached_false`), the raw fixed-point equation is false (`raw_fixpoint_false`), a monotone computation need not be reached at finite fuel (`askAll_not_fuelReached`), and a `Finite` one need not have a dialogue (`inspectBad_not_sequential`). The last two state-based counterexamples use a recursive map callback entering with one ready argument (`recursive_never_completes`, `body_runL`). | Finite use assumes that the run over production completes. Each such run has its own fuel threshold. `production_folds` assumes that the body completes, including with an ordinary error, and preserves its exit state. When the body is incomplete, normalization gives `(.incomplete, {})` on both sides. That outcome is a constructor of `EvalOutcome`, not an `Error` (RUN-03, the Q-82 decision of 2026-12-16), so a completed outcome is a value or any ordinary error, with no premise on the error. Before normalization production keeps the entry state (`production_incomplete_state`) and the body may retain a different state. The four historical corollaries whose `Finite` or fuel premise was unused are retired; [§ Retired finite-use names](#retired-finite-use-names) maps each to its replacement. "All calls" covers every constructor of `EvalCall`. The 22 derived operations forward another operation or project its result. These include the value projections (`*_is_counted_projection`, including `eval_is_counted_projection` in `EvaluatorCore.lean`, which binds `evalCounted` and returns the first component on success, propagating failure), `lookupLexical` (the algorithm of the resolved property) and `evalCaptureCountedCore` (the counted output of a prepared capture). The address-invariant proof unfolds these operations at their use sites | Production Lean | Divergence in general (one program, the whole read of E-24 (vii)'s `F(1)` witness, is proved never to complete) |
| E-19 | Evaluator installation: that an evaluator operation CALLS a total helper is an equation of its core body. Every evaluator answer `rec`; completed production runs through E-1 | `EvalBody.*`: the arms of `evalCounted`, the VALUE and CALLABLE shells, callee resolution, the alias chase, supply formation and the binder call sites, the builtin dispatch, the call-reference intrinsics, the spread, the output-row loop | `production_installed` and the per-body equations of `EvaluatorInstallation.lean`, among them `demand_installs`, `supplied_expression_is_evalCounted`, `projection_installs`, `parameter_projection_installs`, `callee_installs`, `alias_chase_installs`, `alias_value_installs`, `param_arm`, `index_arm`, `capture_arm`, `spread_installs`, `supply_spread_installs`, `resolved_call_forms_supply`, `user_call_installs`, `user_callback_installs`, `user_head_binds`, `view_unpacking_installs`, `user_supply_binds`, `family_supply_selects`, `user_step_binds`, `family_step_selects`, `zero_argument_demand_binds`, `property_demand_binds`, `sequence_builtin_installs`, `sequence_builtin_binding_installs`, `sequence_builtin_control_step`, `sequence_builtin_item_demand_installs`, `sequence_builtin_arity_gate`, `first_arm`, `last_arm`, `count_arm`, `atoms_arm`, `if_arm`, `filter_step`, `logical_arm` (the short circuit of `and`/`or`), `xor_arm`, `logical_arm_decided` and `logical_arm_left_failure` (a decided or failed left operand ends the expression in the state it left: the right operand did not run), `callback_item_installs`, `callback_slot_installs` (a step projects the CALLABLE of its callback's supplied cell), `plan_dispatch_installs`, `reduce_step`, `reduce_end`, `reduce_fold_installs` (each successful callback on two ready values advances the fold with the complete result), `while_round_installs`, `invoke_installs`, `view_cells_installs`, `algorithm_intrinsic_installs`, `dot_invoke_arm`, `dot_arguments_arm`, `dot_algorithm_arm`, `dot_member_read_installs`, `written_call_installs`, `rows_step`, `rows_combine_shallowly`. Production forms: `emptySequence_production`, `invoke_production`, and the earlier `production_demand_unfolds`, `productionPlanRoute_is_core`, `bindingChannels_is_core` (`EvaluatorCore.lean`). Heap size: `production_nonshrinking`, `production_demand_nonshrinking`, `production_formation_nonshrinking` | No assumed installation premise: equations hold for every `rec` under the stated arm conditions (non-link shape, selected metadata/member, receiver-probe outcome and the like). They follow by `rfl` or one unfolding. A production equation takes a COMPLETED run (E-1), except for a body that consults no evaluator answer. The heap-size results are consequences of E-2 | Production Lean | Not installation, so not given by a body equation: properties of whole runs (at-most-once on reachable states; completion; that every evaluated value is canonical is E-25), the expression-level correspondences of Q-66 (repeated spread is E-41, callback evaluation E-42 and binding results E-9), that the callee's and the argument's alias normalizers agree on a selected member, selection fidelity across the printed fallback (E-12). The schedule freshness premise of `BinderCorrespondence.lean` is not derived for production. C#: E-10 |
| E-2 | Existing cells keep suspension, completed VALUE and prepared supply. All operations, all entry states | `Disciplined`, `evalUnbounded` | `productionDiscipline_holds` (`EvaluatorDiscipline.lean`) | None | Production Lean | None for Lean |
| E-3 | Completed CALLABLE, recorded callee and receiver survive an operation | `LinkKept` | `evalUnbounded_linkDisc` (`EvaluatorMemoLinks.lean`) | Entry-state preservation only; no in-flight first-writer law | Production Lean | None for this statement |
| E-4 | Published cache entries survive; the active owner set is restored; every active key keeps its lookup through all recursive evaluation, so an absent active key stays absent, a reentrant read or invocation never establishes it, and the owner's own full counted result is what publishes. All calls, all entry states | `CacheKept`, `ActiveKept`, `ActiveProtected`, `evalZeroArgPropertyAccessCounted` and the publication law it runs (`EvalBody.zeroArgPropertyPublication`), the derived `BEq` of `ZeroArgPropertyCacheKey` | `cache_entries_survive`; `owner_set_restored` (`EvaluatorCacheLaws.lean`). `active_protected`, `active_protected_core`, `active_miss_stays_absent`, `reentrant_request_stays_absent`, `reentrant_request_returns_its_calculation`, `owner_calculation_keeps_key_absent`, `owner_success_establishes`, `owner_failure_leaves_no_entry`, `established_entry_stays`, `established_entry_read_after`, `owner_incomplete_keeps_mark`, `incomplete_core_is_unprotected`, `RunsInOwnContext`, `local_only_runs_in_own_context`, the `LawfulBEq` instance of the key, `key_beq_fields`, `lookup_insert_missing`, `lookup_insert_other` (`CacheReentrancy.lean`); guards `CacheReentrancyGuards.lean` | Survival and `active_protected`: none for production, on every outcome (a run with no completing fuel returns its entry state). `active_protected_core`, restoration: COMPLETED runs only (an incomplete core run forgets its state, `incomplete_core_is_unprotected`; an incomplete raw body keeps its owner mark and publishes nothing, `owner_incomplete_keeps_mark`). Owner corollaries: the request's entry-state key, cacheable, absent and inactive at entry, and a completed outcome; absence is that premise, never assumed of an arbitrary active key. Reentrant corollary: active and absent at entry. A read after publication: that it computes the same key is its premise (`hsame`); an exported read's hit returns the entry and mints only its entry's binding context (`WhileRoundProduction.hitState`). The owner, reentrant and established-entry corollaries are stated for a request that runs the publication law in its OWN context (`RunsInOwnContext`): every local-only request (`local_only_runs_in_own_context`). An exported request runs the same law over the entry of its calculation (`EvalCtx.enterExportedCalculation`) with no values, under the same key (E-22 (i), `WhileRoundProduction.cacheKey_exported_context_free`): the corollaries apply at that context and the state the entry leaves. `owner_incomplete_keeps_mark` is stated of the publication law itself. No premise on recursive calls: `active_protected` discharges them for all `EvalCall` constructors | Production Lean | Key injectivity (lawful equality is of the key values; it says nothing of `reprStr`, scope rendering or AST serialization). Declaring-owner stability is E-12; callable identity and C# correspondence stay separate. WHICH CALLEE NAMES A PUBLICATION BINDING is the definition `EvalBody.originBinding?` over `EvalBody.writtenCalleeBinding?`, `EvalBody.cellCalleeBinding?`, `EvalBody.publicationBinding?` and `EvalBody.aliasOriginBinding?`, and the cache laws hold for whichever binding it gives. For Option C (2026-12-18), `WholeAlgorithmTransport.written_alias_origin` proves the context choice for a written alias over any recursive answer. `runtime_origin_reads_recorded_cell` reduces the runtime case to the written lookup with exactly the chase's exit state, given a successful runtime terminal, a recorded non-parameter row at its full key and an expression at `NeedPlan.originCalleeIn`. These are local equations. Selection of the intended target throughout an execution and the receiver count are covered by `RuntimeAliasGuards.hostOrder`, `hostObservation` and `InlineCarrierCellLifetimeTests`. That a forwarding carrier written inline names its target's binding as the named carrier does (PROP-06, owner decision of 2026-12-16, Option B) is executable evidence only: the carrier guards of `PropertyInvocationGuards.lean` (value, tick count, the whole final cache and the active-owner set), `CoreTests/PropertyCacheConsumers.lean` (every consumer reuses the entry such a call establishes) and the `cache-inline-carrier-*` and `cache-named-carrier-*` cases of `LanguageSpecCases.lean` |
| E-5 | Every stored need address is inside the heap. Every operation, every outcome; and the public run | `Inv`, `CallPre`, `CallPost`, `runResultM` | `production_sound_all` (`AddressInvariantProduction.lean`); the public instance `public_inv`, `public_inv_from_empty` (`ValidationFrame.lean`): from every `Inv` entry state the public run ends in an `Inv` state and a completed value is address-valid (`RV`) there, for every choice of root-row inputs (Q-42). A root with a missing input reports it immediately or evaluates its earlier rows in one production call. Both paths preserve `Inv` and neither returns a value (`missingRootInputs_inv`, `missingRootInputsWith_never_ok`). Every request of every public run, at every fuel, is entered in an `Inv` state with arguments meeting `CallPre` in its heap (`HeapInsertionCellsBorn.public_entries_inv`): E-5 permits an incomplete answer in the entry state and excludes one in `outsideInv`. These facts turn its per-body contract into a request-entry theorem (`Contract.asks`, `Contract.history_entries`). `AddressInvariantGuards.resultOk_iff_RV` decides the addresses of opaque references and views at any nesting depth. `viewTargetValues_valid` bounds the addresses of the new suspensions. For every state `s`, `AddressInvariantGuards.invOk_iff` proves that `invOk s` decides `Inv s` clause by clause, so a guarded final state that passes `invOk` is an `Inv` state (`invOk_sound`). The kernel decides `invOk` for a state that populates every clause (`fullState_inv`) and for one single-address fault per clause (`fault_not_inv`) | From an `Inv` state meeting `CallPre`; holds of `EvalState.empty`. The public instance needs `Inv` of the entry state only (the validator is the lift of a pure check, translated by `AdmissionViolation.toError`, and returns its entry state, `validate_runState`; `public_inv` reads the admitted root step from that state, `runResultWith_split_pure`). The older FG-H1 lemmas of `HeapAddressValidity.lean` that were CONDITIONAL on `SpreadSound`/`ChannelsSound` (premises false over `StateValid`) were removed 2026-11-18; they were never this result | Production Lean | None for Lean under the listed hypotheses. The BornPass proof for the remaining request constructors in E-18.11 uses the same procedure with stronger contracts. |
| E-6 | Public run ≡ public composition over the core; what the prefix does; which trees it admits | `runResultM`, `withAdmittedProgram`, `validateIncomingProgram`, `checkIncomingProgram`, `validateExplicitParamOutputInvariantExpr`, `validateExplicitParamOutputInvariant`, `checkProgramAdmission`, `checkAlgorithmAdmission`, `AdmissionViolation`, `AdmissionViolation.toError`, `validate*Tree`, `validateConditionalBranchArities`, `aliasCount`, `ScopeCtx.staticChain`, `scanHostProvenance*`, `hostTokenViolation?`, `declarationViolation?`, `declarationConflict?`, `declarationDifferences`, `declarationDifference?`, `declarationBodyDifference?`, `declarationOccurrences*`, `DeclarationOccurrence`, `DeclarationField`, `DeclarationField.rank`, `aliasTargetsAgree`, `clausePatternsAgree`, `parameterPatternListsAgree`, `writtenExprsAgree`, `declarationMembersAgree`, `declarationBranchesAgree`, `sameBlockWiring`, `duplicateNameViolation?`, `identifyPropertyExpr`; `Admitted`, `AdmittedAlgorithm`/`AdmittedScope`/`AdmittedExpr` | `public_bridge`, `public_fuel_cases` (`PublicRunBridge.lean`), stated for every root-row input facts `rootRows` of `runResultM e rootRows` (Q-42, 2026-11-28; `runResultM e` is the run with none). A root with a missing input moved its failure from before every row to the first requiring row without changing the shape the laws rest on: its step makes no evaluator call or ONE, the root's earlier rows, followed by the fixed failure (`missingRootInputsWith_shape`, `rootRun_shape`), never returns a value (`missingRootInputsWith_never_ok`), and with no facts is the whole-root report (`missingRootInputsWith_no_facts`). Admission does not read the facts (`public_refused`, `public_admitted`). The total prefix (E-6 Tier 2, November 2026: validation, the alias count, the static chain and the host-provenance scan are well-founded, formerly `partial`; identification and wiring since FG-I1), with each former body an equation (`*_equation`; the validation walk's in `Except AdmissionViolation Unit`, each former error its violation), and `validate_frame` (the validation returns its entry state and fails only with a `ValidatorError`), `validate_never_incomplete`, `validate_state_independent`, `identify_root_shape` (`ValidationFrame.lean`). The validation is PURE and TYPED (December 2026): `validateConditionalBranchArities`, the `validate*Tree` walk and the rules before the walk refuse with an `AdmissionViolation`, a closed type of 14 cases (the Lean-only host-token cases `hostMisplaced` and `hostIncoherent`, the declaration conflict `declarationConflict`, which carries the differing part as a `DeclarationField`, the duplicate name case `duplicateProperty`, the six fixed pattern and alias refusals, explicit parameters without output, the two clause-family arity mismatches and a non-static alias target); the public admission checks `checkProgramAdmission` and `checkAlgorithmAdmission` return `Except AdmissionViolation Unit`, and each public `EvalM` entry is ONE explicit `monadLift` of its check translated by the ONE function `AdmissionViolation.toError`. THE ONE DECLARATION RULE (the owner decision of 2026-12-10, option B-2; FWD-03) is the step of both admission checks after the host token check `hostTokenViolation?` and before the duplicate name rule and the walk (`declarationViolation?`): every occurrence of one declaration identity in the identified tree is the same written declaration. ONE collector reads the tree (`declarationOccurrencesExpr`: every algorithm and every level of a host-built parent scope, with its own `open` targets and its own declarations) and ONE comparison judges a later occurrence against the first one of its identity (`declarationDifference?`), returning the first differing part in the order of the ranks as a `DeclarationField`: for two aliases the target, the kind, the own `open` targets and the own declarations; for any other pair the own declarations, the own `open` targets, then the written body (`declarationBodyDifference?`: the kind, then the parameters and output rows or the branches). A block written in a compared part is its declaration and the scope a host pre-wired it under (`writtenExprsAgree`, `declarationMembersAgree` and `declarationBranchesAgree` over `sameBlockWiring`; the owner decision of 2026-12-11). The rule reads no property number (`PropDef.identity`), the cache slot the encoder gives one property of one occurrence, which the C# AST has not. Among the differences of a tree the reported one has the lowest `DeclarationField.rank` and within a rank is the first in traversal order (`declarationConflict?`): an alias's target, an alias's other parts, an algorithm's own declarations, its own `open` targets, its kind and body. `declarationConflictMessage` names the part. `Admitted` and `AdmittedRoot` require host coherence, one written declaration per identity and unique names per level, in that order (`hostTokenViolation_none_iff`, `public_refused_declaration`, `public_refused_duplicateName`). The rule has NO soundness or completeness theorem. The kernel proves both directions of the three structural comparisons for arbitrary inputs. `aliasTargetsAgree` decides equality of the written views (`agree_iff`, `agree_eq_false_iff`, `agree_refl`, `agree_symm`, `agree_trans`, `agree_blocks_iff`, `agree_builtins_iff`, `agree_dotMember_iff` in `WrittenTargetView.lean`). Clause heads and parameter lists compare by equality (`clausePatternsAgree_iff`, `parameterPatternListsAgree_iff` in `WrittenDeclarationLaws.lean`). That module also proves that `writtenExprsAgree` holds exactly when the views are equal and corresponding blocks are wired alike (`writtenExprsAgree_iff`). The laws for rows, own declarations, branches and reported differences retain wiring as a separate condition wherever it applies (`writtenExprListsAgree_iff`, `declarationMembersAgree_iff`, `declarationMemberListsAgree_iff`, `declarationBranchesAgree_iff`, `difference_parameters_iff`, `difference_output_iff`, `difference_branches_iff`, `difference_aliasTarget_iff`). In C#, `WrittenDeclarations` is the rule (`PreEvaluationAstViolation.DeclarationConflict`, `DeclarationField`), and the encoder gives every occurrence of one C# declaration one identity; `DeclarationAdmissionTests` with the host-parent families HP-14, HP-34, HP-36, HP-37, HP-38 and HP-42 are the cross-engine witnesses, with the hand-written programs of `CoreTests/AliasDeclarationIdentity.lean`, `CoreTests/DeclarationStructure.lean` and `CoreTests/DeclarationIdentityCoherence.lean`. The rule judges the identified tree, where a block without an identity is a fresh declaration at each position: a raw tree that repeats a marked declaration holding unmarked blocks is refused, and the two checks have no caller inside the model that passes them an unidentified tree. ONE DECLARATION, ONE WRITTEN BODY IN COMPILED PROGRAMS (the owner decision of 2026-12-09, option 2): the C# front end gives every elaboration that changes its source's written body (a context-specific elaboration of a body that SHARED-GRAPH-1 shares between binding regions, or an elaboration beside an occurrence that a host parent keeps as written) a declaration identity of its own, linked to the written declaration (`FrontEndElaborations`, `DeclarationIdentity.Written`), and the encoder gives that identity a declaration number of its own, so a program that holds the rule compiles to one that holds it, in both engines and with no exemption; an unchanged elaboration keeps its source's identity, a changed elaboration may reuse the identity of an agreeing elaboration, and a host change of a written body keeps its identity and is refused. DEFERRED MATERIALIZATIONS (B2c; the owner decisions of 2026-12-09, option 1, and of 2026-12-11 on provisional views, option (b); C# only, with no Lean counterpart, because Lean has no deferred materialization): a deferred branch's provisional view (the content of its placeholder) and its materialization are identified by the same rule, the materialization with tables that also read every elaboration the program's own passes, its provisional views included, and its earlier materializations gave an identity (`MaterializedElaborations`), and the body is compared where it joins a run's program, by every run, at its selection and before any row of it is evaluated, with the admitted program's occurrences and the bodies the run joined before it, the body as the host wrote it with the program's other written forms (`WrittenDeclarations.WrittenForms`), and a host's copy of a block of the branch with the form the copy's own identity names, by the same comparison, messages and rank (`DeferredBodyAdmission`, `WrittenDeclarations.JoiningBodies`); so the program a run evaluates holds the rule, and the materialized branch is the tree eager elaboration produces for the same contexts, with the same elaborations sharing an identity whichever branch a run selects first: every pass, eager or deferred, gives a changed elaboration the identity of whichever earlier changed elaboration of its declaration it agrees with (the owner decision of 2026-12-11). No written body of an unselected branch is read, so a host's change that only unselected branches hold is refused by the run that selects them, not at admission. The Lean comparisons encode eagerly elaborated trees and are unchanged (`DeclarationAdmissionJoiningBodyTests` pins the deferred trees against those twins, and `DeclarationAdmissionProvisionalViewTests` the provisional views). HP-15a…e, DECON-CACHE-2's record copies that change a body under its declaration, are refusals in both engines, their constructed-anew twins HP-15f…j keep the former values, and HP-42 and `CoreTests/DeclarationStructure.lean` are the witnesses and controls. THE DUPLICATE NAME RULE (the owner decision of 2026-12-10, option A-1) is the last step before the walk (`duplicateNameViolation?`): a tree in which any declaration level declares a name more than once is refused with `duplicateProperty` for the first repeated name of the first such level (`Algorithm.findDuplicatePropName.firstDuplicateName`), whatever the visibility of the declarations. Compiled code runs an equal function: `Algorithm.firstDuplicateName_eq_sorted`, a `csimp` equation proved in `KatLang.lean`, replaces the ordered scan, which compares every name with all the names before it, by `Algorithm.firstDuplicateNameSorted`, which decides a level over a sorted copy of its names (`Algorithm.firstDuplicateName_of_namesAreDistinct`) and checks the position it finds for a repeated name before it answers (`Algorithm.firstDuplicateNameAt_eq`); the definition every proof reads is unchanged, the equation's axioms are pinned in `DuplicateNameAdmission.lean`, and that module's wide-level guards run the compiled path. The levels are those of the one declaration rule's collector, every algorithm and every host-supplied parent scope, whether or not a run would read them: an unentered body, an unselected clause body, an alias's own declarations, an opened provider, a scope level. The violation names a level of the tree and that level's first repeated name (`duplicateNameViolation?_some`), and the rule passes exactly the trees whose every level declares each name once (`duplicateNameViolation?_eq_none_iff`), so an admitted program has no such level (`checkProgramAdmission_ok_iff`) (`DuplicateNameAdmission.lean`, whose guards run each kind of level, a failing row before the duplicate, a declaration conflict before it and a walk violation after it, and the controls: one name in two levels, the clauses of one clause group). No lookup, selection or body admission of either engine judges a duplicate (E-27, E-29, E-34, E-39). That no run of an admitted program meets a level that repeats a name is NOT PROVED. C# applies the rule at its admission after the declaration scan and before the walk (`DuplicatePropertyNames`), at every entry, the source engine's included, and to a materialized deferred body before the evaluator enters it (`DeferredBodyAdmission`). `DuplicateNameAdmissionTests` and the host-parent families HP-33, HP-40, HP-41 and HP-43 are the witnesses and controls. `runResultM` and the corpus definitions of `runCountedM` share `withAdmittedProgram`, which checks the program as received (`validateIncomingProgram`, below), identifies it and applies the public entry before evaluation. The counted definitions are in the six modules generated from `LeanObsTemplate.SharedDefinitions` and its hand-maintained copy in `PlannedLoopPublications.lean`. `runCountedProgram` in `CoreTests/Common.lean` takes the same steps for the hand-written guards, `CoreTests/ErrorTaxonomy.lean` included. From every entry state the validation returns its translated check's outcome and that state (`validate_runState`, `validateAlgorithm_runState`, from `lift_runState`), and the shared prefix starts its run on the identified program from the entry state when the received program is admitted (`admitReceived`: the incoming check of the tree as received, then the check of the identified tree; `admitReceived_of_clean`, `admitReceived_of_activated`, `admitReceived_ok_iff`), and otherwise fails with the first translated violation and the entry state without starting it, for every run and every tree, malformed host-built trees included (`withAdmittedProgram_runState`; `runResultWith_split_pure` for every evaluator answer). The error range follows from the translation by cases on the violation, with no traversal of the walk: every translated violation is a `ValidatorError` (`AdmissionViolation.validatorError`), so none is the incomplete outcome, which is no `Error`, the validator's error set is exactly the translation's range (`validatorError_iff`), and a translated outcome fails only with a validator error (`ValidatorRange.translate`, `checkProgramAdmission_range`, `checkAlgorithmAdmission_range`). The admitted set (E-6 Tier 3, November 2026): `validate_ok_iff` (from any entry state the validation returns `ok` exactly on `Admitted`, a declarative, monad-free predicate over the whole walked tree that also requires the rules before the walk), `validate_error_iff`, `validateAlgorithm_ok_iff`, read from the pure characterizations `checkProgramAdmission_ok_iff` and `checkAlgorithmAdmission_ok_iff` through the translation, which keeps success (`ok_mapError`); the tree-level `validate*Tree_passes` (success of the pure walk); the public run over it: `public_refused` (an identified tree outside: a validator error, entry state returned), `public_refused_received` (outside `AdmittedReceived`, which adds the incoming check), `public_refused_incoming` (an activated host level: the misplaced-token error and the entry state), `public_admitted` (inside `AdmittedReceived`: the root step), `public_split_pure` (both, read from `admitReceived`, `admitReceived_ok_iff_admitted`; `public_split_clean` on a program with no activated host level; production's instance of `runResultWith_split_pure` (`ValidationFrame.lean`), which states the same split for every evaluator answer, every fuel included, and from which `public_inv`, `public_incomplete_from_empty` and E-25's `public_canonical` read the admitted root step from the entry state), `public_incomplete_iff_root` and, from `EvalState.empty` in fuel form, `public_incomplete_from_empty` (`AdmittedSet.lean`). For the retired interfaces, their replacements and the retained laws for arbitrary computations, see [§ Public admission proof interfaces](#public-admission-proof-interfaces). THE ACTIVATED HOST LEVEL (owner decision of 2026-12-07, option 2): identification (`identifyPropertyScope`) gives every scope level no activation, so the public admission check of the identified tree never sees a host level (a level whose identity slot holds a `PropertyIdentity.host` token) that carries a runtime activation, which the raw check refuses as misplaced. `withAdmittedProgram` therefore first checks the program AS RECEIVED (`validateIncomingProgram`, the lift of the pure `checkIncomingProgram`): a tree that holds such a level anywhere (`Expr.holdsActivatedHostLevel`, which reads every part of the tree, host-built parent scopes at every depth included) is refused with the existing `hostMisplaced` diagnostic before identification, and so before every violation of the identified tree. An untagged level with an activation is admitted. The statements that would be false on a tree holding such a level take the premise `e.holdsActivatedHostLevel = false` or the predicate `AdmittedReceived` (`public_admitted`, `public_incomplete_iff_root`, `public_incomplete_from_empty`, the exact refusals of `AdmittedSet.lean` § 5, `BreakpointReplay.runResultM_eq_openNameRun`, `HeapInsertionPublicCount.public_count_written`), and the split laws read `admitReceived`. No C# host builds such a tree (C#'s `ScopeCtx.Owner` and `Activation` are internal to the library and accessible to friend tests; `LeanAstEncoder` refuses an evaluator-created scope and writes every host level with no activation). The total leaves (E-6 Tier 3: no `partial` definition remains in `KatLang.lean`, 15 → 0; the derived `Repr` of the nested inductives is written out total), the changed former bodies as equations (`TotalLeaves.lean`); guards `ValidationFrameGuards.lean` (the translation of every violation, literal messages included, with no context and no incomplete outcome; one fixture per violation through the typed check and through the `EvalM` entry from two entry states, its translated error and the entry state returned, with selected fixtures also checked through the public run; diagnostic precedence: `competingArities`, an anonymous clause family whose second branch differs in output count and third in input count, is `branchArityMismatch "conditional" 1 2`; misplaced host tokens, incoherent ones with their token, the first conflict in scan order, misplaced before incoherent; the one declaration rule over two aliases and over two algorithms of one declaration, every part with its literal message, in one level and across two, after the host tokens, before every walk violation, with the admitted controls (a fresh identity, an equal copy, one body repeated under one declaration, other property numbers); public map and filter compositions returning complete lists with no suspended stage applications, the duplicate name rule on every fixture of `DuplicateNameAdmission.lean`, raw and identified; the activated host level `hostWithActivation` refused by the raw check, the incoming check and the public run with the exact misplaced-token error and payload from two entry states, its identified tree admitted, beside the host level without its activation, an untagged activated level and an ordinary program, deeper activated host levels, and mixed-defect fixtures pinning the incoming refusal before every violation of the identified tree; every fixture through the shared prefix with a run that marks its entry state, refused with the public run's error with and without stray root-row facts or started on the identified tree from the entry state; the axiom footprints of `runResultWith_split_pure` and `withAdmittedProgram_runState`), `TotalLeavesGuards.lean` | None. The bridge proofs stay parametric in the prefix's outcome and state. No KatLang constant on `runResultM`'s path is kernel-opaque any more (opacity frontier 11 → 0 kernel, 30 → 0 implementation); `reprStr` still runs core's opaque layout `Std.Format.pretty`, and no proof computes it. Incomplete outcomes are read through `Incomplete`, which says that the outcome is `EvalOutcome.incomplete` (RUN-03, the Q-82 decision of 2026-12-16): the incompletion corollaries relate outcomes only, nothing claims the public run never returns it | Production Lean | That the written printers equal the former derived ones is executable evidence (a bounded comparison against re-derived printers over the corpora), not a theorem — the derived printers are opaque; C# `PreEvaluationAstViolation` mirrors `AdmissionViolation` and `Evaluator.PreEvaluationValidationError` its translation by source comparison and finite tests: the host-token cases are Lean-only (the encoder gives each C# host scope object its token by reference), while C# `DeclarationConflict` mirrors `declarationConflict` and its first differing part (`DeclarationAdmissionTests`, HP-34, HP-36, HP-37, HP-38, HP-42), and the C#-only `MetaClauseBinder` (a `meta` binder in a clause-family head, which no Lean clause binder can hold) reports the invalid-meta diagnostic that `invalidMetaParameter` translates to; the admitted set is a set of IDENTIFIED trees, its node conditions the validator's own executable checks (how identification moves a source tree into it is not characterized); the core layout and string primitives behind `reprStr` stay opaque; no law says in both directions what the declaration rule's comparison of two blocks' wiring decides (`sameBlockWiring`): `sameDeclaringScope` compares the `reprStr` texts of two scope levels when one of them carries no identity, which only a hand-built Lean tree holds (the encoder marks every host level); the C# comparison's number equality (`1` and `1.0`, `-0` and `0`, NaN) and the inputs the encoder refuses are C#-only (`docs/design/language-rules/ownership-and-lookup.md`, FWD-03); the raw check refuses every tree holding an activated host level as misplaced, before any later rule, and every refusal of the incoming check is the raw check's refusal of the same tree, for every tree (`HostActivationRawCheck.checkProgramAdmission_of_holds`, `checkAlgorithmAdmission_of_holds`, `checkProgramAdmission_of_incoming`; not conversely: a host token on an algorithm or a property is misplaced with no activated host level), while the identified tree has lost the activation, so only the incoming check refuses it there and only the witness module detects that check's omission (gap G5, `docs/design/lean-model-mutation-campaign-2026-12.md`, section 22), and the breakpoint replay's `openRunRoot?` selects an identified root without the incoming check, so it follows the public run only on programs with no activated host level, which the corpus encoder never writes; C# `WrittenDeclarations.Difference` mirrors `declarationDifference?` by source comparison, HP-37 (which compares the outcome category) and literal-message tests in both engines; Lean trees have no positions, so position-only copies are a C#-only control; in Lean an id-less block is a fresh declaration at each position after identification, so one raw Lean declaration whose id-less blocks are written twice is two written declarations and is refused (`NavigationSourceDomainGuards`), while the C# encoder gives a reused object's blocks shared ids; a Lean property number (`PropDef.identity`) decides which cache cell a read uses and is compared by no rule, so two declarations under one number are outside the encoder's output; the Lean rule finds an identity's first occurrence by a linear search, so its cost can be quadratic in the declarations of a tree; and that no run of an admitted program meets a level that repeats a name is unproved (it needs the invariant that every level a run reaches is a level of the admitted tree or of the prelude) |
| E-7 | `while` row control at production (CF-4). One `while` or `repeat` round against its dispatch, in both directions, for every round and entry state, and the binder and family channels the dispatch passes | `whileVerdictSlots`, `evalAlgOutputSlots`, `formOutputRow`; `runNeedWhileRound`, `runNeedStepSlots`, `EvalBody.runNeedStepWith`, `bindNeedPatterns`, `EvalBody.bindUserHead`, `selectNeedFamilyBranch` | `whileVerdictSlots_production`, `production_cf1_false_skips_earlier_rows` and siblings. The `while` round: a completed round is its dispatch (`runNeedWhileRound_unfolds`, and per shape `runNeedWhileRound_user`, `…_family`, `…_builtin`, `…_alias` for the default reference flag); a completed dispatch is the round (`runNeedWhileRound_folds`, `…_user_folds`, `…_family_folds`, `…_builtin_folds`, `…_alias_folds`); `runNeedWhileRound_completes_iff`, `runNeedWhileRound_run_iff`; with no premise `runNeedWhileRound_normalized`, `…_user_normalized`, `…_family_normalized`. Finite channels: `finite_bindNeedPatterns`, `finite_bindUserHead`, `finite_selectNeedFamilyBranch` (`WhileRoundProduction.lean`). The `repeat` round: `runNeedStepSlots_unfolds`, `runNeedStepSlots_folds`, `runNeedStepSlots_completes_iff`, `runNeedStepSlots_run_iff`, `runNeedStepSlots_normalized`, `runNeedStepSlots_user_folds`, `…_user_normalized`, `…_family_folds`, `…_family_normalized`; `builtin_step_run` and `alias_step_run` state the builtin and alias shapes; finite activations `finite_userActivation`, `finite_familyActivation` (`FiniteLoopCorrespondence.lean`) | Row control is premise-free for checked bodies. A round and its dispatch over production have the same outcome and exit state wherever either completes, an ordinary error included. With no premise they agree only up to the normalization of incompleteness: an incomplete production round keeps its entry state, and its dispatch may keep another (E-1). Each statement is about ONE round. It bounds neither the number of rounds nor the fuel, and the drivers' traces still describe completed driver runs only. A completed dispatch supplies a trace's round premise; the trace's other premises stay assumptions (E-14) | Production Lean + Conditional | None for one round. Termination of a round or of a driver is not claimed (E-1). Local-only reuse across rows: E-12 |
| E-27 | The prepared-output reader, written-slot reader and two loop row readers use `ActivatedBody.check`, the lifted pure decision of E-34, for non-builtin bodies. Its refusals are a clause-family value error and missing user output. Each admitted body is entered once. A bare builtin fails at the entry state. `tick` requires invocation and each other builtin reports its zero-argument arity error, including host-built pipeline builtins. The row readers equal their definitions before the bare builtin refusal for every recursive oracle, context, environment and entry state. The `readRows` equation quantifies over the former builtin continuation. A name declared twice is no body check: admission refuses the program before any body is read (E-6). | `bareBuiltinError`, `ActivatedBody.check` (with its decision `ActivatedBody.admissionError?`, E-34), `ActivatedBody.readRows`, `EvalBody.evalAlgOutputPreparedCore`, `EvalBody.evalExplicitSequenceValueItems` | `production_bare_builtin_reads_fail`, `readers_fail_with_admission`, `readers_entered`, `legacyReadRows_eq`, `legacyEvalAlgOutputSlots_eq`, `legacyWhileVerdictSlots_eq` (`BodyAdmission.lean`). Direct reader requests exercise refusal precedence, the builtin universe, successful entry and output shapes (`BodyAdmissionGuards.lean`). From a program, the prepared reader can refuse a bare builtin and the loop readers can refuse a host-built builtin clause body. The list-literal entry passes only spreads and literal constants to the written-slot reader for expressions, so it never requests recursive row expansion or `evalExplicitSequenceValueItems`. | None for reader equivalence | Production Lean + Guard | C# mirrors the refusal: `BareBuiltinError` is an error, never a value, and the prepared reader, the two loop row readers and their async twins return it for a builtin body with no success continuation. These three readers and their async twins check every other body with `OutputRowsAccessError` (E-34) before entering it; only the C# prepared reader first materializes a deferred region, which Lean does not model. Both engines refuse a level that declares a name twice at admission (`DuplicatePropertyNames`, E-6). C# has no counterpart of `evalExplicitSequenceValueItems`, `evalExplicitSequenceValueRowSlots` or the capture and block arms of `evalExplicitSequenceValueExprSlots`: its list-literal entry passes only spreads and literal constants to `Evaluator.EvalExplicitSequenceValueExprSlots`, which evaluates them through `EvalCounted`. C# reachability and route evidence: `BareBuiltinRefusalTests` for the refusal, `BodyReaderAdmissionTests` for the admission's order and arms on every host route and by direct calls of all six readers, and for a body that declares a name twice refused with its program before any reader. Cross-language agreement has the finite evidence in E-10. |
| E-34 | The body admission is a pure decision. `ActivatedBody.admissionError?` decides from the body alone: a clause family read as a value, then a user body without written output. `ActivatedBody.check`, the readers' one entry point, lifts it into `EvalM`: a refusal is its error from the entry state, and an admitted body succeeds with the state unchanged. `Passes` and `Fails` hold exactly when the decision admits or refuses. The clause-family refusal applies only to a family, which has no written output to miss, so the two refusals never apply to one body and their order is not observable. A refused body fails at each of the four readers from the entry state, before entry, for every evaluator answer, at every fuel above zero and at production. Each reader enters an admitted non-builtin body once. A property read of an owner with parameter patterns first binds the empty supply. Binding failure ends the read. Successful binding establishes its context before the decision. A name declared twice is no body check: admission refuses the program before any body is read (E-6). | `ActivatedBody.admissionError?`, `ActivatedBody.check`, `EvalBody.evalPropertyDemandCounted`; the readers of E-27 | `check_runState`, `check_bind`, `check_bind_runState`, `passes_iff`, `fails_iff`, `admissionError?_conditional`, `admissionError?_missing_output`, `admissionError?_admits`, `admissionError?_kinds`, `conditional_refusal_exclusive`, `conditionalLast_eq`, `readers_refuse`, `readRows_refuse`, `readers_admit`, `property_read_refuses`, `property_read_admits`, `property_read_binds_first`, `fuel_readers_refuse`, `production_readers_refuse` (`BodyAdmissionDecision.lean`). The reader statements restate E-27's `readers_fail_with_admission` and `readers_entered`, and `readRows_check_fails` (`WhileRoundProduction.lean`), through `fails_iff` and `passes_iff`; `property_read_binds_first` rewrites `EvaluatorInstallation.property_demand_binds`. `BodyAdmissionDecisionGuards.lean` checks each refusal, successful admission and every builtin. It runs the lift from the empty state and from a later entry state, alone and before a state-changing continuation, and runs the four production readers, the property-demand body with production recursive answers, and the fuel core. Negative controls: a continuation run before the admission, an admission hoisted before a property read's binding, and an admitted body at fuel 1. | None | Production Lean + Guard | C# `Evaluator.OutputRowsAccessError` returns the same two refusals as a value, in the same order; the readers' C# call sites are E-27's bridge. Their correspondence to the Lean decision is source inspection beside the finite evidence of E-10, and `BodyReaderAdmissionTests` runs analogues of the `BodyAdmissionGuards.lean` fixtures (a missing output, a clause family read as a value, an admitted body) through the three C# readers and their async twins (E-27: C# has no written-slot items reader), and the fixtures with a duplicate, with and without output, as programs refused at admission on every route. The host-parent cases HP-41a, HP-41b and HP-41c hold `{ D = 1 / D = 2 }` with no written output, read as the property `Mid`, as the program's anonymous row and through the call `Mid()`: both engines refuse all three at admission with `duplicateProperty` for `D`. |
| E-28 | Postfix selection has one ordered loop. Each selector is demanded and validated before the selected position, and earlier failure stops the loop. Ordinary receivers are complete before selector formation. A raw argument view retains the original cells. | `selectMany`, `selectAt`, `selectPosition`, `selectWith`, `selectViewWith` | `SelectionLoop.lean`, `selectWith_is_the_loop` and `selectViewWith_is_the_loop`. The surviving frozen claims are `legacySelectPosition_eq`, `legacySelectWith_eq`, `legacySelectViewWith_eq`, `step_eq_legacy`, `fuel_eq_legacy` and `production_eq_legacy`. | None for reader and arm equivalence; `production_eq_legacy` is for completed runs (E-1) | Production Lean + Guard | C# `Evaluator.AdvanceSelection` is the one selection step of both spine machines. Cross-language agreement has the finite evidence in E-10. |
| E-29 | Structural parent lookup has ONE walk: the nearest level of a scope chain, the given level first and then outward through its parents, whose properties declare a name (any visibility), with that level's FIRST declaration of it, is selected once (`parentProperty?`, structural on the finite chain), and the level is returned as found. The `open`-target head lookup and the parent-chain half of the ownership-first chain derive their results from that level and declaration: the member wired under the level (a loaded module under the chain's root level) and, for the latter, the owner rebuilt from the level with its own parent, parameters, opens, properties, output and identity slot. The zero-argument property cache key formed with that owner reads none of its parameters: an owner rebuilt without them (the `parent-lookup-owner-parameters` scratch mutation) gives the same key for every level and every other key input. The property access built on that key is the same computation under either owner, from every state, at every evaluator answer and at production. The pointwise access theorem assumes key equality at the owner binding context and owning invocation that the entry state supplies from the resolved member. A parent-chain selection wires that member under the declaring level with either owner. A fresh static bare-name hop passes the selected owner to the VALUE chase continuation. On successful termination at that binding the VALUE terminal carries it and the origin lookup projects it. The terminal's bare read, structural read and zero-supply invocation agree under either owner for an evaluator answer respecting owner keys, including every fuel and production. The key is not constant in the identity slot: owners that differ only in their host-scope identity get different keys, and a guard checks the same for two syntax identities. Each lookup equals its pre-refactor definition for every chain and name, duplicate, shadowed and absent names included, and the two former searches selected the same declaration on every input. No consumer of the walk judges a duplicate: admission refuses a program in which any level declares a name twice (E-6). | `parentProperty?`, `lookupInParentsDirect`, `lookupInParentsStructuralProperty`, `zeroArgPropertyCacheKey`, `EvalBody.zeroArgPropertyPublication`, `EvalBody.evalZeroArgPropertyAccessCounted`, `staticPathSelectWith`, `EvalBody.terminalAccess` | `parentProperty?_eq_some_iff`, `parentProperty?_eq_none_iff`, `parentProperty?_declares`, `parentProperty?_level`, `lookupInParentsDirect_eq_some_iff`, `lookupInParentsStructuralProperty_eq_some_iff`, `lookupInParentsDirect_eq_structural`, `lookupInParentsStructuralProperty_owner_scope`, `lookupInParentsStructuralProperty_equation`, `lookupLexicalDirect_eq_walk`, `lookupInParentsDirect_eq_legacy`, `lookupInParentsStructuralProperty_eq_legacy`, `legacy_direct_is_structural` (`ParentPropertyLookup.lean`); the former body of the direct lookup, `lookupInParentsDirect_equation` (`TotalLeaves.lean`); the chain facts `Backed.level`, `backed_lookupInParentsDirect`, `backed_lookupInParentsStructuralProperty` (`NavigationWiring.lean`) and `lookupInParentsStructuralProperty_wired` (`CallableIdentityProvenance.lean`) as instances of `parentProperty?_level`. Guards for duplicate, shadowed and absent names, private declarations, module boundaries, host levels, the rebuilt owner, unusual chains, the current head's own level and the opens pass (`ParentPropertyLookupGuards.lean`). A static reference's head inside `openStructure` is the direct lookup from the reference's own level: guards for a unique head, a head beside the reference that shadows a farther level, the reference's own declarations, an unknown head, a member path and a run of references, and for HP-33c and HP-33l…o, each refused by the public run at admission in both declaration orders and selecting each declaration alone (`OpenStructureHeadCheck.lean`). The key components without parameters, `cacheScopeShape_params_nil`, `hostChain_params_nil` and `componentChain_params_nil`, give `zeroArgPropertyCacheKey_params_irrelevant`, `mutant_owner_same_key` and `lookupInParentsStructuralProperty_key_params_free`, with the controls `mutant_owner_differs`, `mutant_owner_scope_differs`, `key_separates_host_identities` and a guard for two syntax identities (`ParentPropertyOwnerKey.lean`). Through the access: the owner fields the key reads, `OwnerKeyFields` (`key_congr`, `ownerKeyFields_of_key`, `ownerKeyFields_params`, `ownerKeyFields_paramless`); `publication_runState_congr`, `access_runState_congr` and `production_access_runState_congr`; the computation equalities `publication_owner_congr`, `access_owner_congr` and `production_access_owner_congr`; `RespectsOwnerKeys` with `respects_step`, `respects_fuel` and `respects_production`; `lookup_owner_access`; for a static alias, `static_name_step_selects_parent_owner`, `production_name_step_is_static`, `value_chase_parent_step`, `production_value_terminal_of_chases`, `alias_origin_of_terminal_binding`, `member_path_discards_head`, `terminal_owner_blind` and `static_alias_terminal_owner`; the controls `parent_terminal_records_differ`, `key_observes_owner_binding_context`, `key_observes_owning_invocation` and `wrapper_key_separates_host`, and production guards in which a read under the paramless owner reuses the rebuilt owner's entry while the `Algorithm.forOpens` wrapper writes a second one (`ParentPropertyOwnerAccess.lean`) | None | Production Lean + Guard | C# shares one walk the same way: `Evaluator.TryFindParentProperty`, from whose level and declaration `Evaluator.LookupInParentsDirect` and `Evaluator.LookupInParentsDirectBinding` derive their results. C# admission also refuses a program in which any level declares a name twice (`DuplicatePropertyNames`, E-6; C# tests `StructuralParentLookupTests` and `DuplicateNameAdmissionTests`). Cross-language agreement has the finite evidence in E-10; the host-parent family HP-33 shows the admission's refusal in both engines. Within Lean, the access and the readers of a static alias's terminal owner are theorems (`ParentPropertyOwnerAccess.lean`), but that the evaluator passes the owner record, which `ResolvedProperty`, `AliasChaseEnd` and `AliasTerminal` values carry, to no other reader is a source reading (Source; that module's note), not a theorem: no theorem relates whole evaluations under the two owners. |
| E-30 | THE member admission is ONE decision. `admitMember? ctx owner p` refuses (`none`) or admits with its evidence: the owner activations the access used, one serial per requirement, in requirement order, duplicates kept (`some []` when it used none: an exported member, or a local-only one without requirements read from a site with a scope). The verdict `memberAccessible?` is its `isSome`. Every corner is stated: malformed host depths, unbound names, an absent site scope, unactivated owners and synthetic contexts whose chain holds the owner's declaration under another activation are refused, and an exported member is admitted with no evidence. A selected dot member carries the evidence of the admission that dominates it (`DotSelection.member`); no evaluator site reads the evidence. | `admitMember?`, `memberAccessible?`, `DotSelection.member`, `selectDotEdge`, `classifyPlanRouteWith`, `aliasStepNavigateWith`, `openNavigateWith`, `resolveAlgForOpen`, `lookupOpenProperties`, `lookupLexicalPropertyRaw`, `EvalBody.evalDotCallCounted`, `EvalBody.resolveDotReceiver?`, `EvalBody.projectNeedStructuralMember` | `memberAccessible?_of_admitMember?`, `admitMember?_of_memberAccessible?` (`KatLang.lean`); `admitMember?_evidence_length`, `admitMember?_step_positions`, `admitMember?_step_names`, `selectDotEdge_member_evidence`, the corners `admit_exported`, `admit_localConditional`, `admit_no_site`, `admit_no_positions`, `admit_unresolved_depth`, `admit_unbound_name`, `admit_unactivated_at_depth`, `admit_off_chain_at_depth`, `admit_no_owner`, `admit_unactivated_names`, `admit_off_chain_names` (`MemberAdmission.lean`). Guards for the evidence's shape and every refusal corner with its controls (`MemberAdmissionGuards.lean`) | None | Production Lean + Guard | C# decides in one owner walk (`Evaluator.AccessOwnersUsable`, under `Evaluator.IsAccessibleFrom`) and collects no evidence. E-10 and the host-parent corpus give finite cross-language evidence. The receiver-head replay now gives `S[7, L[6], L[6], 1, 6]` for W in both engines. |
| E-32 | The ordinary collection binding derives its counted callback items from `input.items`, in order, with count 1, and preparing a builtin's collection keeps its items: the empty policy refuses or passes them on unchanged, and the numeric check only adds a numeric view. | `PreparedSequenceBuiltinInput.iterationItems`, `EvalBody.bindSequenceBuiltinArguments`, `EvalBody.applyBuiltinCountedSequence` | `emptyPolicy_bind`, `prepare_items_bind`, `prepare_items` (`EvalMapLaws.lean`). `CollectionConsumerGuards.lean` runs whole programs through the bounded public run over every alternative of a binding (E-33) and its failures: each completes with the production run's outcome, which is pinned as a value or an error. | None | Production Lean + Guard | C# constructs `CollectionIterationItems` in the callback arm (`Evaluator.Builtins.cs`, `Evaluator.Results.cs`). E-32 concerns item preservation on success. [COLL-05](../constitution/constitution.md#law-coll-05) failure detail from `collectSingleAtomicNumbers` has tested agreement through [Lean guards](../../lean/CoreTests/ErrorTaxonomy.lean), [shared cases](../../conformance/features/collection-builtins.json) and [C# routes](../../dotnet/tests/KatLang.Tests/DifferentialObservationTests.cs). The insertion simulation below preserves this detail under address shifts. It proves neither the field specification nor cross-language refinement. |
| E-33 | Three exhaustive binding alternatives. Ordinary input carries complete items and prepared controls. An argument view preserves its plan. A retained slice preserves its cells and controls. Binding checks arity and obtains input before preparing the suffix. An algorithm control records the original supplied cell. The consumer checks metadata before even an empty map or filter. Only nonempty stages request projection. The fold initial value is an ordinary VALUE control prepared after the input. | `BoundSequenceBuiltinArguments`, `bindSequenceBuiltinArguments`, `checkStageCallback`, `applyBuiltinCountedSequence`, `expectPreparedSequenceBuiltinAlgorithmSuffixArg` | `StageControlCheck.lean` proves `StageControls`, `check_ok`, `check_refused`, `check_stateless` and `current_refuses`. Malformed binding controls have the same refusal in `StageControlCheck.Witness.current_fails` and `StageControlCheck.Witness.adapter_refuses`. `SuppliedCallbackCells.lean` establishes `bind_controlsFrom`, `bind_suppliedCell`, `bind_checkedCallback`, `source_entries`, `public_run_entries` and `handReplay_eq_fuel`. `EmptyInput.map_supplied` and `EmptyInput.filter_supplied` quantify over every evaluator answer. `Forged.twoCallbacks_outside` marks the separate hand-built boundary. See `StageControlCheckGuards.lean`, `HandBuiltCallbackStagesGuards.lean` and `SuppliedCallbackCellsGuards.lean`. Heap insertion under E-18.11 uses `HeapInsertionControls.lean`, `HeapInsertionAllocation.lean`, `bind_bodyInsertedAt`, `bind_bodyInsertedAt_settles`, `sim_consumer`, `consumer_bodyInsertedAt` and `consumer_after_bind`. | Valid source reaches a single callback descriptor for these stages. The control proof for an arbitrary binding answer is conditional on its shape. An empty input still checks the controls. The consumer alone needs agreement on recursive answers and preservation of the specified domain. It allocates no cells between requests. The binder also requires the heap to reach the insertion base and its probe to be stable where used. Framed instances discharge the heap bound. It compares exact shifted results, errors and retained states on completion. E-32 supplies the preparation laws. | Production Lean + Guard | The production discharge of the general heap-insertion contract remains open (E-18.11). Neither the executable malformed-control guards nor the comparisons of generic and optimized C# establish general refinement. |
| E-35 | The key of one visit of an alias chase. An `AliasChaseKey` holds the ordered host marks and the ordered component marks of the alias's declaring chain and, as opaque printed text, the alias's declaration, its resolving scope shape and the activations of that chain. Two visits are one step exactly when the three fields are equal, and a chase that reaches a key of its visited list ends in an alias cycle. An alias with a declaration identity is keyed by its binding alone, a declaration-less one by its printed shape as well. Different host marks, or different component marks, are different keys, with no assumption about the printer. | `AliasChaseKey`, `aliasCellKey`, `aliasChaseKey`, `aliasStructureContext` and the evaluator requests and bodies for `aliasStepIsRuntime` and `resolveAliasChase`. A binding cell's key has the same three fields (`AliasBindingCellKey`, E-36). | `HostScopeIdentity.lean`: what a visit adds to the binding (`aliasChaseKey_of_declaration`, `aliasChaseKey_anonymous`); separation (`aliasCellKey_separates`, `aliasChaseKey_separates`, `aliasCellKey_separates_ancestor`, `aliasCellKey_separates_components`, `aliasChaseKey_separates_components`); one key for equal marks and equal remainders (`aliasCellKey_eq_of_components`); chains without host marks (`aliasCellKey_tokenFree`, `aliasCellKey_eq_iff_of_tokenFree`). `AliasKeyGuards.lean` § 1 executes what the remainder decides: a reference and a carrier of one declaration, declaration-less aliases, two declarations, levels that declare nothing, and activations above the declaring level. It also runs a chase from given visited lists: the alias's own key anywhere in the list is the cycle, and a list without it changes nothing in the example. The structure step passes its visits in order to the route decision. Section 4 compares the result and final state of fuelled and public runs and checks that admission refusals precede evaluation. | Keys with equal marks are compared by their printed remainders, so a concrete comparison of that kind retains the E-18.13 boundary. | Production Lean + Guard | C# uses `Evaluator.AliasChaseVisit` and the nearest activation. The Lean remainder retains the entire activation chain (see the alias-chase-key experiment). E-37 gives the domain of agreement for their activation components. A component mark is `componentToken?` of a level, its declaration whenever the level's own lists declare something, and the printed remainder names the declaring binding's declaration over a shape whose identities `cacheScopeShape` erases. `AliasKeyGuards.lean` and `CoreTests/HostScopeIdentity.lean` pin that two declarations are two keys, which `HostScopeIdentity.lean` states for a declaring scope (`sameDeclaringScope_shared_distinct`). C# keys a declaring level by its declaration identity (`ScopeChainIdentity`), never by list object. |
| E-36 | The key of a runtime-target alias's binding cell. An `AliasBindingCellKey` holds the ordered host marks and the ordered component marks of the alias's declaring chain and the declaration and its kind. The declaring owner and binding context remain opaque printed text. The run's table holds `AliasBindingCellKey × Nat` rows read by `lookupAliasCell`, whose first matching row wins, so two uses read one row exactly when the five fields of their keys are equal. A key reads the state only through its activation array. Different host marks, or different component marks, are different keys, with no assumption about the printer. What one key's cell gives its uses is E-20. | `AliasBindingCellKey`, `lookupAliasCell`, `aliasBindingCellScopeKey`, `AliasBindingCellKey.withContext`, `aliasBindingCellKey`, `EvalState.aliasCells`, `aliasBindingCellRecorded`, `valueViewCell?` | `RuntimeAlias.lean`: the fields (`aliasBindingCellKey_fields`); what a key reads of a state (`aliasBindingCellKey_activations`, over `propertyOwnerBindingContext_activations` and `aliasCellBindingContext_activations`; `aliasBindingCellKey_of_owner_context`; `aliasBindingCellKey_stable`); the uses that have one key (`aliasBindingCellKey_agree`, `aliasBindingCellKey_read_entry`, `aliasBindingCellKey_exported_same_invocation`, `aliasBindingCellKey_exported_run_scoped`, `aliasBindingCellKey_inline_run_scoped`, `aliasBindingCellKey_inline_call_owned_reader_free`, and the prelude instance used by `aliasBindingCell_module_root_shared`); two keys for distinct printed owning invocations at a common structural scope (`aliasBindingCellKey_exported_calls_differ`). `HostScopeIdentity.lean`: separation (`aliasBindingCellKey_separates`, `aliasBindingCellKey_separates_ancestor`, `aliasBindingCellKey_separates_components`) and one key for equal components including the declaration's kind (`aliasBindingCellKey_eq_of_components`). `AliasKeyGuards.lean` §§ 2–4 keys 108 uses (identified and declaration-less aliases, exported and local-only, host, component and activated levels, three states) and finds 20 keys. Its declaration-less samples are transparent references. The value-view guards also include structural carriers, property-less references and module roots. It also checks anonymous and identified reuse, the key of a value view, the marks as fields, the first match of a table with a duplicate row, installation on a miss, reuse, a value-view lookup, an unbound parameter row, and that whole programs record no key twice. | The remainder stays printed text by the owner decision of 2026-12-03 (structural AST equality deferred), so concrete comparisons it decides keep the E-18.13 boundary; that two distinct owning invocations print differently is a premise of `aliasBindingCellKey_exported_calls_differ`, executed by guards. | Production Lean + Guard | C# keys the cell by `ZeroArgPropertyCacheKey.ForAliasBindingCell` over object identities. Whether that key and the nominal key put the same reads in one cell is compared only finitely: by E-20's tests and by the scratch [alias scope identity experiment](experiments/alias-scope-identity/README.md#per-decision-comparison-6-december-2026), which no test runs. On 6 December 2026 (`53606aeb`) its trace of `aliasBindingCellRecorded` and `valueViewCell?` found the same partition, run by run with every activation held fixed, across 524 inputs selected by a C# visit or lookup. Of these, 208 had a C# store lookup. The comparison separates encoded host graphs and ordinary source and reports unsuccessful value-view probes separately. A component mark is `componentToken?` of a level, its declaration whenever the level's own lists declare something, and the declaration field identifies the binding over a shape whose identities `cacheScopeShape` erases. `AliasKeyGuards.lean` and `CoreTests/HostScopeIdentity.lean` pin that two declarations are two keys. C# keys a declaring level by its declaration identity (`ScopeChainIdentity`), never by list object. |
| E-37 | Activation chains at alias-chase visits (owner option 2, 4 December 2026). For every prepared public run from `EvalState.empty` and every root-row input, one association gives the outer chain of each activated level observed at a recursive chase request. At fixed declaration and declaring-chain shape, the nearest and full-chain components then give the same repeat decision. This public-run statement is **proved for production** (`production_chase_association`, `production_chase_repeat`). | `runResultM`, `identifyPropertyExpr`, `recordParameterActivation`, `bodyBindingContext` (E-12), `enterAlgorithmBody`, `enterPropertyOwnerBody`, `wireSelectedBranchBody`, `anchorChain`, `aliasBindingCell`, `EvalBody.resolveAliasChase`, `runtimeAliasStepWith`, `staticPathSelectWith`, `aliasStepNavigateWith`, `lookupLexicalPropertyRaw`, `EvalBody.aliasStepIsRuntime`, `aliasRouteIsIntrinsicWith`, `EvalBody.lookupLexicalProperty`, `EvalBody.lookupLexicalValueProperty`, `EvalBody.evalAlgOutputPreparedCore`, `EvalBody.projectNeedCallable`, `NeedProjection.step`, `EvalBody.algorithmIntrinsicRoute`, `EvalBody.needPlanNormalizeCallee`, `needActivateBranch`, `EvalBody.evalAlgOutputCountedCore`, `EvalBody.aliasValue`, `EvalBody.aliasOriginBinding?`, `EvalBody.cellCalleeBinding?`, `NeedLink.decodeCallee` and, through `dialogueBodyMintedRest_holds`, the body dialogue (`EvaluatorDialogue.body`) of every `EvalCall` constructor. | **Production results** ([ActivationChainRest.lean](../../lean/KatLangArityLaws/ActivationChainRest.lean)): `production_chase_association` and `production_chase_repeat` take only `program` and `rows` and state the full conclusions of `public_chase_association_of_rest` and `public_chase_repeat_of_rest`. `dialogueBodyMintedRest_holds` proves `DialogueBodyMintedRest` by exhaustive cases over the 80 `EvalCall` constructors: the 14 in `dischargedCall` are excluded by its premise, and each of the other 66 is its own `body_<constructor>_minted` (a `?` in the name is spelled `Q`: `body_resolveDotReceiverQ_minted`) in one of eleven `ActivationChainBodies*` modules. `dialogueBodyMinted_holds` proves the full `DialogueBodyMinted`. Its `endpoints` gives `bodyMinted_holds`, hence `production_minted_from_empty` for the public final state on every outcome. Each body theorem walks the actual body dialogue with `dm_tac` ([ActivationChainWalk.lean](../../lean/KatLangArityLaws/ActivationChainWalk.lean)), a proof search whose output the kernel checks, over the operation contracts of `ActivationChainSpecs` (the installers, cell supply and allocation, lookups, navigation, library loops and the named helper witnesses of `EvaluatorDialogue`) and `ActivationChainBinder` (`bindSources_dm`, `chooseBranch_dm`: the clause binder of family dispatch). `#print axioms` of the two chase results and the public endpoint lists only `propext`, `Classical.choice` and `Quot.sound` (`#guard_msgs` in the module). [ActivationChainGuards.lean](../../lean/KatLangArityLaws/ActivationChainGuards.lean) replays the public run of HP-31d (`openRunStops`, compiled `#guard`s): `visitsNestedAlias` observes the chase of `S.A` (the alias targeting `H`) with an unactivated declaring level directly under three activated levels and the innermost of the three as nearest. No chase has more. The activation indices in every requested chase strictly decrease outward and were recorded before the request. [ActivationChainMinting.lean](../../lean/KatLangArityLaws/ActivationChainMinting.lean). **Checked local results** include the first public request (`public_entry_minted`), both installers, property-body entry, anchoring, cell establishment and reuse, and the actual recursive row request following ordinary body entry (`prepared_output_entry`). The invocation, structure and value wrapper dialogues satisfy their local obligations. For finite invocation-chase prefixes whose route probes return true in their entry states and whose admitted cell reuses return already published identities, `CachedChasePrefix.common_world` and `cached_prefix_repeat` require only a described initial state, algorithm and context. `CachedChasePrefix.production_run` pins the residual computation of a completed chase. **Public results from the body contract** are `public_chase_association` and `public_chase_repeat`. They use the actual recursive requests and entry states of `EvaluatorDialogue.history` for the one public root call in any chase mode, including entries preceding fuel exhaustion. `history_minted` threads worlds through each history. Increasing fuel retains earlier calls and states, so `observed_mintedChain` obtains one map across all fuel bounds. A completed root has a finite history with its exact production outcome and state. `activationChain_eq_iff_nearest` gives component agreement on algorithms observed in that run. `nearest_does_not_determine_chain` exhibits the failure outside a common association. [ActivationChainDialogues.lean](../../lean/KatLangArityLaws/ActivationChainDialogues.lean) checks the production body dialogue of `resolveAliasChase` for every algorithm, visited list and chase mode. With runtime projection enabled, the chase obtains the binding cell and requests its callable; no reader is judged (owner decision of 2026-12-12). On a cold projection, `project_callable_dialogue_minted` checks the marking write, the written projection when required by the suspension, and publication of a completed outcome in the reply's world. The static branch follows lexical or open selection and requests structure at member edges. Both continuing branches extend the visited list. The runtime continuation passes no binding, while the static continuation passes the selected owner and binding. `discharged_dialogue_minted` covers the chase, its three wrappers, both route probes, cell projection, planned-callee normalization, both lexical lookups, the counted and prepared body readers, the bare alias read (`alias_value_dialogue_minted`) and the publication origin of an alias (`origin_binding_dialogue_minted`). The origin proof uses `cell_callee_minted` to follow the recorded callee edges. Both alias kinds are wired in the cell's minted caller. The transparent reference requests its origin there and the structural carrier in the minted dispatch context (PROP-06). `decode_callee_minted` covers the separate link decoder. The origin no longer calls it. The lookup and static-navigation contracts apply at both the minted and bounded level conditions. `navigation_anchored` supplies navigation's activation-index admission for any parameter read in a described context and state. It uses the `LevelNone` contract `siteScope?_deep` at the bound instance. A cell's lexical callee uses `dPost_lookupLexicalPropertyRaw` at the minted level. `enter_skips` and `enter_installs` use the production entry equation and its existing `WhileRoundProduction.entryRecords` control. `property_entry_control` gives the actual property reader's exit state under either control outcome. `dispatch_requires_mint` pins the fresh index and wired body. `selected_branch_request` carries the installed body, its context and the state into the ordinary counted reader's precondition in the world minted over the family's parent. Minting holds at unactivated levels, so minting alone does not detect a lost caller or activation. `alias_param_request` pins the parameter row's request to the context with the alias pushed on the caller. `family_reader_request` pins the production dispatch's counted-reader request after binding. The family is pushed onto the original caller, and the request carries the bound parameter, the one installed invocation activation and the wired body's activation index. The prepared reader issues its row request after ordinary body entry. | **None for the Lean statement.** `dialogueBodyMintedRest_holds` discharges `DialogueBodyMintedRest`, the premise of `public_chase_association_of_rest` and `public_chase_repeat_of_rest`: at every recursive request of every remaining body, the request and its entry state are described in an extension, and the continuation accepts each contract-respecting completed reply in its world. Family dispatch is covered. By `family_dispatch_requests`, a bare read of a clause family `fam` from state `s` requests `.evalZeroArgumentDemandOutputCounted fam ctx env` at `s` in the entry world, which reaches `.evalNeedFamilySupply fam [] ctx env "conditional"` at `s` through `.evalConditionalCallCounted`; `body_evalZeroArgumentDemandOutputCounted_minted`, `body_evalConditionalCallCounted_minted` and `body_evalNeedFamilySupply_minted` prove the three, the last through the clause binder (`selectNeedFamilyBranch`, `NeedBinder.chooseBranch`, `NeedBinder.bindSources`). `activateBranch_ms` uses `selected_branch_request` in the world reached by the binder. Endpoint preservation alone is equivalent to `BodyMintedRest` (`bodyMinted_iff_rest`) and suffices for `public_minted_of_endpoint_rest`; it gives no intermediate-request history. `public_entry_minted` covers the first public request. The creation-site lemmas identify the outer chain at a write, and the body theorems carry that extension forward. An index with no observed occurrence has no prescribed value in the cross-fuel map. `HeapInsertionProbeSettles` (E-18.11) bounds its born cells by the recorded activations. Minted data is bounded (`bAlg_of_minted`). Applying that fact at a fresh allocation needs the source and caller in the world before the push. `BodyMinted` describes request endpoints. `HeapInsertionCellsBorn` (E-18.11) states the bound alone as a request contract (`CallPreB`, `CallPostB`: this row's request table for the weaker level condition `boundLevel`) and proves it at the push of every direct allocation of a suspended expression from the enclosing operation's inputs. `HeapInsertionCellsBorn.body_of_remaining_bounds` reduces its per-body obligation to `AddressLayer.BoundsPost` outside `Covered`, which `BornPass.remaining_bounds` proves (`BornPass.bornContract_body`, E-18.11). The unrestricted instance gives the bound alone. E-20's separate restriction concerns alias declarations. E-37's `BodyMinted` follows from `dialogueBodyMinted_holds`. | Production Lean (public chase association and repeat decision, every body dialogue, run endpoints, installer controls and selected-branch handoff, specified cached chase prefixes) + Guard (HP-31d nested chase) + Source + C# test | [C# activation audit and controls](#e-37-activation-identity-in-the-c-evaluator). C# uses the nearest activation object and Lean retains the full chain. The C# writers preserve the association by inspection under the public input contract. The tests compare the activation components on finite controls. There is no machine-checked C# bridge. Scope provenance and the printed remainder (E-35), binding cells (E-36) and Rust remain separate. |
| E-13 | Loop setup is installed. The `repeat` and `while` arms of `applyBuiltinCounted` are the arity gate, the one binder, the capture of the sourced initial supply and, for `repeat`, the count, then the driver and final materialization; production completes exactly when those stages do. Setup precedes the count, a negative count stops before any iteration. The capture records no route for an unrouted step and follows ONE timing rule (owner decision 2026-12-10, C2-1, which makes the `.Algorithm` exception of the owner decisions of 2026-12-09, Options 2 and 1, a consequence): a selection is decided when a supply depends on it, and a member's access is checked when the edge is used. With an `.Algorithm` link edge as the step's callee, whatever its receiver (`loopDefersRouteIn`), `NeedPlan.loopViewCells` prepares the written supply and `NeedPlan.loopCalleeCell` records the link through `NeedPlan.deferredCalleeCell`; with a dotted edge of another name (`loopSelectsRouteIn`), `NeedPlan.selectedViewCells` selects the route without its member admission, prepares that route's bundle and records its callee through `NeedPlan.deferredCalleeCell`; the first iteration's projection decides an unselected edge and checks the selected member's access | `applyBuiltinCounted`, `metaLoopCaptureSourced`, `metaRepeatSetup`, `NeedPlan.loopDefersRouteIn`, `NeedPlan.loopSelectsRouteIn`, `NeedPlan.selectedViewCells`, `NeedPlan.loopViewCells`, `NeedPlan.loopCalleeCell`, `NeedPlan.deferredCalleeCell` | `repeat_arm`, `while_arm`, `repeat_completes_iff`, `while_completes_iff`, `repeat_setup_stages`, `while_setup_stages`, `repeat_capture_failure`, `repeat_count_failure`, `repeat_negative_count` (`FiniteLoopCorrespondence.lean`); the deferral: `loopDefersRouteIn_link`, `loopDefersRouteIn_recorded`, `loopDefersRouteIn_not_link`, `loop_setup_of_recorded_route`, `loopCalleeCell_run`, `loopViewCells_run`, `step_is_recorded_callee_cell`, `step_establishment_inert` (`MetaLoop.lean`), `deferredCalleeCell_inert` (`AlgorithmProjection.lean`) | Stage theorems: cell-backed arguments of a captured plan, and a completed `CaptureRun`. The arm equations and the completion equivalences have none. The loop binder is channel-free (`repeat_binder_channel_free`) | Production Lean | None for this statement. Dot route: E-17 (`dot_repeat_funnel`, `dot_while_funnel` reach these arms from `Step(x).repeat(n)` / `Step(x).while`) |
| E-14 | Driver composition. Every completed production `repeat` driver run of `n` rounds is a finite derivation over the real cells — the SOURCED state: each cell with its written slot, the captured call's for the first round and none for a round's fresh Ready cells (`readyState`; 2026-11-15) — and conversely; likewise `while`, for false after finite accepted transitions and for an ordinary error after a finite prefix. The false round keeps its entering cells and the state it left. Whole builtin: `repeat_builtin_iff`, `while_builtin_iff`. No rollback: `repeat_trace_retained`, `while_trace_retained` | the `.repeatBuiltin` arm of `applyBuiltinCounted` (`repeatLoop`), `EvalBody.whileLoop`, `WhileRound.advance` | `repeatDriver_zero`, `repeatDriver_succ`, `repeatDriver_add`, `repeat_trace_iff`, `while_trace_iff`, `repeat_after_setup_iff`, `while_after_setup_iff`, `repeat_zero` ([`FiniteLoopCorrespondence.lean`](../../lean/KatLangArityLaws/FiniteLoopCorrespondence.lean)); `FiniteLoopCorrespondenceGuards.lean`. After projection returns a step algorithm, E-7's `runNeedStepSlots_run_iff` and `runNeedWhileRound_run_iff` relate the completed round premise to its dispatch in either direction. The conditional constructors `RepeatTrace.next_of_dispatch`, `RepeatTrace.stepError_of_dispatch`, `WhileTrace.stop_of_dispatch`, `WhileTrace.next_of_dispatch` and `WhileTrace.roundError_of_dispatch` take a completed dispatch run in place of the round premise (guards `two_rows_then_one_of_dispatch`, `user_round_of_dispatch`, `one_transition_then_false_of_dispatch`). A projection error or refusal ends the derivation before dispatch. Zero-count `repeat` has no round | Each round stays an atomic production subcall in the derivations. E-7's round equations are per round: they rewrite one completed round, or relate a round to its dispatch up to normalization, and make no trace statement unconditional. The dispatch constructors DERIVE only the round premise. Each constructor assumes the successful projection and a dispatch run with the specified outcome and exit state. An error case takes any ordinary error. A `next` case also assumes the remaining derivation. Whole-builtin theorems take a completed setup. Fuel exhaustion is excluded from every derivation; no termination or fuel bound is claimed | Production Lean | None for driver composition (a round's expansion is E-7). Termination of a driver run is not claimed (E-1) |
| E-15 | One step against ordinary dispatch over the same prepared cells and state. For a user step the comparison starts at `evalNeedUserSupply`. A qualifying written zero-supply call can first enter `zeroArgPropertyPublication`. Within the comparison, both complete together and reach the same state; the ordinary value is `ordinaryValue` of the row supply; an error is the same error, nested on the ordinary side (a family keeps its step frame around it). Since 2026-11-15 the step's state is the SOURCED supply (`NeedSupply.Sourced`): a user or family step is compared with the ordinary call over its cell addresses (`.map Prod.fst`), and a BUILTIN step with the ordinary dispatch over the SAME sourced supply, written slots included — `ordinary_builtin_is_step_application` holds for every sourced supply (it was stated for the source-free projection only), so the error-equality of `count_one_builtin`, `count_one_alias_builtin` and `count_step_value` now covers a failing VALUE demand of a written argument (a block's `unresolvedImplicitParams`, a family named by its reference, a property's arity context). A count-one repeat appends the emitted slots to the same state as completed Ready cells. Every Result has the required shape. On canonical slots the counted values are equal; at the whole builtin a user error is identical | `runNeedStepSlots`, `evalNeedUserSupply`, `evalNeedFamilySupply`, `evalAlgOutputSlots`, `evalAlgOutputCounted` | `reader_agreement`, `user_step_agreement`, `family_step_agreement`, `repeat_one_round`, `count_one_user`, `count_one_family`, `repeat_builtin_count_one`, `loop_value_of_canonical`, `noncanonical_counterexample` (`FiniteLoopCorrespondence.lean`). The comparison is stated over the fuel chain (`CompletedAt`) and keeps its statement for every monotone activation (`shared_activation_forward`, `shared_activation_backward`, `shared_agreement`). For a finite computation a completed run over the fuel chain is a completed production run, by one proof (`completedAt_iff_of_finite`); `completedAt_iff_of_sequential`, `completedAt_call`, `completedAt_step` and `DotFunnel.completedAt_finite_iff` are its forms. Both receivers run the same user or family activation. Each activation has an ordered dialogue, which supplies the `Sequential` premise of `shared_activation_forward_of_sequential` and `shared_activation_backward_of_sequential` and yields `finite_userActivation` and `finite_familyActivation`. The concrete completion equivalences are `completedAt_userActivation_iff` and `completedAt_familyActivation_iff`. The user activation's domain is proved over production (`user_activation_domain_of_production`) and read over the fuel chain from it (`user_activation_domain`); `litStep_count_one` discharges both row premises for its literal row using `count_one_user_plain`. Widening (`FiniteLoopSurface.lean`): `boundedRows_of_valueRows`, `userRowsBounded_of_valueRows`, `familyRowsBounded_of_clauses`, `user_slots_canonical`, `family_slots_canonical`; value equalities `count_one_user_value`, `count_one_family_value` (repeat(1) completes with `v` iff the ordinary call does, with no loop-success premise on the call side); plain-row steps `count_one_user_plain`, `count_one_family_plain` (agreement and one-round equation from the projection alone), `value_state_of_agreement` (exact final state); builtin steps `builtin_step_value`, `count_one_builtin`, `count_one_builtin_ok`; specified results `count_application_value` / `count_one_count_value` (top-level collection length) and `if_application_value` / `count_one_if_value` (selected branch, both Boolean flags); alias steps `alias_loop_forwards`, `alias_call_forwards`, `alias_user_step_agreement`, `count_one_alias_value`, `count_one_alias_builtin`; `FiniteLoopSurfaceGuards.lean` discharges the row premises on `x + 1`, `x + 1, x < 3`, a capture, a clause family and an alias, and runs every new shape and every Lean builtin constructor. *(2026-11-16: the condition premise of `if_application_value` / `count_one_if_value` is stated on the production operation `evalArgumentValue …` — the same proposition as before, that operation now being the value of `evalArgumentValueCounted` by definition; `resolved_builtin_eq` is `rfl`.)* | `UserStep`: user body, written output, checks pass, no value view. `UserRowsBounded`/`FamilyRowsBounded`: this run's rows have value-boundary counts, DISCHARGED for every user step and every family clause body whose rows are value-boundary rows (`valueRow`: literals, `()`, unary/binary/comparison operators over ANY operands, captures, names, inline blocks, selections, lists, joins, spreads). Canonical slots: DISCHARGED for scalar rows (`scalarRow`: the literal and operator subset). Builtin steps: the application-relative theorem covers every Lean `Builtin`; equality with the call value needs a canonical result (`scalar_canonical` for numbers, Booleans, strings). The explicit `count` formula assumes completed argument binding with an ordinary prepared collection (no view or retained slice); the explicit `if` formula assumes a Boolean condition and completion of the chosen branch, plus canonicity of the chosen result for the loop value equality. Neither formula assumes the builtin call result. Alias steps: the resolution outcome is a premise. The unrestricted equality is false (`noncanonical_counterexample`) | Conditional | Bare parameter rows (`Swap(a, b) = b, a`), bare call rows (`W(x) = F(x)`) and dot-member rows: their count is the supplied cell's or the callee's, which needs a heap-wide count invariant (no theorem bounds a builtin's own count or a demanded cell's). Canonical values of non-scalar value rows and of builtin list results (a theorem of E-25, from a `CInv` state and a canonical environment; this row's premises are not re-derived from it). Closed-form result laws for builtins other than `count` and `if`, and for `count` over views/retained collectors. Math/host steps outside Lean's `Builtin` type remain C# evidence. Alias resolution success (the user-target alias value law also requires nonempty supply) |
| E-16 | Lean and C# loops agree on the finite corpus: one-round nonempty-supply comparisons, zero iterations, cardinality, condition-first order, failure after a successful prefix | `Evaluator.Loops.cs`, `Evaluator.Needs.cs`, `Evaluator.MetaBuiltins.cs` | `LoopStepCallableDispatchTests`, `LoopCardinalityLawTests`, `LoopConditionFirstTests`, `MetaLoopInterfaceTests`; Lean `CoreTests/LoopSteps.lean`, `LoopCardinality.lean`, `LoopConditionFirst.lean` | Stated corpus and the neutral observation only. Lean counts are integers; C# conversion and limits have their own tests | C# differential | Any proof about C#: E-10 |
| E-17 | Q-66 dot funnel: an extension dot call IS the written call. After a receiver probe that completes at `(.ok alg?, s')` with an extension miss (`selectDotEdge`), `target.F(args)` run from `s` and `fallback(target, args)` run from `s'` are both incomplete, or both complete with the same final state and the same value, or the same inner error under `CtxMsg.dotCall target F` and `CtxMsg.call fallback`. The callee origin is read only for an empty supply. A fallback that resolves to a builtin reaches its `applyBuiltinCounted` arm over the ordinary supply cells of `target :: args`, so `Step(x).repeat(n)` / `Step(x).while` reach the E-13 arms | `EvalBody.evalDotCallCounted`, `selectDotEdge`, `EvalBody.callLexicalWithReceiverCounted`, `prepareLexicalDotCallArgs`, `EvalBody.evalCallCountedExpr`, `EvalBody.evalResolvedCallCounted`, `EvalBody.evalSuppliedCallCounted` | `dot_funnel`, `dot_run`, `written_run` (one argument, `production_of_inner_run`), `dot_route_ok`, `dot_route_error`, `lexical_call_body`, `written_call_body`, `callee_production`, `fuel_origin_independent`, `supplied_origin_independent`, `resolved_origin_independent`, `dot_builtin_funnel`, `dot_repeat_funnel`, `dot_while_funnel`, `dot_repeat_arm`, `dot_while_arm` (`DotFunnel.lean`); guards `DotFunnelGuards.lean`, including the negative control `Box.F(1)` ≠ `F(Box, 1)` | Route and funnel: every `rec`. Production: the probe COMPLETES (`.ok`) with an extension miss; the receiver is not a `.sequenceSpread` (`R*.F` is lowered to `F(R*)`); the fallback is `.resolve F` or `.param F`; Loops additionally require every supplied slot to be non-spread (`Plain`), including the count `n` for `repeat`, and `resolveAlg` to yield the prelude builtin. Incomplete runs keep their own entry states and are related by outcome only (`ProductionCompletes`). The unrestricted `R.F(args) = F(R, args)` is FALSE (a receiver declaring `F` takes the member route, DOT-01; the intrinsics `string` / `Invoke` / `Arguments` / `Algorithm`; a state-changing probe) and is not stated | Production Lean | C#: finite (`DotCallValueBoundaryTests`, CoreTests `DotReceiverSegments`, `DOTTED_CALL_EQUALS_DIRECT_REWRITE`). See also E-41 for `E** ≡ (E*)*`, E-42 for callback evaluation and E-9 for binding results |
| E-41 | REPEATED SPREAD (Q-66 item 4, SUP-04): `E**` and `(E*)*` agree as whole evaluations. For every operand expression `e` (an already spread one included), every **positive** number of further stars over `e*` and over the capture `(e*)` (`outer + 1`, including the two-star case `outer = 0`), and every context, environment and entry state, the two production runs end in the same state. They are both incomplete, or both give the same value and emitted count, or both fail with the same semantic error: the innermost one, with every payload and without the internal origin mark of `missingOutput`, so the operand's own missing output (`spreadMissingOutput`) and a nested one (`missingOutput`) are never exchanged. SEPARATELY, for argument and selector supplies: the spread capability returns identical items or transported cells. One slot and a whole formation with any number of stacked slots changed to grouped among arbitrary unchanged slots (`RespelledRow`) return identical cells and written sources. Each comparison includes equal final states, matching incompleteness and equal semantic errors on failure | `evalCounted`, `eval`, `evalSupplySpread`, `NeedSupply.slot`, `formNeedSupplySourced`, `evalSequenceSpreadOperandValue`, `peelSequenceSpreadLayers`, `openSpreadItems`, `openSupplySpread`, `spreadOperandFailure` | In `RepeatedSpreadProduction.lean` (namespace `KatLang.RepeatedSpread`). ROUTES: `stacked_production` and `grouped_production` are equations over one shared computation `firstLayers e` (the base operand evaluated once, then each star of `e*` opened) followed by the same outer stars; the grouped route only reframes a failure of the shared part. `capture_row_production` gives the recaptured value and `capture_counted_production` the standalone capture's count. EXPRESSIONS: `repeated_spread_expression`, read as `repeated_spread_completes_iff`, `repeated_spread_ok_iff`, `repeated_spread_error`, `repeated_spread_state`, `repeated_spread_phases` and `repeated_spread_value` (for `eval`). ERRORS: `groupedFailure_eq` (only a `missingOutput` from the shared layers gains the frame naming `(e*)`. An outer failure is unchanged), `groupedFailure_semantic`, `groupedFailure_own_output`, `groupedFailure_innermost`. ONE EXECUTION: `one_operand_run`; `first_layers_split` and `first_layers_split_supply` for every operand computation and every forcing operation; `operand_enters_once` and `grouped_operand_enters_once` for every state change attached to the operand. PEELING: `stars_spreadBase`, `spreadBase_not_spread`. SUPPLIES: `stacked_supply_production`, `grouped_supply_production`, `repeated_spread_supply`, `repeated_spread_slot`, `repeated_spread_formation`, `formed_supply_continuation`; `no_known_slice` and `no_transparent_slice` (neither spelling takes the known slice of `xs*`, E-11); `view_operand_refused` (an inner star refuses an argument view in both), `last_view_transported` and `last_view_slot_cells` (both supply slots keep the plan's addresses in order and read each source from the resulting heap) and `last_view_refused_as_value`. Runs and controls: `RepeatedSpreadProductionGuards.lean`, CoreTests `RepeatedSpread` | No premise on the operand, the values or the entry state: canonicality (E-25) and reachability are not used. The last-star results take `outer = 0` and a shared run yielding just one argument view. `last_view_transported` assumes a successful `NeedPlan.viewSupply` read and `last_view_slot_cells` a successful `NeedPlan.viewCells` read, whether it prepares the supply or reuses it. `view_operand_refused` assumes the peeled operand gives a view. `origin_exact` is CONDITIONAL: the internal origin mark is identical too unless the shared layers fail with a raw own `missingOutput`. `operand_never_own` excludes that for every operand except an inline algorithm block. No unconditional origin-mark equivalence is claimed for a block with alias resolution. | Production Lean; `origin_exact` Conditional | Exact error equality fails for `({} + 1)**` versus `(({} + 1)*)*` (the extra frame). Resources and diagnostics are outside. For `[1, 2]**` and `([1, 2]*)*` C# charges 6 and 8 materialized items (`CaptureSpreadReviewTests.StackedAndGroupedSpreadAgreeInValueButCanDifferUnderAResourceLimit`). No fuel threshold is compared. C#: finite (`StarSyntaxTests`, the conformance cases of repeated spread) |
| E-42 | CALLBACK CALLS (Q-66 item 3, HO-02, HO-03): a callback invocation is the ordinary invocation. (i) RESOLVED. For every callee (user algorithm, clause family, flat binder, builtin, callable alias), every NONEMPTY list of counted arguments, every context, environment, callee name and property origin, the callback operation equals one computation: resolve an alias, allocate one Ready cell per argument in order, dispatch those cells with no written source. From every entry state both give the same value and emitted count, or the same whole error, with the same final state, or neither completes. (ii) WRITTEN. For a nonempty argument list the written call equals the callback when formation produces exactly the same Ready cells, addresses, absent sources and state. This holds for `F([c₁, …]*, [d₁, …]*, …)` with at least one constant in total (numbers, strings, Booleans or `()`). For a non-alias callee and one computed spread `F(E*)`, the callback starts after successful preparation of nonempty items. (iii) CONSUMERS. Every reached map or filter item uses the ordinary counted callback. A failed stage has no downstream consumption. `map` keeps the whole result. `filter` checks for a Boolean outside the frame. `reduce` over completed input and a prepared initial value equals the left fold of ordinary invocations. Each receives the item and accumulator as Ready values. A successful result becomes the next accumulator. A failing step has one `reduceStepContext` and ends the fold. Empty input returns the initial value unchanged. (iv) HISTORY. E-2 preserves the original suspensions and the published outcomes of demand cells. A suspended cell runs the first-demand computation. Re-entry while `evaluating` returns the cycle error without writing. Completion publishes the value or error for unchanged reuse. An incomplete production demand returns its entry state. (v) COMPLETED BOUNDARIES. For every production `EvalCall` returning a value or an ordinary error, every VALUE cell `evaluating` at exit was present and `evaluating` at the same address on entry. No newly allocated cell can be `evaluating` on exit. A cell idle at entry is still idle at exit, so the history of a position or verdict has only the suspended and completed cases there | `evalResolvedCallbackCallCounted`, `evalUserCallbackCallCounted`, `evalSequenceCallbackCallCounted`, `evalMapCounted`, `evalFilterCounted`, `evalReduceCounted`, `applyBuiltinCountedSequence`, `demandNeedRecursive` and `NeedSuspension` | RESOLVED and WRITTEN, `CallbackEvaluation.lean` (namespace `KatLang.CallbackEvaluation`): `ready_allocation`, `callback_is_ordinary_invocation`, `callback_is_supplied_call` (a callee that is no alias), read as `callback_completes_iff` and `callback_run_iff`. `callback_fuel_iff` states completion at SOME fuel on each side. `written_call_production`, `written_call_is_callback`, `FormsReady.cons`, `ConstantSpreads.formsReady`, `constant_spread_call_is_callback`, `number_spread_call_is_callback`, `written_call_after_preparation`, `spread_call_after_operand`. CONSUMERS. `CallbackEvaluationConsumers.lean` proves `map_item_is_ordinary`, `filter_item_is_ordinary`, `reduce_loop_same`, `reduce_production` over `ordinaryFold`, `reduce_empty_calls_no_reducer`, `demand_suspended`, `demand_suspended_reused` and `forwarded_call_is_step_call`. E-24 gives the complete stage order. HISTORY. `CallbackEvaluationHistory.lean` proves `demand_cases`, `later_demand`, `in_flight`, `reentry`, `nested_production`, `first_demand_publishes`, `incomplete_entry`, `stored_outcome` and `nested_cycle`. COMPLETED BOUNDARIES in `PlanActiveCells.lean` (`KatLang.ActiveCells`) use `NoNewMarks`, `NoNewMarks.fresh`, `NoNewMarks.idle`, `MarkRel.push`, `NoNewMarks.publish`, `actDisc_step`, `evalStep_tracks`, `body_step_noNewMarks`, `evalFuel_noNewMarks` via `EvaluatorCacheLaws.invariant_transfer_completed`, `production_noNewMarks` via `production_completes_iff`, and the incomplete-shell controls `step_incomplete_leaves_mark`, `body_step_incomplete_breaks_noNewMarks` and `demandNeed_incomplete_leaves_mark`. `CallbackEvaluationHistory.lean` gives `idle_of_history`, `idle_after_production` and `nested_cycle`. | (i) The argument list is not empty. No premise on the callee, the values, the entry state or reachability. Only an INCOMPLETE run is compared by outcome alone: a production operation then keeps its entry state, which a composed computation need not (`settled`). (ii) `FormsReady` is an equation about supply formation and mentions no call; it is discharged for the stated class. `written_call_after_preparation` assumes matching successful formation runs from the respective entry states. `spread_call_after_operand` assumes `spreadCollectorSlice?` is `pure none` and `evalSupplySpread` yields nonempty items. Both exclude an alias callee since resolution would precede preparation on only one side. (iii) The fold begins at any supplied result, list of counted items, reducer, context, environment and state. `settled` restores the entry state on incompletion. The independent demand equations assume a present suspended cell. `demand_suspended_reused` takes a completed demand and a disciplined computation in between. `forwarded_call_is_step_call` requires two parameter supplies returning those addresses unchanged and a user algorithm or clause family, because a builtin may read the written slot. (iv) The history of a cell concerns that address and its original suspension. First demand uses an idle suspended cell. Re-entry requires the evaluating mark. Reuse requires the matching completed memo. Ordinary list positions and fold steps carry no such premises. (v) Only `ProductionCompletes` is required. Entry heaps may be arbitrary and already contain active cells. `idle_of_history` uses an idle entry lookup, `NoNewMarks` and the lookup, suspension and `byState` equation of (iv). For an idle cell, `idle_after_production` obtains the history from E-2 and `later_demand` and rules out re-entry at exit by (v). Both heap relations compose. `HeapKept` alone cannot exclude a mark | Production Lean. Conditional on the stated runs or cell states for the builtin exits, first demand and rejection. Guard for the executable cases in `CallbackEvaluationGuards.lean` | FALSE in general, with a guard or a proof for each: the EMPTY argument list (an ordinary call may publish the property its origin names); a plain written argument `F(E)`, whose cell is suspended and may carry a callable identity or a capturable call (`plain_argument_is_not_ready`); an alias resolved after the allocation (a different heap). The production instance for an effectful `tick()` spread is a guard. A two-state law across the whole execution is false. The first demand computes with the cell `evaluating`, including during nested operations (`in_flight`, `nested_production`). In `nested_cycle` the nested demand completes with `demandCycle` from the already marked state. Comparing its exit with the state before the caller marked the cell violates `NoNewMarks`. Part (v) excludes incomplete executions. An incomplete raw shell skips publication and keeps its newly written `evaluating` mark, breaking `NoNewMarks` (`step_incomplete_leaves_mark`, `body_step_incomplete_breaks_noNewMarks`, `demandNeed_incomplete_leaves_mark`, over `NeedControl.Memo.suspended_incomplete`), whereas an incomplete fuel-core run discards its heap (`evalFuel_incomplete_normal`) and an incomplete production run returns its entry state (`production_incomplete_state`, `incomplete_entry`). A consumer passes its own callee name, which a family's `noMatchingBranch` reports. Separate obligations include collection binding and callback projection (E-19, E-32, E-33), reconstructing the earlier demand from the final heap alone, binding results (E-9) and suspended versus Ready arguments (E-8). C#: finite (the callback cases of the conformance corpus, `CallbackResultBoundaryTests`, `EagerReduceTests`) |
| E-18 | Plan conservativity: an invocation plan that nothing observes behaves exactly as the ordinary call. One execution of a FRESH plan (`plan = .unprepared`, callable route recorded, not `.intrinsic`) has exactly the outcome of `ordinaryCall` along that route, and its final state differs from the ordinary one at most in the plan record of the plan's own cell. Lean plans every supplied written invocation; C# runs J7-negative programs, and the unobservable supplied invocations of loop-only runs, on ordinary cells (CR-7), so C#'s plan-free route relies on it | `NeedPlan.execute`, `CallPlan.ordinaryCall`, `productionPlanRoute`, `NeedDemand.step`, `EvalBody.evalCallCountedExpr`, `EvalBody.evalResolvedCallCounted`, `NeedPlan.normalizeCallee`, `NeedSupply.form`, `NeedPlan.calleeAlong`, `NeedPlan.calleeCell`, `EvalBody.capturedCallee`, `EvalBody.algorithmOfValue`, `EvalBody.algorithmCalleeOf`, `EvalBody.evalDotCallCounted`, `EvalBody.projectNeedStructuralMember`, `classifyPlanRouteWith`, `NeedPlan.writtenDispatchName`, `NeedPlan.dispatchNameIn`, `EvalBody.resolveDotReceiver?`, `EvalBody.resolveAliasStructure`, `EvalBody.originBinding?`, `EvalBody.evalSuppliedCallCounted`, `EvalBody.referenceReceiverValue`, `NeedLink.receiverCell`, `NeedInvocationRole`, `allocateNeedAs`, `NeedPlan.supplyCallee`, `NeedLink.supplyReceiver`, `EvalBody.invocationReceiverValue`, `EvalBody.evalSuppliedAt`, `EvalBody.plannedReceiverValue`, `EvalBody.plannedLinkCallable`, `NeedProjection.step`, `projectParameterWith`, `capturedParameterActivation?`, `EvalBody.aliasStepIsRuntime`, `identifyRuntimeAlgorithm`, `EvalBody.algorithmIntrinsicRoute`, `NeedPlan.dispatchOriginIn`, `zeroArgPropertyCacheKey`, `EvalBody.resolveAliasChase`, `aliasBindingCellRecorded`, `aliasChaseKey`, `EvalBody.projectNeedWritten`, `EvalBody.projectNeedWrittenAt`, `NeedCallableState.projecting`; the static model `NavigationSourceDomain.SourceDomain` | [Claims and supporting declarations](#e-18-plan-conservativity) | See the premises of each claim | Conditional + Guard + C# test | OPEN. [Remaining obligations](#what-e-18-still-needs) |
| E-21 | The program gate of invocation-plan retention (J7), as a Lean predicate, agrees with C#'s gate on the differential corpora. A tree MAY CAPTURE CALLS when the admission walk reaches a `meta` capture of a parameter list, a name or a dot edge spelled with the prelude name of a builtin that declares a `meta` parameter (`while`, `repeat`), or a builtin node that declares one; the walk covers opens, property values, output rows, clause branches, parameter patterns, an alias target, every subexpression (a dot edge's fallback and arguments included) and every attached parent scope. Domain (recounted 2026-12-28 with the module program `enclosing_inference`, which cannot capture calls, and with the 76 language-spec programs added since the previous recount, 28 of which may capture calls; 4,964 on 2026-12-17 with the eight language-spec cases of the owner decision of 2026-12-17, under which a forwarding carrier written inline has one binding cell per run where no actual call owns its place, all of which may capture calls; 4,956 earlier on 2026-12-17 without the internal join node and the empty sequence's depth (Q-53, owner decision of 2026-12-16): the 19 internal-node explorer trees left with the node, and six explorer specials and the host-parent control HP-36w joined, none of which may capture calls; 4,968 on 2026-12-16 with the eleven language-spec cases of the owner decision of 2026-12-16, Option B, under which a forwarding carrier written inline publishes as a named one (PROP-06), two of which may capture calls, each through a `meta` parameter; 4,957 earlier on 2026-12-16 with the seven language-spec cases of the owner decision of 2026-12-16, under which a formula input is selected by its binding name alone, none of which may capture calls; 4,950 earlier on 2026-12-12 with the owner decision of 2026-12-11, question 1 (a), under which a read of a member declared only inside clause branches is refused before it runs and so is parse-level: 1 explorer case left the domain, and the 3 language-spec cases of such reads are parse-level; 4,951 before that, after `1fd5dd4d` added 30 language-spec cases and brought 14 parse-level programs back into the domain, 44 programs of which 28 may capture calls, after the previous recount; 4,907 on 2026-12-11 with the four host-parent cases HP-42j…m of the scope a written block is pre-wired under (owner decision of 2026-12-11), none of which may capture calls; 4,903 earlier on 2026-12-10 with the owner decision of 2026-12-09, Option B, under which a source program that holds a read that can never pass is refused before it runs and so is parse-level, and with the owner decision of 2026-12-10 that judges an alias row where it is written, whatever reads it: 62 language-spec cases (16 of which may capture calls; `open-reference-checked-where-it-is-opened`, which cannot, by the second decision) and 2 explorer cases left the domain, and the 7 controls of `never-passing-reads.json`, none of which may capture calls, joined it; 4,960 before it, with 22 language-spec cases and 2 host-parent cases added since the previous recount; 4,936 earlier on 2026-12-09 with the twenty-six host-parent cases HP-43 of the duplicate refusal of an `open` target's member step, none of which may capture calls; 4,910 earlier on 2026-12-09 with the five host-parent cases HP-38i…m of the admitted alias views' replay, none of which may capture calls; 4,905 on 2026-12-08 with the two host-parent cases HP-36u and HP-36v of the numbers in alias targets, neither of which may capture calls; 4,903 earlier on 2026-12-08 with the four LanguageSpec cases of Option S's unguarded sites, all of which may capture calls, and the two host-parent cases HP-35m and HP-35n, neither of which may capture calls; 4,897 earlier on 2026-12-08 with the fourteen host-parent declaration structure cases HP-15f…j and HP-42, none of which may capture calls; 4,883 earlier on 2026-12-08 with the three host-parent held-member-call cases HP-25u/v/w, all of which may capture calls; 4,880 earlier on 2026-12-08 with the three host-parent body-admission cases HP-41, none of which may capture calls; 4,877 earlier on 2026-12-08 with the seventeen host-parent duplicate-member cases HP-40, none of which may capture calls; 4,860 earlier on 2026-12-08 with the three host-parent cases HP-39 of Option K's worksheet and its two successful controls, all of which may capture calls; 4,857 on 2026-12-07 with the twelve host-parent cases HP-33l…o and HP-38, none of which may capture calls; 4,845 earlier on 2026-12-07 with the 17 HP-37 alias declaration field cases and three LanguageSpec cases, all of which may capture calls, that the previous count missed; 4,825 earlier on 2026-12-07 with the 20 HP-36 written-target cases, following the portable cases `algorithm-route-value-use-refuses-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse`, HP-32a's controls HP-32f and HP-32g; 4,803 earlier on 2026-12-07, after the twelve host-parent cases HP-35 of the host-built `.Algorithm` member route; 4,791 on 2026-12-06, after the portable case `exported-property-refused-through-callable-of-its-own-call` of Option K and the re-entry family's mixed-footprint series): the 5,041 Lean-comparable programs of `LanguageSpecCorpus` (877), `SemanticExplorerCorpus` (2,811), the SEM-2C generated cases (735 members), `HostParentDifferentialCorpus` (471, the only trees with host-attached parent scopes), `ModuleDifferentialCorpus` (13), `PlannedLoopTempFamily` (36) and `ConsultedLevelReentryFamily` (98 clean cases, 57 of them refused before they run, whose trees stay in the domain). Of these, 883 may capture calls and 4,158 cannot. Of 5,296 corpus programs, 255 have no Lean program and are excluded by their corpus's own rule (212 parse-level, 32 C#-only, 11 invalid generated cases: 9 SEM-2C cases and the re-entry family's 2 recovery trees); all otherwise-comparable trees pass preflight, with zero deferred regions and zero overrides | `Expr.mayCaptureCalls`, `Algorithm.mayCaptureCalls`, `ScopeCtx.mayCaptureCalls`, `metaBuiltinNames` (`MayCaptureCalls.lean`); C#: `AstStructuralPreflight.MayCaptureCalls` as decided by `CheckAdmittedProgram` | `MayCaptureCallsCorpus.lean` (generated: one `#guard` per program over the definition the corpus's own generated module holds, and per-corpus count guards), written and pinned by `MayCaptureCallsLeanArtifactTests` (`KATLANG_REGENERATE_MAY_CAPTURE_CALLS`); fixture guards `MayCaptureCallsGuards.lean` (the gate fires on the loop-only fixture, both META counterexamples and each clause at each position of the walk; it does not fire on `metaFreeSources`) | None for the guards. For every guard the C# test compares the encoding of the admitted tree to the full body of its named definition in the imported corpus module. C#'s first clause (a deferred module region) has no Lean form: that rule excludes zero otherwise-comparable trees. C#'s clause-binder half of the `meta` clause has no Lean form either (`Pattern.bind` carries only its collecting flag, no META kind; the C# front end and preflight reject such a binder). Each parent scope contributes its parent, opens and properties. Lean's additional retained output and branches serve owner reconstruction and have no C# scope counterpart | *Guard* (the fixtures); *C# differential* (the corpus agreement) | Agreement beyond the corpora: there is no proof that the two predicates agree on every tree, and no C# tree with a deferred region or a host-built loop builtin node is compared (the encoder refuses a builtin node). What the predicate is FOR is not proved: that a program on which it is `false` never creates or stores a call reference, the statement C#'s gate relies on (E-18, Remaining-bridge cell, 2026-11-18) |
| E-12 | A fixed resolved local-only binding with a retained declaring-owner context keeps its published cache entry: any later cacheable READ, in any consumer context and environment, returns the full counted entry and leaves the state unchanged. Reads only; one fixed chain within one activation; a LOCAL-ONLY binding (`hlocal` on every reuse theorem since the inner-property lifetime rule: an exported key carries its owning invocation instead, E-23, `exported_publication_reused` / `InnerPropertyLifetime.exported_entry_reused_after_production`) | `ActivationPrefix`, `OwnerSearchValid`, `RetainedAt`, `bodyBindingContext`, `bodyActivation`, `propertyOwnerBindingContext`, `zeroArgPropertyCacheKey` | `PropertyOwnerContext.value_block_inherits` (for an unmarked parameterless user block with a parent search returning `some m`, the record has identity `m`, empty parameters and no invocation), `body_context_agrees`, `read_body_activation` (the read laws use the record installed by body entry), `WhileRoundProduction.enter_run`, `activations_kept`, `activations_kept_core`, `owner_context_stable`, `local_publication_reused_after_production`, `entered_body_shares_local_entry`, `dispatched_body_shares_local_entry`, `round_exit_reads_discovery_entry`, `false_continuation_keeps_local_entry`, `structural_read_reuses_lexical_entry`, `fallback_publication_reused_after_production` (`OwnerContextStability.lean`); guards `OwnerContextStabilityGuards.lean` | Preservation: none for production, on every outcome (a run with no completing fuel returns its entry state); the fuel core needs `Completes`, because an incomplete core run forgets its state. Lookup: `OwnerSearchValid` at the earlier state, the nearest activated level has a record; without it the unqualified claim is FALSE (`unqualified_stability_is_false`, synthetic). Discharged with no incoming-chain premise for a recording body entry and a dispatched clause body (the read must hang under that site); a read-owned entry and an unrecorded entry take it from the incoming chain. The cache entry itself is a premise. Dispatched: `WiresDirectly`, so not a module or builtin body. Structural read: `SameKeyFields`, whose owner field is the key's owner component `propertyKeyOwner`: the owner's declaration and its structural scope (the one declaration rule, 2026-12-10). Host fallback (no retained context): equal environment and binding context stay required | Production Lean + Conditional | Whole-program sharing and publication counts for an ordinary block under a collecting-only read are tested by `cache-collecting-*` and `CollectingPropertyOwnerContextTests`. `scopeInContext` selection (`activeDeclaration?` is total since FG-I1, but selection fidelity across its printed fallback remains unproved); that every property read routes through the access; that a miss publishes under the later key (the owner publishes under its entry-state key, E-4; the entry stays a premise here); key injectivity; C# |
| E-20 | ALIAS-CELL-LIFETIME (owner decision 2026-11-15: property lifetime). A runtime-target alias's binding cell is keyed like the zero-argument cache entry of the same row written as a property: (i) the key's binding-context component IS the property key's (`zeroArgPropertyCacheKey … .bindingContext` for the alias's own property); (ii) two uses of the same declaration and kind with matching structural scopes and exposure have ONE key when the relevant owner agrees (the owning invocation for exported cells, the declaring binding context with the reader fallback for local-only cells) — in particular, after a read-owned entry of the owner, the alias wired under the entered head scope and under the owner's unactivated scope (the structural `B.A`, an opened `A`); (iii) an exported alias's key carries the OWNING INVOCATION of its declaring chain and nothing else of the use (the inner-property lifetime rule, E-23; from 2026-11-15 until then it had no binding-context component at all), and its structural scope key reads no activation at any depth: one key per owning invocation in every access context, and one run-scoped key where no actual call entered the chain; (iv) one key is one cell: every use under a recorded key reads that cell and writes nothing; (v) the key is stable under activation-prefix extension of a valid chain; (vi) on a miss a structural carrier with an owning call enters its row with the declaring binding context, no inherited need cell or value and no invocation mark, whether named or inline (Option B, 2026-12-18). A local-only carrier with a declaring activation uses its binding context for the key and for that same row entry without requiring an owning call (Option A, 2026-12-19). Changing the reader's need tier or binding context preserves the entry computation. Other exported cells start an exported calculation with a fresh context, with any forwarding carrier inheriting its declaring binding identity for member reads. Remaining local-only rows keep the using context. The key alone decides reuse; (vii) INLINE CARRIERS (owner decision of 2026-12-17, option (a)): a structural forwarding carrier that is no property of its declaring scope and no module root has no exposure, so its place decides. Where no actual call owns its declaring chain its cell is an exported one: all uses of one written occurrence have ONE key, whose context component is the run's. Where an actual call owns the chain, the key names the chain's declaring binding context, and the reader takes no part. The row of an exported cell, property or carrier, does not depend on the need tier or the binding context its first reader brings. A property-less transparent reference keeps a local-only alias's lifetime. A module root carrier wired at the public prelude has an exported cell. After a successful binding of its non-parameter row, any other reader of that declaration in the resulting state gets the same address and leaves the state unchanged (2026-12-18). (viii) In a public run from `EvalState.empty` every recorded declaration is assigned and all its records agree on kind. A later production request preserves a successful `recordedCarrier?` answer, even on error. Both owner searches are valid on the wired parent at all three public binding sites. A returned non-parameter value view retains its address through intervening production calls. A later reader with the same structural scope and lifetime reads it and its zero-supply invocation demands it without executing the ordinary body. All wirings, contexts and states satisfying the premises | `aliasBindingCellKey`, `aliasBindingCellScopeKey`, `aliasBindingCellScopeOwnerKey` (the property owner when the alias has a property, existing structural wiring otherwise), `aliasCellBindingContext`, `aliasOwnProperty?`, `aliasCellIsExported`, `propertyKeyBindingContext` and `propertyKeyOwner` (shared with `zeroArgPropertyCacheKey`; the declaring owner includes its declaration even when two owners share one property list), `aliasBindingCellRecorded`, `carrierRowContext?`, `enterAliasCellRow`, `EvalCtx.enterExportedCalculation`, `valueViewCell?`, `propertyOwnerBindingContext`, `propertyOwnerInvocation`, `enterPropertyOwnerBody` | `propertyKeyOwner_is_the_property_cache_owner`; `aliasCellBindingContext_is_the_property_key_component`; `aliasBindingCellKey_agree`, `aliasBindingCellKey_read_entry`, `aliasBindingCell_agree`; `aliasBindingCellKey_exported`, `aliasBindingCellKey_exported_same_invocation`, `aliasBindingCellKey_exported_run_scoped`, `aliasBindingCellKey_exported_calls_differ` (two owning invocations that print differently, two keys), `aliasCellBindingContext_exported`, `aliasBindingCellScopeKey_declaration`, `aliasBindingCellScopeKey_withActivation`; `aliasBindingCell_recorded`, `aliasBindingCell_shared`, `aliasBindingCell_canonical`, `aliasBindingCell_canonical_exported`; `aliasBindingCellKey_stable`; (vi) `aliasBindingCell_establishes` over `enterAliasCellRow` (`enterAliasCellRow_runs`, `exported_row_context`), **`call_owned_carrier_row`** using `InnerPropertyLifetime.owner_context_of_invocation`, **`local_carrier_key_and_row`** using `InnerPropertyLifetime.aliasCell_local_only_unchanged`; (vii): `aliasCellIsExported_inline`, **`aliasBindingCellKey_inline_run_scoped`**, `aliasBindingCellKey_inline_call_owned`, `aliasBindingCellKey_inline_call_owned_reader_free`, **`aliasBindingCell_inline_run_shared`**, `exported_row_ignores_reader_tiers`, `aliasCellIsExported_reference`, `aliasCellIsExported_module_root`, `aliasBindingCell_module_root_shared` (`RuntimeAlias.lean`), over `InnerPropertyLifetime.owner_context_of_invocation` and with `EvaluatorInstallation.alias_value_installs`. For (viii), `KindAgrees.record`, `recordedCarrier_of_lookup`, `valueViewCell_reads_only`, `valueView_reads_the_binding_cell` and `valueView_zero_supply` over `recordedCarrier?` and `EvalBody.evalNeedUserSupplyOutput`. The public invariant and its application are in `AliasKind.lean` (`public_prepared_entries`, `public_chase_lookup`, `public_records_agree`, `production_preserves_kind`, `prepared_valueView_reads_the_binding_cell`, `chase_returned_view`, `chase_valueView`, `recorded_of_bounded`, `aliasValue_lookup`, `aliasOrigin_lookup`). `AliasReaders.lean` proves `chase_view_origin`, `reader_key`, `binding_later_reader`, `chase_later_reader` and `ReadsView.call`. See [the proof boundary](#the-kind-read-by-a-value-view-e-20). Re-read of the recorded cell by identity navigation: `rrat_aliasBindingCell` (`NavigationReread.lean`). Guards: `RuntimeAliasGuards.lean` §§ ALIAS-CELL-LIFETIME, INLINE CARRIERS, Call-owned carriers, Carriers under a collecting-only owner and Supplied transparent references (values, `aliasCells` counts, `tick()` counts, receiver executions, the key itself), `CoreTests/AliasForwarding.lean` § 16 (each program beside its property twin), `CoreTests/ModuleUnits.lean` namespace `RuntimeRoot` (module declarations, effects and results), `RuntimeAliasGuards.failedModuleRoot` (retained failure) | THE EXPOSURE IS AN INPUT: `aliasOwnProperty?` reads the `PropDef` the encoder emitted, and no theorem concerns how the front end classifies a row (the exposure judgment of E-18.12 specifies the classification of elaborated source, and its agreement with C# is a finite comparison); an alias with no property of its own in its declaring scope has none to read: an inline carrier's key is that of (vii) and a property-less transparent reference is keyed as local-only. The module theorems take an elaborated structural alias marked `.module` at `preludeAlg.asScopeCtx`. C# establishes canonical URL identity. The theorems assume the wiring and do not establish it for every route. (ii) is stated over its premises — equal scope key, exposure, owning invocation and owner context, with the reader fallback where needed — and discharged for a read-owned entry from `RetainedAt` on the owner's incoming chain (`OwnerContextStability.read_entry_levels_agree`, E-12). (vi) takes a wired structural carrier and either a successful invocation lookup or a local-only cell with a successful declaring binding lookup. It proves the entry equation for that wiring. Search validity alone does not imply a lookup succeeds. `RuntimeAliasGuards.CollectingOwner` covers the exposure judgment, member selection, distinct keys, effects and retained failure on concrete trees. The whole-program observations remain guards. (vii) takes `InlineCarrier` (structural forwarding carrier, no own property, no module root) and, for one key, equal scope keys: that two wirings of one written occurrence have one is executed by guards. (viii) discharges `KindAgrees` for the prepared program's aliases at reached requests. The local law on arbitrary tables still takes it. At each reached chase, bare read and origin probe the deep activation bound supplies both searches at the lookup. For another reader of the returned alias the result also covers a changed wiring when the parents agree after erasing activation indices and `SameLifetime` holds. Intervening production calls have the same prepared domain. Parameter transport bypasses the table. On arbitrary states (iv) for the same wiring needs `OwnerSearchValid` and `InnerPropertyLifetime.InvocationSearchValid` at the first use (an exported alias needs only the second, `aliasBindingCell_canonical_exported`); (v) needs both too — without them the claim is false for the synthetic dangling chain of E-12. The navigation core admits an alias chase only where every activated level of the declaring chain is recorded (`cellKeyAdmits` over the whole-chain `ownerSearchRecorded`, which gives both validities: `ownerSearchRecorded_spec`, `ownerSearchRecorded_invocation`), which `Backed` gives (`cellKeyAdmits_of_backed`) | Production Lean + Conditional | That a reachable production state gives the premises of (ii) on EVERY route (which chain `scopeInContext` selects is guard-pinned, E-12); injectivity of the printers for owner and context in the remainder (distinct inputs to `reprStr` could produce the same remainder, and so one key; E-36); that whole programs evaluate their receivers once per key (guards and E-10's `runtime-alias-cell-*` cases, not a theorem); re-entrancy beyond the cell's own `demandCycle`. C#: `ZeroArgPropertyCacheKey.ForAliasBindingCell` and the identity-partitioned `EvaluationBudget.AliasBindingCells` are compared with this key only by finite comparisons — `RuntimeAliasCellLifetimeTests` (every decided program against its property twin on six routes, ordinary and planned invocation), `RuntimeCallableAliasMechanismTests`, `InlineCarrierCellLifetimeTests` (each program of the decision beside its bare and its named form on the same routes, every order of four uses, the row's independence of its first reader, a failing receiver, the storage, and the host reference beside its braced control in both orders with the published target observed, plus module root reuse on the sync and forced async routes), `ModuleIdentityTests` (canonical URLs, deferred holders and separate receiver and target logs), the five `runtime-alias-cell-*` and `cache-inline-carrier-*` spec cases (C# differential, E-10), `CollectingPropertyOwnerContextTests` and the `cache-collecting-carrier-*` cases and, outside the test suite, the scratch [alias scope identity experiment](experiments/alias-scope-identity/README.md#per-decision-comparison-6-december-2026). On 6 December 2026 (`53606aeb`) the experiment found the same reads sharing each cell in both engines, run by run with every activation held fixed, across the 524 inputs selected by a C# visit or lookup (208 had a C# store lookup), including two `runtime-alias-cell-*` cases in which one alias read under two activation chains shares one cell |
| E-22 | EXPOSURE IS STATIC (owner decision of 2026-12-12, option B with B1 (ii)): exposure decides who may read a member and how long its value lives, and an exported calculation inherits nothing from its reader. (i) Every request of an exported binding, read or invocation, is the publication law run over the ENTRY of its calculation, `EvalCtx.enterExportedCalculation`: a binding boundary that binds nothing over no inherited need tier and mints a binding context of its own, with no values; the call stack and the plan are the reader's. The row of an exported runtime-alias binding cell is supplied in the same entry unless a call owns the carrier (E-20 (vi)). A call-owned carrier has empty tiers with its declaring binding context. Module root carriers and inline carriers no call owns use the fresh entry. (ii) A parameter whose lexical owner is found without an activation is UNAVAILABLE: its lookup is the `unknownName` REFUSAL in the state it started from, and so is every executed operation on the written occurrence — the value read, the callable projection (never absence), the direct transport as a supplied computation (nothing is allocated, whether or not the receiver would demand it), the lookup of its cell, a spread of it and a parameter-row alias's binding cell. An `own` name — one that no level of the head's lexical chain binds — reads the context's tiers, which are empty inside an exported calculation, so there it is `unknownName` too; an available parameter transports its existing cell without allocating or demanding. The OUTCOME of a captured read's lookup is a function of the head's lexical chain and the state: the same refusal, or the same tiers; the context's own need tier, binding context and value environment take no part whenever a level of that chain binds the name. (iii) A local-only member is accessible exactly where every required owner is activated on the site's lexical chain, by owner name and by owner depth; an exported member is accessible everywhere. (iv) A local-only request is the publication law in its own context. (v) TRANSPORT RECORDS (owner decision of 2026-12-06): a plan's callee record and a link's receiver record hold only a SUCCESSFUL transport. A refused parameter callee or receiver goes back to the establishing operation and records nothing, in the state it started from, so a later establishment supplies again and, where the parameter is available, records its ORIGINAL cell. All contexts, states and `rec` | `EvalCtx.enterExportedCalculation`, `EvalCtx.bindParameters`; `CapturedParameter`, `capturedParameter`, `capturedParameterActivation?`, `parameterContext`, `projectParameterWith`, `supplyNeed`, `parameterNeedAddress?`, `hasSuppliedParameterCell`, `spreadCollectorSlice?`, `aliasBindingCell`, `aliasBindingCellRecorded`; `memberAccessible?`; `EvalBody.evalZeroArgPropertyAccessCounted` over `EvalBody.zeroArgPropertyPublication`; `NeedPlan.calleeCell`, `NeedLink.receiverCell` | `captured_own_of_head`, `captured_own_without_owner`, `captured_activation`, `captured_activation_inv`, `captured_unavailable_static`, `unavailable_lookup_refused`, `own_reads_the_context`, `activation_reads_the_record`, `unavailable_context_refused`, **`detached_param_read_refused`**, `static_owner_read_refused`, `unavailable_transport_refused`, `unavailable_projection_refused`, `unavailable_cell_lookup_refused`, `unavailable_cell_test_refused`, `unavailable_spread_refused`, `unavailable_alias_row_refused`, `own_transport_uses_the_context`, `available_transport_is_lazy`, `capturedParameter_ignores_tiers`, **`captured_read_is_lexical`**; `exported_member_accessible`; `local_only_access_is_attached`, `local_only_invocation_is_attached`, **`exported_request_ignores_reader_tiers`** (`DetachedEvaluation.lean`). The entry of (i): `WhileRoundProduction.property_cache_hit_production` with `hitState` (an exported hit mints its entry's binding context and changes nothing else), `exported_publication_reused`, `cacheKey_exported_context_free`; `RuntimeAlias.enterAliasCellRow_runs`, `exported_row_context`, `aliasBindingCell_establishes` (E-20 (vi)). The state-level form of the refusal, which the heap, address and projection laws thread through their supply and lookup lemmas: `NeedControl.Allocation.captured_outcome`, `supply_param_refused`, `parameter_address_refused`; `HeapAddressValidity.captured_run`; `AlgorithmProjectionLaws.activation_read`, `supply_shape`, `supplyCallee_heap_core`, `supplyReceiver_heap_core` (the callee and receiver suppliers fail only as that refusal, in the state they started from); (v): `calleeCell_records_only_success`, `calleeCell_parameter_refused`, `receiverCell_records_only_success`, `receiverCell_parameter_refused`, `receiverCell_parameter_transport` (`TransportRefusal.lean`), with `calleeCell_parameter_transport` (`AlgorithmProjection.lean`); `MemberStability.captured_run` / `captured_refused`, `projectParameterWith_run`. The navigation contract's side of (ii): `paramRowAdmits_of_owned` (`NavigationContract.lean`; § E-18.9). Guards: `CoreTests/PropertyCachePublication.lean` (`pubDynamicReadIsRefused`), `CoreTests/HostScopePropertyCache.lean` § 6, generated `CoreTests/HostParentDifferential.lean` (HP-18 and the host families after it) | None for (i) to (v): each is an equation or a run of the production definitions ((v) at an unrecorded plan whose route is recorded and callable, or an unrecorded link over a written edge: the premises of `calleeCell_establishes` and `receiverCell_establishes`). (v) is sequential: Lean has no concurrency, so the identity of the first published cell under contention and a racing refusal are C# obligations. THE EXPOSURE IS AN INPUT, as in E-20: no theorem says a source program's flags are right; these laws say what a wrong flag does ON THE PATHS THEY NAME — a falsely local-only member is refused outside its owner, and a falsely exported one is an exported calculation whose captured reads are lexical-only (inside its owner's call it reads that call; outside, its captured parameter is `unknownName`). A host-built LOCAL-ONLY property that requires a name no enclosing level declares is outside the host contract (owner decision of 2026-12-13): it reads the reader's binding of that name. WHERE an exported value lives is E-23, not this row. OPEN, reader independence of an exported request (the design's law exported_miss_reader_independent, not stated in Lean): that its RESULT does not depend on its reader. Proved here only for readers that differ in their need tier and value environment, which issue the SAME request (`exported_request_ignores_reader_tiers`); the entry replaces the reader's binding context by definition. Readers that differ in the call stack under the head or in the plan issue different requests; that those agree is a relational statement over every evaluator body (the family of § E-18.9 B2) and is not attempted. No Lean-checked statement of the rule replaces the retired detachment laws (owner decision of 2026-12-08): the executable model ([`WithoutDetachmentModel.lean`](experiments/without-detachment/WithoutDetachmentModel.lean), `Variant.freshContext`), the generated differential and the [receiver-head replay](experiments/receiver-head/README.md) are its evidence | Production Lean + Open | C#: finite. `DetachedExportedEvaluationTests` on the optimized, generic and async routes: the pins of the decision — the owner-establishment witness D2, `(2, 2)` in both row orders (`NestedLocalPropertyOfAReturnedCallable_GivesOneValue_InBothRowOrders`), the Option K case and its two probes (`OptionKCase_AndItsTwoProbes_GiveTheSameValue`), `RunScopedReader` with `F.P` forced exported (`RunScopedReader_ForcedExported_IsUnknownName_InBothRowOrders`), an exported host property that reads a name no level binds (`ExportedHostProperty_ReadingANameNoLevelBinds_IsRefused_InBothRowOrders`) and one host tree with a false `Exported` flag (`HostTreeWithAFalseExportedFlag_HasItsValueInside_AndIsRefusedOutside`), each also on the public engine (`TheNewPins_HoldOnThePublicEngine`); the mutation guard of the rule (`ExportedCalculation_InheritsNothingFromItsReader_MutationGuard`: it fails if an exported calculation inherits a need cell, a value or the binding context from its reader); mis-exposed trees (the value read, the invoked and the transported parameter with their controls, positions and publication counts, the other parameter operations); neutrality pins with exact values. `DetachedPlannedLoopModeTests` (fully and partially planned rounds), `HostParentDifferentialTests` HP-18 and the host families after it against Lean, the [exposure-shape spec family](../../conformance/features/exposure-shapes.json) and its deferred-branch companion (`ExposureShapeDeferredRouteTests`, C#-only: Lean has no deferred-region model). C# enters an exported calculation through `Evaluator.EnterExportedCalculation`, which gives it a fresh need binding context (`MintNeedBindingContext([], [], [])`) and an empty value environment over it. C# mints on a miss only and Lean's entry on every request, so the two binding-context counters differ; no outcome, publication count or charge does on the compared programs. (v): C# `InvocationPlan.CalleeCell` / `PublishCalleeCell` and `LinkSuspension.Receiver` / `PublishReceiver` publish only a successful transport, compare-and-set, first writer wins, and return a refused one to its own caller unpublished (until 2026-12-06 C# published the refusal, so a later establishment on the same plan or link replayed it). `SuccessfulTransportPublicationTests` checks the values of T1 (parameter callee), T2 (planned `y.Algorithm(5)`), T3 (supplied link) and the forced-exported T1-U. All now obtain the parameter through its lexical activation. `ParameterTransport_RetriesAfterRefusal_AndRetainsTheOriginalCell` uses a synthetic tier to check both lookup paths on the same plan or link. Each refuses twice without publishing, then retains the original successful cell. The slot tests check sequential and racing publications with synthetic candidates. This is finite test evidence only |
| E-23 | INNER-PROPERTY LIFETIME (owner decision of the EXPORTED-DETACHED follow-up, November 2026): storage of a property-style binding — a zero-argument entry and a runtime-alias binding cell alike — follows the resolved declaring binding and its OWNING INVOCATION; exposure governs accessibility and which context component a key carries. (i) A body entry made under the invocation mark always records ONE activation, marked as owning an invocation and holding the entry's binding context, whatever the body declares; the push consumes the mark; an unmarked entry records exactly as before and never an owning activation; a property-style read's entry is unmarked in every context. (ii) The owning invocation of a declaring chain is the binding context of its nearest owning level; a read-activated and an unactivated level are skipped; a chain with no activated level has none, in every state (the run-scoped binding). On a chain whose search stays inside the activation array it is stable under every activation-prefix extension, hence after every production operation. A call's own entry and a selected clause's family level own the chain below them with no premise on the incoming chain. (iii) An exported key carries exactly the owning invocation and no value environment; it ignores the reader's context, environment and declaring binding context; two different owning invocations give two different keys, and a call's key is never the run-scoped one; a local-only key ignores the owning invocation. (iv) THE PRODUCTION THEOREM: an entry held for a chain's owning invocation is what every later cacheable READ through that chain returns, after any production operation, in any consumer context, without evaluating; the read mints only its entry's binding context (`WhileRoundProduction.hitState`). (v) An exported alias's binding cell has the same component: one key per owning invocation, one run-scoped key where no call owns the chain. A module root carrier's cell has the run-scoped key at the prelude (E-20). An inline carrier's cell has the run-scoped key where no call owns the chain, and a chain a call owns always has a declaring binding context for its key (E-20 (vii)). All contexts, states and `rec` | `EvalCtx.enteringInvocation`, `EvalCtx.push`, `ParameterActivation.ownsInvocation`, `recordParameterActivation`, `bodyBindingContext` (E-12), `enterAlgorithmBody`, `enterPropertyOwnerBody`, `wireSelectedBranchBody`; `ScopeCtx.owningInvocation` (structurally recursive, so that the key component is an equation of the kernel), `propertyOwnerInvocation`; `propertyKeyBindingContext`, `zeroArgPropertyCacheKey`, `aliasCellBindingContext`, `aliasBindingCellKey`; the three call sites `EvalBody.evalNeedUserSupplyOutput`, the user arm of `EvalBody.runNeedStepWith`, `wireSelectedBranchBody` | `push_consumes_the_mark`, `entered_ctx_is_unmarked`, **`invoked_entry_records`**, `unmarked_entry_never_invokes`, `unmarked_entry_records_as_before`, `read_entry_is_unmarked`; `ownerInvocation_root`, `ownerInvocation_level`, `ownerInvocation_invoked`, `ownerInvocation_read_level`, `ownerInvocation_unactivated`, `ownerInvocation_static`, `InvocationSearchValid.mono`, **`ownerInvocation_stable`**, `static_chain_valid`, `invoked_entry_owns_its_scope`, `read_entry_invocations_agree`, `family_activation_owns_its_scope`; `exported_key_bindingContext`, `exported_key_has_no_valEnv`, `exported_key_ignores_the_reader`, **`exported_keys_of_distinct_invocations_differ`**, `call_key_is_not_the_run_scoped_key`, `local_only_key_unchanged`, **`exported_entry_reused_after_production`**, `other_invocation_reads_another_key`; `aliasCell_exported_follows_the_owning_invocation`, `aliasCell_local_only_unchanged`, `owner_context_of_invocation` (`InnerPropertyLifetime.lean`). The installation of the mark: `EvaluatorInstallation.user_supply_binds`, `user_step_binds`; `WhileRoundProduction.runNeedWhileRound_user`, `enter_run`, `entryRecords`; `FiniteLoopCorrespondence.userActivation`; `FamilyDispatch.activation_run`; the read entry `PropertyOwnerContext.enterPropertyOwnerBody_run`. Alias cells: `RuntimeAlias.aliasBindingCellKey_exported`, `aliasBindingCellKey_exported_same_invocation`, `aliasBindingCellKey_exported_run_scoped` (E-20). Guards: `RuntimeAliasGuards.lean` § ALIAS-CELL-LIFETIME (cells and receiver executions per call, the key over owning and read-activated records), `CoreTests/AliasForwarding.lean` § 16, `CoreTests/PropertyCacheConsumers.lean` (`d2Exported`), the generated `inner-property-lifetime-*` and `runtime-alias-cell-*` cases of `LanguageSpecCases.lean` and HP-18k of `CoreTests/HostParentDifferential.lean` | (i), (iii) and (v): none — each is an equation or a run of the production definitions. (ii) stability and (iv): `InvocationSearchValid` at the earlier state (every activated level the search visits names a record; a synthetic dangling level is excluded exactly as in E-12), discharged with no incoming-chain premise for a call's own entry level and a selected clause's family level, and by `Backed` for the navigation core (`ownerSearchRecorded_invocation`); NOT derived for a level a read activates on top of a valid chain. The cache entry of (iv) is a premise: that a miss publishes under the key a later read uses is E-4's entry-state statement. THE EXPOSURE IS AN INPUT, as in E-20 and E-22 | Production Lean + Conditional | That every reachable production read resolves the chain the rule intends (`scopeInContext`'s selection fidelity, E-12); the whole-run statement that two reads of one binding in one invocation observe ONE evaluation (the publication law of E-4 applied to this key; executable evidence only: the guards and spec cases above); key injectivity beyond the binding-context component. C#: finite. `Evaluator.DeclaringInvocationIdentity` over `ParameterActivation.OwnsInvocation`, `EnterAlgorithmBody(invoked: true)` at the user-call, selected-clause, loop-row and planned-round sites, `ZeroArgPropertyCacheKey.EnvironmentIdentity`; planned loop temps are per-iteration memos. `InnerPropertyLifetimeTests` (the four acceptance witnesses and their controls on the optimized, generic and async routes, storage partitions), `RuntimeAliasCellLifetimeTests`, `LoopPlannedChokepointParityTests`, `ZeroArgPropertyCacheScopeTests`, the four `inner-property-lifetime-*` spec cases against Lean (E-10) |
| E-24 | COMPLETE ORDINARY DATA (Option E). (i) Every result is recursively complete, with call references and views opaque. (ii) Spread opens an already complete value, one layer per star. (iii) Address bounds cover view targets and their entire slices. Heap extension preserves the old suspensions. (iv) Lists and captures form slots in order. Ordinary output finishes each row before the next, retaining the count. (v) A ready payload answers directly. A view target instead demands one original cell or completes its whole slice. (vi) One round of repeat needs no restriction excluding a position handle. (vii) A recursive mapper may never finish even its first item. (viii) A filter keeps exactly true verdicts in order and fails on a non-Boolean predicate result. (ix) The ordered prefix saturates at both ends. (x) Successive map and filter calls thread the exact state. A failed or incomplete item has no successor. | `Result`, `NeedSuspension.viewTarget`, `viewTargetValues`, `NeedDemand.suspendedValue`, `takePrefix`, `evalListLiteralCounted`, `evalExplicitSequenceValueRowSlots`, `evalOutputRowsPreparedCore`, `evalRunValue`, `evalMapCounted`, `evalFilterCounted` | (i) `complete_data` in `KatLangArityLaws.lean`. (ii) E-41, `repeated_spread_expression` and `repeated_spread_formation`. (iii) E-5, `viewTargetValues_valid` and `HeapExtension.lean` (`appends_heapExt`, `production`, a consequence of E-2). (iv) `literal_uses_ordered_rows`, `CollectionOrder.lean` (`slot_order`, `output_order`) and E-6. (v) `suspendedValue_ready`, `ArgumentViewUnpacking.lean` (`accepted_view_only_allocates`, `wrong_count_is_rejected_first`, `targets_around_the_collector`, `one_value_per_target`, `target_value_is_its_position`, `collected_list_reads_exact_slice`, `target_is_value_only`). (vi) E-15, `repeat_one_round`, `count_one_builtin_ok`. (vii) `RecursiveMapWholeRead.lean` (`wholeRead_incomplete`, `fuelValue_F1_incomplete` and `wholeRead_production_incomplete`). (viii–x) `CollectionOrder.lean` (`map_order`, `map_length`, `filter_order`, `stable_subsequence` and `take_saturated`). | Completeness does not imply canonicality (E-25), exportability, validity of opaque addresses (E-5) or termination. Slot, row and callback traces concern actual bodies with the given recursive answer. They specify first failure and incompletion including state. A finite approximation resets the state of an incomplete call. Length and subsequence require successful formation. E-1 transfers completed results. The view laws assume an accepted view supply or the specified failed supply or count, as appropriate. A view projection stores addresses and has no separate CALLABLE, META or retained-collector interpretation. Successful memo reuse and ownership remain subject to E-2, E-5 and the callback and invocation laws. The all-fuel witness is the identified program `F(x) = [x].map(F)`, `F(1)`. | Lean. C# has executable evidence. | No pending-position or verdict history exists in the live model. In particular there is no shared filter quota. Storage, work limits, cancellation, random draws, host admission and optimization parity are C# obligations. No universal termination or C# refinement theorem. |
| E-25 | CANONICAL VALUES (VAL-03, Q-50). Public successes have no singleton sequence at any depth. Lists keep their boundaries. Caller-injected values and opaque references have the separate contracts below. Completion of ordinary positions follows independently from E-24. | `Result.normalize`, `combineOutputSlots`, `evalRunValue`, `CInv`, `SuspC`, `CallPreC` and `CallPostC` | `CanonicalValues.lean` and its helper, tactic and body modules establish normalization and the simultaneous evaluator contract. `CanonicalValuesProduction.lean` gives `evalCounted_canonical`, `evalRunValue_canonical`, `demandNeed_canonical`, `runResultWithState_canonical`, `runResult_canonical` and `demand_after_run_orphanFree`. `canon_viewTargetValues` concerns address suspensions. The binding, row and callback lemmas check stored payloads. | None at the public entry: its entry state is `EvalState.empty` (`cinv_empty`) and its entry environment is empty. For an operation: `CInv` of its entry state and canonicity of its own value inputs. Reachability discharges the state premise. Each evaluator body establishes the input premise for its recursive calls. Arbitrarily injected arguments still require it (iv). A fuel run is premised on completion at that fuel. Lean can construct `Result.sequenceValue [v]` as the input to normalization. The invariant constrains stored and observed values. | Production Lean; Guard for the 14 executed public runs of `CanonicalValuesGuards.lean`, each with a final state passing `cinvOk` | The structural invariant does not assert that a reference can be exported or that an arbitrary injected cell has a valid address. C# capture and host return normalization are tested. E-5 deals separately with addresses. |
| E-40 | OPERANDS OF THE TRUTH VIEW (BOOL-02, Q-54 resolved by proof 2026-12-17). For every Lean `Expr` and all `RootRowInputs` from `EvalState.empty`, the public wrapper refuses before evaluation or issues one root request. At every fuel, for every entry `e` of its ordinary `EvaluatorDialogue.history`, each raw operand `v` in `checked (evalFuel (e.fuel - 1)) e.call e.state` satisfies `v.normalize = v` and, for every `b`, `Result.asBool? v = some b → v = Result.bool b`. This includes rejected operands and checks before later failures. Skipped checks contribute nothing. A completed root, including an ordinary failure, has a history with its exact answer at a fuel that reproduces the outcome and state of `runResultM`. Operand safety itself requires no completion. It holds for the same entries over any fuel and over `evalUnbounded`, and for production requests with canonical inputs from any E-25 `Reachable` state | `runResultM`, `evalStep` and the five direct readers of `Result.asBool?` reachable from that step. They are `WhileRound.flag`, `requireBooleanOperand`, `EvalBody.evalUnaryCounted`, the loop of `EvalBody.evalFilterCounted` and the `if` arm of `EvalBody.applyBuiltinCounted` | `public_operands_canonical` uses `public_root`, `history_canonical`, `BreakpointReplay.ordinary_history_answer`, `production_completes_iff` and `PublicRunBridge.runResultM_is_production`. `Supplied` means that stopping at `v` stops the body in any state the breakpoint chooses. `mem_checked_iff_supplied` proves this is exactly membership in the body's ordered list of checks. See `checked_run`, `run_of_agrees`, `supplied_canonical` and `reachable_operands_canonical` in [BooleanOperandsProduction.lean](../../lean/KatLangArityLaws/BooleanOperandsProduction.lean). `abstractTruthView` computes a step parameterized by the truth view from the live definitions. `evalStep_live` identifies it with `evalStep` at the production reading. `evalStep_at` proves E-25's contract for any reading constrained on canonical operands alone ([BooleanOperands.lean](../../lean/KatLangArityLaws/BooleanOperands.lean)). [BooleanOperandsRoutes.lean](../../lean/KatLangArityLaws/BooleanOperandsRoutes.lean) identifies the operands in `not_operand`, `and_operand`, `or_operand`, `xor_operand`, `if_operand`, `filter_step_operand`, `filter_operand`, `while_operand` and `while_builtin_operand`. [BooleanOperandsGuards.lean](../../lean/KatLangArityLaws/BooleanOperandsGuards.lean) pins the inventory and the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with controls for injected wrappers, rejection, skipping, later failure and an outcome-preserving wrapper | No public premise. The state and environment start empty. E-25's contract establishes `CInv` and `CallPreC` at every request. `injected_environment_supplies_the_wrapper` shows why canonical inputs matter. Every source tree Lean models is included regardless of provenance. The helper retains `asBool_singleton_sequence` for directly constructed values | Production Lean. Elaboration guards check the direct readers reachable from `evalStep` and the absence of other readers reachable from `runResultM` outside that step | C# and the translation of source text to a Lean tree remain outside the proof |
| E-26 | At the same fuel the breakpoint replay visits the ordinary evaluator's recursive entries in order through its first matching call, retaining its entry state and fuel. With no match the outcome and final state agree. A matched entry produces the canonical incomplete outcome. | `EvaluatorDialogue.lean` constructs the ordered requests of each `evalStep` body. `BreakpointReplay.lean` defines `openBreakAt` and the public observation `openRunStops`. The generated `CoreTests/HostParentDifferential.lean` imports it. | `evalStep_sequential`, `body_run`, `history_prefix`, `history_answer`, `ordinary_history_answer`, `openBreakAt_ordered_prefix`, `openRunStops_firstStop`. Standard axioms only, checked by `#print axioms`. `openBreakAt_approx` and `avoidingDerives_iff` give the outcome and derivation forms. The same witness gives monotonicity: interpreting a dialogue is monotone in its recursive oracle (`Dialogue.run_approx`: for every pair of oracles ordered by `EvalM.Approx`, the lower run is THE incomplete outcome or the upper run exactly, exit state included), so every sequential computation is monotone (`Sequential.monotone`), and `evalStep_monotone` (`EvaluatorCore.lean`) is derived from `evalStep_sequential`, with no separate enumeration of the bodies. The same witness gives finite use. Interpretation follows an eventually agreeing family of oracles (`Dialogue.run_eventually`): if, on every request one oracle completes, the family gives exactly that answer from some index on, then every run that completes over that oracle is the family's run from some index on, exit state included. An ordinary error is a completed answer. Every sequential computation inherits this (`Sequential.eventually`), and E-1 instantiates it with the fuel iterates and production. | Every stop predicate and fuel. The public bit uses a zero-input root accepted by `openRunRoot?` whose ordinary run completes at the comparison fuel. Its admission is the lifted pure check of E-6, so the observed root call is entered from the run's entry state (`openNameRun_runState`; `ordinaryEntries`, `openRunStops_spec`), and `runResultM_eq_openNameRun` identifies that run with `runResultM` when the incoming expression holds no activated host level. `openRunRoot?` enforces the incoming check before identification; both pin their axioms. | Production Lean. The host-parent differential (`HostParentDifferentialTests` with the generated `CoreTests/HostParentDifferential.lean`) compares finite C# and Lean observations through `openRunStops`. | The position of a state change or call entry relative to its consuming lookup is site-specific. See `differential-observations.md`, “The replay's prefix property.” |
| E-38 | Accessor monotonicity is a public proof interface of `KatLang`. For a monotone family `recOf : γ → EvalRec` over a partial order and fixed arguments, `fun ρ => (recOf ρ).<f> args` is monotone for the call accessor of each `EvalCall` constructor and for each of the 22 derived answers. | `EvalRec.<f>` (`lean/KatLang.lean` § Monotonicity of the accessors) | The 102 public theorems `EvalRec.<f>_mono` each carry `@[partial_fixpoint_monotone]`. For each accessor, `EvalRecAccessorMonotonicityGuards.lean` imports only `KatLang`, proves the goal by tactic lookup and `assumption`, and checks the named theorem at the same type (`<f>_rule`). A failed tactic proof identifies its accessor. `EvalRecAccessorMonotonicityCoverage.lean` reads the accessors from the declarations of `KatLang`, not from the rules or the guard list, and the `KatLangArityLaws` build fails there, naming each accessor, when one lacks its theorem with the expected statement, its registration, or either guard entry. | The guard list is written by hand so that the guard module imports `KatLang` alone. The coverage check imports `Lean` and the guard module. An accessor is a definition `EvalRec.<f>` whose first parameter is the answer and whose result is an `EvalM` computation, so the record builders `planRoute` and `bindingChannels` are not accessors. Statements match up to definitional equality, with the same binder kinds. Each new accessor needs a registered theorem and both guard entries. | Production Lean; Guard | For the callback records, `EvaluatorCore.lean` proves `planRoute_mono` for the route and `bindingCaps_mono` for `bindingChannels.capabilities`. |
| E-39 | A MEMBER ITS RECEIVER DECLARES TWICE. A dot edge and an `open` target read their receiver through its structure and never enter it, so a host-built tree could reach a member selection whose receiver declares the member twice, which the parser refuses in every source. Admission refuses such a program before any selection, read or not, with `duplicateProperty` for the first repeated name of the first such level (owner decision 2026-12-10, option A-1; E-6), so no member selection judges or chooses between two declarations of a name | `duplicateNameViolation?`, `checkProgramAdmission` (E-6); the selections `selectDotEdge`, `aliasStepNavigateWith`, `classifyPlanRouteWith`, `EvalBody.projectNeedStructuralMember`, `EvalBody.resolveDotReceiver?`, `EvalBody.evalDotCallCounted`, `openNavigateWith`, `resolveAlgForOpen` | The admission's theorems are E-6's. Guards on host-built programs, each run by `runResult` and by the production fuel evaluator behind the same admission. `DotMemberDuplicateRefusalGuards.lean`: the uses of a duplicated member (a value read, an operand, a member call, a callee, a receiver navigated on, an alias receiver, a parameter receiver, members spelled `string` and `Algorithm`, two declarations that would each fail, and a lexical extension `D(r)` beside the receiver) and the alias target `A = Mid.D`, each refused at admission in both declaration orders, while each declaration alone gives its own outcome and the two outcomes differ; controls that select a unique member, of which those that also hold a duplicate are refused. `OpenStepDuplicateRefusalGuards.lean`: `open` targets over a duplicated member (written dotted steps, crossed reference steps, a target beside a sibling target or under a farther level that provides the name, and two declarations whose members would each fail), each refused at admission in both orders with the same contrast; the written resolution and a reference path's walk run directly over one declaration of each kind, which show the order of a step's checks: the builtin refusal, the visibility check, the access check | None | Guard | C# makes the same selections with no duplicate verdict: its admission refuses a program in which any level declares a name twice (`DuplicatePropertyNames`, E-6), and `SelectDotEdge`, the member arm of `ResolveDotReceiver`, `NavigatePath`, `NavigateRoute`, `ResolveOpenPropAccess` and the member step of `OpenStructure` select the one declaration (C# tests `DuplicateNameAdmissionTests` on every public entry, synchronous and asynchronous, and `PerSiteInvocationPlanRetentionTests` for a duplicated head, refused before any plan is built). Cross-language agreement has the finite evidence of the host-parent families HP-40 and HP-43 (E-10) |
| E-8 | Binder order, repeated names, correspondence | `bindNeedPatterns`, `NeedBinder` | `BinderTrace.lean`, `FamilyDispatch.lean`, `BinderCorrespondence.lean`: production runs. R4, `RepeatedNameLaws.lean`, `NestedRepeatedNames.lean`: under completed/Ready and identity-domain premises, with a production stability instance for the binder channels on such cells. Since Option C (owner decision of 2026-12-16) the group criterion is HOMOGENEOUS: the agreement fold succeeds exactly when every contribution carries one callable identity or every contribution is value-only with an equal counted VALUE (`gfold_ok_iff_compatible`, under `CallableTransOn`); with no identity premise a successful group is homogeneous, a callable identity beside a value-only contribution is refused in either order, a group holding a value-only contribution is a value group, the representative is the FIRST contribution, and two contributions of one identity agree whatever their VALUEs are (`gfold_ok_homogeneous`, `gfold_mixture_is_refused`, `gfold_ok_value_group`, `gfold_rep_first`, `gfold_same_identity_ignores_value`); permutation keeps satisfiability and the representative's identity under `CallableTransOn` (`gfold_satisfiable_perm`, `gfold_perm_preserves_identity`), the VALUE of a value group with no identity premise (`gfold_perm_preserves_value_of_value_group`) and the VALUE of a callable group only under `Coherent` (`gfold_perm_preserves_value_of_coherent`); nested heads: `head_binding_is_gfold`, `head_group_homogeneous`, `head_representative`; what an occurrence demands: `repeated_occurrence_projects_its_cell_first`, `callable_occurrence_demands_nothing`, `value_occurrence_of_a_callable_group_demands_nothing`, `value_occurrence_demands_its_own_value` (`BinderTrace.lean`). R6, `SupplyCorrespondence.lean`: over two READY supplies, for any channel record under its two channel premises; at the production channels with NO channel premise (2026-11-16): `production_recursive_edge_sim`, `production_callable_sim`, `production_capabilities_correspond`, `binding_capabilities_correspond`, `production_ready_supplies_bind_correspondingly`, `public_ready_supplies_bind_correspondingly`, `production_ready_supplies_select_correspondingly` (`SupplyCorrespondenceProduction.lean`) | The R4/R6 premises are NOT discharged for suspended cells; a suspended argument and its Ready value are not equivalent, by design (CALLABLE and META differ). R6's two CHANNEL premises — the recursive collector edge (`hrec`) and the CALLABLE channel (`hcal`) correspond on corresponding Ready and collector cells — are DISCHARGED for the production channels, the public `⟨demandNeed, projectNeedCallable⟩` and the evaluator's own `bindingChannels`: the projection answers such a cell from its memo and suspension alone (`production_projection_run`), and the recursive edge is a simulation at every fuel under the production exhaustion convention (`fuelDemand_sim`, `production_demand_eventually`). The general theorems keep both premises, because they quantify over every channel record; the clause-family route keeps its activated-body premise (`hact`). The identity-domain premise is E-8a. A callable group compares no VALUE: that its contributions hold equal counted VALUEs is the explicit `Coherent` premise of `gfold_perm_preserves_value_of_coherent`, which NEED-04 never checks | Production Lean + Conditional | Suspended-cell correspondence under VALUE agreement: stays a stated premise. Whole callback and ordinary invocations from one heap are E-42 |
| E-8a | FG-I1: `sameRepeatedCallableIdentity` is transitive, with no printer premise, on callables that follow one `PresenceTable`: per declaration, whether it is wired under an anonymous level. Any parents, activations, depths and identified/anonymous combinations that respect the table; one declaration under both presences is outside | `sameRepeatedCallableIdentity`, `sameDeclaringScope`, `activeDeclaration?`, `ScopeCtx.declaration`, `identifyProperty*`, `wireToCaller`, `withParent`, `identifyRuntimeAlgorithm`, `NeedProjection.step` | `CallableIdentityDomain.lean`: `WalkAligned`, `SuccessAligned`, `same_identity_trans_of_walk_aligned`. `CallableIdentityProvenance.lean`: `same_identity_trans_of_follows`, `callable_trans_on_of_follows`, `production_head_walk_follows`, `model_follows_of_heap`, `publication_heap_follows`, per-producer `follows_*`, `entry_follows`, `identifyPropertyScope_slots`, `identification_keeps_anonymous_parent`. `CallableIdentityProvenanceGuards.lean`: real runs, `example_head_callable_trans_on`, `kernel_fork`, `concrete_use_site_is_a_printer_fact`. `CallableIdentityClosure.lean`: `sameScopeVia_printed`, `fork_comparisons`, `use_site_is_a_printer_fact`, `success_aligned_fork_iff`, `some_fallback_is_intransitive`, and for the UNADOPTED candidate comparator `candidate_identity_trans`, `candidate_scope_presence`, `candidate_eq_production_iff`. C#: `RepeatedNameAdversarialReviewTests`, HP-14s, HP-14t | `ModelFollows` / `HeapFollows` is a PREMISE at the use site: there is no whole-run theorem that every CALLABLE of a run follows one table. `SitePresence` is a premise of contextual wiring; `sitePresence_of_separating` derives it conditionally from `ReprSeparatesPresence`. Host tokens are encoder inputs. `sameDeclaringScope` compares two identified levels by their declaration identity (`RepeatedNameLaws.same_declaring_scope_equation`), and `WalkAligned` follows that decision path (`CallableIdentityDomain.lean`; `sameScopeVia` in `CallableIdentityClosure.lean` mirrors it). The presence table is keyed by the declaration. `ProdRel`, `Fits`, `RepeatedPlainList` stay separate | Conditional + Guard + C# differential | NOT closed. Admitted shared host input publishes identities outside any single presence table. On a list CONTAINING a fork, transitivity implies the two printed mixed equalities do not both hold (`use_site_is_a_printer_fact`); the accept-all fallback is intransitive under its stated outer-pair premise. This does not prove every group-local invariant impossible or full `ReprSeparatesPresence` necessary. The current proofs supply no printer separation theorem across the opaque partial layout loop. Guards distinguish an equal-depth mixed comparison (HP-14t, stops after two projections), a separate three-identity heap (`allThree`), and a constructed kernel fork; no reachable nontransitive triple is known. HP-14s is refused independently by unequal activation depths. Comparator equality for the unadopted candidate is equivalent to `ReprSeparatesPresence`; observational equivalence is not proved as an iff. Owner alternatives and evidence limits: `docs/design/fg-i1-owner-decision-brief-2026-11.md` |
| E-9 | THE ARITY ALGEBRA AND THE PRODUCTION BINDER (Q-66 item 1, FORMAL-07). (i) ALLOCATION. For every algebra head and supply, `bindPats` is the production allocation read at algebra values, defined exactly when the head has at most one collector and the cardinality gate accepts. (ii) ENVIRONMENT. Take an ORDINARY head: pairwise distinct names, at most one of them collecting, the empty head included. For any list of addresses, every channel record, both binder modes and every entry state, the binder succeeds exactly for an accepted count. It returns one entry per name, in written order. A fixed name keeps its supplied cell: the names before the collector take the first cells and those after it the last ones. The collector gets one fresh cell over the exact slice between, empty if nothing is between. No cell is demanded or projected, and no other cell or state field changes. (iii) RESULT. `bindArgs ps xs = some env` if and only if production forms one Ready cell per value, binds, and reading the returned addresses in order through the production demand gives the names and values of `env`, with exact list boundaries and emitted counts. Reads by name may come in any order and repeat. Reading only completes cells that the read value reaches. After all names are read every supplied cell is completed, and a second reading leaves the state as it is. For an already formed supply satisfying `Holds`, `binding_related` gives the forward direction with shared or already read cells. `readAll_related` proves completion of every bound cell and reuse. (iv) REJECTION. `bindArgs ps xs = none` if and only if the binder fails with the arity mismatch of the number of fixed names against the supplied count, in the entry state. The individual binder in clause mode returns a non-match. After duplicate checking, the family dispatcher rejects a count accepted by no branch before attempting any clause (`FamilyDispatch.select_count_before_attempts`, E-8). Family heads exclude direct collectors. (v) CALLS. The supplied user call of such a head fails that way whatever its body is, and otherwise goes on from the binder's environment and state, so a later failure is no binding failure. A user callback, which forms its own Ready supply, is an instance | `CoreArityAlgebra.bindPats`, `CoreArityAlgebra.bindArgs`; `needLevelSources`, `bindNeedPatterns` at `bindingChannels`, `bindUserHead`, `demandNeedRecursive`, `demandNeed`, `evalNeedUserSupply`, `evalUserCallbackCallCounted`, the `param` arm of `evalCounted` | (i) `algebra_binder_is_the_production_allocation` (`KatLangArityLaws.lean`). The rest is in the namespace `KatLang.BindingResults`. VALUES AND READS, `BindingValues.lean`: `result_injective`, `normalize_result`, `canon_result_iff`, `valueCount_result`, `items_result`, `result_collect`, `result_capture`; the invariant `Denotes`, `demand_denotes`, `public_demand_denotes`, `demand_again`, `ready_denotes`. BINDING, `BindingResults.lean`: (ii) `fixed_head_binds`, `collecting_head_binds`, `split_positions`, `production_environment`, `Binds.names`, `Binds.keeps`, `Binds.other_fields`, `Binds.fresh`; (iii) `binding_related`, `Related.lookup`, `readAll_related`, `readNames_related`, `ready_holds`, `binding_result`, `binding_result_states`; (iv) `binding_rejection`, `clause_rejection`, `rejected_counts`, `minimum_is_fixedCount`; (v) `legal_signature_is_valid`, `signature_head`, `head_not_unpacked`, `user_head_is_the_binder`, `user_call_rejects`, `user_call_continues`, `callee_context`, `parameter_read`, `callback_rejects`, `callback_continues`. Instances with every premise discharged, runs and counterexamples: `BindingResultsGuards.lean` | (ii) Addresses may repeat. The equation needs no validity premise. Freshness relative to the supply assumes each supplied address is below the entry heap size. (iii) Every algebra value: integers, sequences and lists, at any depth. Canonical algebra values are exactly those whose image is canonical (`canon_result_iff`), and the values of a run are canonical (E-25), so the image of another one occurs only in a hand-made state. The supply form requires equal lengths and `Denotes` at each input position (`Holds`). Each cell is Ready with its ordinary count (zero for `()`, one otherwise) or collects a slice of earlier such cells recursively. It is suspended or already completed with that same counted value. `ready_holds` discharges this for `readyNeed` from any state. (iv) The address and value lists have equal length. The unchanged state is the binder's entry state, after supply formation. A rejected user callback retains its unread Ready cells. (v) The callee's parameter patterns are the head's. An INCOMPLETE rest of a call is compared by outcome, since the call then keeps its own entry state. `parameter_read` assumes that the read uses the context's own binding of the name | Production Lean | FALSE for a repeated name, with a proof: the algebra binds both occurrences, and production refuses every two different values (`repeated_name_counterexample`) and keeps one entry, the first cell, for equal ones (`repeated_name_representative`). These are represented values supplied Ready. The mixed callable and plain value guards check both orders even when an explicit call returns that value (NEED-04, E-8). With two collectors the algebra binds nothing, while the runtime gate can accept and misallocate (`two_collectors_misallocate`); admission refuses such a signature (`two_collectors_unbound`, `two_collectors_inadmissible`). The algebra has nothing for structural and literal patterns, `meta` parameters, callable identity, arguments that fail, have effects or are not yet computed, argument views, strings, Booleans and call references. E-8 covers inspection and repeated-name constraints, E-8a qualifies callable identity, E-19 covers evaluator installation and E-24 covers lazy collections. None gives a correspondence with the algebra for those cases. `bindDeconstruct` is cross-checked only. C#: finite (the native arity differential, the conformance corpus) |
| E-11 | A transparent reference to a retained collector cell, written as a name or a member path, is that cell's known slice (A-2), also through a parameter that received the reference as one ordinary argument | `EvalBody.transparentCollectorSlice?`, `EvalBody.writtenCollectorSlice?`, `EvalBody.retainedCellSlice?`, `EvalBody.transparentRetainedCell?`, `EvalBody.staticReferenceTerminal`, `staticPathSelectWith`, `AliasTerminal.transparentParameterRow?` | `transparent_slice_transports`, `transparent_slice_is_the_binding_cell`, `spread_slice_is_the_written_slice`, `parameter_spread_reads_its_cell`, `reference_chain_retains_the_collector`, `no_row_*`, `no_slice_without_a_static_reference`, `alias_step_is_the_path_selection`, `member_step_selects_the_declaration` (`WholeAlgorithmTransport.lean`); soundness and discipline through the ordinary per-body lemmas | Every `rec`: transport from a found slice; rows decided by classification alone; a member step selects the declaration under the stated premises; for a `RetainedChain` of stated hops, the rule reads exactly the collector's slice with the state unchanged, given fuel for the hops. The found slice's lookup is the production lookup, and that an ordinary program forms such a chain is finite evidence, not re-proved here | Production Lean | C# `WrittenCollectorSlice` / `RetainedCellSlice` agreement: finite (E-10; `CollectorReferenceArgumentTransportTests`, section 10 of `CoreTests/CollectingCallableForwarding.lean`, spec `collector-reference-argument-*`); no universal C# refinement |
| E-11a | Selective collector reads (NEED-07, November 2026): over an already identified retained slice, `count` reads its length, `first`/`last` demand one cell, `take` demands its validated prefix, and selection demands only selected cells after validating each selector; a collector or Ready cell classifies with nothing written, and a receiver that is no parameter or static reference retains nothing | `EvalBody.retainedCellSlice?`, `EvalBody.writtenCollectorSlice?`, `retainedCollectorBuiltin`, `selectViewWith` over `retainedSourced`, `takePrefix` | `collector_cell_retains_its_slice`, `ready_cell_retains_nothing`, `calculated_receiver_retains_nothing`, `retained_count*`, `retained_first_*`, `retained_last_demands_only_last`, `retained_take_*`, `retained_selection_*`, `retained_invalid_selector_demands_nothing`, `takePrefix_map`, `eager_take_is_the_prefix` (`SelectiveCollector.lean`); address soundness, cache preservation, heap discipline and memo links through the ordinary per-body lemmas | Every `rec`/demand: the stated demand sets once a slice is identified. That an ordinary program reaches these definitions is not a theorem here | Production Lean | The source-to-observer path and the C# twin `RetainedCellSlice`/`EvalRetainedCollectorBuiltin`: finite (`CoreTests/SelectiveCollectorReads.lean`, `SelectiveCollectorReadTests`, spec `selective-collector-*`); no universal C# refinement |
| E-10 | Lean evaluator and C# evaluator agree | `Evaluator.cs`, `eval` | `SemanticExplorerCases`, `LanguageSpecCases`, `HostParentDifferential`, `SemanticGeneratedCases`, `ModuleDifferential`, `PlannedLoopTempFamily` | Generated corpora with derived ASTs. `LanguageSpecCases` checks hand-written expectations. `SemanticExplorerCases` compares Lean with observations recorded from C#, so regenerating after a shared change can preserve agreement without checking intent. `PlannedLoopTempFamily`: 36 generated planned and fallback loop steps (the KL-06 F01 temp family), guarded on value, per-name publications and `tick()` count at the constructed expectation, whose optimizer path and frame-slot storage are C# evidence only; `SemanticGeneratedCases`: the identity-prelude base, alpha-rename and declaration-reorder members (`trace(x) = x`, `wait(x) = x` prepended) of every valid SEM-2B generated case, against the constructed expectation and, for the transformation members, the base observation; the host-operation base program, host events, async and optimizer paths are C# evidence only; `ModuleDifferential`: the module-bearing trees the C# loader elaborated from a fixed in-memory library, whose loading, load counts and diagnostics are C# evidence only | C# differential | Universal claim: OPEN, needs a formal implementation bridge. Both sides evaluate the tree the C# front end elaborated; the decisions that built it are compared separately and only in part (FD-1..FD-5, FD-7..FD-11) |
| <a id="kl-02"></a>KL-02 | Peeling singleton sequences at any depth preserves both scalar views. Empty and multi-item sequences, lists and terminals of the wrong kind yield `none` for the corresponding view. | `Result.asInt?`, `Result.asBool?`, `Result.normalize` | `asInt_eq_numberOf_terminal`, `asBool_eq_booleanOf_terminal` in [ScalarViewPeeling.lean](../../lean/KatLangArityLaws/ScalarViewPeeling.lean) | Every Lean `Result`, with `Int` numeric payloads. The right-hand sides model the C# terminal walk and kind checks in Lean. | Production Lean views, local model of C# | Source inspection relates the model to `Result.ScalarViewTerminal`, `NumberOf` and `BooleanOf`. C# tests (`NormalizeSharedValueGraphTests`, `NumericRepresentativeSelectionTests`) cover `Decimal128` payload bits, sequence inspections and measured allocations. |

### E-37 activation identity in the C# evaluator

**Source inspection at `5383f474`.** In one run over a stable admitted tree, the current writers
keep each activation object over the same outer activations. Fix the alias declaration
and `StructuralOwnerIdentity.FromScope` as in `AliasChaseVisit.Of`. `ScopeChainIdentity.ChainsEqual`
includes the length, even for levels that declare nothing. With no activation every slot is null.
Otherwise the nearest object fixes its entire outer suffix by the construction below. The length
then fixes the number of preceding null slots. Conversely equal chains have the same nearest object.
This compares activation components within C# and assumes no equivalence between the two engines'
representations of structure.

* **Creation.** A public `ScopeCtx` constructor supplies neither ownership nor an activation.
  The input contract excludes changes to host lists during evaluation. Record copies of such host
  levels remain unactivated and two host objects remain distinct structural levels. The evaluator's
  runtime scopes are internal to evaluation. In [Evaluator.LexicalActivations.cs](../../dotnet/src/KatLang/Evaluator.LexicalActivations.cs)
  both `Capture` paths (linear and indexed) allocate a fresh sealed `ParameterActivation` with
  reference equality. `Unbound` is a lookup refusal, never installed. There are two installing sites.
  `EnterAlgorithmBody` creates a level over `algorithm.Parent` for an invocation, owned names or
  local-only declarations. Its skip arm pushes a plain head. `ChildOfConditionalCall` in
  [Evaluator.cs](../../dotnet/src/KatLang/Evaluator.cs) creates the family level over `callee.Parent`
  on a match, even with no binders. `ActivateNeedFamilyBranch` serves the sync and async paths.
  A property or collecting-only read, value block or carrier can inherit a binding identity.
  `ValueEnvironmentIdentity` can therefore be shared by different activations. The visit compares
  the object itself, including a read activation that does not own an invocation.
* **Wiring.** `WithParent` and `WireAlias` wire an algorithm to a whole chain (the chain root for
  a module). `AsScopeCtx` creates a static head. `ScopeInContext` takes an existing level with
  its suffix or starts from that static head. `AnchorParents` stops at an activation or a level
  without a declaration. A compatible anchor replaces a whole suffix. The only `ScopeCtx` parent
  copy, `Reparent`, copies the head and intervening static levels below the anchor.
  `CompatibleActivations` checks each already captured object by reference.
  [ScopeKeyFacts](../../dotnet/src/KatLang/Evaluation/Caching/ScopeKeyFacts.cs) computes
  `BindingActivation` from the level or the parent fact, separately from `InvocationActivation`.
  `DeclaringActivation` checks the head first. `ForActivationLookup` can skip unactivated host levels.
  `Peek` requires the exact level object, so a copied static memo cannot supply stale facts.
  The static key and open-provider publishers write only on unactivated evaluator levels.
* **Lifetime and routes.** Ordinary and async bound bodies, property reads, callbacks, alias rows
  and generic loop rounds use the same entry logic. `LoopOptimizer` uses a static planning scope.
  A partially planned round enters afresh in `LoopRunFrame.BeginIteration`
  ([LoopPlan.cs](../../dotnet/src/KatLang/Optimizations/Loops/LoopPlan.cs)). Fully planned rounds have
  no generic evaluation under that step head. A reused frame or value environment cannot recycle
  the activation object. Deferred materialization wires the admitted body under its selected
  family scope (`ActivateNeedFamilyBranch` / `ChildOfConditionalCall`). `ExpressionSuspension.Caller`
  (also on an `InvocationPlan`), projected callables and cached static ends keep their lexical chains
  across return, recursion and later demand. A strong reference from a live key or capture keeps that
  object alive.
* **Live visits.** In [Evaluator.Aliases.cs](../../dotnet/src/KatLang/Evaluator.Aliases.cs)
  `AdvanceStep` can skip a memoized prefix. A refused `Visit` is a cycle. Invocation and value
  roots have private sets. Structure roots and nested receiver or route chases use the machine's
  structure set. `Nest` marks the undo log and `Unwind` removes just the child's additions, even on
  failure. A separate chase starts empty. A clean pending projection can park the machine in a
  resolution record. `TryResume` checks the root visit key, mode, binding and context and retries
  the projection with the prefix intact. A route decision or resume can increment
  `AliasChaseVisits` without inserting a key.

**Finite evidence.** [AliasChaseActivationTests](../../dotnet/tests/KatLang.Tests/AliasChaseActivationTests.cs)
compares the production key to a reference walk including every null slot. The recursive program
collects published carriers through the existing supplied-path observer, checks their links and
replays the chains separately after return on generic, optimizations-enabled and forced async routes,
including an unselected loading clause that parks and resumes the chase. A partially planned `repeat`
loop verifies `LoopRunFrame.BeginIteration` directly through `LoopOptimizationDiagnostics` over
distinct enclosing calls, and a selected deferred module branch verifies reuse of the materialized
declaration under distinct family activations. Two record-equal host levels exercise public admission
and distinct structural keys without activations. The HP-31a–c declarations supply the root and
nested links for a controlled `Nest`, `Visit` and `Unwind` schedule with injected revisits.
The HP-31d wiring controls exercise shared binding identity, warmed static levels and incompatible
anchors. An explicitly synthetic copy moves an activated level to another parent. Only the nearest
key merges this pair.
These replays do not log every production visit or establish a universal C# theorem.
`DetachedPlannedLoopModeTests` covers fully and partially planned loop modes more broadly,
`WideParameterFrameTests` the indexed capture and `EvaluatorIdentityStateReviewTests` the binderless family.

The [historical census](experiments/alias-chase-key/README.md) measured decisions at `5f21ea3a`.
HP-31a–d in [HostParentDifferentialCorpus](../../dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialCorpus.cs)
compare outcomes. Their [expected results](../../dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialTests.cs)
are an arity failure at the root, missing output for both nested link chains, and 312 for the program
calling `S.A` under `K`, `G` and `F`. The async link controls retry without parking. The Lean HP-31d
guard above observes recursive requests. The production Lean theorems cover all prepared public
runs of that model.

### The four per-body heap proofs

E-2 `evalStep_disciplined` (`EvaluatorDiscipline.lean`), E-3 `evalStep_linkDisc` (`EvaluatorMemoLinks.lean`),
[E-18.3](#e-183-admissible-contracts) and E-42 `evalStep_tracks` (`PlanActiveCells.lean`), and
[E-18.8](#e-188-published-callable-identities-are-structure-normal) `evalStep_pubDisc` (`EvaluatorPublications.lean`)
each have one case per `EvalCall` constructor. E-2, E-3 and the forward direction of `evalStep_tracks`
(`evalStep_actDisc`) use instances of `CallPlan.HeapKeeps`. The backward direction starts from exit lookups.
`EvaluatorPublicationsLeanArtifactTests` generates the publication proof from the memo-link body proofs, with
publication-specific rewrites and handwritten fragments (`KATLANG_REGENERATE_EVALUATOR_PUBLICATIONS`).

The owner approved keeping the four proofs separate and retaining the generated publication proof and its registered
generator. Under option 2, reopen the design question after two distinct evaluator changes since this decision have each
required the same substantive proof argument in at least two handwritten proof modules (`EvaluatorDiscipline.lean`,
`EvaluatorMemoLinks.lean`, `PlanActiveCells.lean`).

- One evaluator change split across several commits counts once.
- Regenerated `EvaluatorPublications.lean` output, mechanical renames and signature-only updates do not count. Changing the
  type of the `visited` parameter of the alias-chase body lemmas in `ad394a6f` is such a mechanical edit.
- For each qualifying change, record the commit or commits, the affected handwritten proofs and the repeated argument below.
- Meeting the threshold starts a review only. A shared-traversal prototype still needs a separate owner approval. It is
  adopted only if Lean verifies the four original theorem statements on their full domains (every recursive answer, every
  `EvalCall` constructor, every entry state and outcome) under their original assumptions (`hrec`, and also `ResSusp rec`
  for `evalStep_pubDisc`), and the design shows a maintenance benefit.

The 13 historical commits from `11bde9c0` to `7dab236c` (2026-11-15 to 2026-12-03) that edited all four proof modules
are context for the decision. Through `4fc09ff5`, the subsequent `ad394a6f` edit was mechanical and `255d0dcf`
registered the existing `linkDisc_allocateAs` and `actDisc_allocateAs` lemmas in the memo-link and active-cell tactics.

Qualifying changes: none.

### Binder and call-reference evidence

The scope of E-8 includes the total production binder's cardinality, allocation, minimum and plain-binding laws (`KatLangArityLaws.lean`). `BinderTrace.lean` proves erasure of the external event trace to the `EvalM` run (`trace_erasure`), the per-pattern schedule, and truncation at first failure or non-match. `FamilyDispatch.lean` covers family search and activation. `BinderCorrespondence.lean` proves channel substitution on cells actually invoked, its restriction to inspected or freshly allocated cells, and family/ordinary correspondence. The family mode can turn an ordinary binder incompatibility into a non-match for a repeated VALUE or identity, a repeated name's mixture of a callable identity with a value, the wrong structural kind, or a level's rejected count. A literal-free ordinary head cannot produce a non-match. If every supplied address lies below the initial heap size, `allocateNeed_fresh_for_valid_supply` proves that allocation returns a fresh address and preserves the supplied addresses' validity. The pattern helpers' answers are symbolic here. `PatternHelpers.lean` states their local laws. A clause binder carries its collecting flag since Q-47 (2026-11-27), and those laws read it: a clause pattern's need pattern collects exactly when the clause pattern is a collecting binder (`clause_need_pattern_collects_iff`); the conversion to an ordinary head keeps each binder's kind and stays the same binder head (`parameterPattern?_ofParameter`, `parameterPattern?_captures` over `clauseCaptures`, `clauseCaptures_never_meta`); duplicate comparison is structural equality up to an injective renaming that keeps every flag (`equiv_bind_flags`, `isMatchEquivalent_iff`); and the value matcher, which production reaches with literal patterns only, matches nothing with a collecting binder (`matchPatternInto_collecting`). A clause head's cardinality gate is its top-level arity UNDER THE PREMISE that no collecting binder stands directly among its call arguments (`clause_head_accepts_exactly_its_top_level_arity`, with `family_zero_argument_acceptance_is_the_dispatch_gate` under the same premise for every branch; the premise is necessary, `direct_family_collector_would_accept_any_count`), and a collecting pattern inside an argument leaves that gate at one (`nested_collector_head_accepts_exactly_one_argument`). The pre-evaluation validation establishes the premise: `validateAlgorithmTree` refuses a family head with a direct collector, with two collectors at one level or with a repeated collecting name, these being node conditions of `AdmittedAlgorithm` and `familyDirectCollectorMessage` a member of `ValidatorError` (E-6). That every head the C# FRONT END produces satisfies the premise is the parser's rule, checked by tests, not a theorem. Repeated names follow E-8/E-8a, including the completed-contribution, fresh-child and callable-identity domain qualifications. Supply correspondence covers Ready/collector cells. A suspended argument may differ from its Ready value on CALLABLE and META.

`NeedControl.lean` proves the public specializations of supply and collector control, source and address provenance, left-to-right demand, exact-list completion, first-error truncation and completed reuse. A publication after a callback uses the current cell and requires its address to survive. Increasing the heap size alone does not preserve a suspension. `NeedProjection.step` has stickiness, re-entry and channel-independence laws (`transparent_projection_is_marker_free` requires that the operation never touch its own cell's projection state). `HeapAddressValidity.lean` gives the local allocation and transport laws under `StateValid` and binder soundness under `CapsSound`. A prepared supply can still contain an invalid address under `StateValid` alone. The production results use the stronger invariant in E-5. E-19 identifies the evaluator call sites. AC-2 through AC-4 distinguish descending collector edges from reachable cycles in other graphs. These Lean results do not constrain the order of C#'s internal allocations or model host scheduling.

**Capture and invocation.** Capture inertia, identity, forwarding, the META arm, conservative extension of META-free binding (`production_meta_free_binding_ignores_reference`) and the run boundary are theorems; that the evaluator core's `Invoke` arm and drivers call these definitions is proved as body equations of the total core (`KatLangArityLaws/EvaluatorInstallation.lean`: `dot_invoke_arm`, `invoke_installs`, `invoke_production`, `user_supply_binds`), with executable guards on whole programs. Whole-run heap discipline is E-2. Plan conservativity is E-18.

**Argument views.** Inertia, the view supply's single preparation and sharing with `Invoke()`, the demand laws of `count`/`first`/`last`/selection (demand extensionality), the selection precedence, the transport of the plan's recorded cell addresses, the openers' conservative extension and the run boundary are theorems; that the evaluator core's `Arguments`, `.index`, builtin-binding/dispatch and spread arms call these definitions is proved as body equations of the total core (`KatLangArityLaws/EvaluatorInstallation.lean`: `dot_arguments_arm`, `index_arm`, `view_cells_installs`, `view_builtin_installs`, `sequence_builtin_binding_installs`, `count_arm`, `first_arm`, `last_arm`, `supply_spread_installs`), with executable guards on whole programs. Whole-run heap discipline is E-2. Plan conservativity is E-18.

**Unpacking an argument view (issue #207, Q-84; 2026-11-28).** Assignment deconstruction of a view is one step before the binder, `EvalBody.unpackedHead`, which the ordinary call and the user loop step run through `EvalBody.bindUserHead`; the binder uses the same VALUE channel for all structural inspection. Theorems (`KatLangArityLaws/ArgumentViewUnpacking.lean`, with `unpackingHead?_eq_some_iff`, `EvalBody.unpackedHead_ordinary` and `EvalBody.bindUserHead_ordinary` in `EvaluatorCore.lean`): only a head that is exactly the unpacking receiver over one supplied cell is inspected, and every other head is bound by `bindNeedPatterns` at the evaluator's channels with no additional effect (the conservative extension); as runs of the production definition, a failing right-hand side or a failing supply is the step's failure, a VALUE that is no view leaves head and supply unchanged, a wrong target count is `arityMismatch` in the very state the supply's preparation left (`wrong_count_is_rejected_first`: nothing allocated, no position demanded), and an accepted view only allocates projection cells (`accepted_view_only_allocates`); allocation is `needLevelSources` over the positions (`fixed_targets_take_their_positions`, `targets_around_the_collector`, `lone_collector_lists_every_position`, `one_value_per_target`); a fixed projection demands its original cell's VALUE. A collecting projection demands its exact slice as a single calculation. Neither can project a callable or recover a retained slice (`target_value_is_its_position`, `collected_list_reads_exact_slice`, `target_is_value_only`). Installation: `user_head_binds`, `view_unpacking_installs`, `user_supply_binds`, `user_step_binds` (E-19). The step keeps the whole-body invariants of E-2, E-3 and E-5 (`EvalBody.unpackedHead_*` and `EvalBody.bindUserHead_*` in `EvaluatorDiscipline`, `EvaluatorCacheLaws`, `EvaluatorMemoLinks`, `EvaluatorPublications`, `PlanActiveCells`; `unpackedHead_spec`, `bindUserHead_spec` and `production_bindUserHead` in the `AddressInvariant` modules). *Guard*: `ArgumentViewUnpackingGuards.lean` runs whole programs and counts the argument cells that ran (an unused deconstruction prepares no supply; a fixed target runs one original cell, a count or selection of the collected list runs the entire allocated slice, with sharing in both orders, and a wrong count runs none), and the `decon-argument-view-*` cases of the generated `LanguageSpecCases`. *C# test*: `ArgumentViewDeconstructionTests` (the generic and optimized routes, the async twin, run ownership through `PrepareArgumentView`, cancellation and limits, which the serial Lean model does not state). Not proved: a whole-run statement that an unpacked target's VALUE equals the selection `V[i]` for every program (the equality is the definitional `target_value_is_its_position` at the cell, plus the guards), and nothing about C#'s reservation of the collected list.

**Callable projection.** The callee cell's canonical identity, inert establishment and parameter transport (`calleeCell_canonical`, `calleeCell_inert`, `calleeCell_parameter_transport`), the receiver cell's (`receiverCell_canonical`, `receiverCell_inert`), the two link channels through one decode (`link_value_is_callee_value`, `link_callable_is_callee_callable`), receiver reuse after the first decode (`decoded_link_reuses_receiver`), CALLABLE channel independence (`callable_value_only_at_receiver`) and the typed parameter projection's failure/absence laws (`parameter_projection_failure_propagates`, `parameter_projection_absence`) are theorems over the total definitions. That the evaluator core installs them, and that an invocation with arguments is the fresh ordinary call of the captured callee, are body equations of the total core (`KatLangArityLaws/EvaluatorInstallation.lean`: `linkValue_installs`, `linkCallable_installs`, `parameter_projection_installs`, `algorithm_intrinsic_installs`, `written_call_installs`, `resolved_call_forms_supply`); the outcomes of whole programs through them, family dispatch and loops included, have executable guards (`AlgorithmProjectionGuards.lean`, the generated `LanguageSpecCases`). The serial Lean model claims nothing about C# concurrency, the CALLABLE flight, asynchronous resolution, cancellation, run ownership or resource terminality, which are pinned by the C# suites. E-3 covers the following memo facts: a completed CALLABLE outcome (identity, successful absence or failure, by Lean equality), a recorded callee cell and a recorded receiver cell present when ANY production operation begins survive it — after success or ordinary failure — and are then reread with no effect (`KatLangArityLaws/EvaluatorMemoLinks.lean`: `production_keeps_memo_links`, `production_callable_reread`, `production_callee_reread`, `production_receiver_reread`, `runOps_*` for finite sequences; guards `EvaluatorMemoLinksGuards.lean`). This is entry-state preservation of the stored outcome and addresses only: not validity of a recorded address, not a first-writer law for a record first made inside an establishing operation's own callback (the raw setters `setCallee` / `setReceiver` can overwrite and are reached only from the unrecorded branch), and not projection refinement.

**Capture routes.** The domain, route stickiness and determinism, the dot-route agreement with ordinary evaluation on selection failure, member, extension and `.Algorithm`, member precedence, the effective callee and supply per route (D-5), the D-1A refusals, failure preservation, the route-aware callee-cell laws (canonical; inert after route establishment) and view laws, and the production classifier's discipline are theorems; that the evaluator core's arms install them is proved (`EvaluatorCore.productionPlanRoute_is_core`; `KatLangArityLaws/EvaluatorInstallation.lean`: `demand_installs`, `invoke_installs`, `view_cells_installs`, `algorithm_intrinsic_installs`), with executable guards on whole programs. Failure preservation includes that a failed classification records nothing (`routeOf_fresh`); since the owner decision of 2026-12-04 C# publishes only a successful route as well, and the cross-engine table `InvocationRoute/PlanRouteFailureContextTests` with `CoreTests/PlanRouteFailureContext.lean` compares the complete failure context — every frame, which the shared payload omits — of classifications that re-enter their own plan, with successful and inert controls, and guards the witness's final heap: the route stays unset, production re-classification from it fails again and records nothing, and a stand-in retry on that heap records only its success (2026-12-07) (finite evidence, not a theorem about C#). The serial Lean model claims nothing about C# asynchronous resolution, the compare-and-set, cancellation, J7, diagnostics text or checkpoint accounting, which the C# suites pin (`InvocationRoute/InvocationRouteCorpusTests`, `InvocationRouteTests`).

**Static open through references (OD-C).** The production theorem `resolveOpen_opens_the_target_structure` assumes successful `resolveAlgForOpen` and `openStructure (openStructureFuel a) ctx a`, followed by a provider that satisfies MOD-04. It proves their composition. For an ordinary final provider, the premise `provider.requiresArguments = false` requires an empty top-level parameter-pattern list (Q-58). The capture-free list and sequence inputs and the zero-input control are guarded in [NameOwnership.lean](../../lean/CoreTests/NameOwnership.lean). `CoreTests/AliasForwarding.lean` checks a 4,100-reference open, a receiver cycle, 300 nested member-path receivers (also with name steps between them), and a cycle and a never-accessible member in the innermost receiver. A source program with three nested member-path receivers is also a LanguageSpec case (`open-nested-member-receivers-reach-the-written-depth`, with a dot-route control), checked against its derived Lean program. Adequacy of the structured bound for every admitted walk and equivalence to C#'s current-path test have executable evidence only.

**Runtime aliases.** The binding cell's canonical identity per key, inert establishment and parameter transport (`aliasBindingCell_canonical`, `aliasBindingCell_shared`, `aliasBindingCell_inert`, `aliasBindingCell_parameter_transport`), the key's property lifetime with the exposure as an input (`aliasCellBindingContext_is_the_property_key_component`, `aliasBindingCellKey_agree`, `aliasBindingCellKey_read_entry`, `aliasBindingCell_agree`, `aliasBindingCellKey_exported`, `aliasBindingCellKey_exported_same_invocation`, `aliasBindingCellKey_exported_run_scoped`, `aliasBindingCellKey_exported_calls_differ`, `aliasCellBindingContext_exported`, `aliasBindingCellScopeKey_declaration`, `aliasBindingCellKey_stable`; ledger E-20; the nominal key, ledger E-36), an inline carrier's lifetime by its place (`aliasBindingCellKey_inline_run_scoped`, `aliasBindingCellKey_inline_call_owned`, `aliasBindingCell_inline_run_shared`), the module root cell at the prelude (`aliasCellIsExported_module_root`, `aliasBindingCell_module_root_shared`), the runtime step's failure/absence/identity outcomes (`runtimeAliasStep_failure_propagates`, `runtimeAliasStep_cell_failure_propagates`, `runtimeAliasStep_absence_is_terminal`, `runtimeAliasStep_identity`) and the value view (`aliasPropertyView_is_no_alias`, `valueView_reads_the_binding_cell`, `valueView_zero_supply` with E-20 (viii)'s kind premise discharged for prepared aliases below) are theorems over total definitions (`KatLangArityLaws/RuntimeAlias.lean`); that the chase installs them is proved (`EvaluatorInstallation.alias_chase_installs`, `alias_value_installs`); fresh invocation with the new supply, D3 receiver sharing, the M4★ runtime target lifetime (L-RUN, OD-E), namespace chains and cycles — the route decision's cycle included, `A = A.Algorithm` being an ordinary demand cycle — are behaviours of whole chases with executable guards, not theorems (`RuntimeAliasGuards.lean`, `CoreTests/AliasForwarding.lean`, the `runtime-alias-*` spec cases). The Option A classification and Q-75 are C# front-end facts (FORMAL-02); concurrency, CAS establishment, Guard B, pre-marking, asynchronous resolution and cancellation are C#-only (`RuntimeCallableAliasMechanismTests`, `RuntimeCallableAliasCorpusTests`).

### The kind read by a value view (E-20)

* **Preparation.** `AliasPreparation.lean` follows `identifyPropertyExpr` throughout the received tree, including property bodies, repeated subtrees and pre-wired host parents. `preparedAlgorithmIdentity` assigns a fresh syntax number to a missing, syntax or runtime slot. It keeps shared and module identities. A host token on an algorithm fails the host scan. A host scope can present lists before any algorithm presents its body. `AliasDeclarations.lean` proves that the production comparison and adoption of the first algorithm enforce one alias kind for a shared or module declaration. For syntax numbers, the disjoint counter intervals of successive traversals give agreement. `Written.assigned`, `Written.agrees` and `Written.unique` use `AdmittedReceived`. The identity here belongs to the algorithm, independently of any property's storage slot. A runtime value view is an ordinary body built from the alias after admission.
* **Reachability.** `AliasPreparedEntry.lean` restricts the deep bounds to the identified tree's declaration and reference-bit pairs (`Written`). The restriction follows rewiring, arguments, suspensions, returned identities and stored cells through E-18.11's `BornPass.bornContract_body`. It applies to both transparent references and structural carriers, with or without a property. A non-parameter miss inserts an allowed key. Hits and parameter transport add no record. `AliasKind.lean` proves `public_prepared_entries` for every program and root-row input from empty. Either the wrapper refuses before a request or admission holds and every request in the actual root's history at every fuel satisfies `preparedContract.Pre`. `prepared_production` gives the corresponding exit facts for production, including ordinary errors. Production incompletion returns the entry state. `public_records_agree` applies to `runResultM` without premises. `production_preserves_kind` combines agreement in the exit table with `production_navExt`, which keeps the earlier full key even across fresh activations and nested calls.
* **Searches at binding (B7).** `recorded_of_bounded` projects the deep activation bound of the birth contract to `NavigationReread.ownerSearchRecorded`. An unactivated level requires no record. Every activated level has one, including levels above a read where the context search stops and the invocation search continues. At the projecting chase `chase_binding` transports the bound through `aliasStepIsRuntime`. `aliasValue_lookup` uses the incoming alias, while `aliasOrigin_lookup` uses the terminal alias and the state returned by `resolveAliasValueTarget`. `public_chase_lookup` supplies `BindingLookup` for all three sites, including nested requests and admitted host parents. Its `read` field needs only a successful non-parameter binding. The bare parameter read uses the counted evaluator directly. At the binding operation a parameter leaves the table unchanged (`parameter_keeps_table`), even on a refusal or a missing association that allocates a suspension. `mixed_read_call` and `forged_read_parent` are kernel examples. The latter has a valid context search and a dangling invocation search whose answer changes after an append. E-37's repeat decision plays no part.
* **Later reader (B8).** `chase_valueView` gives the forward law for one terminal step. Conversely, `AliasReaders.lean` proves `chase_view_origin` by inverting a completed production chase through any static and projected hops. The final binding operation supplied the address whose projection returned no callable. `invocation_returns_view` connects this to invocation resolution. For a non-parameter row, `chase_later_reader` recovers the first full-key lookup after projection and after any finite sequence of production requests with the program's prepared precondition (`Intervening.keeps`). A newer first row for the declaration still supplies the same kind. `reader_scope` preserves host and component marks, declaring owner, declaration and kind when the parents agree after erasing activations. At the later state `reader_key` combines this with `SameLifetime` (matching `aliasCellIsExported` classification and either the same owning invocation for exported cells or the same declaring context for local-only cells, falling back to each reader where absent). Together with key stability from the original lookup's valid searches, `binding_later_reader` (for any route under explicit validity, `NavExt` and `KindAgrees`) and `chase_later_reader` (discharging them for a prepared chase) give equality between the original binding key and the later reader's full key. `ReadsView` gives the lookup and the demand after minting. `ReadsView.call` gives the counted production call, including the entry state on incompletion. `read_entry_reader` applies the read-owned versus structural wiring law under a retained parent. `inline_readers` covers both inline lifetimes. `reference_readers` names the binding-context condition on property-less transparent references.
* **Limits and controls.** No guarantee that the program invokes a returned view, that arbitrary wiring preserves the scope or lifetime, or that different owners print differently. `distinct_owner` uses E-36's printed separation for exported invocations and proves a miss when the table holds only the earlier row. `two_bindings` gives separate lookups and demands in a table with two keys of one declaration and kind. `distinct_host_readers` supplies a concrete pair with valid searches and different host marks. These are table laws, with no public reachability claim. `forged_conflict` separately shows why arbitrary tables need kind agreement. A supplied parameter transports its own cell. `parameter_view` states the later table miss under explicit absence of a declaration record. The proofs concern the live Lean evaluator. The C# comparison remains finite.

### Retired finite-use names

The owner's decision recorded on 2026-12-06 (option 3) retired four historical corollaries of E-1 and the 32 concrete
finite-use lemmas that had no proof consumer. Each replacement below proves the retired statement under its original
assumptions; Lean checked this for every name when it was retired. A dated record that cites a retired name, such as the
S6c CF-4 entries of 2026-10-20 in `docs/constitution/`, refers to its replacement here.

- **Historical corollaries.** WhileRoundProduction.production_eq_of_finite is `production_eq_of_step`, and
  production_completes_iff_body is `production_completes_iff_of_step`, each without its unused `Finite` premise.
  FiniteLoopSurface.production_ok_of_body is `FiniteLoopSurface.production_ok_of_step` without that premise.
  PlanAlgorithmBridge.production_eq_of_reached is `production_eq_of_step` without its fuel and fuel witness.
- **A call's body.** `finite_of_step` at the call, `finite_of_step c _ (fun _ => rfl)`, replaces
  finite_whileVerdictSlots and finite_evalAlgOutputSlots (`WhileRoundProduction.lean`), finite_prepared (without its
  unused `NotBuiltin` premise) and finite_whileLoop (`FiniteLoopCorrespondence.lean`), finite_projectParameter
  (`MemberStability.lean`), finite_algorithmOfValue and finite_evalSuppliedAt (`PlanAlgorithmBridge.lean`), and
  finite_memberProjection and finite_suppliedBody (`PlanRouteBridge.lean`).
- **A computation's ordered dialogue.** `EvaluatorDialogue.Sequential.finite` of the `dialogue` witness,
  `(by dialogue : EvaluatorDialogue.Sequential _).finite`, replaces finite_value (`WhileRoundProduction.lean`);
  finite_classify, finite_routeOf, finite_calleeCell, finite_metaLoopCaptureSourced, finite_loopCapture,
  finite_countDemand, finite_repeatTail, finite_repeatBinding, finite_repeatBody, finite_whileTail, finite_whileBinding
  and finite_whileBody (`FiniteLoopCorrespondence.lean`); finite_invocationReceiverValue (`PlanAlgorithmBridge.lean`);
  and finite_calleeBody (after unfolding `PlanRouteBridge.calleeBody`), finite_publicationBinding,
  finite_writtenCalleeBinding, finite_cellCalleeBinding, finite_originBinding, finite_slot and finite_form
  (`PlanRouteBridge.lean`).
- **A recursive body's dialogue witness.** `EvaluatorDialogue.Sequential.finite` of
  `EvaluatorDialogue.Proofs.KatLang.EvalBody.evalOutputRowsPreparedCore.collect` replaces finite_collect, and of
  `EvaluatorDialogue.Proofs.KatLang.EvalBody.applyBuiltinCounted.repeatLoop` replaces finite_repeatDriver
  (`FiniteLoopCorrespondence.lean`).

The decision keeps the concrete lemmas that other proofs use: `finite_const`, `finite_call` and
`finiteForm_formOutputRow`, and `DotFunnel.finite_lexicalRun` and `DotFunnel.finite_writtenRun`, which `DotFunnel.dot_run`
and `DotFunnel.written_run` use. E-7's finite channels and activations are results of that row and stay. The decision
also keeps the lemmas over an arbitrary finite component (`finite_bind`, `finite_formLeftToRight`, `finite_discover`,
`finite_conditionFirst`, `finite_readRows`, `finite_evalAttempt`, `finite_nested`, `finite_withCtx`, `finite_mapM`,
`finite_finishLoop`), the statements for every monotone activation (`shared_activation_forward`,
`shared_activation_backward`, `shared_agreement`) and the binder-independence results (`repeat_binder_channel_free`,
`while_binder_channel_free`).

### Public admission proof interfaces

The owner approved retiring superseded admission interfaces after the typed check landed (option 3, 2026-12-06).
Stage 2 (42ac2ebd) had already removed the frame and success predicates and their helpers. The only remaining
candidate at de368d92 was AdmittedSet.public_split. Its elaborated declaration had no caller in the proof or
corpus modules. The maintained proofs already used the pure split.

`ValidationFrameGuards.lean` checks the following seven claims. Each keeps its original premises except the public
split, which is stated for the current public run and so assumes a program that holds no activated host level. A further
guard states `AdmittedSet.Admitted`, which is by definition a clean host token check, the one declaration rule,
no level that declares a name twice and the walk.

| Former name | Derivation and domain |
| --- | --- |
| AdmittedSet.public_split | For every program that holds no activated host level, root-row input and entry state, rewrite with `public_split_clean` and `validate_runState`, then split on `checkProgramAdmission` of the identified tree. Acceptance runs the same root step from that state. Refusal returns the exact `AdmissionViolation.toError` payload and that state. A program that holds an activated host level is refused with the misplaced-token error and the entry state (`public_refused_incoming`; owner decision of 2026-12-07, option 2). |
| ValidationFrame.validateExpr_isFrame | For every program, `validate_frame` supplies state preservation and the validator-error guarantee, and `validate_state_independent` supplies equality of outcomes across entry states. |
| ValidationFrame.validateAlgorithm_isFrame | For every algorithm and diagnostic name, `validateAlgorithm_runState` supplies the state and outcome equalities, and `checkAlgorithmAdmission_range` classifies each failure. |
| AdmittedSet.validate_passes | `validate_ok_iff` characterizes success at each entry state. Instantiate it at the empty state in the forward direction and at an arbitrary state in the converse. |
| ValidationFrame.frame_lift and ValidationFrame.frame_lift_iff | For any pure outcome of type `Except Error α`, `lift_runState` gives the outcome and the entry state. Its lift has a frame exactly when `ValidatorRange` holds. The forward implication reads the frame's error field at the empty state. |
| AdmittedSet.passes_lift | The same lift equation shows that a lifted unit outcome succeeds in every state exactly when the pure outcome succeeds. |

**Retained generality.** The `ValidationFrame.Frame` structure (fields `state`, `indep`, `complete` and
`errors`) and `AdmittedSet.Passes` predicate are available from their original modules. Their laws apply to arbitrary
`EvalM` computations. For example, `Frame.bind'` composes frames even for a continuation returning a natural number,
and `passes_incomplete_bind` covers an incomplete first step with any continuation. Public admission returns unit
and is never incomplete. Since 2026-12-17 incompletion lies outside `Error` (RUN-03). The field `complete`
now states explicitly that a framed computation always completes, which `errors` used to imply.

- In `ValidationFrame.lean` § 6, `Frame.pure'`, `Frame.error'`, `Frame.error_bind`, `Frame.not_incomplete_bind`,
  `Frame.bind'`, `Frame.ite'`, `Frame.forIn'`, `Frame.forM'` and `Frame.forM_attach`.
- In `AdmittedSet.lean` § 6, `passes_iff_at`, `passes_pure`, `passes_error`, `passes_error_bind`, `passes_incomplete`,
  `passes_incomplete_bind`, `passes_ite`, `passes_bind`, `passes_forIn` and `passes_forM_attach`. The admitted-set characterization in § 3 continues to use
  the pure success lemmas of § 1.

**Surviving consumers.** `public_split_pure`, now a split on the admission of the received program `admitReceived`
(the incoming check, then the check of the identified tree), proves `public_refused_received` (and through it
`public_refused`), `public_refused_incoming`, `public_admitted` and `public_split_clean`, which proves the exact refusals of
§ 5 for a program with no activated host level. The pure split for an arbitrary evaluator, `runResultWith_split_pure`,
also supplies `public_inv`, `public_incomplete_from_empty`, E-25's `public_canonical`,
`ActivationChainMinting.public_entry_minted`, `HeapInsertionCellsBorn.public_entry`,
`HeapInsertionCellsBornGuards.blockComparison_replay`, `HeapInsertionPublicCount.public_count_written` and its module's
three private entry lemmas each split on `admitReceived`, and the
concrete entries rewrite it to the identified check with `admitReceived_of_clean`.
It instantiates to `public_split_pure`. Its underlying bridge `PublicRunBridge.runResultWith_split` also proves
`PublicRunBridge.runResultWith_oneCall`.

The program state equation `validate_runState` supplies `validate_frame`, `validate_state_independent`, `validate_ok_iff`,
`validate_error_iff`, `runResultWith_split_pure` and `withAdmittedProgram_runState`. The incoming entry's equation
`validateIncoming_runState` supplies `withAdmittedProgram_runState`. The algorithm state equation
`validateAlgorithm_runState` supplies `validateAlgorithm_ok_iff`. These equations use `lift_runState`.

## E-18: plan conservativity

Row E-18 is open. The index links each claim to its declarations, domain, premises and outstanding obligations. Module names are files of `lean/KatLangArityLaws/`. A *Declarations* field lists the theorems, definitions and guards that carry the claim, grouped under their module; supporting lemmas of the same module are not repeated. "Every body" means every evaluator body of the fuel-indexed core, one per constructor of `EvalCall` (row E-1).

**The goal.** An invocation plan that nothing observes behaves exactly as the ordinary call: one execution of a FRESH plan (`plan = .unprepared`, callable route recorded, not `.intrinsic`) has exactly the outcome of `ordinaryCall` along that route, and its final state differs from the ordinary one at most in the plan record of the plan's own cell (`.prepared o`, or `.preparing` after an incomplete formation, with the incomplete outcome). It matters because Lean plans every supplied written invocation, while C# runs J7-negative programs (CR-7: no META binder, no `while`/`repeat` spelling, no deferred region) on ordinary cells and, in LOOP-ONLY runs, also the supplied invocations whose resolved callee cannot pass the cell on to a loop step (CR-7 per-site retention). C#'s plan-free route relies on this goal. Two comparisons are needed. E-18.2–3 relate `NeedPlan.execute` to the comparator `CallPlan.ordinaryCall` under contracts. E-18.5–11 relate that comparator to evaluation of the written call on the indicated route. A bridge for the second comparison does not supply the first.

**Evidence kinds used below.** *Production theorem*: a kernel theorem about the definitions of `lean/KatLang.lean` whose premises are facts of the run it speaks about (completion, a route decision) or are discharged. *Conditional theorem*: a kernel theorem with a named premise that is NOT discharged for production. *Instance*: one of those theorems applied to a concrete program with every premise proved. *Static-model theorem*: a kernel theorem, or a kernel-checked verdict, about the static selection model of member exposure (`lean/KatLang.lean` § Static exposure; `NavigationSourceDomain.lean` states its source domain); it is not the evaluator and not C#. *Executable specification*: the normative exposure judgment `deriveExposure` (Q-59), which C# must compute; finite comparisons measure the agreement. *Guard*: an executable Lean check over finite states or programs. *Finite corpus comparison*: a Lean predicate, the Lean evaluator or the C# front end compared on a stated finite corpus. *C# test*: native tests with no Lean counterpart.

| Id | Claim | Evidence | Status |
| --- | --- | --- | --- |
| [E-18.1](#e-181-the-unrestricted-goal-is-false-over-reachable-meta-states) | The unrestricted goal is false over reachable META states | Guard | Refuted; no owner waiver for META programs is recorded |
| [E-18.2](#e-182-a-fresh-plan-is-the-ordinary-call-relative-to-an-invariant) | A fresh plan is the ordinary call relative to an invariant and a call domain | Conditional theorem, Guard | Per-body obligations undischarged |
| [E-18.3](#e-183-admissible-contracts) | The same with admissible contracts; the active mark is kept by every operation | Conditional theorem; Production theorem for the active mark; Guard | Keeping, obliviousness and output contracts undischarged |
| [E-18.4](#e-184-the-keeping-premise-in-its-state-only-form-and-reference-freedom) | The state-only keeping premise is false; reference freedom of programs that cannot capture calls | Production theorem (refutations), Guard | Reference freedom unproved |
| [E-18.5](#e-185-ordinarycall-is-the-production-written-call) | `ordinaryCall` is the production written call | Production theorem | Proved on completed runs |
| [E-18.6](#e-186-extension-route) | Extension route: the ordinary call is the production dot call | Production theorem, Guard | Proved on E-17's domain |
| [E-18.7](#e-187-member-route) | Member route: the planned member call is the production dot evaluation | Production theorem; Conditional theorem from the probe; Instance; Guard | Proved on the stated domains; the general probe premise and the minting class are open |
| [E-18.8](#e-188-published-callable-identities-are-structure-normal) | Every published CALLABLE identity is structure-normal | Production theorem, Instance | Proved |
| [E-18.9](#e-189-navigation-admission-and-reachable-admissibility-b1-b2-deferred) | Navigation admission: each clause is necessary; reachable admissibility relative to a call contract (B1) | Conditional theorem, Guard | The per-body obligation (B2) is DEFERRED |
| [E-18.10](#e-1810-context-wiring-ownership-at-a-member-selection-the-relational-pilot) | Context wiring, ownership at a member selection, the relational pilot | Production theorem; Conditional theorem | Provenance invariant unproved |
| [E-18.11](#e-1811-algorithm-route) | Invocation through `.Algorithm` after inserting the plan cell | Conditional simulation, with complete stage exits and the same frame and flight obligations | The general production bridge and avoidance of self-observation remain open |
| [E-18.12](#e-1812-the-static-exposure-model-f1) | Static exposure model: `SourceDomain` (F1); THE EXPOSURE JUDGMENT `deriveExposure` (Q-59) | Executable specification, Static-model theorem, Guard, Finite corpus comparison, C# test | F1 closed on the original route grid. The 2026-12-11 recount at `2394af51` found agreement on 4,418 corpus programs and 5,629 real route-census trees, and the host-parent artifact guards the judgment on 99 of its 470 trees (471 since 2026-12-17). The 5,450 archived generated and fuzz programs were last compared at `e9a2d327`: their off-chain archive was not available to the recount. Since 2026-12-27 a stored dot fallback counts only where its edge can dispatch to it, with lemmas about the live collector. General C#/Lean correspondence, minimality and model/evaluator agreement remain open. |
| [E-18.13](#e-1813-provability-boundary) | Provability boundary: keys printed by `reprStr`, helpers behind the opaque identity wrapper of Lean core | Source, Guard | Boundary, not an obligation |
| [E-18.14](#e-1814-c-evidence) | C# plan routes against C# ordinary routes; route diagnostics; exposure | C# test | Finite |
| [E-18.15](#e-1815-reads-that-can-never-pass) | Reads that can never pass: `neverPassingReads` (owner decision of 2026-12-09, Option B) | Executable specification, Guard, Finite corpus comparison, C# test | Finite: C# refuses exactly the guarded reads; general C#/Lean correspondence open |

### E-18.1 The unrestricted goal is false over reachable META states

* **Claim.** With the plan's cell `evaluating` and no stored `callRef a` / `argView a`, a captured call that reaches its own plan through its capturer's argument view changes the outcome or the heap. The counterexamples observe the plan during execution; they do not refute conservativity for plans that remain unobserved.
* **Declarations.** `PlanConservativityGuards.lean`, all from `EvalState.empty` at the theorem's own comparison point (the cell marked `evaluating`, its route established by `routeOf`): `selfInvokeOutcomeDiffers` and `selfInvokeValueDiffers` (`R = Capture(Wrap(Inner((Capture(R.Arguments*).Invoke())*)))`: the plan route's re-entrant preparation is a cycle at once, the ordinary call meets it one invocation deeper, 3 against 5 context frames; the whole program `first(R.Arguments)` fails with the plan route's outcome); `viewReadHeapDiffers` (`Inner2(x) = x + count(Capture(R.Arguments*).Arguments)`: the same value 6, one more argument cell on the ordinary side); the control `closureMemberStillConservative`; positive controls (the META-free `agrees` corpus, a `repeat` loop, an invoked nested plan, a nested argument view, a family, VALUE then META then a fresh plan).
* **Premises.** None: finite executions.
* **Open.** C#'s J7-negative route needs the META-free statement. No owner decision about META programs is recorded.

### E-18.2 A fresh plan is the ordinary call, relative to an invariant

* **Claim.** For an invariant `P` and a call domain `Q`, one execution of a fresh plan is the ordinary call (the M1.5 conclusion verbatim), and the production VALUE of a fresh written call is the shell around the re-counted `evalCallCountedExpr`, up to the plan record.
* **Declarations.** `InvocationPlan.lean`: `fresh_plan_is_ordinary_call`, `fresh_plan_contracts_satisfiable`, `production_value_executes_plan`, `suspended_other_is_ordinary`. `PlanConservativity.lean`: the contract `ObliviousOn P a` / `Keeps P`; `fresh_plan_is_ordinary_call_on`; the two-run transfer `keeps_fuel`, `oblivious_fuel`, `keeps_production`, `oblivious_production` from the per-body obligations `BodyKeeps Q P` and `BodyObliviousOn Q P a` (completion agrees on both sides); formation from its spread capability, `slot_oblivious`, `slot_keeps`, `form_on`; `production_fresh_plan_on`, `production_value_is_ordinary_on`, `production_value_is_evalCallCountedExpr_on`; `obligations_fail_at` (an outcome counterexample refutes the per-body obligations for an allocation-closed `P` containing it). Guards `InvocationPlanGuards.lean`: the 12 `agrees` checks and `dispatchIsNotGloballyOblivious`.
* **Premises.** `Disciplined` callbacks: discharged (E-2, `productionDiscipline_holds`). The per-body obligations `BodyKeeps Q P` and `BodyObliviousOn Q P a`: NOT discharged for any non-trivial `P`. `PushClosed P`, `PlanCalls Q` and `P` at the flight state. For `production_fresh_plan_on` the cell is present and unprepared with a recorded call or extension route. The production specialization explicitly excludes both `.intrinsic` and `.algorithm`. The abstract callback theorem takes any non-intrinsic route whose callee, spread, normalization and dispatch operations meet its contracts. The VALUE corollary starts with the matching suspended written expression and requires plan execution to complete. Its `evalCallCountedExpr` form requires the recorded call route, a non-link written callee and a completed ordinary call from the flight state. Refuted as sufficient entry hypotheses: the cell is `evaluating`, with or without "no stored value is `callRef a` / `argView a`" (E-18.1; `obligations_fail_at` additionally requires `PushClosed`). Candidate entry predicates, guard-tested only (`PlanConservativityGuards.lean`): `unreachableFromRefs` (`a` unreachable from every stored reference through recorded plan supplies, collector slices and recorded callee/receiver cells; not necessary, `closureMemberStillConservative`) and `refFree` (no stored reference at all, the state half of a META-free run); `conservativeFresh` checks each explicitly, and its VALUE-then-META case retains an older reference and has `refFree = false`. All three reference-exclusion predicates fail `PushClosed` (`referenceExclusionsFailPush`: it permits arbitrary Ready references). `PlanCalls Q` includes every argument to its four operation families, META dispatch included, whose Ready adapter breaks reference exclusion (`unrestrictedDispatchCreatesRef`): it cannot express a META-free call domain.
* **Open.** The per-body obligations. E-18.3 replaces the two contracts that cannot hold.

### E-18.3 Admissible contracts

* **Claim.** The conditional production specialization uses contracts on the particular formation inputs and callees: `FormAdmissible P ctx env R` (`P` survives exactly formation's two pushes, a suspended `.expression e ctx env` cell and a Ready cell of an `R` value) replaces `PushClosed`, and `PlanCallsOn Q RT RN eff r` with the output contracts `PlanOutputs P RT RN R eff` replaces `PlanCalls` (the plan's own callee resolution and written spread expressions, normalization of `RT` callees at the plan's caller, dispatch of `RN` callees under the written origin and name). The old theorem is a special case. The active mark `Active a` (an `evaluating` cell stays `evaluating`) is kept by EVERY production operation. The theorem is instantiated conditionally at `ActiveRefFree a` = `Active a` ∧ `StoredRefFree`, where the allocation contract is proved.
* **Declarations.** `PlanConservativityAdmissible.lean`: `FormAdmissible`, `SpreadOk`, `OutSat`; `slot_keeps_adm`, `slot_oblivious_adm`, `form_on_adm`; `fresh_plan_is_ordinary_call_adm`; `PlanCallsOn`, `PlanOutputs`; `production_fresh_plan_adm`, `production_value_is_ordinary_adm`, `production_value_is_evalCallCountedExpr_adm`; `production_fresh_plan_on_of_adm`, `formAdmissible_of_pushClosed`, `planCallsOn_of_planCalls`; `keeps_active_production`, `BodyKeepsGiven`, `keeps_production_active`, `oblivious_production_of_keeps` (obliviousness from fuel-level keeping and per-body obliviousness). `BodyKeepsGiven` supplies the `R` half of keeping `Active a ∧ R`. `ActiveRefFree`, `StoredRefFree` (the proposition that the Boolean `storedRefFreeB` holds), `formAdmissible_activeRefFree`, `production_fresh_plan_refFree`. `PlanActiveCells.lean`: `evalUnbounded_actDisc` (one `ActDisc` proof per evaluator body), `production_keeps_evaluating`, `demandNeed_actDisc`, `execute_actDisc`. Guards `PlanConservativityAdmissibleGuards.lean`: `admissibleAt` (finite entry checks, not the body/output contracts or syntactic META-freedom: it holds with `conservativeAt` on the META-free corpus and the two-declaration loop-only `Loop(5)`, fails at both META counterexamples and at the VALUE-then-META state, and alone also admits META bodies), `agreesWithRefFree`, `loopRunStoresReference`, `activeKeptAtEnd`, `hasRefToSuspendedPlan`.
* **Premises.** `FormAdmissible P eff.caller eff.values R`, `PlanCallsOn Q RT RN eff r`, `PlanOutputs P RT RN R eff`, and production-level `Keeps P` / `ObliviousOn P a` on `Q`: NOT discharged for any non-trivial `Q` beyond the active mark. The fresh-plan production theorems here require the same present, unprepared cell, recorded call or extension route and invariant at entry as E-18.2. At `ActiveRefFree a` the allocation contract is a theorem given a reference-free captured value environment (`envRefFreeB`), and the keeping obligation reduces to `BodyKeepsGiven Q (Active a) StoredRefFree`, which is false in that state-only form (E-18.4).
* **Open.** (1) The reference-exclusion invariant. `StoredRefFree` is not inductive for loop-only runs: Lean's `repeat`/`while` bind their step through the builtin `meta step` parameter and store a Ready `callRef` of the STEP cell (`loopRunStoresReference`, with only `Inc` and `Loop` declared), and `hasRefToSuspendedPlan` also refutes exclusion of references to every planned-but-unevaluated cell. The invariant must therefore exclude REACHABILITY of `a` from stored references (`unreachableFromRefs`); the call domain must also say that the running computation's contexts, value environments and supplied cells do not reach `a`; and each body's proof must track the values it binds, allocates and returns (a value-level logical relation: the state-only `disc_tac` / `act_tac` procedure does not suffice). For the callee record of the plan cell this value-level step is done: `HeapInsertionUnrecordedSites.evalStep_safe` bounds every callee record by the answers of three requests and the decoded argument, and E-18.11 states the remaining premise as hazard-freedom. (2) `BodyObliviousOn` for every evaluator body over that invariant: no body is proved (every `invoke` / `viewCells` / loop-step argument must be shown not to denote `a`). (3) The output contracts `PlanOutputs` over a non-trivial domain (the written callee resolves and normalizes to no `meta` callee; computed spreads return reference-free items). No META-free counterexample was found (finite simulation guards).

### E-18.4 The keeping premise in its state-only form, and reference freedom

* **Claim.** The state-only keeping obligation is refuted for every domain containing a VALUE demand at an address distinct from the active plan cell: the recursive answer `badRec` keeps every state predicate, leaves the state unchanged and returns `Result.callRef 0` to a body that stores it. The premise of `production_fresh_plan_refFree` therefore has no instance on such a domain. The singleton domain that demands only the active cell satisfies it, since that demand returns `demandCycle` and preserves the state.
* **Declarations.** `PlanConservativityKeepsGuards.lean`: `badRec`, `badRec_keeps`, `bodyKeepsGiven_refuted` (plan cell 0, demand 1: `BodyKeepsGiven Q (Active 0) StoredRefFree` is false), `bodyKeeps_activeRefFree_refuted` (`BodyKeeps Q (ActiveRefFree 0)` is false), `bodyKeepsGiven_distinctDemand_refuted` (arbitrary addresses), the control `bodyKeepsGiven_onlyActiveDemand`; their axioms are pinned (`propext`, `Classical.choice`, `Quot.sound`). The domain of the next step is a definition, `Expr.mayCaptureCalls` / `Algorithm.mayCaptureCalls` / `ScopeCtx.mayCaptureCalls` (`MayCaptureCalls.lean`), compared with C#'s gate in row E-21.
* **Premises.** The generalized refutation assumes `a ≠ d` and `Q (.demandNeedRecursive d)`. Its quantified recursive answer need only preserve the state predicate. The positive control fixes `Q` to the demand at `a` itself.
* **Open.** Reference freedom of a program on which the gate is false is NOT proved, and the general body contract for production remains open. The singleton-domain control above is a proved special case. Open: a keeping theorem under a contract on returned values, the whole-run reference-freedom theorem, obliviousness restated under that contract, the restated fresh-plan theorem, obliviousness for production bodies, whole-run equality with and without plans, and loop-only runs. One finding about the shape of that contract has NO tracked declaration (its Lean file was kept only in an ignored `artifacts/` folder) and is recorded here as source analysis: a contract that admits production lexical lookup from the empty state and requires every returned algorithm to have a quiet gate is false, because a valid parent scope can declare `X = 7` and retain an output row containing a user `meta op` binder; `lookupLexicalProperty` returns the quiet target and an owner reconstructed with that retained row (`lookupInParentsStructuralProperty`), whose gate fires, although the public example returns 7 and leaves its heap reference-free. Independently, the expression clause of `FormAdmissible` permits pushing any expression, a marked one included, into an inhabited invariant that excludes such suspensions.

### E-18.5 `ordinaryCall` is the production written call

* **Claim.** On completed runs `ordinaryCall` along the call and extension routes, the member call of a dot edge included, IS the production written call named by `NeedPlan.writtenDispatchName`; off the member call it is named by the written callee. On every route the resolved phase is the production `evalResolvedCallCounted`. Production alias resolution never returns an alias.
* **Declarations.** `PlanConservativity.lean`: `ordinaryCall_is_written_call_named`, `ordinaryCall_is_written_call`, `resolved_call_is_production`, `written_call_is_evalCallCountedExpr`, `resolveAliasTarget_not_alias`. `PlanRouteBridge.lean`: `ordinaryCall_is_resolved`. `InvocationRoute.lean`: `dispatchName_written`, `dispatchName_member`, `dispatchName_ordinary`.
* **Premises.** The equality with the written call requires completion and a call or extension route. Its `evalCallCountedExpr` form also requires `linkEdge? f = none`. The separate resolved-phase equality `ordinaryCall_is_resolved` takes any route on which `plannedResolvedCall` completes.
* **Open.** Nothing on this domain. Routes: E-18.6, E-18.7, E-18.11.

### E-18.6 Extension route

* **Claim.** From the receiver probe's exit state, the extension ordinary call equals the re-counted production `evalCounted (.dotMember target F fallback (some args))` from its entry state: outcome, error context and final state. The receiver probe is the plan route's classification step.
* **Declarations.** `PlanRouteBridge.lean`: `classify_dot`, `ordinaryCall_extension_is_dot_call`, through E-17 (`DotFunnel.lean`: `dot_run`, `written_eq_lexical_production`). Guards `PlanRouteBridgeGuards.lean`: `extensionAt` (`5.G(0)`, `5.G(1)`, `5.Inc()`, `Box.Inc()`).
* **Premises.** E-17's: the probe completes at `(.ok alg?, s')` with an extension miss, a non-spread receiver, a `.resolve F` / `.param F` fallback. Completed runs only.
* **Open.** Nothing on this domain.

### E-18.7 Member route

* **Claim.** The comparator `ordinaryCall` on the selected member route is EQUAL to ordinary dot evaluation: one run from one entry state, `reCountValueBoundary <$> evalCounted (.dotMember target N fallback (some args))`, with the same outcome, error context and final state. The planned dispatch NAME is the member `N` (`NeedPlan.writtenDispatchName`), as in ordinary dot evaluation and in C#. Domains: (a) a bundle whose first slot is no spread, over every receiver that can select a member; (b) EVERY bundle, `t.N()` and `t.N(xs*)` included, over a state-inert receiver (`NavInert`: from every state the projected structure is the owner and reading it changes nothing); (c) every bundle wherever the receiver's navigation is SETTLED at the one state the callee origin is read in (after the member's alias resolution and the supply formation); (d) every bundle from the production probe's own navigation run, for every receiver class whose navigation mints nothing: a declared, inherited or opened name, a transparent reference with a name row, a member-path row or a chain of any length, a runtime-target alias, an inline block, a parameter, nested and parameter-rooted member paths.
* **Declarations.** `PlanRouteBridge.lean`: `member_bridge` (a), `member_bridge_named` / `member_bridge_static` (the receiver premise discharged for a name, an inline block and every argumentless member path over them), `member_bridge_param`, `member_bridge_inert` (b), all through `member_bridge_of_origin`; `probe_is_projected_structure`, `resolveAlg_memberless` (a value head declares no member, so it never takes the member route), `navInert_name`, `navInert_block`, `navInert_member`. `MemberStability.lean`: `member_bridge_settled` (c), `member_bridge_stable`, `member_bridge_stable_of_selection`, `member_bridge_param_stable`, `member_bridge_navSettled`; the whole-run relations `MemoExt` (`production_memoExt`, `form_memoExt`), `NavKept` (`production_navKept`, `form_navKept`: recorded alias binding cells survive and the runtime-declaration counter is monotone), `NavExt` (`production_navExt`, `form_navExt`, `NavExt.not_withoutAliasCells`); the invariants `NavStable` (`NavStable.mono`, `navStable_production`, `navStable_form`, `NavStable.of_inert`, `navStable_member`, `navStable_param`) and `NavSettled` (`NavStable.navSettled`, `navSettled_production`, `navSettled_form`); `probe_param_stable`. `MemberSettled.lean`: `sf_lookupLexicalPropertyRaw` (the lexical lookup is state-free: the local hit, the parent walk and the whole `open` resolution), `navSettled_of`, `navSettled_member`, `member_bridge_of_settled`, and the shape-specific `navSettled_plain_name_of_probe`, `member_bridge_name_of_probe`, `navSettled_reference_of_probe`, `member_bridge_reference_of_probe`, `navSettled_param_of_probe` (proved; no instance applies them). `NavigationReread.lean`: `navigation_reread` (a completed identity navigation that minted nothing is re-read, value or FAILURE, with no write, from every navigation extension of its exit state; a fuel induction over the production bodies that never decides an alias key comparison), the navigation core `navFuel` (a restriction of production's core, `navFuel_le`), `NavRuns`, `NavRuns.production`. `NavigationSettled.lean`: `probe_member`, `member_bridge_of_probe` (d). `EvaluatorMemoLinks.lean`: `LinkKept.projecting` (a CALLABLE mark in flight at an operation's entry is still in flight at its exit). `EvaluatorCacheLaws.lean`: `WriteFrame.keep`, `WriteFrame.aliasAfter`, `WriteFrame.mint`, `WriteFrame.ofThreeFields`.
* **Instances.** `MemberBridgeSourceInstances.lean`, `MemberBridgeSourceAliases.lean`, `MemberBridgeSourcePaths.lean`, `MemberBridgeSourceParameters.lean`: `member_bridge_settled` applied to 18 genuine source programs with every premise proved (transparent references, runtime-target aliases, a name selected through `open`, nested member paths, parameter receivers, a parameter-rooted path; the empty bundle, spread-first bundles forming no cell and one cell, a FAILING spread, ordinary bundles). `MemberRereadInstances.lean` (generated text): `nav_run`, `no_mint`, `head_normal`, `nav_settled`, `bridge_of_probe` in 26 instance namespaces.
* **Guards.** `PlanRouteBridgeGuards.lean`: `memberAt` / `memberIn` (hypotheses and conclusion of the member bridge, eighteen cases), `navInertAt`, `paramMemberAt`, `memberNameAgrees` (`Box5.Algorithm(1)` is `noMatchingBranch "Algorithm"` on both sides). `MemberStabilityGuards.lean`: `settledIn`, `paramStableAt`, `paramPathStableAt`, `aliasRecordProtected`, `aliasRecordSurvivesRun`. `NavigationRereadGuards.lean`: `SelfLink.decision_recovers`, `flight_state`, `mark_kept`, `failure_reread`, `whole_reread`, and the `Chain` guards. `InvocationRouteGuards.lean` § G pins the member name on whole programs, ordinary and planned.
* **Premises.** (a) to (c): `member_bridge_of_origin` takes agreement of the probe with structural projection of the argumentless member path (`hproj`) and agreement of the member run under the written and bound origins. For (a), a non-spread first slot discharges the origin condition. The receiver-specific theorems below discharge the projection condition under their stated hypotheses. The probe completes at `(.ok alg?, s')` with a member selection and the PRODUCTION dot evaluation completes (the plan side's completion is derived). `NavInert` is proved for a name declared in the current or an enclosing scope and bound to a structure-normal algorithm, for an inline block that is no transparent reference, and for member steps over them. The receiver premise: none for a name, an inline block or a member path over them; for a parameter-rooted receiver, the head parameter's supplied CALLABLE is structure-normal at the entry state (`structureNormal`; decidable; a consequence of E-18.8 on a reached heap). Settledness is PROVED from the probe for `NavInert` receivers and for a parameter whose projected CALLABLE is structure-normal and whose captured activation, if any, is recorded; it is DERIVED from the probe (`MemberSettled.lean`) for every name selecting a declaration that is no transparent reference and for a transparent reference whose row is a name selecting a non-alias target; elsewhere it is a decided premise of (c). (d): the probe's own navigation run `NavRuns (.resolveDotReceiver? target ctx) s (.ok (some owner), s')`, the observable no-mint fact, and, for a parameter head only, structure-normality of the CALLABLE that parameter's cell projects (`hnorm`; derived by `param_head_normal` when the argument is a written name, block or dot expression, and replaced by `NormalHeap` of the entry heap in `member_bridge_of_probe_reached`, E-18.8). `NavRuns` is established on every instance by evaluation.
* **Open.** (i) That EVERY reachable production probe is a navigation run is not proved: it is captured-activation validity and need-address validity of the navigation's reads as whole-run invariants (E-18.9). (ii) THE MINTING CLASS is a genuine counterexample to exact run equality for the general empty- or spread-first bridge: over a runtime-target alias whose `.Algorithm` receiver is a dot result (`MTA = 5.MkFM.Algorithm`), every structure chase re-decides the alias's route and mints a runtime declaration identity, so for an empty or spread-first bundle the outcomes are equal and the final states differ in `EvalState.nextRuntimeDeclaration` alone (`MemberStabilityGuards.memberOriginRemintsRuntimeIdentity`; C# has no such counter). The sampled continuations have equal outcomes (`mintedIdentityOutcomesAgree`), but a continuation that stores a minted identity leaves states differing by more than the counter (`mintedIdentityIsRetained`). A candidate relation, equality up to a renaming of later-minted runtime identities, needs a contextual two-run theorem and a boundary statement for text that renders an identity. OWNER DECISION PENDING; no weaker relation is claimed. (iii) For a nested path no theorem states that the probe wrote nothing; the instances supply a member step's facts on the non-minting domain. (iv) Two instances cannot be stated at theorem level (E-18.13).

### E-18.8 Published CALLABLE identities are structure-normal

* **Claim.** `Publications.PubHeapKept h h'` (every identity published in `h'` is structure-normal or was already a published identity of `h`) holds between the entry and exit heap of EVERY production operation, from EVERY state and whatever the outcome. Hence `NormalHeap` is kept by every production operation and by supply formation, and on a normal heap every identity a CALLABLE projection returns is structure-normal: first projections and memo reads, a cell supplied with a parameter, and an intrinsic `.Algorithm` link. The member bridge on a reached state therefore has no premise on a parameter head's CALLABLE.
* **Declarations.** `EvaluatorPublications.lean` (generated text: the body lemmas of `EvaluatorMemoLinks.lean` under a renaming; the relation and its one publishing writer hand-written): `Accounted`, `PubKept`, `PubHeapKept`, `PubDisc`, `evalStep_pubDisc`, `NormalHeap`. `PublishedCallableNormal.lean`: `evalStep_recRes` (the result contract of the eight calls an identity flows through), `production_published`, `production_pubDisc`, `production_recRes`, `production_normalHeap`, `form_normalHeap`, `runOps_normalHeap`, `projection_normal`, `parameter_projection_normal`, `link_callable_normal`, `param_head_normal_reached`, `member_bridge_of_probe_reached`; controls `crafted_not_normal`, `unconditional_projection_normal_is_false`, `pubHeapKept_refuses_unaccounted`, `crafted_projection_accounted`. `StoredCallableNormal.lean`: `structure_result_normal`, `first_projection_normal`, `param_head_normal`, `storedCallableNeedNotBeNormal` (the unconditional statement is false of arbitrary states).
* **Instances.** `PublishedCallableInstances.lean` (generated text): `LinkParam`, `LinkAncestor`, `LinkForwardedPath`, three source programs whose head parameter is bound to a link (direct, through a captured-ancestor context, forwarded over a member path), where the earlier premise is false (`head_is_link`) and the heap's normality comes from reachability alone (`heap_normal`).
* **Premises.** None for the whole-run relation; `NormalHeap` of the entry heap, true of the empty state, for its consequences.
* **Open.** Nothing.

### E-18.9 Navigation admission and reachable admissibility (B1; B2 deferred)

* **Claim.** (1) Each clause of the navigation core's admission is NECESSARY: for each there is a completed, non-minting production run that is not re-read (a dangling captured activation, an address outside the heap, a parameter-row alias whose parameter has no cell). These are synthetic states; no reachable program is known. (2) The activation clause reduces to one fact, that the reading context's site chain carries only recorded activation indices, which is monotone and established by a body entry. (3) B1: for every call contract `K` with `K.BodySound` and `K.Admits`, a completed production navigation of any of the nine shapes, from a `K.inv` state on a `K.pre` call, is a navigation-core run, and is re-read when it minted nothing. The two-run agreement is by the approximation order, with no second evaluator and no premise about the navigation core. (4) B1 specialized to `navigationContract extraPre extraPost` (invariant `AddressInvariant.Inv` ∧ `StoredOK`; entry facts `NavigationInputs`, the address contract and `extraPre`): its admission is PROVED and its invariant holds of the empty state, so only the named per-body obligation, the explicit entry facts and production completion remain. It has no no-mint premise.
* **Declarations.** `NavigationAdmission.lean`: `dangling_read_is_not_reread`, `address_fault_is_not_reread`, `cellless_param_row_is_not_reread`, `unconditional_reread_is_false`; `ChainRecorded` (`mono`, `production`, `parent`), `anchored_of_chainRecorded`, `entered_chainRecorded`, `admits_parameter_read`, `admits_projection_iff`. `NavigationContract.lean`: `Contract`, `Contract.BodySound`, `Contract.Admits`; `navFacts_admits` (admission from facts: the activation clause from a `Backed` chain, the cell clause from the same record together with `ParamRowOwned`; the address clause from `AddressInvariant.Inv` and `ValidCtx`; the three calls whose own body takes a member step — the receiver probe, the structural member projection and an alias's route decision — are admitted outright (`navAdmits`, `NavFacts`, `NavigationInputs`), and a declared member's dot route and bridge are stated over them (`classify_dot`, `member_projection_run`, `member_bridge`, `member_bridge_of_probe`, `flight_member`)), `Backed.production`, `paramRowAdmits_of_owned`; `navFuel_agrees`, `navRuns_of_contract`, `reread_of_contract`, `member_bridge_of_contract`; `addressContract_keeps_step`, `guard_projectParameterCallable`, `guard_resolveAlg`; `navigationContract`, `navigationContract_empty`, `navigationContract_admits`, `NavigationBodySound`, `navRuns_of_bodySound`. `OwnerContextStability.lean`: `dangling_reference_breaks_stability` (captured-activation validity is not a property of arbitrary states). Guards `NavigationContractGuards.lean`: `MisExposed.mis_exposed_is_refused` (host-built: `F(y) = { public A = y ⏎ y }` with `A` marked exported; production from the EMPTY state projects the written path `F.A`, and the chase of the member it returns is the `unknownName` refusal of its row, in the state it started from: nothing is allocated. UNTIL the 2026-11-21 follow-up this guard was `mis_exposed_is_not_reread` — the chase completed with a fresh binding cell per run, the witness that the cell clause needs its static premise. The model now refuses the tree, so it no longer witnesses that; `NavFacts` is still false of it, `MisExposed.navFacts_fail`), `MisExposed.well_exposed_is_refused` (with `A` local-only the path is refused before any chase), `MisExposed.outside_navigationContract`; the `ProjectionOnly` and `Reached` namespaces; `backedB_sound`.
* **Premises.** `K.BodySound` (over every normal answer that keeps `K`, every body keeps `K`, and each of the eight navigation bodies runs alike over the answer GUARDED by `K`) is UNDISCHARGED for every contract that covers the navigation bodies: only its first half is proved, for the address contract (`addressContract_keeps_step`, from `AddressInvariant.evalStep_sound`), and its second half for the two bodies that ask one question or none. `K.Admits` asks `NavFacts`; its `ParamRowOwned` half follows from the local-only law only for trees whose member exposure is COMPLETE, a static premise that no pre-evaluation check of `KatLang.lean` enforces (`PropDef.exposure` is read by `memberAccessible?`, `enterAlgorithmBody` and the cache key only; the static half of the local-only law is computed by the C# front end, `PropertyExposureResolver`). The mis-exposed tree is a legal evaluator input and no front-end output; since the 2026-11-21 follow-up production REFUSES its parameter-row chase, so it is excluded from the contract at its entry (`MisExposed.outside_navigationContract`) and is no longer a completed run outside the theorem's domain. Whether the static premise is still NECESSARY for a completed chase is not established: no replacement witness is given.
* **Open (B2, DEFERRED).** `NavigationBodySound extraPre extraPost` for a concrete admitting contract: a relational family over every evaluator body, with value contracts on every algorithm-returning call and every wiring helper; the proposed state half `StoredOK` (stored callers `CtxOK`, published CALLABLEs `AlgOK`) holds of the empty state and is not shown to be kept; and the valid source-program entry precondition with complete member exposure. Recorded prerequisites: the provenance invariant (every runtime chain agrees with the static stack of its level; through `anchorChain` it needs one static stack per declaration identity), relational contracts of the higher-order and state-writing helpers, value contracts of algorithm-returning calls. Go/no-go criteria as last assessed: criterion 1 met in form (a shallow invariant, mechanical helpers), its sufficiency resting on complete exposure and the unproved provenance invariant; criterion 2 NOT met (the procedure of E-18.10 is demonstrated, its verification conditions are not discharged for a concrete admitting contract); criterion 3 not measured (no cold build or CI-budget measurement). B2 must be re-proposed under the anchoring decision of 2026-11-13 ([Open, exposure, and accessibility](language-rules/ownership-and-lookup.md#open-exposure-and-accessibility-k1-08)). The general `NavRuns` premise of E-18.7 (d) is not discharged.

### E-18.10 Context wiring, ownership at a member selection, the relational pilot

* **Claim.** The context wiring of the activation clause is proved, and the prepared tree carries no activation index. The cell clause at a member selection follows from the owner-activated gate of `memberAccessible?`, given `memberExposed` at the member's static stack and `ShapeAgrees` of the in-context chain with that stack (names-only metadata needs no shape premise); `ReqActivated` gives it on the ungated lexical route. One judgment gives both halves of `Contract.BodySound` for every contract, and ONE procedure closes eight bodies (the structure chase, the alias chase, the receiver probe, the structural projection, lexical lookup with `open` resolution, binder entry, family dispatch and body entry) relative to explicit verification conditions.
* **Declarations.** `NavigationWiring.lean`: `identify_noAct`, `prepared_root_backed`, `backed_anchorChain`, `enterAlgorithmBody_backed`, `wireSelectedBranchBody_backed`, with the other backing lemmas for the wiring helpers. `NavigationOwnership.lean`: `paramRowOwned_of_exposed`, `paramRowOwned_of_reqActivated` (takes `NotModule id`), `paramRowOwned_of_accessible_names`, `paramRowOwned_of_accessible_positions`, `algOK_member`, `ShapeAgrees`, `ReqActivated`. `NavigationRelational.lean`: `Agree`, `bodySound_of_agree`, `agree_resolveAliasStructure`, `agree_algorithmIntrinsicRoute`, `agree_resolveDotReceiver_name`, `agree_resolveDotReceiver_member`. `NavigationPilot.lean`: the procedure `agree_tac`; `pilot_resolveAliasStructure`, `pilot_resolveAliasChase`, `pilot_resolveDotReceiver`, `pilot_projectNeedStructuralMember`, `pilot_lookupLexicalProperty`, `pilot_evalNeedUserSupply`, `pilot_evalNeedFamilySupply`, `pilot_evalAlgOutputPreparedCore`. `CallableIdentityProvenance.lean`: `anchorChain_follows`.
* **Premises.** Binder coverage (the entering tier binds the entered algorithm's parameters) remains a premise of `enterAlgorithmBody_backed` and `wireSelectedBranchBody_backed`. The pilot's theorems hold for every ordered contract RELATIVE to explicit verification conditions (call-site preconditions; relational contracts of `aliasBindingCell`, `resolveAliasStepWith`, the head binder `EvalBody.bindUserHead` (the binder after the unpacking step of issue #207; `bindNeedPatterns` until 2026-11-28), `needBindingContext`, `valueViewCell?`, `selectNeedFamilyBranch`, `enterAlgorithmBody`), and with the trivial result predicate. Their output precondition `vcOutput` is stated at the call `evalAlgOutputCountedCore`.
* **Open.** NOT proved: that every chain production builds agrees with a static stack (PROVENANCE), that every body keeps `ReqActivated`, and whether source programs keep `StoredOK` / `AlgOK` in general.

### E-18.11 `.Algorithm` route

* **Conditional-call body under `embed` (2026-12-19).** `HeapInsertionConditionalCall.lean` proves
  `conditional_bodyInsertedAt` for `evalConditionalCallCounted` on every state of `P`. The two recursive
  answers must simulate under `shiftCall` and `shiftRet` on `Q`, and the production answer must keep `P`.
  The domain includes each written spread at this caller and environment (even a known slice) and the
  family request for every address list at this callee, caller, environment and name. `P` implies
  `Frame base plan` and satisfies `WriteClosed`, both discharged for `Framed` by
  `conditional_bodyInsertedAt_framed`. The consumer's `sim_slot_at` and `sim_form_at` restrict the
  spread premise to the written slots. `sim_addresses` projects their shifted cells in order.
  `sim_conditionalCall` sequences the family request at the resulting state. Incompletion agrees both
  ways. On completion the final state is embedded, errors agree and successes use `shiftCounted`.
  `number_and_spread_bodyInsertedAt` specializes the fragment to a number and its computed spread.
  `number_dialogue` and `spread_dialogue` give symbolic request equations, including the spread's
  item, cell and error continuations. E-37's `form_dm` checks
  minting in one dialogue and imposes no relation between the two address lists. The recursive insertion
  obligations for `evalSupplySpread` and `evalNeedFamilySupply`, the full `BodyInserted` pass and
  obligations and `BodyObliviousOn` remain open.
* **Claim.** There is NO unconditional bridge. Exact final-state equality is false (the plan allocates its link and receiver cells) and so is outcome agreement, even up to address renaming: a run that observes the plan's own callee record reads the receiver once per plan, 9, where the plan-free intrinsic reads it once per use, 10; C# returns the plan route's 9 on its three engines. THE CONDITIONAL BRIDGE IS PROVED for both written forms (`R.Algorithm(args)` against the re-counted `evalCounted`, both from the flight state; `(R.Algorithm)(args)` against the re-counted `evalCallCountedExpr`, the plan from the route decision's exit state, or from ONE state where production's route decision is settled at the flight) and both receiver kinds (a PARAMETER receiver inserts one cell): under the structural heap insertion relation and relative to an explicit non-observation contract, the plan's outcome is production's with its value shifted past the inserted cells, and the plan's final state is `embed` of production's. The plan-side term in these bridge statements is `ordinaryCall productionPlanRoute`. They do not establish a fresh `NeedPlan.execute` simulation on the `.algorithm` route. A structured failure is EQUAL (payload and context chain) and an address-free result is EQUAL with its count. The receiver read (a `KatLang.lean` correction; C# unchanged): the plan's retained receiver cell keeps the ordinary invocation receiver evaluator (rule D-3; C# `InvocationReceiverSuspension`) and the planned callee read reads a parameter receiver through the same evaluator (C# `ProjectPlannedAlgorithmCallee`), so the two routes agree on every guarded outcome of a receiver that fails or is no call reference; that agreement is finite evidence. Ordinary collections contain complete data. No helper stores a numeric path in the heap, so the former counterexample via a path payload no longer applies. Opaque references still shift, even when nested. The comparison uses `embed` directly. THE STATE INVARIANT of the insertion is `Framed base plan`: `Frame base plan` (the plan cell below the base, the base within the heap, no callee record for the plan cell) and `PlanCallees`. It reads the heap alone, and of the heap only its size and each cell's suspension and callee record. The evaluator writes the heap at nine sites of seven kinds, and six kinds keep both fields of every cell (the allocation, which pushes a cell without a callee record, the CALLABLE memo, the plan record, the route, the receiver record and the VALUE state); the seventh, the callee record, is made by `NeedPlan.calleeCell` and, at a loop setup whose step's route waits for its first iteration (owner decision 2026-12-09, Option 2), by `NeedPlan.deferredCalleeCell`, each on a cell it read as an unrecorded written invocation. WITH NO PREMISE, every production operation and every completed fuel run keeps every cell at its address with its suspension, keeps a callee record present at its entry, makes a record only on a written invocation, and leaves every cell it allocated satisfying the `PlanCallees` clause; every request of a run is entered in a state so related to the run's entry state, and every request of every public run in a state satisfying `PlanCallees`. From a state of the invariant, a production operation ends in the invariant exactly when it ends with the plan cell unrecorded. The invariant holds at every request of every public run, at the state's own heap size and each cell without a callee record, and the bridges from an invariant are restated at it. PER BODY: the request bodies outside `recordsCallee` (all but 13) write no callee record of their own and keep the invariant whenever their recursive answers do, the binder and the consumer of a collection builtin among them; the other 13 reach `NeedPlan.calleeCell` in their own code (the loop setup through `NeedPlan.loopCalleeCell`, whose deferred branch is `NeedPlan.deferredCalleeCell`). The state-only keeping obligation is false at such a body (the link VALUE records the callee of the plan cell its answer names). THE VALUE-LEVEL OBLIGATION AT THE DECODE SITES (2026-12-08). The 13 recording bodies make a callee record at two kinds of address only: the VALUE shell's own cell, when it executes a `suspended` cell's plan on the `.algorithm` route (as a request and inline as the binder's VALUE channel), and a decoded call reference: the receiver VALUE of `NeedLink.decodeCallee` (the two link channels) and of `EvalBody.plannedLinkCallable` (the production route's `project`, read at every `.algorithm` plan execution), the invocation receiver read of `algorithmCalleeOf`, the adapter read of the loop setup, and the ARGUMENT of `algorithmOfValue` and of `invokeCallReferenceValue` (`NeedPlan.invoke` executes the plan and records at it whatever its VALUE state). With NO permission at any given address, every body keeps a heap relation whenever its recursive answers do, the answers of `demandNeedRecursive`, `evalCounted` and `referenceReceiverValue` and its decoded argument name only permitted plans, and the relation claims nothing from a heap in which an unpermitted cell is still `suspended`. At the plan cell this is a PRODUCTION THEOREM: from a state in which the plan cell is not `suspended` (at a demand-triggered flight it is `evaluating`, E-18.3's `Active`), every production operation whose derivation enters no HAZARD of the plan cell (a request that decodes the plan's reference from its argument, or a `demandNeedRecursive`, `evalCounted` or `referenceReceiverValue` request whose production answer is that reference) keeps the plan cell demanded and unrecorded, hence keeps `Framed`; so does the receiver read when its two requests are hazard-free. `HazardFree` requires a completed breakpoint replay at some fuel (E-26). `hazardFreeAtB` checks one fuel. The answer predicate tests the three request kinds even when their answers are used elsewhere. The META capability `NeedPlan.reference` mints `Result.callRef p`. In the self-observation witness, `R.Arguments*` transports the original cell to `Capture`, which creates the adapter read by the VALUE demand. The computed receiver returns its reference through `evalCounted`, and a named receiver with the same body returns it through `referenceReceiverValue`. The witnesses record the plan cell, which refutes `HazardFree` at every fuel (`not_hazardFree_of_recorded`). Under hostile answers each decode site records at an `evaluating` cell. THE RETAINED-COLLECTOR PROBE IS FUEL-STABLE AT EVERY BINDER OF EVERY PUBLIC RUN, with no premise: every request of every public run is entered in a state whose cells are all born, so at each collection binder that probes an addressed item the walk settles within the entry heap's size, and fuel above that size changes neither its answer nor its exit state.
* **PROP-06 (2026-12-16 and 2026-12-18).** `BornPassBodies.lean` proves result bounds for `writtenCalleeBinding_spec` and `cellCalleeBinding_spec`. The former uses the original caller's `ValidCtx` for a transparent reference and the dispatch context's for a carrier. The latter gets the caller from the suspension. `aliasOriginBinding?` reads recorded links via `NeedPlan.originCalleeIn` and is now `RecordFree` (`CalleeRecords.EvalBody.aliasOriginBinding?_disc` needs no `hW`). E-4 records the scope of the origin equations.
* **Declarations.** `HeapInsertion.lean` and `HeapInsertionCalls.lean` define `Site.addr`, `embed`, `shiftResult`, `shiftSuspension`, `shiftCall`, `shiftRet` and `shiftCall_ret`. A view projection shifts its original address or the addresses in its slice. `HeapInsertionControls.lean` and `HeapInsertionAllocation.lean` give preparation, append, update and frame lemmas. In `HeapInsertionBinderExits.lean`, `sim_collectSingleAtomicNumbers` preserves the entire COLL-05 error during insertion because shifting an address preserves the item's outer kind and description. The same module establishes `bind_bodyInsertedAt`, `bind_bodyInsertedAt_badArity`, `bind_bodyInsertedAt_noProbe` and `bind_bodyInsertedAt_settles` on the three binding exits. `HeapInsertionProbeSettles.lean` (THE PROBE ON BORN HEAPS): an activation bound at every depth (`boundLevel`, `BAlg`, `BCtx`; E-37's minted data is bounded by its world's bound, `bAlg_of_minted`); static selection keeps every bound (`okPost_lookupLexicalPropertyRaw`, the `open` walk included; `okPost_staticPathSelect`); the static contract of the alias chases that project no runtime step, the VALUE target and the VALUE lookup (`RecStatic`, `recStatic_evalFuel`, `recStatic_evalUnbounded`); the keeping contract of completed requests, suspensions kept and the activation array a prefix (`RecKeeps`, `recKeeps_evalFuel`, `recKeeps_evalUnbounded`; a completed hop, `keepsNF_hop`); born cells (`BornSusp`, `CellsBorn`); THE HOP DESCENDS (`hop_descends`); THE WALK SETTLES within `a + 1` inspections from a cell over born cells (`walk_settles`), so within the heap's size from a live cell (`settles_of_born_live`); on a born heap every walk, one from an absent address included, is fuel-stable for every extra fuel (`fuelStable_of_born`, `probeFuel_of_born`, `probeFuel_evalFuel`, `probeFuel_evalUnbounded`), and no walk settles without an inspection (`not_settles_zero`), so on the empty heap the probe is fuel-stable and never settled; the binder's fragment on every born state (`bind_bodyInsertedAt_born`; for every fuel iterate and production, `bind_bodyInsertedAt_production`); where born cells come from (`cellsBorn_empty`, `cellsBorn_push`, `cellsBorn_recordActivation`, `BornBelow.kept`, `cellsBorn_production`, `bornSusp_fresh`, `bornSusp_of_invariants`). On arbitrary heaps a hit or error settles (`settles_of_nonmiss`), which covers every production binder returning a retained slice (`retained_exit_settles`). An exhausted prefix leaves a specific next address and state (`run_at_residual`). Adding `k` units of probe fuel distinguishes the walk exactly when the next `k` inspections there give a different outcome or state from a miss in that state (`distinguishes_iff`). State-preserving cycles give the same miss for every `k` (`fuelStable_of_closed_misses`). One completed public E-26 replay with the `exhaustedBinder` breakpoint proves `ProbeSettles` for every arity-correct binder in the ordinary history at every evaluator fuel, for the same program and root-row inputs (`public_entry_settles_allFuel`). In `blockComparison` the comparison link loop ends the covered prefix before the count binder. The kernel proves replay completion at evaluator fuel 48. A positive reachability guard at `initialFuel` observes the later probe settling on its first inspection. `HeapInsertionCellsBorn.lean` (BORN CELLS AT REACHED REQUESTS): request contracts and the per-body obligation on a set of calls (`Contract`, `Contract.Rec`, `Contract.BodyAt`, `Contract.Body`); a contract that excludes an incomplete answer in some state constrains each request its body makes (`Asks`, `asks_or_stops`, `Contract.asks`). If the contract also permits an incomplete answer in the entry state, it holds at every entry of the fuel history (`walk_entries`, `Contract.history_entries`); E-5's contract at every entry (`addressContract`, `history_inv`, `public_entries_inv`); activation bounds by type and the request table (`Bnd`, `CallPreB`, `CallPostB`, `callPreB_mono`, `callPostB_mono`); reached states and the combined contract (`Reached`, `reached_empty`, `Grows`, `bornContract`, `BSound`). The contract and `AddressLayer.BoundsPost` carry a fixed `AliasDomain` through bounded trees and alias records. The probe results use `AliasDomain.unrestricted`. E-20 uses `AliasPreparation.domain` with `public_entry_of_prepared` and `aliasBindingCell_allowed`. THE ALLOCATION LAW (`bornSusp_of_valid`, `reached_push`, `allocateAs_bsound`, `ready_bsound`), `supplyNeed` forwarding a parameter's cell or allocating one born cell (`supply_bsound`) and supply formation (`slot_bsound`, `form_bsound`, `addresses_bsound`); the enclosing calls (`evalResolvedCallCounted_keeps`, `evalUserCallCounted_keeps`, `evalConditionalCallCounted_keeps`); THE BUILTIN SPINE (`suppliedArguments`, `evalSuppliedCallCounted_builtin`, `applyBuiltinCounted_sequence`, `applyBuiltinCountedSequence_binder`, `evalSuppliedCallCounted_keeps`, `applyBuiltinCounted_sequence_keeps`, `form_ordinary`, `builtin_call_binder_born`); every entry given the per-body obligation (`history_reached`, `EntryProbeFuel`, `public_entry`, `public_binders_probeFuel`); the other direct allocations of a suspended expression (`reached_modify`, `supplyReceiver_bsound`, `receiverCell_bsound`, `shapeBnd`, `callShape_bnd`, `effective_bnd`, `ClassifyB`, `routeOf_bsound`, `supplyCallee_bsound`, `calleeCell_bsound`, `classifyB_rec`, `calleeCell_rec`, `enter_bnd`, `aliasBindingCell_bsound`); a list literal's ordered rows (`evalListLiteralCounted_keeps`); both public root requests (`evalRunValue_keeps`, `evalAlgOutputCountedCore_keeps`), and the combined contract on the covered calls (`Proven`, `proven_keeps`, `body_of_rest`, `public_binders_probeFuel_of_rest`). `HeapInsertionBirthBounds.lean` derives address validity from E-5's dialogue and reduces each remaining body to `AddressLayer.BoundsPost` (`bodyAt_of_bounds`). `HeapInsertionCellsBornLookup.lean` bounds the whole lexical selection (the declaring owner, the binding and the member) on the local, enclosing-level and `open` routes (`okPost_lexicalSelection`), and keeps a reached state through the lookup (`bsound_stateFree`, `lookupRaw_bsound`). `HeapInsertionCellsBornBodies.lean` proves the combined contract for `Covered` (`covered_keeps`, `body_of_remaining_bounds`): the root dispatch, both lexical lookups on every route (`lookupLexical_keeps`), the alias-target wrappers and the full chase with every visited list (`resolveAliasTarget_keeps`, `resolveAliasStructure_keeps`, `resolveAliasValueTarget_keeps`, `resolveAliasChase_keeps`), the runtime alias step and the callable, written, parameter-callable and structural-member projections (`aliasStepIsRuntime_keeps`, `projectNeedCallable_keeps`, `projectNeedWrittenAt_keeps`, `projectNeedWritten_keeps`, `projectParameterCallable_keeps`, `projectNeedStructuralMember_keeps`), the call's alias normalization (`needPlanNormalizeCallee_keeps`), the user arm of the supplied dispatch over a nonempty supply (`evalSuppliedCallCounted_user_keeps`), its binding and invocation for nonempty heads of distinct fixed and collecting names (`PlainUserHead`, `evalNeedUserSupply_plain_keeps`), and the unary, binary and comparison operators up to the link loop (`evalUnaryCounted_keeps`, `evalBinaryCounted_keeps`, `evalComparisonCounted_keeps`). It proves the zero-argument property access for every owner, binding, resolved algorithm, context, value environment and request (`evalZeroArgPropertyAccessCounted_keeps`): an exported binding runs the publication law in the entry of its calculation (`EvalCtx.enterExportedCalculation`); a local-only request uses the reader's context, and a read first records its input. On a cache hit a read returns the established entry and an invocation evaluates afresh. Re-entrant requests and uncacheable callables run the calculation alone. On an inactive, cacheable miss either a read or an invocation owns the key, publishes on success and releases the key on success or ordinary error. The calculation is the property-style demand of a parameterless or patterned owner, the ordinary zero-argument demand, or a fresh zero-supply invocation. Each head binds the EMPTY supply, whatever its patterns (`emptySupply_bsound`): a head that requires a cell is refused, and one that accepts none binds collecting names, repeated ones through the binder's VALUE and CALLABLE channels, which are the bodies of `demandNeedRecursive` and `projectNeedCallable`. E-5's address triple supplies, on the same run, the validity of the activation a body entry records and of the published entry. It proves the recursive VALUE demand at every address and for every cell (`demandNeedRecursive_keeps`): a missing address, a recorded outcome and an evaluating cell answer in the entry state, and a suspended cell is marked evaluating, runs its suspension (a Ready value or its deferred position, a written expression or its invocation plan along every route, a collector's materialization or a view target) and stores a completed outcome in the heap that computation returned. It proves every collection binder, whatever the builtin, the metadata and the supply (`bindSequenceBuiltinArguments_keeps`): the arity refusal, the retained-collector probe on a hit, on a terminal miss and on a walk that exhausts the entry heap's size, the collection item's demand, the controls and each return. `HeapInsertionCellsBornPrefix.lean` proves it at entries through the first uncovered body (`Contract.prefix_entries`, `public_prefix_probeFuel`; from any request made inside the contract and for any breakpoint that passes only covered requests, `prefix_pre`), certifies every entry at every fuel of a run whose E-26 replay under such a breakpoint completes (`covered_run_pre`) and the postcondition on every completed ordinary outcome of the same run (`covered_run_post`; `coveredB` is a constructor-level test that is sound for `Covered`, `coveredB_sound`, with its breakpoint `firstUnchecked`), and carries a collection-builtin call in that prefix from its spread-free arguments to a born binder state when supply formation succeeds (`public_prefix_builtin_calls`). `HeapInsertionPrefixReplay.lean` locates a target in that prefix when changing its incomplete reply changes the public answer (`public_prefix_target`), and from any request made inside the contract over any such breakpoint (`prefixRunWith`, `prefix_target`). `HeapInsertionPublicCount.public_consumer_binder` locates the binder of each collection consumer in the prefix in the ordinary history at the same root fuel when the consumer has fuel for a child. `HeapInsertionPublicCount.written_prefix` locates the arity-checked count binder of the written public path in the certified prefix, and the binder's own request is covered. `HeapInsertionProbeBoundary.lean` locates a non-descending hop and its original suspension (`NonDescendingHop`, `exhausted_birth`, `public_probe_boundary`, `distinguishing_birth`). For a walk exhausting the original heap bound at address `b` in state `t`, any difference at any extension length already occurs for some length from 1 through `t.needs.size` starting at `b` in `t` (`residual_difference_iff_bounded`, `distinguishes_iff_bounded`, `public_probeFuel_iff_bounded`). `HeapInsertionPublicCount.lean` proves membership of the binder in the ordinary history of public `count(arg)` with one admitted ordinary non-parameter slot (`public_count_written`), of every integer literal instance (`public_count_literal`), and of `G(*xs) = count(xs)` called with `G()` (`public_count_forwarded`). Each gives `CellsBorn` and `ProbeFuel evalUnbounded` for every insertion length. `public_count_pair` proves whole-history fuel stability for two consecutive counts of integer literals and for the variant whose second slot divides by zero. `public_count_pair_born` locates both binders of that family by tagged runs and carries the combined contract from `EvalState.empty` through the covered request bodies. The second binder, at address 1 on a two-cell heap, is entered in a reached state after the first binder's probe, miss, item demand and return (`countAt_spec` states what the located binder is). For both the successful and the failing second demand, `public_count_pair_reached` proves `Covered` and `bornContract.Pre` at every ordinary request at every evaluator fuel, and `CellsBorn` on the exit heap at fuel 48. `public_count_after_property` orders three entries of the ordinary history of `X = { 5 }`, `count(X)`, `count(1)` at evaluator fuel 48 (`propertyThenCount`, `propertyRoot`): the count binder over cell 0, written `X`, on a one-cell heap (`countOfProperty`); the property-style read of the binding `X`, requested while cell 0 is evaluating and the property cache is empty (`readOfProperty`); and the first count binder over cell 1, written `1`, on a two-cell heap whose cache holds one entry (`countAfterProperty`). `countOfProperty_spec`, `readOfProperty_spec` and `countAfterProperty_spec` state what each located entry is. At that second binder it proves `bornContract.Pre`, `CellsBorn` and `ProbeFuel evalUnbounded` for every insertion length. It also proves `Covered` and `bornContract.Pre` at every request at every evaluator fuel, and `CellsBorn` on the exit heap at fuel 48. `BornPassTriple.lean`, `BornPassWrites.lean`, `BornPassSpecs.lean`, `BornPassBinder.lean`, `BornPassBounds.lean`, `BornPassHelpers.lean`, `BornPassBodies.lean` and `BornPassProduction.lean` (THE COMBINED PASS ON EVERY BODY; its label attributes are registered in `BornPassAttr.lean`): the combined triple over growth-monotone preconditions (`BornPass.CSound`: `BSound` given `GMono` of its precondition) with its combinators; state-carried predicates that pair each E-5 validity predicate in the state's heap with the activation bound at its recorded activations (`Bd`, `RV`, `ValidCtx`, the request table `BornPass.CallPre` / `BornPass.CallPost`); E-5's syntax-directed procedure run over that triple (`bp_tac`, with the lemma tables `bp_lemmas`, `bp_fwd` and `bp_spec` and the normal form `bp_simp`); one contract per evaluator operation and per callback (`…_spec`; `SpreadSpec`, `ClassifySpec`, `ProjectSpec`, `DemandSpec`, `EvSpec`, `WrittenSpec`, `RouteSpec`, `CapsSpec`, `ActivateSpec`, `ChannelsSpec`); the combined triple of each of the 48 request constructors that `Covered` does not include for every argument, for every argument (`EvalBody.…_sound`: the 42 it excludes and the 6 it includes for selected arguments), 46 from `bornContract.Rec` of the recursive answer and `evalCounted` and `evalSupplySpread` from `BoundedRec` and E-5's `addressContract.Rec`, the two contracts `bodyAt_of_bounds` supplies; `remaining_bounds` (the premise of `body_of_remaining_bounds`, by cases on the constructors of `EvalCall`); `bornContract_body` (`bornContract.Body`); `public_entries_reached` (every request of every public run, at every evaluator fuel, is entered with `bornContract.Pre`: a reached state, E-5's `CallPre` and `CallPreB`); `probed_address_live`; THE PUBLIC THEOREM `public_probe_fuelStable` and, for every fuel iterate as the probe's recursive answer, `public_probe_fuelStable_iterates`. `HeapInsertionConsumerExits.lean` and `HeapInsertionConsumerBodies.lean` prove `sim_consumer`, `consumer_after_bind` and the per-body lemmas, including `sim_evalReduceCounted` by induction over the input. The recursive answers must respect the same insertion site on callback projection, invocation and the states they return. `answers_bodies` proves `hbodies` on `BodyReach` (the request families of `ConsumerCalls` plus an argument view's cells, `consumerCalls_bodyReach`) from recursive answers on `BodyCalls`. `sim_argumentViewBuiltin_over_bodies` composes the view builtin, the supply and the selected cell demand. `consumer_after_bodies` discharges `consumer_after_bind`'s `hbodies` premise, and `consumer_after_bodies_framed` specializes it to `Framed ι.base ι.plan`. `consumer_after_bodies_born_framed` supplies `ProbeFuel` from `CellsBorn` for the production oracle or any fuel iterate. `HeapInsertionAlgorithmExecution.lean` (2026-12-08): THE `.Algorithm` EXECUTION at a cell other than the plan cell (`sim_executeAlgorithm`, `algorithmExecutionAt_of`): the callee and receiver records (`sim_setCallee` under `RecordClosed`, `sim_calleeCell`, `sim_receiverCell`), the receiver reads (`sim_invocationReceiverValue`, `sim_plannedReceiverValue`, `sim_decodeCallRef`), the planned callee read (`sim_plannedLinkCallable`) and the callee phase (`sim_calleeAlong_algorithm`), and the dispatch's name and origin through the link's receiver (`dispatchNameIn_embed`, and `dispatchOriginIn_embed` under `OriginAway`). The plan cell is separated by `Demanded` (`algorithmExecutionReached_of`). `consumer_after_bodies_demanded` and `consumer_after_bodies_born_demanded` discharge `.Algorithm` execution on a domain that keeps the plan cell demanded. `ReceiverAt` states safety at the reached receiver reads, and `receiverAt_of_valSafe` derives it from the receiver safety theorem of `HeapInsertionUnrecordedSites`. `FramedDemanded` has write and record closure, and `keeps_framedDemanded_of_hazardFree` gives preservation by a hazard-free production answer. `PlanAlgorithmBridge.lean`: the admissible domain `After D m v t`; the contract `InsertedOn` and, at ONE insertion, `InsertedAt` (`InsertedOn.at`, `InsertedAt.mono`), with its general shape `Simulates` (`insertedOn_iff_simulates`, `simulates_of_obliviousOn`); the transfer `simulates_fuel`, `simulates_production` from `BodySimulates` and `BodyKeeps`, and its insertion instance `BodyInserted` / `inserted_production`; the preservation predicates `Unrecorded` and `KeepsOn`; `production_frame`; the conclusion `Bridged` (the outcome equation AND `HeapInsertion.Inserted`); the bridges `algorithm_core_bridge`, `algorithm_bridge_dot`, `algorithm_bridge_grouped`, `algorithm_bridge_grouped_settled`, `algorithm_core_bridge_param`, `algorithm_bridge_dot_param`, `algorithm_bridge_grouped_param`; their finite-domain forms `algorithm_bridge_dot_at`, `algorithm_bridge_grouped_at`, `algorithm_bridge_dot_param_at`, `algorithm_bridge_grouped_param_at`; from an invariant, `algorithm_bridge_dot_of_invariant`, `algorithm_bridge_grouped_of_invariant`, `algorithm_bridge_dot_param_of_invariant`, `algorithm_bridge_grouped_param_of_invariant`; from the per-body obligations, `algorithm_bridge_dot_of_bodies`, `algorithm_bridge_grouped_of_bodies` over the scoped call domain `AlgorithmCalls`; why the self-reference is no admissible tail input, `self_reference_records_callee`, `tail_entry_not_self_reference`, `self_reference_breaks_frame_at_flight`; corollaries `Bridged.failure_exact`, `Bridged.addressFree_exact`, `Bridged.completes`. `PlanRouteBridge.lean` (route equations on completed runs): `invocationReceiverValue_eq`, `receiver_cell_reads_invocation_receiver`, `link_cell_keeps_its_evaluator`, `plannedReceiverValue_cell`, `plannedReceiverValue_param`, `plannedLinkCallable_eq`, `plannedCallee_eq`, `algorithm_callee_is_planned_callee`, `ordinaryCall_algorithm_is_production` (equality with the proof-local `algorithmPlanCall`, NOT with the ordinary evaluator), `algorithm_tail_name_origin`, `dot_algorithm_run`, `algorithm_of_value_run`, `link_call_run`. `AlgorithmProjection.lean`: `supplyCallee_link`, `supplyCallee_ordinary`, `supplyCallee_heap_core`, `supplyReceiver_ordinary`, `supplyReceiver_invocation`, `supplyReceiver_heap_core`, and for a parameter callee or receiver, the transport of its existing cell with no allocation and no role write, `supplyCallee_param_transports`, `supplyReceiver_param_transports`; since 2026-12-02 the link and its receiver cell are BORN with their role (`allocateNeedAs`), and the retired allocate-then-mark suppliers, frozen as `legacySupplyCallee` / `legacySupplyReceiver`, are EQUAL to them as computations (`legacySupplyCallee_eq`, `legacySupplyReceiver_eq`). `HeapInsertionCalleeRecords.lean` (WHICH BODIES WRITE A CALLEE RECORD): the interface `Records R W` of a heap relation (`refl`, `trans`, `push` of a cell without a callee record, `frame` for a write at one address that keeps the cell's suspension, VALUE state and callee record, `stateWrite` for the VALUE shell's write of a state other than `suspended`, `record` for the callee record of a cell that was an unrecorded written invocation at the computation's entry, at an address `W` permits) and the discipline `Disc R` (every entry heap related to the exit heap, on every outcome); the heap writes (`disc_allocateAs`, `disc_projectionStep`, `disc_setSupply`, `disc_setRoute`, `disc_receiverCell`, `disc_step`, and the one that records, `disc_calleeCell`, with its users `disc_decodeCallee`, `disc_execute` and `disc_invoke`); one theorem per evaluator body by the syntax-directed procedure of E-3 and E-18.3 (`EvalBody.…_disc`); every body given the permission at every address (`evalStep_disc`) and the bodies that need none (`recordsCallee`, `RecordFree`, `evalStep_disc_of_recordFree`); the transfer to every completed fuel run and every production operation (`evalFuel_disc`, `evalUnbounded_disc`); where two recording bodies write (`EvalBody.algorithmOfValue_disc_at`: at the plan the receiver VALUE names; `EvalBody.demandNeedRecursive_disc_at`: at the demanded cell, beside the planned callee read). `HeapInsertionInvariant.lean` (THE INVARIANT): the relation `RecKept` / `RecHeapKept W` and its instance of the interface; what it carries (`RecHeapKept.size_le`, `RecHeapKept.callee_kept`, `planCallees_of_recorded`, `unrecorded_of_recorded`, `frame_of_recorded`); `Framed` with `Framed.base_le`, `framed_of_needs`, `framed_of_recorded`, `framed_iff_unrecorded`, `framed_push`, `consumerAdmissible_framed` and `not_pushClosed_framed`; whole runs (`evalUnbounded_recorded`, `evalFuel_recorded`, `planCallees_production`, `keeps_planCallees_production`, `keeps_planCallees_fuel`, `base_le_production`, `callee_kept_production`, `framed_production_iff`, `keeps_framed_production`, `keeps_framed_fuel`); request entries (`run_congr_of_asks`, `guarded`, `recordedContract`, `recordedContract_body`, `history_recorded`, `history_planCallees`, `public_entries_planCallees`); per body (`FrameClosed`, `Keeping`, `stay`, `run_stay`, `keeps_of_recordFree`, `FramedH`, `framed_bodyKeepsAt`, `bodyKeeps_framed_iff`, `collection_dispatch_keeps`, `collection_recordFree`, `collection_bodyKeepsAt`, the collection fragments at the invariant `collection_bodyInsertedAt_framed` and `bind_bodyInsertedAt_born_framed`, `algorithmOfValue_unrecorded`, `demandNeedRecursive_unrecorded`, `framed_of_disc`); the bridges' premises (`receiverRead_recorded`, `tail_entries_planCallees`, `simulates_fuel_of_keeps`, `simulates_production_of_keeps`, `inserted_production_framed`); the invariant at a flight and at every request of every public run (`framed_at_flight`, `public_entries_framed`), and the four written forms of the bridge from an invariant at `P := Framed x.needs.size a` (`keeps_framed_receiverRead`, `keepsOn_framed_tail`, `algorithm_bridge_dot_framed`, `algorithm_bridge_grouped_framed`, `algorithm_bridge_dot_param_framed`, `algorithm_bridge_grouped_param_framed`). `HeapInsertionUnrecordedSites.lean` (2026-12-08, THE VALUE-LEVEL OBLIGATION AT THE DECODE SITES): `Vacuous` (a relation that claims nothing from a heap in which an unpermitted cell is still `suspended`), `Names`, `ValSafe` and its closure (`ValSafe.bind`, `ValSafe.map`, `ValSafe.bind_pure`, `ValSafe.withNestedMissingOutput`, `nested_runState`); the sites (`Disc.bind_safe`, `disc_decodeCallRef_bind`, `disc_step_shell`, `disc_decodeCallee_safe`, `disc_linkValue_safe`, `disc_linkCallable_safe`, `disc_metaLoopCaptureSourced_safe`, `valSafe_invocationReceiverValue`, `valSafe_plannedReceiverValue`); the 13 recording bodies, the user head, the planned callee read and the property-access helpers with no permission (`EvalBody.…_safe`, by `ur_tac`, which is `cr_tac` with the recording lemmas replaced by their safe forms); every body (`decodedArg?`, `evalStep_safe`); the relation `Protects plan` over `Unsuspended`, its instances of the interface and of `Vacuous`, and `unsuspended_of_active`; the hazards (`namesB`, `decodesArgB`, `answerNamesB`, `hazardB`, `HazardFree`, `hazardFreeAtB`, `hazardFree_of_hazardFreeAtB`); whole runs (`stop_false_of_avoiding`, `production_of_avoiding`, `avoiding_protects`, `replay_protects`, `production_protects`, `production_unrecorded`, `not_hazardFree_of_recorded`, `production_framed`, `keepsOn_unrecorded_production`, `keepsOn_unrecorded_tail`, `readTail`, `receiverRead_protects`, `receiverRead_unrecorded`).
* **Instances.** Every premise is kernel-proved; the run equations are proved propositionally by the proof-producing evaluator `cbv` over the production definitions, with the three standard axioms only and no replaced or twinned definition. `PlanAlgorithmBridgeInstances.lean`: `Five.bridge_dot`, `Five.bridge_grouped`, `Missing.bridge_dot`, `Missing.bridge_grouped`; the tail's obligations over a call reference on a reached flight, `Reference.tail_inserted`, `Reference.tail_keeps`, `Reference.tail_allocates`, `Reference.shifted_callee`, against `Reference.self_reference_breaks`, `Reference.self_reference_not_kept`. `PlanAlgorithmBridgeParameterInstances.lean`: both final parameter bridges on a reference-valued receiver in an own-parameter supply context. `PlanAlgorithmBridgeSourceInstances.lean`, `PlanAlgorithmBridgeSourceReceivers.lean`, `PlanAlgorithmBridgeSourceOutcomes.lean`, `PlanAlgorithmBridgeSourceEffects.lean`, `PlanAlgorithmBridgeSourceAncestor.lean`: the final theorems applied to GENUINE SOURCE PROGRAMS in both written forms, with declaration identities as `runResultM` assigns them and the plan supplied by production's own evaluation of the root row from the empty state: `Control` (the non-self-observing `R.Algorithm(0)`; `not_self` proves the plan cell's own reference is not the receiver's result), `Failure`, `CapturedCall`, `Alias`, `Effectful` (demanded twice, evaluated once), `AddressBearing`, `Ancestor` (a captured-ancestor parameter receiver).
* **Guards.** `PlanRouteBridgeGuards.lean`: `algorithmAt`, `tailAt`, `algorithmOutcomeAgrees`, `algorithmHeapDiffers` (permanent witness: from the SAME flight state for `R.Algorithm(0)` both return `(0, 1)`, and the plan side records its outer callee and has exactly two more need cells), `algorithmReceiverFailureAgrees`, `receiverCellAt`, `receiverMemoAt`, `paramReceiverAt`, `threeConsumers`, and § `SelfObservation`: `outcomeDiffers` (permanent witness, both written forms), `controlAgrees`, `pureReceiverAgrees`. `PlanAlgorithmBridgeGuards.lean`: `dotBridgeAt` / `groupedBridgeAt` (decidable premises, both contract instances and the conclusion on twenty-seven sources), `paramBridgeAt`, `algorithmHeapDiffersRelated`, `controlRelated`, `witnessViolatesBridge`, `pureControlOutsideRelation`, `tailContractSelfReferenceDiffers` (the tail contract asked of EVERY receiver value is false on the non-self-observing control), `selfReferenceNotAdmissible`. `InvocationRouteGuards.lean`: the D-3 heap guard (one `receiver`-marked and one `link`-marked cell, no supplied cell for the receiver). `HeapInsertionAllocationGuards.lean` exercises the shifted application. `HeapInsertionBinderExitsGuards.lean`: THE FUEL WITNESS, kernel-proved. A counter oracle advances the binding-context counter, which `embed` keeps, and answers row `x` first, then `y`. It meets both answer premises of `BodyInsertedAt`. By marking the collection or the control demand, the same oracle exhibits each direction of completion disagreement outside the selection (`only_production_incomplete`, `only_plan_incomplete`). Production's `count` probe misses at its heap's size 2 and the collection demand fails, while the plan side's probe at fuel 3 reaches the collector and binds the slice (`prod_outcome`, `plan_outcome`). The binder's fragment over every state of the domain therefore fails (`not_bodyInsertedAt`), at a state where the walk is not fuel-stable (`not_fuelStable`, `not_probeFuel`). The constant lookup to `y` settles (`settles_y`, `fuelStable_y`), while a constant lookup to `x` revisits cell 0 and misses at every fuel (`constant_cycle_never_settles`, `constant_cycle_misses`). Guards compare both sides of the retained slice for `count`, `first` and `last`, and production `evalFuel` on a `take` through `open` and `Box.A` with a nonempty shifted slice and a demanded control. Further guards cover the argument view bound and refused, the ordinary preparation, both missing-value refusals, the arity refusal, an incomplete demand and an incomplete probe hop (incomplete on both sides), and a failed hop (a miss). The module also checks the axiom footprints. `HeapInsertionProbeSettlesGuards.lean`: in whole programs `count` probes through one, two and three transparent references and through `Box.A`, and `first`, `last` and `take` through two, each answering through the retained slice; on every final heap each production hop descends, each walk answers the same with one and three more fuel than the heap's size, and the caller need tiers and caller-chain snapshots pass `bornB`. At reached binder entries, paired E-26 breakpoints confirm the exact hop counts and settlement within each entry heap. They also cover a zero-hop terminal miss on `count(1)`. The two-hop heap (cells 5, 4, then the collector at 3) binds the shifted slice on both sides of an insertion at bases 1, 4 and 6. Two states that are not born show what the premise excludes: production's hop climbs to a younger collector (`climb`) or loops on its own cell (`selfLoop`, a walk that misses at every fuel tried). A kernel example pins the empty heap: `EvalState.empty` is born and `ProbeFuel` holds there for every extra fuel at `countArgs 0`, while `ProbeSettles` is false; the compiled walk from its absent address misses at every fuel tried. `HeapInsertionCellsBornGuards.lean`: on the same public programs and on a builtin call of a forwarded parameter, an E-26 breakpoint at `evalResolvedCallCounted` with a collection builtin callee checks the decidable shadows of `builtin_call_binder_born`'s premises at the entry state (born cells, bounded stored data, and the activation bound of every argument and of the caller at every depth, `belowExpr`, `belowCtx`) and that forming the supply there leaves a born state with one more cell per fresh argument and none for a forwarded parameter (`atBuiltinCall`); a second breakpoint finds the binder entered in such a state over a cell of the heap (`atBornBinder`); `birthBoundsB` checks the source, caller and every recorded need tier in a candidate birth prefix. A synthetic source-only activation passes the caller-chain check and fails the birth check. No entry of these runs fails the birth and stored-data checks (`unreached`). `certifiedUpTo` checks whether changing the target reply's tag changes the observed counter. `public_prefix_target` proves that a difference requires a target in the certified prefix. The guards reach the first `count` binder on a bare expression, in a block with an enclosing-level lookup, after an arithmetic row, with a suspended property argument, behind the public row gate, and in the programs with one-, two- and three-hop probes and a forwarded parameter. They reject fuel zero and one on the one-hop path. On the block calling `take` they reach its consumer. On `twoCounts` they reach both binders, also under `firstUnchecked` and with a second slot whose demand fails (`failingSecond`). With the binder's body or the recursive VALUE demand taken out of the breakpoint's domain the second binder is no longer reached while the first still is (`certifiedWith`). No request of `twoCounts`, `literalCount`, `blockCount`, `nestedCount`, the forwarded collector or the gated count is outside `Covered`. The guards use two tags to identify the first uncovered request itself (`firstUncoveredIs`). In each of the one-, two-, three-hop and member-path `count` fixtures, a positive guard reaches the alias chase and the public replay finishes without an uncovered request. In `listCount`, the item demand reaches the list element slots. In `blockProperty`, a positive guard reaches the read of the exported `X` inside the binder's item demand; the access is not the first uncovered request, and the public replay finishes inside the covered domain with one published entry and no active key. `propertyThenCount` adds the row `count(1)`: the guards enter `countOfProperty`, `readOfProperty` and `countAfterProperty`, certify the second binder under `firstUncovered` and `firstUnchecked`, and lose it when the access is taken out of the breakpoint's domain. Further public fixtures exercise these reads inside the domain: a cache hit (`propertyTwice`), an admitted local-only read under a recorded activation (`localProperty`), an exported property that reads a local-only sibling inside its owner's call (`exportedReadsLocal`, until the owner decision of 2026-12-12 the refused local-only read `refusedRead` of a detached evaluation), a failing owner that publishes nothing and releases its key (`failingProperty`), and a patterned owner that binds the empty supply (`collectingProperty`). In `invokedProperty` the ordinary run requests the access as an invocation, and the certified prefix ends before it, at `evalSuppliedCallCounted` with a user callee over an empty supply. In `failingSecond`, a positive guard reaches the CALLABLE projection after the VALUE error, and the public replay finishes inside the covered domain. The comparison row in `blockComparison` reaches its link loop before the following count binder. The `first` and `take` fixtures reach their collection consumer before its binder. The module also checks the axiom footprints. `HeapInsertionConsumerExitsGuards.lean` compares completed maps and filters, nested and opaque values, retained slices, views, failures and folds over the insertion sites. `HeapInsertionConsumerBodiesGuards.lean` (2026-12-07), the evaluator bodies over one oracle on both sides of one inserted cell (base 1, plan 0). The positive guards give both outcomes and full final-state equality under `embed` by kernel reduction. The argument view of `F(7, 8*)` allocates the written argument's cell and the spread item's Ready cell at 2 and 3, on the plan side at 3 and 4, and a second view appends nothing (`view_*`). The composed view counts two cells and selects the first or last cell (`view_builtin_outcomes`, `view_builtin_states`). The VALUE demand of that call runs its `.call` route and dispatches over the shifted cells, and its memo answers a second demand (`demand_*`). A collector demands its elements (`collector_*`). The map and filter guards compare completed stages with a nested reference shifted at the same site. The reducer accessor reads a stage callback directly and an ordinary cell through CALLABLE projection (`callback_outcome`, `callback_state`). `reduce` over two items appends six cells on both sides (`reduce_*`). THE `.Algorithm` ROUTE AT THE PLAN CELL: both sides report the same refusal, but the plan side ends with 4 cells and `embed` of production's final state has 5 (`algorithm_outcome`, `algorithm_sizes`, `algorithm_unrelated`). Axiom footprints. `HeapInsertionAlgorithmExecutionGuards.lean` (2026-12-08) uses the same insertion and an oracle that reads a parameter receiver from the environment and passes the dispatch's origin into its result. A fresh `x.Algorithm(8)` at cell 2 relates outcomes and final states, and so does one whose link, receiver and receiver memo are already recorded, with its origin shifted (`fresh_*`, `recorded_*`). The demanded plan cell is a cycle on both sides (`plan_cycle_*`). A receiver VALUE naming the plan cell (`valsafe_*`) or a receiver memo naming it (`origin_*`) makes the outcomes differ. `origin_receiver_away` proves that the receiver read is safe in the memo witness. `unrestricted_safety_refuted` shows that production can return a protected reference from an arbitrary heap's memo. Resuspending the plan cell loses `Unsuspended` (`resuspend_*`). Axiom footprints. `HeapInsertionInvariantGuards.lean`: THE STATE-ONLY WITNESS, kernel-proved. `selfRec` changes no state, so it keeps every state predicate, and answers every VALUE demand with the reference of cell 0. On a two-cell heap inside `Framed 2 0` (cell 0 a written invocation on the call route with no callee record, cell 1 a link whose recorded receiver cell is cell 0) the body of `linkValue 1` returns that reference and records the callee of cell 0 (`witness_framed`, `linkValue_records`), so `BodyKeeps Q (Framed 2 0)` is false on every call domain holding that request (`bodyKeeps_framed_refuted`); under the same answer every record-free body keeps the invariant (`recordFree_keeps_under_selfRec`). An ordinary error returned in its entry state suffices for a suspended `.Algorithm` demand to record its own callee. This refutes `BodyKeeps Q (Framed 1 0)` whenever `Q` admits `demandNeedRecursive 0`, as `ConsumerCalls` requires (`bodyKeeps_demand_refuted`). The singleton domain of a binder arity refusal satisfies `BodyKeeps` for every state predicate (`bodyKeeps_refusedBinder`). WHOLE RUNS: on `R.Algorithm(0)`, `(R.Algorithm)(0)` and the captured-call, alias and address-bearing programs of the source instances, an E-26 breakpoint finds requests entered with a callee record on the heap (`recorded`) and none entered outside `PlanCallees` or with a record on a cell that is no written invocation (`unplanned`, `strayRecord`). The module also checks the decider on heaps that fail and pass, and the axiom footprints. `HeapInsertionUnrecordedSitesGuards.lean` (2026-12-08): HOSTILE ANSWERS, kernel-proved. `hostile` changes no state and answers every VALUE read with the reference of cell 0. From heaps where cell 0 is `evaluating` and unrecorded (`linkHeap_unsuspended`, `algHeap_unsuspended`), every decode site records the callee of cell 0: the link channels (`linkCallable_records`, `linkValue_records`), the planned callee read (`plannedLinkCallable_records`), the `.Algorithm` callee (`algorithmCalleeOf_records`), the loop setup at the arguments `applyBuiltinCounted` passes (`loopSetup_records`), and the arguments of `algorithmOfValue` and `Invoke` (`algorithmOfValue_records`, `invoke_records_evaluating`). The VALUE demand of a `suspended` `.algorithm`-route cell records its own callee and the same demand of the `evaluating` cell is `demandCycle` with no write (`demand_suspended_records`, `demand_evaluating_inert`); an answer naming another plan cell records there only (`linkCallable_elsewhere`). REACHABILITY, by the compiled evaluator: from the flight state of the self-observation witness, where the plan cell is `evaluating` and unrecorded, production records the plan cell's callee and the replay at its hazards stops, in both written forms and with pure and named receivers (`hazardReached`); isolated breakpoints witness argument decodes and each of the three answer kinds against a completed same-fuel baseline (`stopsAtKind`). The public `first(R.Arguments)` directly demands the suspended plan (`firstDemandsPlan`), and `Capture(R.Arguments*).Invoke()` enters `Invoke` with that cell still suspended and unrecorded (`invokeEntersSuspended`). On the two controls the replay completes and the plan cell stays unrecorded (`hazardFreeKept`). The module also checks the axiom footprints.
* **Premises.** The flight facts: the plan cell holds the written invocation with its `.algorithm` route recorded and its callee unrecorded. The receiver is no parameter, or it is one bound to a cell of the comparison state that holds the read VALUE after production's receiver read. Production selects the intrinsic: explicit, and derivable from the recorded route only where the probe is stable (`probe_param_stable`; a probe may mint a runtime identity). `AddressInvariant.Inv` at the comparison state (every production run preserves it). An ENTRY domain `E` holding the comparison state. THE CONTRACT `InsertedAt` for the invocation receiver read from `E`, with a newly inserted evaluating receiver cell for a non-parameter, or the bound parameter cell at its existing address for a parameter, and, for each receiver VALUE `v`, for `algorithmOfValue v` from the ADMISSIBLE tail entries `After E read v` only, using the completed receiver cell for a non-parameter or the original parameter cell for a parameter. THE PRESERVATION obligation `KeepsOn … (Unrecorded a)` for both computations: it gives `Frame` at production's final state and is what self-observation violates. `PlanCallees` (a recorded callee belongs to a plan cell) at the tail entries. Completion of the PRODUCTION side only. ESTABLISHED by the kernel on the instance states and decided by the compiled evaluator on the guard states. NOT established for production in general: the contract, the preservation obligation and `PlanCallees`. The binder's fragment (`HeapInsertionBinderExits.bind_bodyInsertedAt`) selects the states where production's probe is fuel-stable (`ProbeFuel`). It takes the recursive answers `BodyInsertedAt` supplies, the call's requests in the domain (`BinderCalls`: the collection demand, each strictly demanded control and, for a probing builtin, the probe's reference reads `ProbeCalls`) and `base ≤ size` under `P`. The fuel selection cannot be dropped (`HeapInsertionBinderExitsGuards.not_bodyInsertedAt`). It holds on every born state for every recursive evaluator that keeps the static and keeping contracts, every fuel iterate and production included (`HeapInsertionProbeSettles.bind_bodyInsertedAt_born`, `bind_bodyInsertedAt_production`). `HeapInsertionCellsBorn.builtin_call_binder_born` takes a reached entry state of the call (`Reached`: E-5's `Inv`, `CellsBorn` and stored data bounded by the recorded activations), E-5's `CallPre` of the call, the activation bound of its arguments and caller, a collection builtin and arguments without a spread; nothing of the binder's state or outcome. The `…_keeps` theorems take the same entry facts as `bornContract.Pre` and an answer that keeps `bornContract` (`Contract.Rec`). `receiverCell_bsound` takes a reached state only; `calleeCell_bsound` a route classifier that keeps the contract (`ClassifyB`; the evaluator's own does under `Contract.Rec`, `classifyB_rec`); `aliasBindingCell_bsound` a using context valid in the heap and a bounded alias, row and context. `public_entries_inv` has no premise. For the public `count(arg)` family, `public_count_written` requires a received argument with no activated host level, acceptance of the identified program, and an identified argument whose outer constructor is neither a parameter nor a spread. The exact binder entry is proved at every root evaluator fuel of at least 15. `public_count_literal` and `public_count_forwarded` have no replay, activation or heap premise. The forwarding proof identifies both ordinary-history entries at root fuel 48, with the original collector at address zero. `public_count_pair` starts from the empty public run with arbitrary root-row facts and takes no replay or heap premise. At fuel 48 it locates the arity-correct binders at address 0 on a one-cell heap and address 1 on a two-cell heap. The failing run keeps both cells. Both the returned error and the second cell’s memo have `divByZero` as their innermost cause. For every evaluator fuel, each reached probing binder satisfies `ProbeFuel evalUnbounded` for every insertion length. The general helper `entrySettles_allFuel` requires one completed observation with the `exhaustedBinder` breakpoint. `public_count_pair` discharges that premise by kernel reduction for both programs. `public_prefix_probeFuel` starts at the empty state with the actual root-row inputs. Its ordinary-history prefix includes the first uncovered request at every evaluator fuel. Every collection binder in that prefix has `ProbeFuel evalUnbounded` for all insertion lengths, including on an incomplete run. Every collection binder and recursive VALUE demand belongs to `Covered`. A recursive request made during the probe or item demand can still end the prefix. `demandNeedRecursive_keeps` and `bindSequenceBuiltinArguments_keeps` take `bornContract.Pre` at the request and an answer that keeps `bornContract`. Neither restricts the address, the cell, the builtin, the metadata or the supply, and neither assumes a successful probe or demand. `covered_run_pre` takes one completed E-26 replay under a breakpoint that passes only covered requests. `prefix_target` takes two tagged runs with different answers. `public_count_pair_born` discharges both by kernel reduction under `firstUnchecked` and takes no replay, birth or `bornContract.Body` premise. At fuel 48 each arity-correct binder, the first at address 0 on a one-cell heap and the second at address 1 on a two-cell heap, is entered inside `bornContract`, so `CellsBorn` holds there and `ProbeFuel evalUnbounded` follows for every insertion length. `public_count_pair_reached` also covers every request at every evaluator fuel for the division-by-zero variant. For both variants the heap returned at fuel 48 satisfies `CellsBorn`. `public_count_after_property` takes arbitrary root-row inputs and no replay, birth or `bornContract.Body` premise. Its kernel reductions at evaluator fuel 48 are the completed ordinary run, the completed replay under `firstUnchecked`, the replay that stops at `countAfterProperty`, and two tagged runs: one reaches `readOfProperty` before `countAfterProperty` can fire, the other reaches `countOfProperty` before `readOfProperty` can. `public_prefix_builtin_calls` takes a collection builtin's call in that prefix over arguments without a spread. Its supply formation refuses, or its dispatch reaches the binder in a born state, whichever builtin it is. `public_consumer_binder` starts at any collection consumer in the prefix after supply formation, including a consumer reached through spreads. With at least two units of evaluator fuel at the consumer, the binder is an entry of that public history one unit lower, in the same born state with `ProbeFuel evalUnbounded` for every insertion length. The consumer may be the first uncovered request. `public_probe_boundary` covers every addressed collection binder in the entire history. Its starting address `a` is live. If all original inspections hop, one of the first `a + 1` hops goes from `x ≤ a` to `y ≥ x`, and the suspension at `x` already violates `BornSusp` in the entry heap. For an arity-correct addressed public probe, `public_probeFuel_iff_bounded` proves stability for all insertion lengths exactly when every positive residual walk through `t.needs.size` inspections returns `(.ok none, t)`. Here `t` is the state after the original bound of successful hops. Earlier settlement makes the residual condition vacuous. The equivalence applies after an uncovered request and requires neither a born heap nor a completed replay. `public_binders_probeFuel` extends fuel stability to the entire history from `bornContract.Body`, and `body_of_remaining_bounds` reduces that premise to birth and scope bounds on bodies outside `Covered`. `BornPass.remaining_bounds` proves those bounds for every recursive answer that meets the two contracts `bodyAt_of_bounds` supplies, so `BornPass.bornContract_body` has no premise. `BornPass.public_entries_reached` and `BornPass.public_probe_fuelStable` take a program and its root-row inputs and nothing else: no `bornContract.Body`, no `CellsBorn` at a binder, no completed replay and no membership in `Covered`. They start at `EvalState.empty` and range over every entry of the ordinary history (the breakpoint that never stops) at every evaluator fuel; the other disjunct is a wrapper refusal, which makes no request. The binder conditions of `public_probe_fuelStable` are those of `ProbeFuel`: the builtin reads a retained collector and the first collection item has a cell `a`. Arity is not assumed, so a binder that refuses its arity is included. Its conclusion is that `a` is a cell of the entry heap, that `EvalBody.retainedCellSlice? evalUnbounded` from `a` settles within the entry heap's size (`Settles`), and that it returns the same answer and the same full exit state at that size and at every larger fuel (`FuelStable` for every `k`). `public_probe_fuelStable_iterates` states settlement and stability for `evalFuel d` as the probe's recursive answer, for every `d`. The statement is at binder entries. The same walk in `EvalBody.writtenCollectorSlice?` (an index receiver and a written spread) starts inside a body, from a state the pass proves reached; no separate public theorem states its stability there. `BornPassProduction.lean` checks the axiom footprints of `bornContract_body` and `public_probe_fuelStable`. The whole-run theorems of `HeapInsertionInvariant` (`evalUnbounded_recorded`, `evalFuel_recorded`, `planCallees_production`, `base_le_production`, `callee_kept_production`, `history_recorded`, `public_entries_planCallees`) take no premise: `evalFuel_recorded` a completed run, `history_recorded` any entry state, the public theorem the empty state. `keeps_framed_production` and `keeps_framed_fuel` take the preservation of `Unrecorded plan` by the same run from the invariant, and nothing else. `tail_entries_planCallees` takes `PlanCallees` on the entry domain. `keeps_of_recordFree` and `framed_bodyKeepsAt` are CONDITIONAL per-body statements: they take a request of `RecordFree` and recursive answers that keep the predicate on EVERY call, in `Keeps`' form, where an incomplete answer is unconstrained; the premise on recursive answers remains open for production. For the domain-relative `BodyKeeps Q`, `bodyKeeps_framed_iff` reduces the obligation to the other request types in `Q` when the record-free bodies of `Q` issue only requests in `Q` from the invariant. The collection arm of `applyBuiltinCounted` needs preservation only for its consumer answer (`collection_dispatch_keeps`). `EvalBody.algorithmOfValue_disc_at` and `EvalBody.demandNeedRecursive_disc_at`, with `algorithmOfValue_unrecorded` and `demandNeedRecursive_unrecorded`, take recursive answers that are disciplined from EVERY state and on every outcome, a receiver value other than the plan cell's reference or a demanded address other than the plan cell, and for the demand the same discipline of the planned callee read `EvalBody.plannedLinkCallable`. `collection_bodyInsertedAt_framed` takes the call domain (`BinderCalls`, `ConsumerCalls`, the binder request) and, for the binder, the fuel selection `ProbeFuel`; `bind_bodyInsertedAt_born_framed` replaces that selection by `CellsBorn` at the evaluator's own answers. `inserted_production_framed` takes `BodyInserted Q (Framed base plan)` and the preservation of `Unrecorded plan` from the invariant by every fuel run of `Q`. `framed_at_flight` takes a cell without a callee record and `PlanCallees` at its state; `public_entries_framed` takes nothing. The bridges at the invariant (`algorithm_bridge_*_framed`) keep every premise of the forms from an invariant except `P` at the comparison state, `P → Frame` and `P → PlanCallees`, which `PlanCallees` at the comparison state discharges, and they take the two keeping premises as the preservation of `Unrecorded a` (`kread`, `ktail`); the contract (`cread`, `ctail`), the flight facts, `AddressInvariant.Inv` and production's completion remain. In `HeapInsertionUnrecordedSites`, `evalStep_safe` takes the recursive answers' discipline, the three `ValSafe` answer premises and `Names` of the decoded argument, and nothing about the state; `production_protects` takes `HazardFree plan c s` whenever production completes; `production_unrecorded` and `production_framed` add `Unsuspended plan` and `Unrecorded plan` (respectively `Framed base plan`) at the entry state; `receiverRead_unrecorded` takes hazard-freedom of the probe from the entry state and of the value read from the probe's exit state; `keepsOn_unrecorded_tail` takes the three facts on its domain. These discharge `kread` and `ktail` wherever the flight's runs are hazard-free and the plan cell is demanded.
* **Open.** The production discharge of the contract: the per-body obligations `BodyInserted Q P` beside `BodyObliviousOn Q P a` in ONE per-body pass under the invariant `P`, and the preservation of `P` on production runs. `P` is stated: `HeapInsertionInvariant.Framed base plan` implies `Frame` and `PlanCallees` by definition, and every production operation keeps `PlanCallees` and the base bound (`planCallees_production`, `base_le_production`). What remains of its preservation is `Unrecorded plan` (`keeps_framed_production`). The 67 record-free bodies keep it whenever their recursive answers do. The 13 others reach `NeedPlan.calleeCell`: the link decoder's users `linkValue` and `linkCallable`; the intrinsic `algorithmOfValue` and `algorithmCalleeOf`; plan execution in `demandNeedRecursive` and `invokeCallReferenceValue`; the loop setup of `applyBuiltinCounted` (through `NeedPlan.loopCalleeCell`, which records by `NeedPlan.deferredCalleeCell` when the step's route waits for its first iteration); and the bodies that run the binder's VALUE channel, which is the VALUE demand shell itself (`evalNeedUserSupply`, `evalNeedFamilySupply`, `runNeedStepSlots`, `runNeedWhileRound`, `evalZeroArgumentDemandOutputCounted`, `evalZeroArgPropertyAccessCounted`). Their record targets are of three kinds. (a) The cell a VALUE demand executes, on the `.Algorithm` route of a written invocation: the demanded address. A demand of the plan cell itself writes nothing while that cell is `evaluating` (`NeedControl.Production.evaluating_cycle`), a mark every production operation keeps (E-18.3) but which `Framed` does not hold. (b) The plan named by the call's own argument: the receiver VALUE of `algorithmOfValue` and the reference `invokeCallReferenceValue` invokes, which has no completion shell. Over the plan cell's own reference the intrinsic does record (`self_reference_records_callee`), so the bridges' preservation obligation admits no completing tail entry of that value (`tail_entry_not_self_reference`); that the receiver read never returns it is asked by that obligation, not proved. (c) The plan named by a value a recursive answer returns: the link's receiver VALUE in `NeedLink.decodeCallee` and `EvalBody.plannedLinkCallable`, the invocation receiver read in `algorithmCalleeOf`, the adapter read of the loop setup. An answer can return the protected reference while preserving every state predicate. `HeapInsertionInvariantGuards.bodyKeeps_framed_refuted` refutes `BodyKeeps Q (Framed 2 0)` for domains admitting `linkValue 1`. The three kinds are discharged per body with no permission at any given address (`HeapInsertionUnrecordedSites.evalStep_safe`: (a) through `Vacuous`, which `Protects plan` satisfies once the plan cell has been demanded, (b) and (c) from the `Names` and `ValSafe` premises), and at the plan cell for every production run that meets no hazard from a demanded plan cell (`production_unrecorded`). Open: that a flight's run meets no hazard, i.e. that no request returns or decodes the plan's own reference (minted only by `NeedPlan.reference`; the self-observation witness reaches it), and, for the case covered by this theorem, that an invoke-triggered flight starts with the plan cell already demanded (E-18.3, E-18.4). A fresh invoke can enter with the plan cell still suspended (`invokeEntersSuspended`); a suspended VALUE shell is therefore outside this proof. The transfer therefore takes its keeping premise at fuel level (`inserted_production_framed`). For E-33, agreement on retained probes still requires stable fuel and state preservation. `probeMisses_inserted` establishes both misses when the builtin skips the probe, the item has no address, or the addressed cell is absent or inert. The binder body is discharged on every exit, with completion in both directions, from the states where production's retained-collector probe is fuel-stable (`HeapInsertionBinderExits.bind_bodyInsertedAt`). The exits are the retained slice, view and complete input. From every born state that probe is fuel-stable for every extra fuel, for every fuel iterate and production (`HeapInsertionProbeSettles.probeFuel_of_born`), so the plan side's larger fuel never changes its answer under the unchanged evaluator rule. From a live starting cell of a born state it also settles within the heap's size (`settles_of_born_live`). An absent address takes one inspection, so every address settles on a nonempty born heap (`settles_of_born_nonempty`). On the empty heap the probe is fuel-stable and never settled (`not_settles_zero`). At every reached collection binder that probes an addressed item in a public run, the production walk settles within the entry heap size `N`. For every `k`, the probes at `N` and `N + k` return the same answer and full exit state (`BornPass.public_probe_fuelStable`). `distinguishes_iff` gives the exact condition at the first uninspected address for a state outside a public run. The whole-run invariant is `CellsBorn`. Existing cells stay born across production requests. For cells newly allocated during a request, `cellsBorn_push` and `bornSusp_fresh` require the caller's and snapshots' need tiers to fit the pre-push heap and the source and caller to refer only to activations already recorded. `HeapInsertionCellsBorn` supplies the first pair at every request of every public run (`public_entries_inv`: E-5's `Inv` and `CallPre` at each entry), proves all four at the push of every direct allocation of a suspended expression from its enclosing operation's inputs (the supply formation of a call, a list literal's elements, a link's receiver, a plan's callee link, a stage's callback and an alias's binding cell), and carries `CellsBorn` from a builtin call over written arguments to its binder (`builtin_call_binder_born`). The remaining bodies establish birth at their own writes, preserve stored scope bounds and bound their recursive inputs and results in `BornPassBodies.lean`, by E-5's procedure over the combined triple. `Covered` includes both public root requests, prepared algorithm output and its row loop, the dispatch of every counted expression but an index, `DirectZero` heads (including a single empty collecting binding), callee resolution, both lexical lookups on every route (a miss in the current owner reaches the enclosing levels and the opens), the alias-target wrappers, the full alias chase and runtime alias step, the callable, written and structural-member projections, the parameter-callable projection, the call's alias normalization, the user arm of the supplied dispatch over a nonempty supply, the binding context and invocation of a `PlainUserHead`, the unary, binary and comparison operators up to the link loop, the count consumer, the zero-argument property access on every branch of a read and of an invocation (`evalZeroArgPropertyAccessCounted_keeps`), collection-item demand including the failed-demand alias projection (`demandSequenceBuiltinCallItemValue_keeps`), and each route of a supplied expression’s VALUE read (`evalSuppliedAt_keeps`). The certified prefix of the prefix theorems ends at a public run's first request outside `Covered`; `BornPass.public_entries_reached` certifies the entire history. `Covered` also includes the recursive VALUE demand of every cell (`demandNeedRecursive_keeps`) and every collection binder (`bindSequenceBuiltinArguments_keeps`). In `{ count(1), count(2) }` no request is outside `Covered`, and `public_count_pair_born` carries `CellsBorn` to the second binder through the first binder's execution. `public_count_pair` independently proves fuel stability for both binders from settled walks. In `{ count(1), count(1 / 0) }`, the second binder's item demand reaches `projectNeedCallable` after the VALUE error. That request and the rest of the run preserve the contract (`public_count_pair_reached`). In `X = { 5 }`, `count(X)`, `count(1)` the first binder's item demand reads `X` through the property access and no request is outside `Covered`. `public_count_after_property` carries `CellsBorn` through that read and its publication to the second binder, which the ordinary history enters after the read. Of the constructors of `EvalCall`, `Covered` includes 32 for every argument, 6 for selected arguments and 43 for none. Its boundaries include a user invocation with an inspecting or repeated head (`evalNeedUserSupply`, including the channels of `bindNeedPatterns`), the dispatch of a user callee over an empty supply (`evalSuppliedCallCounted`, which reads the origin's binding and requests the property access as an invocation), a list literal's element slots (`evalExplicitSequenceValueExprSlots`), a comparison's link loop (`evalComparisonLinksCounted`), sequence construction, a spread or a dot call, an index expression (`evalCounted (.index receiver selectors)`, whose written-collector lookup precedes selector supply and deferred demands), and an accepted nonempty zero-argument head outside `DirectZero`, which reaches `bindNeedPatterns` on the empty supply. That binder is proved for every head (`emptySupply_bsound`); the requests that reach it there are outside `Covered`. The consumer of a collection builtin other than `count` is outside `Covered` too. The callee-link and receiver allocations are established on the plan execution of the recursive VALUE demand. The cell's CALLABLE projection establishes the precondition of its recursive `linkCallable` request. The combined pass proves the 48 constructors that `Covered` does not include for every argument, each for every argument (`BornPass.remaining_bounds`), among them the allocation-time bounds inside `linkValue` and `linkCallable` and the callback's bounds at its consumer (`EvalBody.linkValue_sound`, `EvalBody.linkCallable_sound`, `EvalBody.applyBuiltinCountedSequence_sound`). So `bornContract.Body` holds (`BornPass.bornContract_body`): every request of every public run is entered in a reached state (`BornPass.public_entries_reached`) and every binder's probe is fuel-stable for every insertion length (`BornPass.public_probe_fuelStable`). The fresh and forwarded public `count` paths above have independent entry proofs. E-37's `BodyMinted` constrains mint worlds at request endpoints. It supplies no birth bound at intervening pushes. The binder insertion proof also needs `base ≤ size`, which holds for `Framed base plan` (`Framed.base_le`). The consumer cases require agreement on the requests the selected arm makes. These include the binder, view reads, direct collector demands, algorithm control projection and the whole ordered callback sequence, including exact failure contexts. No private-path domain remains. For `reduce` they also include `demandSequenceBuiltinCallItemValue` for the initial value, `expectPreparedSequenceBuiltinAlgorithmSuffixArg` at control 0 for the step, and `evalReduceCounted` for the fold. Over `embed` those body obligations are discharged (2026-12-07, `HeapInsertionConsumerBodies.answers_bodies`, `consumer_after_bodies`), with narrower premises remaining. (i) THE `.Algorithm` ROUTE'S EXECUTION (`AlgorithmExecution`): the premise applies to states of `P` reached by successful `.algorithm` route selection for the actual suspended call shape after its demand cell is marked evaluating (`EvaluatingSuspension`, `After`). Execution can read or record the protected plan's callee through the executed plan or the decoded link receiver VALUE (record targets (a) and (c) above, `HeapInsertionConsumerBodiesGuards.algorithm_unrelated`). The bodies ask it only at a cell a demand from `P` reads `suspended` (`AlgorithmExecutionReached`). Since 2026-12-08 `HeapInsertionAlgorithmExecution` proves it at every such cell but the plan cell (`algorithmExecutionAt_of`). There the callee and receiver records are production's, shifted: the route classification keeps the cell a written invocation because completed answers keep every suspension (`hrecs`; production: `evalUnbounded_recorded`, `evalFuel_recorded`). The decoded plan stays away from the plan cell at the receiver read reached through the callee and receiver records (`ReceiverAt`, `sim_plannedLinkCallable`). `receiverAt_of_valSafe` gives this premise for safe answers via `HeapInsertionUnrecordedSites.valSafe_plannedReceiverValue`. The plan cell is separated by its evaluating mark: with `Unsuspended plan` in `P` a demand of it is the cycle refusal or its memo and executes nothing (`algorithmExecutionReached_of`). `WriteClosed.frame` admits only writes that never return a cell to `suspended`, which every body write meets; the unrestricted clause fails (`HeapInsertionAlgorithmExecutionGuards.resuspend_undemanded`). `consumer_after_bodies_demanded` removes the execution premise of `consumer_after_bodies` on domains closed under its writes and the non-plan callee record that keep the plan cell demanded. `FramedDemanded` (`Framed` and `Unsuspended plan`) has those closure facts. A narrower invariant can restrict the family of flights whose receiver and origin reads need checking. `consumer_after_bodies_born_demanded` discharges `hrecs` and `ProbeFuel` for the evaluator's own answers. The remaining production conditions are receiver safety on reached reads, safety of the dispatch's origin read (`OriginAt`), and a demanded plan cell at entry. The dispatch reads the receiver's completed memo. Even a safe parameter receiver VALUE can coexist with a memo naming the plan cell (`origin_receiver_away`, `origin_unrelated`). E-18.3's evaluating mark supplies the entry condition at a demand-triggered flight. A fresh invoke can enter before the mark. (ii) On `BodyCalls` and the binder's request domain, `hrec` requires agreement of fuel exhaustion in both directions. On completion, errors agree, successful values are mapped by `shiftRet`, and the plan-side final state equals `embed` of production's final state. `hkeep` requires `P` on that production exit. (iii) `WriteClosed P`, discharged for `Framed`. Each proved simulation includes production's preservation of `P` (`KeepsOn`) under its recursive answer premises. At `Framed`, `framed_bodyKeepsAt` supplies keeping from keeping answers alone for the five record-free request families: both view operations, item demand, suffix selection and the fold. A domain containing the protected VALUE demand can fail the closed-domain `BodyKeeps` obligation (`bodyKeeps_demand_refuted`). `BodyObliviousOn` remains open. `CellsBorn` holds at every request entry of every public run (`BornPass.public_entries_reached`), and the probes' fuel stability follows from it. None of this is a completed prerequisite for the META-free theorem.

### E-18.12 The static exposure model (F1)

* **Claim.** A STATIC MODEL of the input domain, stated as decidable predicates of a program expression and never as an evaluator check: `SourceDomain` is `paramsBound` (every `.param` is bound by an enclosing parameter list or clause binder) and `exposureFull` (complete static member exposure over a route inventory of the evaluator's static selections). The inventory: a name by the full lookup (direct chain, then the prelude, then the opens level by level; providers deduplicated by the resolved declaration's static key, normalized through transparent references; one provider selects, two or more select nothing and stop, a failing target fails the level); a dotted path with that head, each receiver through its structure (a transparent reference's target resolved in the reference's own scope by the full lookup), a selected member charging only itself, and an edge selecting nothing charging its receiver and, only where it can dispatch to it, its stored lexical fallback (*A stored dot fallback*, below); open targets resolved direct-lexically with public steps through `openStructure`; a loaded module cut at the prelude; runtime-only routes contributing nothing. A selection returns the trail of access checks, including intermediate members, transparent-reference target walks and consulted open levels. Each check counts at its site. Checks impossible there contribute no requirement, and an unresolved or runtime end keeps the checks already made. The receiver's value and lexical fallback are charged where the edge requires them. The required metadata may conservatively cover more reads than the model finds (a post-fixed point). A loaded module is compared by its canonical declaration token, a shared declaration by its normalized declaration and its identified declaring levels; a module-rooted alias's chain is cut at the module, and one shared declaration under one declaring scope is one provider outside a module too. A repeated alias key denotes production's cycle refusal, or the runtime route while classifying an `.Algorithm` row; fuel exhaustion is `stuck` and fails the member's check. F1 closed on the original route grid and its declared-copy comparison. The two fixed self-check over-charges and the model's stricter verdict on one of them are in that grid's ratchet. The extension and module dimensions below have separate results.
* **The exposure judgment (Q-59, owner decision 2026-12-01; NORMATIVE for elaborated source).** EXECUTABLE SPECIFICATION: `deriveExposure` derives, for each declared member of an elaborated program — reached by an output row or not — exactly which enclosing parameter or clause-binder bindings it requires, each a name and an owner depth from the member's declaring level, from the program with every exposure field erased (the dependencies' included). It is the least classification closed under the rule's selection model (`ruleMode`), including the eager own-open charge of E-18 I25, the prelude-rooted inline targets and the applicable prelude declarations, computed by rounds from the empty classification (`mapExpr deriveRule`), each member recomputed from the previous round's metadata, so a selected member contributes the requirements derived for it. A stuck selection, a fixed point the rule's closure refuses, or the round bound (members × (binder occurrences + 1) + 2) reached first is INCOMPLETE, never "requires nothing"; a host-wired parent scope is outside the judgment. `exposureAgrees` compares a tree's carried classification with the derived one per declaration: the exported or local-only verdict, the names and the owner positions. The C# front end must publish the same classification; both evaluators still enforce the metadata they receive, and a host-built annotated tree is evaluated as supplied. `exposureFull` keeps its meaning (a post-fixed point that admits extra requirements) for the theorems stated over it.
* **A stored dot fallback (owner decision of 2026-12-24, extended 2026-12-26; applied here on 2026-12-27).** EXECUTABLE RULE: a dot edge keeps the lexical fallback elaboration stored on it, and `dotRequirements` counts it exactly where the edge can dispatch to it, the route decision of `selectDotEdge` over the static walk's outcome. A certain or possible miss counts it only when `DotMiss.ofName` is the extension. A walk that production refuses (`Sel.refused`) counts no fallback at the refused step or above it. Two failures have that outcome: a step of a value path whose receiver declares the member only inside its clause branches, and a head that two providers of one open level offer. An undecided walk (`stuck`) stays incomplete whatever the name. Until this change every edge that selected nothing counted its receiver and its fallback. The judgment therefore classified `V` in `F(string) = { public V = 1.string ⏎ 0 }` as local-only and refused `F.V`, a read C# accepts and runs.
* **Lemmas on a stored dot fallback**, about the live collector (`KatLangArityLaws/DotFallbackExposure.lean`), at every mode with `full`. An intrinsic name gives the same requirements and the same completeness flag for any two stored fallbacks of equal selection weight (`collectExpr_dot_intrinsic`; a stored name weighs nothing). A refused edge requires what its receiver and its written arguments require (`collectExpr_dot_refused`), and a refusal on an argumentless edge persists through further argumentless edges (`dottedRequirements_refused_above`, by `walks_settle`: more fuel keeps a decided outcome), so the chain requires exactly what the receiver of the refused step requires (`collectExpr_edgesAbove_refused`). A transparent reference to a refused path refuses every path that steps through it (`walkSteps_refused_reference`). A possible extension keeps its fallback's requirements (`collectExpr_dot_extension`), and an undecided edge makes its reader incomplete (`collectExpr_dot_stuck`). Without `full`, the direct-lexical and deep fragments charge every edge as before (`collectExpr_dot_fragment`). `walkSteps_missing_route` ties the walk's last step to the answer of `selectDotEdge`, and `walkSteps_refused_of_branchOnly` shows that a path the never-passing judgment reports as branch-only is refused in the collector too. NOT PROVED: that the algorithm the walk located is the one the evaluator resolves at that step. This is the agreement of the parallel model assumed below, and `walkSteps_missing_route` starts from the located algorithm.
* **Witnesses of a stored dot fallback.** `CoreTests/ExposureJudgment.lean` (*A stored dot fallback counts exactly when its edge can dispatch to it*) states bindings, classifications, refusals and runs for the seven programs of the decision and their controls. `ExposureJudgmentTests` pins the same trees to C# elaboration and checks C#'s classification, refusal spans and results. Two hand-changed classifications fail `exposureAgrees`. `exposureFull` admits one of them, so it does not establish a classification. 36 of these guards fail over the former rule. `impossibleCheck` records a boundary that did not change: a declared member whose access check can never pass still wins structural selection. The edge above it counts its extension for static exposure, and the failed access check stops lookup at the selected member. EFFECT ON THE DOMAIN: `exposureFull`, and so `SourceDomain`, now also admits a tree that exports a member whose only enclosing read is an unreachable fallback. The theorems stated over them keep their hypotheses. The dated counts below were measured under the rule of their date.
* **Declarations.** `lean/KatLang.lean` § Static exposure, namespace `NavigationSourceDomain` (moved there from `NavigationSourceDomain.lean` on 2026-12-01 with unchanged names; `Mode` gained the `eager` flag): the KatLang entry points `deriveExposure` and `deriveUnitExposure`, `deriveErasedExposure`, `deriveExposureRounds`, `derivedExposures`, `memberExposures`, `MemberExposure`, `exposureAgrees`, `eraseExposure`, `ruleMode`, `exposureRuleClosed`, `eagerOpenRequirements`, `mapExpr`, `deriveRule`; the theorems `deriveExposure_eq_of_erase_eq` (two trees whose erased forms are equal have the same derivation) and `deriveExposure_admitted` (a completed derivation satisfies `exposureRuleClosed` in that prelude); `paramsBound`, `exposureFull`; `Sel` (`found`/`miss`/`refused`/`runtime`/`stuck`), `dottedRequirements`, `dotRequirements`, `Walk`, `structureOf`, `walkPath`, `walkSteps`, `openedAt`, `openProvider`, `memberOf`, `Hit`, `trailRequirements`, `Located.within`, `Sel.within`, `Located.providerKey`, `declaringScope`, `Located.ownScope`, `selFuel`. `NavigationSourceDomain.lean` keeps `SourceDomain` and the theorems `reqAlg_paramRow` and `declared_paramRow` (both take `hroot`: the alias is no module root); the earlier fragments `exposureComplete`, `SourceLike`, `exposureDeep`, `DeepSourceLike` remain as definitions. The direct lexical fragment omits dotted and opened selections. The deep restriction excludes the two anchored witnesses and 17 programs in the original corpus measurement, including source the front end accepts. Its sufficiency was never proved. Guards `NavigationSourceDomainGuards.lean` (the exposure verdicts are decided by the kernel, `decide +kernel`; the reached states of `OutsideContainer` and `EscapedContainer` are proved by `cbv`; the selections and the production outcomes are `#guard` evaluations): `HostBuilt`, `ExposureFragment`, `OpenedFragment`, `FrontEnd`, `OutsideContainer`, `EscapedContainer` (`reached_member_is_owned`, `source_navigation_is_reread`: under the anchoring both programs reach an owned member and the second is re-read without allocating), `SelectionGaps` (`duplicate_opened_exported_refused`, `opened_receiver_exported_refused`, `long_chain_exported_refused`, `longChain_is_source`), `SelectionRoutes`, `AccessChecks` (eleven source trees admitted, including `runtimeReferenceOpen_sourceDomain`, and seven counterfactual trees refused, including `intermediateCorrupt`), `CheckSites`, `ModuleProviders`, `ReferenceRootCut` (`moduleRoot_paramRow_requires_nothing`, `carrierMember`, `carrierRow`), `SharedProviders` (`openBlockAndNamedHolder`). Since the owner decision of 2026-12-12 (E-22) a host-built copy whose reader is a PROPERTY marked exported is calculated through its own chain, which inherits nothing from its reader: inside the owner's call the copies the model refuses answer (`5`, `7`) and the admitted two-provider controls reach the ambiguity (`ambiguousX`); an outside read of the copy without the requirement is refused at the open walk's check of `Lib.Sub` (`refusesSub`), because its key is the run's and the owner's chain there is static. A copy whose mis-marked member is a REFERENCE answers too (`rowReadsHolder`, `carrierRowOrdinary`): a reference owns no cache entry and is chased where it is read.
* **Finite corpus comparisons.** The 2026-11-19 module comparison recorded unchanged answers to its four predicates on 477 LanguageSpec, 2,570 explorer, 678 generated and 106 host-parent programs. Those corpora contained no alias-rooted module. Earlier re-measures over the corpus lists in `MayCaptureCallsCorpus.lean` (re-measured 2026-11-21, after EXPORTED-DETACHED added the exposure-shape spec family and the host-parent family HP-18, again after its follow-up added HP-18l…u, and after the inner-property lifetime rule added four spec cases, and for the generated list after the SEM-2B tick block; re-measured 2026-11-22 after the bug-hunt cases of 2026-11-20 added 138 spec cases and 257 explorer specials, and again after the three spec cases of the Lean mutation campaign's gaps G1 and G2) found both `paramsBound` and `exposureFull` true for all 682 LanguageSpec, 2,808 surface explorer, 19 internal explorer and 735 generated programs; all 134 host-parent programs then satisfied `exposureFull` and 133 satisfied `paramsBound`. On the lists as regenerated on 2026-12-01 (`main` at `27096d5a` with the early-route witnesses HP-25 and the further receiver shapes HP-26, and again over `69af64e4` with the plain sites' demand-order witnesses HP-27) and on 2026-12-02 (over `235a6e89` with the invoke-site witnesses HP-28; re-measured by a scratch file outside the repository), both predicates hold for all 752 LanguageSpec, 2,808 surface explorer, 19 internal explorer, 735 generated, 12 module and 36 planned-loop programs. Re-measured the same way on 2026-12-05, after the held member call's source witnesses HP-25o…t (the LanguageSpec list again after its case `algorithm-route-argument-count-permits-binding-reuse`) and again after the host-built collision control HP-29c, both hold for all 754 LanguageSpec, 2,808 surface explorer, 19 internal explorer and 735 generated programs, and of the 328 host-parent programs 327 satisfy `paramsBound` and 264 satisfy `exposureFull` (on 2026-12-02: 265 and 202 of 266). Re-measured the same way on 2026-12-06, after the portable case `exported-property-refused-through-callable-of-its-own-call`, both hold for all 755 LanguageSpec programs, that case included, and every other list gives the counts above. Re-measured the same way on 2026-12-07, after HP-32a's portable controls `algorithm-route-value-use-refuses-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse`, both hold for all 757 LanguageSpec programs, both controls included. The host-parent list was recounted the same way later on 2026-12-06 over `7f37a285`, after 58 more host-parent cases began guarding the exposure judgment; no program changed. It still has 328 programs. Of these, 327 satisfy `paramsBound` and 264 satisfy `exposureFull`, with the same exception and the same per-family split as below. The `paramsBound` exception is still `HostParentDifferential.hp_18b`, the mis-exposed witness whose block-declared property reads the unbound parameter `x`; it falls outside `SourceDomain`, and production refuses it. The former exceptions (`hp_08k`, `hp_14e`, `hp_14f`) no longer read that parameter: their cache-identity witness is `tick()`. The 64 programs for which `exposureFull` is false all belong to the R-1 host families. HP-19 through HP-28 contribute 20, 7, 1, 13, 3, 3, 12, 3, 1 and 1 respectively (HP-27b and HP-28f are the falsely exported witnesses). On these same trees the generated outcome guards record 58 refusals and six successes in both engines (`hp_19f`, `hp_19j`, `hp_19k`, `hp_19m`, `hp_19o`, `hp_25k`); eight of the refusals are HP-25a…h, which Lean refused and C# ran successfully until the owner decision of 2026-12-05 on the held member call (ledger R-1). The six are concrete examples of programs outside `SourceDomain` that production runs successfully. The other mis-exposed HP-18 trees declare their properties on host-attached parent levels, which the static map does not locate (Premises), so the model admits trees production refuses. E-21 measures the call-capture gate on the same lists. The route census (`ExposureCensusTests`, `dotnet/tests/KatLang.Tests/ExposureCensus/`) generates the route space of a static selection inside `F(y)` and compares C# exposure, both evaluators and the model; its ratchet `census-gaps.txt` lists every current gap exactly, and `DefaultSubset_BlockHeadedReferencesMatchTheirDeclaredCopies` checks each block-headed reference against its declared copy on the default cover. The full twins run checked all 5,136 such grid cells against the literal lifted into a declaration, including invalid cells. The original work comparison measured 1,733 families; 709 families were structurally excluded and contribute no work-bound evidence. `NavigationSourceDomainWitnessTests` pins the Lean encodings to clean source elaboration, the public-entry outcomes and the front end's local-only classification. The Lean evaluator agreed with C# on all 141 outcomes of the 47 runnable probe programs of the access-check change (2026-11-13). The named axiom audit finds only `propext`, `Classical.choice` and `Quot.sound`. Each count above is the dated observation of its revision; the re-measurement of 2026-12-11 at `2394af51`, with its command, follows this subsection's list (*Corpus re-measurement of 2026-12-11*).
* **The judgment's comparisons (Q-59, implementation and review on 2026-12-01 over `main` at `61de1d96`).** C#'s published classification equals the derived one, declaration by declaration with owner positions, on: every source program of the Lean differential corpora, in `KatLangArityLaws/ExposureJudgmentCorpus.lean` over the lists of `MayCaptureCallsCorpus.lean` (752 LanguageSpec, 2,808 surface explorer, 735 SEM-2B — base, alpha-rename and declaration-reorder members — 12 module and 36 planned-loop programs; the 19 internal-node and 216 host-parent trees are host-built and outside the judgment); the 5,629 real trees of the census's two model samples (`ExposureCensusTests` check-lean, M5); the implementer's earlier scratch comparison of 5,450 archived programs that elaborate cleanly out of the off-chain decision's 4,000 generated programs and 24,000 fuzz programs (a scratch sweep outside the repository; 22,550 had front-end errors); and the decision's acceptance examples, a shadowed-owner witness, a clause binder, the eager charge, a declaration-reordered twin and an unrelated reader (`CoreTests/ExposureJudgment.lean`, whose trees `ExposureJudgmentTests` pins to the real elaboration together with C#'s classification and the public outcome of every row). Without the eager charge 75 census trees (18 cases) disagreed, each a container C# charged for its own dotted open; with it none does. CONTROLS: the derivation of each of the 2,716 census copies (the same tree with one requirement removed or added) equals its real tree's (M6), and none agrees with the derivation; on each of the 307 corpus programs with a local-only member, a missing capture, a spurious capture and the right name with the wrong owner are each refused by `exposureAgrees` and change no derivation; the shadowed-owner CoreTests witness shows a comparison by names alone accepting a wrong owner while the judgment refuses them. No C# correction was needed. On 2026-12-02 the corpus comparison gained the 54 programs of the consulted-level re-entry family (`ConsultedLevelReentryFamily`, generated: 27 readers that re-enter a consulted level by name or through a transparent alias and 27 outer-binding controls), every one with a local-only member, so the three controls then ran on 361 corpus programs; the family's own module also guards Lean's derivation of every declaration against the classification the generator constructs. On 2026-12-03 the family gained 24 clean programs (9 readers that re-enter the level through the enclosing namespace's name, `M.L.D`; the landing tests' hand-written deeper program and its growth to a full absence record and one entry past it; a control each), so the comparison covered its 78 clean programs and the controls ran on 385. On 2026-12-04 it gained 6 more (the shared-settlement series: that deeper program with the enclosing namespace's own reader `Z = M.L.D + m` at 15, 16 and 17 absent owners, and a control each), so the comparison covered its 84 clean programs and the controls ran on 391. Later that day it gained 8 more (the bound-owner series: the qualified member reader's program inside 13 to 16 enclosing owners whose parameters `U` reads, each owner's output its call of the next, and a control each), so the comparison covered its 92 clean programs and the controls ran on 399. Adding HP-32a to the language specification on 2026-12-05 brought the total to 400, and Option K's portable case on 2026-12-06 to 401. On 2026-12-06 the family gained 6 more (the mixed-footprint series: the bound-owner series' program inside 8 enclosing owners with `D` also reading 6, 7 or 8 absent owners in a branch no run takes, and a control each), so the comparison covered its 98 clean programs and the controls ran on 407. The portable HP-32f and HP-32g cases added on 2026-12-07 both carry a local-only member, bringing the total to 409 of 4,446 source programs. *(2026-12-06: the host-parent trees stay outside this corpus comparison, but the host-parent artifact itself guards `exposureAgrees` on its 82 programs whose trees are the front end's own classification of ordinary source (HP-22…HP-32; HP-25o…t and HP-29…32 since 2026-12-04/05, the other 58 since 2026-12-06), and `!exposureAgrees (eraseExposure …)` on the 78 of them with a local-only member (`HostParentDifferentialTests.ExposureJudgment_IsGuardedOnExactlyTheSourceWitnesses`). A scratch recount over all 328 host-parent trees that day found `exposureAgrees`, without an extra prelude, true on 129 trees. These are the 82, the eight unjudged correctly classified controls HP-19g/n/r/s/t/w and HP-20c/g, and 39 host-built trees whose carried metadata happens to match the derivation. It is false on every mis-exposed or renamed tree and on the host-wired HP-22v.)* The number of programs the controls change is now pinned per list: `MayCaptureCallsCorpus.lean` states in how many programs of each source list C# published a local-only member (counted by its generator from the published metadata: 165 LanguageSpec, 66 explorer, 44 SEM-2B, 0 module, 36 planned-loop and 98 re-entry programs), and `ExposureJudgmentCorpus.lean` requires `controlled` to find a local-only member in the derived classification of exactly that many, where it had pinned the family's count alone and required three others to be positive. Its 2 recovery trees (four front-end diagnostics each) are outside the judgment's domain of elaborated source, which the corpus walk also requires to parse cleanly: their diagnostics, classification and refusal are pinned in C# alone (`ConsultedLevelReentryFamilyTests`). The totals above are dated; the comparison as re-measured on 2026-12-11 at `2394af51` follows this subsection's list.
* **Premises (assumed, NOT proved).** The earlier universal `SourceDomain` premise has a counterexample. In `ExposureJudgmentGuards.inlineOpen`, the inline provider reads the prelude builtin `count`. Its opener declares another `count` that captures `Outer.p`. The C# tree and the exact judgment export the provider’s `N` and the program returns 1. The historical `exposureFull` visits that inline block under the opener and refuses the correctly annotated tree. Earlier theorems retain their explicit hypotheses. Universal agreement between the exact judgment and C# remains unproved. MINIMALITY: that the rounds compute the LEAST classification rests on the monotonicity of a round (selection never depends on exposure, so derived requirements only grow), argued and not proved; so is the round bound. SOURCE COVERAGE: the default C# prelude's Math namespace and aliases and a host-extended prelude have pinned signature-only inputs. The exposure-only bridge encodes numeric and string literal payloads as opaque data (Decimal128 bits and UTF-16 units), including literal patterns. The evaluator bridge keeps its exact-value refusals. The parser rejects a META clause binder, so it supplies no valid source tree. `deriveUnitExposure` derives an enclosing publication first, then the actual materialized branch body in its lexical context. `ExposureJudgmentTests` and `CoreTests/ExposureJudgment.lean` compare both publications of a module-shadowing witness: the family keeps the provisional charge on `G.y`, and the newly published `H` requires `y` at depth 2 through the already classified reader. Pending modules have empty namespaces during provisional elaboration. A branch without a successful publication has no materialized metadata to compare. Malformed pending load arguments cannot enter the provisional bridge. The loader, its provisional elaboration and its refusal of additional enclosing requirements remain C# premises. Agreement of this parallel selection model with the evaluator's monadic lookups: the selection rules are a bounded model, not the complete evaluator relation. Fuel sufficiency: the fuel is derived from the program and its sufficiency is argued in the module note; the model carries no subterm or key-uniqueness invariant. A level the static map cannot locate contributes nothing; sufficiency of that omission is unproved. No pre-evaluation check of `KatLang.lean` enforces the domain. The theorem-level reached states omit the prelude; public-entry outcomes with the prelude are guards and tests, not a theorem connecting those entry paths. The module, reference-root and shared-declaration results are finite: there is no scope or provider-identity theorem, and shared declarations are guarded on host-built trees only (no source program is known to hold one twice under one declaring scope outside a module).
* **Open.** A source-entry result with a premise that includes the inline-open witness, the concrete per-body contract of E-18.9, and model/evaluator correspondence. The current census ratchet records 294 `under-charge-masked-access` rows, 218 over-charge rows (113 inherited and 105 new), two M2 false admissions and two M3 stricter-model rows. The four M2/M3 rows are dotted-open, two-URL module copies checked by the historical `exposureFull` predicate. The 2026-12-01 exact-judgment census found zero M5 or M6 rows, and the ratchet contains no work-bound rows. The documented I25 eager own-open charge stays in the judgment (`eagerOpenRequirements`). A general proof that the C# classification is the judgment's is a separate milestone. The language rule itself, that exposure charges exactly the evaluator's access checks and value reads on static selections, each where the evaluator makes it, is not a proof claim: [Open, exposure, and accessibility](language-rules/ownership-and-lookup.md#open-exposure-and-accessibility-k1-08).

**Corpus re-measurement of 2026-12-11 (`2394af51`).** The inputs are the eight lists of
`MayCaptureCallsCorpus.lean` at `2394af51`. From `lean/`, run `lake build KatLangArityLaws.ExposureJudgmentCorpus`.
From the repository root, run `python scripts/measure-exposure-corpora.py --scratch <new-directory>`. To measure a
separate build of the recorded revision, pass its checkout or export as `--root <directory>`. The script asks Lake
to check that the imported target is up to date. It writes one row per list entry in `rows.tsv`. The table counts the programs of each list that satisfy
each predicate. The controls are `ExposureJudgmentCorpus.controlsHold`, run on the programs whose derived classification
has a local-only member; the last column is the count `MayCaptureCallsCorpus.lean` states. On the host-built lists, which
the judgment does not concern, `exposureAgrees` is only measured, without an extra prelude as the host-parent artifact asks
it and with `csharpPrelude`.

| List | Programs | `paramsBound` | `exposureFull` | Both (`SourceDomain`) | `exposureAgrees`, `csharpPrelude` | `exposureAgrees`, no extra prelude | Controls run / held | Stated local-only count |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| LanguageSpec | 731 | 731 | 731 | 731 | 731 | | 138 / 138 | 138 |
| Surface explorer | 2,806 | 2,806 | 2,806 | 2,806 | 2,806 | | 64 / 64 | 64 |
| Internal explorer (host-built) | 19 | 19 | 19 | 19 | 19 | 19 | | |
| SEM-2B generated | 735 | 735 | 735 | 735 | 735 | | 44 / 44 | 44 |
| Host-parent (host-built) | 470 | 465 | 404 | 399 | 258 | 258 | | |
| Loaded modules | 12 | 12 | 12 | 12 | 12 | | 0 / 0 | 0 |
| Planned-loop temporaries | 36 | 36 | 36 | 36 | 36 | | 36 / 36 | 36 |
| Consulted-level re-entry | 98 | 98 | 98 | 98 | 98 | | 98 / 98 | 98 |

The six source lists hold 4,418 programs. The judgment agrees with C# on every one of them. For the 380 programs with
a local-only member, each of the three changed copies keeps the original derivation and fails the agreement check.
Both static predicates hold on every source program, including the 98 consulted-level re-entry programs, and on the 19
internal-node trees. Two lists are shorter than at `e9a2d327` (2026-12-07), which held 760 LanguageSpec and 2,808
explorer programs, 168 and 66 of them with a local-only member. The LanguageSpec list has since lost 46 programs and gained
17, and the explorer list has lost `special__huntA7Anchor1H09ContainerReadAtRoot` and
`special__openLocalOnlyCapturedParamsOutsideOwner`. All 48 left the lists in `60144566` (2026-12-10), which refuses a read
that can never pass before the program runs (owner decision of 2026-12-09, Option B): the front end now refuses their
source with `LocalOnlyProperty`.

Since 2026-12-17 the internal explorer list no longer exists: its 19 trees held the join node that Q-53 removed. The
script measures the other seven lists. The table keeps the counts as measured.

On the 470 host-parent programs, `paramsBound` fails on five, each refused in both engines: `hp_18b`, whose
block-declared property reads the unbound parameter `x`; three host-built written-target cases of HP-36 (`hp_36c`,
`hp_36o` and `hp_36t`), whose targets write a parameter reference (`m`, `X` and `x`) that no parameter binds; and
`hp_42c`, the copy `G(y) = x` that keeps the declaration of `F(x) = x`. `exposureFull` fails on 66 programs: HP-19
through HP-28 contribute 20, 7, 1, 13, 3, 3, 12, 3, 1 and 1, and HP-35 contributes `hp_35g` and `hp_35h`
(`A = Box.Algorithm` over a local-only `Algorithm` member inside `F(1)`, read directly and through an exported reader
inside `F(1)`). Since the owner decision of 2026-12-12 (E-22) the generated outcome guards of these 66 record 65
successes and one refusal in both engines, `hp_22n`'s `ambiguousOpen` (two providers offer `G`); until then they
recorded 59 refusals and seven successes (`hp_19f`, `hp_19j`, `hp_19k`, `hp_19m`, `hp_19o`, `hp_25k` and `hp_35g`). `exposureAgrees` holds on 258 trees, with
`csharpPrelude` and on the same trees without an extra prelude:

- the 99 that the artifact guards: six of HP-19, two of HP-20, ten of HP-22, eleven of HP-23, 15 of HP-24, twelve of
  HP-25, nine of HP-26, three of HP-27, seven of HP-28, two of HP-29, three of HP-30, four of HP-31, nine of HP-32,
  three of HP-35 and three of HP-39. The 92 of them that carry a local-only member also guard the `eraseExposure`
  control; `hp_30a`, `hp_30b`, `hp_30c`, `hp_31a`, `hp_35k`, `hp_35l` and `hp_35n` carry none and guard no control;
- 159 host-built trees whose carried metadata happens to match the derivation: two of HP-14, ten of HP-15, one of
  HP-16, `hp_22l`, one of HP-29, five of HP-33, 25 of HP-34, nine of HP-35, 22 of HP-36, 17 of HP-37, 13 of HP-38, 17 of
  HP-40, three of HP-41, nine of HP-42 and 24 of HP-43. `hp_22l` left the guarded programs with the owner decision of
  2026-12-09 (Option B), since the front end refuses its source before it runs.

The 27 other HP-19 and HP-20 trees, all mis-exposed or renamed, fail it. The prelude choice changes zero per-tree
verdicts across the two host-built lists. On the 392 programs of `5dad80a5` (2026-12-08) the four totals are 388
`paramsBound`, 326 `exposureFull`, 322 both and 187 `exposureAgrees`, as they were at that revision. Of the 78 programs
added since (HP-15f…j, HP-25u…x, HP-35m/n, HP-36u/v, HP-38i…m, HP-40, HP-41, HP-42 and HP-43), all satisfy
`exposureFull`, all but `hp_42c` satisfy `paramsBound`, and all but `hp_42g`, `hp_42j`, `hp_42k`, `hp_42l`, `hp_43m`,
`hp_43q` and `hp_43r` satisfy `exposureAgrees`. The positive and erased controls are the `#guard exposureAgrees` and
`#guard !exposureAgrees (eraseExposure …)` lines of `HostParentDifferential.lean`. Join the host-parent rows by program
name to that module's `#guard obs` lines to split the `exposureFull` exceptions by outcome. When HP-19's and HP-20's eight
correctly classified controls began to guard the judgment (2026-12-08), a scratch Lean file outside the module confirmed
that `exposureAgrees` holds on `hp_19g`, `hp_19n`, `hp_19w` and `hp_20c` and fails on their mis-exposed siblings of the
same source, `hp_19a`, `hp_19h`, `hp_19u` and `hp_20b`, and a second scratch file holding `#guard exposureAgrees hp_19a`
failed.

**Route model samples at `2394af51`.** One case can emit several probes. The manifest groups each encoding by case,
probe and role (real, or a copy with one requirement removed that the runtime probes judged needed or unneeded). M5 checks
`exposureAgrees program csharpPrelude` on each real tree. M6 checks that each copy fails
agreement and has the same derived-classification fingerprint as its real tree at the same probe.

| Model sample | Cases | Real trees | `copy-needed` | `copy-unneeded` | M5 / M6 gaps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Grid | 791 | 3,491 | 2,024 | 4 | 0 / 0 |
| Extension (includes modules and fixed families) | 482 | 2,138 | 672 | 16 | 0 / 0 |

All 5,629 real trees satisfy both static predicates. Every copy satisfies `paramsBound`. The older `exposureFull`
predicate holds on 4 of the 2,028 grid copies and 16 of the 688 extension copies. All 2,716 copies pass their M6 control.
M1–M6 reproduce the model ratchet, including two M2 and two M3 entries for `exposureFull` in the extension sample,
grouped by case and removed requirement. The full runtime grid, twins and work measurements retain their original dates.
The model comparison was repeated on 2026-12-27 over `793dce9c` with the change to stored dot fallbacks. The same 5,629
real trees and 2,716 copies reproduce M1–M6 with the same four entries.

Run from the repository root in a fresh PowerShell 7.4+ session. The output directory holds both manifests, the emitted Lean files
and their output. In each manifest the fourth tab-separated field is the role.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$project = 'dotnet/tests/KatLang.Tests/KatLang.Tests.csproj'
$route = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
$env:KATLANG_EXPOSURE_CENSUS_OUT = $route
$env:KATLANG_EXPOSURE_CENSUS = 'emit-lean'
dotnet test $project --filter EmitLean_WritesTheEncodingBatches
Push-Location lean
try {
    lake build KatLangArityLaws.NavigationSourceDomain CoreTests.ExposureJudgment
    foreach ($batch in Get-ChildItem $route -Filter '*.lean') {
        lake env lean $batch.FullName > ([IO.Path]::ChangeExtension($batch.FullName, '.out'))
    }
} finally { Pop-Location }
$env:KATLANG_EXPOSURE_CENSUS = 'check-lean'
dotnet test $project --no-build --filter CheckLean_ModelGapsEqualTheRatchet --logger "console;verbosity=detailed"
```

**Archived generated and fuzz source at `e9a2d327`.** The input is the dated off-chain archive (`gapgen` and fuzz shards
`s1` through `s4`, held outside Git). Each `.kat` file is parsed and elaborated at the measured revision.
Each tree without a front-end error is encoded with `LeanAstEncoder.EncodeProgram` and checked by
`exposureAgrees program csharpPrelude`. The admitted filenames match the 2026-12-01 sweep. All 5,450 comparisons hold.
The recount of 2026-12-11 could not repeat this comparison at `2394af51`, because the archive was not available on the
machine that ran the recount; these counts stay those of `e9a2d327`.

| Archive directory | Inputs | Front-end errors | Compared and agree |
| --- | ---: | ---: | ---: |
| `gapgen` | 4,000 | 0 | 4,000 |
| `s1` | 4,000 | 3,841 | 159 |
| `s2` | 6,000 | 5,555 | 445 |
| `s3` | 6,000 | 5,762 | 238 |
| `s4` | 8,000 | 7,392 | 608 |
| All | 28,000 | 22,550 | 5,450 |

From the repository root, set `$gapgen`, `$s1`, `$s2`, `$s3` and `$s4` to their archive directory paths. With the same PowerShell
error settings as above, this emits a named guard per compared file and checks every batch.

```powershell
$archiveBatches = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
dotnet run --file scripts/emit-exposure-archive.cs -- $archiveBatches $gapgen $s1 $s2 $s3 $s4
Push-Location lean
try {
    lake build CoreTests.ExposureJudgment
    foreach ($batch in Get-ChildItem $archiveBatches -Filter '*.lean') {
        lake env lean $batch.FullName
    }
} finally { Pop-Location }
```

### E-18.13 Provability boundary

* **Claim.** Property-cache keys (`owner`, `propertyAlgorithm`) and the `remainder` of an alias binding-cell key (`AliasBindingCellKey`, E-36) and of an alias-chase key (`AliasChaseKey`, E-35) are built with `reprStr`, whose printer (`Std.Format.pretty`, the `partial` `be`) is an opaque constant of Lean core. For the excluded instances the needed inequality of two such rendered keys cannot be derived by reducing the printer in the kernel. The guards execute those comparisons. So there is no theorem-level instance over a two-step reference chain (`AB2 = AB`), over the empty bundle over the named runtime alias (`RTA.Pair()`), over a zero-supply one-row member once an alias cell is recorded, or over two cached properties of different owners. The general theorems are unaffected. Separately, the kernel cannot evaluate the instance runs (fourteen well-founded helpers are behind opaqueId, the opaque identity wrapper of Lean core), which is why the instances of E-18.7 and E-18.11 prove their run equations by `cbv`.
* **Declarations.** `NavigationRereadGuards.lean` § 3: the chain is checked by execution. Its two chase keys have equal (empty) mark lists, so only their remainders differ, which the same section also executes.
* **Open.** A META-free programme must treat those key comparisons abstractly (see also E-4 and E-12).

### E-18.14 C# evidence

* **Claim.** C# plan routes agree with C# ordinary routes on finite inputs; the route diagnostics and the exposure rule are pinned. None of it closes the reachable-state proof.
* **Declarations.** `LeanWitnessCounterpartTests` checks whole C# programs corresponding to the Lean self-invocation and view-read witnesses. Only the Lean guards compare both executions at the internal flight state. Through `InvocationPlanTestSeam`: `InvocationPlanTests.S0_PlanRuns_MatchOrdinaryRuns_OverTheCorpora` and `S0_PlanRuns_MatchOrdinaryRuns_OverTheCorpora_OnTheAsyncTwin` (value or error code, message and span, and budget accounting, over `CorpusExecutionEquivalenceTests.Corpus`), `S0_PlanRoutedValue_ObservesExactlyTheOrdinaryValue_OnCallHeavyPrograms`, `InvocationPlanTests.PlanRoutedValue_ObservesExactlyTheOrdinaryValue`, `PlanRoutedValue_PreservesTightBudgetFailuresAndAccounting`. `PerSiteInvocationPlanRetentionTests`: production loop-only runs against seam-forced full retention. `InvocationRoute/AlgorithmRouteDiagnosticNameTests` on the synchronous generic, synchronous optimized and asynchronous engines: `ThePlannedMemberCall_IsAPlan_AndNamesItsDispatchLikeTheOrdinaryForm`, `AReceiverWithoutOutput_FailsAlike_AsTheOrdinaryIntrinsicAndAsAPlan`, `AReceiverFailure_IsTheOrdinaryIntrinsicsFailure_AsAPlanReadAndAsAnInvocation`, `UnderASpread_TheReceiversMissingOutput_StaysNested_OnEveryRoute`, `AParameterReceiverFailure_IsTheOrdinaryIntrinsicsFailure_OnEveryRoute`, `ThePlansCalleeLink_OverAParameterReceiver_ReadsTheTransportedCell`, `TheRetainedReceiver_IsReadLazilyAndOncePerPlan_OnEveryEngine`, `APlanObservingItsOwnCalleeRecord_ReadsItsReceiverOncePerPlan_OnEveryEngine`. Exposure: `ExposureAccessCheckTests`, `ExposureAccessCheckComplexityTests`, `ExposureCensusTests`, `NavigationSourceDomainWitnessTests`, `SemanticModelTests.Build_StaticAccessChecks_PublishExposureWithoutChangingMemberResolution`.
* **Premises.** Finite inputs. The whole-suite `KATLANG_FORCE_INVOCATION_PLANS=1` mode is not part of validation.

### E-18.15 Reads that can never pass

* **Claim.** EXECUTABLE SPECIFICATION (owner decision of 2026-12-09, Option B; NORMATIVE for elaborated source): `neverPassingReads program prelude` lists every read of an elaborated program whose access check can never pass where it is written, each with its site, member and reason — the owner and parameter of a requirement that can never be met there, or a step whose receiver, a clause family, declares the member only inside its branches (owner decision of 2026-12-11, question 1 (a); the walk ends at such a step) —, over the classification `deriveExposure` derives (E-18.12): every member a written static path selects — its receiver a declaration reached directly, through transparent references or through the member an `open` provides for its head —, every declaration an `open` target's walk checks, at the level that writes the `open`, and the member an `open` provides for a name written alone. A check can never pass when a requirement of the checked member names a level that is not on the chain of the check's site, the check E-18 Q1 charges nothing for. A transparent reference's own row is a written path, judged where it is written whatever reads the reference, and an `open` walk through the reference is judged where the `open` is written; neither judgment rescues the other (owner decision of 2026-12-10), and a verdict depends only on the read and its lexical chain. `none` when the derivation is incomplete; `neverPassingFree` is `neverPassingReads … == some []`. A program with such a read is refused before it runs (C# `DiagnosticCode.LocalOnlyProperty`).
* **Declarations.** `lean/KatLang.lean` § Reads that can never pass: `neverPassingReads`, `neverPassingFree`, `NavigationSourceDomain.neverPassingReadsIn`, `NeverPassingRead`, `NeverPassingReason`, `NeverPassingSite`, `PathCheck`, `NeverPassingRead.of?`, `Located.impossibleRequirement?`, `pathChecks`, `stepSelections`, `openTargetChecks`. Guards: `CoreTests/NeverPassingReads.lean` (48 elaborated trees — the decision's seven examples, a member body, six further sites, three requirements whose owner lies past a nearer binder of the same name (at the root, in a clause body, in a hoisted source; 2026-12-11), two taken reads isolating shadowing in a clause and in a hoisted source, four alias rows judged where they are written whatever reads them, the same read in two sibling clause bodies, an `open` written outside the owner through a reference whose row is valid, twelve reads of a member declared only inside clause branches at every check site (2026-12-11, question 1 (a)), each with its evaluator run on the same tree, eleven controls — whose classifications also pass `exposureAgrees`); `KatLangArityLaws/NavigationSourceDomainGuards.lean` (`CheckSites`: the reads of `valueCrossingOutside`, `consultedOutside`, `untakenImpossible` and `openCrossingInside`); `CoreTests/ConsultedLevelReentryFamily.lean` (`refusesExactly` on each of the 98 clean family trees, 57 of which hold such a read); `KatLangArityLaws/ExposureJudgmentCorpus.lean` (`neverPassingRefusals` is empty on the LanguageSpec, explorer, SEM-2B generated, module and planned-loop lists, whose programs the C# front end accepts).
* **Finite comparisons.** On those guards C# `NeverPassingReadValidator` refuses exactly the reads Lean lists (by member and reason: owner and parameter, or branch-only with the evaluator's message) and accepts each listed control whose judgment is empty. C# counts a requirement's depth over the evaluator's levels, as `Located.impossibleRequirement?` does (a clause branch is two levels, its body's and its binders'; a hoisted source is a level of its own), and names the owner that depth gives; until 2026-12-11 it named the nearest binder of the parameter's name, which differed from Lean's owner past a nearer binder of the same name. Until 2026-12-27 the classification behind the judgment counted a dot fallback no edge could reach (E-18.12, *A stored dot fallback*). Lean therefore listed `P` as a second read beside the branch-only `Q` of `Fam.Q` and `Hidden` of `Fam.Hidden.Q`, and refused `F.V` in four programs that C# accepts and runs. The lists of `CoreTests/ExposureJudgment.lean` and C#'s refusals now agree on these programs in number, member and reason. C# evidence: `NeverPassingReadTests` (public `Run` and `RunAsync`, editor diagnostics, no tick and no host operation before the refusal), the `never-passing-reads.json` cases and the converted cases of the other feature files, and the E-18 route census, whose S check requires that every probe the front end refuses fails on its tree at a refused member.
* **Premises (assumed, NOT proved).** That the judgment refuses no read that can pass at its site rests on the static model's selections agreeing with the evaluator's (E-18.12, open). A deferred module region (C#-only) is judged when it materializes, under the chain recorded at its branch, because a module the region loads can supply a name its body writes (owner decision of 2026-12-10); before selection, C# refuses the reads of its written text that no module can change, a judgment Lean has no counterpart of (owner decision of 2026-12-11, question 2 (c)): the head found by the owner walk without consulting any `open`, no step through an opened name or through a load value whose module the program has not already loaded, and every declaration the read selects, with what it requires, fixed by written text (one written outside the clause, a body of a module the program has already loaded included, or one of the clause that reads nothing a module may change; constitution MOD-10). Since the owner decision of 2026-12-12, option (b), C# reports every other verdict of that text that no module can change before selection too, each as the diagnostic selection gives (MOD-10); the schedule has no Lean counterpart, since Lean has no deferred region, and each verdict is the one the same text gets with the modules written in place. Its eager twin, the same text with no load, is what Lean judges, for impossible reads only: a closed body's missing lexical fallback is outside that judgment. [MOD-10](../constitution/constitution.md#law-mod-10) timing for a fixed inferred receiver, for a miss that still depends on lifting and for a name that an enclosing inferred list may gain (2026-12-28) has [C# regression coverage](../../dotnet/tests/KatLang.Tests/FixedVerdictTests.cs) only. Neither FD-1 nor FD-7 establishes that timing. `ModuleDifferential.enclosing_inference` compares the value of one completed program of the last kind (E-10), never when C# fetches or reports. Host-built and host-wired trees evaluated without the front end are outside the judgment; content a host wires into a deferred region's body is judged with the body. A read with no written position of its own (that content, or module content, whose positions an import view does not keep) is reported at the nearest enclosing position — its alias row or innermost written declaration (including the selected clause of a deferred family), or the import site for module content — and never dropped (C#-only, 2026-12-11).
* **Open.** A general C#/Lean correspondence of the judgment, as of E-18.12's classification.

### What E-18 still needs

1. A META-free statement and its domain: the reference-exclusion invariant as reachability, the call-domain half and a value-level relation per body (E-18.3), under a keeping contract on returned values that production lexical lookup satisfies (E-18.4).
2. `BodyObliviousOn` and the output contracts `PlanOutputs` for every evaluator body over that invariant (E-18.3).
3. Member route: `NavRuns` from the production probe alone, through `NavigationBodySound` and the source-entry precondition (E-18.9, B2 deferred), and an owner decision on the minting class (E-18.7).
4. `.Algorithm` route: the production discharge of the insertion contract and its preservation obligation (E-18.11). Every production operation preserves `PlanCallees`, the insertion base bound and the values of records already present at its entry. Preserving `HeapInsertionInvariant.Framed` from a fixed flight therefore requires keeping `Unrecorded plan`. It is kept by every production run that enters no hazard of the plan cell from a state in which that cell has been demanded (`HeapInsertionUnrecordedSites.production_unrecorded`, `production_framed`, `receiverRead_unrecorded`, `keepsOn_unrecorded_tail`). The remaining conditions for this proof are that the flight avoids the specified argument and answer hazards and starts with the plan cell already demanded. Self-observation and a fresh invoke can violate these conditions, respectively. Production simulation also requires the remaining body obligations of E-18.11, including recursive callback answers.
5. Static model: correspondence with the evaluator's lookups, a general correspondence of the C# classification with the exposure judgment (finite today), the judgment's minimality, and fuel sufficiency (E-18.12); a general correspondence of the C# never-passing judgment with `neverPassingReads` (finite today, E-18.15).
6. Owner decisions not recorded: META programs (E-18.1); the renaming relation for minted identities (E-18.7).

## Signature completion (SC-1)

The kernel is `lean/KatLangArityLaws/SignatureCompletion*.lean`. Its table of native pieces is at the head of `SignatureCompletion.lean`.

| Id | Proposition, domain | Definition concerned | Result | Premises | Category | Remaining bridge |
| --- | --- | --- | --- | --- | --- | --- |
| S-1 | A selected answer: every equation is the composition law over the selected active reads; links classified by nonemptiness; every support set refuted; no other grounded or undetermined reading. All well-formed systems, all bounds | `select`, `composeWith` | `select_obligations` (`Obligations`) | `System.WellFormed` only | Reference kernel | Native: S-8 |
| S-2 | Publication exposes only a result carrying its obligations; a refusal or exhaustion publishes nothing | `publish`, `Completed` | `publish_refused`, `publish_exhausted` | Well-formed | Reference kernel | C#: `RecursiveInferenceLifecycleTests`, `Exhaustion_IsNeverTheSemanticRefusal` |
| S-3 | Ordered shape: own list first and unchanged, then first occurrences in written reference order, Q-04 names excluded, kinds kept, META lifted ordinary; a group of new names lifts whole; lifted callees are a subsequence of the references. Every lifted callee contributes, and a capture is left out for its name alone | `composeFact`, `liftedFrom` | `composeFact_ordered`, `missingPattern_whole`, `liftedFrom_sublist` | No X-02 flag on the fact; for whole groups: no META, no empty group, names new | Reference kernel | Native: S-8. The by-shape exclusion `canForwardStream` was deleted on 2026-12-16 (FD-F1), and `composeFact_ordered` now ranges over every lifted callee. Its premise, an inferring owner whose own list is a lone top-level collector, is host-built: a source owner with a written list is closed and has no equation. The `ownCollector` guards of `SignatureCompletionGuards.lean` and `AnOwnCollector_NeverAbsorbsADifferentlyNamedGroupedCollector` compare the kernel and the native composition on that one system. The source-visible change is the rewrite of a closed formula, which the kernel does not model (S-10); FD-8 compares it |
| S-4 | No enumeration selects: renaming keys and callee identities and storing keys in any order gives the renamed outcome; rule G6 reads rows as a multiset | `select`, `rule` | `select_relabel`, `select_storage_independent`, `rule_perm` | Bijective equation-key and injective callee-identity relabelings; storage is a permutation of the renamed keys (`rule_perm` requires a row permutation). No well-formedness premise. Written reference order is kept, and reversing it changes answers (guard) | Reference kernel | Native order invariance: permutation tests and the two oracles |
| S-5 | Acyclic active reads are the composition law in any topological order; no gate lifts, no round runs | `evalVector`, `applyOrder` | `acyclic_agrees`, `acyclic_order_independent` | `Topological`, well-formed | Reference kernel | None in the model |
| S-6 | A non-settling verdict is an exact repeat at distance ≥ 2 and that orbit never settles; a settled state is a fixed point of its round | `completeLoop` (Brent, as native) | `nonSettling_never_settles`, `repetition_never_settles`, `settled_fixed_point` | ONE fixed transition: same system, classification and lower facts. Nothing across changed equations or external facts. No convergence, monotonicity or uniqueness claim: the kernel has a second fixed point in `SignatureCompletionGuards.lean` (`otherFixedPoint`) | Reference kernel | Native loop: S-8 |
| S-7 | Exhaustion is no verdict: a verdict is stable under every larger bound; witnesses show bound 0 with opposite later verdicts. The layers never stick | `select`, `evalVector` | `select_verdict_stable`, `exhausted_decides_nothing`, `no_pending_cell` | Well-formed | Reference kernel | The bound is not the C# ledger; compared with nothing |
| S-8 | The real `SignatureSelector` with the real composition agrees with the kernel: patterns, kinds, flags, refusal categories | `SignatureSelector.Solve`, `SelectSignatures` | `SignatureCompletionBridgeTests`: 299 systems (39 curated, 260 seeded) from real analysis; `#guard renderCorpus bridgeCases == committedOutcomes` in `SignatureCompletionGuards.lean` recomputes the outcomes file | Finite corpus. Mutants through the real selector detected: reversed references 119/299, guards ignored 18/299, links declassified 7/299; in-place rounds detected on the kernel side | C# differential | Universal agreement: OPEN, needs a formal implementation bridge |
| S-9 | Local pass and joint regions equal rule G6 over the whole system | `Solve`, `SolveRegion`, `ClassificationSearch` | `TheSelector_AgreesWithRuleG6OverTheWholeSystem` (3,000 random systems, each again with independent, locally settled self-rings inside its joint cones), `SkippingAChangedReader_IsExposedByRuleG6`, `TheClassificationSearch_AgreesWithReadingEveryClassification` (1,800 random systems, monotone and non-monotone compositions: every refusal group, link list, category and order of the search against the generic path that reads every classification), S-8 | The kernel states the whole-system rule; native components are an optimization it does not model, and so are carrying a joint cone's settled components by their selected readings (the whole cone is enumerated only for a refusal's category), semi-naive rounds, and the classification search (a table's rows and groundedness found per partial classification, with one consistent all-runtime reading witnessing self-support for every nonempty consistent row). A system whose groups refuse by different categories has no compared category; the categories of joint regions with settled rings are pinned by fixtures (`ARefusalsCategory_IsTheWholeCones_WhenASettledRingHasAnotherReading`, `AnOscillatorReadingSettledRings_StillDoesNotSettle`, `AnAmbiguousRegion_NamesEveryLinkOfItsCone`) | C# test | Proof of the decomposition and of the pruning: open |
| S-10 | Equations are what the source means | `SignatureAnalysis`, `WalkLiftingRoles`, `ResolveStaticCallable` | None | Inputs of S-8, compared for stability only; the shared role walk and `RequireSelectedComposition` (the rewrite's own lifts, in role-walk order, against the selected composition: same callees, first contributions in the same order with the same signature objects, including memo hits through shared rewrite segments, `OpenBodyLiftLog`; negative seam tests, host-DAG/tree regressions and exact trace-DAG work pins in `SelectionInvariantLiftLogTests`) are source and runtime checks | Source + C# test | AST-to-equation extraction is UNMODELED |
| S-11 | Origins (R1), sealing, projections, deferred units | `SealCompletion`, `CompletedStaticStructures` | `RecursiveOriginOracleTests`, `CycleOriginConsumerTests`, `RecursiveInferenceLifecycleTests`, `ASharedBody_HasOneEquation_AndBothContextsReadItsFact` | Origins are sealed after stabilization and are no part of the state (`SamePatterns` ignores records) | C# test | Unmodeled by design |
| S-12 | Resource limits, cancellation, concurrency, host behavior | `StaticQueryResourceBudget` | `AnExhaustedCompletion_IsAResourceRefusal_NeverNonSettling`, `Exhaustion_IsNeverTheSemanticRefusal` | No Lean counterpart | C# test | Not modeled |

The principal theorem dependency audit found at most `propext`, `Classical.choice` and `Quot.sound`; twelve signature theorem checks are pinned by `#guard_msgs` in
`SignatureCompletionGuards.lean`. No `sorry`, `native_decide` or new axiom.

## Front-end decisions (FD)

Lean has no front end. Every corpus of E-10 hands it a tree the C# front end already elaborated, so name resolution, open-head
classification and lifting are INPUTS of E-10 and S-10, not results. `lean/CoreTests/FrontEndDecisionCases.lean` (generated by
`FrontEndDecisionLeanArtifactTests` from `FrontEndDecisionCorpus`, built by `lake build CoreTests`) compares those decisions
with the specification functions of `lean/KatLang.lean` on 4,728 of 4,798 programs in the later 2026-12-16 recount below.
These include 4,680 of 4,750 corpus programs and all 48 members of the front-end witnesses. The generator runs
`ParameterDetector.DetectPrevalidated` and `ImplicitArgumentResolver.ResolvePrevalidated` over the same raw-source admission.
The complete pipeline supplies final name nodes, forwarding arguments, lifted calls and diagnostics. The SEM-2B sources include the
base, alpha-rename and declaration-reorder members, with the identity prelude used by `SemanticGeneratedCases`. Tutorial ids are
fence ordinals. The syntax parser rejected 68 programs (7 explorer, 53 LanguageSpec, 4 SEM-2B and 4 tutorial programs), and two
tutorial fences require module loading. No program was skipped for circular inference, and none is excluded as a reviewed
disagreement. The two load exclusions are `tutorial/fence-150` and `tutorial/fence-151`. Of the 4,728 admitted programs,
355 belong to six blocks with zero decision guards, including `()` and `P = 1 ⏎ 2`. Their IDs occur in the guarded partition. The same module compares clause grouping directly on the clause-grouping witnesses and on the clause groups of the LanguageSpec programs the parser accepts (FD-11).

**Authority (Q-35, owner decision 2026-11-30; constitution FORMAL-02).** Which result C# must implement is decided per helper:
`selectOwnedDeclaration` (FD-1) is NORMATIVE for a supplied owner chain, `Algorithm.elaborateClauseGroup` (FD-11) is NORMATIVE for
a complete ordered group of clauses representable in both models, `shouldTreatAsImplicitParam` (FD-7) is a PARTIAL executable
reference model of promotion, and Lean's load prose is descriptive (Q-63). Exposure classification is decided by THE EXPOSURE JUDGMENT (`deriveExposure`, Q-59, owner decision 2026-12-01), NORMATIVE for elaborated source and compared outside this module (E-18.12). Normative fixes the result C# must compute on the same
admissible inputs; it does not strengthen the evidence, and every row below still states a finite comparison.

The witnesses (`dotnet/tests/KatLang.Tests/FrontEndWitnesses.cs`, 16 programs) show lifting and forwarding decisions the four
corpora leave unshown or show under one spelling. No SEM-2B member holds a lifted reference or a refused forward (3,864 call
nodes, 4,904 positions including dot receivers; counted 2026-11-21 and unchanged in the recount of
2026-12-11 below). Its only slots whose role
the output shows are 12 callable callback slots, position 1 of `map`, `filter` and `reduce` in the tick block's `map`,
`map-fault`, `filter` and `reduce` cases, three members each. So each witness carries the SEM-2B member relation itself: the base
program, its alpha-rename (every name it binds or infers, renamed to a fresh pool) and its declaration-reorder (the root
declarations reversed). `Witnesses_KeepTheirDecisionsUnderRenamingAndReordering` requires the three members to show the same
decisions name for name, and `Witnesses_ShowTheReviewedDecisions` pins each base member's decisions by hand.

**The 2026-12-11 recount (`2394af51`).** The census was rerun at `2394af51`, the commit of the one declaration rule, by
the procedure below. The table counts each block's `#guard` lines with their ` -- xN` multiplicities once per named
program, using that program's corpus. The sharing count then keeps each emitted line once per block. The recount script
reproduces the counts recorded for the committed artifacts of earlier revisions, each extracted to a scratch file with
`git show <commit>:lean/CoreTests/FrontEndDecisionCases.lean`: at `3fb45cf5` (2026-11-23), 58,540 decisions and 34,797
guard lines in 1,759 blocks (34,859 module guard lines); at `2c8701d2` (2026-12-01) and `464e8072` (2026-12-02), 59,558
decisions, 53,476 lines before block sharing and 35,832 in 1,817 blocks (35,901 and 36,414 module guard lines); at
`e4731b63`, the FD-P1 control's 72 guard lines for 75 probes in 59 blocks naming 62 programs (36,486 module guard lines);
and at `e9a2d327` (2026-12-07), 59,992 decisions, 53,860 lines before block sharing and 36,144 in 1,824 blocks (36,814
module guard lines). The C# artifact check compares the generated text with the committed text after normalizing line
endings.

Since `e9a2d327` only the LanguageSpec corpus has changed: it has 954 programs instead of 896, 901 of them guarded instead
of 843, and 13,357 decision guards instead of 12,093. The coverage rows observed for the explorer, SEM-2B, tutorial and
witnesses equal their baseline rows, fingerprints included. The LanguageSpec row is a CORPUS REVISION with gains only over
the row adopted on 2026-12-08, and `CoverageBaseline` adopted it the same day (*The LanguageSpec row adopted*, below). The
FD-P1 control has 80 guard lines in 65 blocks naming 68 programs (4 explorer, 64 LanguageSpec), for 83 probes (9 explorer,
74 LanguageSpec): 55 of them, on 53 lines, are refused as a local-only read (2 explorer, 53 LanguageSpec), and 28 answer
as at detection (7 explorer, 21 LanguageSpec). FD-11 compares 918 LanguageSpec groups (863 ordinary, 55 families) under
567 guards over the 901 accepted programs; these counts became the FD-11 floors the same day (below).

At `2394af51`, 4,677 of 4,747 programs were guarded, including all 48 witness members.

**Formula inputs selected by name (2026-12-16, over `c774b636`).** The owner decision recorded under FD-F1 and FD-F2 below
removed the by-shape supply, and the artifact was regenerated with seven new LanguageSpec cases. The recount script gives,
for the artifact committed at `c774b636` and for the regenerated one: 4,710 of 4,780 and 4,717 of 4,787 programs, 62,108
and 62,196 decision guards, 37,823 and 37,897 emitted guard lines in 1,899 and 1,905 blocks, and 38,586 and 38,668 module
guard lines. Only two corpora differ. LanguageSpec goes from 934 guarded of 987 programs with 14,209 decision guards to
941 of 994 with 14,306, and its `forwardingSource` guards from 139 to 145: the retained case loses its second guard and
the seven new cases add seven. The witnesses keep their 48 programs and go from 963 decision guards to 954, all nine of
them `forwardingSource` guards (54 to 45): each of their nine by-shape occurrences under another name carried two guards
and now carries one. The explorer, SEM-2B and tutorial lines of the two recounts are identical. The decision census and
FD rows below use the 2026-12-16 partition, including the 33 LanguageSpec programs added between `2394af51` and `c774b636`.
Of the 62,196 decisions, 55,961 lines remain after combining identical guards within a program. Sharing identical blocks
saves 18,064 more lines. The 38,668 module guards include 37,897 decision lines, 80 FD-P1 controls, 626 `groupsAs` guards,
three `exposesFirstBranchOpenLeak` checks, 52 role-table guards, three prelude guards and seven partition guards.

**Inline carriers publish as named (2026-12-16, over `a1dfe6c3`).** The owner decision recorded under PROP-06 (Option B)
changed no front-end decision. It added eleven LanguageSpec cases to `conformance/features/property-cache.json`, and the
artifact was regenerated with them. The recount script gives, for the artifact committed at `a1dfe6c3` and for the
regenerated one: 4,717 of 4,787 and 4,728 of 4,798 programs, 62,196 and 62,418 decision guards, 37,897 and 38,089 emitted
guard lines in 1,905 and 1,915 blocks, and 38,668 and 38,868 module guard lines. Only the LanguageSpec lines of the two
recounts differ: 941 guarded of 994 programs with 14,306 decision guards become 952 of 1,005 with 14,528. The 222 added
guards are 87 `selectOwnedDeclaration`, 87 `elaboratesToParameter`, 42 `promotes`, 2 `ownedConflicts` and 4
`validOwnedDeclarations` guards. Its `forwardingSource`, `liftingSlotRole`, open-head and family-signature guards are
unchanged, as is the FD-P1 control. The eleven programs form ten new blocks:
`cache-anonymous-calculation-block-has-no-publication-binding` shares the block of
`cache-inline-carrier-call-establishes-target-entry`, having the same levels and decisions.
Of the 62,418 decisions, 56,167 lines remain after combining identical guards within a program. Sharing identical blocks
saves 18,078 more lines. The 38,868 module guards include 38,089 decision lines, 80 FD-P1 controls, 634 `groupsAs` guards,
three `exposesFirstBranchOpenLeak` checks, 52 role-table guards, three prelude guards and seven partition guards. The
decision census and the FD rows below use this later partition. `CoverageBaseline` keeps the LanguageSpec row adopted
earlier that day (below): the eleven programs pass `CoverageRatchet_GuardedDecisionsCannotSilentlyShrink` as gains, and
the FD-11 floors of 2026-12-11 were not raised. One exact pin moved: two of the cases bind a `meta` parameter in a clause
head (`Capture(meta c)`), so `ExpectedCorpusMetaBinderGroups` goes from 75 to 77.

From the repository root, `python scripts/recount-front-end-decisions.py lean/CoreTests/FrontEndDecisionCases.lean` prints the
counts by corpus and Lean function and checks membership against the guarded and skipped ID lists. Promotion combines `promotes`,
`promotesIn` and `ambiguousAt`. The FD-P1 control's `afterExposureAt` guards are not decisions; the script prints them on a
line of their own, and on a second line the coverage baseline's two control measures by corpus (below). It skips the
clause-grouping comments, which also open with a LanguageSpec id: from `c120aa6e`, which added them, until 2026-12-02 they
stopped the script. To print the input counts and fingerprints of all five corpora, run
`dotnet test dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter CoverageRatchet_GuardedDecisionsCannotSilentlyShrink --logger "console;verbosity=detailed"`.
Its output gives `CoverageByCorpus` and all 59 fields of `Totals.Of` for each corpus, including the FD-10 slot denominators.
The generated module's opening `Partition:` comment gives the separate FD-11 grouping counts and exclusions.
[Generated partition](../../lean/CoreTests/FrontEndDecisionCases.lean)

The input checks run with `dotnet test dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter FrontEndDecisionLeanArtifactTests`.
`SkippedPrograms_AreExactlyTheEnumeratedReasons` checks exclusions.
[Test definitions](../../dotnet/tests/KatLang.Tests/FrontEndDecisionLeanArtifactTests.cs)

**Coverage baseline (2026-12-02).** The coverage ratchet keeps one row per corpus (`CoverageBaseline`): the corpus's program
count, a fingerprint of its inputs and 27 measures over its guarded programs, two of them the FD-P1 control's (added
2026-12-03, below). `CoverageRatchet_GuardedDecisionsCannotSilentlyShrink`
checks the input count (including skipped programs) and each guarded measure against that corpus's row. Until
2026-12-02 the 25 floors were pooled across corpora. The guarded program and name occurrence floors were 4,024 and 17,778
against counts of 4,611 and 23,147. Between the ledger's table of 2026-11-21 (`1da02bc0`) and the recount of 2026-12-01 at
`2c8701d2` the tutorial went from 189 fences to 180 and from 184 guarded programs to 174 while the pooled guarded count grew
from 4,091 to 4,611.
`CoverageRatchet_CatchesALossInOneCorpusThatAGainInAnotherHides` shows the difference on the current corpora: nine guarded
tutorial programs lose their coverage and the same nine count again in the explorer, so all 27 pooled sums stay equal and only
the tutorial's row fails. Moving a single skipped fence also fails the tutorial input floor while every guarded measure stays equal.

The fingerprint covers the ordered program ids and sources. It uses the first 16 hex digits of SHA-256 over each UTF-8
`id + "\n" + source + "\n\0"`, with CRLF normalized to LF. A shortfall with the same fingerprint reports ACCIDENTAL LOSS.
With a different fingerprint it reports CORPUS REVISION. A source change can coincide with a collector regression. Check
the corpus diff to establish which programs and decisions account for the shortfall. For a deliberate reduction, confirm the
counts in the regenerated artifact with the recount script and record the revision, old and new row, and reason here before
adopting the observed row printed by the test. Gains pass, and a recount may raise the rows.

**FD-P1 control coverage (2026-12-03).** Each row also counts the FD-P1 control (below): the programs whose block emits a
control guard beside the detector guard it re-asks, and the pairs whose control answers as at detection. The detector guard
sits at the same level and name: `promotesIn … == some false` beside `.refusedLocalOnly` or `.resolved`, `== some true`
beside `.promoted`, `ambiguousAt` beside `.ambiguous`. The two site definitions must select the same path over the
detected and classified trees respectively, and their printed tree bodies must differ. Each named program contributes
once to its corpus's controlled program count. Each matching pair contributes its shared ` -- xN` multiplicity (one
by default) to that program's probe count. The refusals have no floor, because `ExposureSensitivePromotions` pins each
one with its emitted pair. Before this revision, `Totals` computed the control's programs, probes and refusals and only the
artifact's pooled partition line showed them. A disposable test at `cdff4c52` (removed again) showed that any of the 12
controlled programs with no listed probe (2 explorer, 10 LanguageSpec) could lose its control, its detected tree standing
in for its classified one, with no per-corpus or pooled shortfall. It also showed that an artifact without its 24 answering
control lines (25 probes) still passed the refusal checks and left every row unchanged. Rerun against the new rows, each of
the 12 losses fails exactly its own corpus's row on both measures, and the artifact without those lines fails the explorer
row (controlled programs 2 < 4, answering probes 0 < 7) and the LanguageSpec row (48 < 58, 0 < 18).
`CoverageRatchet_CatchesAControlLossTheRefusalChecksPass` keeps one such case. `open-local-only-member-is-a-second-provider`
shares its block with the explorer program `special__openLocalOnlyMemberIsASecondProvider`, which heads it. When the
LanguageSpec program loses its control, the artifact generated for that variant passes the refusal checks and only the
LanguageSpec row fails, as an ACCIDENTAL LOSS, on exactly the two control measures (controlled programs 57 < 58, answering
probes 17 < 18). Removing either guard, routing the control site to the detected tree, or printing the detected tree as the
classified tree drops both rows by one on both measures. Lean still accepts the ambiguous answer over the detected tree
alone. `scripts/recount-front-end-decisions.py` prints both measures by corpus.

The rows were counted on 2026-12-02 at `464e8072`, whose decision counts equal those of `2c8701d2` (2026-12-01),
and every measure stands at its row. The two FD-P1 control rows were counted on 2026-12-03 at `cdff4c52`, over the artifact
unchanged since `e4731b63`. The last column is the pooled sum, with the former pooled floor in parentheses.

| Measure | Explorer | LanguageSpec | SEM-2B | Tutorial | Witnesses | All (former floor) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Programs | 2,821 | 888 | 744 | 180 | 48 | 4,681 |
| Fingerprint | `14ba50b5792e5f5e` | `78e804310061e547` | `ed157409851cf14a` | `a13ecf339f1c9021` | `402511bb2da01cd9` | |
| Guarded programs | 2,814 | 835 | 740 | 174 | 48 | 4,611 (4,024) |
| Name occurrences | 8,817 | 4,239 | 8,917 | 835 | 339 | 23,147 (17,778) |
| Parameter verdicts | 3,287 | 1,165 | 3,318 | 286 | 111 | 8,167 (6,169) |
| Open heads | 42 | 111 | 0 | 3 | 0 | 156 (92) |
| Parameter-owned open heads | 0 | 9 | 0 | 0 | 0 | 9 (9) |
| Clause families | 57 | 59 | 22 | 16 | 9 | 163 (106) |
| Families with no lifting signature | 5 | 15 | 0 | 7 | 3 | 30 (21) |
| Levels with a forwarded parameter | 70 | 52 | 0 | 9 | 21 | 152 (81) |
| Promotion probes over an owner chain | 4,729 | 1,847 | 3,400 | 398 | 150 | 10,524 (8,364) |
| Promotion probes over an encoded tree | 34 | 103 | 0 | 5 | 6 | 148 (70) |
| Promoted names | 199 | 144 | 0 | 69 | 0 | 412 (154) |
| Names resolved through an open | 15 | 72 | 0 | 2 | 3 | 92 (36) |
| Ambiguous probes | 3 | 5 | 0 | 1 | 0 | 9 (9) |
| FD-P1 controlled programs | 4 | 58 | 0 | 0 | 0 | 62 (none) |
| FD-P1 control probes answering as at detection | 7 | 18 | 0 | 0 | 0 | 25 (none) |
| Own forwarding sources | 65 | 27 | 0 | 3 | 12 | 107 (45) |
| Captured forwarding sources | 2 | 20 | 0 | 2 | 0 | 24 (9) |
| Forwarded forwarding sources | 176 | 80 | 0 | 12 | 21 | 289 (113) |
| Unavailable sources | 2 | 11 | 0 | 0 | 12 | 25 (20) |
| Unavailable sources from bare-forwarding reports | 0 | 5 | 0 | 0 | 9 | 14 (13) |
| Collision-checked levels | 121 | 381 | 81 | 12 | 3 | 598 (225) |
| Levels with a reported collision | 0 | 6 | 2 | 0 | 0 | 8 (8) |
| Validity-checked chains | 187 | 352 | 81 | 13 | 3 | 636 (213) |
| Value roles shown | 6 | 7 | 0 | 1 | 24 | 38 (35) |
| Unliftable-family reports | 0 | 0 | 0 | 0 | 3 | 3 (3) |
| Callable roles shown | 251 | 71 | 12 | 20 | 36 | 390 (335) |
| Multi-name refusals | 0 | 0 | 0 | 0 | 3 | 3 (3) |

**The LanguageSpec row adopted (2026-12-11, over `2394af51`).** The table above keeps the rows as counted on 2026-12-02
and 2026-12-03. The recount of 2026-12-11 (above) observed a LanguageSpec CORPUS REVISION with gains only, so under the row
adopted on 2026-12-08 a later loss up to those gains would have passed. `CoverageBaseline` now holds the observed row (954
programs, fingerprint `2b8e5bf28a693e1f`). It has 901 guarded programs, 4,869 name occurrences, 1,349 parameter verdicts,
119 open heads, 2,050 promotion probes over an owner chain and 111 over an encoded tree, 77 names resolved through an open,
64 FD-P1 controlled programs, 21 control probes answering as at detection, 477 collision-checked levels, 462
validity-checked chains and 76 callable roles shown; the other 15 measures are unchanged. The replaced row, observed by the
recount of 2026-12-07 at `e9a2d327` and adopted on 2026-12-08 at `5dad80a5`, had 896 programs, fingerprint
`19595f94f8867f54`, and 843, 4,415, 1,213, 111, 1,891, 103, 72, 58, 18, 395, 376 and 71 on those twelve measures. The
explorer, SEM-2B, tutorial and witness rows still equal the rows observed at `2394af51`, fingerprints included.

The adoption of 2026-12-08 was checked by a disposable control outside the checkout. It used a separate build with an extra
source file, injected through `CustomAfterMicrosoftCommonTargets` into an ignored artifacts directory. The control skipped
the guarded program `exported-property-refused-through-callable-of-its-own-call` as circular inference, keeping its id and
source. Against the row adopted that day the ratchet failed as an ACCIDENTAL LOSS on six measures:

- guarded programs 842 < 843;
- name occurrences 4,404 < 4,415;
- parameter verdicts 1,210 < 1,213;
- promotion probes over an owner chain 1,888 < 1,891;
- collision-checked levels 394 < 395;
- validity-checked chains 374 < 376.

Against the row it replaced the same loss passed, because every measure still exceeded that row. Without the control, both
builds passed. The control was not rerun for the row of 2026-12-11.

**The witness and LanguageSpec rows adopted (2026-12-16, over `c774b636`).** Selecting every formula input by name (FD-F1,
FD-F2) is a DELIBERATE REDUCTION of one witness measure. Against the row above the ratchet reported the witnesses as a
CORPUS REVISION with own forwarding sources 3 < 12. The recount script confirms the regenerated artifact (*Formula inputs
selected by name*, above), and `CoverageBaseline` holds the two observed rows.

- **Witnesses.** 48 programs before and after. The fingerprint goes from `402511bb2da01cd9` to `c93fb49fd42b6f09` because
  four witness ids were renamed; no source changed. Own forwarding sources go from 12 to 3, captured from 0 to 3 and
  unavailable sources from 12 to 18. The other 24 measures are unchanged, including 21 forwarded sources and 9
  unavailable sources from bare-forwarding reports. Nine reads changed their source: the six of
  `differently-named-collector-supplies-nothing` and `differently-named-collector-supplies-no-sequence-group` are no longer
  made, and their references are refused at a closed value operand; the three of
  `enclosing-binding-supplies-the-grouped-collector` come from the enclosing binding. The three own reads left are those of
  `same-named-collector-is-the-own-read`.
- **LanguageSpec.** Gains only. The replaced row is the one adopted on 2026-12-11 (954 programs, fingerprint
  `2b8e5bf28a693e1f`). The observed row has 994 programs, fingerprint `f4cc8e97ea57d20d`, 941 guarded programs, 5,253 name
  occurrences, 1,491 parameter verdicts, 62 clause families (16 with no lifting signature), 53 levels with a forwarded
  parameter, 2,148 promotion probes over an owner chain, 28 own, 23 captured and 81 forwarded sources, 13 unavailable
  sources, 505 collision-checked levels, 499 validity-checked chains and 85 callable roles shown. On those fourteen
  measures the replaced row had 901, 4,869, 1,349, 59, 15, 52, 2,050, 27, 20, 80, 11, 477, 462 and 76. The other 13
  measures are unchanged. Of the 40 added programs, 33 were in the corpus at `c774b636` and had passed as gains. This
  change adds seven grouped-collector cases, and its forwarding counts moved by two own reads, three captured reads, one
  forwarded read and one unavailable source in those cases, and by one read from own to unavailable in the retained
  `forwarding-single-collector-by-shape`.

The explorer, SEM-2B and tutorial rows are unchanged. No disposable control was run for the two rows of 2026-12-16.

**The explorer row adopted (2026-12-17, over `7e54444b`).** Gains only. Removing the internal join node (Q-53) added six
explorer specials, all guarded: three spread rows of a written group and three reads of one property entry. The replaced row
is the one of the table above. The observed row has 2,827 programs, fingerprint `a7bab4acd3821715`, 2,820 guarded programs,
8,834 name occurrences, 44 open heads, 4,731 promotion probes over an owner chain and 42 over an encoded tree, and 17 names
resolved through an open. The other 21 measures are unchanged. The LanguageSpec, SEM-2B, tutorial and witness rows are
unchanged, and no disposable control was run.

The recount script gives, for the artifact committed at `7e54444b` and for the regenerated one: 4,729 of 4,799 and 4,735 of
4,805 programs, and 62,538 and 62,586 decision guards in 1,916 and 1,919 blocks. Only its explorer line differs: with the six
specials the explorer row of the census below is 2,820 / 2,827, 23,396, 4,773, 245, 257 / 4,020, 0 / 121 and 0 / 187. The
census is older than `7e54444b`, where the LanguageSpec already had 14,613 decision guards and the tutorial 175 / 181 programs
with 2,193.

**Call-owned carrier rows (2026-12-18, over `ed40295b`).** The eight `cache-*-carrier-owner-*` cases
add eight guarded LanguageSpec programs. The generated decision corpus has 4,751 guarded programs
of 4,821 in 1,927 blocks. The eight `Capture(meta c)` declarations move `ExpectedCorpusMetaBinderGroups`
from 85 to 93. The exposure and front-end decisions are unchanged. The change to row entry is E-20 (vi).

**The inline-carrier cells (2026-12-17, over `9cb1eb2f`).** The owner decision on the cell of an inline carrier (FWD-04,
option (a)) changed no front-end decision. It added eight LanguageSpec cases to `conformance/features/property-cache.json`,
and the artifact was regenerated with them. The recount script gives, for the artifact committed at `9cb1eb2f` and for the
regenerated one: 4,735 of 4,805 and 4,743 of 4,813 programs, 62,586 and 62,839 decision guards, 38,173 and 38,351 emitted
guard lines in 1,919 and 1,925 blocks, and 38,954 and 39,137 module guard lines. Only the LanguageSpec line differs: 952
guarded of 1,005 programs with 14,613 decision guards become 960 of 1,013 with 14,866. The 253 added guards are 113
`selectOwnedDeclaration`, 113 `elaboratesToParameter` and 27 `promotes` guards. `CoverageBaseline` is unchanged, because the
eight programs pass the ratchet as gains. One exact pin moved: each of the eight cases binds a `meta` parameter in a clause
head (`Capture(meta c)`), so `ExpectedCorpusMetaBinderGroups` goes from 77 to 85.

The decision census by corpus, recounted on 2026-12-16 over `a1dfe6c3` with the eleven inline-carrier cases added:

| Corpus | Guarded / total programs | Decision guards before sharing | Promotion | Forwarding | Slots showing a role / candidate positions | Conflicting levels / checked | Invalid chains / checked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Explorer | 2,814 / 2,821 | 23,348 | 4,763 | 245 | 257 / 4,020 | 0 / 121 | 0 / 187 |
| LanguageSpec | 952 / 1,005 | 14,528 | 2,301 | 145 | 92 / 2,535 | 6 / 507 | 12 / 503 |
| SEM-2B | 740 / 744 | 21,430 | 3,400 | 0 | 12 / 4,904 | 2 / 81 | 2 / 81 |
| Tutorial | 174 / 180 | 2,158 | 403 | 17 | 21 / 474 | 0 / 12 | 0 / 13 |
| Witnesses | 48 / 48 | 954 | 156 | 45 | 60 / 189 | 0 / 3 | 0 / 3 |
| All | 4,728 / 4,798 | 62,418 | 11,023 | 452 | 442 / 12,122 | 8 / 724 | 14 / 787 |

The slot-role numerator counts guards. Each denominator in the last two columns counts guards, one per level or chain.
The forwarding column counts the 419 reads and 33 unavailable sources of FD-8. Each occurrence has one guard. In table
order, the reads / synthesized calls are 243/128, 132/97, 0/0, 17/14 and 27/27. FD-9 uses `ownedConflicts` for levels and
`validOwnedDeclarations` for chains. The other 48,990 guards cover the owner walk at every name occurrence and open head
(24,412), the parameter-node check (24,248), open-head elaboration (164) and family signatures (166).

Before the eleven inline-carrier cases, in the formula-input recount over `c774b636`, the LanguageSpec row was 941 / 994,
14,306, 2,259, 145, 92 / 2,507, 6 / 505 and 12 / 499. The other four rows were the same. The artifact header gives the
candidate positions for all corpora together (12,094 then, 12,122 now); the 28 added positions are the LanguageSpec's,
since no other corpus changed.

In the 2026-12-11 census at `2394af51`, the LanguageSpec row was 901 / 954, 13,357, 2,161, 139, 83 / 2,297, 6 / 477
and 12 / 462. The witness row had 963 decisions and 54 forwarding guards. The other three rows were unchanged.
The 455 forwarding guards then covered 420 reads, 25 unavailable sources and a second guard for each of the 10 by-shape
supplies. Reads / synthesized calls were 243/128, 127/92, 0/0, 17/14 and 33/33.

At `2394af51`, sharing leaves 37,254 emitted guard lines in 1,876 blocks, 60.8 % of the 61,256 decision guards. Emitting a
program's identical guards once with their multiplicity removes 6,200 lines (55,056 remain), and programs sharing a block
remove 17,802 more. Reusing a block within one corpus accounts for 16,840 of those 17,802 lines: 13,233 within the
explorer, 2,912 within SEM-2B, 683 within the LanguageSpec and 12 within the tutorial. All 34 programs of each of the
explorer's 65 value templates have the same levels and decisions. Those 2,210 programs fall into 37 blocks, and the 604
admitted `special__` programs into 450 (12 shared with the templates). A block names more than
one program for 2,446 of the 2,814 explorer programs, 299 of the 740 SEM-2B programs (a case's base and declaration-reorder
share 25 blocks, its base and alpha-rename one, and the other 247 programs share with other cases), 267 of the 901
LanguageSpec programs, 63 of the 174 tutorial fences and 1 of the 48 witness members; 96 blocks name programs of two or
three corpora. The module has 37,972 guard lines: these 37,254, the FD-P1 control's 80, 576 clause-grouping guards (573
`groupsAs`, 6 on the witness groups and 567 on the 918 LanguageSpec groups, and 3 `exposesFirstBranchOpenLeak`, one on a
witness and two on LanguageSpec families), and the 52 role-table, three prelude and seven partition guards. The
clause-grouping checks are module-level, not decisions of the census. FD-F1 and FD-F2 below record the by-shape supply,
which the owner decision of 2026-12-16 removed. Their programs and every other comparable decision stay in the differential.

Elaboration was not retimed in the 2026-12-11 recount; the timings below stay attributed to the revision they measured.
On 2026-12-01 at `2c8701d2`, the shared module took **299 s** to elaborate, and the same inputs expanded to one block per
program and one guard per decision took **773 s** (773/299 = 2.59×). Each command ran once to exit on the same checkout with
existing dependency oleans. The expanded file had 4,611 program blocks and 59,627 guard lines including that revision's 69 module-level
guards. To reproduce, add `--expanded <new-scratch-file.lean>` to the recount command above. From `lean/`, time
`lake env lean CoreTests/FrontEndDecisionCases.lean` followed by `lake env lean <absolute-path-to-scratch-file.lean>`.

An earlier series on the same revision recorded 274, 354 and 290 s shared and 563 and 643 s expanded. Its timer checked for
exit after 15-second sleeps and sampled machine load before checking again. Those elapsed times include the final polling delay.
The largest sampled peak working sets were 1,752 MiB shared and 2,674 MiB expanded. Another build started during the second
expanded run. All five elaborations succeeded.

The 2026-11-18 record (`36bd800f`) gave 20.8 s shared / 81.0 s expanded for the previous module and 95.4 s / 305.9 s for the
module before slot roles and witnesses. Those workloads were not retimed. On 2026-11-20 `lake build CoreTests` built an earlier
slot-role module in 174 s under concurrent machine load (`90b20747`). That load was not recorded well enough to reproduce the
timing. The Lean CI job has a 40-minute budget.

| Id | Proposition, domain | Definition concerned | Result | Premises | Category | Remaining bridge |
| --- | --- | --- | --- | --- | --- | --- |
| FD-1 | The owner walk selects what C# selects for a written name: a parameter, a property or nothing, and the deciding level | `selectOwnedDeclaration`; C#: the owned-binding fact of the detection's own static-structure operation (`StaticStructureOperation.Binding`, the query `ParameterDetector.ShouldRewriteAsParam` and `ElaboratedScopeLookup.SelectOwnedDeclaration` read) | 24,248 name occurrences (2,042 of them dot-edge fallback names) and 164 open heads. Independently, [`OwnershipConformanceTests`](../../dotnet/tests/KatLang.Tests/OwnershipConformanceTests.cs) compares elaboration with the hand-written owner inputs and expected selections in `ownershipConformanceInputs` ([NameOwnership.lean](../../lean/CoreTests/NameOwnership.lean)) | The chain is rebuilt from the DETECTED tree's nesting (a body's stored parameter patterns and property names, a clause body's head binders), never from the verdicts, and each level's scope key must have the enclosing level's key as its parent. The outermost level is C#'s semantic prelude; the members of Lean's `preludeAlg` are guarded to be among its properties | C# differential | Universal agreement: OPEN (the walk is normative by decision, Q-35; the comparisons are finite). A level's inferred PARAMETERS are C#'s own inference, checked against promotion (FD-7) only where promotion's question is asked |
| FD-2 | A written name elaborates to `.param` exactly when the walk selects a parameter | `elaboratesToParameter`; C#: the `Expr.Param`/`Expr.Resolve` node parameter detection left | The same 24,248 occurrences (8,515 parameters). Of the 24,412 classified names and open heads, 23,204 are confirmed, by source span, to be the same node in the complete pipeline's tree (Q-04: a later pass never re-selects a binding), and none was found changed or removed there | As FD-1. The node and the binding fact must agree or generation throws | C# differential | As FD-1. The other 1,208 are names the parser synthesized (the plumbing of an assignment deconstruction): they are guarded, but carry no span to confirm against the final tree |
| FD-3 | The head of a static `open` target is a parameter read exactly when a CALLABLE binding owns it | `elaborateOpenHead`; C#: `ParameterDetector.ClassifyOpenTargetHeads` | 164 open heads, 9 of them parameter-owned: a written parameter (three times, once with a qualified target), a collecting parameter, a grouped binder, an inferred parameter, a branch binder, and a written parameter and a branch binder each captured by a nested body (eight `ownership-open-target-*` spec cases and `ownership-open-qualified-target-parameter-rejected`) | The chain omits the never-called program root's phantom signature (its inferred and forwarded names) | C# differential | No META binder owns an open head in the corpora |
| FD-4 | A clause family's lifting signature, or none | `familyLiftingSignature?`; C#: `ImplicitArgumentResolver.DeriveFamilyLiftingSignature` | 166 families (31 with no signature) | 1 family is not guarded: its head holds a literal the Lean core cannot spell (`1.5`) | C# differential | A META clause binder has no Lean spelling (`Pattern.bind` carries only its collecting flag); none occurs in the corpora. A collecting clause binder is Lean's `.bind name true` (Q-47, 2026-11-27): a family head holds one only inside a structural pattern of an argument, where it names no position (`Pattern.positionName?`), so the lifting signature still names whole argument slots |
| FD-5 | The role a call gives a supplied position | `liftingSlotRole`; C#: `FormulaLiftingRoles.SlotRole` | The WHOLE table: 26 callee kinds (dynamic, user, family, strict value, each of the 22 builtins), positions 0..4, position known and after a spread — 260 roles | Table-complete. FD-10 applies the table to written calls | C# differential | None for the table |
| FD-6 | Front-end scope still outside the differential | `forwardParameter`, `liftsBareValueReference`, `Algorithm.liftingCalleeKind?` and `Algorithm.liftingSignature?` per written call, alias formation, `bareForwardingArgument` and its row functions, and META clause binders (exposure classification has its own executable specification and comparison since Q-59: E-18.12) | FD-10 reads the role of a written slot from the pipeline's output and the callee's kind from C#'s invocation endpoint; Lean's OWN classification of a written callee and its lifting signature are not compared. FD-8 reads bare forwarding only where a refusal is one unbound fixed capture's | The resolver is not instrumented. Its walk (`WalkLiftingRoles` over the private `ILiftingWalkSink`) hands each call's callee kind and argument roles to its two sinks and keeps neither; the existing observer exposes aggregate work and, per open body, the first value-role reference to each callee (`OnSignatureSelection`). A per-call record would be new work on every call of every resolution, or a third sink instantiation selected per body. Participation and OD-B have no Lean promotion function | Open | Lean's callee kind and lifting signature per written call; a slot that holds no role-sensitive reference; a refusal shared by several unbound names; bare forwarding's verdicts on a pattern's form |
| FD-7 | Promotion at an inferring level | `shouldTreatAsImplicitParam` against the detector's `IsInput` and `InferenceBinding` for each candidate name | 11,023 probes over candidates of 9,763 inferring levels. C# promoted 412, resolved 10,602 (97 through opens), and found 9 ambiguous. Lean reproduced all nine `ambiguousOpen` results for the queried name | 10,867 probes use the level's declared properties and the Lean prelude. The other 156 use a property or branch site in the resolved provider tree of 116 programs, before exposure classification (FD-P1). Excluded inputs comprise 326 established parameter bindings, 850 nonparticipating or OD-B-exempt names and 41 occurrences of C#-only prelude bindings. Over open chains, 17 candidates are in programs with invalid open targets, one tutorial program contains a fractional literal the Lean encoder rejects, and 2 candidates of one explorer program (`special__huntGenExpoAX0006Pair`) belong to an anonymous callback block, which has no property path to address | C# differential | Finite evidence over the stated lookup contexts. The probe is a partial reference model by decision (Q-35), with two boundaries. A C#-only prelude member is one: Lean's `preludeAlg` lacks it, so in `Direction = sign(change)` C# resolves `sign` while a probe over Lean's prelude alone would promote it, and the probe is never asked. An invalid open target is the other: the probe propagates the target's failed lookup with its open context, while C# reports `UnresolvedOpenTarget` and still decides the candidate (`open Missing` / `Adjusted = amount + 1` promotes `amount`); such a program is not asked over its tree, and the probe's own behavior there is guarded in `CoreTests/NameOwnership.lean`. Pinned by `FrontEndHelperAuthorityTests` |
| FD-8 | Source of each automatically forwarded capture, and of a refused one where the refusal names one binding | `forwardingSource` against the resolver's synthesized reads, each detected-to-resolved signature delta, and attributable refusals | 419 reads in 266 synthesized calls (99 own, 30 captured, 290 forwarded), none in SEM-2B (recounted 2026-12-16; 420 reads in 267 calls, 107 own, 24 captured and 289 forwarded on 2026-12-11). In `family-nested-collector-forwards-the-whole-slot`, both `head` and `items` are own reads in the reconstructed list argument. Every read is under the name its callee requests: the 10 own reads that the by-shape supply made under another name are gone (FD-F1, FD-F2). 33 unavailable sources: 19 at closed value operands, 14 from bare-forwarding reports (25, 11 and 14 on 2026-12-11) | Each callee's Q3 invocation endpoint supplies its signature independently of the corresponding ordered argument reads. Repeated captures count at every occurrence. The resolver's synthesis counter checks the number of attributed calls. The names a synthesized call reads must be exactly the names its callee requests, in order, or generation throws. An added parameter must have a matching read. A captured read denotes the nearest completed enclosing binding. A REFUSAL is one observation, a reference left bare: at a closed operand in a known value position it names a binding exactly when ONE requested name has no parameter binding there (the detector's owned-binding fact; a refusal with none unbound throws), and at a closed lone row `UnforwardableParameter` is reported once per parameter, matched by the reported parameter at the whole row span, including a dotted reference. An unbound fixed capture is attributable even beside a structural mismatch | C# differential | In each of the three members of `two-unbound-names-share-one-refusal`, two unbound names share one bare reference. Its single refusal cannot be attributed to either name. 5 bare-forwarding reports concern a pattern's form, `bareForwardingArgument`'s decision (FD-6). General call-slot roles are FD-10 |
| FD-9 | Names that collide with completed parameters of this or an enclosing level | `conflictingOwnedNames` and `validOwnedDeclarations` against `ParameterPropertyCollisionValidator` diagnostics | 724 declaring levels (8 conflicting names in 8 levels: 6 LanguageSpec, 2 SEM-2B) and 787 innermost chains (14 invalid: 12 LanguageSpec, 2 SEM-2B) | Diagnostics must match all written name spans of each reported declaration, including each clause name. The root's phantom signature counts against the root's own declarations. Nested levels use the callable chain, which omits that signature. Levels without a possible name collision are elided unless C# reports one | C# differential | The supplied owner chain carries the root exception. The Lean function has no separate root rule |
| FD-10 | The role of a written argument observed in the pipeline's tree or diagnostics | `liftingSlotRole` at the selected C# callee kind, argument position and spread state | 442 slots in 392 programs. There are 38 VALUE observations (35 synthesized calls and 3 `UnliftableClauseFamily` reports at the supplied reference) and 404 CALLABLE observations (the rewritten slot retains a bare reference whose lift was available). All five callee kinds occur. Builtins exhibit both roles, including after a written spread (`reduce` callable, `take` value) | The test reads the Q3 invocation endpoint of a name or selected member, including a parenthesized member callee. Strict-value classification checks the prelude registry's algorithm identities. A callable declared inside an inline `open` is a user callee even though the block is rooted at the prelude. A selected fallback supplies its receiver at position zero. Runtime-decided edges use the dynamic row for their written arguments. A bare reference shows CALLABLE when the body can infer its inputs or bind every requested name. The C# role table must agree with the observed slot. Lean then checks that role at the supplied C# classification | C# differential | The independent census counts 12,122 candidate positions on 9,363 call nodes. Of these, 375 are dot receivers outside the argument supply, 604 are parser-synthesized, 10 follow an inserted spread whose position is unclear, 24 stay bare where a lift could have been refused, and 10,667 yield no role evidence; the other 442 are the slots this row compares. Zero positions lack a static callee classification, and zero lack a final counterpart. The output alone cannot distinguish user from dynamic or family from strict-value callees, which give the same roles |
| FD-11 | Clause grouping: the algorithm a complete, ordered same-name group of clauses elaborates to — ordinary or family, the installed parameter patterns, and a family's clause order, heads and open ownership | `Algorithm.elaborateClauseGroup`; C#: `Algorithm.ElaborateClauseGroup` at the parser's own call, recorded by `ClauseGroupObservations` (`Parser.ParseSyntaxObservingClauseGroups`) | 1,067 groups under 634 `groupsAs` guards. The 6 groups of 3 clause-grouping witnesses (`ClauseGroupingDifferential.Witnesses`): 3 ordinary (`Quote(rate)`, whose body declares a property; `Shift(x, (y, z), [w], *rest)`, whose body opens a library; the empty written head `Answer()`) and 3 families (the lone literal head `Zero(0)`, whose body opens a library; `PriceFor`, the X-10 witness, with an `open` in its first clause and none in its sibling; `Total`, list heads holding a collector). And every clause group with a Lean spelling of the 952 LanguageSpec programs the parser accepts (`ClauseGroupingDifferential.Corpus`, added 2026-12-02): 1,061 groups of 664 programs, 1,003 ordinary and 58 families (2 of one clause, 50 of two, 6 of three or more), under 628 guards, since groups that print identically, whatever their names, share one guard that names each of them. Each `groupsAs` guard applies Lean's helper to the encoded clauses and requires C#'s result, compared whole through the total structural printer, and `exposesFirstBranchOpenLeak` checks on `PriceFor` and on the three LanguageSpec families with a first-clause `open` beside an open-less sibling (two guards) that the modeled X-10 copy fails from either side. The actual C# mutants and the effect of inline target sharing are recorded below. Scratch mutation run, Lean side (2026-12-01): a Lean helper with the X-10 behavior fails `PriceFor` only; the X-10-shaped C# result fails it; Lean evaluates the witness program to `100, 2` under its own grouping and to `100, 100` under the X-10 shape. The C# side (2026-12-02) is the negative control below | The clauses are the ones the parser handed to the call, in written order, with their parsed bodies; the parser records the helper's return before applying the output-spreading marker. The marker regression compares the encoded inputs and results of marked and unmarked declarations (`ClauseGrouping_ObservesTheHelperBeforeTheParserMarksItsResult`). A LanguageSpec program is admitted when its parse reports no error (the 53 it rejects, the decision corpus's own syntax-error count, hold 32 recorded groups, not compared). A group is left out only for a reason decided from its heads and raw bodies: a META binder (77 groups), a body still holding a Grace marker (5), a head literal the core cannot spell (1); any other refusal fails generation (`ClauseGrouping_CorpusExclusionsAreTheEnumeratedReasons`) | C# differential | Finite: the witnesses and the LanguageSpec groups. The groups of the explorer, SEM-2B and tutorial programs are not compared (FD-4 counts 57, 22 and 16 families there). Outside the comparison: what the encoder does not print (spans, `HasExplicitParameterList`, a recovered head, parameter-declaration metadata), how the parser forms a group (membership, order, visibility, the output-spreading marker, its diagnostics), the groups of a program the parser rejects, and inputs with no Lean spelling — a META binder, a recovery placeholder, a literal the core cannot spell, a body still holding a Grace marker (`ClauseGrouping_RefusesAGroupWithNoLeanSpelling`). The individual behaviors stay pinned by `CoreTests/Conditionals.lean`, `CoreTests/EmptyParameterLists.lean`, `ClauseFamilyOpenOwnershipTests` and the spec case `conditional-branch-inline-open-does-not-shadow-an-enclosing-open-in-sibling-branches` |

**FD-11: the LanguageSpec groups and the C# negative control (2026-12-02, over `54ffa9e2`).** FD-4's family count was the
starting point. FD-4 counts 164 families in the five corpora: explorer 57, LanguageSpec 60 (one skipped for its head
`1.5`), SEM-2B 22, tutorial 16 and witnesses 9. In the 835 LanguageSpec programs the parser accepts, its grouping call
records the same 60 families, by program and name, and 781 ordinary groups that FD-4 does not see. FD-11 compares 55 of
those families and 729 of the ordinary groups. Five families are excluded: four bodies hold a Grace marker and one head
holds `1.5`. So are 52 ordinary groups: 51 heads bind a META name and one body holds a Grace marker. The groups were also
classified by kind, by head shape with binder names erased and by open placement. The six witness groups fall into six
such classes, four of which also occur in the corpus. The
LanguageSpec groups fall into 56 classes, 52 of which no witness reaches. These include boolean and string literal heads, a
literal beside a binder, and a literal or collector inside a structural argument. They also include a structural argument
two levels deep, an ordinary head with an empty structural argument, families of three clauses, and an `open` written only
in a later clause. For example, `string-literal-pattern-selects-a-clause` groups `Greeting('en')`, `Greeting('lv')` and
`Greeting(x)` in that order. In `ownership-open-target-branch-binder-rejected`, only the second clause of `F` owns the
`open Lib` at the grouping boundary. `ClauseGrouping_CorpusCoverageCannotSilentlyShrink` pins the added shapes.

**FD-11 floors raised (2026-12-11, over `2394af51`).** `ClauseGrouping_CorpusCoverageCannotSilentlyShrink` compares the
measured LanguageSpec groups with three floors, now the counts of the recount of 2026-12-11 (above): 918 groups (863
ordinary, 55 families) under 567 guards, over 901 accepted programs. Until this date the floors were those raised on
2026-12-08 at `5dad80a5`, the counts of the recount of 2026-12-07 at `e9a2d327`: 810 groups, 55 families and 527 guards,
under which a loss of up to 108 groups or 40 guards would have passed. Before 2026-12-08 they were the counts of
2026-12-02: 784 groups, 55 families and 511 guards. The test's shape floors are 38 ordinary groups that open in their
clause (35 until this date) and three X-10 groups, both met exactly.

When the floors were raised on 2026-12-08, disposable controls in a separate build outside the checkout each took one unit
from exactly one measure:

- Groups: remove a plain ordinary group whose printed text another group shares (`Inc` of `need-selected-signature-payload`), leaving 809 groups.
- Families: replace a family whose printed text another family shares (`Step` of `loop-step-clause-family`) by a copy of that group, leaving 54 families.
- Guards: replace a plain group with a printed text of its own (`F` of `need-selected-signature-payload`) by the same copy, leaving 526 guards.

Here "plain" means one clause, binder heads only and no opens. Under the floors of 2026-12-08 each control failed on its
own measure (809 < 810, 54 < 55, 526 < 527). Under those of 2026-12-02 the group and guard controls passed. The family
control still failed, because that floor did not move. Without a control, both builds passed. The controls were not rerun
for the floors of 2026-12-11.

When the LanguageSpec groups were added on 2026-12-02, two paired runs of `lake env lean` measured the cost of the
generated grouping section against the built model, including command startup. The witnesses alone took 3.9 and 2.4 s.
The same witnesses with all shared LanguageSpec guards took 10.2 and 9.8 s, adding 6.3 and 7.4 s respectively (second
pair run in reverse order). Separate warm Lean process timings on the corpus alone were 7.8–8.0 s with sharing, 9.5 s with
one guard per group, and 1.8–1.9 s with the 55 families alone. The first series under concurrent load gave 7.7 s for the
witnesses and 28.8, 22.1 and 8.5 s for those corpus variants. The whole module before the change took 388 s in that series
and 299 s on 2026-12-01. `lake build` built the regenerated module in 339 s. The corpus section added 2,367 lines, 275 KB
(8 % of the module) and 513 guard lines. FD-11 retains all representable groups and shares identical encoded inputs and
results.

The C# side of the X-10 control ran in git-archive exports of `54ffa9e2`, never in the checkout, with an unmodified export
as the control. COPY restores the code before `d8ac4613`, in which the family also owns clause 0's opens. MOVE gives the
family those opens and removes them from the first branch's body. In the control, all 2,927 tests of
`FrontEndDecisionLeanArtifactTests`, `FrontEndHelperAuthorityTests`, `ClauseFamilyOpenOwnershipTests`,
`ConditionalBranchElaborationTests`, `LanguageSpecRunnerTests` and `LanguageSpecArtifactsTests` pass. Regeneration rewrites
the artifact byte for byte, and the generator's grouping section elaborates without a failing guard. Under both mutants
`ClauseGrouping_ShowsTheReviewedGroups` fails, because `PriceFor` and `Zero` show a family that owns the open. The generator
also refuses to run. The decision corpus's walk throws "a clause family with its own open list (host-built only)" at
`spec/conditional-branch-inline-open-exposes-members-to-the-branch`, so regeneration writes nothing. Seven more tests of
that class fail on the same exception, and `FrontEndHelperAuthorityTests` reads `100, 100`. In all, 29 tests fail under
COPY and 26 under MOVE. They include three runner tests of the spec cases
`conditional-branch-inline-open-does-not-leak-to-sibling-branches` and
`conditional-branch-inline-open-does-not-shadow-an-enclosing-open-in-sibling-branches`, and `LanguageSpecArtifactsTests`.
Only COPY fails the exponential-growth regressions (`PathologicalFamily_*`).

Because no regenerated artifact exists under a mutant, each mutant's export emitted the generator's grouping section, from
the generator's own code, for Lean to elaborate. With the witnesses only, `groupsAs` fails on `PriceFor` and `Zero` under
both mutants. `exposesFirstBranchOpenLeak` on `PriceFor` fails under COPY only: it models the copy, and the MOVE result is
a different shape. With this change's test code in the same exports, `groupsAs` also fails on the two guards of the three
LanguageSpec X-10 families. Their leak controls hold even under COPY. There the copied target is an inline block, one
object that both the family and the branch hold, and the encoder prints that sharing, which Lean's unshared copy never
equals.

**FD-F1: the by-shape supply (superseded by the owner decision of 2026-12-16).** A formula input is selected by its binding
name alone (constitution PAR-07; FWD-02 for the assembly of the argument). At the reference to `Get` in `Use` (line 2, level 2
of `spec/forwarding-single-collector-by-shape`), the callee requests `xs` and `Use` binds none. The reference stays bare, the
program is accepted, no call is synthesized, and `Use(3, 4)` fails with `ArityMismatch` on `Get`'s zero-argument demand. C#
now shows what `forwardingSource chain false "xs"` always answered, `.unavailable`, under one guard. The spec case keeps its
id and source with the new expectation. The two witnesses keep their sources as `differently-named-collector-supplies-nothing`
and `differently-named-collector-supplies-no-sequence-group` (`Sum((*xs))`), each with its alpha-rename and declaration-reorder:
seven occurrences in all, as before. `same-named-collector-is-the-own-read` keeps the `.ownParameter` read that both rules
gave. `GroupedCollectorInputs_AreSelectedByName_AtTheReviewedOccurrences` pins every occurrence of these programs and of the
seven spec cases written for the decision, and the generator throws on a synthesized call that reads a name its callee did
not request (FD-8). The reference kernel's `canForwardStream` is deleted (SC-1).

```katlang
Get([*xs]) = xs.count
Use(*items) = [Get][0]
Use(3, 4)
```

*The finding as recorded until 2026-12-16.* C# supplied `.ownParameter "items"` and emitted `Get([items*])`; both evaluators
returned `2` on that tree. It was the language's rule at the time, not a disagreement about behavior: `lean/KatLang.lean`
§ Implicit argument resolution stated that a bare helper reference whose helper's one group holds a lone collector uses "a
containing algorithm's single top-level variadic supply by shape rather than by capture-name equality", `AGENTS.md` and
`language-rules/ownership-and-lookup.md` stated the same for formulas, the canonical spec case was hand-written, and the
reference kernel modeled the premise (`canForwardStream`). The specification FUNCTION had no by-shape arm. Each by-shape
occurrence therefore carried two guards — the read C# emitted, `forwardingSource chain false "items" == .ownParameter`,
and the function's by-name answer for the callee's name — and `ByShapeSupplies_AreExactlyTheReviewedOccurrences` pinned
every occurrence. The witnesses were then named `by-shape-supply-under-two-names`, `by-shape-supply-of-a-sequence-group` and
`by-shape-supply-under-one-name`. Whether Lean should gain a by-shape specification function was left to the owner, who
removed the rule instead.

**FD-F2: the by-shape supply beside an enclosing binding (resolved by the owner decision of 2026-12-16).** When an ENCLOSING
parameter binds the callee's name, the name selects that binding. In the program below `Use` binds no `xs` and `Outer` does,
so the lifted call is `Get([xs*])` over `Outer`'s collector and the program gives `3`. C# now emits the read
`forwardingSource chain false "xs"` always answered, `.capturedParameter 1`, under one guard. The witness keeps its source and
its two transformed members as `enclosing-binding-supplies-the-grouped-collector` (three occurrences), and
`spec/forwarding-grouped-collector-from-an-enclosing-binding` states the rule in the executable specification.
`forwardingSource` did not change: it is the rule the decision chose.

```katlang
Get([*xs]) = xs.count
Outer(*xs) = {
    Use(*items) = [Get][0]
    Use(3, 4)
}
Outer(1, 2, 3)
```

*The finding as recorded until 2026-12-16.* Both rules had an answer. Forwarding by name (Q-04) read the binding a written
`xs` denotes in `Use`, which is `Outer`'s; C# supplied `Use`'s own collector by shape, as `MissingClosedListForwardingNames`
and `BuildImplicitCallArguments` tested the shape first, and the program gave `2`, where the explicit by-name call
`Get([xs*])` in its place gave `3`. No rule read for that work said which wins; the occurrence, both answers and the witness
(then `by-shape-supply-beside-an-enclosing-binding`) were pinned, and neither side was changed.

**FD-P1 rechecked at detection.** Promotion is decided by the detector, on declarations no pass has classified, so its probe
over an open chain reads the resolved provider tree before exposure classification. A control on 2026-11-20 generated the
same artifact with every tree taken from the complete pipeline instead: `lake env lean` then failed at exactly seven guards,
each `promotesIn … == some false` for a name C# resolves through an open whose member or provider exposure later makes
local-only, and the other 63 tree probes agreed. Rerun on 2026-12-01 at `2c8701d2` (in the scratch generator, `EncodeForPromotion(complete.Root, complete, walk.Levels)` in place of
`EncodeForPromotion(beforeExposure, complete, walk.Levels)`, then `lake env lean` on its generated file), the control failed at 48 guard lines, 50 of the 148 tree probes, every one a
`promotesIn … == some false`: the seven of 2026-11-20, 40 cases of the exposure-shape family added on 2026-11-21 (two of them
share a block with two of the seven) and three bug-hunt cases added on 2026-11-22 (`special__huntA7Anchor1H05OpenHeadBetween`,
`hunt-exposure-opened-member-read-per-call`, `hunt-anchoring-open-member-and-carried-container`). With the pre-exposure tree all
148 agree with C#, the nine ambiguous ones among them.

Since 2026-12-02 the artifact maintains this control. Lean checks it when `lake build CoreTests` elaborates the module. Where the complete pipeline's
tree, after exposure classification, prints differently from the detected one, the block also holds that tree (`_classified`)
and asks each of the program's tree probes over it at a site of its own (`_c`): 62 of the 110 programs whose probes read a tree,
in 59 blocks, with 75 probes on 72 `afterExposureAt` guard lines. A probe `ExposureSensitivePromotions` lists must be refused
there as a local-only read (`.refusedLocalOnly`: `localOnlyProperty`, bare or under any context, such as the open's resolution); every other
one must answer as at detection (`.resolved`, `.promoted` or `.ambiguous`). So Lean fails both when a listed probe stops being
exposure-sensitive and when an unlisted one becomes so, and the list changes only with that evidence. It holds the 50 probes of
the 2026-12-01 rerun, which the control finds unchanged at `464e8072`: they are refused on 48 lines, 28 bare (the opened member
is local-only) and 20 under `while resolving open: …` (its provider is), and the other 25 probes, on 24 lines, answer as at
detection (23 lines resolve, one is ambiguous). On 2026-12-10 the control found five more, in LanguageSpec cases added with
the owner decision of 2026-12-09 (Option B, ledger E-18.15): `open-local-only-through-capture-row-read-outside-refused` at
`G`; `open-block-headed-reference-read-outside-refused`, `open-named-reference-read-outside-refused` and
`never-passing-read-open-target-step-inside-owner` at `Q`; `never-passing-read-opened-name` at `R`. `lake build CoreTests`
failed at exactly their five `afterExposureAt … == .resolved` guards while they were unlisted, and passes with them listed.
On 2026-12-27 it found one more in the same way, in the new case `output-spread-marker-in-a-member-cycle` at `q`, which
`B* = q.M` reads through `open Lib` and whose row `B.M` captures the root's `M`:
the list holds 56 probes, refused on 54 lines. `Promotion_FindsDeclarationsBeforeExposureClassifiesThem` pins what C# can
check: 56 distinct entries (50 before 2026-12-10, 55 before 2026-12-27), 2 explorer and 54 LanguageSpec; each a guarded resolved probe over an encoded tree that holds no
local-only exposure, in a program whose complete tree, the one the control reads, does and prints differently; the two blocks
that each name two listed programs (`open-local-only-through-reference` with
`exposure-shape-member-open-of-reference-row-capture-outside`, `open-local-only-enclosing-level` with
`exposure-shape-member-enclosing-open-row-capture-outside`); exactly 54 emitted `.refusedLocalOnly` lines (48 before 2026-12-10, 53 before 2026-12-27), each paired with a
`promotesIn … == some false` guard at the same level and name and counted for every program in the block header; and
no local-only exposure in any encoded tree the probes read. A listed program that leaves its corpus, is renamed or is no longer
asked there fails that test. Since 2026-12-03, each corpus's coverage row also counts the programs the control reads and its
probes that answer as at detection, from the emitted pairs ("Coverage baseline" above). The case
`open-local-only-member-read-by-inferring-sibling` also checks that the later call can read the captured member. The control adds 59 classified trees and 72 guard lines to the module. On 2026-12-02
`lake build CoreTests` built the module in 296 s while building other modules in parallel, a figure not comparable with the
timings recorded above.

Negative controls (2026-12-02, at `464e8072` with this change, in scratch files, never the checkout). In Lean, on a file holding
the artifact's definitions and its 59 controlled blocks verbatim (1,341 guards, about ten seconds per `lake env lean`): as
generated, every guard holds. With each block's probe tree replaced by its classified one, the FD-P1 bug, exactly the 48
`promotesIn … == some false` lines of the listed probes fail, the lines whose control expects `.refusedLocalOnly`. Each of the
following fails at exactly one guard, the control of the probe it targets: expecting `.resolved` for a listed probe (run for
`hunt-anchoring-open-member-and-carried-container`, and for the line `open-local-only-through-reference` shares), expecting
`.refusedLocalOnly` for an unlisted one (`open-local-only-through-capture-row`: its classified tree makes `G` and `Q`
local-only, but the probe reads `Q` at its own level inside `G`, not through the open), and printing a listed probe's
classified tree with its local-only members as ordinary ones (`exposure-shape-carrier-dotted-open-row-capture-inside`). In C#,
a `git archive` export with this change and three mutants behind an environment switch (one build; one run of
`FrontEndDecisionLeanArtifactTests` each, whose 31 tests pass unswitched): taking the classified tree as the probes' tree fails
`Promotion_FindsDeclarationsBeforeExposureClassifiesThem` on all 50 entries (their classified tree now prints as the detected
one, so no control is asked) and the artifact freshness test. Removing `hunt-anchoring-open-member-and-carried-container`
from the LanguageSpec corpus fails the FD-P1 test (the entry names no program), the freshness test and the ratchet, as a
LanguageSpec CORPUS REVISION (887 programs against 888, nine measures below the row). A skip rule that swallows the tutorial
fences from `fence-171` on fails the ratchet as a tutorial ACCIDENTAL LOSS (fingerprint unchanged; guarded programs 166
against 174, three more measures below the row), `SkippedPrograms_AreExactlyTheEnumeratedReasons` and the freshness test.

Mutation evidence (2026-11-15, in a scratch `git archive` export, never the checkout): with `StaticStructureOperation.Binding`
changed so that a captured ancestor parameter named `pi` no longer owns the name, exactly one verdict flips
(`Outer(pi) = { Inner = pi + 1 ⏎ Inner }`). The artifact test refuses the mutant (2,615 → 2,614 parameters), and the artifact
the mutant regenerates fails in Lean on both guards of that occurrence (`selectOwnedDeclaration … "pi" == .none`,
`elaboratesToParameter … "pi" == false`). A mutant that changed the detected node and not the binding fact, or the reverse,
is refused earlier, by the generator's own agreement check.

## Acyclicity (FC-AC)

"Acyclicity remains open" named no theorem. These are different graphs, and the answers differ:

| Id | Graph | Status | Evidence |
| --- | --- | --- | --- |
| AC-1 | Host-built ASTs (object references) | Rejected before use, C# only. Lean's inductive `Expr` cannot be cyclic | `AstStructuralPreflight`, host cycle tests. C# test |
| AC-2 | Collector slice edges (cell → slice member) | ACYCLIC. Every edge descends strictly in allocation order, in every `Inv` state; production operations preserve it from `Inv` entries satisfying their structural `CallPre` contract | `collector_path_descends`, `collector_no_cycle`, `production_collector_no_cycle`, `production_collector_no_cycle_from_empty` (`HeapEdgeAcyclicity.lean`). Production Lean |
| AC-3 | All stored need addresses (prepared supplies, values, plans, environments) | NOT ACYCLIC: the conjecture is FALSE. Prepared supply and completed VALUE are written after allocation and can point to younger cells | The final-heap `hasTwoCycle` guard: `P = Capture(Inner(Q))`, `Q = P`, `P == P.Arguments[0]` runs to `true` with a two-cycle `p → a → p` in its final heap (`HeapEdgeAcyclicityGuards.lean`). Guard. C# outcome: `AStoredAddressCycle_IsAValidProgram`; the C# cell graph is not inspected |
| AC-4 | Active VALUE/CALLABLE demand and wait | Cycles are REACHABLE and are the ordinary `demandCycle` failure, so acyclicity is not an invariant. The serial Lean arms raise it on `evaluating`, `preparing` and `projecting` (`KatLang.lean`), guard-pinned. Whether C#'s asynchronous wait-for graph detects every cycle is C#-only and rests on `NeedCell` cycle and cancellation tests; a Lean theorem about serial demand proves nothing about it | Guard + C# test |
| AC-5 | Callable and alias dependencies | Legitimately cyclic: recursion is a language feature. Static alias cycles are refused by their own rules | Guard (`Down`), C# tests |

No proved law depends on AC-3. `Inv` needs validity, not acyclicity, and a stored reference is not a demand. So there is no
residual global acyclicity obligation: AC-2 is proved, AC-3 is refuted, and AC-4 and AC-5 are not invariants. What stays open
about termination is unrelated: no kernel proof of termination of a specific program, and divergence is proved for one
program only (E-24 (vii), the whole read of `F(1)` for `F(x) = [x].map(F)`).

## Reconciled claims

* "The recursive driver is opaque and whole-run refinement and R7 are open" (`BINDING-ARCHITECTURE.md`): stale. R7 is E-1 to
  E-5. What is left is listed in those rows.
* "Acyclicity remains open" (`EvaluatorDiscipline.lean`, and the FG-H1 record `SEMANTIC-ALIGNMENT.md` carried until 2026-11-20):
  replaced by AC-1 to AC-5.
* `demandNeedRecursive`'s wiring as "source/guard evidence" (`CoreArityAlgebra.md`): stale since R7; the driver is a body of the
  total core. No `partial` definition remains in `lean/KatLang.lean` (E-6 Tier 3, November 2026): the name lookups and
  shape/diagnostic helpers the bodies reach, the post-elaboration checks and the `Repr` printers of the nested inductives are
  total, after the validation, provenance and wiring prefix of E-6 (FG-I1; E-6 Tier 2).
* "That the `partial` evaluator calls these definitions is a source fact, pinned by guards" (the headers and docstrings of
  `KatLangArityLaws.lean`, `AlgorithmProjection.lean`, `ArgumentView.lean`, `CallReference.lean`, `RuntimeAlias.lean`,
  `NeedControl.lean`, `SupplyCorrespondence.lean`, `BinderCorrespondence.lean`, `FamilyDispatch.lean`,
  `NestedRepeatedNames.lean`, their guard modules and the algebra files): stale since R7 and replaced 2026-11-16 by E-19.
  "The two `partial` channels stay premises" (`SupplyCorrespondence.lean`): the premises are theorems of the production
  channels (E-8). What those headers still list as NOT claimed is not installation and keeps its own reason: statements
  about whole evaluations (a fresh call through a runtime alias on reachable chases; at-most-once on reachable
  states), the schedule freshness premise of `BinderCorrespondence.lean` at production,
  selection fidelity across a printed fallback (E-12: Lean core's layout `Std.Format.pretty` is a `partial` definition of
  Lean core, opaque to the kernel), and everything about C#.
* [E-18](#e-18-plan-conservativity) records the reachable-state question across call references, argument views and the invocation plan. Row E-2 records the separate heap-discipline law.

* STR-03 (2026-11-11) removed string interpolation and double-quoted strings from the language. The interpolation
  constructor, interpolateWith, Result.canonicalText and the lemmas stated about them (the families prefixed interpolate_ and
  canonical_text_, and the discipline, cache, memo-link, address-invariant and plan-cell lemmas suffixed _interpolateWith) are
  DELETED with the behavior
  they described; they are neither proved elsewhere nor reclassified. No row of this ledger changes its statement or its
  status: a row quantified over expressions now ranges over one constructor fewer (E-15's `valueRow` class list loses
  interpolation), and no open obligation is closed or narrowed by the removal. `.string` and its number text are untouched
  (`resultToString`; `string_intrinsic_text_of_a_number`). The rejected-double-quote rule that replaces the syntax is C#
  lexing with no Lean counterpart (Lean has no surface lexer): *C# test* evidence only (`UnsupportedDoubleQuotedStringTests`).
* Q-53 (owner decision of 2026-12-16, applied on 2026-12-17 over `7e54444b`) removed three unused parts of the Lean model: the
  internal join constructor of `Expr` with its evaluator request, leaf flattening and loop; the depth field of the empty
  sequence; and the access-kind component of the property-cache key, which was the same constant in every key. The lemmas stated only
  about them are DELETED with them: one lemma per proof pass for the join's body and its loop (installation, discipline, cache,
  memo-link, publication, activation, address-invariant, canonical-value, callee-record and plan-cell passes), the former body of
  the leaf flattening, the join's accessor monotonicity rule, and the lawful equality of the access kind. They
  are neither proved elsewhere nor reclassified, and no frozen claim breaks. One pin of `scripts/check-frozen-layer-citations.ps1`
  changes: the value of `KatLang.StageControlCheck.Witness.oracle`. Its text, type and answers are as before. It matches on an
  `EvalCall`, so the compiled match loses the case of the removed request and one binder of the property access, and nothing
  else in it differs. No row changes its status. A row quantified over
  expressions or over `EvalCall` ranges over one constructor fewer (80 requests). The combined pass of E-18.11 proves 48 of them:
  it proved 50 of 82 when its rows were written and 49 of 81 since `e03032f0`, which had left the rows at 50. A
  statement about the cache key loses an argument that never affected its value: equal keys are now equal in the seven fields that can differ (`key_beq_fields`).
* Eager `reduce` (2026-12-20, HO-02) changes two E-33 definition pins in `scripts/check-frozen-layer-citations.ps1`.
  The written definitions, their types and the theorem statements are unchanged. Comparing the generated case splits
  shows that `StageControlCheck.isCallbackControl` loses the removed fourth control case and
  `StageControlCheck.Witness.oracle` now matches an `EvalCall.evalReduceCounted` whose start is a `Result` in place
  of a `NeedSupply.Sourced`. E-42 relates the live fold to ordinary invocations. No frozen claim is retired.

## Maintaining this ledger

A change to a row's definition or premise updates the row in the same change; for row E-18 that is the sub-claim of § E-18
it concerns. Before committing, search the tracked sources for every identifier the edit cites: a name that no longer exists is
removed or written without code formatting as retired. § Retired frozen claims is the one exception: it keeps the names of retired
claims in code formatting, and no row cites them. History belongs to git, not to a row. The bridge has its own regeneration flow:
`KATLANG_REGENERATE_SIGNATURE_COMPLETION_BRIDGE` rewrites the inputs from the real analysis, and `lean/SignatureCompletionBridgeEmit.lean`,
the only writer, rewrites the outcomes. A native answer is never an input to the outcomes file. The front-end decision
differential (FD-1..FD-5, FD-7..FD-11) is regenerated by `KATLANG_REGENERATE_FRONT_END_DECISIONS` from the real front end; the
artifact's partition header supplies the current decision counts. The section identifies the rows that retain historical
measurements. A change to any of those functions or to the
decisions they specify updates the rows in the same change. A reported disagreement retains its occurrence, both answers and its witness,
and a decision that settles it is recorded beside them (FD-F1, FD-F2). The gate agreement of row E-21 is regenerated by `KATLANG_REGENERATE_MAY_CAPTURE_CALLS`
from C#'s admission walk over the six corpora; the counts in that row are the artifact's partition header, and a change to a
corpus or to either gate updates the row in the same change. Three proof modules of row E-18 are generated TEXT: `MemberRereadInstances.lean`,
`PublishedCallableInstances.lean` and `EvaluatorPublications.lean` are written only by their generators in
`dotnet/tests/KatLang.Tests/LeanProofModules/` (`KATLANG_REGENERATE_MEMBER_REREAD_INSTANCES`,
`KATLANG_REGENERATE_PUBLISHED_CALLABLE_INSTANCES`, `KATLANG_REGENERATE_EVALUATOR_PUBLICATIONS`). A change to one of them is
made in its generator and followed by `lake build KatLangArityLaws`; the generator pins the text, and Lean alone checks the
proofs.

### Frozen proof layers

A frozen proof layer keeps former definitions and proves how they relate to their successors. The owner's decision of
2026-12-11 (option (b)) ends their hold on the live rules. It replaces the owner's retention decision of 2026-12-03,
which kept every frozen layer and let one go only for a Lean-checked replacement with the same inputs and conclusions.
It follows the owner's decision of 2026-12-08 to stop extending the proof chain.

1. The live Lean model (`lean/KatLang.lean` and the modules it needs to evaluate) carries no definition, branch, field
   or token that only a frozen layer, or a proof about one, still needs.
2. A change to a live rule adds no frozen copy of the former rule. The frozen claims it breaks are retired, and each one
   is listed in § Retired frozen claims: its name, its statement in one line and the change that retired it.
3. A frozen layer that still compiles without constraining the live model may stay until a change breaks it. Nobody
   repairs it with copies.
4. Live guarantees are kept. A guard, differential case or theorem about the live definitions is never retired under
   this policy.

**The layers that stay.** A module here may also hold live statements, which are not frozen.

| Modules | Row | The former form they keep |
| --- | --- | --- |
| `BodyAdmission.lean` | E-27 | the two loop row readers with their own builtin case |
| `SelectionLoop.lean` | E-28 | one selection loop per kind of receiver |
| `ParentPropertyLookup.lean` | E-29 | the two separate recursions over a declaring chain |
| `AlgorithmProjection.lean` | § E-18.11 | the suppliers that marked a link's cells after allocating them (`legacySupplyCallee_eq`, `legacySupplyReceiver_eq`) |
| `HostScopeIdentity.lean` | none | the identification decisions before host tokens (`preparedAlgorithmIdentity_legacy`, `preparedPropertyIdentity_legacy`) |

## Retired frozen claims

The record point 2 of § Frozen proof layers requires: one entry per retired name, with its statement in one line, under
the change that retired it. A guard has no name, so it is given by its line. Names and lines are those of the commit an
entry's heading gives, the last one that holds them (`git show <commit>:lean/KatLangArityLaws/<module>.lean`). This is a
record, not a list of current claims: no row cites a name because it stands here.

### Option E, superseding 1ba1e9be

Ordinary collections now contain complete values. This removes the reader for stored positions
and the entire pending binding alternative. The two remaining E-28 readers retain their comparison
with the former loops over the same inputs. E-33 still checks every live binding alternative.

| Former module | Claim | Former statement |
| --- | --- | --- |
| SelectionLoop | `legacySelectPositionsWith` | Read a discovered position for each selector. |
| SelectionLoop | `legacySelectPositionsWith_eq` | The old reader equals the factored loop over those positions. |
| HeapInsertionCalls | `historicalShiftBound` | Leave pending candidates unchanged when inserting cells. |
| HeapInsertionPendingCandidates | `historicalShiftBound_pendingCandidates` | The former table moves controls alone for pending bindings. |
| HeapInsertionPendingCandidates | `shiftBound_eq_historicalShiftBound_iff` | The tables agree exactly when all candidate addresses stay fixed. |
| HeapInsertionPendingCandidates | `shiftBound_eq_historicalShiftBound_of_valid` | Insertion above a valid heap gives equal tables. |
| HeapInsertionPendingCandidates | `bind_pending_historical_ne` | A moved candidate rules out the former binding answer. |
| HeapInsertionPendingCandidates | `bindStep_pending_historical_ne` | The corresponding binder step cannot return the former answer. |
| HeapInsertionPendingCandidates | `Witness.above` | Insertion below both candidate addresses moves both. |
| HeapInsertionPendingCandidates | `Witness.straddle` | Insertion between the two addresses moves only the verdict. |
| HeapInsertionPendingCandidates | `Witness.below` | Insertion above the two addresses moves neither. |
| HeapInsertionPendingCandidates | `Witness.tables_differ` | The three insertion points distinguish the two tables. |
| HeapInsertionPendingCandidatesGuards | line 71 | The old table fails at both lower bases. |
| HeapInsertionPendingCandidatesGuards | line 72 | The old table agrees at the upper base. |
| HeapInsertionPendingStagesGuards | `plannedHistorical` | Answer the producer with the former table. |
| HeapInsertionPendingStagesGuards | `historicalAgrees` | Compare that answer with the shifted production step. |
| HeapInsertionPendingStagesGuards | line 166 | The two lower bases fail the comparison. |
| HeapInsertionPendingStagesGuards | line 167 | The upper base passes it. |

### 2026-12-12: the four instances of the audit of 2026-12-11

Retired by the change that applies the owner's decision of 2026-12-11, over `ae8b1ee8`: 600 theorems, 458 definitions,
454 guards and 66 axiom pins. The definitions were the former rules, the live model's parts that only they needed, and
the helpers of their proofs. A claim about the live definitions that stood among them is kept: it is restated where its
form changed, and moved where its module went. Such a claim is not retired and not counted; its module's note names it.

#### Instance 1: the former declaration rules

268 theorems, 235 definitions, 174 guards and 37 axiom pins.

**`KatLang.lean`** (20,235 lines at `ae8b1ee8`). The live model's parts that only the former rules produced or compared.

- constructor `DeclarationField.ownerView`: the part for two property lists of one owner declaration.
- constructor `DeclarationField.ownerOpens`: the part for two open lists of one owner declaration.
- def `ownerViewConflictMessage`: the message of the first.
- def `ownerOpensConflictMessage`: the message of the second.
- def `aliasExprListsAgree`: two lists of written targets agree position by position, by declaration alone.
- def `aliasMemberListsAgree`: two alias member lists agree position by position, by declaration alone.
- def `PropertyIdentity.label`: an owner declaration's printed name in those messages.
- structure `OwnerViewOccurrence`: a declaration level with its owner and its parent, which only the former owner view rules read.
- def `ownerViewOccurrencesExpr`: the declaration levels of an expression, collected a second time (the duplicate name rule now reads the levels of `declarationOccurrencesExpr`).
- def `ownerViewOccurrencesAlgorithm`: the same for an algorithm.
- def `ownerViewOccurrencesScope`: the same for a host-built parent scope.

**`FormerDeclarationRules.lean`** (module removed, 1,529 lines at `ae8b1ee8`). The former declaration rules, kept by B-2 (`2d8f1734`), and the admission, run and exactness proofs over them.

- inductive `AliasDeclarationField`: the parts of an alias declaration that the former field rule compared after its target: the kind, the own open targets, the own declarations.
- inductive `AlgorithmBodyField`: the parts of a written body that the former body rule compared, in its order.
- def `AliasDeclarationField.toDeclarationField`: the part of the one declaration rule a former alias declaration field is.
- def `AlgorithmBodyField.toDeclarationField`: the part of the one declaration rule a former algorithm body field is.
- def `AdmissionViolation.aliasDeclarationConflict`: the former `aliasDeclarationConflict`: a declaration conflict in the alias target.
- def `AdmissionViolation.aliasDeclarationFieldConflict`: the former `aliasDeclarationFieldConflict`: a declaration conflict in that alias field.
- def `AdmissionViolation.propertyIdentityConflict`: the former `propertyIdentityConflict`: a declaration conflict in a property identity.
- def `AdmissionViolation.ownerViewConflict`: the former `ownerViewConflict`: the owner view part kept for these layers, with the owner declaration's label.
- def `AdmissionViolation.ownerOpensConflict`: the former `ownerOpensConflict`: the owner view open part kept for these layers, with the owner declaration's label.
- def `AdmissionViolation.algorithmBodyConflict`: the former `algorithmBodyConflict`: a declaration conflict in that part of the body.
- def `AdmissionViolation.internalMaterializer`: the former `internalMaterializer`.
- def `AdmissionViolation.internalMapElement`: the former `internalMapElement`.
- def `AdmissionViolation.internalFilterVerdict`: the former `internalFilterVerdict`.
- def `AdmissionViolation.internalTakeVerdict`: the former `internalTakeVerdict`.
- def `viewRetainingSameDeclaringScope`: `sameDeclaringScope` as it stood at `70429f81`: two identified levels compare their whole identity slots, view tokens included.
- def `viewRetainingSameParent`: the parent comparison of `viewRetainingSameRepeatedCallableIdentity` (`RepeatedNameLaws.sameParent` as it stood at `70429f81`).
- def `viewRetainingSameRepeatedCallableIdentity`: `sameRepeatedCallableIdentity` as it stood at `70429f81`, over `viewRetainingSameDeclaringScope`.
- structure `AliasDeclarationOccurrence`: an identified alias at the scope where this occurrence binds.
- def `AliasDeclarationOccurrence.binding`: the callable an alias occurrence names in its scope, which the former rules compared.
- def `AliasDeclarationOccurrence.sameBinding`: two occurrences of one declaration in one declaring context, view tokens included.
- structure `AliasFieldOccurrence`: an alias occurrence with its kind, its own open targets and its own declarations.
- def `AliasFieldOccurrence.toOccurrence`: the occurrence the written-target rule records for the same alias.
- def `aliasFieldOccurrencesExpr`: the alias occurrences of an expression, with their fields, in the former scan's order.
- def `aliasFieldOccurrencesAlgorithm`: the same for an algorithm.
- def `aliasFieldOccurrencesScope`: the same for a host-built parent scope.
- def `aliasOccurrencesExpr`: the binding and written target of each alias occurrence of an expression.
- def `aliasOccurrencesAlgorithm`: the same for an algorithm.
- def `aliasOccurrencesScope`: the same for a host-built parent scope.
- def `aliasDeclarationConflictIn?`: the former target scan: the first target of each binding is remembered, and the first later one that disagrees is the conflict.
- def `aliasDeclarationConflictExpr?`: the former target rule over a whole expression.
- def `aliasDeclarationViolation?`: report the first target that disagrees with an earlier occurrence of the same binding: the violation `aliasDeclarationConflict` with the two targets' names (`aliasDeclarationTargetName`).
- def `AliasFieldOccurrence.sameBinding`: two field occurrences were one binding.
- def `aliasFieldDifference?`: the first declaration field in which a later occurrence `b` of a binding differs from its earlier occurrence `a`, in the rule's order: the kind, the own `open` targets, the own declarations.
- def `aliasDeclarationFieldConflictIn?`: the former field scan, with the target and the first differing field of the first conflict.
- def `aliasDeclarationFieldConflictExpr?`: the former field rule over a whole expression.
- def `aliasDeclarationFieldConflictMessage`: the message of a former field conflict.
- def `aliasDeclarationFieldViolation?`: the former alias declaration field rule (2026-12-07, option 2), as an admission violation.
- def `PropertyIdentity.writtenAlgorithmId`: an algorithm identity written by a host.
- def `PropDef.declarationSlot`: only explicit slot identities are declaration data.
- def `declarationExprData`: the declaration data of an expression that the former property identity rule compared.
- def `declarationAlgorithmData`: the same for an algorithm.
- def `declarationParentData`: the same for an optional parent scope.
- def `declarationScopeData`: the same for a parent scope.
- def `declarationPropertyData`: the same for a property declaration.
- def `sameDeclaredAlgorithm`: compare the written algorithms, including explicit declaration identities and bodies.
- def `propertyDefinitionsAgree`: two property definitions were one definition: name, visibility, exposure, owner metadata and declared algorithm.
- def `OwnerViewOccurrence.sameParent`: the encoder numbers owned property slots relative to the enclosing scope.
- structure `DeclaredPropertyOccurrence`: a property declaration with the level that declares it.
- def `DeclaredPropertyOccurrence.agrees`: two occurrences compare their nested slot numbers in the same declaring context.
- def `propertyIdentityConflictIn?`: the former scan for two definitions of one explicit property identity.
- def `declaredPropertiesExpr`: every property with its declaring occurrence, in the order of its declaration level.
- def `propertyIdentityConflictExpr?`: the former property identity rule over a whole expression.
- def `propertyIdentityViolation?`: the former property identity rule (2026-12-07, option D), as an admission violation.
- def `OwnerViewOccurrence.sameOwnerView`: two occurrences were one owner view: one declaration, unless both carried distinct view tokens.
- def `propertyListsAgree`: two property lists agreed position by position as one definition.
- def `OwnerViewOccurrence.listsAgree`: two owner views listed the same definitions.
- def `ownerViewConflictIn?`: the former scan for two property lists under one owner view.
- def `ownerViewConflictExpr?`: the former owner view rule over a whole expression.
- def `ownerViewViolation?`: the former owner view rule (2026-12-07, option D), as an admission violation.
- def `declarationIdentityViolation?`: the declaration identity rules (owner decision of 2026-12-07, option D; Lean-only): the property identity rule, then the owner view rule.
- structure `StructureOccurrence`: a declaration level as the former structure rules read it: its identity, its open list and its written body.
- def `structureOccurrencesExpr`: the declaration levels of an expression, in the former scan's order.
- def `structureOccurrencesAlgorithm`: the same for an algorithm.
- def `structureOccurrencesScope`: the same for a host-built parent scope.
- def `PropertyIdentity.sameOwnerView`: whether two declaration identities name one owner view for the owner view rules: the same owner declaration (`PropertyIdentity.ownerDeclaration?`), unless both carry distinct view tokens.
- def `ownerOpensAgree`: two open lists agreed target by target, each literal block read through its owner identity.
- def `ownerOpensConflictIn?`: report the first later occurrence of an owner view whose open list differs from an earlier one of the same view (`ownerOpensAgree`), with its owner declaration.
- def `ownerOpensViolation?`: the former owner view open rule (2026-12-08, option 4), as an admission violation.
- def `algorithmBodyDifference?`: the first part in which two written bodies of one declaration differed, in the former rule's order.
- def `StructureOccurrence.bodyDeclaration?`: the declaration an occurrence's written body is held to: its explicit shared or module declaration with the view token erased, for a standalone algorithm only.
- def `algorithmBodyConflictIn?`: the former scan for two written bodies under one declaration.
- def `AlgorithmBodyField.difference`: what the two algorithms' differing part is, in the message (`algorithmBodyConflictMessage`).
- def `AlgorithmBodyField.change`: what the host changed on its copy, in the message's correction.
- def `algorithmBodyConflictMessage`: the message of an algorithm body conflict (`algorithmBodyViolation?`): the part that differs and the correction.
- def `algorithmBodyViolation?`: the former algorithm body rule (2026-12-08, option 4), as an admission violation.
- def `declarationStructureViolation?`: the declaration structure rules (owner decision of 2026-12-08, option 4): the owner view open rule, then the algorithm body rule.
- def `hostProvenanceViolation?`: the former host provenance check: the host token scan, then the former target rule.
- def `internalStepViolation?`: the former internal step rule: the first of the four internal pipeline steps the tree held.
- def `viewAdmittingCheckAlgorithmAdmission`: the former admission check of an algorithm tree.
- def `viewAdmittingValidateExplicitParamOutputInvariant`: the former algorithm admission entry.
- def `viewAdmittingCheckProgramAdmission`: the former `checkProgramAdmission`.
- def `viewAdmittingValidateExplicitParamOutputInvariantExpr`: the former `validateExplicitParamOutputInvariantExpr`.
- def `viewAdmittingWithAdmittedProgram`: the former `withAdmittedProgram`.
- def `viewAdmittingRunResultM`: the former `runResultM`.
- theorem `viewAdmittingValidate_runState`: the former entry returned its check's translated outcome and its entry state.
- theorem `viewAdmittingValidateAlgorithm_runState`: the former algorithm entry returned its check's translated outcome and its entry state.
- def `viewAdmittingAdmitReceived`: the former admission of a received program: the incoming check, then the former check of the identified tree.
- theorem `viewAdmittingAdmitReceived_of_clean`: on a program that held no activated host level it was the former check of the identified tree.
- theorem `viewAdmittingAdmitReceived_of_activated`: on a program that held an activated host level it was the misplaced-token refusal.
- theorem `viewAdmittingAdmitReceived_ok_iff`: it admitted exactly a program with no activated host level whose identified tree the former check admitted.
- theorem `viewAdmittingWithAdmittedProgram_split`: the former prefix applied the incoming entry to the program as received and the former entry to the identified program, then passed it on.
- theorem `viewAdmittingWithAdmittedProgram_runState`: the former prefix over the former admission of the received program, for every run it starts and every entry state.
- theorem `viewAdmittingRunResultM_split`: the former public run is the former prefix before the root step of production.
- def `ViewAdmitted`: the former admitted set: the conditions of the former check, in its order.
- def `ViewAdmittedRoot`: the former admitted set of one algorithm tree.
- theorem `viewAdmittingCheckProgramAdmission_ok_iff`: the former public admission check of `e` succeeded exactly on the former admitted set.
- theorem `viewAdmittingCheckAlgorithmAdmission_ok_iff`: the former admission check of one algorithm tree succeeded exactly on `ViewAdmittedRoot`.
- def `ViewAdmittedReceived`: the former admitted set of a received program: no activated host level, and the identified tree in `ViewAdmitted`.
- theorem `viewAdmittingAdmitReceived_ok_iff_admitted`: it admitted exactly `ViewAdmittedReceived`.
- theorem `public_split_pure`: the former public run over the former pure check.
- theorem `public_split_clean`: on a program that holds no activated host level, the former check of the identified tree alone decided the former public run.
- theorem `public_refused_received`: outside `ViewAdmittedReceived` the former public run failed with a validator error and returned its entry state.
- theorem `public_refused`: outside the former admitted set the former public run failed with a validator error and returned its entry state.
- theorem `aliasDeclarationConflictGo_sound`: a reported pair comes from one binding in the scanned occurrences.
- theorem `aliasDeclarationConflictIn_sound`: both targets belong to input occurrences of one declaration in the same declaring context, as judged by the evaluator's callable identity relation.
- theorem `hostProvenanceViolation_none_iff`: the host-provenance check passes exactly when the host-token scan is clean and no declaring level holds an alias declaration conflict.
- theorem `hostProvenanceViolation_tokens_clean`: with a clean host-token scan, the host-provenance check is the alias declaration rule: a host token violation outranks an alias declaration conflict.
- theorem `public_refused_aliasDeclaration`: the former public run refused two written targets under one alias binding.
- theorem `public_refused_aliasDeclaration_exact`: that refusal's exact error: the first conflict, with its earlier and its conflicting target, before any walk violation.
- theorem `public_refused_internalStep`: the former public run refused a program that held an internal pipeline step.
- theorem `public_refused_internalMaterializer`: the former public run refused a program that held the internal materializer.
- theorem `public_refused_declarationStructure`: the former public run refused a declaration structure conflict.
- theorem `public_refused_ownerOpens`: the former public run refused two open lists under one owner view.
- theorem `public_refused_algorithmBody`: the former public run refused two written bodies under one declaration.
- theorem `public_refused_duplicateName`: the former public run refused a name declared twice in one level (2026-12-10, option A-1).
- theorem `aliasFieldOccurrencesExpr_toOccurrence`: the field scan of an expression found the target scan's occurrences, in its order.
- theorem `aliasFieldOccurrencesAlgorithm_toOccurrence`: the same for an algorithm.
- theorem `aliasFieldOccurrencesScope_toOccurrence`: the same for a host-built parent scope.
- theorem `aliasDeclarationFieldConflictGo_sound`: a reported field conflict comes from two occurrences of one binding in the scanned occurrences that differ in the reported field; the later one carries the reported target.
- theorem `aliasDeclarationFieldConflictIn_sound`: a former field refusal named two occurrences of one binding that differ in the reported field.
- theorem `public_refused_aliasDeclarationField`: the former public run refused two values of one alias field under one binding.
- theorem `public_refused_aliasDeclarationField_exact`: that refusal's exact error: the first field conflict, with its alias's target and the first differing field.
- theorem `propertyIdentityConflictGo_sound`: the first conflicting occurrence has the reported identity and disagrees with a prior definition under that identity.
- theorem `propertyIdentityConflictIn_sound`: a property identity refusal reports two occurrences from the scanned program.
- theorem `ownerViewConflictGo_sound`: a reported owner view conflict comes from two views of one owner whose property lists differ.
- theorem `ownerViewConflictIn_sound`: a former owner view refusal named two views of one owner whose property lists differ.
- theorem `public_refused_declarationIdentity`: the former public run refused incoherent property identities or owner views.
- theorem `public_refused_propertyIdentity`: a property identity conflict in the identified tree is refused at admission.
- theorem `public_refused_ownerView`: an owner view conflict in the identified tree is refused at admission (with the property identity error when the tree breaks that rule too).
- theorem `public_refused_propertyIdentity_exact`: the exact error of a property identity conflict: the reported identity's label, under clean earlier rules.
- theorem `public_refused_ownerView_exact`: the exact error of an owner view conflict: the owner declaration's label, under clean earlier rules.

**`DuplicateNameAdmission.lean`** (678 lines at `ae8b1ee8`). The frozen admission before the duplicate name rule and its comparison with the former rules' admission (the rule's own live theorems, its program corpus and its comparison-free guards stay).

- def `duplicateAdmittingCheckAlgorithmAdmission`: the algorithm-tree check before the duplicate name rule.
- def `duplicateAdmittingValidateAlgorithm`: the algorithm admission entry before the duplicate name rule.
- def `duplicateAdmittingCheckProgramAdmission`: the program check before the duplicate name rule.
- def `duplicateAdmittingValidateExplicitParamOutputInvariantExpr`: the public admission entry before the duplicate name rule.
- def `duplicateAdmittingWithAdmittedProgram`: the run prefix before the duplicate name rule.
- def `duplicateAdmittingRunResultM`: the public run before the duplicate name rule.
- def `duplicateRefusal?`: the duplicate name violation where the frozen earlier rules are clean.
- theorem `duplicateRefusal?_eq_none`: a tree whose every level declares each name once rules out the new diagnostic.
- theorem `duplicateRefusal?_some`: the new diagnostic is the duplicate name violation of a tree whose earlier rules are clean.
- theorem `checkProgramAdmission_eq_duplicateAdmitting`: the former rules' program check is the duplicate name violation where it takes precedence and the check before the rule otherwise.
- theorem `duplicateAdmittingCheckProgramAdmission_eq`: outside the duplicate name rule's domain the two program checks have the same outcome.
- theorem `checkProgramAdmission_duplicateName`: under clean earlier rules, the former rules' program check refuses a tree with a repeated name with exactly that violation.
- theorem `duplicateNameViolation?_of_admitted`: a program the former rules' check admits passes the duplicate name rule.
- theorem `checkAlgorithmAdmission_eq_duplicateAdmitting`: the algorithm-level check adds the same refusal.
- theorem `checkAlgorithmAdmission_duplicateName`: the exact refusal at the algorithm check.
- theorem `duplicateAdmittingValidateAlgorithm_runState`: that algorithm entry returned its check's translated outcome and its entry state.
- theorem `validateAlgorithm_runState_duplicateAdmitting`: the algorithm entry returns exactly the translated check and the original state.
- theorem `duplicateAdmittingValidate_runState`: that public entry returned its check's translated outcome and its entry state.
- theorem `duplicateAdmittingValidate_eq`: outside the duplicate name rule's domain the two entries are equal.
- def `duplicateAdmittingAdmitReceived`: the admission of a received program before the duplicate name rule.
- theorem `duplicateAdmittingAdmitReceived_of_clean`: on a program with no activated host level it was that check of the identified tree.
- theorem `duplicateAdmittingAdmitReceived_of_activated`: on a program with an activated host level it was the misplaced-token refusal.
- theorem `duplicateAdmittingWithAdmittedProgram_split`: that prefix applied the incoming entry to the received program and that public entry to the identified one, then passed it on.
- theorem `duplicateAdmittingWithAdmittedProgram_runState`: that prefix over its admission of the received program, for every run it starts and every entry state.
- def `receivedDuplicateRefusal?`: the new diagnostic of a received program: none when the incoming check refuses it (both prefixes then report the misplaced token), and otherwise that of its identified tree.
- theorem `withAdmittedProgram_runState_duplicateAdmitting`: for every continuation and entry state, a duplicate name violation of a received program with no activated host level returns its error and the entry state.
- theorem `duplicateAdmittingWithAdmittedProgram_eq`: the two prefixes are equal outside the duplicate name rule's domain on the received program.
- theorem `duplicateAdmittingRunResultM_eq`: for every root-row input the two public runs are equal computations outside the duplicate name rule's domain on the received program.
- theorem `runResultM_runState_duplicateAdmitting`: for every program, root-row input and entry state, a duplicate name violation of a received program with no activated host level yields its error and the entry state.
- 14 guards (lines 556, 561, 564, 568, 569, 582, 583, 584, 585, 590, 613, 615, 619, 622): the run and the checks before the rule return the first declaration's outcome, or a row's own failure first, on the fixtures the rule now refuses.
- 3 axiom pins, of `checkProgramAdmission_eq_duplicateAdmitting`, `runResultM_runState_duplicateAdmitting`, `duplicateAdmittingRunResultM_eq`: the axioms each proof used.

The other 24 guards that ran over a copy are restated over the live run and checks: the refusals, the two admitted controls, the 2,000-name levels and the unchanged entry state.

**`DeclarationStructureAdmission.lean`** (module removed, 510 lines at `ae8b1ee8`). The frozen admission before the declaration structure rules, the nine theorems A-1 (`70429f81`) restated over the copies of `DuplicateNameAdmission`, and their witnesses.

- def `structureTrustingCheckAlgorithmAdmission`: the algorithm-tree check before the declaration structure rules.
- def `structureTrustingValidateAlgorithm`: the algorithm admission entry before the declaration structure rules.
- def `structureTrustingCheckProgramAdmission`: the program check before the declaration structure rules.
- def `structureTrustingValidateExplicitParamOutputInvariantExpr`: the public admission entry before the declaration structure rules.
- def `structureTrustingWithAdmittedProgram`: the run prefix before the declaration structure rules.
- def `structureTrustingRunResultM`: the public run before the declaration structure rules.
- theorem `declarationStructureViolation?_some`: the former structure violation was the owner view open conflict if that rule refused, and the algorithm body conflict otherwise.
- def `structureRefusal?`: the structure violation where the frozen earlier rules are clean.
- theorem `structureRefusal?_eq_none`: a tree that breaks no declaration structure rule rules out the new diagnostic.
- theorem `structureRefusal?_some`: the new diagnostic is the declaration structure violation of a tree whose earlier rules are clean.
- theorem `checkProgramAdmission_eq_structureTrusting`: the check before the duplicate name rule is the structure violation where it takes precedence and the check before the structure rules otherwise.
- theorem `structureTrustingCheckProgramAdmission_eq`: outside the declaration structure rules' domain the two program checks have the same outcome.
- theorem `checkProgramAdmission_declarationStructure`: under clean earlier rules, that check refuses a structure conflict with exactly that violation.
- theorem `checkAlgorithmAdmission_eq_structureTrusting`: the algorithm-level check before the duplicate name rule adds the same refusal.
- theorem `checkAlgorithmAdmission_declarationStructure`: the exact refusal at the algorithm check.
- theorem `structureTrustingValidateAlgorithm_runState`: that algorithm entry returned its check's translated outcome and its entry state.
- theorem `validateAlgorithm_runState_structureTrusting`: the algorithm entry before the duplicate name rule returns exactly the translated check and the original state.
- theorem `structureTrustingValidate_runState`: that public entry returned its check's translated outcome and its entry state.
- theorem `structureTrustingValidate_eq`: outside the declaration structure rules' domain the two entries are equal.
- def `structureTrustingAdmitReceived`: the admission of a received program before the declaration structure rules.
- theorem `structureTrustingAdmitReceived_of_clean`: on a program with no activated host level it was that check of the identified tree.
- theorem `structureTrustingAdmitReceived_of_activated`: on a program with an activated host level it was the misplaced-token refusal.
- theorem `structureTrustingWithAdmittedProgram_split`: that prefix applied the incoming entry to the received program and that public entry to the identified one, then passed it on.
- theorem `structureTrustingWithAdmittedProgram_runState`: that prefix over its admission of the received program, for every run it starts and every entry state.
- def `receivedStructureRefusal?`: the structure violation of a received program, where no activated host level comes first.
- theorem `withAdmittedProgram_runState_structureTrusting`: for every continuation and entry state, a declaration structure violation of a received program with no activated host level returns its error and the entry state.
- theorem `structureTrustingWithAdmittedProgram_eq`: the two prefixes are equal outside the declaration structure rules' domain on the received program.
- theorem `structureTrustingRunResultM_eq`: for every root-row input the two public runs are equal computations outside the declaration structure rules' domain on the received program.
- theorem `runResultM_runState_structureTrusting`: for every program, root-row input and entry state, a declaration structure violation of a received program with no activated host level yields its error and the entry state.
- def `Witness.library`: the library level `{ X = n }`.
- def `Witness.view`: a view of the owner declaration `identity` that opens the property `target` and returns `X`.
- def `Witness.opensProgram`: the open list witness: two occurrences of one declaration that open different libraries.
- def `Witness.returning`: an algorithm of the declaration `identity` that returns `n`.
- def `Witness.bodyProgram`: the body witness: two algorithms of given declarations that return different numbers.
- def `Witness.observe`: the neutral value of a run.
- def `Witness.leavesEmpty`: the run left the entry state.
- def `Witness.tenTwenty`: the result `(10, 20)`.
- def `Witness.tenTen`: the result `(10, 10)`.
- def `Witness.refusal`: the rendered error of a violation.
- def `Witness.refusedBy`: whether an admission check refuses with `v`.
- def `Witness.admittedBy`: whether an admission check admits.
- 8 guards (lines 446, 450, 455, 463, 466, 468, 490, 492): the check and the run before the rules admit both witnesses and read each occurrence's own list or body.
- 3 guards (lines 447, 467, 469): the former rules admit two distinct view tokens, two declarations, and equal bodies.
- 10 guards (lines 451, 453, 456, 457, 459, 464, 465, 471, 488, 491): the former rules refuse one view with two open lists and one declaration with two bodies, and leave the entry state.
- 3 axiom pins, of `checkProgramAdmission_eq_structureTrusting`, `runResultM_runState_structureTrusting`, `structureTrustingRunResultM_eq`: the axioms each proof used.

**`InternalStepAdmission.lean`** (module removed, 540 lines at `ae8b1ee8`). The frozen admission before the internal step rule and its comparison with the check after it.

- def `stepAdmittingCheckAlgorithmAdmission`: the algorithm-tree check before the internal step rule.
- def `stepAdmittingValidateAlgorithm`: the algorithm admission entry before the internal step rule.
- def `stepAdmittingCheckProgramAdmission`: the program check before the internal step rule.
- def `stepAdmittingValidateExplicitParamOutputInvariantExpr`: the public admission entry before the internal step rule.
- def `stepAdmittingWithAdmittedProgram`: the run prefix before the internal step rule.
- def `stepAdmittingRunResultM`: the public run before the internal step rule.
- theorem `internalStepViolation?_eq_none_iff`: a tree passes the internal step rule exactly when it holds none of the four steps.
- theorem `internalStepViolation?_some`: the former violation named the first held step in the order materializer, map element, filter verdict, take verdict.
- def `stepRefusal?`: the internal step violation where the frozen earlier rules are clean.
- theorem `stepRefusal?_eq_none`: a tree that holds no internal step rules out the new diagnostic.
- theorem `stepRefusal?_some`: the new diagnostic is the internal step violation of a tree whose earlier rules are clean.
- theorem `checkProgramAdmission_eq_stepAdmitting`: for every program, the check before the declaration structure rules (`DeclarationStructureAdmission`) returns the internal step violation when it takes precedence and the former outcome otherwise.
- theorem `stepAdmittingCheckProgramAdmission_eq`: outside the internal step rule's domain the two program checks have the same outcome.
- theorem `stepAdmittingCheckProgramAdmission_internalMaterializer`: the program check before the rule already refused a held materializer.
- theorem `checkProgramAdmission_internalStep`: under clean earlier rules, the program check refuses a held internal step with exactly that violation, before the walk.
- theorem `checkAlgorithmAdmission_eq_stepAdmitting`: the algorithm-level check before the declaration structure rules adds the same refusal, the materializer included.
- theorem `checkAlgorithmAdmission_internalStep`: the exact refusal at the algorithm check.
- theorem `stepAdmittingValidateAlgorithm_runState`: that algorithm entry returned its check's translated outcome and its entry state.
- theorem `validateAlgorithm_runState_stepAdmitting`: the algorithm entry before the declaration structure rules returns exactly the translated check and the original state.
- theorem `stepAdmittingValidate_runState`: that public entry returned its check's translated outcome and its entry state.
- theorem `stepAdmittingValidate_eq`: outside the internal step rule's domain the two entries are equal.
- def `stepAdmittingAdmitReceived`: the admission of a received program before the internal step rule.
- theorem `stepAdmittingAdmitReceived_of_clean`: on a program with no activated host level it was that check of the identified tree.
- theorem `stepAdmittingAdmitReceived_of_activated`: on a program with an activated host level it was the misplaced-token refusal.
- theorem `stepAdmittingWithAdmittedProgram_split`: that prefix applied the incoming entry to the received program and that public entry to the identified one, then passed it on.
- theorem `stepAdmittingWithAdmittedProgram_runState`: that prefix over its admission of the received program, for every run it starts and every entry state.
- def `receivedStepRefusal?`: the internal step violation of a received program, where no activated host level comes first.
- theorem `withAdmittedProgram_runState_stepAdmitting`: for every continuation and entry state, an internal step violation of a received program with no activated host level returns its error and the entry state.
- theorem `stepAdmittingWithAdmittedProgram_eq`: the two prefixes are equal outside the internal step rule's domain on the received program.
- theorem `stepAdmittingRunResultM_eq`: for every root-row input the two public runs are equal computations outside the internal step rule's domain on the received program.
- theorem `runResultM_runState_stepAdmitting`: for every program, root-row input and entry state, an internal step violation of a received program with no activated host level yields its error and the entry state.
- def `Witness.root`: a program root that holds the builtin `b` as its private member `S`, never called, and returns `7`.
- def `Witness.program`: the program of `root b`.
- theorem `Witness.ok_of_toBool`: a check whose verdict is `true` returned success.
- theorem `Witness.programs_differ`: the program check before the rule admitted the held map element, filter verdict and take verdict steps, and the check after it refuses them.
- theorem `Witness.algorithms_differ`: the algorithm check before the rule admitted all four held steps, and the check after it refuses them.
- theorem `Witness.refused`: the former public run refused the held map element, filter verdict and take verdict steps, each with its message, and left every entry state.
- def `Witness.observe`: the neutral value of a run.
- 2 guards (lines 506, 511): before the rule a program that holds one of the three steps ran to its result, and one that holds the materializer was refused.
- 4 guards (lines 508, 509, 510, 513): the former public run refuses each held step with its message.
- 5 axiom pins, of `checkProgramAdmission_eq_stepAdmitting`, `runResultM_runState_stepAdmitting`, `stepAdmittingRunResultM_eq`, `programs_differ`, `refused`: the axioms each proof used.

**`IdentityCoherenceAdmission.lean`** (module removed, 444 lines at `ae8b1ee8`). The frozen admission before the declaration identity rules and its comparison with the check after them.

- def `identityTrustingCheckAlgorithmAdmission`: the algorithm-tree check before the declaration identity rules.
- def `identityTrustingValidateAlgorithm`: the algorithm admission entry before the declaration identity rules.
- def `identityTrustingCheckProgramAdmission`: the program check before the declaration identity rules.
- def `identityTrustingValidateExplicitParamOutputInvariantExpr`: the public admission entry before the declaration identity rules.
- def `identityTrustingWithAdmittedProgram`: the run prefix before the declaration identity rules.
- def `identityTrustingRunResultM`: the public run before the declaration identity rules.
- def `identityRefusal?`: the declaration identity violation where the frozen earlier rules are clean.
- theorem `identityRefusal?_eq_none`: no declaration identity violation rules out the new diagnostic.
- theorem `identityRefusal?_some`: that violation is a property identity conflict or an owner view conflict.
- theorem `checkProgramAdmission_eq_identityTrusting`: for every program, the check before the internal step rule (`InternalStepAdmission`) returns the declaration identity violation when it takes precedence and the former outcome otherwise.
- theorem `identityTrustingCheckProgramAdmission_eq`: outside the declaration identity rules' domain the two checks have the same outcome.
- theorem `checkAlgorithmAdmission_eq_identityTrusting`: the algorithm-level check before the internal step rule adds exactly the same declaration identity refusal.
- theorem `identityTrustingValidateAlgorithm_runState`: that algorithm entry returned its check's translated outcome and its entry state.
- theorem `validateAlgorithm_runState_identityTrusting`: the algorithm entry before the internal step rule returns exactly the translated check and the original state.
- theorem `checkProgramAdmission_declarationIdentity`: under clean earlier rules, the program check refuses a declaration identity conflict with exactly that violation, before the internal step rule and the walk.
- theorem `identityTrustingValidate_runState`: that public entry returned its check's translated outcome and its entry state.
- theorem `identityTrustingValidate_eq`: outside the declaration identity rules' domain the former entry and the entry before the internal step rule are equal.
- def `identityTrustingAdmitReceived`: the admission of a received program before the declaration identity rules.
- theorem `identityTrustingAdmitReceived_of_clean`: on a program with no activated host level it was that check of the identified tree.
- theorem `identityTrustingAdmitReceived_of_activated`: on a program with an activated host level it was the misplaced-token refusal.
- theorem `identityTrustingWithAdmittedProgram_split`: that prefix applied the incoming entry to the received program and that public entry to the identified one, then passed it on.
- theorem `identityTrustingWithAdmittedProgram_runState`: that prefix over its admission of the received program, for every run it starts and every entry state.
- def `receivedIdentityRefusal?`: the declaration identity violation of a received program, where no activated host level comes first.
- theorem `withAdmittedProgram_runState_identityTrusting`: for every continuation and entry state, a declaration identity violation of a received program with no activated host level makes the prefix before the internal step rule return its error and the entry state.
- theorem `identityTrustingWithAdmittedProgram_eq`: the two prefixes are equal outside the declaration identity rules' domain on the received program.
- theorem `identityTrustingRunResultM_eq`: for every root-row input the two public runs are equal computations outside the declaration identity rules' domain on the received program.
- theorem `runResultM_runState_identityTrusting`: for every program, root-row input and entry state, a declaration identity violation of a received program with no activated host level makes the public run before the internal step rule yield its error and the entry state.
- def `Witness.row`: the runtime alias row of the recorded experiment `ScopeIdentity.lean`.
- def `Witness.aliasOf`: the alias of declaration `declaration` over that row.
- def `Witness.view`: an owner view of a declaration with one alias member.
- def `Witness.library`: a library level that holds one such view.
- def `Witness.program`: a program whose two libraries present one owner declaration with two different alias declarations.
- def `Witness.identified`: the identified witness, which both checks are given.
- def `Witness.observe`: the neutral value of a run and the number of binding cells it recorded.
- 2 guards (lines 405, 420): the check and the run before the rules admit the identified witness, and the run returns `(10, 10)` with one binding cell.
- 4 guards (lines 407, 409, 411, 421): the former rules refuse it with the owner view conflict, at the program check, at the algorithm check and in the run.
- 4 axiom pins, of `checkProgramAdmission_eq_identityTrusting`, `runResultM_runState_identityTrusting`, `identityTrustingRunResultM_eq`, `identityRefusal?_some`: the axioms each proof used.

**`HostActivationAdmission.lean`** (module removed, 253 lines at `ae8b1ee8`). The frozen prefix and run before the incoming check of a received program, compared with the former rules' run.

- def `identifiedOnlyWithAdmittedProgram`: the run prefix before the incoming check: it judged only the identified program.
- def `identifiedOnlyRunResultM`: the public run over that prefix.
- theorem `identifiedOnlyWithAdmittedProgram_split`: the former prefix applied the public admission entry to the identified program, then passed it on.
- theorem `identifiedOnlyWithAdmittedProgram_runState`: the former prefix over the public admission check of the identified tree, for every run it starts and every entry state.
- theorem `withAdmittedProgram_runState_identifiedOnly`: the prefix after the incoming check gives the misplaced-token error and the entry state on a received activated host level, and the former prefix's run otherwise.
- theorem `identifiedOnlyWithAdmittedProgram_eq`: the two prefixes are equal on every program that holds no activated host level.
- theorem `identifiedOnlyRunResultM_eq`: for every root-row input the two public runs are equal computations on every program that holds no activated host level.
- theorem `runResultM_runState_identifiedOnly`: the same for the public run, for every root row input and entry state.
- def `Witness.program`: the block whose body is `1` under the host level of token `4` that carries the activation `3` (`ValidationFrameGuards.hostWithActivation`).
- def `Witness.hostOnly`: the same block under the host level of token `4` with no activation.
- theorem `Witness.holds`: the received witness holds an activated host level, and identification clears it.
- theorem `Witness.refused`: the former public run refused the witness with the misplaced-token error and left every entry state.
- 5 guards (lines 215, 217, 218, 226, 230): the former check refuses the received witness with `hostMisplaced` and admits its identified tree, and the live run refuses it and returns `1` for the same level without its activation (the live part is guarded in `ValidationFrameGuards`, `hostWithActivation` and `hostTokenOnly`).
- 2 guards (lines 223, 227): the run over the former prefix returned `1` for both programs.
- 4 axiom pins, of `withAdmittedProgram_runState_identifiedOnly`, `runResultM_runState_identifiedOnly`, `identifiedOnlyRunResultM_eq`, `refused`: the axioms each proof used.

**`AliasFieldAdmission.lean`** (module removed, 333 lines at `ae8b1ee8`). The frozen admission before the alias declaration field rule and its comparison with the check after it.

- def `targetOnlyCheckAlgorithmAdmission`: the algorithm-tree check before the alias declaration field rule.
- def `targetOnlyValidateAlgorithm`: the algorithm admission entry before the alias declaration field rule.
- def `targetOnlyCheckProgramAdmission`: the program check before the alias declaration field rule.
- def `targetOnlyValidateExplicitParamOutputInvariantExpr`: the public admission entry before the alias declaration field rule.
- def `targetOnlyWithAdmittedProgram`: the run prefix before the alias declaration field rule.
- def `targetOnlyRunResultM`: the public run before the alias declaration field rule.
- def `fieldRefusal?`: the field conflict where the former host provenance check is clean.
- theorem `fieldRefusal?_eq_none`: no field conflict rules out the new diagnostic.
- theorem `fieldRefusal?_some`: the new diagnostic is always a field conflict, reported with its alias's target.
- theorem `checkProgramAdmission_eq_targetOnly`: for every program, the current check returns the field rule's violation when it takes precedence and the former outcome otherwise.
- theorem `targetOnlyCheckProgramAdmission_eq`: outside the field rule's domain the two checks have the same outcome.
- theorem `checkAlgorithmAdmission_eq_targetOnly`: the algorithm-level check adds exactly the same field refusal.
- theorem `validateAlgorithm_runState_targetOnly`: the algorithm entry returns exactly the translated check and the original state.
- theorem `checkProgramAdmission_fieldConflict`: under a clean host provenance check, the program check refuses a field conflict with exactly that violation, before the materializer refusal and the walk.
- theorem `targetOnlyValidate_runState`: that public entry returned its check's translated outcome and its entry state.
- theorem `targetOnlyValidate_eq`: outside the field rule's domain the two entries are equal.
- theorem `targetOnlyWithAdmittedProgram_split`: that prefix applied the incoming entry to the received program and that public entry to the identified one, then passed it on.
- theorem `targetOnlyWithAdmittedProgram_runState`: that prefix over its admission of the received program, for every run it starts and every entry state.
- theorem `withAdmittedProgram_runState_targetOnly`: for every continuation and entry state, a field rule violation on the identified tree returns its error and the entry state.
- theorem `targetOnlyWithAdmittedProgram_eq`: the two prefixes are equal outside the field rule's domain on the identified tree.
- theorem `targetOnlyRunResultM_eq`: for every root-row input the two public runs are equal computations outside the field rule's domain on the identified tree.
- theorem `runResultM_runState_targetOnly`: for every program, root-row input and entry state, a field rule violation on the identified tree yields its error and the entry state.
- def `Witness.target`: the shared target `G`, whose public member is `X = 1`.
- def `Witness.reference`: the transparent reference `A = G` of declaration 7.
- def `Witness.carrier`: the same declaration with the same written target, switched into a structural forwarding carrier: `B.X` reads `X` among the carrier's own declarations, and it has none.
- def `Witness.program`: one declaring level holding `G`, `A` and `B`, reading `A.X` and `B.X`.
- def `Witness.identified`: the identified witness, which both checks are given.
- 2 guards (lines 293, 307): the check and the run before the rule admit the witness, and the run returns the alias members' values.
- 4 guards (lines 294, 296, 298, 310): the former check and the live run refuse it with the alias kind conflict (the live part is guarded in `ValidationFrameGuards`, `kindCopied`).
- 4 axiom pins, of `checkProgramAdmission_eq_targetOnly`, `runResultM_runState_targetOnly`, `targetOnlyRunResultM_eq`, `fieldRefusal?_some`: the axioms each proof used.

**`MaterializerAdmission.lean`** (module removed, 241 lines at `ae8b1ee8`). The frozen admission before the internal materializer refusal and its comparison with the check after it.

- def `historicalCheckProgramAdmission`: the program check before the materializer refusal.
- def `historicalValidateExplicitParamOutputInvariantExpr`: the public admission entry before the materializer refusal.
- def `historicalWithAdmittedProgram`: the run prefix before the materializer refusal.
- def `historicalRunResultM`: the public run before the materializer refusal.
- def `newlyRefused`: whether the new materializer diagnostic takes precedence.
- theorem `newlyRefused_eq_false`: the absence of the builtin rules out the materializer diagnostic.
- theorem `checkProgramAdmission_eq_historical`: for every program, the current check returns the materializer violation when it takes precedence and the former outcome otherwise.
- theorem `historicalCheckProgramAdmission_eq`: outside the materializer diagnostic's domain the two checks have the same outcome.
- theorem `checkProgramAdmission_internalMaterializer`: under a clean host provenance check, the program check refuses a held materializer with exactly that violation, before the walk.
- theorem `historicalValidate_runState`: the former entry returned its check's translated outcome and its entry state.
- theorem `historicalValidate_eq`: outside the materializer diagnostic's domain the two entries are equal.
- theorem `historicalWithAdmittedProgram_split`: the former prefix applied the former entry to the identified program, then passed it on.
- theorem `historicalWithAdmittedProgram_runState`: the former prefix over its check, for every run it starts and every entry state.
- theorem `withAdmittedProgram_runState_historical`: for every continuation and entry state, a materializer violation on the identified tree returns its error and the entry state.
- theorem `historicalWithAdmittedProgram_eq`: the two prefixes are equal outside the materializer diagnostic's domain on the identified tree.
- theorem `historicalRunResultM_eq`: for every root-row input the two public runs are equal computations outside the materializer diagnostic's domain on the identified tree.
- theorem `runResultM_runState_historical`: for every program, root-row input and entry state, a materializer violation on the identified tree yields its error and the entry state.
- def `Witness.program`: the witness `M([tick()], [3])`, with `M` bound to the internal materializer.
- theorem `Witness.ok_of_toBool`: a check whose verdict is `true` returned success.
- theorem `Witness.checks_differ`: the check before the refusal admitted the witness, and the former check after it refuses it.
- 4 axiom pins, of `checkProgramAdmission_eq_historical`, `runResultM_runState_historical`, `historicalRunResultM_eq`, `checks_differ`: the axioms each proof used.

**`TypedAdmission.lean`** (module removed, 541 lines at `ae8b1ee8`). The string-typed former walk, checks and run, proved to be the translation of the typed ones; its check and run statements stand on `MaterializerAdmission`, and its walk equalities were lemmas of those statements.

- def `untypedValidateConditionalBranchArities`: the branch arity check that reported `Error` values.
- def `untypedValidateAlgorithmTree`: the former walk over an algorithm tree, which reported `Error` values.
- def `untypedValidateScopeTree`: the same walk over a host-built parent scope.
- def `untypedValidateExprTree`: the same walk over an expression.
- def `untypedAliasDeclarationViolation?`: the former alias target rule, which returned a message.
- def `untypedHostProvenanceViolation?`: the former host provenance check, which returned a message.
- def `untypedCheckAlgorithmAdmission`: the former algorithm-tree check over those walks.
- def `untypedValidateExplicitParamOutputInvariant`: its stateful entry.
- def `untypedCheckProgramAdmission`: the former program check over those walks.
- def `untypedValidateExplicitParamOutputInvariantExpr`: its stateful entry.
- def `untypedRunResultM`: the former public run over that entry.
- theorem `except_error_bind`: a pure early error ends an `Except` computation, whatever follows it.
- theorem `mapError_pure`: translating a success changes nothing.
- theorem `mapError_error`: translating an error translates its payload.
- theorem `mapError_error_bind`: a translated early error is the translated error, whatever follows it.
- theorem `mapError_error_bind'`: the translation of an early error ends the translated computation, whatever follows it.
- theorem `mapError_bind`: translation distributes over sequencing.
- theorem `mapError_ite`: translation distributes over a conditional.
- theorem `mapError_forIn`: translation distributes over a `for` loop.
- theorem `mapError_forM`: translation distributes over `forM`.
- theorem `forIn_congr_member`: a `for` loop depends on its body only at members of the list.
- theorem `forM_congr_member`: congruence of a `forM` under list membership.
- theorem `untypedBranchArities_eq`: the former branch arity check is the translation of the typed one.
- macro `translate_disch`: the tactic that discharges a recursive call's size side condition.
- theorem `untypedAlgorithmTree_eq`: the former walk is the translated walk over an algorithm tree, for every tree, label, chain and alias count.
- theorem `untypedScopeTree_eq`: the former walk is the translated walk over a host-built parent scope.
- theorem `untypedExprTree_eq`: the former walk is the translated walk over an expression.
- theorem `untypedAliasDeclarationViolation_eq`: the former alias declaration rule reported the message of the current rule's violation.
- theorem `untypedHostProvenanceViolation_eq`: the former host provenance check reported the message of the typed check's violation.
- theorem `untypedCheckProgramAdmission_eq`: the former program check is the translated typed one before the materializer refusal.
- theorem `untypedCheckAlgorithmAdmission_eq`: the former admission check of one algorithm tree is the translated typed one, for every tree and label.
- theorem `untypedValidate_eq`: the former public entry is the typed one before the materializer refusal.
- theorem `untypedValidateAlgorithm_eq`: the former validation of one algorithm tree is the typed entry before the field rule, for every tree and label.
- theorem `untypedValidate_runState`: from every entry state the former validation of a program returned the translated outcome of the typed public admission check — success, or its first violation's error with that error's payload — and the entry state itself.
- theorem `untypedValidateAlgorithm_runState`: the same for the former validation of one algorithm tree.
- theorem `untypedRunResultM_eq`: the former public run is the typed one before the materializer refusal.
- 5 axiom pins, of `untypedAlgorithmTree_eq`, `untypedCheckProgramAdmission_eq`, `untypedValidate_eq`, `untypedValidate_runState`, `untypedRunResultM_eq`: the axioms each proof used.

**`PureAdmission.lean`** (module removed, 447 lines at `ae8b1ee8`). The stateful former walk and run, proved to be the lift of the pure walk of `TypedAdmission`.

- def `legacyValidateConditionalBranchArities`: the branch arity check as an `EvalM` computation.
- def `legacyValidateAlgorithmTree`: the former walk over an algorithm tree as an `EvalM` computation.
- def `legacyValidateScopeTree`: the same walk over a host-built parent scope.
- def `legacyValidateExprTree`: the same walk over an expression.
- def `legacyValidateExplicitParamOutputInvariant`: the former algorithm entry over that walk.
- def `legacyValidateExplicitParamOutputInvariantExpr`: the former public entry over that walk.
- def `legacyRunResultM`: the former public run over that entry.
- theorem `error_bind`: an early error ends an `EvalM` computation, whatever follows it.
- theorem `lift_pure`: lifting a success changes nothing.
- theorem `lift_bind`: lifting distributes over sequencing.
- theorem `lift_error_bind`: a pure early error is the `EvalM` one, whatever follows it.
- theorem `lift_error_bind'`: the lift of an early error ends the computation, whatever follows it.
- theorem `lift_ite`: lifting distributes over a conditional.
- theorem `lift_forIn`: lifting distributes over a `for` loop.
- theorem `lift_forM`: lifting distributes over `forM`.
- theorem `forIn_congr_mem`: a `for` loop depends on its body only at members of the list.
- theorem `forM_congr_mem`: congruence of a `forM` under list membership.
- theorem `legacyBranchArities_eq`: the former branch arity check is the lift of the pure one.
- macro `lift_disch`: the tactic that discharges a recursive call's size side condition.
- theorem `legacyAlgorithmTree_eq`: the former walk is the lifted walk over an algorithm tree, for every tree, label, chain and alias count.
- theorem `legacyScopeTree_eq`: the former walk is the lifted walk over a host-built parent scope.
- theorem `legacyExprTree_eq`: the former walk is the lifted walk over an expression.
- theorem `legacyValidate_eq`: the former public entry is the lift of the pure one that replaced it.
- theorem `legacyValidateAlgorithm_eq`: the former validation of one algorithm tree is the typed entry before the field rule, for every tree and label.
- theorem `legacyValidate_runState`: from every entry state the former public entry returned the pure check's outcome and the entry state.
- theorem `legacyValidateAlgorithm_runState`: the same for the former validation of one algorithm tree.
- theorem `legacyRunResultM_eq`: the former public run is the run over the pure check that replaced it.
- 5 axiom pins, of `legacyAlgorithmTree_eq`, `legacyValidate_eq`, `legacyValidateAlgorithm_eq`, `legacyValidate_runState`, `legacyRunResultM_eq`: the axioms each proof used.

**`AliasDeclarationConverse.lean`** (module removed, 1,201 lines at `ae8b1ee8`). The converse of the former alias target scan and its order (the theorems and guards about written target agreement, `aliasTargetsAgree`, stay).

- theorem `viewRetaining_same_declaring_scope_refl`: the former declaring scope comparison was reflexive.
- theorem `viewRetaining_same_declaring_scope_symm`: it was symmetric.
- theorem `viewRetaining_same_declaring_scope_trans`: it was transitive on chains with one identity presence profile.
- theorem `viewRetaining_same_parent_refl`: the former parent comparison was reflexive.
- theorem `viewRetaining_same_parent_symm`: it was symmetric.
- theorem `viewRetaining_same_parent_trans`: it was transitive on chains with one identity presence profile.
- def `viewRetainingIdentityCore`: the former comparison of two non-builtin algorithms.
- theorem `viewRetaining_same_identity_eq`: the former callable comparison was the builtin comparison or that core.
- theorem `viewRetaining_identity_core_refl`: that core was reflexive.
- theorem `viewRetaining_identity_core_symm`: it was symmetric.
- theorem `viewRetaining_identity_core_trans`: it was transitive on chains with one identity presence profile.
- theorem `viewRetaining_same_identity_refl`: the former callable comparison was reflexive.
- theorem `viewRetaining_same_identity_symm`: it was symmetric.
- theorem `viewRetaining_same_identity_trans`: it was transitive on chains with one identity presence profile.
- theorem `sameBinding_refl`: an alias occurrence shared its own binding.
- theorem `sameBinding_symm`: sharing a binding was symmetric.
- theorem `sameBinding_eq`: two occurrences shared a binding exactly for one callable declaration, one declaring chain and compatible activations.
- def `OneContext`: two occurrences in one declaring context: one callable declaration under one declaring chain.
- theorem `OneContext.sameBinding_right`: the relation cannot tell two occurrences of one declaring context apart.
- theorem `OneContext.sameBinding_left`: the same on the left side of the relation.
- theorem `OneContext.sameBinding`: two occurrences of one declaring context share a binding.
- theorem `sameBinding_of_declaration_ne`: occurrences of different callable declarations never share a binding.
- def `remembered`: the occurrences the former scan remembered after a conflict-free prefix.
- theorem `remembered_append`: the memory after two prefixes is the memory after the second from the memory after the first.
- theorem `go_append_of_none`: a conflict-free prefix leaves the scan of the rest with the prefix's memory.
- theorem `go_append_of_some`: a conflict in a prefix is the conflict of every extension.
- theorem `go_prefix_none`: a prefix of a conflict-free list is conflict-free.
- theorem `mem_remembered_of_mem_seen`: the memory only grows.
- theorem `mem_of_mem_remembered`: everything remembered was remembered before or scanned.
- theorem `remembered_pairwise`: remembered occurrences never share a binding with each other.
- theorem `eq_of_pairwise`: in a list without binding-sharing pairs, two binding-sharing members are one occurrence.
- theorem `remembered_keeps_context`: a remembered occurrence stayed the only one of its context in the memory.
- theorem `scan_reaches`: the scan compared a later occurrence with the remembered one of its context.
- theorem `conflictIn_context_exact`: in one declaring context, a later disagreeing target was reported with the remembered first target.
- theorem `conflictIn_context`: in one declaring context, a later disagreeing target made the scan refuse.
- theorem `conflictIn_first_declaration`: the first occurrence of a declaration was the one every later occurrence of its context was compared with.
- def `BindingTransitive`: the transitivity domain of the scan: `sameBinding` is transitive on the scanned occurrences.
- theorem `bindingTransitive_of_profiles`: sharing a binding is transitive when the declaring chains have one identity presence profile.
- theorem `bindingTransitive_of_uniform_profile`: in particular, occurrences whose declaring chains all have one profile.
- theorem `go_ne_none_of_pair`: the scan found a conflict whenever a binding-sharing pair ahead of it disagreed.
- theorem `conflictIn_ne_none_of_pair`: the converse of soundness: a disagreeing pair of one binding made the former rule refuse.
- theorem `pair_sublist_of_mem`: two different members of a list occur in one order or the other.
- theorem `conflictIn_none_iff`: on the transitivity domain, the former rule passed exactly when every binding-sharing pair agreed.
- theorem `conflictIn_first_conflict`: the former rule reported the first conflict in traversal order.
- def `occurrences`: the occurrences the alias declaration rule scans for an expression, in input traversal order.
- theorem `conflictExpr_eq`: the former rule of an expression was the scan of its occurrences.
- theorem `conflictExpr_context`: the converse in one declaring context, for an expression.
- theorem `conflictExpr_context_pair`: a disagreeing pair under one parent made an expression's rule refuse.
- theorem `conflictExpr_none_iff`: the exact characterization, for an expression.
- theorem `conflictExpr_one_level_iff`: in one declaring level, the former rule passed exactly when all occurrences of each declaration agreed.
- theorem `conflictExpr_first_conflict`: the first conflict in traversal order, for an expression.
- theorem `hostProvenance_none_iff_agree`: with a clean host-token scan, on the transitivity domain, the host provenance check passes exactly when every binding-sharing pair of occurrences agrees.
- theorem `public_refused_context`: the former public run refused a context conflict.
- theorem `public_refused_first_conflict`: the former public refusal named the first conflict.
- theorem `sameBinding_distinct_levels`: two occurrences under two identified declaring levels with different declaration identities never share a binding, whatever their declarations and targets.
- theorem `sameBinding_distinct_activations`: one declaring level in two activations is two declaring contexts: its occurrences never share a binding, whatever their targets.
- theorem `conflictIn_pair_none_of_unrelated`: two occurrences that share no binding make no conflict, whatever their targets.
- theorem `conflictIn_pair_none_of_agree`: consistent reuse: two occurrences with agreeing written targets make no conflict, whatever their contexts.
- theorem `conflictIn_pair_context`: the witness shape: two occurrences of one declaring context with disagreeing targets.
- theorem `order_first_pair_wins`: within one context the first disagreeing occurrence was reported.
- theorem `order_reports_first_written_target`: the reported earlier target was the binding's first written target.
- theorem `order_interleaved_contexts`: between two contexts, the conflict completed first in traversal order was reported.
- theorem `agree_shared_views`: two view tokens of one shared declaration were one written target.
- theorem `order_reports_first_block`: the same for targets that are two blocks of one declaration.
- def `bindingTransitiveB`: `BindingTransitive`, decided.
- theorem `bindingTransitive_of_B`: that decision is sound.
- def `pairsAgreeB`: every binding-sharing pair agrees, decided.
- theorem `pairsAgree_of_B`: that decision is sound.
- def `characterizedB`: on the transitivity domain, the scan's verdict was the characterization.
- def `reported`: the violation the rule reports for the identified tree, by target names.
- def `aliasTo`: an alias of declaration `shared d` to the name `target`.
- def `blockWith`: a block of declaration `shared d` with the rows `rows`.
- def `ordered`: a level with three disagreeing alias pairs and one in a host-built parent scope.
- 5 guards (lines 1137, 1138, 1139, 1140, 1141): the former scan reported open targets, then properties, then rows, then the host-built parent.
- 4 guards (lines 1145, 1149, 1155, 1159): it reported a target's inner conflict and the occurrence order as written.
- 5 guards (lines 1165, 1167, 1169, 1172, 1176): two declaring levels, two host levels or two activations were two contexts, and one declaration on two blocks was one.
- 2 guards (lines 1181, 1183): an alias without an identity was not scanned.
- 6 guards (lines 1188, 1189, 1190, 1191, 1193, 1197): the decided characterization agreed with the scan on the witnesses.

The theorems and guards about written target agreement are in `WrittenTargetView.lean` now.

**`ValidationFrameGuards.lean`** (2,078 lines at `ae8b1ee8`). The guards that compare the check, the algorithm check and the run prefix with each former rule set, and the guards of the four Lean-only parts (the fixtures, with the live verdict of each, stay).

- def `identityReused`: one property identity on two declarations that compute the same value (a Lean-only refusal, instance 4).
- def `formerRunRefuses`: the run before the incoming check refused a program with a given error.
- def `agreesWithFormer`: the string-typed former check and entry agree with the translated typed ones on a program.
- def `materializerOverFormer`: the check before the alias field rule against the one before the materializer refusal.
- def `currentOverTargetOnly`: the check after the alias field rule against the one before it.
- def `stepAdmittingOverIdentityTrusting`: the check after the declaration identity rules against the one before them.
- def `structureTrustingOverStepAdmitting`: the check after the internal step rule against the one before it.
- def `structureTrustingAlgorithmOverStepAdmitting`: the same for the algorithm check.
- def `duplicateAdmittingOverStructureTrusting`: the check after the declaration structure rules against the one before them.
- def `duplicateAdmittingAlgorithmOverStructureTrusting`: the same for the algorithm check.
- def `viewAdmittingOverDuplicateAdmitting`: the check after the duplicate name rule against the one before it.
- def `viewAdmittingAlgorithmOverDuplicateAdmitting`: the same for the algorithm check.
- def `currentOverViewAdmitting`: the current check against the one before the one declaration rule.
- def `currentAlgorithmOverViewAdmitting`: the same for the algorithm check.
- def `formerStructureRefusals`: the violation the former structure rules gave each structure fixture.
- def `changedByDeclarationRule`: the fixtures whose verdict the one declaration rule changed.
- def `formerVerdict`: the verdict of the check before the one declaration rule, with its entry.
- def `currentOverIdentifiedOnly`: the prefix after the incoming check against the one before it.
- def `stepAdmittingOverIdentityTrustingPrefix`: the prefix after the declaration identity rules against the one before them.
- def `structureTrustingOverStepAdmittingPrefix`: the prefix after the internal step rule against the one before it.
- def `duplicateAdmittingOverStructureTrustingPrefix`: the prefix after the declaration structure rules against the one before them.
- def `viewAdmittingOverDuplicateAdmittingPrefix`: the prefix after the duplicate name rule against the one before it.
- def `currentOverViewAdmittingPrefix`: the current prefix against the one before the one declaration rule.
- 3 guards (lines 164, 208, 211): the messages of the three Lean-only parts: a property identity, an owner view's lists, an owner view's open lists.
- 2 guards (lines 627, 630): the check before the materializer refusal admitted the materializer fixtures, and reported a walk violation first.
- 2 guards (lines 701, 702): a property identity of its own on a copied member was a difference (the rebuilt guard checks that it makes none).
- 5 guards (lines 753, 754, 755, 775, 776): one property identity on two declarations was refused, before a different list in either order.
- 4 guards (lines 763, 764, 771, 773): two lists of one declaration were refused under one and two view tokens, and one list admitted.
- 4 guards (lines 891, 898, 938, 941): before the internal step rule both checks admitted the held steps, or reported the walk's violation.
- 23 guards (lines 1309, 1310, 1314, 1315, 1317, 1322, 1323, 1325, 1330, 1331, 1333, 1344, 1345, 1346, 1347, 1350, 1351, 1355, 1358, 1359, 1363, 1365, 1371): on every fixture, each former rule set's check gives the outcome of the next one outside that rule's domain, and the rule's violation inside it.
- 11 guards (lines 1387, 1389, 1399, 1400, 1405, 1406, 1410, 1412, 1413, 1417, 1420): the same on the 72 internal step fixtures.
- 9 guards (lines 1496, 1499, 1510, 1512, 1516, 1517, 1521, 1524, 1528): the same on the declaration structure fixtures, with the eight former structure refusals.
- 6 guards (lines 1588, 1592, 1604, 1605, 1609, 1616): the same on the duplicate name fixtures, with the eighteen refusals A-1 added.
- 3 guards (lines 1694, 1697, 1702): the same on the declaration rule fixtures, with the ten verdicts B-2 changed, four of them new refusals.
- 1 guard (line 1785): the run before the incoming check returned the activated host fixtures' values.
- 14 guards (lines 1835, 1856, 1859, 1883, 1888, 1915, 1919, 1943, 1958, 1962, 1969, 1970, 1974, 1988): the same comparisons for the run prefix, which the former prefixes let start its run.

Two `example`s that applied the former prefix before the incoming check, and two that read the former admitted set (`ViewAdmitted`), go with them. Restated over the live check, its entry and the prefix: the guards at lines 215, 756 to 758, 772, 778 to 780, 782 to 784, 786, 922, 923, 927, 1041, 1045, 1685, 1687, 1780, 1862 and 1981 (`occurrence` and `listsCopied` replace the fixtures `ownerView`, `twoViews` and `viewsUnmarked`; `currentVerdict` is written out in its one guard). Line 1895 repeated part of line 1796, which stays.

**`HeapInsertionPrivatePathsGuards.lean`** (897 lines at `ae8b1ee8`). The comparison with the run at `a02e20c7`, which accepted the raw host examples (`MaterializerAdmission.historicalRunResultM`); the live run's outcomes stay guarded.

- def `formerRun`: the public run before the materializer refusal.
- 3 guards (lines 668, 670, 671): before the refusal, the host-bound materializer programs ran to a demand cycle or to their list.
- 1 guard (line 731): before the refusal, the forged programs failed on an algorithm read as a Boolean.
- 1 guard (line 737): on programs without a held materializer the former and the live run agree.

**Ledger citations** that go with them.

- E-6: the equalities of every former admission check, entry and run with the current ones, the domains where they differ, the witnesses for each difference, and the source comparisons of the frozen text.
- E-39: the admission entry before the duplicate name rule.
- § Public admission proof interfaces: the unfolding targets that were former entries: the states of `untypedValidateExplicitParamOutputInvariant`, `legacyValidateExplicitParamOutputInvariant` and the entry before the materializer diagnostic.
- § E-18.11: the public run before the materializer diagnostic, as the run of a hand-built program that holds an internal materializer.
- § Retaining frozen proof layers: the whole section: the retention rule and, per change, the statements restated over frozen copies.

#### Instance 2: the duplicate-name lookup arms

81 theorems, 72 definitions, 80 guards and 14 axiom pins.

**`KatLang.lean`** (20,235 lines at `ae8b1ee8`). The lookup arms no admitted program reaches.

- def `declaresMoreThanOnce`: whether a declaration list names one name more than once.
- def `parentPropertyDuplicate?`: the refusal of a lexical name that its nearest declaring level repeats.
- def `memberDuplicate?`: the refusal of a member name that its receiver repeats.
- def `openTargetHeadDuplicate?`: the refusal of an `open` target whose head name is repeated.
- branch `ActivatedBody.admissionError?`: its first arm, the refusal of a body that declares a name twice (the decision keeps its other two refusals).

**`DotMemberDuplicateRefusal.lean`** (module removed, 650 lines at `ae8b1ee8`). The dot bodies before the duplicate member refusal (HEAD `625b8c8e`), their agreement with the bodies after it where no receiver repeats a name, and the refusal's own statements.

- def `historicalSelectDotEdge`: the former dot decision (HEAD `625b8c8e`): a receiver's first declaration of the name, whatever it declares.
- def `historicalAliasStepNavigateWith`: the former member walk of a static alias path (HEAD `625b8c8e`).
- def `historicalClassifyPlanRouteWith`: the former plan-route classification (HEAD `625b8c8e`), over the former dot decision.
- def `historicalProjectNeedStructuralMember`: the former callable projection of a dot path (HEAD `625b8c8e`).
- def `historicalResolveDotReceiver?`: the former receiver navigation (HEAD `625b8c8e`).
- def `historicalEvalDotCallCounted`: the former dot evaluation (HEAD `625b8c8e`), over the former dot decision.
- def `historicalEvalStep`: the historical step: the frozen bodies answer the three dot requests; every other body runs as it stands.
- def `historicalEvalFuel`: the historical fuel evaluator: the historical step iterated, every answer normalized as `evalFuel` normalizes it.
- theorem `historicalEvalFuel_succ`: one fuel step of that evaluator is its step over the normalized answers one fuel lower.
- theorem `memberDuplicate?_eq_some_iff`: the refusal names exactly a name its receiver declares more than once.
- theorem `memberDuplicate?_eq_none_iff`: the verdict is silent exactly for a name the receiver does not repeat.
- theorem `lookupPropDefAny?_isSome_of_declaresMoreThanOnce`: a list that repeats a name declares it.
- theorem `lookup_of_memberDuplicate`: a receiver that declares a name more than once selects it.
- theorem `memberDuplicate?_of_miss`: a name the receiver does not declare is never refused.
- theorem `selectDotEdge_refuses`: the dot decision refuses a duplicated member in place of selecting it, whatever its access.
- theorem `historicalSelectDotEdge_error`: the former decision reported no error but a local-only one.
- theorem `selectDotEdge_eq_historical`: on a receiver that does not declare the requested name twice the dot decision is the historical one.
- def `NoRepeats`: a receiver answer that declares no name more than once (or no receiver).
- def `Post`: every value a computation completes with satisfies `P` (from every state).
- theorem `evalM_ext`: two computations with the same run from every state are equal.
- theorem `bind_congr`: binding equal continuations.
- theorem `bind_congr_post`: binding continuations that agree on every value the computation completes with.
- theorem `aliasStepNavigateWith_eq_historical`: the static alias path walk is the historical one for a structure answer whose receivers declare no name twice.
- theorem `classifyPlanRouteWith_eq_historical`: the plan route is the historical one for a receiver probe whose answers declare no name twice.
- theorem `projectNeedStructuralMember_eq_historical`: the callable projection is the historical one for an evaluator answer whose receiver structures declare no name twice.
- theorem `resolveDotReceiver_eq_historical`: the receiver navigation is the historical one for an evaluator answer whose receivers declare no name twice.
- theorem `evalDotCallCounted_eq_historical`: the dot evaluation is the historical one for an evaluator answer whose receiver declares no name twice.
- theorem `historicalEvalStep_other`: every request but the three dot requests is answered by the same body.
- def `Witness.first`: `D = 1`, `Mid`'s first declaration of `D`.
- def `Witness.second`: `D = 2`, its second.
- def `Witness.mid`: `Mid = { D = 1 / D = 2 / 0 }`: a host-built receiver that declares `D` twice.
- theorem `Witness.current_refuses`: the dot decision refuses `Mid.D`, from every site.
- theorem `Witness.historical_selects`: the frozen decision selected the first declaration, whose access is exported.
- theorem `Witness.decisions_differ`: the two decisions differ on a receiver that declares `D` twice.
- def `Witness.ownStructure`: the receiver's own structure, from every site.
- theorem `Witness.walk_refuses`: the walk `Mid.D` refuses `D`.
- theorem `Witness.historical_walk_selects`: the frozen walk selected the first declaration, wired under `Mid`.
- theorem `Witness.walks_differ`: the two alias walks differ on that receiver.

**`DotMemberDuplicateRefusalGuards.lean`** (243 lines at `ae8b1ee8`). The runs behind the admission before the duplicate name rule, where the dot bodies' own verdict decided, and the runs of the former evaluator (every refused and control program keeps its live guard over admission).

- def `runViaFormer`: the run behind the admission as it stood before the duplicate name rule.
- def `historical`: the former evaluator's run, behind the former admission.
- def `formerFueled`: the fuel evaluator's run behind the former admission.
- 3 guards (lines 168, 181, 182): behind the former admission the dot bodies refused each repeated member in both orders, where the former evaluator returned the first declaration's outcome.
- 4 guards (lines 197, 198, 206, 207): the same for the failing pair and the alias target.
- 5 axiom pins, of `selectDotEdge_refuses`, `selectDotEdge_eq_historical`, `evalDotCallCounted_eq_historical`, `decisions_differ`, `walks_differ`: the axioms each proof used.

The guards at lines 173, 186, 199 and 222 keep their live halves: what each declaration alone gives, and the controls.

**`OpenStepDuplicateRefusal.lean`** (module removed, 340 lines at `ae8b1ee8`). The `open` target walk and resolution before the duplicate member refusal (HEAD `f0255b1f`), and the refusal's own statements.

- def `historicalOpenNavigateWith`: the former member walk of an `open` target reference's static path (HEAD `f0255b1f`): a receiver's first declaration of the member, whatever it declares.
- def `historicalResolveAlgForOpen`: the former resolution of an `open` target (HEAD `f0255b1f`): a dotted step's receiver's first declaration of the member, whatever it declares.
- theorem `openNavigateWith_refuses`: a walk step whose receiver declares the member twice is refused in place of its selection, whatever its access, in the state the receiver's structure answer left.
- theorem `resolveAlgForOpen_refuses`: a dotted step whose receiver declares the member twice is refused in place of its selection, before its builtin, visibility and access checks, in the state the receiver's structure left.
- def `Unrepeated`: a structure answer that declares no name more than once.
- theorem `openNavigateWith_eq_historical`: the walk is the historical one over a structure answer whose receivers declare no name twice.
- def `RunsAsOrRefuses`: a run that is the historical run, or the refusal of a member declared twice.
- theorem `runsAsOrRefuses_bind`: running as the former run or refusing a repeated member is kept by sequencing.
- theorem `openNavigateWith_run`: the walk ran as the former one or refused a repeated member, from every state and for every structure answer.
- theorem `resolveAlgForOpen_run`: the resolution ran as the former one or refused a repeated member, from every state.
- def `Witness.provider`: `{ public P = v }`: a provider.
- def `Witness.first`: `public D = { public P = 1 }`, `Mid`'s first declaration of `D`.
- def `Witness.second`: `public D = { public P = 2 }`, its second.
- def `Witness.mid`: `Mid = { public D = { public P = 1 } / public D = { public P = 2 } / 0 }`: a host-built receiver that declares `D` twice.
- def `Witness.ownStructure`: the receiver's own structure.
- theorem `Witness.walk_refuses`: the walk of the reference path `Mid.D` refuses `D`.
- theorem `Witness.historical_walk_selects`: the frozen walk selected the first declaration, wired under `Mid`.
- theorem `Witness.walks_differ`: the two walks differ on a receiver that declares `D` twice.
- def `Witness.target`: the written target whose head is the block `mid` itself, stepping to `D`.
- theorem `Witness.resolution_refuses`: the resolution of the dotted step `D` refuses it.
- theorem `Witness.historical_resolution_selects`: the frozen resolution selected the first declaration, wired under the block.
- theorem `Witness.resolutions_differ`: the two resolutions differ on that receiver.

**`OpenStepDuplicateRefusalGuards.lean`** (331 lines at `ae8b1ee8`). The runs behind the former admission and the direct walks and resolutions that meet a repeated member (every refused and control program keeps its live guard over admission).

- def `formerFueled`: the fuel evaluator's run behind the former admission.
- def `resolveWrittenHistorically`: a written target resolved by the former resolution.
- def `hostLevel`: a host level that declares `Mid` twice, each declaring `D` twice, or once.
- def `underHost`: the context of a head algorithm under that level.
- 1 guard (line 197): behind the former admission the `open` steps refused each repeated member themselves.
- 10 guards (lines 221, 222, 223, 224, 225, 226, 227, 231, 234, 236): the resolution refused a repeated member where the former one selected the first declaration.
- 9 guards (lines 247, 248, 249, 250, 251, 252, 255, 256, 257): the same for a reference path's walk.
- 4 guards (lines 269, 270, 272, 274): a repeated head was refused before a repeated member of it.
- 7 axiom pins, of `openNavigateWith_refuses`, `resolveAlgForOpen_refuses`, `openNavigateWith_eq_historical`, `openNavigateWith_run`, `resolveAlgForOpen_run`, `walks_differ`, `resolutions_differ`: the axioms each proof used.

The guards at lines 254 and 297 are restated: the runtime link over the live walk, and each control with one of its two declarations.

**`OpenTargetHeadPrecheck.lean`** (module removed, 244 lines at `ae8b1ee8`). The placement of the head's duplicate refusal: before the resolution (Lean) or inside its name arm (C#).

- def `resolveAlgForOpenArmChecked`: `resolveAlgForOpen` with the head's duplicate refusal inside its name arm.
- def `resolveOpenArmChecked`: `resolveOpen` over that variant, without the check before it.
- theorem `error_bind`: premise 2: `EvalM`'s bind returns an error without running its continuation.
- theorem `openTargetHeadDuplicate?_dotMember`: premise 1: an argumentless member step's head is its receiver's, in the same context.
- theorem `openTargetHeadDuplicate?_resolve`: a name head was judged from the call stack's head.
- theorem `lookup_found_of_duplicate`: premise 3: the verdict and the direct lookup read the one walk `parentProperty?`, so a refused name is a found one.
- theorem `armChecked_of_none`: where the pre-check refuses nothing, the variant's path is `resolveAlgForOpen`'s.
- theorem `armChecked_of_some`: where the pre-check refuses, the variant's path reports that refusal itself.
- theorem `resolveOpen_eq_armChecked`: the check before the resolution is the name arm's own check: the two placements are one function.
- def `twice`: a host level that declares `B` twice and the builtin `C` once.
- def `underTwice`: the context of a head algorithm under that level.
- def `refusesDuplicate`: the outcome is the duplicate refusal of `name`.
- def `refusesBuiltin`: the outcome is the builtin refusal.
- 4 guards (lines 233, 234, 235, 236): both placements refuse a repeated head with the duplicate, as a name and as a member path's head.

The builtin refusal of a builtin head (lines 239, 241 and 242) is one guard of `OpenStepDuplicateRefusalGuards.lean` now.

**`OpenStructureHeadCheck.lean`** (453 lines at `ae8b1ee8`). The placement of the head step's duplicate verdict in the static reference walk, and the runs behind the former admission (the live head selections, the rebuilt corpus shapes and the public runs stay).

- def `leanHead`: the head step with its duplicate verdict as a separate walk.
- def `lookupLexicalDirectNoting`: the direct lookup that also noted a repeated name.
- def `notingHead`: the head step over that lookup.
- theorem `lookupLexicalDirectNoting_eq_walk`: the noting lookup is the walk from the reference's own level, with its repeat verdict.
- theorem `leanHead_eq_notingHead`: the two head steps are one function: the same outcome, error payload and selected member, for every reference and name.
- theorem `notingHead_of_none`: a head no level declares was an unknown name.
- theorem `notingHead_of_duplicate`: a head its nearest declaring level repeats was refused.
- theorem `notingHead_of_unique`: a head its nearest declaring level declares once was selected, wired under that level.
- def `openStructureWith`: the static reference walk with its head step as a parameter.
- theorem `openStructure_eq_with`: the evaluator's walk is that walk over its own head step.
- theorem `openStructure_eq_noting`: the evaluator's walk is that walk over the noting head step: the placement is not observable.
- theorem `openStructure_head_refused`: a repeated head refused the walk before any member was read.
- def `agrees`: the evaluator's walk and the walk over each head step give one rendered outcome.
- def `formerRunResult`: the public run behind the admission before the duplicate name rule.
- 7 guards (lines 293, 294, 310, 318, 319, 326, 327): the walk itself refused a repeated head, in both orders and before a member step.
- 9 guards (lines 426, 427, 428, 429, 430, 432, 433, 434, 436): behind the former admission the walk refused, or returned 3 for a nearer declaration.
- 2 axiom pins, of `openStructure_eq_noting`, `openStructure_head_refused`: the axioms each proof used.

Twelve guards are restated over the evaluator's own walk, with a unique head where the verdict was the claim (lines 332 and 435). That walk, rendered, is named `walk` now; the former `walk` rendered a walk over a given head step and goes with it.

**`ParentPropertyLookupGuards.lean`** (209 lines at `ae8b1ee8`). The guards of the removed verdicts (the selections they stood beside stay).

- def `refuses`: a verdict names a given repeated name.
- 1 guard (line 158): the lexical lookup refused a name its nearest declaring level repeats.
- 4 guards (lines 190, 191, 192, 201): `parentPropertyDuplicate?` and `declaresMoreThanOnce` name exactly the repeated names.
- 4 guards (lines 204, 205, 206, 207): `openTargetHeadDuplicate?` judges a target by its name head from the call stack's head.

The guard at line 196 keeps its selection and loses its verdict half. Line 199 repeated line 68, which stays.

**`MemberAdmissionSites.lean`** (1,068 lines at `ae8b1ee8`). The dot, `open`, alias and plan bodies at `a21e4336` with the former access gate, which were proved equal to the bodies of `DotMemberDuplicateRefusal` and `OpenStepDuplicateRefusal` (the evidence theorems over the live bodies and the copies of the `open` lookup, which still compile, stay).

- def `legacySelectDotEdge`: the dot decision with the former access gate.
- theorem `selectDotEdge_eq_legacy`: the dot decision before the duplicate refusal is the one with the former gate, its member carrying the former evidence.
- theorem `historicalSelectDotEdge_member_evidence`: a member that decision selected carries the former evidence of its admission.
- def `legacyOpenNavigateWith`: the member walk of an `open` target's path with the former gate and report.
- theorem `openNavigateWith_eq_legacy`: the walk before the duplicate refusal is that walk, for every structure answer.
- def `legacyResolveAlgForOpen`: the resolution of an `open` target with the former gate and report.
- theorem `resolveAlgForOpen_eq_legacy`: the resolution before the duplicate refusal is that resolution.
- def `legacyAliasStepNavigateWith`: the member walk of a static alias path with the former gate and recording step.
- theorem `aliasStepNavigateWith_eq_legacy`: the alias walk before the duplicate refusal is that walk.
- def `legacyClassifyPlanRouteWith`: the plan-route classification with the former dot decision and recording step.
- theorem `classifyPlanRouteWith_eq_legacy`: the plan route before the duplicate refusal is that classification.
- def `legacyProjectNeedStructuralMember`: the structural projection of a dot path with the former gate, recording step and lookup.
- def `legacyResolveDotReceiver?`: the receiver probe with the former gate, recording step and lookup.
- def `legacyEvalDotCallCounted`: the dot evaluation with the former decision and recording step.
- theorem `projectNeedStructuralMember_eq_legacy`: the projection before the duplicate refusal is that projection, for every evaluator answer.
- theorem `resolveDotReceiver_eq_legacy`: the receiver probe before the duplicate refusal is that probe.
- theorem `evalDotCallCounted_eq_legacy`: the dot evaluation before the duplicate refusal is that evaluation.
- theorem `step_eq_legacy`: one step of the three bodies before the duplicate refusal is the former bodies'.
- theorem `fuel_eq_legacy`: at every fuel, each of the three bodies before the duplicate refusal is the former body over the children one fuel lower.

**`BodyAdmission.lean`** (390 lines at `ae8b1ee8`). The two readers that wrote the admission checks inline (HEAD of ledger E-27), and the duplicate arm's precedence (the live reader laws and the row reader copies, which still compile, stay).

- theorem `duplicate_precedes_missing_output`: every reader reported a body's duplicate property before its missing output.
- def `legacyPreparedCore`: the output reader with its admission checks inline.
- def `legacyExplicitItems`: the written-slot reader with its admission checks inline.
- theorem `legacy_admission_then`: each failing inline check skips the continuation.
- theorem `legacyPreparedCore_admitted`: that output reader is the admission followed by the entry.
- theorem `legacyExplicitItems_admitted`: that written-slot reader is the admission followed by the entry.
- theorem `legacyPreparedCore_eq`: the output reader is the former one, for every evaluator answer.
- theorem `legacyExplicitItems_eq`: the written-slot reader is the former one, for every evaluator answer.
- theorem `step_eq_legacy`: one step of each reader's call is the former reader over the same answer.
- theorem `fuel_eq_legacy`: at every fuel, each reader is the former reader over the children one fuel lower.

**`BodyAdmissionGuards.lean`** (147 lines at `ae8b1ee8`). The duplicate fixtures at the readers, and the former readers.

- def `legacyReaders`: the four readers with the former checks.
- def `dupNoOutput`: a body with a duplicate property and no written output.
- def `dupWithOutput`: a body with a duplicate property and written output.
- def `missingOutputFirst`: a control admission that checked the missing output first.
- 2 guards (lines 57, 58): every reader refused a body with a duplicate property.
- 2 guards (lines 70, 71): checking the missing output first changed the error exactly for a body with both defects.
- 2 guards (lines 143, 145): the former readers agree with the live ones on every fixture and every builtin.

**`BodyAdmissionDecision.lean`** (455 lines at `ae8b1ee8`). The admission as it stood at `0add62a5` and the duplicate arm's place among the refusals (the decision's live laws stay, without their duplicate premise).

- def `legacyCheck`: the three ordered refusals written as `EvalM` steps.
- theorem `legacyCheck_eq`: those steps are the lifted decision, for every body.
- theorem `legacyCheck_funext`: the two admissions are one function.
- theorem `legacyCheck_runState`: the two admissions agree at every entry state.
- theorem `legacyCheck_bind_runState`: they agree before any continuation.
- theorem `legacyCheck_bind_decision`: both reach the decision's refusal or the continuation, from the entry state.
- theorem `admissionError?_duplicate`: a body with a duplicate property was refused with it, whatever else it lacks.
- def `conditionalFirst`: the three refusals with the clause-family refusal first.
- theorem `conditionalFirst_eq`: its place before or after the duplicate refusal was not observable.

**`BodyAdmissionDecisionGuards.lean`** (207 lines at `ae8b1ee8`). The duplicate fixtures and the former admission.

- def `dupProps`: two declarations of one name.
- def `dupAlias`: a host-built alias with a duplicate property.
- def `missingOutputFirstDecision`: a control decision that refused the missing output first.
- def `dupParamOwner`: a parameter owner with a duplicate property.
- def `dupCollectOwner`: a collecting owner with a duplicate property.
- 3 guards (lines 58, 59, 60): the decision refused each duplicate fixture.
- 2 guards (lines 78, 79): refusing the missing output first changed the decision of exactly one fixture.
- 1 guard (line 81): the clause-family refusal first decides every fixture alike.
- 3 guards (lines 103, 105, 111): the former admission and the decision give the same run, alone and before a `tick()`.
- 1 guard (line 144): the former readers agree with the live ones on four more bodies.

The guards at lines 118, 157 to 183 and 199 are restated for bodies and owners refused for missing output.

**`WhileRoundProduction.lean`** (1,155 lines at `ae8b1ee8`). The duplicate arm of the body checks (the laws of the other checks stay, without their duplicate premise).

- theorem `check_duplicate`: a body that declares a name twice failed its admission with that name, whatever the state.

**`WhileRoundProductionGuards.lean`** (286 lines at `ae8b1ee8`). The same in a round.

- def `duplicateStep`: a step body that declares `P` twice.
- 2 guards (lines 125, 126): the round failed with that name, before it recorded an activation.

The guard at line 127 is restated with a step that has no output.

**`WholeAlgorithmTransport.lean`** (728 lines at `ae8b1ee8`). The refusal case of a static reference head (the theorem for a found head stays, without its duplicate premise).

- theorem `open_structure_refuses_duplicate_head`: the static reference walk refused a head its declaring level declares twice.

**`PlanRouteBridge.lean`** (1,714 lines at `ae8b1ee8`). The uniqueness a selected member carried.

- theorem `select_member_unique`: a selected member is declared once by its receiver.

**`HeapInsertionBinderExits.lean`** (1,558 lines at `ae8b1ee8`). The transport of the removed verdict.

- theorem `openTargetHeadDuplicate?_shift`: the head's verdict does not read the need environment a heap insertion shifts.

**`scripts/LeanMutationWitnesses.lean`** (395 lines at `ae8b1ee8`). The witnesses of the removed verdicts.

- def `refuses`: a verdict names a given repeated name.
- 1 guard (line 188): `parentPropertyDuplicate?` refused a repeated name and passed a nearer unique one and another name (witness `parent_lookup_duplicate_refused`).
- 1 guard (line 340): the body admission named the duplicate before the missing output (witness `admission_decision_duplicate_before_missing_output`).

The witnesses at lines 263, 274, 284, 343 and 346 keep their public halves and lose the halves that ran without admission. Three mutants of the catalog go with the arms they edited: `parent-lookup-duplicate-selects-first`, `parent-lookup-duplicate-selects-last` and `admission-missing-output-first`.

**Ledger citations** that go with them.

- E-6: the lookup arms the duplicate name rule left in place.
- E-27: the precedence of a duplicate property over a clause-family value error and a missing output, and the equality of the body check with its effectful predecessor.
- E-34: the duplicate arm of the body decision, its message order, and the equality of the lifted decision with the former effectful check.
- E-29: the nearest level's duplicate refusal read from the selected level, the operational head check of an `open` target and its equality with the refusal.
- E-30: the sites before the dot and open refusals, and their equality with the sites before the one member admission.
- E-39: the refusal of a direct member selection, an open step and an alias step on a receiver that declares the name twice, and its equality with the unrefusing sites on every other receiver.
- § Binder and call-reference evidence: the open target route whose operational head check ran first.

#### Instance 3: the cell-less argument form

241 theorems, 125 definitions, 97 guards and 15 axiom pins.

**`KatLang.lean`** (20,235 lines at `ae8b1ee8`). The cell-less argument form and what only it reached.

- field `ResolvedArgumentAlgorithm.algorithm`: the argument's algorithm beside its cell (`need?` becomes the cell itself, `need`).
- field `CallableCallItem.algorithm?`: a call item's algorithm beside its cell (`need?` becomes `need`).
- def `CallableCallItem.named?`: the projected callable or that algorithm.
- constructor `PreparedSequenceBuiltinSuffixArg.algorithm`: a prepared callback control without a cell.
- constructor `NeedInvocationRole.stageCallback`: the role of a cell that held such a callback for direct invocation.
- def `LazyList.directCallback?`: the algorithm such a cell holds.
- def `LazyList.callbackIdentity`: a pipeline step's callback: that algorithm, or the cell's projection.
- request `argumentNeed`: the evaluator request that gave an argument its cell, allocating one for an argument without it; with its body, its record accessor and its public entry. The cell is the argument's field now.
- theorem `EvalRec.argumentNeed_mono`: the monotonicity rule of that accessor.

**`KatLangArityLaws.lean`** (5,469 lines at `ae8b1ee8`). The cell-less callback control.

- theorem `callback_control_binds_only_the_algorithm_channel`: a callback control item without a cell bound the item's algorithm and nothing else (the live statement is `callback_control_transports_need_address`).

**The request `argumentNeed`, the algorithm beside a cell and the direct callback in the other modules.** Each per-request law family had one case for the request; the theorem over all requests has none now.

- theorem `EvalBody.argumentNeed_sound` (`AddressInvariantBodies.lean`, `VerdictProvenanceBodies.lean`, `BornPassBodies.lean`): its body kept the family's contract.
- theorem `argumentNeed_canon` (`CanonicalValuesBodies.lean`): its body kept canonical values.
- theorem `EvalBody.argumentNeed_pres` (`EvaluatorCacheLaws.lean`): its body kept the recorded cells' values.
- theorem `EvalBody.argumentNeed_disciplined` (`EvaluatorDiscipline.lean`): its body kept the cache discipline.
- theorem `EvalBody.argumentNeed_linkDisc` (`EvaluatorMemoLinks.lean`): its body kept the memo link discipline.
- theorem `EvalBody.argumentNeed_pubDisc` (`EvaluatorPublications.lean`): its body kept the publication discipline.
- theorem `EvalBody.argumentNeed_actDisc` (`PlanActiveCells.lean`): its body kept the plan activation discipline.
- theorem `EvalBody.argumentNeed_disc` (`HeapInsertionCalleeRecords.lean`): its body kept the callee record discipline.
- theorem `argumentNeed` (`EvalRecAccessorMonotonicityGuards.lean`): its accessor is monotone in the recursive record.
- theorem `argumentNeed_rule` (`EvalRecAccessorMonotonicityGuards.lean`): the installed monotonicity rule has that statement.
- theorem `argumentNeed_cell` (`FiniteLoopCorrespondence.lean`): an argument with a cell gave that cell and changed nothing.
- def `stepArg` (`FiniteLoopCorrespondenceGuards.lean`, `FiniteLoopPlainRowsGuards.lean`, `FiniteLoopSurfaceGuards.lean`): a loop step as an argument without a cell (the step is supplied in a cell now).
- theorem `SuffixV.of_algorithm` (`AddressInvariantBodies.lean`, `VerdictProvenanceBodies.lean`): a control without a cell held no address.
- theorem `suffixC_algorithm` (`CanonicalValuesTactic.lean`): a control without a cell was canonical.
- theorem `bnd_arg_algorithm` (`BornPassBounds.lean`): an argument's algorithm was bounded with the argument.
- theorem `bnd_item_algorithm` (`BornPassBounds.lean`): a call item's algorithm was bounded with the item.
- theorem `bnd_suffix_algorithm` (`BornPassTriple.lean`): a control without a cell was bounded exactly when its algorithm was.
- theorem `GotS.directCallback` (`BornPassBounds.lean`): the callback a cell held for direct invocation was bounded by the recorded activations.
- theorem `sim_callbackIdentity` (`HeapInsertionConsumerBodies.lean`): a heap insertion shifted a pipeline step's callback identity.
- field `BodyCalls.zero` (`HeapInsertionConsumerBodies.lean`): the zero-argument demand that an item without a cell made.
- field `ConsumerAdmissible.ready` (`HeapInsertionConsumerExits.lean`): the Ready start of a `reduce` whose initial control had no cell.
- def `directAlg` (`HeapInsertionConsumerBodiesGuards.lean`): a callback held for direct invocation.
- def `callbackHeap` (`HeapInsertionConsumerBodiesGuards.lean`): a heap whose last cell held it.
- def `anyAlg` (`HeapInsertionPendingCandidatesGuards.lean`): the algorithm beside a cell, which no reader of the cell used.
- def `emptyAlg` (`RecursiveMapWholeRead.lean`): the algorithm beside a cell, which no reader of the cell used.

**`StageControlCheck.lean`** (498 lines at `ae8b1ee8`). The consumer and the step before the stage control check (the check's own laws and the live refusal at construction stay).

- def `uncheckedStageCallback`: the adapter of the four stage constructors before the check.
- def `uncheckedApplyBuiltinCountedSequence`: the collection consumer before the check (frozen from `aa0d9b85`).
- def `uncheckedEvalStep`: the evaluator step over that consumer.
- theorem `stageCallback_unchecked`: on controls the check passes, that adapter is the current one.
- def `CheckedCallbacks`: an oracle whose every `map` or `filter` binding answer passes the check.
- theorem `uncheckedEvalStep_other`: that step answers every request but the collection request as the current one.
- theorem `uncheckedApply_eq_current`: that consumer is the current one on every binding answer whose controls pass the check.
- theorem `uncheckedEvalStep_eq_current`: that step is the current one over an oracle whose every answer passes the check.
- theorem `Witness.unchecked_empty`: that consumer returned `[]` over an empty collection without a control.
- theorem `Witness.consumers_differ`: the two consumers differ on that answer.
- theorem `Witness.steps_differ`: the two steps differ over the oracle that gives it.
- theorem `Witness.adapters_differ`: the former adapter transferred a supplied cell under metadata that declares no callback, and the current one refuses it (the live half is `Witness.adapter_refuses`).

`isCallbackControl` and `callbackCell_one` stay, over a supplied cell only.

**`StageControlCheckGuards.lean`** (442 lines at `ae8b1ee8`). The guards of the frozen consumer and of a callback without a cell.

- def `anyAlg`: the algorithm beside a cell, never read.
- def `handBuilt`: a callback argument without a cell.
- def `builtCounted`: the consumer returned a stage.
- def `emptyList`: the consumer returned `[]`.
- def `production`: the live consumer as production runs it, beside the frozen one.
- def `frozen`: the frozen consumer over production's other answers.
- def `frozenPassed`: where the frozen consumer did not refuse: an empty ordinary collection, or one supplied cell.
- def `emptyOrdinary`: a binding answer over an empty ordinary collection.
- def `current`: the live consumer over a given oracle, beside the frozen one.
- 2 guards (lines 240, 249): the frozen consumer returned `[]` for an empty collection under each malformed binder shape and refused every other input as the current one does.
- 2 guards (lines 344, 358): the same for malformed prepared controls.
- 1 guard (line 417): a callback alias without a cell was read in the empty context.
- 2 axiom pins, of `uncheckedApply_eq_current`, `steps_differ`: the axioms each proof used.

The stage guards that built a callback without a cell are rebuilt over a supplied one (`stage`, formerly `suppliedStage`).

**`HandBuiltCallbackStages.lean`** (module removed, 492 lines at `ae8b1ee8`). The collection consumer, step, fuel evaluator and replay before 2026-12-05, which ran a callback without a cell eagerly, and their agreement with the current ones where every callback is supplied in a cell.

- def `historicalApplyBuiltinCountedSequence`: the collection consumer before 2026-12-05.
- def `historicalEvalStep`: the evaluator step over that consumer.
- def `historicalEvalFuel`: the fuel evaluator over that step.
- def `historicalOpenBreakAt`: the breakpoint replay over that step.
- theorem `historicalEvalStep_other`: every request but the collection request is answered by the same body.
- def `CellCallback`: a binding answer whose `map` or `filter` controls are one supplied cell, or over an empty ordinary collection.
- def `CellCallbacks`: an oracle whose every binding answer qualifies.
- theorem `historicalApply_eq_current`: that consumer is the one before the stage control check on every such answer.
- theorem `historicalEvalStep_eq_current`: that step is the one before the check over an oracle that gives such answers.
- theorem `historicalApply_eq_checked`: that consumer is the current one on every such answer that passes the check.
- theorem `historicalEvalStep_eq_checked`: that step is the current one over an oracle that gives such answers.
- theorem `checkWitness_cellCallback`: the check's witness answer (an empty collection, no control) is such an answer.
- theorem `checkWitness_consumers_differ`: that consumer returned `[]` on it, where the current one refuses.
- theorem `callbackCell_needAlgorithm`: a supplied cell is the stage's callback cell (the live statement is `StageControlCheck.callbackCell_one`).
- theorem `callbackCell_algorithm`: a callback without a cell was given one fresh cell that held its written block.
- def `historicalAccessor`: the prepared callback accessor of `ba7a8ffd`.
- theorem `historicalAccessor_on_original_heap`: the later accessor extended it on every heap of that revision.
- theorem `directCallback_read`: the adapter's direct control delivered its own algorithm at every later step.
- def `Witness.identity`: the hand-built callback `x => x`.
- def `Witness.mapMetadata`: `map`'s own metadata.
- def `Witness.bound`: one known position and a callback without a cell.
- def `Witness.oracle`: an oracle that answers the binding request with `bound` and fails every other request with `e`.
- theorem `Witness.historical_fails`: the former consumer read that callback at construction and failed with its error.
- theorem `Witness.current_builds`: the current consumer built the stage.
- theorem `Witness.consumers_differ`: the two consumers differ on that answer.
- theorem `Witness.not_cellCallback`: that answer is not a supplied cell.
- theorem `Witness.steps_differ`: the two steps differ over the oracle that gives it.

`mapMetadata_callback` and `filterMetadata_callback` are in `SuppliedCallbackCells.lean` now.

**`HandBuiltCallbackStagesGuards.lean`** (275 lines at `ae8b1ee8`). The guards of the former evaluator and of the allocation the removed form made (the lazy stage guards are rebuilt over a supplied callback cell).

- def `anyAlg`: the algorithm beside a cell, never read.
- def `handBuilt`: a callback argument without a cell.
- def `routes`: one stage built without a cell and with a supplied one.
- def `pendingSource`: a pending source and its state, for the comparison of the two routes.
- def `historical`: the former evaluator at one request.
- def `historicalStage`: a stage built by the former evaluator without a cell.
- 1 guard (line 224): the stage without a cell equals the stage with a supplied one after its one extra allocation.
- 2 guards (lines 251, 260): the former evaluator failed at construction without a cell and agreed with the current one with a supplied cell.
- 2 axiom pins, of `historicalApply_eq_current`, `steps_differ`: the axioms each proof used.

The guards at lines 166, 195 and 233 are restated over a supplied cell: an alias read in its own context, the two cells of an empty stage, and the cell that holds the callback's written block.

**`SuppliedCallbackCells.lean`** (1,541 lines at `ae8b1ee8`). The cell-less argument case of the binder, and the agreement of the former evaluators with the current ones on runs that supply every callback in a cell.

- theorem `controlFrom_algorithm`: a cell-less callback control is prepared only for an argument without a cell.
- theorem `PreparedFrom.algorithm`: the same, position by position.
- theorem `bind_algorithm_cellless`: the binder answers a cell-less control only for an argument without a cell.
- theorem `bind_no_algorithm`: arguments that all have cells give no cell-less control.
- theorem `cellCallback_of_controlsFrom`: supplied callback cells keep the former consumer off its eager path.
- theorem `bind_cellCallback`: the binder's answers to such requests do the same.
- theorem `binderControls_historicalEvalStep`: the former step answers the binding request with the binder.
- theorem `binderControls_historicalEvalFuel`: the former fuel evaluator answers it with the binder at every fuel.
- theorem `historicalOpenBreakAt_succ_runState`: one level of the former replay.
- theorem `binderControls_historicalOpenBreakAt`: the former replay answers it with the binder at every fuel.
- theorem `historicalApply_eq_current_of_binder`: the two consumers agree on requests that supply every callback in a cell.
- theorem `historicalEvalStep_eq_on`: the two steps agree on such requests.
- def `historicalApply_sequential`: the former consumer asks for its answers sequentially.
- def `historicalEvalStep_sequential`: the former step is sequential.
- theorem `historicalEvalStep_monotone`: the historical step is monotone in its oracle, as `evalStep_monotone` states the current one.
- theorem `historicalOpenBreakAt_approx`: the former replay approximates the former fuel evaluator at the same fuel.
- theorem `historicalOpenBreakAt_eq_of_completes`: a former replay that completes gives the former fuel evaluator's answer.
- theorem `replay_eq_of`: the two replays are equal for a breakpoint that fires at every request outside the domain.
- theorem `handBuiltStop_fires`: that domain's breakpoint fires at each such request.
- theorem `replay_eq`: the two replays with that breakpoint are equal.
- theorem `fuel_agree_of`: where that replay completes, the two fuel evaluators give its answer.
- theorem `fuel_agree`: the same for the domain's own breakpoint.
- theorem `fuel_agree_from`: and at every larger fuel.
- theorem `fuel_agree_of_avoiding`: a derivation that avoids such requests gives both evaluators' answer at its height.
- theorem `openNameRun_agree`: the two runs of a root agree where its replay does not stop.
- theorem `publicRun_agree`: the two observed public runs agree where the replay does not stop.
- theorem `restrict_counted_map`: restricting the oracle to the domain changed no dispatch over arguments that all have cells (every argument has one now).
- theorem `sourceFuel_agree`: the two fuel evaluators agree on every source request, at every fuel and from every entry state.
- theorem `sourceRoot_agree`: the two runs of every root agree at every fuel.
- theorem `publicRun_fuel_agree`: the two public runs of every program agree at every fuel.
- theorem `source_replay_agree`: the two replays agree on every source request for any shared breakpoint.
- theorem `publicRun_replay_agree`: the two public replays agree for any shared breakpoint.
- theorem `source_dispatch_entry`: every builtin dispatch a source request reaches supplies a cell for every control argument (now the argument's type).
- theorem `publicRun_agree_of_root`: the two observed public runs of every accepted program agree.
- theorem `source_production_iff`: current production completes exactly where the former fuel evaluator completes at some fuel, with its answer.
- theorem `source_production_eventually`: the former evaluator gives that answer at every large enough fuel.
- theorem `source_production_incomplete`: where production does not complete, no fuel of the former evaluator does.
- theorem `runResultM_iff_historical`: the public run completes exactly where the former fuel public run does, with its answer.
- theorem `runResultM_incomplete_iff_historical`: and is incomplete exactly where that run is incomplete at every fuel.
- theorem `Forged.witness_not_binderControls`: the forged oracle of `HandBuiltCallbackStages.Witness` is no binder's answer.
- theorem `Forged.handBuilt_outside`: a control argument without a cell leaves the source domain.
- theorem `Forged.handBuilt_dispatch_outside`: so does the dispatch that carries it.
- theorem `Forged.bind_handBuilt`: the binder carried it as a cell-less control.
- theorem `Forged.not_cellCallback`: the forged two-callback answer takes the former consumer's eager path.
- theorem `Forged.historical_fails`: the former consumer failed on it with the callback's error.
- theorem `Forged.consumers_differ`: the two consumers differ on it.
- def `EmptyPending.callbackCellOf`: the cell a callback without one was given.
- theorem `EmptyPending.callbackCell_unused`: that cell was the callback's written block.
- theorem `EmptyPending.map_handBuilt`: `map` over an empty pending list allocated that one cell.
- theorem `EmptyPending.filter_handBuilt`: `filter` over an empty pending list allocated that cell and its source cell.
- theorem `EmptyPending.historical_map_supplied`: the former consumer gives `map_supplied`'s outcome with a supplied cell.
- theorem `EmptyPending.historical_filter_supplied`: and `filter_supplied`'s.
- theorem `EmptyPending.historical_handBuilt`: the former consumer returned `[]` without a cell.
- 6 axiom pins, of `replay_eq`, `fuel_agree_from`, `sourceFuel_agree`, `publicRun_fuel_agree`, `publicRun_replay_agree`, `runResultM_iff_historical`: the axioms each proof used.

`suppliedCallback`, `suppliedCallback_own`, `callbackSupplyDomain`, `source_mapFilter_entry` and `Forged.twoCallbacks_outside` stay without their cell half, which the argument's type now states.

**`SuppliedCallbackCellsGuards.lean`** (349 lines at `ae8b1ee8`). The guards of the cell-less form and of the former evaluator.

- def `anyAlg`: the algorithm beside a cell, never read.
- def `handBuilt`: a callback argument without a cell.
- def `isEmptyList`: the outcome is the empty list.
- def `agrees`: the replay stays in the domain and the former and the current public run give one outcome and final state.
- theorem `agrees_iff`: that holds on exactly the programs the observation accepts.
- def `separates`: the replay stops, the former evaluator divides by zero and the current one builds a stage.
- 1 guard (line 134): the binder carried a cell-less callback control.
- 1 guard (line 190): the former consumer allocated the source cell of an empty pending `filter` only with a supplied cell.
- 1 guard (line 314): a cell-less callback separated the two evaluators.
- 5 axiom pins, of `historicalEvalStep_eq_on`, `publicRun_agree`, `consumers_differ`, `filter_handBuilt`, `agrees_iff`: the axioms each proof used.

The live half of `agrees` and `agrees_iff` is `staysInDomain` and `staysInDomain_iff`. The guards at lines 177, 206, 283 and 322 keep their live halves and lose the cell-less rows and the former evaluator.

**`BoundCollectionAlternatives.lean`** (module removed, 1,068 lines at `ae8b1ee8`). The product record before the sum type `BoundSequenceBuiltinArguments`, with its producer, consumer, step, fuel evaluator and replay, proved to be the translation of the former step of `HandBuiltCallbackStages`.

- structure `ProductBoundSequenceBuiltinArguments`: the former record: prepared input, prepared controls and at most one of three whole-collection fields.
- def `ProductBoundSequenceBuiltinArguments.iterationItems`: the counted items that record iterates.
- def `ProductBindOracle`: the former oracle's answer to the binding request: the former record.
- def `productBindSequenceBuiltinArguments`: the former binder, which built that record.
- def `productApplyBuiltinCountedSequence`: the former consumer of that record.
- def `ofProduct`: the precedence in which the former consumer read a record.
- def `toProduct`: the record the former binder built for each alternative.
- theorem `ofProduct_toProduct`: the precedence reads back every alternative.
- theorem `toProduct_injective`: two alternatives with one record are one alternative.
- theorem `toProduct_iterationItems`: the counted items of a built record are those of its prepared input.
- def `WellFormed`: a record with one alternative set and the others at their defaults.
- theorem `wellFormed_iff`: the well-formed former records are exactly the records `toProduct` builds.
- theorem `wellFormed_toProduct`: every record the former binder built is well-formed.
- theorem `toProduct_ofProduct`: on the well-formed records the translations are inverse.
- def `contradictoryRecord`: a record with all three whole-collection fields set beside a prepared item.
- theorem `contradictory_not_wellFormed`: that record is not well-formed.
- theorem `contradictory_ofProduct`: the former consumer read it as its argument view, and so does the precedence.
- theorem `contradictory_roundTrip`: the translation forgets what only a contradictory record carries.
- theorem `map_pure'`: mapping a pure value maps the value.
- theorem `map_incomplete`: mapping the incomplete outcome changes nothing.
- theorem `map_map'`: two maps are one.
- theorem `id_map'`: mapping the identity changes nothing.
- theorem `map_normalizeIncomplete`: mapping commutes with the normalization of an incomplete outcome.
- theorem `map_runState_ok`: a computation that completes maps to the image of its answer.
- theorem `ofProduct_map_toProduct`: the precedence undoes the former producer's records inside a computation.
- theorem `product_prepareControls_eq`: the frozen control helper is the current one.
- theorem `ordinary_eq`: the ordinary alternative: the former record of the prepared input and controls.
- macro `rest_tac`: the tactic that closes the arms of both consumers that are equal as written.
- theorem `productBind_eq`: the producer, for every oracle: the frozen producer is `toProduct` of the current one.
- theorem `productBind_ofProduct`: the precedence of the frozen producer's answer is the current producer's answer, for every oracle.
- theorem `productBind_wellFormed`: every record the frozen producer completes with, over every oracle and from every state, is well-formed.
- def `translateBind`: the oracle translation: a current oracle answers the former binding request with the former record of its own answer.
- theorem `productApply_eq`: the former consumer over any record is the consumer of `HandBuiltCallbackStages` over its precedence.
- theorem `productApply_translate`: on a translated binding answer, likewise.
- theorem `productApply_translate_current`: on a translated answer it is the consumer before the stage control check where every callback is supplied.
- theorem `productApply_translate_checked`: and the current consumer where the controls also pass the check.
- structure `ProductOracle`: a former oracle: the binding request answered with the former record (`bind`), every other request as now (`other`, whose binding entry no former body reads).
- def `ProductOracle.erased`: the current oracle a former oracle presents to an unchanged body.
- def `productStep`: one former step: the former binder, the former consumer and every other body as it stands.
- def `translate`: the former oracle of a current one.
- theorem `translate_erased`: translating and erasing an oracle changes nothing.
- theorem `productStep_eq`: the former step is the translation of the step of `HandBuiltCallbackStages`, for every former oracle.
- theorem `productStep_translate`: the former step commutes with translation, for every current oracle.
- theorem `productStep_eq_current`: and of the step before the stage control check where every callback is supplied.
- theorem `productStep_eq_checked`: the current step, over every former oracle whose binding answers take no eager fallback of the frozen consumer and pass the stage control check (`StageControlCheck.CheckedCallbacks`).
- theorem `productStep_translate_differs`: without that domain the current step is not the former one: a `map` callback without a cell (`HandBuiltCallbackStages.Witness`) separates them.
- def `ProductOracle.WellFormed`: a former oracle is well-formed when every record it completes a binding request with is well-formed.
- theorem `ProductOracle.wellFormed_iff`: the well-formed former oracles are exactly those whose binding answers are the former records of their precedence.
- theorem `translate_erased_iff`: recovering the entire oracle record also requires agreement at the binding entry of `other`, which the former evaluator never consults.
- theorem `translate_wellFormed`: a translated oracle is well-formed.
- def `contradictoryOracle`: a contradictory former oracle: the binding request answered with `contradictoryRecord`, every other request failing with `e`.
- theorem `contradictoryOracle_not_wellFormed`: the oracle that answers with the contradictory record is not well-formed.
- theorem `contradictoryOracle_bind`: its binding answers are not the former records of their precedence.
- theorem `contradictoryOracle_cellCallbacks`: its precedence answers every binding request with an argument view, which takes no eager fallback.
- theorem `contradictoryOracle_checkedCallbacks`: and carries no control the stage control check could refuse.
- theorem `contradictoryOracle_step`: its former step is still the translation of the current step over its precedence.
- def `productFuel`: the former fuel evaluator: the former step iterated, every answer normalized as `evalFuel` normalizes it.
- theorem `productFuel_eq`: at every fuel the former evaluator is the translation of the sum type's (`HandBuiltCallbackStages.historicalEvalFuel`).
- theorem `productFuel_other`: every request but the binding one is answered as by the sum type's evaluator; the binding request with the former record.
- theorem `productFuel_bind`: the former fuel evaluator answers the binding request with the former record.
- def `productBreakAt`: the former breakpoint replay (`BreakpointReplay.openBreakAt`): a request `stop` matches on entry is the incomplete outcome.
- theorem `productBreakAt_eq`: for every predicate and fuel the former breakpoint replay is the translation of the sum type's replay (`HandBuiltCallbackStages.historicalOpenBreakAt`).
- def `ProductBoundV`: the former address contract (`AddressInvariant.BoundV`).
- theorem `ProductBoundV.mono`: the former address contract holds in every larger heap.
- theorem `ProductBoundV.mk'`: the former constructor lemma (`BoundV.mk'`).
- theorem `ProductBoundV.iteration`: the former iteration lemma (`BoundV.iteration`).
- theorem `productBoundV_toProduct`: on built records the former address contract is the current one.
- theorem `productBoundV_ofProduct`: on every former record the former address contract gives the current one of its precedence.
- theorem `productBoundV_iff_of_wellFormed`: on the well-formed records the two contracts agree.
- def `oneCell`: the one-cell heap of the counterexamples.
- theorem `contradictory_boundV`: outside them the converse fails: the argument view of `contradictoryRecord` is inside the heap, its retained slice (which the former consumer never read) is not.
- def `ProductCanon`: the former canonicality (`CanonicalValues.instCanonicalBound`).
- theorem `productCanon_iterationItems`: the former canonicality of the derived view (`canon_iterationItems`).
- theorem `productCanon_toProduct`: on the records the former producer builds, the former canonicality is the current one.
- theorem `productCanon_ofProduct`: on every former record the former canonicality gives the current one of its precedence.
- theorem `productCanon_iff_of_wellFormed`: on the well-formed records the two agree.
- theorem `contradictory_canon`: outside them the converse fails: `contradictoryRecord` prepares a one-item sequence, which is not canonical and which its precedence (an argument view) never reads.
- def `productShiftBound`: the former heap shift (`HeapInsertion.shiftBound` at `b0bf7b1d`).
- theorem `productShiftBound_iterationItems`: the former shift of the derived view (`shiftBound_iterationItems`).
- theorem `shiftBound_ofProduct`: the sum type's shift as it stood until 2026-12-03 (`HeapInsertion.historicalShiftBound`, frozen verbatim) is the former one on every former record, read in the precedence.
- theorem `toProduct_shiftBound`: on built records the former shift is the historical one of `HeapInsertion`.

Five general laws of `map` and of an error are in `EvalMapLaws.lean` now: `map_bind'`, `error_bind'`, `map_error'`, `map_bind_left`, `map_runState_ok_inv`.

**`BoundCollectionAlternativesContracts.lean`** (module removed, 311 lines at `ae8b1ee8`). The consumer contracts and whole-step laws of that former record.

- theorem `productApply_bind_then_resume`: the first request returns a former record.
- theorem `apply_bind_then_resume`: the former sum type consumer resumes the same continuation with that record.
- def `productApply_resume_sequential`: the rest of the ordered requests form an ordinary evaluator dialogue for every former answer.
- theorem `productBoundV_it_mono`: the address bound of the iterated items holds in every larger heap.
- theorem `productApply_sound`: the former consumer keeps the address contract.
- theorem `productApply_canon`: it keeps canonical values.
- theorem `productApply_pres`: it keeps the recorded cells' values.
- theorem `productApply_disciplined`: it keeps the cache discipline.
- theorem `productApply_linkDisc`: it keeps the memo link discipline.
- theorem `productApply_actDisc`: it keeps the plan activation discipline.
- theorem `productApply_pubDisc`: it keeps the publication discipline.
- def `ProductRecSound`: the address contract of a former oracle.
- theorem `productRecSound_translate`: a translated oracle keeps the former contract exactly when the current oracle keeps the current one.
- theorem `historicalStep_sound`: the step of `HandBuiltCallbackStages` keeps the address contract over every such oracle.
- theorem `productStep_sound`: the whole-step address law over every former oracle: the former step keeps the former contract.
- def `ProductRecCanon`: the former whole-step canonicality of a former oracle: every request keeps its call canonicality over the erased oracle, and every binding answer keeps the former canonicality (`ProductCanon`).
- theorem `productRecCanon_translate`: a translated oracle keeps the former canonicality exactly when the current one keeps the current one.
- theorem `historicalStep_canon`: the sum type's step as it stood until 2026-12-05 keeps call canonicality over the erased oracle of every former oracle that keeps the former canonicality (`productApply_canon` for its frozen consumer, `evalStep_canon` for every other body).
- theorem `productStep_canon`: the whole-step canonicality law over every former oracle.
- theorem `count_application_value_former`: the value of a `count` application, over the former record.
- theorem `count_one_count_value_former`: the value of a `count` of one collection, over the former record.

**`BoundCollectionAlternativesGuards.lean`** (module removed, 242 lines at `ae8b1ee8`). The former/current comparison over 28 programs and the records no binder builds.

- def `runNow`: the public run over the current fuel evaluator.
- def `runFormer`: the public run over the former fuel evaluator.
- def `agrees`: the two runs complete alike and equal production.
- def `invalidPendingTake`: `take` with an invalid count over a pending list.
- def `witnessOracle`: a former oracle whose binding answer is `r`, whose argument-view reader answers with the view's plan as an atom, and whose every other request fails with `badArity`.
- def `countCall`: a `count` request.
- def `formerCountRun`: the frozen consumer over `r`, and the current consumer over its precedence.
- def `currentCountRun`: the current consumer over the record's precedence.
- def `formerCount`: their printed outcomes.
- def `currentCount`: its printed outcome.
- def `sliceAndItem`: a retained slice beside a prepared item.
- def `pendingAndItem`: a pending list beside a prepared item.
- 28 guards (lines 80, 82, 85, 88, 91, 93, 95, 97, 99, 101, 112, 114, 117, 120, 134, 136, 138, 141, 149, 151, 154, 156, 160, 162, 166, 172, 175, 178): the former and the current fuel evaluator agree on each program, in outcome and final state.
- 8 guards (lines 184, 186, 187, 189, 192, 193, 239, 240): the two translations are inverse on built records and lose only what a contradictory record carries.
- 6 guards (lines 228, 229, 231, 232, 234, 237): the former consumer read a contradictory record in its precedence.

The value or the error of every one of these programs, and the fixtures, are in `CollectionConsumerGuards.lean` now, which also checks that the bounded run completes with production's outcome.

**`IterationItemsErasure.lean`** (module removed, 959 lines at `ae8b1ee8`). The record before that product record, which also stored the iterated items, with its producer, consumer, step, fuel evaluator and replay, proved to be the translation of the product layer.

- structure `LegacyBoundSequenceBuiltinArguments`: the record with the stored iteration items.
- def `LegacyBindOracle`: the former oracle's answer to the binding request: the former record.
- def `legacyBindSequenceBuiltinArguments`: the binder that built it.
- def `legacyApplyBuiltinCountedSequence`: its consumer.
- def `LegacyBoundSequenceBuiltinArguments.erase`: erasure forgets the stored list.
- def `LegacyBoundSequenceBuiltinArguments.Consistent`: the stored list is the counted view of the prepared items.
- def `withIteration`: the record with the derived list restored.
- theorem `erase_withIteration`: derivation is a right inverse of erasure.
- theorem `withIteration_consistent`: a derived record is consistent.
- theorem `erase_iterationItems`: the product accessor of an erased record is the counted view of its prepared items.
- theorem `consistent_iff_derived`: the consistent former records are exactly the derived ones.
- theorem `iterationItems_agree_iff_consistent`: the product accessor reads the former field exactly on the consistent domain.
- theorem `erase_injective_on_consistent`: erasure is injective on the consistent records.
- def `syntheticRecord`: a synthetic former record that no producer alternative builds: a stored list beside no prepared items.
- theorem `synthetic_inconsistent`: the synthetic record is not consistent.
- theorem `synthetic_erase`: it erases to the erasure of a consistent record (with an empty list), so erasure forgets the information only an inconsistent record carries.
- theorem `map_pure'`: mapping a pure value maps the value.
- theorem `map_incomplete`: mapping the incomplete outcome changes nothing.
- theorem `map_map'`: two maps are one.
- theorem `id_map'`: mapping the identity changes nothing.
- theorem `map_normalizeIncomplete`: mapping commutes with the normalization of an incomplete outcome.
- theorem `map_runState_ok`: a computation that completes maps to the image of its answer.
- theorem `erase_map_withIteration`: erasure undoes derivation inside a computation.
- theorem `legacy_prepareControls_eq`: the frozen control helper is the product one.
- theorem `ordinary_eq`: the ordinary alternative: the stored list is the counted view of the collected positions, which the preparation keeps as its items.
- macro `rest_tac`: the tactic that closes the arms of both consumers that are equal as written.
- theorem `legacyBind_eq`: the producer invariant, for every oracle: the frozen producer is the derivation of the product one.
- theorem `legacyBind_erase`: erasing the frozen producer's answer gives the product producer's answer, for every oracle.
- theorem `legacyBind_consistent`: every record the frozen producer completes with, over every oracle and from every state, is consistent.
- def `translateBind`: the oracle translation: a product binding answer is answered to the former binding request with its derived view.
- theorem `legacyApply_eq`: the former consumer under the translation is the product consumer, for every oracle.
- structure `LegacyOracle`: a former oracle: the binding request answered with the former record (`bind`), every other request as now (`other`, whose binding entry no former body reads).
- def `LegacyOracle.erased`: the product oracle a former oracle presents to an unchanged body: its binding answers erased.
- def `legacyStep`: one former step: the frozen producer answers the binding request, the frozen consumer the collection request, and every other body runs as the product step runs it over the erased oracle.
- def `translate`: the translation of a product oracle.
- theorem `translate_erased`: translating and erasing an oracle changes nothing.
- theorem `legacyStep_translate`: the former step commutes with translation, for every product oracle.
- def `LegacyOracle.Consistent`: a former oracle is consistent when every record it completes a binding request with is consistent.
- theorem `LegacyOracle.consistent_iff`: the consistent former oracles are exactly those whose binding answers are derived from their erasure.
- theorem `translate_consistent`: a translated oracle is consistent.
- theorem `legacyStep_congr`: a former step reads the effective oracle for recursive calls and the full former binding reply.
- theorem `legacyStep_of_consistent`: the domain for an arbitrary former oracle: on a consistent one, the former step is the translation of the product step over the erased oracle, and so is consistent again.
- def `syntheticOracle`: an inconsistent former oracle: the binding request answered with the synthetic record, every other request failing with `e`.
- theorem `syntheticOracle_inconsistent`: the oracle that answers with the synthetic record is not consistent.
- theorem `syntheticOracle_differs`: on it the two consumers differ: one asks for the predicate, the other returns `[]`.
- theorem `syntheticOracle_step`: unrestricted step correspondence fails on this inconsistent oracle.
- def `legacyFuel`: the former fuel evaluator: the former step iterated, every answer normalized as `evalFuel` normalizes it.
- theorem `legacyFuel_eq`: at every fuel the former evaluator is the translation of the product one.
- theorem `legacyFuel_other`: every request but the binding one is answered as by the sum type's evaluator as it stood until 2026-12-05 (through the product layer, `productFuel_other`); the binding request with the derived view of its answer's product record.
- theorem `legacyFuel_bind`: the former fuel evaluator answers the binding request with the former record.
- def `legacyBreakAt`: the former breakpoint replay (`BreakpointReplay.openBreakAt`): a request `stop` matches on entry is the incomplete outcome.
- theorem `legacyBreakAt_eq`: for every predicate and fuel the former breakpoint replay is the translation of the product replay.
- def `LegacyBoundV`: the former address contract (`AddressInvariant.BoundV`).
- theorem `legacyBoundV_iff`: the former address contract is the product one and the stored items' bound.
- theorem `legacyBoundV_withIteration`: on a derived record it is the product one.
- theorem `legacyBoundV_mk`: the former constructor lemma (`BoundV.mk'`), for an arbitrary stored list.
- def `LegacyCanon`: the former canonicality (`CanonicalValues.instCanonicalBound`).
- theorem `legacyCanon_iff`: the former canonicality is the product one and the stored items' canonicality.
- theorem `legacyCanon_withIteration`: on a derived record it is the product one.
- def `legacyShiftBound`: the former heap shift (`HeapInsertion.shiftBound` at `8b08b2ca`).
- theorem `erase_legacyShiftBound`: the shift commutes with erasure on every former record.
- theorem `legacyShiftBound_withIteration`: on the derived records the former shift is the derivation of the product one.
- theorem `legacyStep_translate_current`: the former step over the translation of a current oracle is the translation of the sum type's step.
- theorem `legacyFuel_current`: at every fuel the former evaluator is the translation of the sum type's fuel evaluator through the product layer.
- theorem `legacyBreakAt_current`: for every predicate and fuel the former breakpoint replay is the translation of the sum type's replay.
- theorem `legacyBoundV_current`: on the former record of a current answer the former address contract is the current one.
- theorem `legacyCanon_current`: on the former record of a current answer the former canonicality is the current one.
- theorem `legacyShiftBound_current`: on the former record of a current answer, the former shift is the historical one of `HeapInsertion`.

Three live laws of the collection preparation are in `EvalMapLaws.lean` now: `emptyPolicy_bind`, `prepare_items_bind` and `prepare_items`. Its four general laws `map_bind'`, `error_bind'`, `map_error'` and `map_bind_left` stood in `BoundCollectionAlternatives.lean` too and moved with them.

**`IterationItemsErasureContracts.lean`** (module removed, 175 lines at `ae8b1ee8`). The consumer contracts of that record.

- theorem `legacyApply_bind_then_resume`: the first request returns a former record.
- theorem `apply_bind_then_resume`: on a translated binding reply the product consumer uses the same continuation.
- theorem `apply_bind_then_resume_current`: the sum type's consumer as it stood until 2026-12-05 uses the same continuation on the derived view of its reply's product record.
- def `legacyApply_resume_sequential`: the rest of the ordered requests form an ordinary evaluator dialogue for every former answer.
- theorem `legacyBoundV_mono`: the former address contract holds in every larger heap.
- theorem `legacyApply_sound`: the former consumer keeps the address contract.
- theorem `legacyApply_canon`: it keeps canonical values.
- theorem `legacyApply_pres`: it keeps the recorded cells' values.
- theorem `legacyApply_disciplined`: it keeps the cache discipline.
- theorem `legacyApply_linkDisc`: it keeps the memo link discipline.
- theorem `legacyApply_actDisc`: it keeps the plan activation discipline.
- theorem `legacyApply_pubDisc`: it keeps the publication discipline.

**`IterationItemsErasureGuards.lean`** (module removed, 179 lines at `ae8b1ee8`). The former/current comparison over 23 programs and the inconsistent record.

- def `runNow`: the public run over the current fuel evaluator.
- def `runFormer`: the public run over the former fuel evaluator.
- def `agrees`: the two runs complete alike and equal production.
- def `big`: the predicate `x > 1`.
- def `ordinaryRecord`: a product record with three prepared items.
- def `syntheticCall`: a `filter` request over the synthetic record.
- 23 guards (lines 66, 68, 71, 74, 77, 82, 84, 86, 88, 91, 96, 98, 100, 102, 107, 109, 111, 113, 126, 128, 130, 139, 141): the former and the current fuel evaluator agree on each program, in outcome and final state.
- 6 guards (lines 149, 150, 152, 154, 157, 158): the derived iteration items of an ordinary record, and none beside a whole-collection field.
- 4 guards (lines 163, 164, 170, 174): the synthetic record separates the stored list from the derived one, and the two consumers with it.

The value or the error of every one of these programs, and the fixtures, are in `CollectionConsumerGuards.lean` now.

**`HeapInsertionPendingCandidates.lean`** (825 lines at `ae8b1ee8`). The correspondence of the pending candidates' shift with the two former records.

- theorem `shiftBound_ofProduct_current`: on every former record, the current shift is the former one where no candidate moves.
- theorem `toProduct_shiftBound_current`: the same on the records the former binder built.
- theorem `legacyShiftBound_current_candidates`: the same on the record with the stored iteration items.

**`HeapInsertionPendingStages.lean`** (931 lines at `ae8b1ee8`). The cases of a callback without a cell under a heap insertion.

- theorem `shiftSuspension_handBuilt`: the cell such a callback was given holds no address, so the shift kept it.
- theorem `directCallback_embedCell`: shifting a cell kept the algorithm held for direct invocation.
- theorem `directCallback_inserted`: a shifted address gave the same direct callback, or its absence.
- theorem `stageCallback_handBuilt_appends`: such a callback appended its one cell.
- theorem `mapHandBuilt_step_appends`: `map` over it appended that cell and one position per candidate.
- theorem `filterHandBuilt_step_appends`: `filter` over it appended that cell, the source, an offset and a verdict per candidate.

`stageCallback_inserted`, `callbackCell_inserted`, `oneCallback_or` and `shift_not_oneCallback` stay without their cell-less case.

**`HeapInsertionPendingStagesGuards.lean`** (233 lines at `ae8b1ee8`). The guards of a callback without a cell.

- def `keepAll`: a Boolean predicate for `filter`.
- def `handBuiltArgs`: arguments whose callback has no cell.
- 1 guard (line 183): the binder kept such a callback as a cell-less control.
- 5 guards (lines 189, 191, 192, 194, 197): the stage over it allocated the callback's cell first.
- 1 guard (line 201): the insertion equation held over it.

**`HeapInsertionConsumerExitsGuards.lean`** (345 lines at `ae8b1ee8`). The rows of a callback and of an initial control without a cell.

- def `handArgs`: a collection whose callback had no cell.
- def `reduceHandArgs`: a `reduce` whose initial control had no cell.
- 2 guards (lines 94, 95): such a callback was given the next cell first.
- 2 guards (lines 221, 222): such a `reduce` allocated one Ready start more.

The guards at lines 96 and 223 lose those rows.

**Ledger citations** that go with them.

- E-19: the callback identity of an argument without a cell.
- E-32: the former binding record with a separate iteration view, every equality of its binder, consumer, step, fuel evaluator and breakpoint replay with the current ones, and the checkers over it.
- E-33: the former product record of a collection binding, the eager fallback for a callback without a cell, the consumers before and after it, and their equalities with the current consumer.
- E-38: the accessor of the request `argumentNeed`.
- § E-18.11: the pending stage exits of a callback without a cell, and the shift equalities of the former records under the current table.

#### Instance 4: the view tokens and the Lean-only declaration rules

10 theorems, 26 definitions, 103 guards.

**`KatLang.lean`** (20,235 lines at `ae8b1ee8`). The view tokens, the declaration they were read as, and the two Lean-only rules.

- constructor `PropertyIdentity.sharedView`: a shared declaration with the number of one view of its lists; every reader took it as `shared`.
- constructor `PropertyIdentity.moduleView`: the same for a module declaration; every reader took it as `module`.
- def `PropertyIdentity.callableDeclaration`: the declaration a view token names, and every other identity itself; each reader compares the identity directly now.
- def `Expr.writtenTargetViewUsing`: the written view of a target over a given reading of its identities (`Expr.writtenTargetView` is the one view).
- constructor `DeclarationField.property`: the part for one explicit property identity on two property definitions.
- def `propertyIdentityConflictMessage`: its message.
- def `propertyDifferencesIn`: the scan for it.
- def `PropDef.sharedIdentity?`: the explicit shared identity of a property.
- def `PropDef.writtenSlot`: that identity's number.
- def `memberSlotsDiffer`: two occurrences of one declaration write a member under different property slots.
- def `DeclarationOccurrence.sameScope`: two occurrences stand in one enclosing scope, which that rule read.
- field `DeclarationOccurrence.parent`: the enclosing scope of an occurrence, which only those two rules read.

**`HostScopeIdentity.lean`** (663 lines at `ae8b1ee8`). The statements about view tokens (the laws of shared and module declarations stay or are restated over them).

- theorem `host_ne_sharedView`: a host identity is no shared view token.
- theorem `host_ne_moduleView`: a host identity is no module view token.
- theorem `sharedView_declaration`: a shared view token is its shared declaration.
- theorem `moduleView_declaration`: a module view token is its module declaration.
- theorem `component_token_views`: every view of a shared declaration is one component.
- theorem `module_component_token_views`: every view of a module declaration is one component.
- theorem `preparedAlgorithmIdentity_sharedView`: identification keeps a shared view token.
- theorem `preparedAlgorithmIdentity_moduleView`: identification keeps a module view token.
- theorem `sameDeclaringScope_sharedViews`: two views of one declaration are one declaring scope.
- theorem `aliasCellKey_sharedViews`: two views of one alias declaration have one binding cell key.

`sameDeclaringScope_sharedView_declarations_distinct` and `sameRepeatedCallableIdentity_sharedViews` are restated over shared declarations (`sameDeclaringScope_shared_distinct`, `sameRepeatedCallableIdentity_shared`); `preparedAlgorithmIdentity_legacy` loses its view token premise.

**`NavigationSourceDomainGuards.lean`** (2,385 lines at `ae8b1ee8`). The host-built fixtures that held one declaration under two view tokens, and those that repeated the module fixtures under a module view token.

- def `twoViews`: one module under two view tokens (now `twoHolders`).
- def `viewDescendants`: the member of one module reached through two view tokens (now `descendant`).
- def `sameViewDescendants`: the same through one view token (now `descendant`).
- def `moduleViewRoot`: a view of a module as the identity of a root.
- 6 guards (lines 1513, 1514, 1528, 1530, 1531, 1532): two view tokens of one module are one provider, and so are its members.
- 2 guards (lines 1566, 1568): the targets of one reference-rooted module under two view tokens are one provider.
- 4 guards (lines 1605, 1606, 1615, 1617): a view token on a member or on an intermediate level separates nothing.
- 17 guards (lines 1984, 1989, 1994, 1998, 2015, 2046, 2050, 2055, 2061, 2066, 2069, 2072, 2077, 2166, 2167, 2168, 2174): a module view token answers as the module itself.
- 5 guards (lines 2268, 2269, 2271, 2292, 2293): two view tokens of a shared declaration or of its holder are one.

The guards at lines 1560, 1563, 1565, 1619, 1622, 1666, 1668 and 1671 are restated without view tokens (`innerHolder` and `moduleWalk` replace `innerView` and `viewWalk`; `subModule` goes with its one use).

**`AliasChaseKeyCorrespondenceGuards.lean`** (302 lines at `ae8b1ee8`). The pairs that differ in a view token only.

- def `ownedView`: a declaring level under a given view token.
- 4 guards (lines 76, 77, 78, 79): two views of one declaring level, and the level unmarked, have one chase key under both keys.

**`CallableIdentityProvenance.lean`** (866 lines at `ae8b1ee8`). The key of the callable table.

- def `declKey`: the table key of an identity slot: the declaration a view token names (the table is keyed by the identity itself now).

**`CallableIdentityProvenanceGuards.lean`** (492 lines at `ae8b1ee8`). The same for callable identity.

- def `viewed`: a callable of one declaration under a given view token.
- def `viewParent`: a parent of one declaration under a given view token.
- 3 guards (lines 390, 391, 392): two views of one callable are one callable.
- 1 guard (line 397): two views of one parent are one declaring scope.

The guards at lines 398 and 399 are restated without view tokens.

**`CoreTests/HostScopeIdentity.lean`** (379 lines at `ae8b1ee8`). The identity reading of view tokens.

- def `atView`: the context of one view of the owner.
- 11 guards (lines 312, 313, 314, 315, 316, 321, 323, 324, 329, 330, 333): every key reads two views of one declaration, and the declaration unmarked, as one.
- 1 guard (line 349): another view of the owner is its declaring scope.
- 1 guard (line 367): the same view number on two declarations is no shared list.

The guards at lines 317, 318, 320, 325, 326, 331, 335 to 338, 347, 353, 366, 373 and 374 are restated over plain identities (`owner`, `atOwner` and `flatFamily` replace `ownedView`, `atOtherDeclaration` and `flatViewFamily`; `literalPair` is written out).

**`CoreTests/DeclarationIdentityCoherence.lean`** (404 lines at `ae8b1ee8`). The two Lean-only rules and the view tokens.

- def `propertyConflict`: the violation of a property identity on two definitions.
- def `tokensKeptIds`: two lists under two view tokens that reuse their property identities.
- def `markedCopy`: one list under two view tokens.
- def `viewTokens`: two lists under two view tokens.
- 10 guards (lines 132, 133, 135, 136, 212, 219, 265, 273, 276, 295): one property identity on two definitions was refused, by name, before a different list (the same trees are admitted now, which the rebuilt guards check).
- 6 guards (lines 179, 322, 340, 349, 350, 351): one member under two property slots in one scope, or a slot beside an unmarked member, was a different list (the same trees are admitted now, which the rebuilt guards check).
- 19 guards (lines 163, 164, 165, 167, 168, 172, 173, 175, 223, 224, 225, 247, 248, 250, 253, 254, 255, 256, 314): a view token separated nothing, in the rule, in its order and in the value.

The guards at lines 143, 187 to 193, 230, 243, 269, 320, 352 and 353 are restated (`occurrence`, `listsDiffer` and `oneSlotLevel` replace `view`, `broken` and `precedenceLevel`).

**`CoreTests/DeclarationStructure.lean`** (250 lines at `ae8b1ee8`). The view tokens of the two structure witnesses.

- 8 guards (lines 73, 79, 81, 82, 91, 95, 115, 135): two open lists, two blocks or two bodies of one declaration are refused under one, two or mixed view tokens, and one open list is admitted under two.

The guards at lines 74, 80, 84, 113 and 191 are restated without view tokens (`declarationsAndOpens` replaces `ownerViewAndOpens`).

**`CoreTests/AliasDeclarationIdentity.lean`** (462 lines at `ae8b1ee8`). The view tokens of the alias fixtures (the generated texts follow the encoder).

- 3 guards (lines 159, 162, 165): one alias declaration under two view tokens, or twice under one, is refused with two targets and read with one.
- 1 guard (line 240): a callable with two targets is refused under two parent levels that differ in a view token only.

The guards at lines 237, 238, 320 and 439 are restated without view tokens.

**`CoreTests/HostScopePropertyCache.lean`** (148 lines at `ae8b1ee8`). The refusal of one property slot over two declarations.

- def `pSharedSlotOnly`: a property whose slot alone is marked shared, over an unmarked algorithm.
- 1 guard (line 129): two levels with that property were refused, for one property identity on two definitions.

**Ledger citations** that go with them.

- E-6: the property identity rule, the scope-limited slot comparison and the reading of view tokens.
- E-35: the component mark of a view token.
- E-36: the declaration a view token names.
- E-8a: the declaration a view token names, as the parameter of the transitivity theorem.

### 2026-12-13: the case for a former text in the two alias keys

Retired by the change that applies the owner's decision of 2026-12-11 to its known remainder, over `e03032f0`: 162
theorems, 65 definitions, 70 guards (including one import check), two examples and 12 axiom pins. `AliasChaseKey.raw` and `AliasBindingCellKey.raw` held a former
key text that no structured key is written as. No evaluation built one. Each alias key is a structure of its three fields
now, as in C#. For a mixed guard the entry below records just the former comparison. Each module’s note identifies the live checks that remain.

**`KatLang.lean`** (19,746 lines at `e03032f0`). The two cases, the texts they excluded, and the structures that stood
beside the keys because a key had two forms.

- constructor `AliasChaseKey.raw`: a former visited string that no structured key is written as, with the proof of that.
- constructor `AliasChaseKey.key`: the structured case, around the three fields.
- structure `AliasChaseFields`: the three fields of a chase key; `AliasChaseKey` has them itself now.
- def `AliasChaseFields.legacyText`: the text a structured chase key was written as.
- def `aliasChaseFields`: the fields an alias's chase key held; `aliasChaseKey` builds them now.
- constructor `AliasBindingCellKey.raw`: a former table key that no structured key is written as, with the proof of that.
- constructor `AliasBindingCellKey.key`: the structured case, around the three fields.
- structure `AliasBindingCellFields`: the three fields of a binding cell key; `AliasBindingCellKey` has them itself now.
- def `AliasBindingCellFields.legacyText`: the text a structured binding cell key was written as.
- def `unaryKeyChars`: a number written as that many `u` and one `z`, so that its code ends at its first `z`.
- def `hostMarksKeyChars`: the characters of a mark list: for each mark an `h` and the codes of its depth and token.
- def `hostMarksPrefix`: the text of a mark list: those characters and a closing `@`.

`AliasBindingCellFields.withContext` is kept as `AliasBindingCellKey.withContext`. The types of both keys named the
text encoder, and with it the axiom `propext`. Neither type depends on an axiom now, so `EvalState` does not either, and
the pin of `unsuspended_of_active`, which said `propext`, says that there is none.

**`HostScopeIdentity.lean`** (619 lines at `e03032f0`). The text code of the host marks (the separation and equality laws of both keys stay).

- def `hostKeyPrefix`: the host marks of a chain as the prefix of a former key text.
- theorem `unaryKeyChars_append_inj`: the code of a number followed by any characters determines the number and those characters.
- theorem `hostMarksKeyChars_append_inj`: the characters of a mark list, the closing `@` and any characters determine the marks and those characters.
- theorem `hostKeyPrefix_append_inj`: two texts that open with host prefixes are equal only if their marks and their remainders are.

**`AliasChaseKeyCorrespondence.lean`** (module removed, 510 lines at `e03032f0`). The textual chase key of `6b494372`, its translation, and the chase bodies over a list of texts.

- def `legacyAliasCellKey`: the former text of an alias's binding identity.
- def `legacyAliasChaseKey`: the former visited string of an alias.
- theorem `legacyAliasCellKey_tokenFree`: without a host level above the alias, the former text opened with the constant prefix `@`.
- def `keyText`: the text of a key: a structured key's `legacyText`, a raw key's own text.
- theorem `hostKeyPrefix_legacy`: `hostKeyPrefix` is the encoder as it stood before it was factored.
- theorem `fieldsText_aliasCellKey`: the text of `aliasCellKey` is the former text of the binding identity.
- theorem `keyText_aliasChaseKey`: the text of `aliasChaseKey` is the former visited string.
- theorem `hostMarksPrefix_append_inj`: two mark lists written before two texts are equal only if the lists and the texts are.
- theorem `fieldsText_inj`: two structured keys with one text are one key.
- theorem `keyText_inj`: two keys, raw ones included, with one text are one key.
- theorem `keyText_eq_iff`: two keys have one text exactly when they are equal.
- theorem `aliasChaseKey_eq_iff`: two aliases have one chase key exactly when they had one former visited string.
- theorem `aliasCellKey_eq_iff`: the same for the binding identity alone.
- theorem `aliasChaseKey_beq`: the Boolean test on two chase keys answers as the one on the former strings.
- def `decodeUnary`: the number and the rest of a text that opens with a number's code.
- theorem `decodeUnary_unaryKeyChars`: it reads back what `unaryKeyChars` wrote.
- def `decodeMarksWithin`: the marks and the rest of a text that opens with a mark list, within a fuel.
- def `decodeMarks`: the same with the text's length as fuel.
- theorem `decodeMarksWithin_hostMarksKeyChars`: it reads back what `hostMarksKeyChars` wrote, with fuel above the number of marks.
- theorem `length_le_hostMarksKeyChars`: a mark list is no longer than its characters.
- theorem `decodeMarks_hostMarksKeyChars`: `decodeMarks` reads back what `hostMarksKeyChars` wrote.
- def `decodeKey`: the structured key a text is written from, if there is one.
- theorem `decodeKey_fieldsText`: it reads back every structured key's text.
- def `fromText`: the key of a former string: the decoded key, or the string itself as a raw key.
- theorem `text_fromText`: a string's key has that string as its text.
- theorem `fromText_keyText`: a key is the key of its text.
- theorem `fromText_eq_iff`: two strings have one key exactly when they are equal.
- def `keysOf`: the keys of a former visited list, in order.
- theorem `map_keyText_keysOf`: their texts are the former list.
- theorem `keysOf_map_keyText`: the keys of a current list's texts are that list.
- theorem `keysOf_cons_keyText`: a key's text in front of a former list is that key in front of the list's keys.
- theorem `contains_keysOf`: a former list's keys hold a key exactly when the list holds its text.
- theorem `contains_map_keyText`: a current list's texts hold a key's text exactly when the list holds the key.
- theorem `cycle_decision`: an alias is a revisit among a former list's keys exactly when its former string was in the list.
- structure `LegacyChaseOracle`: the answers to the two recursive requests of a chase over a list of texts.
- def `legacyAliasStructureContext`: the structure context of a chase step over texts.
- def `legacyAliasStepIsRuntime`: the former decision whether an alias step is a runtime step.
- def `legacyResolveAliasChase`: the former alias chase.
- def `LegacyChaseOracle.ofCurrent`: the former answers a current evaluator gives, through `keysOf`.
- def `LegacyChaseOracle.toCurrent`: the current evaluator that answers the two requests from a former oracle, through `keyText`.
- theorem `keysOf_structureContext`: the keys of the former structure context are the current one.
- theorem `map_structureContext`: the texts of the current structure context are the former one.
- theorem `legacyAliasStepIsRuntime_ofCurrent`: over a current evaluator's answers, the former decision is the current one on the list's keys.
- theorem `legacyResolveAliasChase_ofCurrent`: the same for the whole chase.
- theorem `legacyResolveAliasChase_ofCurrent_runState`: the same from every state, outcome and final state.
- theorem `aliasStepIsRuntime_toCurrent`: over any former oracle, the current decision is the former one on the list's texts.
- theorem `resolveAliasChase_toCurrent`: the same for the whole chase.
- theorem `legacyAliasStepIsRuntime_toCurrent`: for every former list and oracle, the former decision is the current one.
- theorem `legacyResolveAliasChase_toCurrent`: the same for the whole chase.
- def `formerStep`: one evaluation step with the two former bodies; every other body runs as it stands.
- def `formerFuel`: the fuelled evaluator over that step, with its former oracle.
- theorem `formerStep_ofCurrent`: over a current evaluator's answers, the former step is the current step.
- theorem `formerFuel_eq`: at every fuel, the former evaluator and its oracle are the current ones.
- theorem `formerFuel_call`: the same for one call.
- theorem `formerFuel_chase`: a former chase at a fuel is the current chase over the list's keys at that fuel.

`aliasChaseKey_of_declaration` and `aliasChaseKey_anonymous` are live, and stand in `HostScopeIdentity.lean` now.

**`AliasChaseKeyCorrespondenceGuards.lean`** (module removed, 295 lines at `e03032f0`). The comparisons with the former text, the decoder on strings, and programs under the former evaluator.

- def `sameDecision`: two aliases are one step under the typed key exactly when they were under the former text.
- def `hostAt`: a level of one host object.
- def `blockLevel`: an owned level under a given one.
- def `keyInputs`: the seventeen aliases that were compared pair by pair.
- def `formerList`: a former visited list with valid texts, a duplicate and malformed strings.
- def `formerChase`: the former chase of one alias over a former visited list.
- guard (line 44) The former chase texts distinguished the anonymous reference to A from the carrier of B.
- guard (line 45) The typed and textual decisions agreed for those two anonymous aliases.
- guard (line 53) The decisions agreed for a reference and a carrier of the same declaration.
- guard (line 63) The decisions agreed for different host tokens at depth one.
- guard (line 64) The decisions agreed when both visits used host token 1 at depth one.
- guard (line 65) The former text for host token 1 at depth one began with `huzuz@@`.
- guard (line 75) The decisions agreed for two levels with an open and different declarations.
- guard (line 82) The decisions agreed for two empty levels with different declarations.
- guard (line 88) The decisions agreed for local aliases with declaring activations 0 and 2.
- guard (line 90) The decisions agreed for an exported alias with and without declaring activation 0.
- guard (line 100) The decisions agreed for all nine pairs of outer activations absent, 0 or 2.
- guard (line 110) The decisions agreed for every ordered pair of the seventeen fixture aliases.
- guard (line 112) Each fixture key encoded to the exact text of its former builder.
- guard (line 116) The chase decoder rejected `garbage`.
- guard (line 117) The chase decoder rejected the empty text.
- guard (line 118) The chase decoder rejected a lone `@`.
- guard (line 119) The chase decoder rejected the unterminated mark `hzz`.
- guard (line 120) The chase decoder rejected `@huu@` with its incomplete component mark.
- guard (line 121) The chase decoder read `@@` as two empty mark lists and an empty remainder.
- guard (line 122) The chase decoder read `huzuz@@x` as host mark (1, 1), no component marks and remainder `x`.
- guard (line 124) The chase decoder kept `h@#u` intact after the component mark (0, 1).
- guard (line 125) Every former fixture text decoded to the corresponding chase fields.
- guard (line 131) Converting the former visited list to keys and back recovered every string in order.
- guard (line 132) Conversion kept both occurrences of the anonymous key and every malformed entry in place.
- guard (line 134) Membership of each fixture key agreed with membership of its former text.
- guard (line 135) The translated list contained the translation of every original entry.
- guard (line 136) The translated list excluded the translation of `missing`.
- guard (line 163) The former run of `A(9)` returned 81 and agreed with both live runs on result and state.
- guard (line 164) The former run through `B(3)` returned 9 and agreed with both live runs on result and state.
- guard (line 166) The former run of `UseA(Sq)` returned 81 and agreed with both live runs on result and state.
- guard (line 167) The former run of `Ap(A, 7)` returned 49 and agreed with both live runs on result and state.
- guard (line 170) The former run of `UseB(Box10)` returned 30 and agreed with both live runs on result and state.
- guard (line 174) The former read of the static member alias returned 99 and agreed with both live runs on result and state.
- guard (line 179) One declaration under two holders returned (9, 4) with equal results and states across the three runs.
- guard (line 183) Re-entering the projection through R gave the same demand cycle and state in the three runs.
- guard (line 185) Projecting A through itself gave the same demand cycle and state in the three runs.
- guard (line 197) Opening either end of the nested receiver cycle gave the same alias error and state in the three runs.
- guard (line 213) The former run refused the two targets of one declaration before evaluation and kept the empty state.
- guard (line 214) The former run refused the numeric alias target before evaluation and kept the empty state.
- guard (line 227) A malformed entry followed by two visits to the reference gave the same chase result and state.
- guard (line 229) The former chase failed on a malformed entry followed by a visit to the reference.
- guard (line 230) A malformed entry alone gave the same chase result and state in both chases.
- guard (line 232) A former visit to the carrier amounted to a current visit to the reference.
- guard (line 254) The former and live steps both passed the exact ordered visits, including a duplicate, to a state-writing oracle.
- axiom pin (line 260) `keyText_inj` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 263) `aliasChaseKey_eq_iff` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 266) `decodeKey_fieldsText` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 269) `text_fromText` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 272) `fromText_keyText` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 275) `contains_keysOf` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 278) `cycle_decision` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 281) `legacyResolveAliasChase_ofCurrent` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 284) `resolveAliasChase_toCurrent` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 287) `legacyResolveAliasChase_toCurrent` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 290) `legacyAliasStepIsRuntime_toCurrent` used only `propext`, `Classical.choice` and `Quot.sound`.
- axiom pin (line 293) `formerFuel_eq` used only `propext`, `Classical.choice` and `Quot.sound`.

The live checks remain in `AliasKeyGuards.lean`. Lines 43, 46, 47, 52, 54, 73, 74, 80, 81, 97, 98 and 99 check the
keys. Lines 61 and 62 also run in `CoreTests/HostScopeIdentity.lean` and line 86 in `RuntimeAliasGuards.lean`.
For lines 163–197 the comparison of the fuelled and public runs still covers the **full state** on success and
failure. Lines 213 and 214 still check admission against a refusing evaluator. Line 216 only checked that an
admitted program reached that evaluator and stays in full. Lines 227–232 exercise the live chase and line 254
checks which visits the route decision sees, with typed keys in place of arbitrary strings. The fixture and
admission helpers moved with these guards. `agrees`, `outcome`, `refusedBeforeEvaluation`, `observingOracle` and
`observed` now use only live definitions. `isAliasCycle` also serves `reportsCycle`. The new `chase` combines `chaseCtx` and `currentChase`.

**`AliasBindingCellKeyCorrespondence.lean`** (module removed, 366 lines at `e03032f0`). The textual binding cell key of `ad394a6f` and the translation of a table with textual keys.

- def `legacyAliasBindingCellScopeKey`: the former text of a cell key before its binding context.
- def `legacyAliasBindingCellKey`: the former text of a cell key.
- theorem `legacyAliasBindingCellKey_activations`: it read a state only through its activations.
- def `keyText`: the text of a cell key: a structured key's `legacyText`, a raw key's own text.
- theorem `scopeText_aliasBindingCellScopeKey`: the text of `aliasBindingCellScopeKey` is the former scope text.
- theorem `keyText_withContext`: adding a binding context adds `@` and its printed form to the text.
- theorem `keyText_aliasBindingCellKey`: the text of `aliasBindingCellKey` is the former key.
- theorem `fieldsText_inj`: two structured cell keys with one text are one key.
- theorem `keyText_inj`: two cell keys, raw ones included, with one text are one key.
- theorem `keyText_eq_iff`: two cell keys have one text exactly when they are equal.
- theorem `aliasBindingCellKey_eq_iff`: two uses have one cell key exactly when they had one former text.
- theorem `aliasBindingCellKey_eq_of_legacy`: one former text gives one cell key.
- theorem `legacy_eq_of_aliasBindingCellKey`: one cell key gives one former text.
- theorem `aliasBindingCellScopeKey_eq_iff`: the same equivalence for the key without its binding context.
- theorem `aliasBindingCellKey_beq`: the Boolean test on two cell keys answers as the one on the former texts.
- def `toChaseFields`: the fields of a cell key as those of a chase key.
- def `ofChaseFields`: the converse.
- theorem `legacyText_toChaseFields`: the two are written as one text.
- theorem `ofChaseFields_toChaseFields`: there and back is the identity.
- def `decodeCellKey`: the structured cell key a text is written from, if there is one.
- theorem `decodeCellKey_fieldsText`: it reads back every structured cell key's text.
- def `fromText`: the cell key of a former string: the decoded key, or the string itself as a raw key.
- theorem `text_fromText`: a string's cell key has that string as its text.
- theorem `fromText_keyText`: a cell key is the key of its text.
- theorem `fromText_eq_iff`: two strings have one cell key exactly when they are equal.
- theorem `fromText_fieldsText`: the key of a structured key's text is that structured key.
- theorem `fromText_legacyAliasBindingCellKey`: the key of a use's former text is its current key.
- def `cellsOf`: the current table of a former one, row by row.
- def `textsOf`: the former table of a current one, row by row.
- theorem `cellsOf_nil`: the empty former table is the empty table.
- theorem `cellsOf_cons`: a former table's first row translates on its own.
- theorem `textsOf_nil`: the empty table is the empty former table.
- theorem `textsOf_cons`: a current table's first row translates on its own.
- theorem `textsOf_cellsOf`: a former table there and back is itself.
- theorem `cellsOf_textsOf`: a current table there and back is itself.
- theorem `cellsOf_injective`: two former tables with one translation are equal.
- theorem `textsOf_injective`: two current tables with one translation are equal.
- theorem `cellsOf_install`: a new row under a use's former text translates to a new row under its current key.
- theorem `textsOf_install`: the converse.
- theorem `cellsOf_append`: the translation keeps concatenation.
- theorem `getElem?_cellsOf`: the row at a position translates to the row at that position.
- theorem `length_cellsOf`: the translation keeps the number of rows.
- theorem `addresses_cellsOf`: the translation of a former table keeps its addresses in order.
- theorem `addresses_textsOf`: so does the translation of a current one.
- theorem `mem_cellsOf`: a row is in the translation exactly when its text row is in the former table.
- theorem `cellsOf_mapAddresses`: moving every address commutes with the translation of a former table.
- theorem `textsOf_mapAddresses`: and with the translation of a current one.
- theorem `lookup_cellsOf`: the first row of a former string's key is the first row of that string.
- theorem `lookup_textsOf`: the first row of a key's text is the first row of that key.
- theorem `lookup_aliasBindingCellKey`: a use finds in the translation what its former text found in the former table.
- theorem `lookup_none_iff`: a key has no row in the translation exactly when its text had none.
- theorem `lookupAliasCell_eq_iff`: the current lookup answers as the former one on the table's texts.

`propertyOwnerBindingContext_activations`, `aliasCellBindingContext_activations`, `aliasBindingCellKey_activations` and `aliasBindingCellKey_fields` are live, and stand in `RuntimeAlias.lean` now.

**`AliasBindingCellStateTransport.lean`** (module removed, 723 lines at `e03032f0`). The evaluator state with a textual alias table, its monad, and the laws of the live table carried to it. Each carried law followed from the law of the live state it restated, and that law stays (in `RuntimeAlias.lean`, `HostScopeIdentity.lean`, `MemberStability.lean`, `CellInputsErasure.lean`, the address invariant, the cache laws and the installation laws).

- structure `FormerEvalState`: the state with `List (String × Nat)` as its alias table.
- def `FormerEvalState.toCurrent`: the current state of a former one.
- def `toFormer`: the former state of a current one.
- theorem `toFormer_toCurrent`: a former state there and back is itself.
- theorem `toCurrent_toFormer`: a current state there and back is itself.
- theorem `toCurrent_injective`: two former states with one translation are equal.
- theorem `toCurrent_eq_iff`: a former state translates to a current one exactly when it is that state's former one.
- theorem `toCurrent_aliasCells`: the translation's table is `cellsOf` the former table.
- theorem `toCurrent_needs`: the translation keeps the heap.
- theorem `toCurrent_zeroArgPropertyCache`: it keeps the property cache.
- theorem `toCurrent_activeZeroArgProperties`: it keeps the active property reads.
- theorem `toCurrent_lexicalActivations`: it keeps the activations.
- theorem `toCurrent_nextRuntimeDeclaration`: it keeps the next runtime declaration number.
- theorem `toCurrent_cellInputs`: it keeps the input records.
- theorem `toFormer_aliasCells`: the converse's table is `textsOf` the current table.
- theorem `toFormer_needs`: the converse keeps the heap.
- theorem `toFormer_lexicalActivations`: the converse keeps the activations.
- theorem `toFormer_nextRuntimeDeclaration`: the converse keeps the next runtime declaration number.
- theorem `toCurrent_withCells`: replacing the former table replaces the current one by its translation.
- theorem `toFormer_withCells`: the converse.
- theorem `toCurrent_empty`: the empty former state is the empty state.
- structure `FormerEvalM`: the evaluator's monad over the former state.
- instance `Monad FormerEvalM`: its sequencing, as `EvalM`'s.
- instance `MonadStateOf FormerEvalState FormerEvalM`: its state access, as `EvalM`'s.
- theorem `FormerEvalM.ext`: two former computations equal from every state are equal.
- theorem `FormerEvalM.bind_runState`: a sequence runs its second part from the first part's final state.
- theorem `former_pure_runState`: a pure former computation keeps the state.
- theorem `former_get_runState`: reading the former state returns it.
- theorem `former_modify_runState`: changing the former state applies the change.
- def `lift`: a current computation run through the translation.
- theorem `lift_runState`: its outcome, and its final state translated back.
- theorem `lift_runState_eq_iff`: a lifted run ends in a given outcome and state exactly when the current run does.
- theorem `lift_pure`: lifting keeps pure computations.
- theorem `lift_bind`: lifting keeps sequencing.
- theorem `lift_get_bind`: lifting a state read reads the translated state.
- def `formerAliasBindingCellRecorded`: the former lookup or installation of a binding cell.
- def `formerAliasBindingCell`: the former binding cell of an alias.
- def `formerValueViewCell?`: the former cell of a value view.
- theorem `lookup_toCurrent`: an alias finds in the translated state what its former text found.
- theorem `formerAliasBindingCellRecorded_eq`: the former lookup or installation is the lifted current one.
- theorem `formerAliasBindingCell_eq`: the same for an alias's binding cell.
- theorem `formerValueViewCell_eq`: the same for a value view's cell.
- theorem `former_alias_value_installs`: a runtime alias's value read installed the former cell and reused it.
- theorem `former_runtimeAliasStepWith`: a runtime step of a chase installed the former cell and projected it.
- def `FormerNavKept`: the former state's kept parts of a navigation.
- theorem `formerNavKept_iff`: they are kept exactly when the translated states' are.
- theorem `navKept_iff_former`: the converse.
- theorem `former_navKept_of_preserves`: a computation that keeps them keeps the former ones.
- theorem `former_production_navKept`: every evaluator call keeps them.
- theorem `former_not_kept_withoutCells`: dropping a former table that has a row does not keep them.
- theorem `formerNavExt_aliasCell`: a navigation extension keeps every former row's first match.
- theorem `formerNavExt_not_withoutAliasCells`: dropping a former table that has a row is no navigation extension.
- theorem `formerAliasBindingCell_recorded`: a recorded former cell is returned, and nothing is written.
- theorem `formerAliasBindingCell_establishes`: a missing former cell is allocated and recorded in front of the table.
- theorem `formerAliasBindingCell_shared`: a later use with the same former text finds the recorded cell.
- theorem `formerAliasBindingCell_canonical`: a later use of the same alias finds it while its owner's search is valid.
- theorem `formerAliasBindingCell_canonical_exported`: the same for an exported alias.
- theorem `formerValueViewCell_reads_only`: the former value view's lookup writes nothing.
- theorem `toCurrent_record`: a former row in front of the table translates to a current one.
- theorem `former_fresh_iff`: a string's key has no row in the translated table exactly when the string had none.
- theorem `former_aliasAfter`: the record of a fresh former row is a write that the cache laws' frames accept.
- theorem `former_navKept_publication_step`: publishing a property's result keeps the former navigation parts.
- structure `FormerInv`: the address invariant of a former state.
- theorem `formerInv_iff`: it holds exactly when the translated state's does.
- theorem `formerInv_aliasCell`: a former row at an allocated address keeps it.
- theorem `formerGotV_aliasCell`: a recorded former row's address is inside the heap.
- theorem `former_pubDisc`: a computation that publishes by the rule keeps the former state's published heap.
- def `formerErase`: the erasure of the input record's least read, into the former state.
- def `formerWithLeastState`: its reconstruction from the former state.
- theorem `erase_eq_formerErase`: the erasure is the former one and the translation.
- theorem `withLeastState_eq_former`: so is the reconstruction.
- theorem `formerErase_formerWithLeastState`: erasing a reconstruction returns the former state.
- theorem `formerErase_aliasCells`: the former erasure keeps the textual table.
- theorem `former_consistent_state_iff_derived`: a state is consistent exactly when it is reconstructed from its former erasure.
- theorem `withLeastState_erase_eq_former`: reconstructing after the erasure is the former round trip.
- theorem `legacyAliasBindingCellKey_separates`: different host marks gave different former texts.
- theorem `legacyAliasBindingCellKey_separates_ancestor`: so did a different host ancestor at any depth.
- theorem `legacyAliasBindingCellKey_separates_components`: so did different component marks.
- theorem `legacyAliasBindingCellKey_eq_of_components`: equal marks, declarations, scopes and binding contexts gave one former text.
- theorem `legacyAliasBindingCellKey_of_owner_context`: the former text depended on the state only through the owner's two contexts.
- theorem `legacyAliasBindingCellKey_stable`: it did not change under added activations while the owner's search was valid.
- theorem `legacyAliasBindingCellKey_exported`: an exported alias's former text ended with its owning invocation.
- theorem `legacyAliasBindingCellKey_exported_same_invocation`: one scope and one owning invocation gave one former text.
- theorem `legacyAliasBindingCellKey_exported_run_scoped`: so did one scope with no owning invocation.
- theorem `legacyAliasBindingCellKey_exported_calls_differ`: one scope and two differently printed owning invocations gave two former texts.
- theorem `legacyAliasBindingCellScopeKey_declaration`: two levels of one declaration, marks and owner shape gave one former scope text.
- theorem `legacyAliasBindingCellScopeKey_withActivation`: an activation of the declaring level did not change the former scope text.
- theorem `legacyAliasBindingCellKey_agree`: two uses with one former scope text and one binding context had one former text.
- theorem `legacyAliasBindingCellKey_read_entry`: a property read and its body's entry gave an alias declared there one former text.
- theorem `formerAliasBindingCell_agree`: two such uses found one former cell.
- theorem `legacy_valueView_reads_the_binding_cell`: a value view had its alias's former text.

**`AliasBindingCellKeyCorrespondenceGuards.lean`** (module removed, 262 lines at `e03032f0`). The comparisons with the former text, former strings and tables, and the former definitions over concrete states.

- def `isRaw`: whether a cell key is a raw one.
- def `legacyKey`: a sample use's former text.
- def `oddTexts`: sixteen former strings, valid and malformed.
- def `formerTable`: a former table with malformed rows and a duplicate key.
- def `readThrough`: a detached reader over the former definitions.
- def `outcome`: a former run's value or error as text.
- guard (line 82) Each sample key encoded to the former text and decoded back to the same typed key.
- guard (line 83) None of the 108 uses produced a raw key.
- guard (line 85) The typed and textual equality decisions agreed on all 11,664 ordered pairs.
- guard (line 89) The two builders produced the same number of distinct keys.
- guard (line 134) All sixteen sample texts survived conversion to keys and back.
- guard (line 136) Exactly the malformed prefixes in the sample produced raw keys.
- guard (line 138) The decoder read `@@x` as two empty mark lists followed by `x`.
- guard (line 139) The decoder read `hzz@huzz@rest#shape` as marks (0, 0) and (1, 0) followed by `rest#shape`.
- guard (line 141) The decoder kept the last two characters of `@@@@` as the remainder.
- guard (line 155) Conversion of the table to typed rows and back recovered all five entries.
- guard (line 156) Conversion preserved addresses in the order 9, 8, 1, 2, 7.
- guard (line 157) Only the first and last translated rows were raw.
- guard (line 160) The former text lookup chose address 1 before the duplicate at address 2.
- guard (line 161) Lookups agreed for the listed malformed, structured, present and absent texts.
- guard (line 163) The key for `@@x` found address 8 after translating the former table.
- guard (line 165) Every one of the 108 sample lookups agreed with the former table.
- guard (line 182) The former hit returned address 1 with three heap cells and an unchanged table.
- guard (line 184) The current lookup transported to the former state gave the same hit, heap size and rows.
- guard (line 187) The former miss allocated address 0 and prepended its row to the two old rows.
- guard (line 189) The current installation transported to the former state gave the same address, heap size and rows.
- guard (line 192) A second use read the address just installed without allocating or changing the former table.
- guard (line 196) A value view read the first matching address without changing the former table.
- guard (line 198) The current value view transported to the former state gave the same address and table.
- guard (line 201) The two paths agreed on the address or failure, heap size and table for a parameter row.
- guard (line 232) Both readers agreed for each subset of detached owners 2 and 3.
- example (line 101) The former texts of two anonymous aliases under the same host level were equal.
- example (line 143) The kernel reduced the cell decoder on `garbage` to `none`.

The live checks remain in `AliasKeyGuards.lean`. Lines 80, 90, 93, 99, 103, 122 and 252 keep their claims, including
both live examples. Lines 113 and 116 read the fields directly. Lines 106, 159, 163, 182–201, 228–232, 249, 254
and 258 use the live keys, table and state. Line 256 also runs in `RuntimeAliasGuards.lean` (`exportedObservation`).
The helpers moved with the checks. `observe`, `observeView`, `hitState` and `missState` use the live table.
`typedKey`, `readCurrent` and `tableWellFormed` became `keyOf`, `readAs` and `keysDistinct`.

**`CellInputsErasure.lean`** (1,608 lines at `e03032f0`). The alias table of the former state, read back as text.

- theorem `erase_aliasCells_text`: erasure kept the alias table, read back as text.

`erase_aliasCells` says it of the table itself now, which the former state holds under the live key. The module's other statements keep their names and their form.

**`CoreTests/HostScopeIdentity.lean`** (359 lines at `e03032f0`). Where the text encoder stood.

- 1 check (line 359): `import KatLang` alone did not provide `hostKeyPrefix`.

**Ledger citations** at `e03032f0`. The entries above identify the statements cited in each row.

- E-31 used `cellsOf` to translate the former state's textual table during erasure.
- E-31 used `textsOf` for the inverse translation during derivation.
- E-31 cited `erase_aliasCells_text` for the round trip of that table.
- E-31 cited `AliasBindingCellStateTransport` for factoring erasure through the translation, which added `Classical.choice` to 43 declarations.
- E-35 cited `AliasChaseKeyCorrespondence.lean` for the key builders and chase steps at `6b494372`, both round trips, list membership, revisits, oracle agreement and every fuel.
- E-35 cited `AliasChaseKeyCorrespondenceGuards.lean` for executable comparisons including the order of former visits.
- E-35 and E-36 cited both correspondence guard modules for distinct keys of distinct declaring levels.
- E-36 cited `AliasBindingCellKeyCorrespondence.lean` for the builders at `ad394a6f`, the bijections and the first match in every former table.
- E-36 cited `AliasBindingCellStateTransport.lean` for installation, navigation, canonicality, publication, address validity and erasure over former states.
- E-36 cited `AliasBindingCellKeyCorrespondenceGuards.lean` for the sample comparisons, former tables, detached readers and final states.
- E-36 cited `unaryKeyChars`, `hostMarksKeyChars` and `hostMarksPrefix` for the prefix encoder in the model.
- E-36 cited `KatLang.hostKeyPrefix` and `HostScopeIdentity.hostKeyPrefix_append_inj` for the proof library's chain encoder and separation.
- E-36 cited `CellInputsErasure.LegacyEvalState.erase` and `withLeastState` for the two table translations.
- § E-18.13 named `AliasChaseFields` and `AliasBindingCellFields` for the printed remainders.
- § Frozen proof layers listed the two raw constructors, both `legacyText` definitions and `hostMarksPrefix` as the known remainder.
- § Frozen proof layers listed the E-35 comparison with the textual chase key among the retained layers.
- § Frozen proof layers listed the E-36 comparisons with the textual cell key and former state among the retained layers.

### 2026-12-13: detached evaluation and the reuse judgment of retained cells

Retired by the change that applies the owner's decision of 2026-12-12 (option B with B1 (ii)), over `8483ed50`: 220
theorems, 98 definitions, 72 guards and no axiom pins. EXPOSURE IS STATIC: it decides who may read a member and how long
its value lives, and an exported calculation inherits nothing from its reader (no need cell, no value and no binding
context). The decision deletes detached evaluation (the watermark, the detached owners, the serving of detached
evaluations), the read records' use and the reuse judgment of retained cells (former row R-1), and with them the
refusals only they gave. No Lean-checked replacement is written (owner decision of 2026-12-08): the executable model
(`WithoutDetachmentModel.lean`, `Variant.freshContext`) and the receiver-head replay are the evidence. The frozen E-31
layer goes by the policy of 2026-12-11 (§ Frozen proof layers, point 2). The definitions these claims were about that
the live model still executes as inert bookkeeping (`EvalCtx.detach`, `CellInputs`, `judgeRetainedCellReuse`,
`servingDetached`, `reuseRetainedCell`, `aliasCellContext`) stay until their removal (2026-12-13, the next entry). A claim about the live
definitions that stood among the retired ones is kept and restated where it unfolded a changed definition; such a claim
is not retired and not counted, and the note of its module names it.

**`RetainedCellReuse.lean`** (module removed, 598 lines at `8483ed50`). The trace laws of the input records, the
judgment of a retained cell's reuse and its neutrality, serving, the late refusal, and the reasons of the reuse
refusals (`LocalOnlyReason.namedAliasReuse` and `unnamedAliasReuse`, no longer given since the decision's B2).

- def `traceRecord`: the record a trace of input reads builds from an empty record under the watermark `wm`.
- theorem `note_watermark`: a note keeps the record's watermark.
- theorem `note_refusal`: a note keeps the record's refusal.
- theorem `note_readers`: a note keeps the record's readers.
- theorem `note_forwards`: a note keeps the record's forwards.
- theorem `mem_note_reads`: the reads after one more note: the former ones, and the new read when it is below the watermark.
- def `ReadsOf`: what a record built from the trace `q` reads: exactly the reads of `q` below its watermark.
- theorem `readsOf_note`: one more note extends what a record built from a trace reads by the new read below its watermark.
- theorem `readsOf_foldl`: folding notes over a trace extends what a record reads by the trace's reads below its watermark.
- theorem `trace_reads`: the record of a trace reads exactly the trace's reads below the cell's watermark.
- theorem `trace_reads_any`: a predicate matches a recorded read exactly when it matches a trace read below the cell's watermark.
- theorem `dependsBelow_default`: nothing is detached at the default watermark.
- theorem `refusalFor_default`: nothing is refused at the default watermark.
- theorem `dependsBelow_note`: the step, for every record: after one more read the record depends below a reader's watermark exactly when it did, or the new read lies below both the cell's watermark and the reader's.
- theorem `trace_dependsBelow`: for every reader watermark `w`, the record a trace of input reads builds depends below `w` exactly when some read of the WHOLE trace lies below both the cell's watermark and `w` (`trace_reads_any`).
- theorem `foldl_note_refusal`: notes over a whole trace keep the record's refusal.
- theorem `trace_refusalFor`: a cell's reads answer every watermark: `refusalFor` refuses exactly the readers whose watermark lies above an activation its computation read through, with its own refusal.
- theorem `dependsFor_default`: nothing is refused at the default watermark.
- theorem `trace_dependsFor`: the record a trace of notes builds refuses a reader exactly when the reader DETACHES an activation some read of the trace went through below the cell's watermark — an enclosing call of the reader recorded before its evaluation started.
- theorem `trace_dependsFor_false`: an admitted reader detaches no recorded read.
- theorem `dependsFor_dependsBelow`: the judgment refuses no reader the watermark's test admits, for every record (the trace's in particular): a refused reader's watermark lies above a recorded read.
- theorem `noteForwarded_own`: a read through an activation the cell's own computation recorded — one not below the cell's watermark — is noted on no record: neither the cell's nor any it forwards to.
- theorem `noteCellInputsAt_own`: a read inside the computation of the cell at `address` through an activation that computation recorded itself changes no input record.
- theorem `lateRefusedFrom_own`: a read through an activation at or above a record's watermark is not refused late from that record, at every fuel.
- theorem `lateRefused_own`: whatever reader was admitted to the cell or to a cell that reused it, and whatever is served, a read through an activation the cell's own computation recorded is not refused: it is an input of no cell.
- theorem `lateRefused_unserved`: nothing is refused while nothing detached is served.
- theorem `lateRefused_attached`: a read through an activation the served evaluation does not detach is not refused.
- theorem `noteCellInput_unmarked`: outside every retained cell's computation the note of an input read changes nothing.
- theorem `noteCellInput_unserved`: while no detached evaluation is served, an input read is never refused, whichever readers the cell admitted before: it is recorded, and the input records alone change.
- theorem `noteOpenAdmission_marked`: inside a retained cell's computation an admitted `open`-target step is the writer of an admitted member access over the activations the step's access used (`CellRecords.noteReads`, with the step's own refusal); outside every such computation it is no step (`noteOpenAdmission_unmarked`).
- theorem `noteOpenAdmission_outcome`: its two outcomes: refused in the state it started from, or the input records rewritten — no other part of the state changes.
- theorem `noteOpenAdmission_unserved`: the demand decides, for the `open`-target rule too: while no detached evaluation is served, an admitted target step is never refused — the input records alone change.
- theorem `noteOpenAccess_order`: for a binding an `open` provided, the admitted target steps the selection depended on — the consulted levels', nearest first, each in resolution order — and then the provided member's own admission, with the evidence its lookup reported (`ResolvedProperty.openAccess`).
- theorem `noteOpenAccess_structural`: a structural selection notes nothing: no access law judged it, and its lookup consulted no open.
- theorem `evalM_ext`: two computations with the same run from every state are equal.
- theorem `servingDetached_served`: an owner set the records already serve runs the evaluation itself.
- theorem `servingDetached_default`: at the empty owner set serving is the evaluation, as a computation.
- theorem `servingDetached_raised`: additional detached owners are served for the evaluation and RESTORED when it completes, whatever its outcome: the evaluation runs from the state with the served owner set extended, and the reuse leaves the state the evaluation left with the entry owner set back.
- theorem `judge_run`: the judgment is the admission step over the reader's watermark and input record.
- theorem `CellInputs.admit_default`: the admission of a reader at the default watermark outside every retained cell's computation changes no record.
- theorem `admitReaderAt_default`: admitting a quiet reader at a cell address leaves the records unchanged.
- theorem `admit_default`: a quiet reader — the default watermark, outside every retained cell's computation — is admitted to every cell, and the input records are unchanged.
- theorem `judge_quiet`: at the default watermark, outside every retained cell's computation, the judgment of a reuse changes nothing.
- theorem `reuseRetainedCell_default`: at the default watermark, outside every retained cell's computation, the reuse of a cell IS its channel: the same outcome in the same state, whatever the cell recorded.
- theorem `reuseRetainedCell_quiet`: for a reader at the default watermark outside every retained cell's computation the reuse of a cell IS its channel, as a computation.
- theorem `reuseRetainedCell_unrecorded`: a cell without an input record — a parameter row's own cell — is never judged: its reuse is its channel, served.
- theorem `reuseRetainedCell_refused`: a reader that DETACHES an input the cell is KNOWN to have read (`CellInputs.dependsFor`, exact for the trace: `trace_dependsFor`) is refused with the cell's own refusal IN THE STATE THE REUSE STARTED FROM: the channel does not run — no demand, no effect, no resource use of the cell is spent on a reader that may not have it — whichever channel is requested and whatever it would answer.
- theorem `reuseRetainedCell_admitted`: a reader the judgment admits gets the channel — the same cell, so the same value and the same identity — run SERVING it from the state the reuse started from with the input records alone changed (the reader admitted; inside a retained cell's computation, the reused cell's recorded read taken into that cell's record).
- theorem `judge_outcome`: the judgment's two outcomes: a refusal in the state it started from, or the input records alone rewritten.
- theorem `localOnlyProperty_default_reason`: a refusal written with its three earlier fields has the default reason `.exposure`: no refusal receives `.unnamedAliasReuse` or `.namedAliasReuse` from its names or its exposure.
- theorem `aliasReuseRefusal_unnamed`: the reuse refusal of an alias with no property of its own: the placeholders `alias` and `.localConditional`, and the reason `.unnamedAliasReuse`, which no other refusal site gives (C# `Evaluator.AliasCellInputs.Refusal`).
- theorem `aliasReuseRefusal_named`: the reuse refusal of an alias with a property of its own: that property's name and declared exposure, whether exported or local-only, with the reason `.namedAliasReuse` (owner decision of 2026-12-07), which no other refusal site gives (C# `Evaluator.AliasCellInputs.Refusal`).
- theorem `aliasReuseRefusal_reason_ne_exposure`: no alias reuse refusal is a refusal its exposure explains: whatever its names and exposure, it differs from every refusal written with the three earlier fields alone, which has the default reason (`localOnlyProperty_default_reason`).

**`CellInputsErasure.lean`** (module removed, 1,595 lines at `8483ed50`). The frozen E-31 layer: the former input
record with its least read, its operations, state and monad at `7dab236c`, erasure and derivation, and their
correspondence with the current record and steps.

- structure `LegacyCellInputs`: the former `CellInputs`: the least read (`least`) beside the reads.
- structure `LegacyCellRecords`: the former `CellRecords`, over the former record.
- def `LegacyCellInputs.note`: the former `CellInputs.note`: the least read updated in parallel with the reads.
- def `LegacyCellInputs.dependsBelow`: the former watermark observer `CellInputs.dependsBelow`: it read the least read.
- def `LegacyCellInputs.dependsFor`: the former judgment of a reader over the former record.
- def `LegacyCellInputs.refusalFor`: the former watermark observer's refusal over the former record.
- def `legacyCellInputsAt?`: the former lookup of the record at a cell address.
- def `legacyNoteCellInputsAtOne`: the former note of a read on the one record at a cell address.
- def `legacyNoteForwarded`: the former forwarded note: the record at a cell address and, within a fuel, every record it forwards to.
- def `legacyNoteCellInputsAt`: the former note of a read at a cell address, forwarded.
- def `legacyLateRefusedFrom`: the former late refusal from the record at a cell address, within a fuel.
- def `LegacyCellRecords.lateRefused`: the former late refusal over the run's former records.
- def `LegacyCellRecords.note`: the former note of an input read on the run's records: refused late, or noted.
- def `LegacyCellRecords.noteReads`: the former notes of an admitted access's reads on the run's records.
- def `LegacyCellInputs.admit`: the former admission of a reader to one record.
- def `legacyAdmitReaderAt`: the former admission of a reader at a cell address.
- def `LegacyCellRecords.admit`: the former judgment of a reuse over the run's records: refused, or the reader admitted.
- def `legacyOpened`: the record the former `recordCellInputs` opened: no read yet.
- def `legacyTraceRecord`: the record a trace of input reads builds from a freshly opened record under the watermark `wm` (the former `RetainedCellReuse.traceRecord`).
- def `LegacyCellInputs.erase`: erasure: the former record without its least read.
- def `withLeast`: derivation: the former record a current record stands for, its least read derived from its reads.
- theorem `erase_watermark`: erasure keeps a record's watermark.
- theorem `erase_refusal`: erasure keeps a record's refusal.
- theorem `erase_readers`: erasure keeps a record's readers.
- theorem `erase_forwards`: erasure keeps a record's forwards.
- theorem `erase_reads`: erasure keeps a record's reads.
- theorem `erase_withLeast`: derivation is a right inverse of erasure: nothing of a current record is lost.
- def `eraseRecords`: the run's records, erased record by record: every cell address is kept, in order.
- def `LegacyCellRecords.erase`: erasure of the run's former records: every record erased, the served owners kept.
- def `withLeastRecords`: derivation of a list of records, record by record.
- def `withLeastInputs`: derivation of the run's records: every record derived, the served owners kept.
- theorem `eraseRecords_nil`: the erasure of no records is no records.
- theorem `eraseRecords_cons`: erasure of a list of records erases its first record and the rest.
- theorem `eraseRecords_length`: erasure keeps the number of records.
- theorem `LegacyCellRecords.erase_records`: the erased run's records are the erasure of its list of records.
- theorem `LegacyCellRecords.erase_serving`: erasure of the run's records keeps the served owners.
- theorem `erase_cellAddresses`: erasure keeps the record addresses: the erased records hold the same cells in the same order.
- theorem `eraseRecords_withLeastRecords`: erasure undoes the derivation of a list of records.
- theorem `erase_withLeastInputs`: erasure undoes the derivation of the run's records.
- def `LegacyCellInputs.Consistent`: the consistency invariant of the former representation: the least read is the least of the reads, and there is none exactly while there is no read.
- def `AllConsistent`: every record of a run's records is consistent.
- def `LegacyCellRecords.Consistent`: every record of the run's former records is consistent.
- theorem `withLeast_consistent`: a derived record is consistent.
- theorem `consistent_iff_derived`: a former record is consistent exactly when it is the derivation of its erasure: erasure is a bijection between the consistent former records and the current records, with derivation its inverse.
- theorem `consistent_withLeastRecords`: derived records are consistent.
- theorem `withLeastRecords_eraseRecords`: the derived records of the erasure of consistent records are those records.
- theorem `opened_consistent`: a freshly opened record is consistent: no read, no least read.
- theorem `note_consistent`: a note keeps a record consistent: a new read below the watermark lowers the least read exactly as it lowers the least of the reads, and a repeated read changes neither.
- theorem `admit_record_consistent`: the admission of a reader keeps a record consistent: it changes neither the reads nor the least read.
- theorem `legacyTraceRecord_consistent`: the trace record is consistent.
- theorem `AllConsistent.tail`: the rest of a consistent list of records is consistent.
- theorem `noteCellInputsAtOne_consistent`: the former note on one record keeps records consistent.
- theorem `foldl_consistent`: a fold of consistency-keeping steps keeps records consistent.
- theorem `noteForwarded_consistent`: the former forwarded note keeps records consistent, at every fuel.
- theorem `noteCellInputsAt_consistent`: the former note at a cell address keeps records consistent.
- theorem `admitReaderAt_consistent`: the former admission at a cell address keeps records consistent.
- theorem `note_records_consistent`: a note on the run's records keeps them consistent.
- theorem `noteReads_consistent`: the former notes of an admitted access keep the run's records consistent.
- theorem `admit_consistent`: the judgment of a reuse keeps the run's records consistent.
- theorem `dependsBelow_agree`: on a consistent record the former observer is the one asked of the reads.
- theorem `dependsBelow_agree_iff_consistent`: the former observer and the one asked of the reads agree at every watermark exactly when the record is consistent: agreement everywhere pins the least read down to the least of the reads.
- theorem `refusalFor_agree_iff_consistent`: the observer's refusal: the same equivalence, on the same domain.
- theorem `erase_note`: the former record of a trace erases to the current one: the note commutes with erasure.
- theorem `erase_legacyTraceRecord`: the former record of a trace erases to the current record of that trace.
- theorem `legacy_trace_dependsBelow`: the trace law `trace_dependsBelow` over the former representation: the former record of a trace answers every watermark as the current one does.
- theorem `legacy_trace_refusalFor`: the trace law `trace_refusalFor` over the former representation.
- theorem `synthetic_least_without_reads`: a synthetic former record with a least read and no read: the former observer reports a dependency the reads do not have.
- theorem `synthetic_reads_without_least`: a synthetic former record with a read and no least read: the former observer misses the dependency the reads record.
- theorem `legacy_dependsBelow_default`: the former observer reports no dependency at the default watermark, on every former record.
- theorem `legacy_refusalFor_default`: the former observer refuses nothing at the default watermark, on every former record.
- theorem `legacy_dependsBelow_note`: the former observer's step law after one more note, on every former record.
- theorem `legacy_fold_observer`: folding notes over any former record keeps its initial observer answer explicitly, so substituting a prefix's answer gives the former prefix contract at every watermark.
- theorem `legacy_answers_foldl`: the old prefix contract, with its original hypotheses, including on inconsistent records.
- theorem `dependsFor_erase`: the judgment answers alike for a former record and its erasure.
- theorem `erase_admit`: the admission of a reader to one record commutes with erasure.
- theorem `cellInputsAt?_erase`: the lookup by cell address finds the erasure of the former record at that address, or none in both.
- theorem `noteCellInputsAtOne_erase`: the note on one record commutes with erasure.
- theorem `foldl_eraseRecords`: a fold of steps that commute with erasure commutes with erasure.
- theorem `noteForwarded_erase`: the forwarded note commutes with erasure: the same records are noted, in the same order, to the same depth.
- theorem `noteCellInputsAt_erase`: the note at a cell address commutes with erasure.
- theorem `lateRefusedFrom_erase`: the late refusal is decided alike before and after erasure: it reads the watermarks, readers and forwards, which erasure keeps.
- theorem `lateRefused_erase`: the late refusal over the run's records is decided alike before and after erasure.
- def `eraseStep`: the erasure of a record step's outcome: the same refusal, or the same value with the erased records.
- theorem `eraseStep_error`: the erasure of a refused step is the same refusal.
- theorem `eraseStep_ok`: the erasure of a completed step erases the records it leaves.
- theorem `note_erase`: the note corresponds: refused with the same refusal exactly when the former note is, and otherwise the erasure of the former records noted.
- theorem `noteReads_erase`: an admitted access's notes correspond likewise.
- theorem `admitReaderAt_erase`: the admission at a cell address commutes with erasure.
- theorem `admit_erase`: the judgment corresponds: a reuse is refused with the same refusal, before anything else, exactly when the former judgment refuses it, and otherwise admitted with the erasure of the former records.
- theorem `erase_opened`: the opening of a record corresponds: the erasure of the former opened record is the current one.
- structure `LegacyEvalState`: the former `EvalState`, over the former records.
- def `LegacyEvalState.erase`: erasure of a state: every field kept, the records erased.
- def `withLeastState`: derivation of a state: every field kept, the records derived.
- def `LegacyEvalState.Consistent`: every record of the state is consistent.
- theorem `erase_needs`: erasure of a state keeps its heap.
- theorem `erase_lexicalActivations`: erasure of a state keeps its activations.
- theorem `erase_zeroArgPropertyCache`: erasure of a state keeps its property cache.
- theorem `erase_aliasCells`: erasure of a state keeps its alias table.
- theorem `erase_cellInputs`: erasure of a state erases its records.
- theorem `erase_serving`: erasure of a state keeps its served owners.
- theorem `erase_withLeastState`: erasure undoes the derivation of a state.
- theorem `withLeastState_erase`: derivation after erasure changes the records only.
- theorem `withLeastState_consistent`: a derived state is consistent.
- theorem `consistent_state_iff_derived`: the consistent states are the derived ones.
- theorem `erase_empty`: the empty state (a run's entry state, and the state `EvalM.incomplete` reports) erases to the empty state, and is consistent.
- theorem `empty_consistent`: the empty former state is consistent.
- def `LegacyEvalState.lateRefusedFor`: the former `EvalState.lateRefusedFor`.
- def `LegacyEvalState.noteInput`: the former `EvalState.noteInput`.
- theorem `lateRefusedFor_erase`: the late refusal of a read is decided alike in a former state and in its erasure.
- theorem `noteInput_erase`: the note of an input read commutes with the erasure of a state.
- structure `LegacyEvalM`: the former `EvalM`, over the former state, with its former instances.
- instance `Monad LegacyEvalM`: the former monad's bind and pure.
- instance `MonadStateOf LegacyEvalState LegacyEvalM`: its access to the former state.
- instance `MonadExceptOf Error LegacyEvalM`: its errors.
- def `legacyEvalAttempt`: the former `evalAttempt`.
- def `legacyCellInputsStep`: the former `cellInputsStep`.
- def `legacyNoteCellInput`: the former `noteCellInput`.
- def `legacyRecordCellInputs`: the former `recordCellInputs`.
- def `legacyJudgeRetainedCellReuse`: the former `judgeRetainedCellReuse`.
- def `legacyServingDetached`: the former `servingDetached`.
- def `legacyReuseRetainedCell`: the former `reuseRetainedCell`.
- def `legacyNoteMemberAccess`: the former `noteMemberAccess`.
- def `legacyNoteOpenAdmission`: the former `noteOpenAdmission`.
- def `legacyNoteOpenAccess`: the former `noteOpenAccess`.
- def `legacyNoteLocalOnlyRead`: the former `noteLocalOnlyRead`.
- theorem `LegacyEvalM.bind_runState`: a bind over the former monad runs its computation and, on success, its continuation from the state it left.
- theorem `legacy_pure_runState`: a pure value of the former monad keeps the state.
- theorem `legacy_throw_runState`: a throw of the former monad keeps the state.
- theorem `legacy_get_runState`: reading the former state returns it and keeps it.
- theorem `legacyEvalAttempt_run`: the former `evalAttempt` reports an incomplete outcome as `fuelExhausted`, in the state it left.
- theorem `current_evalAttempt_run`: the current `evalAttempt` does the same.
- theorem `legacyCellInputsStep_run`: the former record step runs its step over the state's records: refused in the state it started from, or the records replaced.
- def `eraseAnswer`: the erasure of a former answer.
- def `Corresponds`: from every former state, the current computation run from its erasure has the former's outcome — the same value or the same error — and ends in the erasure of its final state.
- theorem `Corresponds.pure`: pure values correspond.
- theorem `Corresponds.throw`: throws of the same error correspond.
- theorem `Corresponds.bind`: binds of corresponding computations and continuations correspond.
- theorem `Corresponds.evalAttempt`: attempts of corresponding computations correspond.
- theorem `Corresponds.forM`: a `forM` over corresponding bodies corresponds, for every list.
- theorem `Corresponds.get_bind`: a former computation that reads the state corresponds when each of its continuations does at the erasure of the state it read.
- theorem `Corresponds.cellInputsStep`: a record step corresponds whenever its two steps do on every former record set: the same refusal in the state it started from, or the same value with the erased records.
- theorem `noteCellInput_corresponds`: the former note of an input read corresponds to the current one.
- theorem `noteLocalOnlyRead_corresponds`: the former note of a local-only read corresponds to the current one.
- theorem `noteMemberAccess_corresponds`: the former note of an admitted member access corresponds to the current one.
- theorem `noteOpenAdmission_corresponds`: the former note of an admitted `open`-target step corresponds to the current one.
- theorem `noteOpenAccess_corresponds`: the consumed `open` selection's notes correspond: the target steps in order, then the member.
- theorem `recordCellInputs_corresponds`: the former opening of a record corresponds to the current one.
- theorem `judgeRetainedCellReuse_corresponds`: the former judgment of a reuse corresponds to the current one.
- theorem `servingDetached_corresponds`: serving corresponds for every pair of corresponding evaluations.
- theorem `reuseRetainedCell_corresponds`: the reuse of a retained cell corresponds for every pair of corresponding channels.
- def `legacyServeEntry`: the state a served evaluation is entered in: the owners pushed, unless every one is already served.
- def `serveEntry`: the current state a served evaluation is entered in.
- def `legacyServeExit`: what serving makes of the evaluation's answer: nothing when every owner was already served; otherwise the incomplete outcome propagates and every completed one leaves with the served owners restored.
- def `serveExit`: what current serving makes of the evaluation's answer.
- theorem `serveEntry_erase`: the entry states correspond.
- theorem `serveExit_erase`: the answer maps commute with erasure.
- theorem `legacyServingDetached_runState`: the run law of serving over the former representation, with its former proof.
- theorem `legacyServingDetached_factors`: former serving runs its evaluation once, from the entry state, and maps the answer.
- theorem `servingDetached_factors`: current serving runs its evaluation once, from the entry state, and maps the answer.
- theorem `reuseRetainedCell_enters_channel`: from every former state, for every channel in either representation — corresponding or not — the reuse either refuses with the same refusal in the state it started from, running no channel, or runs its channel once, from the serving entry state of the state its judgment left (`u`; the erasure of that entry state in the current representation), and returns the serving map of the channel's answer.
- def `KeepsConsistent`: a former computation keeps consistency when every final state reached from a consistent state is consistent.
- theorem `KeepsConsistent.pure`: a pure value keeps consistency.
- theorem `KeepsConsistent.throw`: a throw keeps consistency.
- theorem `KeepsConsistent.bind`: a bind of consistency-keeping computations keeps consistency.
- theorem `KeepsConsistent.evalAttempt`: an attempt of a consistency-keeping computation keeps consistency.
- theorem `KeepsConsistent.forM`: a `forM` over consistency-keeping bodies keeps consistency, for every list.
- theorem `KeepsConsistent.cellInputsStep`: a record step whose completed outcomes keep the records consistent keeps consistency.
- theorem `noteCellInput_keeps`: the former note of an input read keeps consistency.
- theorem `noteLocalOnlyRead_keeps`: the former note of a local-only read keeps consistency.
- theorem `noteMemberAccess_keeps`: the former note of an admitted member access keeps consistency.
- theorem `noteOpenAdmission_keeps`: the former note of an admitted `open`-target step keeps consistency.
- theorem `noteOpenAccess_keeps`: the former notes of a consumed `open` selection keep consistency.
- theorem `recordCellInputs_keeps`: opening a record keeps consistency: the opened record has no read and no least read.
- theorem `judgeRetainedCellReuse_keeps`: the former judgment of a reuse keeps consistency.
- theorem `servingDetached_keeps`: former serving keeps consistency whenever its evaluation does.
- theorem `reuseRetainedCell_keeps`: the former reuse of a retained cell keeps consistency whenever its channel does.
- theorem `Corresponds.derived`: a consistency-keeping former computation that corresponds to a current one, run from the derived state of any current state, has the current outcome and ends in the derived state of the current final state: on the states a run reaches, the former representation is the current one with its least read derived.
- theorem `Corresponds.contract`: every contract of a current computation — any relation of its entry state to its answer, over the current states — holds of every former computation corresponding to it, read through erasure.
- theorem `Corresponds.transfer`: a property of the current states that a current computation keeps is kept by every former computation corresponding to it, read through erasure.
- theorem `Corresponds.soundI`: the address-validity contract of a current computation (`AddressInvariant.SoundI`: valid heap, cells, activations, cache entries and alias cells, a growing heap and the result contract) holds of every former computation corresponding to it: from a former state whose erasure is valid, the former computation ends in a state whose erasure is valid.
- theorem `reuseRetainedCell_soundI`: the reuse of a retained cell keeps address validity in the former representation whenever its channel's current counterpart does: the current reuse does (`AddressInvariant.judgeRetainedCellReuse_spec`, `AddressInvariant.SoundI.servingDetached`), and the contract transfers.
- def `translateObservation`: a former observation of the states translated to the current states: the former observation of the derived state.
- theorem `translateObservation_agrees`: on a consistent former state the translated observation is the former one.
- def `translateStop`: a breakpoint predicate of the former states (a stop of `BreakpointReplay.openBreakAt`), translated.
- theorem `translateStop_agrees`: at every call entry whose former state is consistent — every state a run reaches — the translated predicate stops exactly where the former one does.
- theorem `cellInputsAt?_consistent`: the record found at a cell address among consistent records is consistent.
- theorem `dependsBelowAt_translates`: the former watermark observer of the record at a cell address, as a state observation, is the current observer of the erased state's record there, on every consistent state.

**`CellInputsErasureGuards.lean`** (module removed, 252 lines at `8483ed50`). Concrete runs of the record operations
beside the former ones, compared through erasure.

- def `RecordView`: a record as comparable data: its watermark, reads, readers and forwards.
- def `InputsView`: the run's records as comparable data, with the served owners.
- def `view`: the comparable data of a record.
- def `viewRecords`: the comparable data of a list of records.
- def `viewInputs`: the comparable data of the run's records.
- def `viewStep`: a record step's outcome: the refusal's text, or the records it leaves.
- def `legacyViewStep`: a former record step's outcome: the refusal's text, or the erased records it leaves.
- def `refusal`: the sample refusal of the fixtures.
- def `opened`: a current record opened at a watermark.
- def `legacyOpenedAt`: a former record opened at a watermark.
- def `traces`: ten sample traces of input reads.
- def `agreesOn`: the former and current records of a trace agree at a watermark: least read, erasure, observer and refusal.
- def `leastWithoutReads`: a former record with a least read and no read.
- def `readsWithoutLeast`: a former record with a read and no least read.
- def `leastAboveReads`: a former record whose least read lies above one of its reads.
- def `readThreeOne`: a record that read activations 3 and 1 under watermark 5.
- def `legacyForwarding`: former records in which cell 10 forwards to cell 11.
- def `forwarding`: the erasure of those records.
- def `readsAt`: the reads of the record at a cell address.
- def `legacyCycle`: former records whose two cells forward to each other.
- def `legacyServed`: former records with readers and a forward, serving the given owners.
- def `legacyJudged`: former records whose cell 40 read activations 3 and 1.
- def `legacyRunState`: a former state that holds the given records.
- def `viewAnswer`: an answer and the records of its state, as comparable data.
- def `readerCtx`: a reader's context with a watermark, detached owners and an input record.
- def `servingNow`: a channel that reports the owners being served while it runs.
- 6 guards (lines 47, 49, 50, 52, 53, 55): a repeated read is not recorded again and the first-read order is kept, the former record kept the least read beside the same reads, and a note keeps everything else.
- 5 guards (lines 60, 61, 62, 63, 64): an activation below the watermark is an input, and the watermark itself and above are not, in both representations.
- 4 guards (lines 66, 67, 68, 69): the observer reports a read `a` below `w` exactly when `a < w`.
- 3 guards (lines 71, 72, 73): nothing is detached at the default watermark, and the observer's refusal starts above it.
- 1 guard (line 92): the former and current records of ten traces agree at every watermark below 8.
- 3 guards (lines 100, 101, 102): on three inconsistent former records the former observer and the one asked of the reads disagree.
- 1 guard (line 104): the judgment agrees on those records, since it never read the least read.
- 6 guards (lines 111, 112, 113, 114, 115, 116): a record is refused only to a reader that detaches one of its reads.
- 1 guard (line 118): the watermark observer reports a dependency the reader's owners do not detach.
- 1 guard (line 120): the judgment implies the watermark observer, over six watermarks and five owner sets.
- 5 guards (lines 134, 135, 136, 137, 138): a read noted at a cell is noted at every reader it forwards to, each under its own watermark.
- 1 guard (line 140): a read above the cell's own watermark is not forwarded.
- 1 guard (line 142): an unknown cell notes nothing.
- 2 guards (lines 144, 146): the former records note alike and keep the least read beside the reads.
- 3 guards (lines 152, 153, 154): a forwarding cycle terminates with each record noted once, in both representations.
- 3 guards (lines 165, 166, 167): a served activation that a reader of the cell, or of a reader it forwards to, detaches is refused late.
- 4 guards (lines 169, 170, 171, 172): an activation that is not served, not a reader's, at or above the watermark, or not forwarded to is not refused.
- 2 guards (lines 174, 175): a refused note leaves the records unchanged, and an admitted one notes the read.
- 1 guard (line 179): the former note decides alike on every cell and activation tried.
- 2 guards (lines 190, 191): a reader that detaches one of the reads is refused before anything is noted.
- 1 guard (line 193): another reader is admitted, the detached owners below the watermark becoming readers.
- 1 guard (line 196): a reader under a lower watermark takes only the reads below it.
- 1 guard (line 199): an unknown cell admits every reuse and changes nothing.
- 1 guard (line 201): the former judgment decides alike.
- 1 guard (line 221): a reuse refused by its judgment never runs its channel and leaves the state as it was.
- 2 guards (lines 225, 228): an admitted reuse runs its channel served and restores the served owners.
- 1 guard (line 232): a failing channel fails the reuse with its own error, the served owners restored.
- 1 guard (line 236): the former reuse runs alike through erasure, for refused and admitted readers.
- 1 guard (line 243): the note of an input read is refused late, noted or no input alike in both representations.
- 1 guard (line 249): the late refusal of a served, detached input.

**`CellInputsErasureReplay.lean`** (module removed, 108 lines at `8483ed50`). The compatibility interpreter that
presented the former records to the children of the shared evaluator body at recursive requests.

- structure `LegacyEntry`: a recursive entry of the former interpreter: fuel, call and former state.
- def `deriveEntry`: the former entry a current entry stands for.
- structure `LegacyHistory`: the entries and answer of a run of the former interpreter.
- def `deriveHistory`: the former history a current history stands for.
- def `walkLegacy`: continue only after a completed child.
- theorem `walkLegacy_agrees`: walking a dialogue with children that agree under derivation gives the derivation of the current walk.
- def `legacyHistory`: the ordered history of the former interpreter at a fuel, with a breakpoint over former states.
- theorem `legacyHistory_agrees`: recursive calls, their fuel, all entry states, and the final outcome and state correspond in order, even when the breakpoint reads the historical minimum.
- theorem `legacyReplay_answer`: the breakpoint evaluator itself returns the old interpreter's erased answer, for success, failure, an exhausted budget and the first matching request.
- theorem `legacyHistory_evalFuel`: with no breakpoint, the ordered compatibility interpreter gives the production fuel evaluator's value or error and its complete final state under erasure.

**`DetachedEvaluation.lean`** (942 lines at `8483ed50`). The laws of detachment: the watermark and the detached owners,
the reads of returned callables across detached reads, the detached refusals of a captured read, a member access and a
local-only read, the exported access as the publication law over the detached context, and the context of an alias
row. The module keeps its 43 statements about captured reads, accessibility and the zero-argument access, under a new
header.

- theorem `not_detached_of_not_owner`: an activation that is no detached owner is never detached: the level of a callable another computation returned stays usable below the watermark.
- theorem `usableActivation_detached`: a detached activation is not usable.
- theorem `mem_detach_owners`: the detached owners of a detached context: the binding's chain activations and the outer owners.
- theorem `detach_detaches_recorded`: detachment detaches every activation of the binding's declaring chain recorded so far — the binding's ENCLOSING CALLS.
- theorem `detach_self`: a request made INSIDE the evaluation whose context it is — the context already detached at that watermark and owners, with an empty need tier — detaches nothing new: the context itself.
- theorem `detach_keeps_later`: an activation recorded later, and not already below the watermark, stays usable.
- theorem `detach_keeps_non_owner`: an activation of neither the binding's declaring chain nor a binding an outer detachment evaluates stays usable in the detached context, however long before the evaluation it was recorded.
- theorem `detach_never_lowers`: a nested detachment never lowers the watermark: detached stays detached.
- theorem `detach_keeps_detached`: a nested detachment keeps every detached activation detached: the owners only grow.
- theorem `detach_keeps_identity`: detachment keeps every IDENTITY of the context: its call stack, head scope and binding context.
- theorem `detach_empties_the_need_tier`: the detached context has an empty need tier.
- theorem `push_inherits_watermark`: a pushed head inherits the watermark.
- theorem `push_inherits_owners`: a pushed head inherits the detached owners.
- theorem `bindParameters_inherits_watermark`: a bound callee inherits the watermark: every binding boundary keeps it.
- theorem `returned_callable_read_admitted`: a captured read whose lexical owner's activation is no detached owner (the level of a callable a retained cell or another exported evaluation returned) uses that activation, below the watermark or not.
- theorem `captured_unavailable_detached`: the lexical owner's activation is DETACHED: the name is unbound at the site.
- theorem `enclosing_call_read_refused`: in the detached context of a binding whose declaring chain holds the activation `id`, recorded before the evaluation started, a captured read through `id` — an input of the binding's enclosing call — is unavailable.
- theorem `activation_late_refused`: an activation read that lands below a reader already admitted to the retained cell whose computation the context belongs to is the `unknownName` refusal of an unavailable parameter, in the state it started from.
- theorem `detached_owner_read_refused`: the detached case of `detached_param_read_refused`, stated on the chain: the nearest level binding the name was activated BEFORE the exported evaluation the context is inside started, and it encloses a binding being evaluated detached.
- theorem `detached_access_refused`: a local-only member one of whose required owners — found by the nearest-owner walk on the container's chain in context — has a DETACHED activation is inaccessible: the access is the existing `localOnlyProperty` refusal.
- theorem `detached_access_refused_at_depth`: `detached_access_refused` for a member whose requirements carry exact owner depths.
- theorem `exported_access_is_detached`: every request of an exported binding, read or invocation, is the publication law over the detached context with no inherited values, run while the input records serve that context's watermark.
- theorem `exported_access_is_detached_served`: when the input records already serve the request's watermark — a request made inside the evaluation it would serve — the exported access IS the publication law over the detached context, in the same state.
- theorem `detached_local_only_read_refused`: a property-style READ of a local-only binding whose key names a detached activation — the nearest activated level of its declaring chain was recorded before the watermark — is `localOnlyProperty`, in the state the read started from.
- theorem `detach_ignores_the_need_tier`: the detached context does not depend on the reader's need tier.
- theorem `aliasCellContext_exported`: an EXPORTED alias's binding cell is supplied in the detached context: its row is evaluated where an exported property is.
- theorem `aliasCellContext_local`: a local-only alias's binding cell is supplied at the watermark of its declaring level: the using context reattached at the nearest activation of the alias's declaring chain, or the using context itself when the chain has none.
- theorem `attachedLevel_le`: the watermark reattaching selects never detaches the activation.
- theorem `reattach_not_detached`: the reattached context does not detach the activation: the row of a local-only alias may use the inputs of its declaring level, whichever reader supplies it.
- theorem `reattach_attached`: a context whose watermark does not reach the activation is unchanged by reattaching at it.
- theorem `reattach_fields`: reattaching changes the watermark alone: the call stack, the need tier, the binding context, the head scope, the input record and the detached owners are the using context's.
- theorem `aliasCellContext_local_attached`: a reader whose watermark does not reach the alias's declaring level supplies a local-only alias's row in the using context, as before.

**`RuntimeAlias.lean`** (667 lines at `8483ed50`). The judged step of the alias chase.

- theorem `runtimeAliasStep_refused`: a reader that detaches an input the cell is known to have read is refused with the cell's refusal in the state the cell's establishment left, before the projection runs.

`aliasBindingCell_establishes` is restated over the row's entry (`aliasRowContext`, `aliasRowState`), and
`runtimeAliasStep_failure_propagates`, `runtimeAliasStep_absence_is_terminal` and `runtimeAliasStep_identity` without
the judgment.

**`AddressInvariantHelpers.lean`** (635 lines at `8483ed50`) and **`VerdictProvenanceHelpers.lean`** (638 lines at
`8483ed50`). The validity of the former row context.

- theorem `validCtx_aliasCellContext` (in each module): the context a binding cell's row was supplied in (`aliasCellContext`) is valid wherever the using context is.

`aliasBindingCellRecorded_spec` is restated in both for the row's entry, whose need tier is empty.

**`ParentPropertyOwnerAccess.lean`** (719 lines at `8483ed50`). Serving.

- theorem `servingDetached_runState_congr`: two evaluations that agree at every state with the entry state's activation array agree when served.

`access_runState_congr` is restated for the exported entry; its axiom pins are unchanged.

**`CacheReentrancy.lean`** (514 lines at `8483ed50`). The exported request in a detached context.

- theorem `detached_exported_runs_in_own_context`: an exported request issued from a context that is already detached, with no values and its owners served, runs the publication law in its own context.

`RunsInOwnContext` and `established_entry_read_after` are restated (`WhileRoundProduction.hitState`).

**`AliasKeyGuards.lean`** (330 lines at `8483ed50`). Detached readers of a recorded cell.

- def `readState`: a state whose sample cell read activation 3 under watermark 4, with the sample key in the table behind another row and before a duplicate.
- def `reader`: a reader's context at watermark 4 with the given detached owners.
- def `readAs`: what a reader that detaches the given owners gets from the sample alias's recorded cell.
- 2 guards (lines 240, 242): a reader that detaches the read input is refused with the alias's refusal and the channel never runs, and another reader is admitted and reads the channel.

**`HeapInsertionCellsBornGuards.lean`** (755 lines at `8483ed50`). The detached refusal of a local-only read in the
certified prefix.

- def `refusal`: the dialogue stop at a property-style read that the detached local-only refusal (`localOnlyReadRefused`) refuses.
- def `refusesLocalOnly`: whether a run ends with an innermost `localOnlyProperty` error.
- 4 guards (lines 581–584): the fixture `refusedRead` is refused with `localOnlyProperty`, stops at that refusal, reaches it inside the certified prefix, and the run `propertyThenCount` never stops there.

The fixture is renamed `exportedReadsLocal` and pinned to its value, `1`; its guard that the run is covered to its end
is kept (`finishesAvoiding`).

**Ledger citations** at `8483ed50`. The entries above identify the statements cited in each row.

- Row E-31, removed, stated the read records and the historical watermark observer over `CellInputsErasure.lean`, `CellInputsErasureReplay.lean`, `CellInputsErasureGuards.lean` and `RetainedCellReuse.lean`.
- Row R-1, removed, stated the reuse judgment of retained runtime-alias cells over `RetainedCellReuse.lean`, the R-1 parts of `DetachedEvaluation.lean` and `RuntimeAlias.lean`, and its C# tests. Its premises column also recorded the held member call (owner decision of 2026-12-05, Option A) and its evidence. That rule stays in force without detachment: every execution on the member route selects the member again in the plan's captured caller context. It is stated in `language-rules/call-by-need.md` § Generalized capture: the plan ROUTE (Operations). Its comparison stays in the generated host-parent guards (`heldPlanEvents`; until the next entry also `openReceiverHeadRepeats` and `heldPlanConsumptions`) and in `differential-observations.md` § The held plan events. No law of it was retired.
- E-22 cited the detachment laws of `DetachedEvaluation.lean` and `aliasCellContext_exported`, `aliasCellContext_local`.
- E-4 cited `detached_exported_runs_in_own_context`.
- E-36 cited the detached-reader guards of `AliasKeyGuards.lean`.
- § Frozen proof layers listed `CellInputsErasure.lean` and `CellInputsErasureReplay.lean` (E-31).

**Restated, nothing retired.** These laws unfolded a changed definition and are restated mechanically over the four
arms (no new proof development was needed): `WhileRoundProduction` (`hitState`, `hitState_local`, `hitState_exported`,
`property_cache_hit_production`, `exported_publication_reused`, `local_publication_reused`), `InnerPropertyLifetime`,
`OwnerContextStability` (`activation_property_step`), `EvaluatorCacheLaws` (`aliasBindingCellRecordedForm`,
`aliasBindingCellRecorded_eq`, `pres_aliasBindingCellRecorded`), `AddressInvariantBodies` and `VerdictProvenanceBodies`
(`evalZeroArgPropertyAccessCounted_sound`), `EvaluatorInstallation` (`alias_value_installs`, `user_supply_binds`),
`MemberStability` (`navKept_property_step`), `ActivationChainMinting` (`CachedHop.next` over the cell's projection, with
the new `projected_minted`), `ActivationChainDialogues` (`chase_alias_dialogue_minted`, `alias_value_dialogue_minted`),
`HeapInsertionCellsBorn` and `HeapInsertionCellsBornBodies` (`runtimeStep_bsound`, `zeroSupplyOutput_bsound`,
`evalZeroArgPropertyAccessCounted_keeps`) and `NavigationPilot` (`pilot_resolveAliasChase`
and `pilot_evalNeedUserSupply` ask the recursive calls' preconditions where they asked the judged reuse). Guards that
are the only check of a live behavior are kept and re-pinned to the outcomes measured for the decided rule: in
`NavigationSourceDomainGuards.lean`, the host-built copies that the model refuses answer inside the owner's call (`5`,
`7`) and the admitted two-provider controls reach the ambiguity, while an outside read stays refused at `Lib.Sub`; in
`CoreTests`, the counters of eight modules and the generated `LanguageSpecCases.lean` and `HostParentDifferential.lean`.

### 2026-12-13: the bookkeeping of detached evaluation

Retired by the change that removes what the owner's decision of 2026-12-12 (option B with B1 (ii) and B2) left inert,
over `96fdabb3`: 221 theorems, 104 definitions, 1,260 guards and one axiom pin. The entry above kept the
definitions it names as inert bookkeeping (`EvalCtx.detach`, `CellInputs`, `judgeRetainedCellReuse`, `servingDetached`,
`reuseRetainedCell`, `aliasCellContext`) until their removal. This change removes them with every field, note and
record step they fed, the `open` walk's admission evidence and the reasons `LocalOnlyReason.namedAliasReuse` and
`unnamedAliasReuse`. No evaluation changes: the change removes no branch that a run of `96fdabb3` took with an
effect on its outcome, and the replays before and after it agree on every recorded outcome, tick, draw, step,
checkpoint and charge (43,532 C# records on three routes, 8,608 Lean programs). The one recorded difference is C#'s
test-only count of alias-chase work in HP-31b and HP-31c, which falls: a retained cell's computation no longer
bypasses the pure alias memos to repeat its input record (`AliasMemoDetached`). The frozen E-30 layer read the
watermark of detached evaluation through its former gate, so it breaks and goes (§ Frozen proof layers, point 2).
A claim about the live definitions that stood among the retired ones is kept and restated where its statement
named a removed premise or type; such a claim is not retired and not counted. The note under the module lists
below names the restated claims. Where a retired law stood for a live one under the same statement, the entry names
the live one.

**`KatLang.lean`** (19,683 lines at `96fdabb3`). Detachment, the input records of retained cells, the notes, the
`open` admissions and the two reasons.

- field `EvalCtx.detachedBefore`: the activation watermark of the innermost exported evaluation a context was inside (zero in every context since 2026-12-12).
- field `EvalCtx.outerDetached`: the watermarks a context was under before each exported evaluation raised its own.
- field `EvalCtx.detachedOwners`: the activations of the levels enclosing a binding whose detached evaluation a context was inside.
- field `EvalCtx.inputRecord`: the retained cell whose computation a context belonged to, which a read inside it was noted on.
- field `EvalState.cellInputs`: the input records of the retained runtime-alias binding cells and the detached owners being served.
- constructor `LocalOnlyReason.unnamedAliasReuse`: the reason of a refused reuse of the retained binding of an alias with no property of its own (not given since 2026-12-12).
- constructor `LocalOnlyReason.namedAliasReuse`: the reason of a refused reuse of the retained binding of an alias with a property of its own (not given since 2026-12-12).
- structure `CellInputs`: the input record of one retained binding cell: its watermark, the reads below it, its refusal, its admitted readers and the records it forwarded reads to.
- structure `CellRecords`: the input records of a run by cell address, with the activations of the detached evaluations being served.
- def `EvalCtx.isDetached`: an activation is detached in a context when it lies below the watermark and is one of the detached owners.
- def `EvalCtx.servingOwners`: the activations a reader detached.
- theorem `EvalCtx.servingOwners_contains`: an activation is among a context's serving owners exactly when it is detached there.
- def `EvalCtx.usableActivation`: an owner level's activation can supply an input when the level is activated and the activation is not detached.
- def `EvalCtx.detach`: the detached context of an exported evaluation: no inherited need tier, the watermark raised, the binding's enclosing activations added to the detached owners.
- def `EvalCtx.attachedLevel`: the first watermark of a context that does not detach an activation.
- def `EvalCtx.reattach`: a context under the watermark in force when an activation was recorded.
- def `EvalCtx.forExposure`: the context and values a zero-argument calculation ran in: detached with no values for an exported binding, the reader's otherwise.
- def `CellInputs.note`: a record with one more read, kept once in first-read order when it lies below the watermark.
- def `CellInputs.dependsBelow`: the watermark observer: some recorded read lies below a reader's watermark.
- def `CellInputs.dependsFor`: a reader detaches one of the recorded reads.
- def `CellInputs.refusalFor`: the observer's refusal: the cell's own refusal when a recorded read lies below the watermark.
- def `cellInputsAt?`: the input record of the cell at an address.
- def `noteCellInputsAtOne`: the records with a read noted on one cell's record alone.
- def `noteForwarded`: a read noted on a cell's record and, within a fuel, on every record it forwards to while it is an input there.
- def `noteCellInputsAt`: the records with a read noted on a cell's record and forwarded.
- def `lateRefusedFrom`: a read noted at a cell is, within a fuel, an input of a cell that admitted a reader detaching it.
- def `CellRecords.lateRefused`: the late refusal: a served detached evaluation and an admitted reader both detach the read's activation.
- def `cellInputsStep`: a step of the input records: refused in the state it started from, or the records rewritten and nothing else.
- theorem `cellInputsStep_run`: the run of a step of the input records.
- theorem `cellInputsStep_outcome`: a step's two outcomes: refused in the starting state, or the input records rewritten.
- def `CellRecords.note`: the note on the records: refused late, or recorded on the cell's record and on those it is an input of.
- def `CellRecords.noteReads`: all reads of one admitted access recorded, or the access refused before any is.
- def `EvalState.lateRefusedFor`: whether the note of a read in a context is refused in a state.
- theorem `EvalState.lateRefusedFor_unmarked`: outside every retained cell's computation no read is refused late.
- theorem `EvalState.lateRefusedFor_unserved`: no read is refused late while no detached evaluation is served.
- def `noteCellInput`: the one writer of the reads: an input read noted on the record of the cell a context belongs to.
- def `EvalState.noteInput`: the state the note leaves.
- theorem `noteCellInput_run`: the run of the note: the refusal in the starting state, or the noted state.
- theorem `noteCellInput_run_of_admitted`: the note when it is not refused.
- theorem `noteCellInput_outcome`: the note's two outcomes: refused in the starting state, or written to the input records.
- theorem `EvalState.noteInput_unmarked`: outside every retained cell's computation the note leaves the state unchanged.
- theorem `EvalState.noteInput_eq`: the note writes the input records and nothing else.
- theorem `EvalState.noteInput_needs`: the note keeps the heap.
- theorem `EvalState.noteInput_zeroArgPropertyCache`: the note keeps the property cache.
- theorem `EvalState.noteInput_activeZeroArgProperties`: the note keeps the active keys.
- theorem `EvalState.noteInput_nextBindingContext`: the note keeps the binding-context counter.
- theorem `EvalState.noteInput_lexicalActivations`: the note keeps the activation array.
- theorem `EvalState.noteInput_nextRuntimeDeclaration`: the note keeps the runtime-declaration counter.
- theorem `EvalState.noteInput_aliasCells`: the note keeps the alias cells.
- theorem `EvalState.noteInput_tickCounter`: the note keeps the tick counter.
- theorem `EvalState.noteInput_serving`: the note keeps the served owners.
- def `servingDetached`: an evaluation run while the input records serve more detached owners, restored when it completes.
- def `noteMemberAccess`: an admitted member access inside a retained cell's computation notes the owner activations of its evidence.
- theorem `noteMemberAccess_unmarked`: outside every retained cell's computation the member access's note is no step.
- structure `OpenAdmission`: one admitted `open`-target step: the activations its access used and the refusal it would report.
- def `openAdmissionOf`: the admission an admitted access reports: none when it used no activation.
- def `noteOpenAdmission`: the input read of an admitted `open`-target step that a consumed selection depended on.
- theorem `noteOpenAdmission_unmarked`: outside every retained cell's computation the target step's note is no step.
- def `chainActivations`: the activations of the activated levels of a declaring chain, innermost first: the enclosing calls of a binding.
- def `localOnlyReadRefused`: a property-style read of a local-only binding is refused when its key's activation is detached.
- def `detachedReadDescription`: the object description of a refused detached read's report.
- def `noteLocalOnlyRead`: the input read of an admitted property-style read of a local-only binding.
- def `OpenAdmission.underOpen`: an admission's refusal under its `open`'s frame.
- def `noteOpenAccess`: the input reads of a selection an `open` provided: the target admissions, then the provided member's.
- theorem `noteOpenAdmissions_unmarked`: outside every retained cell's computation the target admissions' notes are no step.
- theorem `noteOpenAccess_unmarked`: outside every retained cell's computation a selection's notes are no step.
- def `lookupLexicalPropertyNoted`: the lexical selection an evaluation consumes: `lookupLexicalPropertyRaw` followed by its input reads (the evaluator reads `lookupLexicalPropertyRaw` now).
- theorem `lookupLexicalPropertyNoted_unmarked`: outside every retained cell's computation the noted lookup is the raw one.
- def `aliasCellContext`: the context a binding cell's row ran in: detached for an exported alias, at its declaring watermark for a local-only one.
- def `aliasReuseRefusal`: what a detached reuse of an alias's binding cell reports: its own name and exposure with a reuse reason.
- def `recordCellInputs`: opens the input record of a retained binding cell.
- def `CellInputs.admit`: a record with a reader's detached owners and its forwarding added.
- def `admitReaderAt`: the records with a reader admitted at a cell.
- def `CellRecords.admit`: the judgment of a reuse on the records.
- def `judgeRetainedCellReuse`: the judgment of a retained cell's reuse by a reader, before its channel runs.
- def `reuseRetainedCell`: the reuse of a retained cell: judged, then its channel run serving the reader.
- theorem `servingDetached_runState`: the run of a served evaluation: the evaluation from the entry state with the served owners extended, then restored.
- theorem `servingDetached_complete`: a completed served evaluation is the evaluation up to the input records.

**`DetachedEvaluation.lean`** (592 lines at `96fdabb3`). The watermark and the detached owners, the usable-activation
test, and the local-only read's note.

- theorem `isDetached_iff`: an activation is detached exactly when it lies below the watermark and is a detached owner.
- theorem `isDetached_lt`: a detached activation lies below the watermark.
- theorem `not_detached_of_le`: at or above the watermark an activation is not detached, whatever the owners.
- theorem `nothing_detached_by_default`: at the default watermark no activation is detached.
- theorem `usableActivation_attached`: at the default watermark the usable-activation test is `Option.isSome`.
- theorem `usableActivation_isSome`: a usable activation exists.
- theorem `captured_activation_of_usable`: an activated lexical owner whose activation is usable gives the captured read its activation.
- theorem `memberAccessible_attached`: at the default watermark the accessibility law tests activation alone.
- theorem `noteLocalOnlyRead_unmarked`: outside every retained cell's computation the local-only read's note is no step.
- theorem `local_only_access_is_attached_unmarked`: an admitted local-only request outside every retained cell's computation is the publication law in its own context.
- theorem `noteLocalOnlyRead_run`: the note writes the input records only, or is the read's refusal in the starting state.
- theorem `note_then_publication`: the local-only arm is the publication law run from the state the note left.
- theorem `nothing_refused_by_default`: the up-front refusal test of a local-only read answers no at the default watermark.
- theorem `local_only_access_attached_by_default`: at the default watermark, outside every retained cell's computation, every local-only request is the publication law in its own context.

**`MemberAdmission.lean`** (374 lines at `96fdabb3`). The frozen E-30 layer: the former gate and evidence, and the
admission's equality with them. Its refusal corners for an unusable owner stood for an owner that is detached or
never activated; the never-activated half is restated (below).

- def `legacyMemberAccessible?`: the former member-accessibility law, verbatim.
- def `legacyMemberAccessActivations`: the former second owner resolution: the activation serials an admitted access used.
- theorem `usable_isSome`: a usable activation exists.
- theorem `mapM_gate`: an `Option` traversal whose step succeeds exactly where a gate holds is that gate guarding a `filterMap`.
- theorem `admitMember?_eq_legacy`: the admission is the former gate guarding the former evidence, on every input.
- theorem `memberAccessible?_eq_legacy`: the verdict is the former gate, on every input.
- theorem `admitMember?_eq_none_iff`: the admission refuses exactly where the former gate did.
- theorem `admitMember?_eq_some_iff`: the admission admits with `reads` exactly where the former gate admitted with that evidence.
- theorem `admitMember?_evidence`: on success the evidence is the former activation list.
- theorem `admit_unusable_at_depth`: a positioned requirement whose owner activation is not usable refuses the access.
- theorem `admit_unusable_names`: a required name whose nearest owner's activation is not usable refuses the access.
- theorem `detached_unusable`: a detached owner activation is unusable.
- theorem `unactivated_unusable`: an owner that was never activated is unusable.

**`MemberAdmissionGuards.lean`** (142 lines at `96fdabb3`). The detached sites and the former definitions.

- def `agrees`: the admission and the former gate guarding the former evidence agree on an input.
- 4 guards (lines 94, 95, 97, 98): a site whose watermark detaches the owner's activation refuses, and one whose watermark or owners do not admits with the evidence.
- 2 guards (lines 113, 114): the former evidence of a site with a watermark and of an inner owner.
- 1 guard (line 116): the admission agrees with the former definitions on every guarded input.

**`MemberAdmissionSites.lean`** (module removed, 393 lines at `96fdabb3`). The consumers' frozen equations: the former
recording step, the former `open` lookup and noted lookup, and the evidence every selection carried.

- def `legacyNoteMemberAccess`: the former recording step, which resolved the owners again.
- def `legacyOpenAdmissionOf`: the former report of an admitted target step.
- theorem `noteMemberAccess_legacy`: recording the evidence is the former recording step.
- theorem `openAdmissionOf_legacy`: reporting the evidence is the former report.
- theorem `evalM_ext`: two computations with the same run from every state are equal.
- theorem `bind_congr`: binding equal continuations gives equal computations.
- theorem `selectDotEdge_member_evidence`: a selected member carries exactly the former evidence of its admission (restated over the admission itself in `MemberAdmission.lean`).
- def `legacyLookupOpenProperties`: the former `open` lookup of one level.
- theorem `lookupOpenProperties_eq_legacy`: the `open` lookup of one level is the former one.
- def `Post`: every value a computation completes with satisfies a predicate.
- theorem `post_pure`: `Post` of a value that satisfies the predicate.
- theorem `post_error`: `Post` of a failed computation.
- theorem `post_throw`: `Post` of a throw.
- theorem `post_bind`: `Post` through a bind.
- theorem `bind_congr_post`: binding continuations that agree on every completed value.
- def `OpenEvidence`: a selection's reported `open` admission carries the former evidence of the provided member in a context.
- theorem `openEvidence_with_admissions`: attaching the levels' target admissions keeps the evidence.
- theorem `openEvidence_of_none`: a selection without an `open` admission has the evidence vacuously.
- theorem `lookupOpenProperties_evidence`: one level's `open` lookup reports the provided member's evidence.
- theorem `lookupOpenPropertiesInParentChain_evidence`: the parent chain's `open` lookups report it.
- theorem `lookupOpenPropertiesInChain_evidence`: the chain's `open` lookup reports it.
- theorem `lookupInParentsStructuralProperty_openAccess`: a structural parent-chain hit carries no `open` admission.
- theorem `lookupLexicalPropertyRaw_evidence`: every selection of the lexical lookup carries the former evidence.
- def `legacyNoteOpenAccess`: the former consumer of a selection, which resolved the provided member's owners again.
- theorem `noteOpenAccess_eq_legacy`: on a selection with the evidence, the consumer is the former one.
- def `legacyLookupLexicalPropertyNoted`: the former noted lexical lookup.
- theorem `lookupLexicalPropertyNoted_eq_legacy`: the noted lexical lookup is the former one.

**`MemberSettled.lean`** (709 lines at `96fdabb3`).

- theorem `lookup_admissions_everywhere`: a selection carries the same admitted `open`-target steps in every state (the lookup stays state-free: `sf_lookupLexicalPropertyRaw`).

**`MemberStability.lean`** (1,077 lines at `96fdabb3`). The captured lookup's note and late refusal.

- def `capturedState`: the state the captured lookup left: the note of the read inside a retained cell's computation.
- theorem `capturedState_needs`: that state keeps the heap.
- theorem `capturedState_lexicalActivations`: that state keeps the activations.
- def `capturedLate`: the captured lookup is refused late.
- theorem `capturedLate_unmarked`: outside every retained cell's computation it is not refused late.
- theorem `captured_run_general`: the captured lookup in every context: one record of the activation array, in the state its note left, unless refused late.
- theorem `projectParameterWith_late`: a lookup refused late refuses the callable projection, in the starting state.
- theorem `projectParameterWith_run_general`: the callable projection in every context, from the state the lookup's note left.

**`NavigationContract.lean`** (834 lines at `96fdabb3`).

- def `ParamRowUsable`: the activation of a parameter row's nearest binder is not detached in the chasing context.
- theorem `paramRowUsable_attached`: at the default watermark every parameter row's owner is usable.

**`NavigationReread.lean`** (1,033 lines at `96fdabb3`).

- def `chaseQuiet`: a runtime chase step is quiet: it judges no reader.
- theorem `chaseQuiet_alias`: an alias chase is quiet.

**`NeedControl.lean`** (1,117 lines at `96fdabb3`).

- theorem `Allocation.captured_outcome_unmarked`: outside every retained cell's computation the captured lookup reads the state only.

**`ParentPropertyOwnerAccess.lean`** (709 lines at `96fdabb3`).

- theorem `noteLocalOnlyRead_activations`: a local-only read's note keeps the activation array.

**`WhileRoundProduction.lean`** (1,163 lines at `96fdabb3`).

- theorem `exported_read_admitted`: an exported binding's read never answers the up-front refusal test of a local-only read.

**`InvocationPlan.lean`** (1,710 lines at `96fdabb3`).

- theorem `withPlan_noteInput`: the plan write commutes with the input records' note.

**`PlanConservativity.lean`** (996 lines at `96fdabb3`).

- theorem `keeps_of_inputsOnly`: a computation that writes nothing but the input records keeps every `P` such a write keeps.

**`HeapAddressValidity.lean`** (1,073 lines at `96fdabb3`).

- theorem `Sound.of_inputsOnly`: a computation that writes no state but the input records keeps heap and activations.
- theorem `StateValid.of_inputsOnly`: a state that differs from a valid one in its input records only is valid.

**`AddressInvariant.lean`** (1,119 lines at `96fdabb3`) and **`VerdictProvenance.lean`** (1,320 lines at `96fdabb3`), each:

- theorem `Inv.of_inputsOnly`: a state that differs from an `Inv` state in its input records only is an `Inv` state.
- theorem `SoundI.of_inputsOnly`: a computation that writes no state but the input records keeps the contract.
- theorem `SoundI.servingDetached`: a served evaluation keeps the evaluation's contract.

**`AddressInvariantSpecs.lean`** (852 lines at `96fdabb3`), **`VerdictProvenanceSpecs.lean`** (1,070 lines at
`96fdabb3`) and **`BornPassWrites.lean`** (329 lines at `96fdabb3`), each: the contract of every step of the input
records (no address, verdict or born cell is stored there).

- theorem `cellInputsStep_spec`: a step of the input records keeps the contract.
- theorem `noteCellInput_spec`: an input read's note keeps it.
- theorem `recordCellInputs_spec`: opening a record keeps it.
- theorem `noteLocalOnlyRead_spec`: a local-only read's note keeps it.
- theorem `noteMemberAccess_spec`: a member access's note keeps it.
- theorem `noteOpenAdmission_spec`: an `open`-target step's note keeps it.
- theorem `judgeRetainedCellReuse_spec`: the judgment of a reuse keeps it.

**`BornPassTriple.lean`** (1,523 lines at `96fdabb3`).

- theorem `CSound.of_inputsOnly`: a computation that writes no state but the input records is born-pass sound.
- instance `Val OpenAdmission`: an admission holds no address.
- theorem `val_admission`: an admission's value is address-free.

**`BornPassBounds.lean`** (296 lines at `96fdabb3`).

- theorem `lookupNoted_spec`: the noted lexical lookup's selection is bounded (the raw lookup's is: `lookupRaw_spec`).

**`CanonicalValues.lean`** (981 lines at `96fdabb3`) and **`CanonicalValuesTactic.lean`** (687 lines at `96fdabb3`).

- theorem `CSound.cellInputsStep`: a step of the input records holds no value.
- theorem `CSound.servingDetached`: a served evaluation keeps the evaluation's canonical results.
- theorem `CSound.servingDetached_canon`: the same, for the tactic's `canon` postcondition.
- theorem `CSound.cellInputsStep_canon`: a step of the input records, for the tactic's `canon` postcondition.

**`EvaluatorCacheLaws.lean`** (1,980 lines at `96fdabb3`). The preservation laws of the record steps.

- theorem `pres_cellInputsStep`: a step of the input records keeps every field a write-framed relation reads.
- theorem `presAt_cellInputsStep`: the same from a fixed entry state.
- theorem `pres_noteCellInput`: an input read's note keeps them.
- theorem `pres_noteMemberAccess`: a member access's note keeps them.
- theorem `pres_noteOpenAdmission`: an `open`-target step's note keeps them.
- theorem `pres_judgeRetainedCellReuse`: the judgment of a reuse keeps them.
- theorem `pres_recordCellInputs`: opening a record keeps them.
- theorem `pres_noteLocalOnlyRead`: a local-only read's note keeps them.
- theorem `pres_servingDetached`: serving keeps what the evaluation keeps.
- theorem `pres_servingDetached_field`: serving keeps a relation that reads only the property cache and the owner set.
- theorem `pres_reuseRetainedCell`: a reuse keeps what its channel keeps.

**`EvaluatorDiscipline.lean`** (1,344 lines at `96fdabb3`), **`EvaluatorMemoLinks.lean`** (2,042 lines at
`96fdabb3`), **`PlanActiveCells.lean`** (1,837 lines at `96fdabb3`), **`HeapInsertionCalleeRecords.lean`** (1,986 lines
at `96fdabb3`) and the generated **`EvaluatorPublications.lean`** (1,897 lines at `96fdabb3`), each: its discipline
(`disciplined_`, `linkDisc_`, `actDisc_`, `disc_`, `pubDisc_`) for the record steps, with the fixed-entry form
(`discAt_`, `linkAt_`, `actAt_`, `at_`, `pubAt_`) of the first, and the tactics' arms for them.

- theorem `…_cellInputsStep`: a step of the input records keeps the discipline.
- theorem `…At_cellInputsStep` (`at_cellInputsStep` in `HeapInsertionCalleeRecords.lean`): the same from a fixed entry state.
- theorem `…_noteCellInput`: an input read's note keeps it.
- theorem `…_noteMemberAccess`: a member access's note keeps it.
- theorem `…_noteOpenAdmission`: an `open`-target step's note keeps it.
- theorem `…_judgeRetainedCellReuse`: the judgment of a reuse keeps it.

**`HeapInsertionBinderExits.lean`** (1,525 lines at `96fdabb3`). The probe's notes under the insertion.

- def `CellInputsBlind`: a predicate does not constrain the input records.
- theorem `lateRefusedFor_embed`: the embedding keeps the input records, and a shifted context names the same record.
- theorem `embed_noteInput`: the embedding commutes with the note.
- theorem `sim_cellInputsStep`: a step of the input records is its own simulation under a blind predicate.
- theorem `sim_noteCellInput`: an input read's note is the same note on both sides.
- theorem `noteMemberAccess_shift`: a member access's note in a shifted context.
- theorem `noteOpenAccess_shift`: a selection's notes in a shifted context.
- theorem `sim_noteMemberAccess`: a member access's note simulates itself.
- theorem `sim_noteOpenAdmissions`: the target admissions' notes simulate themselves.
- theorem `sim_noteOpenAccess`: a selection's notes simulate themselves.
- theorem `sim_lookupLexicalPropertyNoted`: the noted selection of a name head on a shifted context: the same binding and notes (replaced by `sim_lookupLexicalPropertyRaw`).


**`HeapInsertionConsumerBodies.lean`** (1,144 lines at `96fdabb3`) and **`PlanConservativityAdmissible.lean`** (746 lines
at `96fdabb3`).

- field `WriteClosed.inputs`: the bodies' predicate survives any write of the input records.
- field `FormAdmissible.inputs`: supply formation's predicate survives the input-record writes of its parameter lookups.

**`HeapInsertionInvariant.lean`** (977 lines at `96fdabb3`).

- theorem `cellInputsBlind_framed`: the frame invariant does not constrain the input records.

**`HeapInsertionProbeSettles.lean`** (2,031 lines at `96fdabb3`).

- theorem `okPost_lookupLexicalPropertyNoted`: the noted lookup's selection is bounded (the raw lookup's is: `okPost_lookupLexicalPropertyRaw`).
- theorem `inert_cellInputsStep`: a step of the input records is inert.
- theorem `inert_noteCellInput`: an input read's note is inert.
- theorem `inert_noteMemberAccess`: a member access's note is inert.
- theorem `inert_noteOpenAccess`: a selection's notes are inert.
- theorem `inert_lookupLexicalPropertyNoted`: the noted lookup is inert.

**`HeapInsertionCellsBorn.lean`** (2,024 lines at `96fdabb3`).

- theorem `Reached.of_inputsOnly`: a state that differs from a reached one in its input records only is reached.
- theorem `grows_of_inputsOnly`: such a state grows from the reached one.
- theorem `bsound_inputsOnly`: an operation that writes nothing but the input records keeps the state reached.
- theorem `cellInputsStep_bsound`: a step of the input records keeps the state reached.
- theorem `noteMemberAccess_bsound`: a member access's note keeps it reached.

**`HeapInsertionCellsBornLookup.lean`** (198 lines at `96fdabb3`).

- theorem `noteOpenAccess_bsound`: the notes of an `open` route write the input records only.
- theorem `lookupNoted_bsound`: the noted lookup from a bounded head keeps the state reached and bounds the selection (replaced by `lookupRaw_bsound`).

**`HeapInsertionCellsBornBodies.lean`** (2,695 lines at `96fdabb3`).

- theorem `serving_bsound`: the channel's bounded result survives the restoration of the reader's served owners.
- theorem `reuse_bsound`: a reuse keeps the bounds its channel keeps.
- theorem `detach_bnd`: the detached context of an exported evaluation keeps the reader's call stack and head scope.

**`HeapInsertionCellsBornGuards.lean`** (743 lines at `96fdabb3`).

- axiom pin (line 683): `lookupNoted_bsound` (the pin of `lookupRaw_bsound` replaces it).

**`ActivationChainMinting.lean`** (2,009 lines at `96fdabb3`).

- theorem `reuse_projected_minted`: a successful reuse of a published identity in a described heap reads exactly that identity (the cell's own read is `projected_minted`).

**`ActivationChainDialogues.lean`** (2,467 lines at `96fdabb3`).

- theorem `dPost_lookupLexicalPropertyNoted`: the noted lookup's dialogue postcondition (the raw lookup's is `dPost_lookupLexicalPropertyRaw`).
- theorem `lookupNoted_msound`: the noted lexical selection keeps the world and selects a minted binding (replaced by `lookupRaw_msound`).

**`MemberBridgeSourceAliases.lean`** (671 lines), **`MemberBridgeSourceInstances.lean`** (974 lines),
**`MemberBridgeSourceParameters.lean`** (685 lines), **`MemberBridgeSourcePaths.lean`** (839 lines) and the generated
**`MemberRereadInstances.lean`** (1,988 lines) and **`PublishedCallableInstances.lean`** (648 lines), at
`96fdabb3`: one theorem per instance.

- theorem `input_free` (in `PathRefEmpty`, `RuntimeEmpty`, `RuntimeSpreadOne`, `RuntimeNamedOrdinary`; `RefEmpty`, `RefSpreadNone`, `RefSpreadOne`, `RefSpreadFails`, `RefOrdinary`; `ParamEmpty`, `ParamRefSpreadNone`, `ParamPathEmpty`, `ParamSpreadFails`; `OpenEmpty`, `OpenSpreadNone`, `NestedEmpty`, `NestedSpreadOne`, `NestedSpreadFails`; `RuntimeSpreadNone`, `RuntimeSpreadFails`, `RuntimeNamedSpreadOne`, `RuntimeNamedSpreadFails`, `PathRefSpreadNone`, `PathRefSpreadOne`, `PathRefSpreadFails`, `PathRefOrdinary`; `LinkParam`, `LinkAncestor`, `LinkForwardedPath`): the plan's context is outside every retained cell's computation.

**`CoreTests/PropertyCachePublication.lean`** (310 lines at `96fdabb3`). A retained read after its reader returned.

- def `retainedReadAfterReaderReturned`: input records whose cell admitted a reader detaching one activation.
- 5 guards (lines 293, 294, 296, 297, 298): a read through the detached activation is refused late only while it is served, and a read through another is not.
- 2 guards (lines 301, 304): the note of an admitted access is refused while served, and otherwise recorded as a read the reader detaches.

**`LanguageSpecCases.lean`** (5,024 lines) and **`SemanticExplorerCases.lean`** (17,614 lines), generated, at `96fdabb3`.

- 3 guards each (lines 211, 213, 214 and 204, 206, 207): the shared payload of a local-only refusal ends with the reason `unnamedAliasReuse` or `namedAliasReuse`.

**`CoreTests/HostParentDifferential.lean`** (8,385 lines at `96fdabb3`), generated. The traces of `open` selections
that retained cells consumed (former row R-1), which read `EvalCtx.inputRecord` and the admission evidence, and their
admission checks. Their C# side (`OpenConsumptionTrace`, `OpenSelectionObservations`) is removed with them.

- 31 definitions (lines 654–1234, 1522, 1542): `openExposureText`, `openFrameOf`, `openStepObservation`, `openRecordName`, `openConsumptionOf?`, `openConsumptionObservations`, `openReceiverConsumptionObservations`, `openCarrierLookup`, `openSuppliedAt`, `openNameValueRead`, `nameReceiverReachedValue`, `openInvocationReceiverConsumptionObservations`, `openReceiverHeadConsumptionObservations`, `openInsertRead`, `openReadRank`, `openReadsText`, `openTrace`, `openConsumptions`, `openReceiverConsumptions`, `openInvocationReceiverConsumptions`, `openReceiverHeadConsumptions`, `openReceiverHeadRepeats`, `openDemandOrder`, `openPlainCallCells`, `openPlainRouteCells`, `openPlainCallConsumptions`, `openPlainRouteConsumptions`, `openInvokeExecutions`, `openInvokeCalleeConsumptions`, `heldPlanEvidence?`, `heldPlanConsumptions`: the consumed selections of a run, per site, in their order, with the evidence of each.
- structure `OpenStepObservation`: one admitted target step as a trace writes it.
- structure `OpenConsumptionObservation`: one consumed selection as a trace writes it.
- 1,240 guards grouped by trace: `openInvocationReceiverConsumptions` (155), `openReceiverHeadRepeats` (153), `openReceiverHeadConsumptions` (153), `openConsumptions` (153), `openInvokeCalleeConsumptions` (150), `openReceiverConsumptions` (149), `openPlainRouteConsumptions` (149), `openPlainCallConsumptions` (148), `heldPlanConsumptions` (30). Each line begins with `#guard <trace> ` in the module at `96fdabb3`.

**Ledger citations** at `96fdabb3`. The entries above identify the statements cited in each row.

- E-4 and E-12 kept the premise `localOnlyReadRefused … = false` and cited `nothing_refused_by_default` and `EvalCtx.detach`.
- E-22 cited the detachment laws of `DetachedEvaluation.lean` above, `ParamRowUsable`, `paramRowUsable_attached`, the inert definitions it still consulted, and C# `Evaluator.DetachedEvaluation`.
- E-30 stated the admission over the frozen layer (`MemberAdmission.lean`, `MemberAdmissionSites.lean`) and cited the notes and `OpenAdmission`.
- E-37 cited `lookupLexicalPropertyNoted`.
- § E-18.9 cited `ParamRowUsable`, `paramRowUsable_attached` and `chaseQuiet`.
- § E-18.11 cited `CellInputsBlind`, `cellInputsBlind_framed`, `noteOpenAccess_bsound` and `lookupNoted_bsound`.
- § Frozen proof layers listed `MemberAdmission.lean` and `MemberAdmissionSites.lean` (E-30).
- The entry for row R-1 above names `openReceiverHeadRepeats` and `heldPlanConsumptions` among the guards that keep the held member call's comparison. They read the input records and go here; the comparison stays in `heldPlanEvents` and in C# `HeldMemberCallExecutionTests`.

**Restated, nothing retired.** These claims are about live definitions and named a removed premise, field or type; each
is restated without it, with no new proof development. The `open` walk returns its result alone, so the laws of
`openNavigateWith`, `openStructure`, `resolveAlgForOpen`, `resolveOpen`, `resolveAllOpens` and the `lookupOpenProperties`
family are restated over it in every discipline (`pres_`, `disc_`, `link_`, `pub_`, `act_`, `cr_`, `sf_`, `okPost_`,
`gPost_`, `dPost_`, the helpers' `openNavigateWith_aux` and `openNavigateWith_canon`), with `openNavigate_shift`,
`sim_aliasStepNavigate`, `keepsNF_aliasStepNavigate`, `carrier_is_its_own_open_namespace` and
`RuntimeAlias.runtime_reference_opens_itself`. The raw lexical lookup replaces the noted one where a statement named
it (`ParentPropertyOwnerAccess`: `lexical_parent_selection`, `staticPathSelect_name`, and `lookup_owner_fields`
without its `openAccess` conjunct; `WholeAlgorithmTransport`: `static_name_step_is_the_lexical_selection`,
`written_carrier_projects_the_carrier`). The premise `ctx.inputRecord = none` (`hq`, `input_free`) is gone from the
member bridges and the navigation laws (`MemberSettled`, `MemberStability`, `NavigationSettled`, `NavigationContract`,
`NavigationReread`, `NavigationPilot`, `NavigationRelational`, `NavigationAdmission`, `PlanRouteBridge`,
`PublishedCallableNormal`, `InvocationRoute`, `EvaluatorInstallation.dot_member_read_installs`,
`WholeAlgorithmTransport`, `MemberBridgeSourceInstances.flight_member`), and from the algorithm bridges and their
instances (`PlanAlgorithmBridge`, `HeapInsertionInvariant`, `HeapInsertionPrivatePathsBridge`,
`HeapInsertionPrivatePathsReplies`). The premise
`CellInputsBlind P` (`hci`, `hprobe`) is gone from `HeapInsertionBinderExits` (`sim_capturedParameterActivation`,
`sim_parameterNeedAddress`, `sim_retainedSliceWith`, `sim_body`, `sim_body_exact`, `bind_bodyInsertedAt`,
`bind_bodyInsertedAt_settles`), `HeapInsertionConsumerExits` (`collection_bodyInsertedAt`, `consumer_after_bind`),
`HeapInsertionConsumerBodies` (`consumer_after_bodies`, the field `WriteClosed.inputs`) and `HeapInsertionProbeSettles`
(`bind_bodyInsertedAt_born`, `bind_bodyInsertedAt_production`). The premise `localOnlyReadRefused … = false` is gone
from `CacheReentrancy` (`local_only_runs_in_own_context`, `established_entry_read_after`), `OwnerContextStability`
(the eleven laws of the local entry), `WhileRoundProduction` (`property_cache_hit_production`, `local_publication_reused`)
and `DetachedEvaluation.local_only_access_is_attached`; the not-detached conjunct from
`DetachedEvaluation.captured_activation` and `captured_activation_inv`; the late-refusal premise from
`activation_reads_the_record` and `available_transport_is_lazy`. The states that a note left are the states themselves
in `AlgorithmProjection` (`activation_read`, `supply_shape`), `HeapAddressValidity` (`captured_run`, `slice_run`),
`InvocationPlan` (`captured_readonly`, `captured_state`, `parameter_address_readonly`, `spread_slice_readonly`,
`supply_cases`) and `NeedControl.captured_outcome`. The premises on the removed `EvalCtx` fields are gone from
`RecursiveMapWholeRead` (`enterF`, `preparedF`, `fCall`), and `BornPassWrites` (`bnd_ctx_mk`, `validCtx_mk`) states
the context's five fields. `MemberAdmission.lean` keeps the admission's live laws, restated
without the former definitions: the evidence's shape (`admitMember?_evidence_length`, with the new
`admitMember?_step_positions`, `admitMember?_step_names` and `mapM_isSome_of_mem`), `selectDotEdge_member_evidence`
(moved from `MemberAdmissionSites.lean`) and the corners, an owner never activated now `admit_unactivated_at_depth` and
`admit_unactivated_names`; `MemberAdmissionGuards.lean` keeps its 13 guards over a site with no watermark (`site`).
`ParentPropertyLookupGuards.lean` keeps three guards without their `openAccess` and `openAdmissions` conjuncts,
`OpenStructureHeadCheck.lean` its walk guards without the admission count, and `NavigationContractGuards.lean` its
facts without `chaseQuiet`. Replaced under a new name, since the subject of the old one is gone: `lookupNoted_bsound` by
`lookupRaw_bsound` (with its axiom pin), `lookupNoted_msound` by `lookupRaw_msound`, `sim_lookupLexicalPropertyNoted`
by `sim_lookupLexicalPropertyRaw`. In the generated `HostParentDifferential.lean`, all 476 `heldPlanEvents` guards
remain. The 32 changed lines drop the `attached` token every event carried. A held plan no longer needs a context
a retained cell marked.

[HostParentRoutes.lean](../../lean/CoreTests/HostParentRoutes.lean)
keeps the 56 examples about live evaluator routes and the theorem `openGetRunState` from the host-parent generator.
The name lookups use `lookupLexicalPropertyRaw` directly. The same programs retain 39 guards with their original
expectations for `openPlanRouteStates` (23), `openInvokeTicks` (8), `openPlainRouteOrder` (4) and `openPlainCallOrder` (4).
These observations use the live heap and breakpoint replay. Their helpers are `openRouteText`, `openValueText`,
`openBegun`, `openRouted`, `openInvokeCallee?`, `openInvokeOf` and the test for an open-provided name, `providedByOpen`.
The reason encoders of the shared error payload lose the two reasons' arms (`pcnReason` in
`CoreTests/HigherOrderCalls.lean`, `reasonNames` in the generated case modules). The frozen E-33 claim
`StageControlCheck.Witness.current_fails` keeps its text, but its statement pin in
`scripts/check-frozen-layer-citations.ps1` changes from `a61f17c7b62564aa` to `53aae6360491f649`: its empty state `{}`
elaborates to the state's constructor with every field, and `EvalState.cellInputs` is gone.

### 2026-12-14: the reason of a local-only refusal

Removed by the change that carries out the owner's decision of 2026-12-14 (option (b)), over `957292ac`: the inductive
`LocalOnlyReason` with its one constructor, one field of a constructor of `Error`, and the definitions `pcnReason` and
`reasonNames` (seven copies). No theorem, frozen claim or guard is retired, and none is added. The entry
above left the refusal's reason with one value, the default, which every `localOnlyProperty` refusal carried and which
added no name to the shared error payload. This change removes the reason from both engines. C# removes the public
enum `LocalOnlyPropertyReason` and the property `EvalError.LocalOnlyProperty.Reason`, a breaking change of the public
API named in the package release notes. Neither evaluator consulted the reason at `957292ac`. The C# record
used it for equality, hashing and `ToString`. The payload encoders emitted nothing for its only value.
No layer of § Frozen proof layers names it, so none breaks
and the statement pins of `scripts/check-frozen-layer-citations.ps1` stay as they are.

**`KatLang.lean`** (18,699 lines at `957292ac`).

- inductive `LocalOnlyReason` (line 661): why a `localOnlyProperty` refusal refuses, beside its exposure; one value since 2026-12-13.
- its constructor `exposure` (line 662): the refusal's exposure, with its required names, states the reason.
- the fourth field of the constructor `Error.localOnlyProperty` (line 672), `reason`, defaulted to that constructor, so a three-argument term or pattern had it.

**`CoreTests/HigherOrderCalls.lean`** (2,340 lines at `957292ac`).

- def `pcnReason` (line 2215): a refusal's reason as the neutral tree spells it, empty for its one value.

**The shared observation definitions** (`LeanObsTemplate.SharedDefinitions`) at `957292ac`: the hand-maintained copy in
`CoreTests/PlannedLoopPublications.lean` (358 lines) and the generated copies in `LanguageSpecCases.lean` (5,019),
`SemanticExplorerCases.lean` (17,609), `CoreTests/HostParentDifferential.lean` (5,952), `CoreTests/ModuleDifferential.lean`
(325), `CoreTests/PlannedLoopTempFamily.lean` (1,165) and `CoreTests/SemanticGeneratedCases.lean` (4,405).

- def `reasonNames` (lines 102, 105, 98, 126, 80, 88 and 113): a refusal's reason as names of the shared payload, none for its one value.

**Restated, nothing retired.** These live helpers and guards wrote the fourth field. Each is restated over the
three-field constructor, and no expectation changes: `innermostIsLocalOnlyProperty` (`CoreTests/Common.lean`), which
loses its conjunct on the reason; the leaf `pcnNeutralLeaf` (`CoreTests/HigherOrderCalls.lean`); the arms of
`errCategory` and `sharedError` in every copy of the shared observation definitions; `heldPlanVerdictOf` and
`heldPlanTrace` in the generated `CoreTests/HostParentDifferential.lean`; `innermostRefusesCapturedMember`
(`CoreTests/NameOwnership.lean`); `innermostLocalOnlyMember` (`CoreTests/NeverPassingReads.lean`); the `describe` of
`KatLangArityLaws/DotMemberDuplicateRefusalGuards.lean` and of `KatLangArityLaws/OpenStepDuplicateRefusalGuards.lean`;
`refusesSub` and four guards (lines 631, 1251, 1693 and 2294) of `KatLangArityLaws/NavigationSourceDomainGuards.lean`;
and two guards each of `LanguageSpecCases.lean` (lines 209 and 210) and `SemanticExplorerCases.lean` (lines 202 and
203), which wrote the reason in the payloads of `alias` and `A`. C# `DifferentialErrorContracts` emits those two
guards without it.

## 2026-12-17: incomplete evaluation among the errors

Removed by the change that carries out the owner's decision of 2026-12-16 ([RUN-03](../constitution/constitution.md#law-run-03),
Option B), over `afe11b47`: one constructor of `Error`, one definition and eight theorems. An incomplete attempt is now
`EvalOutcome.incomplete`, an outcome of a run, so no `Error` can stand for it. The test
for that error and its lemma have successors over runs. The other seven theorems separated that error from the rest. Their
statements cannot be written any more, and what they supplied holds by the type: `EvalOutcome.ofExcept_ne_incomplete` in
`KatLang.lean` and `PublicRunBridge.failure_not_incomplete` state it. No frozen claim, guard or differential case is retired.

**`KatLang.lean`** (18,709 lines at `afe11b47`).

- constructor Error.fuelExhausted (line 691): the incomplete outcome as an error.
- def Except.isIncomplete (line 2739): a result holds that error. `EvalOutcome.isIncomplete` replaces it.
- theorem Except.isIncomplete_eq_true (line 2794): such a result is that error. `EvalOutcome.isIncomplete_eq_true` replaces it.

**`KatLangArityLaws`** at `afe11b47`.

- theorem BodyAdmissionDecision.admissionError?_ne_fuelExhausted (line 198): a body admission error is not that error.
- theorem FiniteLoop.error_ne_fuel (line 237 of `FiniteLoopCorrespondence.lean`): an error result that is not that error is not it at another result type.
- theorem FiniteLoop.nest_fuel (line 279): marking a nested missing output keeps that error.
- theorem FiniteLoop.nest_ne_fuel (line 281): marking any other error does not produce it.
- theorem ValidationFrame.ValidatorError.ne_fuelExhausted (line 399): a validator error is not that error.
- theorem AdmissionViolation.toError_ne_fuelExhausted (line 424 of `ValidationFrame.lean`): an admission refusal is not that error.
- theorem WhileRoundProduction.bareBuiltinError_ne_fuelExhausted (line 224): the refusal of a builtin in value position is not that error.

**Replaced under a new name**, since a run no longer ends in an `Except`: HeapInsertionPrivatePathsBridge.shiftExcept_ne_fuel
by `shiftOutcome_ne_fuel`, and PlanAlgorithmBridge.shiftExcept_fuel_iff by `shiftOutcome_fuel_iff`.

**Pins of live statements.** Four theorems of rows E-32 and E-33 keep their text and their place, but each names the result
of a run, whose type changed from `Except Error α` to `EvalOutcome α`. Their pins in `scripts/check-frozen-layer-citations.ps1`
change with it: `EvalMapLaws.prepare_items` from `4ba50c35dcd0fdfb` to `b01c670fc04df36e`, `StageControlCheck.check_stateless`
from `77e32d0db6f390e3` to `778bd6747ee5a0fa`, `StageControlCheck.current_refuses` from `5cb0bfbb1919234e` to
`a5edbf86c7af4d8f` and `StageControlCheck.Witness.current_fails` from `53aae6360491f649` to `f8f48170e91c76fd`. Nothing else
in them changed: with the former run type written back into the new statement, the check computes the former pin of each.

## 2026-12-17: the two forms of an exported alias's row entry

Replaced by the change that carries out the owner's [decision](../constitution/decision-lineages.md#fwd-04--the-place-decides-who-owns-an-inline-carriers-cell-owner-decision-of-2026-12-17-option-a) of
2026-12-17 (option (a)), over `9cb1eb2f`. The entry of a binding cell's row is now one definition of the model,
`enterAliasCellRow`, which the laws name directly. It also covers an inline carrier that no call owns, whose own
declarations are entered as a property-style read enters an exported property's body. Three definitions and three
theorems described the former entry, and they are removed. No frozen claim, guard or differential case is retired.

**`EvaluatorCacheLaws.lean`** (1,807 lines at `9cb1eb2f`).

- def aliasBindingCellRecordedForm (line 485): the recorded cell with its row entered by one conditional. `enterAliasCellRow` states the entry.
- theorem aliasBindingCellRecorded_eq (line 497): the definition is that form. Nothing replaces it, because the definition names the entry.

**`RuntimeAlias.lean`** (685 lines at `9cb1eb2f`).

- def aliasRowContext (line 418) and def aliasRowState (line 422): the context and the state of the entry. `enterAliasCellRow` run in the using state gives both.
- theorem aliasRowEntry_run (line 427): the entry runs to them. `enterAliasCellRow_runs` and `exported_row_context` replace it.
- theorem aliasRowState_fields (line 435): the entry keeps the heap, the activations, the property cache and the binding-cell record. `enterAliasCellRow_runs` states that the heap and the binding-cell record are kept.

**Restated, nothing retired.** Whether a cell is an exported one now depends on the state, because an inline carrier's place
does: `aliasCellIsExported` takes it, and with it the laws over an exported cell in `RuntimeAlias.lean` and
`InnerPropertyLifetime.lean`. `aliasBindingCell_establishes` is restated over the entry. The per-body proofs of
`EvaluatorCacheLaws`, `AddressInvariantHelpers`, `VerdictProvenanceHelpers`, `ActivationChainMinting` and
`HeapInsertionCellsBorn` gained a lemma for the entry.
