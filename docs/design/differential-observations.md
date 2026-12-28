# Differential observations (Q-67)

FORMAL-06 is unchanged: successful observations are `ok raw=... n=...`;
failures are `err CATEGORY`. Raw structure, root emitted count and the
innermost semantic category remain the neutral correspondence contract.
Finite generated corpora are bounded evidence, not an evaluator refinement proof.

## Current comparison coverage

For a Rust runner, start with the [portable cases and probes](../../conformance/README.md#running-the-cases).
Run each source independently. Lean receives the trees the C# front end elaborates,
so a parse-level rejection has no Lean evaluator comparison. Other exclusions
carry a reason. Check a probe's eligibility independently of its parent case.

The generated headers give the totals. Each ID list has a length guard.
Count programs by ID within each list, keeping extra observations on the same
program separate from the program count.

| Generated module | Programs and comparison |
| --- | --- |
| [Language specification](../../lean/LanguageSpecCases.lean) | `specCaseIds` lists the Lean-checked main programs. Lean and [C#](../../dotnet/tests/KatLang.Tests/LanguageSpec/LanguageSpecRunnerTests.cs) check the same hand-written neutral results and supported error payloads. `specProbeIds` lists separately checked probes with neutral expectations only. |
| [Semantic explorer](../../lean/SemanticExplorerCases.lean) | `surfaceCaseIds` lists the surface programs left after parse-level exclusions. Lean checks the [C# observations](../../dotnet/tests/KatLang.Tests/SemanticExplorerLeanArtifactTests.cs), including supported error payloads. |
| [Generated cases (SEM-2C)](../../lean/CoreTests/SemanticGeneratedCases.lean) | `includedCaseIds` lists valid base cases with identity definitions for `trace` and `wait`; [C#](../../dotnet/tests/KatLang.Tests/SemanticTesting/SemanticGeneratedLeanArtifactTests.cs) checks the constructed expectations and Lean checks each base case's C# neutral observation. The transformations in `guardedMemberIds` use the same prelude and must match the base neutral result. Payload checks use each member's own C# observation. |
| [Host-parent graphs](../../lean/CoreTests/HostParentDifferential.lean) | `comparableCaseIds` includes every graph in this corpus. Both engines must agree on the neutral result and cache publications, with structural equality on success and shared payloads on supported failures. `divergentCaseIds` is empty. |

For the three source corpora, `cachePilotCaseIds` identifies the selected
main or base programs. Each corpus covers four classes. The language
specification also includes reviewed additions. The [pilot tests](../../dotnet/tests/KatLang.Tests/CachePublicationPilotTests.cs)
pin these selections and the total-only checks on their SEM-2C transformations.
An absent cache observation tells you nothing about whether the cache was empty.
See [Cache publications](#cache-publications-kl-06-and-its-pilots) for the selection rules.

A Lean-only observation, such as the HP-30 runtime-declaration counter, adds
no C# comparison for that field. The program still belongs to the comparable
partition. A known disagreement would instead put the program in
`divergentCaseIds` and pin each engine's outcome separately.

## Routes and observations

| Route | Before Q-67 | Supplementary evidence |
| --- | --- | --- |
| C# plain / counted | Success/failure, exact value; failure category | Selected structured fields on every failed observation, including internal ASTs |
| Public sync engine | Value/count/display on direct success; skipped direct failures | Every surface case executes the engine; parse diagnostic codes, dynamic failure phase, category and shared payload; root output absence remains NoProgramOutput |
| Lean plain / counted | Same value, counted root count, category; internally cross-checked | Separate `errorObs` cross-checks supported payloads on both routes |
| Explorer generated expectations | C#-observed neutral expectations | Additional payload guards derived from the same C# observation; ordinary successful cases incur no extra runs |
| Canonical specification | Handwritten value/count/category/display | Handwritten payload expectations and explicit absence on ordinary type mismatches checked by C# and generated Lean guards |
| Generic / optimized / forced async | Corpus value/count/category and accounting equivalence | Existing corpus suites also compare shared payloads, with no extra executions |
| Public async | Existing API and route suites | Canonical payload cases additionally check exact failure phase/category/payload against the direct evaluator |
| Effects | Independent C# exact event logs and Lean heap guards | Missing ordinary-failure root/callback/loop terminality witnesses added on six routes |
| Resources | C# host policy, separate bounded-limit suites | Unchanged; no Lean budget or cross-strategy stack-depth requirement |

`MetamorphicErrorDetail`, shared as source between the tests and standalone fuzz
target, owns the C# category and supplementary field policy. `DifferentialErrors`
maps it to the existing Q-67 records without changing their contract.
Five generated observation artifacts use both `LeanObsTemplate.SharedDefinitions`
and `AppendErrorGuard`: `lean/LanguageSpecCases.lean` (`LanguageSpecArtifactsTests`),
`lean/SemanticExplorerCases.lean` (`SemanticExplorerLeanArtifactTests`),
`lean/CoreTests/HostParentDifferential.lean` (`HostParentDifferentialTests`),
`lean/CoreTests/SemanticGeneratedCases.lean` (`SemanticGeneratedLeanArtifactTests`) and
`lean/CoreTests/ModuleDifferential.lean` (`ModuleDifferentialTests`, § Module programs). `obs`
retains its original contract; `errorObs` is separate. Only the host-parent
artifact also emits the KL-07 `structural` guards (§ Lean `kl-struct-v1`
exporter). On supported failures, `errorObs` runs the plain and counted Lean
evaluators again. Each `structural` guard on a host-parent success runs the plain
evaluator once. The first four artifacts also emit the KL-06 cache observation
(`CacheObservationDefinitions`) for the [programs described above](#current-comparison-coverage). The
hand-maintained `lean/CoreTests/PlannedLoopPublications.lean` embeds the same
definitions for the F01 loop cases (`PlannedLoopPublicationTests` checks its text).
A sixth generated artifact, `lean/CoreTests/PlannedLoopTempFamily.lean`
(`PlannedLoopTempFamilyTests`, § Planned-loop temp family), emits the shared and
cache definitions and adds its own tick observation; it has no failing case, so
it emits no `errorObs` guard. A seventh,
`lean/CoreTests/ConsultedLevelReentryFamily.lean`
(`ConsultedLevelReentryFamilyTests`, § Consulted-level re-entry family), is an
exposure artifact: it embeds none of these definitions and runs no program.
The public engine adds one run only on failures and parse rejections where it
was previously skipped. Q-67 changed no production evaluator code and no
normal-run overhead. The F01 decision of 2026-11-21 added one production hook,
the planned loop's publication report (§ Cache publications).

## Complete constructor policy

SEM-2A adds supplementary metamorphic observations without changing FORMAL-06's
neutral text, Q-67's constructor policy, seed decoding or replay fingerprints.
In-process structural comparisons use `Result.ValueComparer`. Durable comparisons
require canonical `kl-struct-v1` identities: an ASCII, length-framed post-order
table with distinct number/Boolean/string/sequence/list tags, child counts and
references to earlier nodes. Definitions are interned by content so sharing does
not affect identity. Numbers follow Decimal128.Equals equality classes (quantum
and zero sign ignored, NaN reflexive); strings escape exact UTF-16 code units,
including unpaired surrogates. Legacy-only successes cannot establish structural
equality and raise a harness error. The decoder validates lengths before allocating.

Real structure-projecting surfaces retain ordinary completed values and their
versioned identities. Legacy neutral text is omitted, never truncated, beyond
4,000,000 UTF-16 units; typed equality remains available. Structural diagnostics
are bounded escaped previews and are never compared. Root emitted counts remain
a separate facet. No run-local references or evaluator state are retained.

The declared `StrictSameSource` error policy compares the supported Q-67 fields
of innermost errors only when both failing surfaces expose `StructuredError`.
Optimizer parity, entry-point parity and same-source budget laws declare it;
cross-source transformations retain the normalized policy. A public surface
without structured errors records that strict comparison was not exercised.
Missing claimed structural/error data is a harness defect rather than equality
of two absent fields. The host-parent corpus uses the Lean-side `kl-struct-v1`
exporter for successful values (KL-07 pilot, § Lean `kl-struct-v1` exporter
below). The other three generated corpora retain their existing value, count
and error observations.

“Partial” means a Lean field or a public C# field (a rendered description or
name) is deliberately excluded, so only the named fields are shared; C#-internal
diagnostic metadata (signatures, provenance, blame flags) has no Lean
counterpart and never makes a policy partial. A constructor tag is also
checked for comparable/partial cases. In particular `badArity`, ordinary
counted arity, branch input arity and branch output arity stay distinct.

| Lean Error | C# EvalError | Neutral category | Policy; shared fields | Excluded fields / reason |
| --- | --- | --- | --- | --- |
| arityMismatch | ArityMismatch | arity | Comparable: expected, actual | Diagnostic signature, accepted-arity facts and implicit provenance |
| arityMismatch | VariadicArityMismatch | arity | Partial: expected minimum, actual | Callee display name; minimum/count normalization is the binder's existing contract |
| badArity | BadArity | arity | Comparable: distinct fieldless tag | No count payload exists |
| branchArityMismatch | BranchArityMismatch | arity | Partial: distinct tag, expected, actual | Rendered algorithm path/name |
| branchOutputArityMismatch | BranchOutputArityMismatch | arity | Partial: distinct tag, expected, actual | Rendered algorithm path/name |
| unknownName | UnknownName | unknownName | Comparable: name | None |
| unknownProperty | UnknownProperty | unknownProperty | Partial: property name | Rendered object description |
| notPublicProperty | NotPublicProperty | notPublicProperty | Partial: property name | Rendered object description |
| localOnlyProperty | LocalOnlyProperty | localOnlyProperty | Partial. The names list holds the property name and exposure kind, and nothing else. Until 2026-12-13 it was followed by `unnamedAliasReuse` or `namedAliasReuse` for those reasons, which no evaluation gave after the owner decision of 2026-12-12 and which were then removed from both engines. The reason field itself, whose one remaining value added no name, was removed from both engines on 2026-12-14 (owner decision, option (b)): the error is its description, name and exposure. | Object description and required parameter names. Lean embeds the names in the exposure and C# exposes them through the optional `RequiredParameters`. |
| ambiguousOpen | AmbiguousOpen | ambiguousOpen | Partial: name | Rendered provider descriptions |
| duplicateProperty | DuplicateProperty | duplicateProperty | Comparable: name | None |
| unresolvedImplicitParams | UnresolvedImplicitParams | unresolvedImplicitParams | Comparable: ordered parameter names | Implicit diagnostic provenance |
| typeMismatch with numeric item | TypeMismatch with NumericItem | type | Comparable. `numericItem`, ordered names [canonical builtin, expected kind, actual kind], counts [zero-based item index] | Human message |
| typeMismatch without numeric item | TypeMismatch without NumericItem | type | Category-only. Item detail must be absent. | Human message |
| noMatchingBranch | NoMatchingBranch | branch | Category-only | Rendered/synthesized algorithm name |
| notAnAlgorithm | NotAnAlgorithm | notAnAlgorithm | Category-only | Human description |
| illegalInOpen | IllegalInOpen | illegalInOpen | Category-only | Human reason |
| badOpenForm | BadOpenForm | badOpenForm | Category-only | Human reason |
| illegalInEval | IllegalInEval | illegalInEval | Category-only | Human reason |
| badIndex | BadIndex | index | Comparable: fieldless | Neither model carries the rejected index |
| divByZero | DivByZero | div0 | Comparable: fieldless | None |
| demandCycle | DemandCycle | demandCycle | Comparable: fieldless | No heap address is public semantics |
| duplicateBranchPattern | DuplicateBranchPattern | duplicateBranchPattern | Comparable: fieldless | None |
| explicitParamsRequireOutput | ExplicitParametersRequireOutput | explicitParamsRequireOutput | Comparable: fieldless | None |
| missingOutput | MissingOutput | missingOutput | Comparable: fieldless | C#-internal selected-member blame flag (diagnostic metadata, like ArityMismatch's signature) |
| spreadMissingOutput | SpreadMissingOutput | spreadMissingOutput | Comparable: fieldless | None |
| withContext | WithContext | Inner category | Strip wrapper and classify inner | Diagnostic frames, text, spans |
| None | EvaluationDepthExceeded | evaluationDepthExceeded | Host-only | Limit |
| None | EvaluationStepLimitExceeded | evaluationStepLimitExceeded | Host-only | Limit |
| None | EvaluationStackExhausted | evaluationStackExhausted | Host-only | Host stack policy |
| None | CollectionSizeLimitExceeded | collectionSizeLimitExceeded | Host-only | Limit, requested size |
| None | MaterializationLimitExceeded | materializationLimitExceeded | Host-only | Limit |
| None | StringSizeLimitExceeded | stringSizeLimitExceeded | Host-only | Limit, requested size |
| None | StringMaterializationLimitExceeded | stringMaterializationLimitExceeded | Host-only | Limit |
| None | DisplayLengthLimitExceeded | displayLengthLimitExceeded | Host-only | Limit |
| None | AstDepthLimitExceeded | astDepthLimitExceeded | Host-only | Limit |
| None | AstCycleDetected | astCycleDetected | Host-only | Malformed host graph |
| None | ModuleRegionMaterializationFailed | moduleRegionMaterializationFailed | Host-only | Source diagnostics/import provenance |

The fixed/variadic correspondence follows `Evaluator.NeedCallArityError` and
Lean `needCardinalityGate`: both count mandatory top-level supplied slots,
not flattened captures. Branch counts follow the two validation gates.
Ordered names follow `Algorithm.params`; exposure kinds follow the existing
`LeanAstEncoder.EncodeExposure` mapping. Messages and paths have deliberately
different representations and are not normalized into invented semantic fields.
For [COLL-05](../constitution/constitution.md#law-coll-05), `MetamorphicErrorDetail.Observe` and Lean `sharedError` project the typed fields beneath context frames. `AppendErrorGuard` emits `.matched none` for ordinary `err type` cases. A present item on only one route, a changed field or a different category fails `errorObsOf`. In the canonical corpus, a missing item on both routes still fails a handwritten `numericItem` expectation. Probes retain their neutral-only format. Strict same-source comparisons in the fuzz target use the same C# projection.

Independent constructor-projection goldens check every shared field and all category-only decisions in both languages, including constructors absent from validated-source executions. These are projections of error values, not evaluator runs or handwritten source translations. Every C# variant has a reviewed policy pin. `MetamorphicErrorDetail.Observe`
names every variant with no catch-all arm, so a new C# variant fails the test
build (`CS8509`) until it is classified. Lean's projection has no wildcard, so
new constructors require a deliberate decision. Independent policy tests reject
payload downgrades.

## Lean `kl-struct-v1` exporter (KL-07 pilot)

The neutral text writes strings between unescaped quotes, so the list of the two
strings `a` and `b` and the list of the one host-built string `a', 'b` both read
`L['a', 'b']`, although `Result.ValueComparer` tells them apart (KL-07). Only
host-built strings can collide: a source literal cannot hold the quote, and
`.string` on a number cannot produce one (STR-03). On 2026-11-18 the owner chose
a Lean exporter of the existing `kl-struct-v1` format, introduced one corpus at a
time, over escaping quotes in the neutral text. The neutral text (FORMAL-06) is
unchanged.

**Exporter.** `lean/CoreTests/StructuralIdentity.lean`
(`StructuralIdentity.encode : Result → Option String`) is maintained test code;
`lean/KatLang.lean` does not use it. It renders a completed Lean value as text
byte-identical to `MetamorphicStructuralIdentity.Encode` on their shared
domain. A Lean atom is an `Int`, written as its Decimal128 equality class: `0`,
or `[-]<coefficient>e<exponent>` with trailing coefficient zeros moved into the
exponent, so Lean `1200` and C# `1200` / `1200.00` all read `12e2`. A Lean string
is a sequence of Unicode scalar values: a scalar outside the BMP contributes its
UTF-16 surrogate pair, and the length counts UTF-16 code units. Definitions are
interned by their text, with ids in left-to-right post-order of first completion,
so sharing never shows. A value holding a call reference or argument view has no
identity (`none`), just as the C# encoder refuses one.

**Evidence.**

- *Hand-reviewed examples.* The module's guards pin hand-written texts for:
  the quote collision (both lists), `()` against `[]`, Booleans, numbers and
  strings side by side, a backslash, printable ASCII, a line feed and a tab, BMP
  and non-BMP characters, nested lists and sequences, equal subtrees with
  different sharing, repeated values, negative integers, zero, an integer with
  trailing decimal zeros, and multi-digit ids. Boundary checks on the helpers
  cover the printable range, DEL and the end of the BMP.
  `StructuralIdentityExamples` holds the same examples as C#-built values with
  the same texts. `StructuralIdentityExporterTests` checks that the C# encoder
  gives each text, including the C#-only fractional class (`1.5` and `1.50` read
  `15e-1`); that two examples have equal texts exactly when their values are
  equal; and that the Lean module guards exactly the texts of the 25
  Lean-comparable examples.
- *Cross-check against the C# encoder.* The generated
  `lean/CoreTests/HostParentDifferential.lean` writes each Lean-comparable
  example as a Lean literal and guards that the exporter's text equals the C#
  encoder's text of the C# value. For every successful comparable host-parent case,
  one `structural` equality guard compares the Lean plain run's exported value
  with the encoding of the typed C# value. `HostParentDifferentialHarness.Observe`
  encodes `counted.Value.Value` directly: rebuilding the value from neutral text
  would lose the distinction under test. The `obs` (value and emitted count),
  `errorObs` and cache guards are unchanged, including KL-06's failed-run guards.
  The original pilot (2026-11-20, `71679fc5`) found agreement on all 82 successes
  among its 113 cases. The two HP-17a/b inequality guards below are additional
  collision checks on those same programs.

**Where it is used.** Only in the host-parent corpus. Structural guards are not
emitted for `LanguageSpecCases.lean`, `SemanticExplorerCases.lean` or
`CoreTests/SemanticGeneratedCases.lean`.

**KL-07 acceptance.** HP-17a and HP-17b put the two-string list and the
one-string list in a host property that is read through an opened block. Both
observe `ok raw=L['a', 'b'] n=1`, but their identities are
`kl-struct-v1:3:t1:at1:bl2:0,1,;` and `kl-struct-v1:2:t6:a', 'bl1:0,;`.
`HostParentDifferentialCorpus.NeutralCollisionPairs` declares the pair, and the
generated artifact guards that neither Lean value has the other case's
identity. On 2026-11-20 each program was substituted for the other in a scratch
copy of the artifact. Each copy failed exactly two guards, both on the
substituted case: its structural pin and its cross guard. Its neutral `obs` guard
and its cache guards still passed.

**Coverage claim.** The exporter establishes structural equality of completed
values that both engines can represent. It does not cover:

- Decimal128 representation (the spelling `1.0` against `1.00`): neutral text
  and C#-side checks keep that;
- unpaired UTF-16 surrogates: a Lean `String` cannot hold them, see the Lean
  string boundary in `dotnet/tests/KatLang.Tests/LeanAstEncoder.cs` (`Quote`);
- host-visible object identity (as in KL-01): the format deliberately gives
  equal subtrees the same text, whatever their CLR identity.

**Measurements** (2026-11-20; Lean 4.35.0 and Lake 5.0.0; Windows 11 with 20
logical processors). The baseline is the landed KL-06 output at `36986d89`.
Rebuild command, from `lean/`: delete the build outputs of
`CoreTests.HostParentDifferential` under `.lake/build` (`.olean`, `.ilean`,
`.trace`, their hashes, and the IR `.c`, `.c.hash` and `.setup.json`), then run
`lake build CoreTests.HostParentDifferential`. Every dependency (`KatLang`, plus
`CoreTests.StructuralIdentity` for the pilot) stays built and cached, which is
the situation after a change to the artifact alone. Three runs were made on each
side. A supplementary run elaborated scratch copies of both files with
`lake env lean`, interleaved over four rounds.

| | Baseline | Pilot | Delta |
| --- | --- | --- | --- |
| Generated file | 166,029 bytes | 176,933 bytes | +10,904 (+6.6%) |
| Cases (successful) | 111 (80) | 113 (82) | +2 (+2) |
| `#guard` lines | 435 | 552 | +117: 82 structural, 25 examples, 2 KL-07 cross guards, 8 for HP-17a/b |
| Module rebuild, wall-clock median | 9.62 s | 10.97 s | +1.35 s (+14%) |
| Module rebuild, Lake-reported median | 8.7 s | 9.9 s | +1.2 s |
| Interleaved scratch elaboration, median | 8.78 s | 10.01 s | +1.24 s (+14%) |
| New exporter module (11,166 bytes), built once | — | 0.8 s (Lake) | +0.8 s |

The dependent `KatLangArityLaws/MayCaptureCallsCorpus.lean` gains two gate
guards (HP-17a/b). It imports the host-parent module but evaluates no structural
guard. The target rebuild and the exporter's first build together suggest an
estimated 2 s of extra work on this machine. At `71679fc5` the Lean CI job had
a 30-minute timeout.

**Estimates for the other three corpora (2026-11-20, scratch copies).**
One structural guard was added after each successful `obs` guard
in scratch copies outside the tree. The expected text was derived from the
neutral raw text, which is unambiguous in these source-built corpora; the same
derivation reproduced all 80 C# identities of the host-parent baseline exactly.
Each copy was elaborated with `lake env lean` against the built oleans, over two
alternating rounds; the table gives the mean. A real migration would add the C#
generator changes and possibly an example section, and Lake's C emission adds a
little to elaboration time. The scratch guards call a longer function name, so the
byte estimates run about 2 bytes per guard high. Every added guard passed in all three copies.

| Corpus | Successful cases | File before | Estimated added bytes | Elaboration before | Estimated delta |
| --- | --- | --- | --- | --- | --- |
| `LanguageSpecCases.lean` | 369 | 318,639 | +39,239 (+12%) | 10.1 s | +2.4 s (+24%) |
| `CoreTests/SemanticGeneratedCases.lean` | 481 | 663,676 | +64,531 (+10%) | 19.0 s | +3.6 s (+19%) |
| `SemanticExplorerCases.lean` | 2,041 | 1,042,737 | +173,195 (+17%) | 32.0 s | +10.2 s (+32%) |
| All three | 2,891 | 2,025,052 | about +277 KB | 61.2 s | about +16 s |

Extending the exporter to these corpora is a separate owner decision, to be made
on these measurements. In any later migration, the language specification's
hand-written expectations stay an independent oracle. Logs and scratch tools are
in `artifacts/validation/kl-struct-lean-pilot/`.

## Cache publications (KL-06 and its pilots)

The zero-argument property cache is observable semantics, and what a run
PUBLISHED is a final-state observation that the neutral text does not carry.
KL-06 compared it on the host-parent corpus only, on success and on failure. On
2026-11-20 the observation was extended to one small pilot in each of the three
source corpora. Their neutral, payload and count guards are unchanged.

**Observation.** C#: `ZeroArgPublicationObserver` runs the program on three
cache-recording routes — generic, optimized and the genuinely suspending async
twin — over the run-scoped publication law. The two synchronous routes compare
entry counts per binding name. The async route checks the total and that all
access used the async interface. All three check that every owner was released. Lean:
`publicationsOf`, `publications`, `cacheEntries` and `cacheTotal`, one text
(`LeanObsTemplate.CacheObservationDefinitions`) emitted into the four cache-observing artifacts;
each cache guard runs its program once.

**What a publication is (F01, owner decision Option A, 2026-11-21).** A
publication is counted when a zero-argument property first establishes a
reusable value in its owning invocation. Each loop round is a fresh invocation
of the step, so each round that successfully establishes a step property's value
publishes it once, whether the property is local-only or exported.

- *The finding.* The planned loop keeps the value of a planned step property in
  the round's frame slot and never asks the property cache. The optimized route
  therefore reported no publication for it, while the generic route and Lean
  reported one per round. The values agreed, so no neutral guard could see it:
  `Step(n, total) = { Next = n + 1 ⏎ Next, total + Next }` /
  `Step(0, 0).repeat(3)` is `S[3, 6]` on every route, with `Next` published
  three times by generic C# and Lean and never by optimized C#. Since the
  inner-property lifetime rule the same holds for an exported step property
  (`T = 5`).
- *The decision.* The frame storage stays. A successful store of a frame slot
  counts as a successful store of the cache does, under the property's own
  binding name, when the slot is first established in a round. A later read in
  the round adds nothing. A qualifying zero-supply call `T()` that finds the
  slot empty establishes it; a later `T()` still executes fresh and adds
  nothing. An undemanded property and a calculation that fails before it
  establishes its value publish nothing. A later ordinary failure keeps what
  was published.
- *The mechanism.* `LoopRunFrame.EstablishTempSlot` is the one place a slot is
  stored. Both callers reach it only for an empty slot and only after the
  property's calculation succeeded. It reports the store to the run's
  `IPlannedLoopPublicationObserver`, with the declared binding: an alias step
  property shares its target's slot, so its target is reported, as on the
  generic route. Only a harness cache implements the interface (the recorder of
  `ZeroArgPublicationObserver`), so an ordinary run pays one null check per
  established slot, and the cache's own counters still count its own store
  only. The count comes from actual stores: after a handover the planned rounds
  are frame-slot stores and the generic rounds are cache stores, and the round
  that handed over is never evaluated again. The async route pins the generic
  strategies, so it has no frame slot.
- *Lean.* The model is unchanged. A round binds a fresh context, so its entries
  already had their own keys.
- *Pins.* `PlannedLoopPublicationTests` holds 17 source programs with
  hand-written expectations and `lean/CoreTests/PlannedLoopPublications.lean`
  the encoding of the same elaborated programs with their neutral and cache
  guards (hand-maintained; the C# class checks the module text). The module
  embeds the shared observation definitions and the five state guards verbatim.

| Case | Result | Published |
| --- | --- | --- |
| Local-only property read twice per round (the F01 witness) | `S[3, 6]` | `Next=3` |
| Exported constant property | `15` | `T=3` |
| Two properties, one reading the other | `39` | `A=3 B=3` |
| Call, then read; read, then call; two calls | `926` each | `A=3` each |
| Exported property called, then read | `252` | `E=3` |
| Alias property | `14` | `A=3`, `B=0` |
| `while` (the condition row establishes the slot) | `2` | `Next=3` |
| `while`, a state row reads `T = n * 2` (the original F01 demand witness) | `S[3, 6]` | `T=3` |
| Its twin, `acc + n * 2` written in place of `acc + T` | `S[3, 6]` | `T=0` |
| Undemanded property | `6` | `Unused=0` |
| Calculation fails in the first round | `err div0` | `Bad=0` |
| Calculation fails in the second round | `err div0` | `T=1` |
| Failure in a round after its publication | `err div0` | `T=2` |
| Failure after the loop | `err div0` | `T=3` |
| Handover to the generic strategy after one planned round | `S[S[], 3]` | `T=3` (1 frame slot, 2 cache stores) |

For every case the C# test reads the planner diagnostics of the very run it
compares: the loop was entered planned, every row and step property is a plan,
and the expected entries came from frame slots. It also requires the generic
publication order and the generic step, checkpoint, depth and materialization
counts of the optimized route, and that an unobserved optimized run has the
observed run's result and counts while its cache stores nothing for a planned
property. Without the report all 13 cases that then published failed with "generic and
optimized routes published different cache entries" (measured 2026-11-21 before
the report was added). The pilots, the census numbers and the corpus guards
below are unchanged by this decision; widening them stays a separate decision.

The demand witness and its twin (added 2026-11-22) run four planned rounds each:
a round reads its condition row first, so the round whose verdict is false forms
no state row and does not demand `T`. They give the same value, so only the
publication guards tell them apart, on the generic and optimized routes and in
Lean. The physical insertions into the run cache stay route-specific: three on
the generic route for the witness, none on the optimized route, whose frame
slots hold the witness's three values, and none for the twin
(`OptimizedRoute_KeepsItsFrameStorage_AndObservingItChangesNoResultOrCharge`).

**Three states, never written alike.**

| State | C# | Lean | Guard |
| --- | --- | --- | --- |
| No observation | no expectation (`CachePublicationState.NotObserved`) | an unselected program has no observation expression; if an observed run is incomplete (`EvalOutcome.incomplete`, whose empty state is no evidence) or still has an active owner, the observer returns `none` | no program guard for an unselected case; an observed case requires `some` |
| Completed, empty cache | total 0 | `some []` | `cacheTotal … == some 0`, plus `cacheEntries … "N" == some 0` for a watched name |
| Completed, with entries | total n > 0 | `some cache` | one `cacheEntries` guard per name and one `cacheTotal` guard |

A run completes in success or in failure: a failed run keeps what its successful
owners published before the failure, and a failed owner publishes nothing. Five
hand-written guards on `publicationsOf` in each artifact pin the states on
synthetic outcomes and states (no evaluator run): an incomplete outcome and an
active owner give `none`; an empty state gives `some 0` after success and after
failure; a failed outcome over a one-entry state gives `some 1`.

**Host-parent corpus.** Every case in the [measured comparable partition](../../lean/CoreTests/HostParentDifferential.lean)
has one `cacheTotal` guard and one `cacheEntries` guard per distinct watched or
published name, including watched names with zero publications. This holds on
failure too (HP-16a–c). In [`HostParentDifferentialTests`](../../dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialTests.cs),
`MeasureCoverage` supplies three counts for `CoverageShortfalls` to check.

- `MinimumComparableCases` sets the floor for all comparable cases.
- `MinimumComparableCasesWithPreWiredParents` sets the floor for comparable
  cases with a pre-wired parent. A graph with several such parents counts once.
- `MinimumSuccessCacheGuards` sets the floor for distinct watched or published
  names per **successful** case, summed across successes. Totals and failures
  contribute nothing to it.

`ExpectedFailureCacheGuardNames` separately pins every failing case and its
exact names, including cases with no watched or published names.
`CoverageDropControl_LosingOneUnitOfAMetricFailsTheRatchet` takes
one unit of exactly one metric away in memory — HP-16a removed; HP-02f run on a
parent-free program; HP-10g no longer watching its unpublished `Large` — and
requires the ratchet to report that metric alone. A floor below the current count
absorbs the drop, so a control fails whenever a floor goes stale. KL-04's absent-versus-empty exact-owner pair (HP-05j/k) reaches
Lean through `LeanAstEncoder`; `lean/CoreTests/NameOwnership.lean` now pins the
same pair on hand-written terms (`unownedCapturedMember`): absent depths are
refused, an explicitly empty list is accepted, and a listed requirement that no
owner satisfies is refused with or without a depth, both at `memberAccessible?`
and through the structural read `Box.L`.

**Historical host-parent growth.** On 2026-11-20 (`4c46a0e8`) the floors rose
from 102, 96 and 181 — against which all three drop controls had failed — to the
first row below. HP-18…23 and the receiver
witnesses HP-24 brought the corpus to the second row. The counts of named
guards and failures cover only comparable cases. The floors follow the order above.

| Date and revision | Cases | Comparable | Named guards | Of those, on failures | Floors |
| --- | ---: | ---: | ---: | --- | --- |
| 2026-11-20 `4c46a0e8` | 113 | 113 | 196 | 8 on 31 failures | 113, 103, 188 |
| 2026-12-01 `19cc4085` (through HP-24) | 228 | 228 | 344 | 76 on 90 failures | 228, 125, 268 |
| 2026-12-01 `2c8701d2` (HP-25/26) | 254 | 246 | 374 | 88 on 97 failures | 246, 125, 286 |
| 2026-12-02 `6b9a6544` (HP-27) | 258 | 250 | 382 | 89 on 98 failures | 250, 125, 293 |

HP-25a…h account for the eight exclusions in the last two rows. All eight
joined the comparison on 2026-12-05. Both engines now admit the late
execution and must agree on the value and on one publication each of `P` and
`Q` (two in total). See the [subsequent history](executable-language-spec.md#4-what-is-generated-never-edit-by-hand).

**Pilots.** On 2026-11-20 (`4c46a0e8`) each source corpus selected four
existing cases, one per column below. The table shows the current witnesses
for those four classes. The language specification also checks the reviewed
additions listed below and in `Pilot.AdditionalCases`. The explorer's control
was `special__repeatedNameFailedThenValue` until 2026-12-16: since NEED-04's
Option C that program refuses the definition beside the value without evaluating
`Bad`, so the control is a case that still demands it.

| Corpus | Success with entries | Success, empty cache | Failure after a publication | Failure before any (control) |
| --- | --- | --- | --- | --- |
| `SemanticExplorerCases.lean` | `special__listSpreadConcat`: `A=1 B=1` | `root__p12`: nothing | `indexBig__p12`: `err index`, `x=1` | `special__forwardByNameFailedArgument`: `err div0`, `Bad=0` |
| `LanguageSpecCases.lean` | `property-value-boundary`: `Coordinates=1` | `expanded-map-calls-may-skip-indexed-arguments`: `L=0` | `index-out-of-range`: `err index`, `x=1` | `if-spread-builds-values-before-branch-selection`: `err div0`, `Risky=0` |
| `CoreTests/SemanticGeneratedCases.lean` | `sem2b/v3/sys/cache/0`: `v1=1` | `sem2b/v3/sys/cache/2`: nothing | `sem2b/v3/sys/select-fail/3`: `err index`, `v1=1` | `sem2b/v3/sys/cache-fail/0`: `err div0`, `v1=0` |

A name at zero is watched and unpublished. Where the expectation comes from
follows each corpus's own oracle:

- *Language specification.* `SpecCase.ExpectedCachePublications` is hand-written
  on the canonical case. `LanguageSpecRunnerTests.Case_MatchesCanonicalCachePublications`
  requires it of C#; the generated guards require it of Lean.
- *Semantic explorer and SEM-2C.* A reviewed table in the artifact test
  (`CachePublicationPilot`). Generation observes the case and refuses a table
  entry C# does not meet, so a guard never pins an unreviewed number.
- *SEM-2C transformation members.* An alpha-rename renames the entries, so each
  pilot case's member (four alpha-rename members; none of the four cases has a
  reorder member) guards its published TOTAL, which C# requires to equal the
  base member's.

`CachePublicationPilotTests` checks the exact guard lines for the four classes,
the reviewed additions and the selected transformation members. It also checks
that no other program has a cache guard and that the C# observer rejects a
wrong expectation.

**A reviewed addition (2026-12-05).** The language-specification pilot also
guards `algorithm-route-argument-count-permits-binding-reuse`: `P=1 Q=0`, a
second success with entries. It is the program of the host-parent witness
HP-32a (§ `.Algorithm` route classification witnesses), promoted to portable
conformance with a hand-written expectation. `CachePublicationPilotTests`
admits it by id and class as that corpus's first additional case
(`Pilot.AdditionalCases`): the four-class check of every pilot and the exact
coverage checks of the other two corpora are unchanged, and any further case
with a cache expectation fails there until it is reviewed the same way. Unlike
the original pilots, this case was added to the corpus, so the spec-derived
artifacts (`FrontEndDecisionCases.lean`, `MayCaptureCallsCorpus.lean`) were
regenerated with it.

**A second reviewed addition (2026-12-06).** The language-specification pilot
also guards `exported-property-refused-through-callable-of-its-own-call`:
`P=0`, a second failure before any publication. It is the minimal witness of
Option K (static exposure and returned callables, § Open-target admission
evidence, *Static exposure and returned callables*): the exported `P` is
refused with `UnknownName(y)` while it evaluates, so the run completes with an
empty cache. `Pilot.AdditionalCases` admits it by id and class beside HP-32a's
case.

**Two more reviewed additions (2026-12-07).** The language-specification
pilot also guards HP-32a's controls, HP-32f and HP-32g, promoted beside it:
`algorithm-route-value-use-refuses-binding-reuse` (`v + 0` consumes the member)
and `algorithm-route-dot-form-refuses-binding-reuse` (the dot form
`Box.Algorithm(5)` records the member when its route is classified). Each is
`P=0 Q=0`, a further failure before any publication: the exported `P`'s reuse
of `A` is refused with `localOnlyProperty [A, exported, namedAliasReuse]` (the
reason since the owner decision of 2026-12-07), so the run completes with an
empty cache. `Pilot.AdditionalCases` admits both by id and class. Of
the eight programs the language specification's pilot guarded that day,
three completed with entries and five with an empty cache.
*(2026-12-13: since option B the three cases above answer and complete with
entries: `exported-property-reads-through-callable-of-its-own-call` with `P=1`,
`algorithm-route-value-use-reuses-the-binding` and
`algorithm-route-dot-form-reuses-the-binding`, as they are now named, with
`P=1 Q=0`. The reason `namedAliasReuse` was removed from both engines later the
same day.)*

**Four more reviewed additions (2026-12-08).** The language-specification
pilot also guards four sites of Option S (§ Supply-time route classification,
*Further sites*). Three are
`Ref=1 R=0 A=0`, further successes with entries:
`runtime-alias-map-callback-projects-when-applied`,
`runtime-alias-forwarded-callable-projects-when-called` and
`loop-step-extension-runtime-alias-projects-when-the-step-runs` publish the
receiver's callee `Ref` once, when the runtime alias `A = R.Algorithm` is first
used, and neither alias owns an entry (OD-E). The fourth, the inline
`(R.Algorithm)(1)` step that never runs, is `Ref=0 R=0`, a further success
with an empty cache. It was `loop-step-inline-algorithm-route-projects-receiver-at-setup`,
whose setup established the step's route from its receiver's identity; since
the owner decision of 2026-12-09 (Option 2) the route waits for the first
iteration, and the case is `loop-step-inline-algorithm-setup-projects-nothing`
(same publications, `S[1, 1]` instead of `S[1, 2]`).

**One more reviewed addition (2026-12-09).** The running inline step,
`loop-step-inline-algorithm-projects-when-the-step-runs`, is `Ref=1 R=0`, a
further success with entries: its first iteration publishes `Ref` once, as the
alias form does. `Pilot.AdditionalCases` admits all five inline and Option S
cases by id and class. Of the thirteen programs the language specification's
pilot guarded that day, seven completed with entries and six with an empty
cache. Five of the thirteen failed.

**Collecting-only owners (2026-12-18).** The two read orders in `cache-collecting-read-member` and `cache-collecting-member-read` each require exactly one publication of `H` and one of `Coll`. Both complete with entries. The generated header gives the current totals.

**Census (2026-11-20, scratch run, pilot revision `4c46a0e8`).** Every
then-comparable program of the three source corpora was observed on the C# routes and by
a scratch Lean file importing the built corpus modules.

| Corpus | Programs | Success with entries | Success, empty | Failure with entries | Failure, empty | Entries |
| --- | --- | --- | --- | --- | --- | --- |
| Semantic explorer (surface and internal-node) | 2,570 | 834 | 1,207 | 154 | 375 | 1,171 |
| Language specification | 477 | 151 | 218 | 13 | 95 | 242 |
| SEM-2C base members | 264 | 105 | 82 | 28 | 49 | 194 |
| SEM-2C transformation members | 414 | 191 | 103 | 52 | 68 | 363 |
| All | 3,725 | 1,281 | 1,610 | 247 | 587 | 1,970 |

C# and Lean published the same entries under the same names on all 3,725
programs, and each C# route gave the corpus's own neutral observation. The 19
internal-node programs declared no property and published nothing. Every member of
the 264 SEM-2C cases published as many entries as its base member. The names
include the front end's hoisted deconstruction source (`$deconstruct$0`), which
both sides published under that name. This agreement covers only the programs
and publication rules of that run. The suite does not repeat the census.

**Coverage after the pilots (2026-11-20 snapshot, `4c46a0e8`).** The checked-in
cache guards covered 113 of 113 host-parent cases, 4 of 2,570 explorer programs
(2,551 surface and 19 internal-node), 4 of 477 specification programs and 4 of
264 SEM-2C base cases. They also checked totals alone for 4 of 414 SEM-2C
transformation members. For [current coverage](#current-comparison-coverage)
use the generated lists and per-program guards.

**Mutation sensitivity (2026-11-20).** Lean side, on scratch copies outside the
tree, elaborated with `lake env lean`. For each source corpus the copy holds the
artifact's header and shared definitions and its pilot cases (plus the one
program a substitution needs); the host-parent artifact was mutated whole. Every
unmutated copy elaborated with no failing guard. The cells count failing
`#guard`s.

| Mutant | Explorer | Specification | SEM-2C | Host-parent |
| --- | --- | --- | --- | --- |
| The entry kept after the failure is guarded at 0 | 1 | 1 | 1 | — |
| The pre-publication control's total is guarded at 1 | 1 | 1 | 1 | — |
| The empty success's total is guarded at 1 | 1 | 1 | 1 | — |
| The failure-after-publication case runs another corpus program with the same neutral observation that publishes nothing | 2 | 2 | 2 | — |
| `publicationsOf` reports an empty cache for a failed run | 3 | 3 | 4 | 7 |
| `publicationsOf` reports an empty cache where it has no observation | 2 | 2 | 2 | 2 |
| `publicationsOf` reports no observation for a failed run | 6 | 6 | 8 | 41 |

- A wrong number fails exactly the guard that holds it; the case's other guards
  still pass.
- The substituted program (`special__firstEmpty`, `list-index-out-of-range`,
  `sem2b/v3/seed/5EED2B000004/8`: each `err index` with an empty cache) fails
  the case's named and total cache guards while its `obs` and `errorObs` guards
  still pass: the neutral observation cannot see the difference.
- An observer that drops a failed run's entries fails the one-entry state guard
  and the cache guards of every failure that follows a publication (in SEM-2C
  also the member's total; in the host-parent artifact HP-14i, HP-16a and
  HP-16c).
- An observer that writes a missing observation as an empty cache fails only the
  two `isNone` state guards. No run of a corpus program reaches that state, so
  those hand-written guards are what keeps `none` apart from `some 0`.
- An observer with no observation on failure fails both failure state guards and
  every cache guard of a failing case (host-parent: 31 totals and 8 named).

C# side: `PilotCase_CacheObserverRejectsWrongReviewedExpectations` gives each
pilot case (12 on 2026-11-20, 13 after the first addition on 2026-12-05) a wrong reviewed
expectation — an entry under a name the run
never published, one entry too many, an empty cache for a run that published
(with and without the watched names) — and another neutral observation. For
every nonempty pilot it also moves a publication to another name while keeping
the total fixed. Each check requires the observer to identify the corpus and
case. The explorer and SEM-2C use the observer during generation. The
specification checks C# in its runner and emits its hand-written oracle directly.
`FailedRun_KeepsWhatWasPublishedBeforeTheFailure_AndNothingAfter` observes one
program text with its two rows swapped (`X`, then `1 / 0`; `1 / 0`, then `X`).
The host-parent coverage-drop controls are described above.

Model mutants: two mutants of the Lean model's `memberAccessible?` were built in
scratch workspaces outside the tree (`KatLang`, then `CoreTests.NameOwnership`
and `CoreTests.HostParentDifferential`; about 40 s each). Treating an explicitly
empty exact-owner list as absent fails exactly one guard of
`NameOwnership.lean`, the new `unownedCapturedMemberIsAccepted (some [])`, and
the four generated guards of HP-05k: until now only that encoder-derived case
told the two apart. Treating absent depths as an empty list fails
`unownedCapturedMemberIsRefused none`, nine older guards of that module and the
fifteen generated guards of HP-05d, e, h, i and j.

Three mutants of the Lean model's publication law
(`evalZeroArgPropertyAccessCounted`) were built the same way against the four
regenerated artifacts:

| Model mutant | Explorer | Specification | SEM-2C | Host-parent |
| --- | --- | --- | --- | --- |
| A successful owner stores no entry | 5 | did not finish | 6 | 100 or more |
| A failed owner stores an entry | 2 | 2 | 3 | 17 |
| A failed owner stays active (Lean then has no observation: `none`) | 2 | 2 | 3 | 18 |

In the explorer and SEM-2C artifacts every failing guard is a pilot cache
guard: none of their neutral, payload or count guards (2,917 and 829 before the
pilots) fails under any of the three mutants. Under the first mutant the
specification module stopped in Lean's interpreter with a deep-recursion error
before reporting a guard. Its log leaves the case and its termination behaviour
undetermined. The host-parent module stopped at Lean's limit of 100 errors (cache guards,
and five `obs` and five `structural` guards). Under the other two, the failing
guards of the three source corpora are exactly the pre-publication controls'
(named and total, and the SEM-2C member's total); the host-parent failures are
cache guards of failing cases. No mutant of the C# evaluator was built: the
shared checkout's production code was left untouched, so on the C# side the
evidence is the reviewed expectations, the route agreement and the census.

A separate review exercised the 16 selected source programs and HP-16a–c,
using their generated definitions and guards together in a small Lean module.
Every guard passed against the November 2026 model. The same successful-owner mutant
failed four specification guards in this module, the named and total guards
on `Coordinates` and `x`. Across the 19 programs, suppressing a successful
publication failed 19 cache guards, publishing on failure failed 12, and
leaving a failed owner active failed 13. All their result and error guards
continued to pass. Replacing just the expected name after publication in
each of the four corpora failed exactly those four named guards. The correct
totals still passed.

**Cost (2026-11-20; Lean 4.35.0 and Lake 5.0.0; Windows 11 with 20 logical
processors, under other load that day: absolute times are about twice those of
the KL-07 table above).**

| Artifact | Bytes before | Bytes after | `#guard` lines | Added guards |
| --- | --- | --- | --- | --- |
| `CoreTests/HostParentDifferential.lean` | 176,933 | 178,246 (+1,313) | 552 → 557 | 5 state guards (`publicationsOf` split out of `publications`; its 113 cases unchanged) |
| `LanguageSpecCases.lean` | 318,639 | 322,825 (+4,186) | 521 → 535 | 5 state, 8 on the pilot cases, 1 count |
| `CoreTests/SemanticGeneratedCases.lean` | 663,676 | 667,901 (+4,225) | 829 → 846 | 5 state, 7 on the pilot cases, 4 member totals, 1 count |
| `SemanticExplorerCases.lean` | 1,042,737 | 1,046,592 (+3,855) | 2,917 → 2,931 | 5 state, 8 on the pilot cases, 1 count |

- *Regeneration.* One flagged `dotnet test --no-build` run per artifact, wall
  clock including test-host start: host-parent 12–17 s, language specification
  14–18 s (it also rewrites the two prompt blocks, which did not change), SEM-2C
  23–26 s, semantic explorer 26–40 s. The cache observer runs three routes per
  selected program, including the four SEM-2C alpha-rename members. The
  specification runs those routes in its C# runner. Each artifact was generated twice and the two generations
  were byte-identical. An incremental build of the test project took 49–76 s.
- *Lean elaboration.* Baseline and regenerated copies were elaborated with
  `lake env lean` outside the build directory, interleaved over three rounds.
  Medians, baseline → pilot: host-parent 23.5 → 20.6 s, language specification
  18.6 → 17.3 s, SEM-2C 31.5 → 31.5 s, semantic explorer 49.0 → 47.8 s. Rounds
  differed by up to 2× with the machine's load. The SEM-2C timing used an
  earlier 667,913-byte pilot with the same guard count. These measurements
  cannot establish a marginal cost for the final pilots.
- *Dependents.* No program text changed, so
  `KatLangArityLaws/MayCaptureCallsCorpus.lean` was not regenerated; it imports
  the corpus modules and is rebuilt with them.
- *Real builds.* `lake build` of the four affected targets, one at a time,
  rebuilt `CoreTests.NameOwnership` (17 s), `CoreTests.HostParentDifferential`
  and `CoreTests.SemanticGeneratedCases` (34 s each, side by side),
  `SemanticExplorerCases` (46 s), `LanguageSpecCases` (13 s) and
  `KatLangArityLaws.MayCaptureCallsCorpus` (20 s, Lake-reported): 122 s of wall
  clock for `CoreTests`, `SemanticExplorerCases`, `LanguageSpecCases` and
  `KatLangArityLaws` together.

**Estimate for a full migration (2026-11-20, `4c46a0e8`).** Scratch copies outside the tree
added, for each previously unguarded program, one `cacheEntries` guard per
published name and one `cacheTotal` guard, with the numbers of the C# census.
The existing pilots, including the four SEM-2C total-only member guards, were retained. The pilot
copies and these copies were elaborated in two alternating rounds (means below).
All 5,652 added guards passed.

| Corpus | Programs | Added guards | Bytes | Elaboration |
| --- | --- | --- | --- | --- |
| `LanguageSpecCases.lean` | 477 | 705 | 322,825 → 372,710 (+15%) | 15.0 → 21.1 s (+41%) |
| `CoreTests/SemanticGeneratedCases.lean` | 678 | 1,213 | 667,901 → 766,310 (+15%) | 31.1 → 47.7 s (+53%) |
| `SemanticExplorerCases.lean` | 2,570 | 3,734 | 1,046,592 → 1,253,421 (+20%) | 56.8 → 82.6 s (+45%) |
| All three | 3,725 | 5,652 | +355,123 | 102.9 → 151.4 s (+47%) |

Every cache guard is its own evaluation. The 5,652 added guards cover the
3,709 programs outside the pilots. An alternative with one whole name-and-count
guard per program would take 3,725 evaluations across the complete corpus. The SEM-2C copy would be within 5% of that
artifact's 800,000-byte cap. A real migration would also add the expectations'
review: observed and reviewed tables for the explorer and SEM-2C, and
hand-written expectations for the specification, whose canonical oracle must
stay independent of observation.

**Not covered.** The pilots do not observe the cache on the public engine, on
the host-operation programs of SEM-2B, or under cancellation. They compare entry
counts per binding name, not the cached values (the neutral guard holds the
value a program returns) and not cache keys: two bindings of one name in
different scopes are two entries under that name, as in the host-parent corpus.
The same limits hold for the F01 loop cases. The census above predates the F01
decision and the inner-property lifetime rule, and its scratch tools are not in
the tree. Its C# half was repeated on 2026-11-21 with the publication report in
place (a scratch test, not kept): 2,551 explorer surface programs, 541
specification programs, 264 SEM-2C base members and 414 transformation members.
None of those 3,770 runs established a planned frame slot, and the C# routes
agreed on their publication observations. The explorer and SEM-2C entry totals matched the
table's (1,171, 194 and 363). The specification had grown to 541 programs with
392 entries. The Lean half was not repeated for unguarded programs. The five
further language-specification cases proposed in the 2026-11-21 widening report
were outside the original pilots.
The November estimate covered the 3,725 programs in that census. Extending
the checked-in guards requires a separate owner decision. Logs, the census tables and the
scratch tools are in `artifacts/validation/kl-cache-pilots/`.

## Open-target admission evidence (ledger R-1, 2026-11-30)

> **Since the owner decision of 2026-12-12 (option B with B1 (ii), implemented 2026-12-13).** Detached evaluation and the reuse judgment of retained cells (ledger row R-1, retired) are deleted: an exported calculation inherits nothing from its reader, and a retained cell is reused by its key, whoever reads it. This section and the R-1 sections below record the evidence as it stood before. The records they compare (the ordered `open`-target admissions, the held plan events) are still written and still compared between the engines as inert bookkeeping, until a later change removes them, but no reader is judged against them and none of the refusals they explain is given any more: the host-parent cases that were refused through them now answer or keep a refusal of another kind (the formal correspondence ledger's § Retired frozen claims, 2026-12-13, and the [model report](evaluation-without-detachment-model-2026-12.md), § 9.4). The rule text that the references to `evaluator-and-hosting.md` § Detached evaluation of exported properties cite is in git, last present in commit `8483ed50`; its successor is § Exported calculations. Tests named below that pinned only the deleted machinery were retired or re-pinned with the change.
>
> **Since 2026-12-13.** That bookkeeping is removed from both engines, with no change of outcome. The records this section and the sections below compare went with it: the ordered `open`-target admissions, the traces of their consumption and the held plan events' admission evidence (`heldPlanConsumptions`). [HostParentRoutes.lean](../../lean/CoreTests/HostParentRoutes.lean) keeps the checks of route state, allocation order and invocation ticks over the generated programs. The held plan events (`heldPlanEvents`) are still compared, without the detached-evaluation token each event carried, over every plain supplied dotted plan that is no supplied link's receiver (§ The held plan events). The formal correspondence ledger's § Retired frozen claims, 2026-12-13: the bookkeeping of detached evaluation, lists what went.

Until 2026-11-30 the open-target rule of ledger R-1 reached Lean only through its
effects: values, structured refusals, publications, and the C# note counters.
The host-parent artifact now also compares the evidence ITSELF: the ordered target
admissions each consumed `open` selection carries. The comparison is test-only,
and production semantics are unchanged in both engines.

**The sites.** A selection is compared where a retained runtime-alias cell's
computation consumes it at one of eight sites, each with its own generated guard:
- a supplied written name's CALLABLE projection (`openConsumptions`): C#
  `Evaluator.ProjectSuspendedCallable`, Lean `EvalBody.projectNeedWritten` (the name
  arm). The HP-22 open-target witnesses consume their compared selections there (`A = Cap(G(0)).Algorithm`
  projects the plan's callee cell `G`);
- since the receiver-site extension of 2026-11-30, the CALLEE NAME of a supplied
  `X.Algorithm` link's receiver call, looked up by the receiver cell's VALUE
  (`openReceiverConsumptions`; HP-20f's `A = Sel(1).Algorithm` consumes `Sel` there,
  the one consumption the first comparison left out): C# `Evaluator.EvalPlannedCallCounted`
  over the receiver's plan, Lean `NeedPlan.executeAlong`'s callee phase over the cell
  `NeedLink.receiverCell` allocates;
- since 2026-12-01, the CALLEE NAME of a PLANNED `.Algorithm` invocation's written
  receiver call (`openInvocationReceiverConsumptions`; `Mk(k).Algorithm(5)` or
  `(Mk(k).Algorithm)(5)` consumes `Mk`), looked up by the plan's ONE retained receiver
  cell's VALUE — the ordinary invocation receiver read, shared by the plan's VALUE,
  every `Invoke()`, its `.Algorithm` and a loop (D-3): C# `Evaluator.EvalInvocationReceiver`
  over `InvocationReceiverSuspension` (`EvalAlgorithmReceiver`, then the call's callee
  law), Lean `EvalBody.invocationReceiverValue` over the cell `NeedLink.receiverCell`
  allocates with the role `NeedInvocationRole.receiver`. A second extension the same
  day added two receiver shapes read by that cell: a written NAME (`R.Algorithm(5)`
  consumes `R` twice, its identity and then its value, in both engines) and a DOTTED
  CALL from a written head (`Box.Mk(k).Algorithm(5)` consumes `Box` once, inside the
  receiver's memberless dot carrier; `Lib.Box.Mk(k)` consumes `Lib`);
- since 2026-12-01, the HEAD NAME of a supplied link's DOTTED receiver
  (`openReceiverHeadConsumptions`; `A = Box.Mk(0).Algorithm` consumes `Box`, and since
  the second extension a head reached through argumentless edges first:
  `A = Lib.Box.Mk(0).Algorithm` consumes `Lib`), looked
  up by the receiver plan's route classification, the first step of the receiver
  cell's VALUE: C# `Evaluator.ComputePlanRoute` (`ResolveDotReceiver` →
  `ResolveReceiverHead`), Lean `classifyPlanRouteWith`'s `resolveDotReceiver?`;
- the same dotted receiver's head at execution of its member route
  (`openReceiverHeadRepeats`). C# `Evaluator.ResolvePlannedMember` and Lean
  `NeedPlan.calleeAlong` both repeat the lookup under the access state of the
  execution. A refusal during classification leaves no execution to observe;
- since 2026-12-01 (second change that day), the CALLEE NAME of a PLAIN supplied call — a supplied call
  of a written name whose cell is no supplied link's receiver (`openPlainCallConsumptions`;
  `G` and `H` in `Pick(G(k), H(k))`) — looked up by its plan's VALUE execution: C#
  `Evaluator.EvalPlannedCallCounted`, Lean `NeedPlan.executeAlong`'s callee phase, as
  at the link-receiver site, but in the order the cells were DEMANDED;
- since the same change, the HEAD NAME of a PLAIN supplied dotted plan's ROUTE — an
  argument-bearing dot edge over a written head path, no supplied link's receiver
  (`openPlainRouteConsumptions`; `R` in `Use(R.Algorithm(5))`, `Box` in
  `Hold(Box.Mk(0))`) — looked up by the route's classification, which the plan's first
  route-dependent operation runs (its VALUE, `.Arguments`, `.Algorithm`, a loop's setup or
  an `Invoke()`): C# `Evaluator.ComputePlanRoute`, Lean `classifyPlanRouteWith`. A planned
  invocation's NAME receiver is thus consumed here once by its route and twice at the
  planned-invocation receiver site by its later receiver read, each compared at its own
  site. A plain plan's subsequent member-route executions are recorded at
  `PlainRouteRepeat` in C#;
- since 2026-12-02, the CALLEE NAME that EACH `Invoke()` EXECUTION of a plan reads afresh
  (`openInvokeCalleeConsumptions`; `G` in `Twice(G(k))` with
  `Twice(meta r) = r.Invoke() + r.Invoke()`, the fallback `Ext` of `V.Ext(k)` on the
  extension route): C# `Evaluator.InvokePlan` → `EvalPlannedCallCounted`'s callee law (or the
  extension route's fallback lookup), Lean `NeedPlan.invoke` → `NeedPlan.executeAlong`'s
  callee phase (`calleeAlong` → `route.target`), one entry per execution, in execution
  order. The plan's route (classified once, at the plain route-head site), its memoized
  VALUE (once, at the plain-call site) and its callee cell's memoized projection (once, at
  the supplied-name site) stay at their own sites. Member routes read their receiver
  head again, and the `.Algorithm` route reads its callee cell.

Other consuming sites are observed in C# but not compared: a list element's call (a plan
in Lean, an element cell outside every plan in C#), the head of a dotted plan's callee path
projected after `.Algorithm` or a loop's setup (HP-25c…f; a written callee name's cell is
projected at the supplied-name site, HP-28d), any other callee or value lookup, a dotted
receiver whose head is no written name, every other receiver head, a `.string`
receiver, and an alias step or other route decision. HP-25c…f each record one
callee-cell projection at `Other`. The C# traces also retain plain plans' member-route
executions. Lean's plan-state guards distinguish a recorded route and a refused VALUE,
but do not reconstruct the order of those plain-plan executions; since 2026-12-07 the
held plan events order them, with the route's classification and the callee-cell projection
of HP-25c…f, and compare each decision, and since 2026-12-08 each event's open evidence
(`heldPlanConsumptions`; § Plan identity and the events' admission evidence below).

**C#.** `EvaluationObservations.OpenSelections` (`OpenSelectionObservations`) is
an opt-in, bounded, synchronized recorder that keeps strings, serials and receiver ordinals only.
`Evaluator.AdmitOpenAccess` records each consumption before its first note. The
record holds the cell's alias, the selected member and its admission's owners,
the provider, and the selection's target evidence: the earlier consulted levels'
first, each remembered range (`OpenTargetAdmission.Repeat`) expanded the way the
production replay expands it, each step under the frame of its outermost occurrence.
Each replay writes its notes to its own entry. A supplied name's projection passes
its site to the lookup (`LookupSuppliedNameObserved`). A receiver's callee is
attributed without touching the callee law's signatures (`ResolveNamedAlgorithm` is
bound by reflection in `OpenLevelResolutionReuseTests`, and the lookup helpers sit in
calibrated frames): `LinkSuspension` registers a newly allocated receiver when the
supplied link's receiver calls a written name. `NoteLinkReceiver` assigns up to 1,024
ordinals by default and holds the plan keys weakly. Exhausting the bound rejects the
comparison, including when those receivers selected structural callees.
The observed branch of the plan's VALUE execution
(`ResolvePlannedCalleeObserved`, never on `Invoke()`) runs the unchanged `ResolveCallee`
inside a thread-local attribution scope on the run's observer (`OpenSelectionObservations.Attribute`). The scope is
taken once, by a consumption of the same name in the very context (call-stack object)
and thread (`TakeAttribution`). The law's name arm consumes that selection first, so a
later consumption — an alias normalization's, in a pushed context — keeps its site.
The two later sites follow the same pattern, with their own registries and ordinals.
`NoteLinkReceiver` also registers a supplied link's dotted receiver over a written
name (`Box.Mk(0)`), and `ComputePlanRoute`'s observed branch
(`ResolvePlanReceiverObserved`) runs the unchanged `ResolveDotReceiver` inside a
thread scope for the head name: a route is computed inside one synchronous attempt
(the async engine runs `PlanRouteOf` through `ResolveAsync`), and the head arm's
lookup is its first consumption. `LinkSuspension.NewReceiver` registers a planned
invocation's receiver cell over a call of a written name (`NoteInvocationReceiver`,
keyed weakly by its `InvocationReceiverSuspension`), and the cell's observed VALUE
(`EvalAlgorithmReceiverObserved` and its async twin, a new identical twin pair) runs
the unchanged `EvalAlgorithmReceiver` inside a FLOW scope (`AttributeFlow`): the async
twin may resume on another thread between the scope and the lookup, so a flow scope is
keyed by its call stack, innermost first. A call of a written name consumes its callee
in that context. A name receiver can take the same scope twice. A dotted-call receiver
takes its scope only in the pushed carrier context. The start of each lexical lookup
supplies its own level counters. The two plain sites reuse the two thread scopes of
the plan's own execution and route: `ResolvePlannedCalleeObserved` (the plan's VALUE,
never `Invoke()`) and `ResolvePlanReceiverObserved` attribute a plan that no link
registry holds, in a context an input record marks (`Evaluator.PlanLookupSite`), to
`PlainCallCallee` or `PlainRouteHead`, at an ordinal its first attribution assigns
(`OpenSelectionObservations.PlainPlanOrdinal`). A run that keeps no plans, and a list
element, evaluate such a call outside every plan, where nothing attributes it.
The invoke site opens a thread-local attribution at the written callee's resolution in
`ResolvePlannedCalleeObserved` or at the extension fallback in `ResolvePlannedExtensionName`.
The async route runs each resolution through the same resolution adapter. Each named callee
lookup receives its own ordinal and open-level counter baseline after route classification.
The member and intrinsic branches never enter either named-callee lookup.
`OpenConsumptionTrace.Normalize` checks that each replay noted a prefix of its evidence
and the whole list on a successful run, that no compared link receiver ran outside an
invocation plan (only a run that keeps no plans has one, and its lookup could not be
attributed), that receiver ordinals rise at each site with one consecutive repeat
for a name receiver's two reads, that each plain plan classified its route at most once,
that a repeated head lookup followed the same plan's classification, and that no `Invoke()`
execution consumed twice. The recorder marks a target-step refusal where the
admission fails, even when the refused step is the last one.
A receiver whose name resolves structurally has no open selection to record. The
Lean guard and the hand-written witness expectations check the count and contents of
the open selections. The generic, optimized and suspending async routes must agree on
all eight lists and on the names consumed at other sites.

**Lean.** The model records no trace, because `EvalState` has no observation field.
The generated `openConsumptions` reads each occurrence from one plain run's final
state. The candidates are the cells whose suspension is a written name supplied in a
context a retained cell marked (`EvalCtx.inputRecord`) and whose CALLABLE projection
ran (`NeedCell.callable`). A definitional check pins the first action of the name
projection to `lookupLexicalPropertyNoted owner name caller`. Its raw selection
is state-free (`MemberSettled.lookup_admissions_everywhere`), so the
guard evaluates `lookupLexicalPropertyRaw` there and obtains that consumption's
`ResolvedProperty.openAdmissions`. `noteOpenAccess_order` notes those admissions
in order before the member. Lean returns `none` if the final heap exceeds 1,024
cells or a compared lookup exceeds 4,096 steps. Every equality guard requires
`some`, including the guards for empty observations. The receiver site's
`openReceiverConsumptions` reads the receiver cells of supplied links
(`suppliedLinkReceivers`: no planned invocation's callee link, no parameter receiver)
whose suspension is a call of a written name in a marked context and whose VALUE began
(`NeedCell.state` is no longer `suspended`; `NeedDemand.step` is its only writer, so a
cell's VALUE begins once). Its definitional checks pin one hop each:
`NeedLink.decodeCallee` establishes the receiver and demands it at once; the VALUE of a
suspended call of a written name is its plan's execution, whose route the classifier
decides without a lookup (`pure .call`); `NeedPlan.executeAlong`'s first phase is
`resolveCalleeAlg`, whose name arm `resolveAlg` → `lookupLexical` →
`lookupLexicalProperty` begins with `lookupLexicalPropertyNoted owner name caller`. The
same state-free recomputation (`openConsumptionOf?`) serves every site.
`openInvocationReceiverConsumptions` reads the cells marked `NeedInvocationRole.receiver`
whose edge's receiver is a call of a written name, in a marked context, whose VALUE
began. Its checks pin: `NeedLink.supplyReceiver .link` allocates one cell over the
link's own edge, born with that role (`allocateNeedAs`, the only writer of a cell's role);
both readers of a link's receiver cell — `NeedLink.decodeCallee` and
`EvalBody.plannedLinkCallable`, the only callers of `receiverCell` — demand it at once;
an argumentless edge is no plan, so the cell's VALUE is `evalSuppliedAt`, which reads a
marked cell through `EvalBody.invocationReceiverValue`; a call has no receiver
identity (`resolveDotReceiver?`'s attempt fails with `notAnAlgorithm` before it reads
or writes state), so the call is evaluated, and `evalCallCountedExpr`'s first step is
`resolveCalleeAlg`, pinned above. A NAME receiver's read resolves its identity first
(the `.resolve` arm's noted lookup) and, for an identified receiver, ends with
`evalDotStringReceiverValue`, whose `.resolve` arm begins with the same noted lookup (an
unidentified one is evaluated, and a name's evaluation begins with it too).
`nameReceiverReachedValue` replays the public run with the maintained breakpoint replay
(*The replay's prefix property* below): a replay that stops at the cell's VALUE entry (the
call `evalSuppliedAt` at its address) must stop, and the answer is whether a replay that stops
at its value read stops — the first `evalCounted` or `evalDotStringReceiverValue` call over
the receiver's written name entered while the cell's VALUE is in flight (`evaluating`); the
identity resolution before it makes no such call. This distinguishes refusal during identity
resolution (HP-25m, one lookup) from a failing property body (HP-26l, two). Until December
2026 a hand-rolled probe intercepted the cell's body at a fuel layout of its own; it is now
an instance of the proven replay, with the same answers on every case.
A DOTTED-CALL receiver has the identity of its
memberless dot carrier (`resolveAlg`, a fresh runtime declaration wired to the caller,
no lookup); the read evaluates the carrier's zero-argument output, which enters the
carrier (`enterAlgorithmBody`, for this body `ctx.push carrier`) and evaluates its one
row, the edge, as a dot call that resolves its receiver path first. Each hop is pinned
definitionally, and `openCarrierLookup` enters a carrier the same way; only the
carrier's runtime declaration serial, which the final heap does not keep, comes from
the final state, and a body with no members, opens or parameters selects nothing by
it. C# evaluates the same carrier (`Evaluator.ResolveDotCallAlgorithm`) and attributes
the lookup one push below the receiver's context (`Evaluator.IsPushedOnce`).
`openReceiverHeadConsumptions` reads the supplied links' receiver cells whose
suspension is `X.M(args)` over a written head path (`openHeadName?`: a name, or a name
followed by argumentless edges), in a marked context, whose VALUE began. Its checks pin:
such a cell's VALUE first decides its plan's route (`NeedDemand.suspendedValue`); a fresh
cell's route is unrecorded, so it is classified (as `InvocationPlan.routeOf_fresh`
states); a dot form's classification resolves its whole receiver path first, an
argumentless edge resolves its own receiver first, and a written name's resolution
begins with the noted lookup.
`openPlainCallConsumptions` and `openPlainRouteConsumptions` read their occurrences from
the same final state — the plain supplied call cells (no supplied link's receiver) whose
VALUE began, and the plain dotted plans over a written head path whose route was
classified, both in a marked context — and order them by OBSERVING the run, because the
heap records only allocation order. The replay is the maintained `KatLang.BreakpointReplay`
(`lean/KatLangArityLaws/BreakpointReplay.lean`; *The replay's prefix property* below):
`openBreakAt stop` is `evalFuel`, except that a recursive call whose entry satisfies `stop` —
a predicate of the call and its entry state — ends the run with THE incomplete outcome,
which escapes every handler. `openRunRoot?` checks the received expression before identification.
A scope carrying both a host token and an activation leaves no root to replay. For inputs
that pass this check, `openRunStops` replays the public run of an algorithm root
accepting zero inputs whose ordinary run completes at `initialFuel`, the fuel production
tries first (`openRunRoot?`; `runResultM_eq_openNameRun` pins that run to the public entry),
and reports whether it stopped. Each compared cell has a
monotone TRACE: its VALUE began (`NeedCell.state` left `suspended`; a new definitional pin
shows that `NeedDemand.step`, the field's only writer, marks a suspended cell `evaluating`
before it computes), and for a route also that its route was recorded (`NeedCell.route`,
written once, right after the classification: pin (2) of the head site). No other compared
cell's trace flips between a trace's flip and its cell's lookup in the measured cases. A plan of a call of a
written name classifies its route without a lookup and its execution's first phase is the
callee's lookup. A dotted plan's classification begins with its head's lookup. The comparison
assumes that resolving the remaining path demands no other compared plan before the route
is recorded. Runtime-target aliases along a path can demand cells, so the order argument
does not extend to such nested classifications. `openDemandOrder` replays the run twice for each pair of compared cells,
asking whether some call boundary sees the first's trace set and the second's not, and
the converse; exactly one must hold, or the guard fails. The allocation order stays
readable as `openPlainCallOrder` and `openPlainRouteOrder` (Lean only).

An early classification can consume a selection and fail while the plan's VALUE is
still suspended. For a minimal change to HP-25m, use `7` for `EARLY` and
`Cap(v).Arguments.count` for `LATE`, keeping the two exposure overrides and the rows
`P, A(1), Q`. Serving `Q` now refuses the first lookup of `R` at `Sub`. Lean's
`NeedPlan.routeOf` writes the route only on success. Its cell ends with
`route=none value=suspended`, the same fields as a plan nobody classified. For a marked
plain plan with an open-provided head in this state, `openPlainRouteCells` returns
`none` for the whole case. The finite comparison excludes this ambiguity. HP-26j's
refused classification remains visible because its VALUE had begun.

`openInvokeCalleeConsumptions` (the invoke site, December 2026) reads its candidates from
the same final state: the plans whose executions re-read a written callee name
(`openInvokeCallee?`: a call of a written name, or a dotted plan whose recorded route is the
extension route and whose fallback is a written name), supplied in a marked context, whose
callee an `open` provided. `openConsumptionOf?` gives the evidence, which is the same for every
execution of one plan (one context, one state-free lookup). The EXECUTIONS are observed:
one replay per candidate plan and per value of the run's `tick()` counter
(`EvalState.tickCounter`, language state that only `runTick` advances) stops at an `Invoke()`
of that plan — the call `invokeCallReferenceValue` over a reference to it (`openInvokeOf`) —
entered while the counter has that value. Each compared callee ticks once in its body, after
its callee lookup, so the counter numbers the executions in order; a counter value at which
two plans stop is refused (`none`). Definitional pins: `EvalBody.invokeCallReferenceValue`
over a reference is `NeedPlan.invoke` over its plan; `NeedPlan.execute` reads the route and
then runs `executeAlong`; a recorded route is returned without a classification;
`calleeAlong` on the call and extension routes is `route.target` of the effective callee, an
extension's effective callee is its fallback, and pin (3) of the receiver site gives the
callee phase's noted lookup.

**The replay's prefix property (kernel theorems, December 2026).**
At the same fuel, the replay visits the ordinary evaluator's calls in the same order, with
the same entry states, through and including the first match. A match returns the canonical
incomplete outcome. With no match, the replay returns the ordinary outcome and final state.

- `EvaluatorDialogue.evalStep_sequential` constructs the ordered requests of each production
  body. A recursive call contributes one request. A bind continues from its preceding
  answer and state. Ordinary failures take the body's error path. An incomplete child exits
  before the continuation, including through probes, context handlers and detached serving.
  A memoized return contributes only the calls made before that return.
- `body_run` equates the constructed body to `evalStep` for every recursive answer.
  `history_prefix` then truncates the ordinary trace at its first matching entry by induction
  on fuel. Fuel zero contributes no entry.
- `BreakpointReplay.openBreakAt_ordered_prefix` identifies both histories with the actual
  fuel-indexed computations. `openRunStops_firstStop` equates the bit the differential reads
  with existence of a first matching ordinary entry after public-root admission. Admission is
  the lifted pure check, so those entries start at the run's entry state. The root check
  excludes ordinary fuel exhaustion.

The generated artifact imports the proof. The remaining assumptions concern the position of
each event relative to its lookup.

- the VALUE trace of a plain call flips before the callee lookup with exactly one call
  entry between them: `NeedDemand.step` marks the cell `evaluating`, a call of a written
  name is classified without a call (`pure .call`), and the first call the execution
  enters is `resolveCalleeAlg` of that name, whose first consuming step is the noted
  lookup — all pinned definitionally, nothing assumed;
- the ROUTE trace of a plain dotted plan flips right AFTER the classification's head
  lookup (the route is recorded once the classification returns). Assumed: no other
  compared trace flips in between; the classification demands no cell unless the head's
  binding is a runtime-target alias, which no compared witness selects;
- a name receiver's VALUE read is the first `evalCounted` or `evalDotStringReceiverValue`
  call over the written name entered while the receiver cell is `evaluating`; the identity
  resolution before it makes no such call (pinned for the compared shapes);
- at the invoke site the stop point is the `Invoke()` call itself; from it the execution
  reads its route (recorded after the first execution; an extension's first classification
  reads its head first, at the plain route-head site) and enters its callee phase, whose
  first consuming step is the callee's noted lookup (pinned). Assumed: each compared callee
  ticks once after a successful lookup and before the next compared
  `Invoke()`; the HP-28 callees do (`G(x) = x + tick()`), and each case's reviewed tick
  count (`HostParentCase.ExpectedTickCount`) is compared across the engines by the
  corpus-wide comparison: the generator requires it of C#'s generic, optimized and
  suspending async routes before it writes the case's Lean tick guard
  (`HostParentDifferentialTests.RequireReviewedTicks`), as it does for every host-parent
  case with a reviewed count. Every case that names a tick builtin or executes `tick()` must
  have one (`HostParentDifferentialTests.ReviewedTicks`). The harness requires those three
  routes to agree on the final count of every case (`HostParentDifferentialHarness.RequireTickAgreement`).
  `InvokeSite_ReadsTheCalleeAtEveryExecution_AndEverythingElseOnce` requires a reviewed
  count of every HP-28 case. An execution that
  failed before ticking and was followed by another `Invoke()` of the same plan would merge
  with it. HP-28f has one refused read and ends before a tick. The HP-28 guards also compare
  the tick counter at each C# invoke-callee lookup with the Lean replay's counter at entry.
  HP-28b and HP-28d give `[0, 2]` around the intervening VALUE or projected call, and HP-28h
  gives `[1]` after the first VALUE.

**Occurrences and their order.** Each compared occurrence belongs to one cell or one
execution in both engines: a supplied name's projection runs once per cell
(`NeedCell.callable`, C#'s memoized projection), a receiver's VALUE once (`NeedCell.state`,
C#'s single flight), and each `Invoke()` execution reads its callee once, under its own
ordinal. C# lists the consumptions in the order they happened. Lean scans the heap in
allocation order and uses the replays for the two plain sites and the invoke site. At the link receiver site the two orders
coincide by construction: a link's receiver cell is allocated by the first channel
that needs it, which demands it at once, and the callee lookup is the first consuming
step of that demand, so no other receiver is allocated in between (on every C# route
`Normalize` checks the rising ordinals). HP-24d separates this order from the links'
own: `Both(Mk(k).Algorithm, Mk2(k).Algorithm)` allocates the link cells in that order,
`Both(f, g)` invokes `g` first, so `Mk2`'s receiver is allocated and consumed first, and
both traces list `Mk2` first; the written order is guarded as wrong. A plain supplied
cell has no such property: HP-24f's `Pick(G(k), H(k))` allocates `G(k)`'s cell first and
`Pick(a, b) = b + a` demands `H(k)` first. C# consumes `H`, then `G`. Lean's final heap
holds the cells in the order `G, H` and records no demand order (`openPlainCallOrder`,
guarded as the reviewed `G, H` and as not the demand order `H, G`), so the two plain
sites are compared in the order the breakpoint replays observe, `H, G` in both engines.

The two later sites have the same order witness, which is why they are compared in
order. A planned invocation's receiver cell is allocated by `receiverCell` from one of
its two readers, which demand it at once, and the callee lookup of its receiver call is
the first consuming step of that demand. A supplied link's dotted receiver is allocated
and demanded the same way, and its route classification's head lookup is the first
consuming step. HP-24k (`Both(f, g) = g + f` over `Mk(k).Algorithm(5)` and
`Mk2(k).Algorithm(5)`) and HP-24q (`Both` invoking `g` over `Box.Mk(k).Algorithm` and
`Kit.Mk2(k).Algorithm`) start their second-written receiver first: both traces list
`Mk2` and `Kit` first, and the written order is guarded as wrong. A planned invocation
reads its receiver once for the plan (D-3): HP-24m invokes one captured plan twice,
and its one receiver cell consumes `Mk` once (one `tick()` in `Mk`'s body, pinned in
both engines). Repeated lookups stay separate entries: HP-24l's two plans over `Mk(k)`
in each of two activations of `F` give four lookups, equal in pairs, and HP-24r's two
links over `Box.Mk(k)` give two equal head lookups. A set of lookups would keep half of
them; the collapsed lists, and HP-24l's activations interleaved, are guarded as wrong.

**The receiver head's repeat (owner decision of 2026-12-05, option (a)).** C#
began resolving the member path again at every execution of a member-routed
plan (`Evaluator.ResolvePlannedMember`, with its async twin through `ResolveAsync`).
That ended the disagreement on HP-25a…h. Both engines initially refused the
late execution. Since the decision of 2026-12-12 (option B), both admit it.
The [held member call test](../../dotnet/tests/KatLang.Tests/HostParentDifferential/HostParentDifferentialTests.cs)
requires agreement on the value and cache publications for all eight.

On 2026-12-05 the comparison covered the repeat of a supplied link's dotted
receiver (`openReceiverHeadRepeats`, `ReceiverHeads_EachMemberRouteExecutionConsumesItsHeadAgain_InBothEngines`).
C# recorded a plain plan's repeats at `PlainRouteRepeat`
(`EarlyRoute_EachExecutionSelectsTheHeldMemberAgain`). The comparison added
each execution's decision on 2026-12-07 (§ The held plan events) and its
admission evidence on 2026-12-08. The source witnesses W, WC1, WC2 and a repeated invocation are corpus cases HP-25o…t
(`evaluator-and-hosting.md` § Detached evaluation of exported properties, "THE HELD MEMBER
CALL"). The following account records the earlier behavior and the experiments
that led to the decision.

Before the decision, on the member route,
Lean's `NeedPlan.executeAlong` resolves the member path again in its callee phase
(`calleeAlong` → `resolveCalleeAlg` → `projectNeedStructuralMember`, whose head arm
begins with `lookupLexicalPropertyNoted owner name caller` and whose member step notes
the member access) on EVERY execution — the plan's VALUE and each `Invoke()`. C#
executes over the member its route selected (`ComputePlanRoute` keeps it as
`PlanRoute.Wired`, `DispatchPlannedDotCounted` reuses it). Both engines record the
route once, at the first route-dependent operation whose classification succeeds, and
both project the callee cell
that `.Algorithm` and a loop's step read from the argumentless path (C#
`CalleeCellOf` → `SupplyCell`), so only the execution's callee phase differs. The
comparison did not fold the two: `openReceiverHeadRepeats` reconstructed Lean's second
occurrences from the cells whose recorded route is the member route `.call`, pinned for
HP-24o/q/r and HP-26a/c/d as the C# head entries and for HP-24p and HP-26b (refused
before the route is recorded) as none, and a C# test checked that C# consumed each head
once.

The Option E version of HP-25a…n uses a completed map of opaque argument views. In `P.count, A(1), Q`, counting the list does no work on the stored view. `Q = P[0][0] + 0` demands the original cell after the route decision. HP-25a…h expect the first output 1, the early result and the final value 2. Both engines publish P and Q once each. HP-25o…x retain the same event distinctions with a view in place of a list, counting the view until a later selection is intended. Repeated invocation explicitly executes again after Q. The original source of W still runs separately as a control. The dated comparison below records the former list-based schedule.

The smallest open-step witness here is HP-25a. Its source template and the two
host exposure overrides are in `HostParentDifferentialCorpus.cs` (`EarlyOpen`,
`MisExposedSource`). The override is part of the input. The following commands
exercise the C# witnesses from the repository root and the encoded programs in Lean.

```powershell
dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter "FullyQualifiedName~HeldMemberCallWitnesses_BothEnginesAdmitTheExecution_WithLeansValueAndPublications"
Push-Location ./lean
lake build CoreTests.HostParentDifferential
Pop-Location
```

*How the engines differed on 2026-12-01 (`2c8701d2`).* At the repeated note,
`CellRecords.lateRefused` checks the currently served owners and the readers admitted
to the input record or a record it forwards to. In HP-24o/q/r the immediate second note
is admitted with the same observations. In HP-24p the first refusal stops classification
before execution. A route decided EARLY
separates the notes. HP-25 builds that schedule (HP-25i is the same program correctly
classified). `Hold(v)` holds the plan `Box.Mk(0)` written in `A`'s row; the falsely
exported `P = A(0)` is admitted to `A`'s cell first and takes a lazy position
`[1].map{ n + v }`; the attached row's `A(1)` then decides the route early —
`Cap(v).Arguments.count` (HP-25a/b), `Cap(v).Algorithm(5)` (HP-25c/d) or the setup of
`repeat(v, 2)` (HP-25e/f) — consuming `Box` through `open Lib.Sub` while nothing
detached is served; the falsely exported `Q = P[0] + 0` finally executes the plan, its
VALUE (a/c/e) or `Cap(v).Invoke()` (b/d/f), while it serves `y`'s activation. C# returns
`S[L[2], 1, 2]` (`S[L[2], 6, 2]` after `.Algorithm`, `S[L[2], 2, 2]` after the loop)
and publishes `P` and `Q`; Lean refuses `Q` at the step `Sub` (`localOnlyProperty`,
captured) and publishes `P` only. HP-25g/h do the same through a local-only MEMBER
access instead of an `open` step (`Box.Mk`, `Mk` capturing `y`): Lean refuses at `Mk`.
These eight cases were the corpus's only reviewed divergences until the owner decision
of 2026-12-05. Their guards pinned Lean's neutral text, refusal payload and publications
and that it was not C#'s observation, and `openPlanRouteStates` pinned Lean's plan state:
route `call` recorded — the early classification consumed the head and was admitted —
and the VALUE refused, or never run after `Invoke()`. C#'s own account then: the head was
consumed once (`.Arguments`) or twice (`.Algorithm` and the loop also project the callee
cell), always whole and admitted, and never at the execution. On 2026-12-05 the
execution began consuming it again and both engines refused it until option B
(`EarlyRoute_EachExecutionSelectsTheHeldMemberAgain`). The controls then had one outcome
in both engines: without an early route the late classification is itself refused
(HP-25j at `Sub`, HP-25l at `Mk`; the plan's route stays unrecorded); a late execution
the attached row demands succeeds (HP-25k); and a planned invocation over a NAME
receiver, whose receiver both engines read at the execution, is refused there in both
(HP-25m; HP-25n correctly classified). All eight formerly divergent witnesses force the exposure
of two properties in an otherwise elaborated tree. HP-25i uses the front end's original
classification and both engines succeed.

*Causality (measured 2026-12-01 with scratch mutants, not kept; the kit is in the
ignored `artifacts/validation/r1-head-repeat/`).* A Lean mutant whose member route
resolves its callee in a context without an input record gives all eight witnesses C#'s
values and publications, keeps every control, and keeps every guard of the 228
earlier host-parent cases; the generated pin that the callee phase is the noted callee
law fails, as it must. A C# mutant whose member route re-resolves
`dot.ArgumentlessEdge()` on every execution refuses all eight with Lean's payloads and
keeps every control.

*Options considered before the 2026-12-05 decision.* (a) C# resolves the member path at every execution,
as Lean does: C# then refuses these schedules; the cost is one noted path resolution
per member-route execution. (b) Lean's route carries the selected member, as C# does:
Lean then returns these values; the cost is in the laws that unfold `calleeAlong` and
`executeAlong`. Building `KatLangArityLaws` against the scratch Lean mutant above,
`InvocationPlan.disciplined_calleeAlong`, `PlanActiveCells`' and `EvaluatorMemoLinks`'
twins of it need a case split on the written form, and `PlanConservativity.calleeAlong_target`
states the very equation the change breaks (off the `.algorithm` and `.intrinsic` routes the
callee phase IS `route.target eff.callee eff.caller`), so its statement and its users change;
the modules below those four were not reached, so this is a lower bound. The Lean
mutant still performed the lookup and measured the effect of suppressing its notes.
A route carrying the selected member would also change the route representation.

(c) A state/outcome equivalence law for omitting the repeat needs premises. For each
replayed activation, the execution-time state must admit the note
(`CellRecords.lateRefused` is false) and recording it must leave the observable input
records unchanged, including forwarded records. A law about the whole path must also
account for which member it resolves and any other observable state it touches.
These are proof obligations. HP-25a…h refute unconditional equivalence: `P` was
admitted **before** classification, and serving `Q` makes the later note fail.
Counting readers admitted between classification and execution misses that case.
Option (c) would have left HP-25a…h divergent. The experiment alone could
not decide whether R-1 should refuse the served reader (Lean) or accept the
earlier consumption (C#). The owner chose (a).

*From ordinary source (2026-12-02; W was an agreed refusal from the owner decision of
2026-12-05 until option B on 2026-12-12, and answers since. The owner settled static exposure on 2026-12-06, as recorded below).* HP-25a…h force two exposures; the tracked replay
[`experiments/receiver-head/`](experiments/receiver-head/README.md) (`409074d9`; CI
builds it, `16ad4b03`, and does not run it) retains HP-25a as its forced calibration.
All 29 source variants use the exposures produced by elaboration. Its witness W is parsed and
elaborated by the production front end, and Lean's exposure judgment derives the same
classification (`exposureAgrees`): `P` and `Q` exported, `Box.Mk` requiring `F`'s `y`.
The root aliases `B = F(1).Algorithm` and `A = B(0).Algorithm` lead the exported readers
back into `F(1)`, where `A`'s computation holds the plan `Box.Mk(5)`. The rows
`B(7), A(0), B(1), A(1), B(2)` admit `P` to `A`'s cell, select the member early in the
attached row `A(1)`, and execute the plan while `Q` is served. Re-run on `main` @
`d4f44922` with the replay's commands:

| Source | C# | Lean | Published by C# / Lean |
|---|---|---|---|
| W | `S[7, L[6], L[6], 1, 6]`, emitted 5 | `localOnlyProperty [Mk, captured]` | P,Q / P |
| WC1: `A(1)` → `A(0)` | `localOnlyProperty [Mk, captured]` | Same | P / P |
| WC4: `B(1)` and `A(1)` exchanged | `localOnlyProperty [A, exported]` | Same | None / none |

W is this section's divergence with a CORRECT classification. Its readers are exported
because nothing they read statically needs `y`, and the second consumption of `Mk` is
decided as in HP-25g. WC1 and WC4 are AGREED refusals of a correctly classified program.
Without an early route both engines refuse the first access of `Mk` under `Q`; with the
route selected before `P` is admitted both refuse `P`'s reuse of `A` before its channel
runs. The evidence therefore separates two owner decisions. The first is the one above,
which engine executes W correctly. Option (a) or (b) settles W only: WC1's refusal is the
plan's first consumption and WC4's is the reuse judgment, and neither option changes
those. The second is the static exposure judgment: whether a classification should
account for what a returned callable leads an exported evaluation back to, or such
programs stay refused (`evaluator-and-hosting.md` § Detached evaluation of exported
properties, "Neutrality"). None of these programs is a conformance case. Until
2026-12-02 WC4's C# message called the exported `A` local-only
(``Property 'A' on `an enclosing call` is local-only.``). It now says that `A`'s binding
cannot be reused because its computation read an input of an enclosing call; the code,
payload and position are unchanged (`RetainedCellReuseMessageTests`).
*(2026-12-07: by the owner decision of that day WC4's refusal carries the reason
`NamedAliasReuse`, so its payload is `[A, exported, namedAliasReuse]` and its message ends
``Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.``;
WC1's access of `Mk` keeps the default reason. The table above records the 2026-12-02 re-run.)*
*(2026-12-08: WC4 is tracked as the comparable host-parent case HP-25u, which pins that payload
and no publication in both engines; § Plan identity and the events' admission evidence.)*

*Static exposure and returned callables (owner decision recorded 2026-12-06, Option K).*
Classify a property's exposure from the names, member paths and opens its declaration
statically selects, including the enclosing-parameter requirements of those declarations.
Following a call result or a returned `.Algorithm` value adds no static requirement of its
own. An exported evaluation refuses a read when it reaches an input of the enclosing
invocation it detached. Each invocation has its own identity, and structural access such as
`F.P` stays available. W, WC1 and WC4 therefore stay
agreed refusals and remain outside the conformance corpus. The rule's minimal witness is the
portable case `exported-property-refused-through-callable-of-its-own-call`
(`conformance/features/call-reference-demand.json`, category `access-boundaries`): with
`Cap(meta r) = r`, `F(y) = { G(k) = if(k == 0, y, P) ⏎ P = B(0) + 0 ⏎ Cap(G(0)) }` and
`B = F(1).Algorithm`, only the last row varies. Observed on `main` @ `eb7916d4` with the case
added:

| Last row(s) | C# (plain, counted, generic, optimized, async) | Lean | `P` published by C# / Lean |
|---|---|---|---|
| `B(1)` (the case) | `unknownName [y]` at the `y` of `G` | Same | 0 / 0 |
| `F.P` (probe 0) | `ok raw=1 n=1` | Same | 1 / 1 |
| `C = F(2).Algorithm`, `C(1)` (probe 1) | `ok raw=1 n=1` | Same | 1 / 1 |

In all three programs Lean derives the front end's classification. `exposureAgrees` holds,
with `P` exported and `G` requiring `F`'s `y`. In `B(1)`, the retained cell of `B` has
recorded no input reads and admits `P`. Execution then reaches the captured parameter `y`
and fails there. The case's outcome, payload and publications are required of C# by
`LanguageSpecRunnerTests` and of Lean by the generated `lean/LanguageSpecCases.lean`
(§ Cache publications). Until 2026-12-07 the probes were checked by the surface runners only,
and their Lean column came from a scratch replay of the same elaborated trees. Since
2026-12-08 the case and both probes are also the judged host-parent cases HP-39a…c
(`HostParentDifferentialCorpus`, built from the case's full source with only the last row(s)
replaced; `HostParentDifferentialTests.OptionKPortableCase_HostParentRowsAreItsWorksheetAndProbes`
requires each to equal the spec case's source or probe). Their generated guards in
`lean/CoreTests/HostParentDifferential.lean` compare the outcome, the error payload `["y"]`
or the structural value, `P`'s cache entries (0, 1, 1) and the cache total, `exposureAgrees`,
and `!exposureAgrees (eraseExposure …)`. They stay separate from HP-32f/g. C#'s rendered
message for `B(1)` also changed on 2026-12-08. It names the exported property and the
invocation it detached: `… while evaluating property P: … parameter 'y' is an input of the
enclosing call to F, not of an exported (self-contained) property: Unknown name: y`. Kind,
payload, span and publications are unchanged, and the engines still compare only the
innermost kind and payload (`evaluator-and-hosting.md` § Detached evaluation of exported
properties).

*An alias with no property of its own (2026-12-04).* The same kind of route reaches the
refusal of an inline alias block, which carries the placeholders of Lean's
`aliasReuseRefusal`. With `Cap(meta r) = r`, `Wrap(g) = Cap(g(0))`,
`F(y) = { P = X.Algorithm(5) ⏎ Sel(k) = if(k == 0, Wrap({ y.M }), if(k == 1, P, 7)) ⏎ Cap(Sel(0)) }`,
`B = F({ M(k) = k + 1 }).Algorithm`, `X = B(0)` and the rows
`B(7), X.Algorithm(0), B(1)`, the root row establishes the cell of `{ y.M }`. That cell
reads `F`'s `y`, and the exported `P` reuses it inside `F`'s call. A scratch replay
(`artifacts/validation/propertyless-alias/`, not tracked) found `exposureAgrees`. Both
engines returned the same refusal,
`localOnlyProperty "an enclosing call" "alias" .localConditional`. With `P` first, both
refuse its own read of `y` (`unknownName`). This is an agreed refusal, not a divergence.
Since 2026-12-04 the program and its reader-first control are the host-parent cases HP-29a/b
(`HostParentDifferentialCorpus.UnnamedAliasReuse`, the source `RetainedCellReuseMessageTests` reads). Their generated guards
compare the outcome and error payload (`["alias", "conditional", "unnamedAliasReuse"]`, and `["y"]` for the control), the
cache entries and all eight open-consumption sites, which are empty. They also guard `exposureAgrees` and
`!exposureAgrees (eraseExposure …)`, the judgment the scratch replay checked.
Its C# message explained the placeholder exposure by conditional algorithms, although the
program declares no conditional family. Since 2026-12-04 it says that the binding of an unnamed
alias cannot be reused because it depends on an input from an enclosing call. A host-built
conditional member can carry the same description, name and exposure, so by the owner's
decision of 2026-12-04 the refusal has a reason of its own in both engines: Lean
`LocalOnlyReason.unnamedAliasReuse`, C# `LocalOnlyPropertyReason.UnnamedAliasReuse`, set by
`aliasReuseRefusal` and `Evaluator.AliasCellInputs.Refusal` and by nothing else. Every other
refusal has the default reason, which adds no name to the shared payload. The code, the
earlier fields, the message and the position are unchanged. The host-built collision control HP-29c
(`HostParentDifferentialCorpus.ConditionalMemberWithTheUnnamedAliasFields`) is a conditional
family named `an enclosing call` whose branch declares `alias`; both engines refuse reading
it with `["alias", "conditional"]` and the default reason (`RetainedCellReuseMessageTests`,
`LocalOnlyReasonPublicContractTests`).

**Named aliases (owner decision of 2026-12-07).** The refusal of an alias with a property of
its own reports the alias's actual name and declared exposure and, since 2026-12-07, the reason
`namedAliasReuse` (C# `LocalOnlyPropertyReason.NamedAliasReuse`), given by the same refusal site
and by nothing else. The default reason had explained an access refused for that exposure,
although an exported alias is not local-only. The shared payload appends `namedAliasReuse`, so
the generated expectations of the local-only aliases HP-19a, c, d, e, p, u, x, z, HP-20a, d, f, h
and HP-22b, e, g are `["A", "captured", "namedAliasReuse"]`, and those of the exported HP-32f/g
and their two portable cases `["A", "exported", "namedAliasReuse"]`. A direct access to a
local-only member keeps the default reason: WC1's `Box.Mk` and every other `localOnlyProperty`
expectation of the corpora are unchanged. Three projection guards pin the named exported, the
named captured and the default exported payloads. The C# message names the failed reuse,
``Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.``
(`local-only alias` for HP-19a); an error rebuilt from the earlier fields alone keeps the
former text (`RetainedCellReuseMessageTests`, `LocalOnlyReasonPublicContractTests`). Because a
three-argument Lean pattern matches only the default reason, `LeanLocalOnlyReasonPatternTests`
rejects such patterns in the maintained Lean modules and the C# Lean emitters.

*(2026-12-13 and 2026-12-14: no evaluation gives either alias reason since the owner decision
of 2026-12-12. Both reasons were removed on 2026-12-13, with `LocalOnlyReasonPublicContractTests`
and the pattern guard `LeanLocalOnlyReasonPatternTests`; `RetainedCellReuseMessageTests` keeps
the messages that the exposure explains. On 2026-12-14 (owner decision, option (b)) the reason
itself was removed from both engines: Lean's `LocalOnlyReason` and the field of
`Error.localOnlyProperty`, and C#'s enum `LocalOnlyPropertyReason` and
`EvalError.LocalOnlyProperty.Reason`. The payload is the name and the exposure kind, and a
three-argument Lean pattern matches every refusal.)*

**Normalization.** Each consumption is one text:
`record|name|provider|exposure@reads|frame:receiver.member[exposure]@reads;…`.
Each activation appears as its rank among the activations the run's compared
entries of the same site mention, in recording order: C# serials, Lean activation indices. The rank
drops only the numbering. Each read keeps its position, shared owners stay shared,
and an inner level's step still reads the later activation (HP-22v:
`Lib.Sub:Lib.Sub[captured(z)]@1;Box.Sub:Box.Sub[captured(y)]@0`). Expanding the
ranges keeps repetition: HP-22t has six steps and HP-22u eight. Both the steps
and the lookup entries keep their order. HP-22y projects cells in allocation
order. Its four entries select `K` from `Other`, then `G` from `Box.Sub`, once
per activation of `F`. This gives Lean's final heap a corresponding occurrence
for each C# consumption. The other guarded cases have at most one such lookup at the supplied-name site.
The selected targets are identified by their provider and member spellings
in these witnesses. The comparison does not equate arbitrary declarations
from their display names.

**Coverage.** Every comparable HP-19…HP-29 case is compared at all eight sites: 141
cases, one guard per site each (HP-29a/b, from 2026-12-04, and HP-29c consume nothing at any site). The supplied-name site has 30 consumptions and 41
steps, the link-receiver site 7 consumptions and 6 steps, the planned-invocation
receiver site 40 consumptions and 50 steps, the dotted-receiver head site 12
consumptions and 18 steps and its member routes' repeats 10 consumptions and 16 steps,
the plain-call site 8 consumptions and 8 steps, the plain
route-head site 24 consumptions and 28 steps and the invoke site 13 consumptions and 13
steps; four consumptions are left at another site, the callee cell's projection after an
early `.Algorithm` or loop setup in HP-25c…f, and ten plain plans' member-route executions
are recorded and their evidence not compared (their decisions are, § The held plan events)
(`FidelityRatchet_EveryR1FamilyCaseGuardsItsOpenConsumptions`; counts of 2026-12-05). Before the plain sites
12 were: HP-24f's two plain supplied calls and the route classifications of HP-25i/j/k/m/n
and HP-26i/j/k/l. Until the owner decision of 2026-12-05 the eight reviewed divergences
HP-25a…h were outside the comparable partition and compared no trace; with the source
witnesses HP-25o…t they added 14 guarded cases. *(2026-12-08: HP-25u/v/w bring the guarded cases to 144;
HP-25w adds two plain route heads and two member-route executions, so the plain route-head site has 26
consumptions and 30 steps and twelve executions are recorded. Those twelve and the four callee projections are
now compared with their held plan events, `heldPlanConsumptions`, beside 13 route heads; the ratchet requires the
held events to account for every `PlainRouteRepeat` and `Other` consumption.)*
The supplied-name cases cover:
- cold and memoized levels: HP-22b/c and HP-22e/f;
- an unrelated target and a consulted level that does not decide: HP-22g/h/j;
- two such memoized levels followed by a fresh lookup on a host parent: HP-22v;
- shared reference paths and a nested shared prefix: HP-22t/u;
- two walks of one provider, a remembered member end and a repeated key: HP-22w/x/y;
- exported steps: HP-22p/q;
- a nearer deciding level: HP-22r;
- refused consumptions, which keep their whole evidence: HP-20b/e/i and HP-22c/f/h/j/z.
Shadowing, an ambiguity, a never-passing target and the families without `open`s
consume nothing. The C# traces of 24 witnesses are written by hand
(`OpenConsumptions_CSharpObservesTheReviewedTraces`). The generator emits ONE
equality guard per case, and for HP-22t and HP-22v also guards that the Lean
trace is NOT any of six mutations: a step dropped, distinct steps reordered, the
ranges collapsed, a consulted level's step omitted
(`OpenConsumptionComparison_RejectsDroppedAndReorderedDistinctSteps`). Two more
guards drop the first lookup in HP-22y and exchange the first two lookups.
`DetachedExportedEvaluationTests.R1_ConsumedSelections_CarryTheSameOrderedEvidenceFromEveryLevelState`
adds the non-suspending async route. The source-only cases reuse one, two or
three levels at consumption. HP-22v resolves the host's deciding level during
consumption and reuses the two inner levels. Both forms report the same
ordered inner admissions.

The receiver site's witnesses (HP-24, plus HP-20f) cover:
- a cold and a memoized level: HP-24a (the receiver's lookup resolves `F`'s level)
  and HP-24b (the row's `H(1)` resolved it), one step `Box.Sub` each;
- a refused consumption, which keeps its whole evidence: HP-24c, refused at that step;
- two receivers in their start order, each with its own consulted levels: HP-24d
  (`Mk2` decided at `Sel`'s level, then `Mk` through `Sel`'s level and `F`'s, the inner
  step reading the later activation);
- a name target with no step: HP-20f, refused at the reuse, and its correctly
  classified program HP-24e, whose effect runs once;
- structural callees, which consume nothing: every other R-1 receiver (`Cap(G(0))`,
  HP-19z's root `Sel`).
The receiver traces of nine cases are written by hand
(`OpenReceiverConsumptions_CSharpObservesTheReviewedTraces`). The generator also
guards that Lean's receiver trace of HP-24d is NOT any of four mutations: the lookups
in their links' written order, a lookup dropped, the deciding level's step attributed
to the other lookup, a lookup's steps reordered
(`OpenReceiverConsumptionComparison_FollowsTheReceiversStart_AndRejectsMutatedLookups`;
the same test re-renders the C# records with a misattributed step and with exchanged
owners). `OpenReceiverConsumptions_CarryOneEvidenceFromEveryLevelState_AndARefusedReplayStopsAtItsStep`
pins the cold (one level resolved) and memoized (one reused) counts and the refused
replay, `DetachedExportedEvaluationTests.R1_LinkReceiverCallees_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute`
adds the non-suspending async route, and
`OpenConsumptionTrace_RefusesALinkReceiverOutsideAnInvocationPlan` pins the refusal
of an unattributable receiver.

The planned-invocation receiver site's witnesses (HP-24g…n) select `Mk` through
`open Box.Sub`, one step `Box.Sub` each, through every reader of the receiver cell —
the plan's VALUE in dot form (HP-24g, cold) and call form (HP-24h), the plan's callee
link's own CALLABLE (HP-24i), two `Invoke()`s of one captured plan (HP-24m, one
lookup) — from a memoized level (HP-24n) and as a refused consumption (HP-24j); HP-24k
has two receivers in their start order with their own consulted levels, and HP-24l
four receivers with equal lookups in pairs. The dotted-receiver head site's witnesses
(HP-24o…r) select `Box` through `open Lib.Sub`: cold (HP-24o), refused at the step
(HP-24p), two receivers in their start order, `Kit` decided at `Sel`'s own level
`Pkg.Inner` and `Box` through `Pkg.Inner` and then `F`'s level (HP-24q), and two
receivers with equal lookups (HP-24r). A structural head consumes nothing (HP-19x).
The further shapes (HP-26) select through `open Pkg.Sub`, `open Lib.Sub` and, at
`Sel`'s level, `open Pkg.Inner` / `open Lib2.Inner`: a head reached through a prefix,
`Lib.Box.Mk(0)`, cold (HP-26a), refused at the step (HP-26b), two receivers in their
start order (HP-26c: `Kit.Tool.Mk2(k)` first) and two equal lookups (HP-26d), each
member-routed one repeated by both engines (`openReceiverHeadRepeats`); a dotted-call
invocation receiver, cold (HP-26e), refused (HP-26f), two in their start order (HP-26g:
`Kit` first) and through a prefix (HP-26h: `Lib`); and a name invocation receiver, two
lookups per receiver read (HP-26i), its route refused before any read (HP-26j), and
two receivers in their start order (HP-26k: `R2, R2, R, R`). HP-26l admits
the route and both receiver lookups before evaluating `R = 1 div 0`; both engines
report division by zero and publish zero entries.

The table gives the complete order of the marked open selections before the owner
decision of 2026-12-05, including the route's lookup for a name receiver. After
that decision the C# order matched the Lean column, as checked at the time by
`EarlyRoute_EachExecutionSelectsTheHeldMemberAgain` and
`FurtherReceiverShapes_StartInTheReceiversOrder_AndKeepEveryLookup`.
A trailing `!` marks the target step that refused. C# recorded each consumption in the run. An independent scratch
Lean build wrapped `noteOpenAccess` to print its input record, admitted readers,
served owners and actual return status while returning the original outcome and
state. The wrappers ran on the 26 HP-25/26 trees, with no change to the authoritative
model. In HP-25a the first and second lookups used record 1 with reader activation 0
already admitted. The served set changed from `[]` to `[0]`.

| Case | C# open selections | Lean open selections |
| --- | --- | --- |
| HP-25a/b, early argument view | Box | Box, Box! |
| HP-25c/d/e/f, early callee projection or loop setup | Box, Box | Box, Box, Box! |
| HP-25m, late name receiver | R, R! | R, R! |
| HP-26b, prefixed route refused | Lib! | Lib! |
| HP-26c, prefixed receivers in demand order | Kit, Lib | Kit, Kit, Lib, Lib |
| HP-26d, equal prefixed receivers | Lib, Lib | Lib, Lib, Lib, Lib |
| HP-26f, dotted receiver refused | Box! | Box! |
| HP-26g, dotted receivers in demand order | Kit, Box | Kit, Box |
| HP-26h, dotted receiver with prefix | Lib | Lib |
| HP-26i/l, name receiver with successful/failing body | R, R, R | R, R, R |
| HP-26j, name route refused | R! | R! |
| HP-26k, two name receivers | R2, R2, R2, R, R, R | R2, R2, R2, R, R, R |

The same Lean run wrapped `noteMemberAccess` at `Mk`. In HP-25g/h it recorded two
member accesses, admitted with `served=[]` and refused with `served=[0]`. Both open
traces were empty. The scratch source and full output are in
`artifacts/validation/r1-review/AdmissionTrace.lean` and `admission-trace.log`.
The traces are written by hand (`OpenInvocationReceiverConsumptions_CSharpObservesTheReviewedTraces`,
`OpenReceiverHeadConsumptions_CSharpObservesTheReviewedTraces`). The generator guards
that Lean's traces of HP-24k and HP-24q are none of the four mutations above, that
HP-24l's and HP-24r's are not their collapsed lists, that HP-24l's is not its
activations interleaved, that HP-26c's and HP-26g's are not their written order (nor
HP-26c's with a misattributed step, nor HP-26g's with reordered steps), that HP-26d's
is not its collapsed list, and that HP-26k's is neither its written order nor missing
a value read (`OpenReceiverSiteMutations`;
`FurtherReceiverShapes_StartInTheReceiversOrder_AndKeepEveryLookup`;
`OpenReceiverSiteComparisons_FollowTheReceiversStart_AndRejectMutatedLookups`,
`OpenReceiverSites_KeepEveryRepeatedLookup_AndAPlanReadsItsSharedReceiverOnce`).
`OpenInvocationReceiverConsumptions_CarryOneEvidenceFromEveryLevelState_AndARefusedReplayStopsAtItsStep`
pins the cold and memoized counts and both refused replays,
`DetachedExportedEvaluationTests.R1_InvocationReceiversAndReceiverHeads_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute`
adds the non-suspending async route, and
`OpenReceiverAttribution_FlowScopesAreTakenOnAnyThread_InnermostFirst_AndOnlyWhileOpen`
pins the flow scope.

**Teeth of the second extension, measured 2026-12-01.** Against a no-op control (309 of 309
host-parent and R-1 all-routes tests pass), three scratch C# attribution mutants fail 25, 25
and 26 of them: a NAME receiver attributed once (its value read falls to another site), a
dotted-call receiver's scope that does not cross the carrier push, and a head path that is
not walked through its argumentless prefix. A scratch copy of the regenerated artifact with
seven mutated guards — HP-26i without its value read, HP-26c in written order, HP-26e and
HP-26a's repeat empty, HP-25a with C#'s value, HP-25b's plan state run, HP-25m refused at the
wrong member — fails `lake env lean` at exactly those seven lines (62 s). Against the Lean
mutant of the owner section, exactly the 44 then-existing HP-25a…h divergence
guards failed, with the callee-phase pin. No guard of a then-comparable case failed.

**The plain sites' witnesses, cross-check and teeth (2026-12-01).** Plain calls: HP-24f
demands `H` before `G` against their allocation order `G, H`; HP-27a's
`Pick3(a, b, c) = b + c + a` over `G(k), G(k), H(k)` consumes `G, H, G` (the second `G`
first; two equal lookups) against `G, G, H`; HP-27b's falsely exported sibling is refused
at `H`'s step `Sub`, the call demanded first, and `G` is never demanded. Route heads: the
held plan `Box.Mk(0)` classified early and admitted (HP-25i/k) or late and refused (HP-25j);
a planned invocation over the NAME receiver `R` classified early (HP-25m/n), from its VALUE
before both receiver reads (HP-26i/l) or refused before any read (HP-26j); HP-26k's `R2`
before `R` against `R, R2`; HP-27c's `Tri(f, g, h) = g + h + f` over `R`, `R2`, `R`
classifies `R2, R, R` against `R, R2, R`, each route followed by its receiver's two reads
at the planned-invocation receiver site. HP-27d separates the two orders on a successful run.
`Both(f, g) = Cap(g).Arguments.count + f + g` receives `R2.Algorithm(6)` then
`R.Algorithm(5)`. Reading the second argument's view classifies `R` first. The route
list is `R, R2`, and the invocation-receiver list is `R2, R2, R, R`. The raw C#
record and a direct Lean trace both give the six reads in the order `R, R2, R2, R2, R, R`.
The generated equality and mutation guards distinguish classification order from VALUE-demand order.
The C# witness expectations are written by hand
(`OpenPlainCallConsumptions_CSharpObservesTheReviewedTraces`,
`OpenPlainRouteConsumptions_CSharpObservesTheReviewedTraces`); the raw record, the
first-attribution ordinals, the refusal and its payload are pinned by
`PlainSites_FollowTheDemandOrder_KeepRepeats_AndStopAtARefusal`, and HP-24f, HP-27a and
HP-27c on every route by `DetachedExportedEvaluationTests.R1_InvocationReceiversAndReceiverHeads_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute`.
The generator guards that Lean's traces are not their cells' allocation order (HP-24f,
HP-27a, HP-26k, HP-27c) and not a collapsed repeat (HP-27a, HP-27c), and pins that
allocation order itself (`openPlainCallOrder`, `openPlainRouteOrder`) as not the demand
order. AN INDEPENDENT CHECK of the replays: a scratch copy of `KatLang.lean` whose
`noteOpenAccess` is compiled (`@[implemented_by]`, no proof term changed) to print each
consumed selection with the plan cells then evaluating printed HP-24f: `H` (cell 8), `G`
(cell 7); HP-27a: `G` (8), `H` (9), `G` (7); HP-27b: `H`, refused; HP-27c: `R2` (8) three
times — route, identity, value — then `R` (9) three times and `R` (7) three times; HP-25m:
`R` with no plan evaluating (the early route), then `R` refused — the replays' order and
C#'s. TEETH: a scratch copy of the regenerated artifact with seven equality guards mutated
(HP-24f, HP-26k and HP-27c in allocation order, HP-27a collapsed, HP-27b's refused call
replaced by the allocated-first `G`, HP-25m's early route and HP-26j's refused route
dropped) fails `lake env lean` at exactly those seven lines (89 s). A scratch copy whose
`openDemandOrder` keeps allocation order — the order the final heap alone gives — fails
exactly the four order-dependent equality guards of the candidate before HP-27d (HP-24f, HP-26k, HP-27a, HP-27c) and their
four allocation-order mutation guards (81 s). In place, against the host-parent class and
the R-1 all-routes tests (327 tests, all passing unmutated), C# with plain attribution off
fails 55 and C# filing the plain route heads at the plain-call site fails 44; each was
restored. The kit is in the ignored `artifacts/validation/r1-plain-sites/`. The replays cost
two runs per pair of compared cells per guard: `lake build CoreTests.HostParentDifferential`
took 88 s.

**The invoke site's witnesses, cross-check and teeth (2026-12-02).** HP-28 captures a plan in
`A`'s retained cell's computation and runs it with `R.Invoke()`; each compared callee selects
through `open Box.Sub` (step `Sub`, captured `y`) and ticks once per execution:
- two executions of one plan, two equal lookups (HP-28a);
- executions around the plan's memoized VALUE: invoke, VALUE, invoke, VALUE again (HP-28b: two
  invoke entries and one plain-call entry) and the VALUE first, then one execution (HP-28h);
- two plans' executions interleaved, `G, H, G`, against their allocation order `G, H` (HP-28c);
- two executions around two calls through the projected callee cell, whose projection reads
  `G` once, at the supplied-name site (HP-28d);
- the extension route `V.Ext(k)`: the first execution classifies the route (`V` once, at the
  plain route-head site), and each execution reads `Ext` (HP-28e);
- the first execution's lookup refused at `Sub` when the falsely exported sibling establishes
  the cell, which ends the run (HP-28f; payload `localOnlyProperty [Sub, captured]`);
- the `.Algorithm` route, whose executions read no callee afresh (HP-28g: `R` once by the
  route and twice by the one retained receiver; HP-24m likewise).
C#'s traces are written by hand (`OpenInvokeCalleeConsumptions_CSharpObservesTheReviewedTraces`).
`InvokeSite_ReadsTheCalleeAtEveryExecution_AndEverythingElseOnce` pins the raw record with
sites and ordinals, the refusal and its payload and the single reads at the other sites, and
requires a reviewed tick count of every HP-28 case; C#'s tick counts are held to the reviewed
counts the Lean tick guards require by the corpus-wide comparison (`RequireReviewedTicks`);
`DetachedExportedEvaluationTests.R1_InvocationReceiversAndReceiverHeads_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute`
runs HP-28a/b/c/e on every route, the suspending async twin included. The generator guards that
Lean's invoke traces are none of five mutations: HP-28a's two executions collapsed into one and
an execution counted twice; HP-28c's executions grouped by plan, its last execution dropped and
its first counted twice (`OpenReceiverSiteMutations`). AN INDEPENDENT CHECK: a scratch copy of
`KatLang.lean` whose `lookupLexicalPropertyNoted`, `NeedPlan.executeAlong`, `NeedPlan.invoke` and
`runTick` are compiled (`@[implemented_by]`, no proof term changed) to print each event printed,
for every HP-28 program, each `Invoke()` entry followed by its execution, its callee lookup and
one tick; the VALUE executions with no `Invoke()`; the callee cell's projection as a lookup with
no execution; the extension's head lookup between the first `Invoke()` and its execution;
HP-28f's refused lookup ending the run; and HP-28g's second execution reading nothing (18 s).
TEETH: three scratch copies of the regenerated artifact whose observation is mutated fail
`lake env lean` at exactly the expected guards: one replay per plan instead of one per counter
value fails the five equality guards with repeated executions and two mutation guards (7); the
executions grouped by plan fail HP-28c's equality and grouped-order guards (2); a stop at every
callee phase, the VALUE's included, fails HP-28b's and HP-28h's guards and those of the 11
earlier cases whose plain calls or link receivers run by VALUE (13) — about 115 s each. In
place, against the host-parent class and the R-1 all-routes test (183 tests, all passing
unmutated), C# with the invoke attribution off fails 29, attributing only a plan's first
execution fails 27, and filing the VALUE's lookup at the invoke site fails 31; each was
restored and its hash verified. The kit is in the ignored `artifacts/validation/r1-invoke-callee/`.
`lake build CoreTests.HostParentDifferential` with the new module took 120 s.

**Teeth, measured 2026-11-30.** A scratch copy of the artifact had three equality
guards mutated: HP-22t without one step, HP-22v with its levels exchanged, HP-22x
with its two walks exchanged. `lake env lean` failed at exactly those three guards.
Before the multi-lookup and cold host witnesses were added, three production
mutants ran in place against the HP and R-1 classes (230 tests):
- no remembered range in `OpenStructureChase.MemberEnd`: 22 failures, among them
  the reviewed traces and the artifact; generation itself refuses the mutations;
- the intervening levels replayed before the earlier ones in `AdmitOpenTargetSteps`:
  14 failures, all from the replay-versus-evidence prefix check and the new § 5d
  test, so the earlier R-1 tests of that filter did not catch this mutant;
- the intervening levels dropped in `LookupOpensInParentChain`: 18 failures.

The receiver site was measured the same way (2026-11-30). A scratch copy of the
artifact with four equality guards mutated — HP-20f's receiver consumption moved to
its supplied-name guard (both of its guards change), HP-24a's step dropped, HP-24d's
lookups in their links' written order — failed at exactly those four lines; a second
copy with HP-24d's deciding-level step attributed to the other lookup instead of the
exchange failed likewise. Three mutants ran in place against the HP class and the
detached R-1 tests (252 tests):
- the receiver's callee never attributed (`ResolvePlannedCalleeObserved`): 24 failures —
  the reviewed receiver traces of HP-20f and HP-24a…e, the order, level-state and ratchet
  tests and all four routes of the all-routes test; HP-20f's, HP-24a's and HP-24d's
  supplied-name rows, whose other-site counts move; and the artifact, whose generation
  itself refuses HP-24d's receiver mutations without two compared lookups;
- a combined level selection without the earlier level's admissions
  (`ResolvedOpenLevel.SelectionOf`): 25 failures — `Mk`'s evidence loses its `Lib.Inner`
  step, so HP-24d's reviewed traces, the order test and all four routes of the
  all-routes test fail, beside HP-22j's supplied-name trace, the § 5d witnesses of a
  consulted level and the artifact;
- the deciding level's admissions replayed before the earlier level's
  (`AdmitOpenTargetSteps`): 21 failures, at the receiver site through the
  replay-versus-evidence prefix check (`the replay of Mk noted [Box.Sub…; Lib.Inner…],
  not a prefix of its evidence`) — HP-24d's reviewed traces, the order test and all four
  routes of the all-routes test — beside HP-22v's supplied-name trace and the artifact.

The two later sites were measured on 2026-12-01. A scratch copy of the artifact with
seven guards mutated — HP-24g's step dropped, HP-24k's and HP-24q's lookups in their
written order, HP-24l's and HP-24r's repeated lookups collapsed, HP-24o's Lean-only
repeat omitted, HP-24m's tick count raised to 2 — failed `lake env lean` at exactly
those seven lines. Four mutants ran in place against the HP class and the detached R-1
tests (280 tests), each restored afterwards:
- the planned invocation's receiver never attributed (`AttributeInvocationReceiver`):
  28 failures — the reviewed traces of HP-24g…n, the order, repeat, level-state, head
  and ratchet tests, all four routes of the new all-routes test, and the artifact,
  whose generation refuses HP-24k's mutations without two compared lookups;
- the dotted receiver's head never attributed (`ResolvePlanReceiverObserved`): 24
  failures — the reviewed head traces of HP-24o…r, the same order, repeat and ratchet
  tests, the all-routes test and the artifact;
- a combined level selection without the earlier level's admissions
  (`ResolvedOpenLevel.SelectionOf`): 36 failures, among them HP-24k's `Mk`, HP-24q's
  and HP-24r's `Box` (each loses its earlier level's step) and every earlier witness of
  a consulted level;
- the planned invocation's receiver read on every execution instead of through its
  retained cell (`ProjectPlannedAlgorithmCallee`, against D-3): 27 failures — every
  reviewed trace of HP-24g…n (the reads leave the receiver cell and its attribution),
  the shared-read test and the artifact.

**What this establishes toward R-1, and what it does not.** On the corpus, the
memoized, range-compressed and level-combined C# evidence of every compared
consumption equals Lean's state-free admissions entry by entry, at a supplied name's
projection, at a supplied link receiver's callee, at a planned `.Algorithm`
invocation's receiver, at a supplied link's dotted receiver's head during both
classification and execution of a member route, at a plain supplied
call's callee, at a plain supplied dotted plan's route head and at each `Invoke()`
execution's callee — the last three in the order of VALUE demands, route classifications
and executions respectively. The
equality covers the frame, receiver, member, exposure and owner of each step, the
selected provider and member with the member's owners, the order of the lookups and
their multiplicity. Successful C# runs note the entire sequence. Failed runs check the
observed prefix, and HP-22z, HP-24c, HP-24j, HP-24p, HP-26j, HP-27b and HP-28f pin the
first refused step and its payload. That closes the evidence gap the R-1 closure left: until then the
correspondence was checked through refusals, payloads, publications and C# counters
only. It is a finite differential test, not a proof. Since December 2026 the replays it
orders by are covered by kernel theorems — a replay is the ordinary run at the same fuel
until it stops, and it stops exactly when no ordinary derivation avoids its stop points
(*The replay's prefix property* above) — and the order argument rests on those theorems,
the traces' and the invoke site's pins, and the stated event positions; there is no theorem about the order itself.
The open evidence of held plans' member-route executions and callee projections is compared with their events
(`heldPlanConsumptions`, since 2026-12-08). The comparison excludes the other consuming sites — a list element's
call, other callee and value lookups,
other receiver heads, `.string` receivers, alias steps and other route decisions — or on
programs outside the corpus. It says nothing about whether the notes are ALL the input reads of
a cell's computation (R-1 completeness stays unproved). Q-59 and the open half of E-22
are unaffected.

### The held plan events (ledger R-1, the held member call, 2026-12-07)

> **Since 2026-12-13.** A held plan no longer needs a context a retained cell marked, and an event no longer records whether the run serves a detached evaluation (`attached` or `served`): the marker and the serving owners were bookkeeping of detached evaluation, removed then. An event is its kind, its verdict and its publications, and the events below are written without that token (`HeldPlanEventTrace`).

The open traces above compare what a consumption's evidence is. They keep no ordered record of a plain plan's
member-route executions or of its callee cell's projection, and they cannot see a held call whose head is reached
through a member access rather than an `open` (W and its controls, HP-25o…s). Every comparable host-parent case
now also guards `heldPlanEvents`. A HELD plan is a plain supplied dotted plan: an argument-bearing dot edge
over a written head path, supplied in a context a retained cell marked, that is no supplied link's receiver, and
whose route is the member route or not yet recorded. Its events, in run order, are:

- `route`: the route's classification. C# reports it from `Evaluator.SelectPlanDotEdge` under
  `ComputePlanRoute`. Lean enters it at the plan's receiver resolution (`resolveDotReceiver?` in the plan's
  context) once the cell exists and while it has no route.
- `exec`: each execution's new selection of the member path, its VALUE or an `Invoke()`. C# reports it from
  `ResolvePlannedMember`. Lean enters it at `resolveCalleeAlg` over the argumentless path in the plan's context,
  through `NeedPlan.calleeAlong`, after the cell records the member route.
- `callee`: the CALLABLE projection of the plan's callee cell, after `.Algorithm` or a loop's setup. C# reports it
  from `ProjectSuspendedCallable`'s dot-path arm. Lean enters it at `projectNeedWrittenAt` of the recorded callee.

Each event also records three things. The first is whether the run serves a detached evaluation (C#
`EvaluationBudget.ServingDetached`, Lean `CellRecords.serving`). The second is the verdict: `ok`,
`refused <member>` for `localOnlyProperty`, or `error <category>`. The third is the zero-argument publications per
binding name once the decision is made. C# observes the events through two test-only hooks,
`EvaluationObservations.PlannedMemberSelected` and `SuppliedPathProjected`. Since this change the first hook also
reports every failed selection, including a refused receiver step. The generic, optimized and suspending async
routes must agree; the async route is compared without publications per name. Lean
finds each event's attachment, verdict and publications with one-bit breakpoint replays (`openReplayStops`). The
verdict and publications come from the entered decision run from its entry state. The events are ordered by the
monotone clock `needs.size + nextBindingContext`, whose firing values are found by bisection. One clock may carry
one plan's events only, its route first, since its executions and its projection need the recorded route.
Events of two plans at one clock, or an execution and a projection at one clock, are refused (`none`).

On 2026-12-07 the two engines gave the same trace for every case. The following
traces use that day's verdicts and attachment markers. Twenty-three cases had events:
HP-19u/v/w, HP-25a…l, HP-25o…t, HP-26j and HP-32g (`CorpusCasesWithHeldPlanEvents_ArePinned`). Every other
comparable case pins an empty trace. W (HP-25o) is `route attached ok [P=1]`, then `exec served refused Mk
[P=1]`. WC1 (HP-25p) is one `route served refused Mk [P=1]`. WC2 (HP-25q) ends with `exec attached ok`. The
repeated invocation (HP-25r) is the route, then `exec attached ok`, then `exec served refused Mk`. Its control
(HP-25s) has three attached executions. Through `open Lib.Sub` (HP-25t) the second execution is refused at
`Sub`. HP-25c…f then put `callee attached ok` between the route and the refused execution.
Their [current traces](../../lean/CoreTests/HostParentDifferential.lean) end in
`exec ok [P=1]`, before `Q` publishes. Where an `open` provides
the head, the raw C# consumption record matches the decision trace in order across the route head, ten
`PlainRouteRepeat` executions in nine cases and four callee projections at `Other`. Each refusal names the last
target step that the consumption actually noted
(`ExecutionEvents_MatchThePlainRouteRepeats`). Eight `!=` guards pin one-step mutations of HP-25o, HP-25p, HP-25c
and HP-25t: a changed attachment, verdict or publications, a dropped execution, or the projection and the
execution swapped. Without the new receiver-failure report, seven of the twelve `HeldPlanEventTraceTests` fail,
because the refusals at `Sub` are receiver steps.

Limits as of 2026-12-07. Candidates were matched by context fingerprint and path text, not by identity. Two plans
with the same receiver text in one context could share `route` or `exec` entries. Two events of one kind and plan at
one clock would merge, which C#'s longer trace would expose. The open evidence of the executions was not compared.
Like the other traces, the comparison is a finite differential over the corpus, not a theorem. The first and third
limits are closed below.

### Plan identity and the events' admission evidence (2026-12-08)

*Two cells of one text.* HP-25v (`TwoHeldPlansWitness`) supplies two written `Box.Mk(5)` to one call,
`Hold(Box.Mk(5), Box.Mk(5))`, inside `F`'s held `Sel(0)`: two plan cells of one context fingerprint and one path
text, so that once both record the member route each execution's entry matches both. Under the rows
`B(7), A(0), B(1), A(1), B(1)[1], B(2)` C# classifies both plans attached, executes the plan classified second
attached, and then executes the other while `Q` is served, refused at `Mk`. HP-25w is the same program through
`open Lib.Sub`, refused at `Sub`. Both runs fail with `P` published once and `Q` never. The attribution of
2026-12-07 cannot tell the two plans apart: with a context and a path text matching both, it was undetermined
(`none`), so it could not compare these witnesses at all.

*How each event is attributed.* C# attributes each callback by reference: one `Evaluator.InvocationPlan` per plan
cell. Lean now attributes each entry to a CELL. The replay `heldBreakAt` is `openBreakAt` that also passes down
the cells the enclosing recursive calls are about (`heldCallAddress?`: the cell whose VALUE is demanded or computed,
whose argument view is read, or whose call reference is invoked or projected, and the start cell of a projection,
link or captured callee). Its predicate reads that list and nothing else changes: `heldBreakAt_forget` proves that a
predicate ignoring the list makes it `openBreakAt`, and `heldBreakAt_approx` that every answer is the ordinary
answer at the same fuel or the incomplete outcome (both in the generated artifact, checked by the kernel, with the
standard axioms only). An
entry is the event of the ONLY plan whose context, path text and route state match it, or, when two match, of the
one whose cell the innermost enclosing call names. A plan's route is classified and its member route executed
inside one of `demandNeedRecursive`, `evalSuppliedAt`, `argumentViewCells`, `evalArgumentViewBuiltin`,
`invokeCallReferenceValue` or `algorithmOfValue` over its own address, so its own cell is innermost among the
candidates. An entry that two plans match and no enclosing call settles makes the trace `none`
(`heldPlanAmbiguous`), so a misattribution cannot pass silently. Both engines label a plan `<path>#<n>`, `n` its
rank in the order of the plans' first events, so the events compare as `Box.Mk#1 route …`. HP-25v's trace is
`Box.Mk#1 route attached ok [P=1]`, `Box.Mk#2 route attached ok [P=1]`, `Box.Mk#2 exec attached ok [P=1]`,
`Box.Mk#1 exec served refused Mk [P=1]`; HP-25w's ends `refused Sub`. The context-and-text attribution is kept as
`heldPlanEventsWith false`, and the artifact guards that it is `none` on HP-25v/w. Those two are the reviewed
`HeldPlanEventTrace.SharedTextWitnesses`, required to be exactly the comparable cases whose events name two plans
of one path (`SharedTextWitnesses_AreTheCasesWithTwoPlansOfOnePath`). The mutation guards add the two plans
merged into one (the attribution by text) and each execution attributed to the other plan with both route labels fixed.

*Ordered admission evidence on both paths.* Every case with held plan events also guards `heldPlanConsumptions`:
for each event whose head an `open` provides, `<path>#<n> <kind>|` and the consumption as `openTrace` writes it.
C# joins each event to the consumption its own lookup recorded, the last one recorded since the previous
observation callback, at `PlainRouteHead` (route), `PlainRouteRepeat` (exec) or `Other` (callee), of the plan's head
name. The recorder refuses a run in which a plan's events disagree on consuming the head, or in which its route and
executions consumed under different plain ordinals. Lean recomputes each event's selection from the final state,
state-free (`openConsumptionOf?`; `MemberSettled.lookup_admissions_everywhere`): the plan's head in the plan's
context for `route` and `exec`, and the callee cell's head in that cell's recorded context for `callee`. This
compares, on the plain repeat path and on the callee projection path, the evidence the earlier traces only
recorded: HP-25c…f (`route`, `callee`, `exec`), HP-25a/b/i/k (`route`, `exec`), HP-25j and HP-26j (`route` alone), HP-25t (one
entry per execution) and HP-25w (two plans, each entry under its own plan); every refused execution's evidence includes its refused step
`Lib.Sub:Lib.Sub[captured(y)]`. In the corpus every `PlainRouteRepeat` consumption and every `Other` consumption
but one is a held event's (`FidelityRatchet_EveryR1FamilyCaseGuardsItsOpenConsumptions`), so the generated comments
report only that one as uncompared. Four mutation guards pin HP-25c's projection dropped, HP-25t's one entry per
plan, and HP-25w's second plan relabelled or its executions dropped. *(2026-12-09: the exception is the join's window
witness HP-25x (`HeldPlanWindowWitness`): an ordinary read of an opened `Box` inside `A`'s computation, beside a held
plan whose head is `F`'s own member `Box`. That read is the last consumption in the route's window, at another site,
and the last before the callee projection, one window earlier; no event owns it in either engine
(`heldPlanConsumptions hp_25x == some []`). A join that never resets its window, or that ignores the site, gives it
to the projection or to the route, and the recorder refuses the run.)*

*WC4 in the corpus.* HP-25u is WC4 of the tracked replay (`witness.kat` with `B(1)` and `A(1)` exchanged): both
engines refuse with `localOnlyProperty [A, exported, namedAliasReuse]` and publish nothing (`P` 0, `Q` 0, total 0;
`HeldMemberCallSourceWitnesses_BothEnginesObserveTheReviewedOutcomes`). Its one held event is the held dot form's
member-route selection at `A(1)`, `Box.Mk#1 route attached ok []`, and no execution follows. That selection is a
consumption of `Mk`, recorded on `A`'s cell, which is why `P`'s reuse of `A` is refused. A mere classification is
different: the argumentless `.Algorithm` route check records nothing. The portable controls of that rule draw the
same line: `algorithm-route-argument-count-permits-binding-reuse` (HP-32a) only classifies and lets `P` reuse `A`,
while `algorithm-route-value-use-refuses-binding-reuse` (HP-32f) and `algorithm-route-dot-form-refuses-binding-reuse`
(HP-32g, the `.Algorithm` counterpart of WC4's dot form) consume the member and are refused with WC4's payload
(`docs/constitution/decision-lineages.md`, R-1, *the `.Algorithm` route check records nothing*).

Limits. Identity covers the entries the corpus exercises. An entry whose enclosing cells name neither candidate,
for instance a classification decoded through a link, is still undetermined rather than attributed. The positions of
the events remain stated, not proved, and two events of one kind and plan at one clock would still merge. The
evidence comparison is finite, over the corpus.

## Alias-study source witnesses (HP-29…31, 2026-12-04)

Three alias studies left scratch replays and targeted fixtures. Their programs are now host-parent cases whose
trees are the front end's own classification (`HostParentCase.JudgesExposure`). The generated guards compare what
both engines observe on the same input: the outcome, the structured error, the value's identity, the published
entries and, for the R-1 family HP-29, all eight open-consumption sites. Because the corpus-wide Q-59 comparison
skips host-parent trees, each source case also guards `exposureAgrees`. A source case with a local-only member also guards
`!exposureAgrees (eraseExposure …)`: HP-29a/b and HP-31b/c/d. Since 2026-12-06 the same two guards also cover the
front-end-classified programs of HP-22…28 (*The exposure judgment on the classified R-1 cases* below).

- HP-29a/b: the propertyless-alias refusal and its reader-first control (*An alias with no property of its
  own* above). HP-29c, host-built and not judged, is the refusal's collision control.
- HP-30a reads the value of `A = Box.Mk(5).Algorithm` (Lean 18's SRC_STATE). Its two chases each decide the
  `.Algorithm` route over the dot-result receiver `Box.Mk(5)`. HP-30b uses the call receiver `Cap(Seven())`
  (SRC_NOSTATE). HP-30c reads `A` twice. Both engines read 7 each time.
- HP-31a–d: the activation experiment's targeted fixtures (`docs/design/experiments/alias-chase-key/`), copied verbatim.
  HP-31a is a root `.Algorithm` link chain (`arity`). HP-31b/c are chains under two activated levels
  (`missingOutput`). HP-31d is a static block's alias under three activated levels (`ok 312`). The chase keys
  themselves are compared by the experiment, not here.

Each study's engine-internal evidence is identified separately and compares nothing:

- **Lean.** The HP-30a/b/c guards check final `nextRuntimeDeclaration` values of 3, 0 and 5.
  Running the two production chases alone on HP-30a advances the counter from 0 to 1 to 2.
  Both chases return a runtime target. On HP-30b they return a runtime target with the counter at 0 throughout.
  The full value read includes the binding cell's computation of the link.
- **C#.** On the forced async twin HP-31a/b/c retry their resolutions 5, 3 and 4 times with 43/22/36 units
  of chase work and zero parks or resumes. The generic route neither retries nor resumes
  (`ParkedChaseWitnesses_RetryWithoutParking_SinceRouteDecisionsProjectNothing`). A route decision reads its
  receiver's static structure and projects nothing (owner decision C2-1). In these programs each link's
  projection is the first pending step in its resolution, before the attempt record exists.
- **C# parking witnesses.** A later pending projection can park an untainted chase
  ([Callable aliases in the evaluator](language-rules/evaluator-and-hosting.md#callable-aliases-in-the-evaluator-fwd-02-october-2026)).
  In `C(meta r) = r`, `R = C(A.C())`, `A = R.Algorithm`, `A()`, the resolution awaits `R`'s VALUE before
  selecting the captured call's route. Reading `A` again then parks the chase. Both the forced twin and
  the suspending route report `DemandCycle` with three retries and one resume. A two-link variant has four
  retries and one resume. `CallableAliasBindingIndirectionTests.ParkedChases_ResumeOnTheForcedAsyncTwin`
  checks both, successful calls and a tainted control using `EvaluationBudget.ResolutionRetries` and
  `ParkedChaseResumes`. `CarrierChains_ChaseInLinearWork` checks the work bound.
- **C# census, 2026-12-12.** Before adding these tests, an instrumented build of `661f7f83` scanned
  test literals, conformance cases and probes, the semantic explorer and SEM-2B families, module and host-parent
  cases, generator examples and tutorial blocks. Of 60,738 distinct inputs, 39,399 ran on both the forced twin
  and the suspending route. Neither route parked or resumed a chase. A separate sweep adding a never-selected
  module-loading clause to source programs ran 38,910 of 60,701 distinct inputs. Only the specification's
  `carrier-of-a-parameter-in-every-activation` parked, once on each route, with two retries and one resume.
  `ForwardedCarriers_ParkBesideADeferredModule` pins it with and without that clause. The four
  `LanguageSpecCorpus_*` sweeps of `DeferredProvisionalParitySweepTests` also exercise it. The hand-set
  record in `AlgorithmRouteDecisions_RetryRechecksAnUnpublishedEarlierOutcome` tests retry ordering separately.

The internal counters describe each engine separately. The disputed colliding host trees from the alias
studies remain outside these witnesses. HP-29a and HP-29c compare the public refusal reason on matched trees.

## The exposure judgment on the classified R-1 cases (HP-22…28, 2026-12-06)

> **Since the owner decision of 2026-12-12 (option B with B1 (ii), implemented 2026-12-13).** Detached evaluation and the reuse judgment of retained cells (ledger row R-1, retired) are deleted: an exported calculation inherits nothing from its reader, and a retained cell is reused by its key, whoever reads it. This section and the R-1 sections below record the evidence as it stood before. The records they compare (the ordered `open`-target admissions, the held plan events) are still written and still compared between the engines as inert bookkeeping, until a later change removes them, but no reader is judged against them and none of the refusals they explain is given any more: the host-parent cases that were refused through them now answer or keep a refusal of another kind (the formal correspondence ledger's § Retired frozen claims, 2026-12-13, and the [model report](evaluation-without-detachment-model-2026-12.md), § 9.4). The rule text that the references to `evaluator-and-hosting.md` § Detached evaluation of exported properties cite is in git, last present in commit `8483ed50`; its successor is § Exported calculations. Tests named below that pinned only the deleted machinery were retired or re-pinned with the change.

The R-1 families HP-22 to HP-28 mix three kinds of tree. Mis-exposed (and renamed) source trees force a member
exported. A host-wired tree (HP-22v) has a host-built parent level. The other programs are the front end's own
classification of ordinary source (the `Classified` controls and evidence witnesses). Until 2026-12-06 only HP-25o…t
of these families guarded Lean's exposure judgment. Every classified program of HP-22…28 now does, through the same
`HostParentCase.JudgesExposure` as HP-29…32. That is 58 more programs: HP-22l/m/p/q/r/s/t/u/w/x/y, HP-23a…h/l/n/m,
HP-24a/b/d/e/f/g/h/i/k/l/m/n/o/q/r, HP-25i/n, HP-26a/c/d/e/g/h/i/k/l, HP-27a/c/d and HP-28a…e/g/h, in corpus order.
Each of them declares a member that reads an enclosing parameter, so each also guards
`!exposureAgrees (eraseExposure …)`. On 2026-12-06 the artifact guarded `exposureAgrees` on 82 programs and the control on 78:
every judged program except HP-30a…c and HP-31a. Their cases, ids, order, programs and other guards are unchanged.
HP-35k and HP-35l (2026-12-07) are judged without a local-only member, and Option K's HP-39a…c (2026-12-08) are
judged with one (`G` requires `F`'s `y`). The artifact then guarded `exposureAgrees` on 87 programs and the control
on 81.

Since 2026-12-08 the eight correctly classified controls of HP-19 and HP-20 are judged as well: HP-19g, n, r, s, t
and w (the retained-cell witness, its lazy form, the forwarded list in three row orders and the member witness) and
HP-20c and g (the open witness and the exported member of a local-only provider). Each declares a local-only member
that reads an enclosing parameter (`A`, `Mk`, `Z`, `G` or `H`), so each also guards the control. The artifact then
guarded `exposureAgrees` on 95 programs and the control on 89; no case, observation or other guard changed. Later
that day HP-25u…w were judged with a local-only member and HP-35n (§ Host-built `.Algorithm` member routes)
without one: the artifact now guards `exposureAgrees` on 99 programs and the control on 92. The 27
other HP-19 and HP-20 trees are mis-exposed or renamed and stay unjudged; the scratch recount of 2026-12-08 found
the judgment false on every one of them (ledger E-18.12). The comparison cannot select its own cohort, because it
also accepts 159 host-built trees at `2394af51` whose carried metadata happens to match the derivation (HP-29c among them). Two
oracles that do not depend on the claim fix the cohort instead: the reviewed lists in `HostParentDifferentialTests`
and the corpus's classification provenance. The corpus records the source of every tree it builds by
`Classified(source)`, which is the front end's unchanged classification, and the test parses each recorded source
again and requires the same encoding. The claim, the record and the reviewed list must name the same cases.
`ExposureJudgmentCohort_RefusesADroppedOrErasedControlAndAnAdmittedWrongTree` checks five in-memory variants:
HP-19g no longer claiming the judgment; the same with HP-19g also left out of both reviewed lists (the state before
2026-12-08, which only the record catches); HP-19g keeping its claim but running HP-19a's tree, whose `F.P` loses its
local-only exposure (the record catches it in C#, and Lean refuses `exposureAgrees hp_19a`); and the mis-exposed
HP-19a and the host-built HP-29c claiming the judgment.
`ExposureJudgment_IsGuardedOnExactlyTheSourceWitnesses` pins both lists, and the generator still refuses a
host-wired tree that claims the judgment. These are finite guards on matched inputs, not a proof that C#'s
classification agrees with the judgment on every program.

## Plan-route failure contexts (2026-12-05)

A failed plan-route classification records nothing in Lean (`routeOf_fresh`). Until the owner decision of
2026-12-04 C# published it as the plan's route (first writer wins). The observed ordinary-source difference is in the error frames when a
classification re-enters its own plan. In these witnesses kind, payload and span agree, and
the shared payload above omits frames. With `Cap(meta op) = op`, `R = Cap(T.count())`, `N = R.Arguments.count`
and `T = N.Algorithm`, the row `N` resolves `T`. Projecting `T`'s link reads `N`, which classifies the same plan
while that projection is in flight. Lean's outer attempt reports its own failure, two
`.count of R.Arguments` frames over `demandCycle`. C# returned the inner attempt's once-framed error instead.
C# now publishes only a successful route.

The cross-engine table `InvocationRoute/PlanRouteFailureContextTests` with the hand-maintained
`lean/CoreTests/PlanRouteFailureContext.lean` (whose text the C# test checks, as for
`DotStringParameterReceiverFrameTests`) compares a neutral tree that keeps EVERY frame. It covers ten source
programs: the reviewed witness and its `Invoke()` variant, the research witnesses RF-M0/M2 (an extension
fallback `G`) and RF-N1/N2 (re-entry through a call and `if`), the controls RF-N3 (a second plan) and RF-N0 (a
direct call), which always agreed, and the witness's inert (`R.Arguments == R.Arguments`) and successful
(`T = [1, 2]`) controls. C# runs each on the plain, counted generic, optimized, asynchronous and suspending
asynchronous routes and pins the complete error tree with every span, plus the public diagnostic on both
engines. A seam observation (`NestedWitness_EndsWithNoRoute`) shows that the witness's plan ends with no route,
as in Lean's final heap. The retry itself has no source witness: each failure source was found to reach is
memoized where it arose. It is shown only with a synthetic seam fixture,
`InvocationPlanTests.Route_TemporarilyFailingReceiver_IsClassifiedAgainAfterItCompletes`. That fixture is
engine-internal and compares nothing.

**Final heap (2026-12-07).** The Lean table now guards the state the witness's run ends in. The plan cell of
`T.count()` (and of RF-M0's `T.G(1)`) holds no route and was never run, and the successful control records
`.extension`. Classifying the plan again from that heap with the production classifier fails with the receiver's
stored failure, `dotCall .count of R.Arguments > demandCycle`, and records nothing, also on a second try. On the same
real heap, a stand-in classifier that fails records nothing, a later stand-in that succeeds records its route, and
after that the route is not classified again. This is the Lean side of the synthetic C# retry. The C# seam observation
now also classifies the plan again after the run with `Evaluator.PlanRouteOf` and gets the same tree twice, with
nothing published. `PlanRouteFailureContextTests.LeanTable_GuardsTheFinalHeapOfTheNestedWitness` keeps the Lean guards
in the file. A retry that succeeds still has no source witness.

## `.Algorithm` route classification witnesses (HP-32, 2026-12-05)

Deciding whether an argumentless `.Algorithm` edge denotes a declared member or the intrinsic records nothing on
a retained cell in Lean (`algorithmIntrinsicRoute`, `aliasRouteIsIntrinsicWith` drop `DotSelection.member`'s
evidence). Until the owner decision of 2026-12-04 C# recorded the selected member there (`IsAlgorithmIntrinsicEdge`
through `SelectDotEdge`'s default noting). The difference was observable from ordinary source when a held call form
`(Box.Algorithm)(5)` over a local-only member was only classified inside the retained cell of an exported root
alias before an exported reader reused that cell: C# refused the reuse (`[A, exported]`, nothing published) and
Lean returned a value and published `P` (the witness AR-R1 and its comparison,
[algorithm-route-admission.md](experiments/algorithm-route-admission.md)). C# now classifies without recording, and
the member is recorded where evaluation consumes it.

The host-parent cases HP-32a…i hold the distinguishing programs and their controls as the front end classifies them
(`JudgesExposure`; each carries a local-only member, so each also guards `!exposureAgrees (eraseExposure …)`):
HP-32a (AR-R1, the argument count: `7, [6], 1, [6]`, `P` once), HP-32b (AR-R2, `B(2)` appended: the later
consumption under `Q` is `localOnlyProperty [Algorithm, captured]` with `P` published), HP-32c (the argument index),
HP-32d (the zero-round loop setup `repeat(v, 0)`), HP-32e (a second exported reader `P2` after the W order: `P` and
`P2` published), the controls HP-32f (`v + 0` consumes the member first) and HP-32g (the direct dot form
`Box.Algorithm(5)`, whose member route records the access when it is classified in both engines), both
`[A, exported, namedAliasReuse]` (the reason since the owner decision of 2026-12-07) with nothing published, and the owner brief's `Example(y)` with no retained cell, HP-32h/i (an
argument count of 1, then the division by zero, unchanged by the decision). The generated guards compare the
outcome, the structured payload, the value's identity and the published entries on success and failure;
`HostParentDifferentialTests.AlgorithmRouteClassificationWitnesses_CSharpObservesLeansOutcome` pins Lean's
expected values and shared error payloads on five C# routes, named publications on the generic and optimized routes, and the total on async. With the evaluator from `3cf3b30d`, that test fails
exactly HP-32a…e and the controls pass. Regenerating the artifact changed no earlier case's guard. The renamed W
program (dot form in W's row order) still differs as W does: that is the receiver-path question of
*Open-target admission evidence* above, not this rule.

**Portable case (2026-12-05).** HP-32a's program is also the canonical conformance case
`algorithm-route-argument-count-permits-binding-reuse` (`conformance/features/call-reference-demand.json`, category
`access-boundaries`), with its expectations hand-written in the fixture: `S[7, L[6], 1, L[6]]`, 4 emitted items, `P`
published once and `Q` never. An independent runner needs only the manifest and the fixture JSON.
`LanguageSpecRunnerTests` requires the same result and named publications of C#, and the generated
`lean/LanguageSpecCases.lean` guards require them of Lean (§ Cache publications).

**Portable controls (2026-12-07).** HP-32a's controls are the canonical cases that follow it in the same fixture:
`algorithm-route-value-use-refuses-binding-reuse` (HP-32f, `v + 0`) and `algorithm-route-dot-form-refuses-binding-reuse`
(HP-32g, the dot form `Box.Algorithm(5)`). Their sources are written out literally, and each expects
`localOnlyProperty` with the payload `[A, exported, namedAliasReuse]` (the reason since the owner decision of 2026-12-07) and `P` and `Q` never published (total 0). The specification
runner, the payload test on the five C# routes and both public entries, and the generated `obs`, `errorObs` and cache
guards check these expectations, as for AR-R1. The three portable cases form one matched set. In AR-R1 nothing records
the member before `A` is reused. In each control the access is recorded before then: by consuming the member, or by
classifying the dot form's member route. `HostParentDifferentialTests.AlgorithmRoutePortableCases_AreTheReviewedWitnessPrograms`
requires each source to be `AlgorithmRouteWitness` with the reviewed operation and held call. It also requires each
elaborated tree to encode to the host-parent case's Lean term, and each set of hand-written expectations to be that
case's reviewed observation. HP-32a, f and g stay as the host-parent cross-checks; HP-32b…e, h and i remain host-parent
cases only.

## A level that declares a name twice (HP-33, HP-40, HP-41, HP-43; 2026-12-10)

The duplicate name rule (owner decision 2026-12-10, option A-1; `language-rules/evaluator-and-hosting.md`
§ Zero-argument property cache) refuses, at admission, a submitted program in which any level declares a name more
than once: Lean `duplicateNameViolation?`, C# `DuplicatePropertyNames`. The parser refuses such a source, so every
case is host-built. Both engines report `duplicateProperty` with the first repeated name of the first such level as
the structured payload, before any row runs, and publish nothing. No lookup takes part: the four families hold the
levels that no body entry reaches, grouped by the route that reads them.

- THE STRUCTURAL PARENT SEARCH (HP-33). `Mid = { D = 1 / D = 2 / Leaf = D / 0 }` / `Mid.Leaf` reads `D` through
  `Mid`'s structure (HP-33a). HP-33b and HP-33c reach a `Lib` declared twice as an `open` target's head and as a
  static reference's head (`A = Lib`) under the same `Mid`. HP-33d–f hold `V`, `M` and the dotted target `M.N`'s
  head `M` twice in a pre-wired host level. HP-33l, HP-33m and HP-33o reach an `M` declared twice through a
  reference `R = M` or `R = M.N` declared in a host level whose parent declares `M` twice; the block opens `R`
  (HP-33l, HP-33m) or the dotted target `R.N` (HP-33o). Each is refused naming the repeated name. So is a program
  whose read never needs the duplicate: one that a nearer declaration of the name answers (HP-33g, HP-33i, HP-33j
  and HP-33n's `M` declared beside `R`; each returned 3 until the rule) and one that reads another name of the
  level (HP-33h, HP-33k; each returned 5 until the rule).
- A DIRECT MEMBER SELECTION (HP-40). Every case declares `Mid = { ... / 0 }` beside the root's other declarations,
  and `Mid` declares a name twice. The program reads `Mid.D` over `D = 1` then `D = 2` and in the other order
  (HP-40a, HP-40b), calls `D` with 3 as a member call `Mid.D(3)` and as a callee `(Mid.D)(3)` (HP-40c, HP-40d),
  navigates on the selection, `Mid.D.X` (HP-40e), reads `A.D` through the alias receiver `A = Mid`, the alias
  `A = Mid.D` and `G(Mid)` with `G(m) = m.D` (HP-40f, HP-40g, HP-40h), spells the member `string` or `Algorithm`
  (HP-40i, HP-40j), declares it by `D = 1 / 0` and `D = Nope`, which would each fail (HP-40k), or beside the lexical
  extension `D(r) = 999` (HP-40l). Each is refused naming the member. So are a read of a unique `E` beside two `D`s
  (HP-40n), a read of a unique `D` beside two `E`s (HP-40o), a miss beside two `E`s that the extension would answer
  (HP-40p) and `F(Mid.D, 5)` with `F(a, b) = b`, which never demands the selection (HP-40q); until the rule these
  four returned 5, 5, 999 and 5. The control declares `D` once (HP-40m, 1).
- A BODY WITHOUT WRITTEN OUTPUT (HP-41). ONE body object, `{ D = 1 / D = 2 }` with no written output, is read as the
  property `Mid` (HP-41a), evaluated as the program's anonymous row (HP-41b) and called as `Mid()` (HP-41c). All
  three are refused naming `D`: admission comes before every reader of the body and before the call's own check of
  its callee's written output (Lean `EvalBody.evalNeedUserSupplyOutput`, C# `Evaluator.EvalNeedUserSupplyCounted`),
  which reported `missingOutput` for HP-41c until the rule.
- AN `open` TARGET'S MEMBER STEP (HP-43). Except where noted, each case declares `Mid = { … / 0 }` at the root and
  reads `P`, which only the opened member provides. `Mid` declares the stepped member twice under a written dotted
  step (`open Mid.D` in both orders, HP-43a and HP-43b; the inner step `Mid.D.Q`, HP-43c; the step `Mid.U.D` below a
  unique `U`, HP-43d; a member spelled `Algorithm`, HP-43e; a private first `D`, HP-43f), under a crossed reference
  (`A = Mid.D` in both orders, HP-43g and HP-43h; the inner step `A = Mid.D.Q`, HP-43i; the name run `B = A`, HP-43j;
  the receiver of the written step `open A.Q`, HP-43k; a member spelled `Algorithm`, HP-43l; a local-only first `D`,
  HP-43m), beside a sibling target `Other = { public P = 999 }` or a farther level's `open` that provides `P`
  (HP-43n, HP-43o), and with declarations whose members `P = 1 / 0` and `P = Nope` would each fail (HP-43p). Each is
  refused naming the member. Under a pre-wired level that declares `Mid` twice, each declaring `D` twice,
  `open Mid.D` (HP-43q) and `open R` with `R = Mid.D` (HP-43r) are refused naming `Mid`: the pre-wired level comes
  before its declarations in traversal order. So is a program whose lookup never needs the duplicate: a unique `E`
  beside two `D`s (HP-43u), a unique `D` beside two `E`s through `A = Mid.D` (HP-43v), a written miss beside two `E`s
  (HP-43w), a crossed `.Algorithm` miss beside two `E`s (HP-43x), an `open` list that no lookup consults (HP-43y), an
  own `P = 7` read before the opens (HP-43z) and a crossed miss, `A = Mid.D` over two `E`s (HP-43aa). Until the rule
  these seven gave 5, 5, `unknownProperty`, `unknownName`, 5, 7 and `illegalInEval`. The controls open one
  declaration, written and crossed (HP-43s, HP-43t, 1).

`HostParentDifferentialTests` pins the C# observation of each case by hand, family by family
(`ParentSearchDuplicateWitnesses_CSharpObservesTheReviewedOutcome`,
`MemberDuplicateWitnesses_CSharpObservesTheReviewedOutcome`,
`DuplicateBeforeMissingOutputWitnesses_CSharpObservesTheReviewedOutcome` and
`OpenTargetDuplicateWitnesses_CSharpObservesTheReviewedOutcome`), and
`DuplicateBeforeMissingOutputWitnesses_ReachOneMalformedBody_ThroughTheirThreeReaders` checks HP-41's shared body and
its three readers. `DuplicateNameAdmissionTests` runs the rule's own table through every public entry, synchronous and
asynchronous.

No lookup of either engine judges duplicates: the admission is the one place that does. Three Lean guard modules
(`OpenStructureHeadCheck.lean`, `DotMemberDuplicateRefusalGuards.lean`, `OpenStepDuplicateRefusalGuards.lean`) run
these families' programs on the public run, which refuses them at admission, with controls that declare each member
once (ledger E-39). The mutation catalog's mutant of the rule, `admission-duplicate-name-rule-omitted`, fails cases of
every one of these families (`docs/design/lean-model-mutation-campaign-2026-12.md`, sections 23 and 24).

The C# per-site plan predictor also looks up a callee's head. For `F(s) = count(s)` called as `F(Step(0))`, a level
that declares `count` twice, in the callee or in a pre-wired parent, refuses the program at admission, before any plan
is formed, in production and under full plan retention alike (`PerSiteInvocationPlanRetentionTests`, generic,
optimized and async). Lean has no per-site planner.

## One declaration identity is one written declaration (HP-14, HP-34, HP-36, HP-37, HP-38, HP-42; 2026-12-10)

THE ONE DECLARATION RULE (owner decision of 2026-12-10, option B-2; FWD-03) holds every occurrence of one
declaration identity in a submitted program to one written declaration, compared whole wherever the occurrence is
declared: an alias's target, kind, own `open` targets and own declarations; a standalone algorithm's kind,
parameters and output rows or branches, own `open` targets and own declarations. The parent and the arguments are
wiring. A list built again with the same contents is the same declaration, for admission, for open providers and
for cache keys. Both engines refuse a difference with `illegalInEval` before any row, and the host-parent corpus
compares them case by case (`HostParentDifferentialCorpus`, the generated `CoreTests/HostParentDifferential.lean`).
`DeclarationAdmissionTests` holds the table of refused and admitted programs by differing part on every C# entry.

The outcomes that changed with the rule, each measured in both engines (the former outcome is that of `70429f81`):

| Case | Program | Former outcome | Outcome |
|---|---|---|---|
| HP-14k, HP-14l | a callable and its copy whose nonempty property list (k) or opens list (l) is rebuilt alike | `type` error: two declaring scopes, two callables | 0: one declaring scope, one callable |
| HP-14o | providers under a holder and its copy with a property list rebuilt alike, both opened | `ambiguousOpen` for `F` | 7: one provider, `F` cached once |
| HP-34u | one alias declaration with another target in a nested level | 14: two declaring scopes | refused: alias target |
| HP-37l, HP-37m | an alias and its copy with own lists rebuilt alike | the value, `X` cached twice | the same value, `X` cached once |
| HP-37n | a reference and its carrier copy in a nested level | (1, 2) | refused: alias kind |
| HP-38a, HP-38b | `A = { U }.N` (a) or `A = H.N` with its own `H = U` (b) and a copy holding `U'`, a copy of `U` that declares another `N`; both opened | `ambiguousOpen` for `X` | refused: own declarations |
| HP-38c, HP-38d | the copy's own-declaration list (c) or opens list (d) rebuilt alike around the same `U`; both opened | `ambiguousOpen` for `X` | 1: one provider, `X` cached once |
| HP-38e | HP-38a with each alias opened alone by its own reader | (1, 2) | refused: own declarations |
| HP-38i, HP-38j | HP-38c's and HP-38d's aliases, each opened alone | (1, 1), `X` cached twice | (1, 1), `X` cached once |
| HP-42a | `G` opens `L` and its copy `H` opens `R` under `G`'s declaration | (10, 20) | refused: `open` targets |
| HP-42h | `A = P` with its own `P = 1` and its copy with its own `P = 2` under `A`'s declaration | (1, 2) | refused: own declarations |

The cases that kept their outcomes: the refusals by target, kind, alias opens, alias declarations, parameters, output
rows and branches (HP-34, HP-36, HP-37, HP-38k and m, HP-42b…d); the controls that construct the changed declaration
anew (HP-38l, HP-42e); one object held twice and unchanged copies (HP-38f, HP-42f); a rebuilt target or an opens
list rebuilt with no own declarations (HP-38g, HP-38h: 7); and one declaration under two parents, which is wiring
(HP-42i, and HP-42g, rewritten as a block under two pre-wired host parents that reads `V` as 10 and as 20). No
parsed program and no loaded-module program changes: the front end gives every written declaration one identity and
every elaboration that changes its source's written body an identity of its own.

The engines agree on every case, and they reach the verdict from different inputs. C# compares list contents at
admission, and its declaring-level identity, open-provider identity and zero-argument cache key read a level's
declaration identity and a binding's written member, never a list object (`ScopeChainIdentity`,
`PropertyBindingIdentity`, `StructuralOwnerIdentity`, `AliasTargetKey`). Lean reads explicit identities: the encoder
writes a declaration's number at each of its occurrences when it occurs more than once or is a loaded module, and at
every declaration when the program shares an alias literal; the rule and every key read that number. A property's own
number names its storage, and no rule compares it. `AdmittedAliasViewReplayTests` pins the HP-38 outcomes on the
applicable prebuilt-AST routes with their providers, cache counts and deciding parts;
`CoreTests/AliasDeclarationIdentity.lean` § 5 checks the encoder's trees and the part each refusal names.

The scope a written block is pre-wired under (owner decision of 2026-12-11, on the Codex review's finding 1). The
evaluator keeps a pre-wired `open` target's parent, and no key reads it apart from the declaration that writes the
block, so before the decision a copy that opened the block's copy under another host level shared the first copy's
cached `Y`: on the review's probe of HP-42j's shape C# read (10, 10) and Lean (10, 20). Both engines now compare a
written block by its declaration and that scope (`WrittenDeclarations.SameBlock`, `sameBlockWiring`) and refuse
HP-42j and HP-42k before evaluation, with nothing published; HP-42l, whose copy opens a record copy of the block
under the same parent object, is (10, 10) with one entry for each watched name, and HP-42g and HP-42i keep (10, 20):
an occurrence's own parent is wiring. HP-42m pins the encoder's slots for one member record that copies of two
declarations hold (the review's finding 5): (1, 1, 2, 2) in both engines.

For a selected deferred clause, the region compiles the recorded body. In
`OpenStructureChainTests.SelectedDeferredBranch_OpensTheMaterializedAliasTarget`, the provisional and compiled
views of `A` have the same declaration and point to opposite providers. The branch's `open A` reads 1 when the
recorded target is `L` and 2 when it is `R`. Only the compiled view supplies a key on this path. This case uses the
async evaluator. Lean has no deferred regions.

### Cost of the one declaration rule

Measured on 2026-12-10 against `70429f81`, the commit before the rule (Release, .NET 11.0.1, one pinned core, the High
performance plan on AC power, no standby in the window). Each program is host-built and its root row is a literal, so
`Evaluator.Run` only admits it. Each time is the median of three alternating passes per library of 21 rounds each, the
least time is the least of their rounds, and allocation is the least of a pass. Shapes the rule cannot touch set the
noise band: programs that hold every declaration once, hold one object twice, or hold a `with` copy that changes
nothing ran in 0.92 to 1.02 of the earlier median time and 0.95 to 1.02 of its least time, with the same allocation
(24 cases; the alias cases allocate 0.1 to 0.2 % more).

| Program | Before | With the rule | Time | Least time | Allocation |
| --- | --- | --- | --- | --- | --- |
| 10,000 declarations of two members, each held twice, the second with its lists built again | 32.9 ms | 26.3 ms | 0.80 | 0.81 | 0.79 |
| the same with 100,000 declarations | 527 ms | 418 ms | 0.79 | 0.70 | 0.79 |
| 10,000 declarations, member records and rows built again too | 37.4 ms | 33.6 ms | 0.90 | 0.80 | 0.82 |
| 100 owners of 100 members, each held twice, the member list built again | 4.55 ms | 4.79 ms | 1.05 | 1.08 | 1.001 |
| 1,000 owners of 100 members, likewise | 68.6 ms | 75.3 ms | 1.10 | 1.04 | 1.001 |
| 1 owner of 10,000 members, likewise | 4.33 ms | 4.63 ms | 1.07 | 1.10 | 1.000 |
| 10 owners of 10,000 members, likewise | 69.7 ms | 71.4 ms | 1.03 | 1.04 | 1.000 |
| 1,000 owners of 100 members, the member records built again too | 71.3 ms | 58.4 ms | 0.82 | 1.03 | 1.001 |
| 10 owners of 10,000 members, likewise | 72.4 ms | 73.6 ms | 1.02 | 1.01 | 1.000 |
| 10,000 aliases, each held twice with its target and lists built again | 85.0 ms | 78.8 ms | 0.93 | 0.91 | 0.90 |

The time grows with the program as it did before: from 1,000 to 100,000 declarations and from 100 to 1,000 owners
the ratio stays level or falls. `Evaluator.RunAsync` gave the same ratios within its band (0.82 to 1.13 by the median,
0.93 to 1.02 by the least time on the untouched shapes). A second probe of 15 rounds held 250 to 4,000 pairs of
owners in which the second of each pair holds one member list shared by all of them: 0.146 ms became 0.166 ms and
2.87 ms became 3.18 ms (1.02 to 1.14 of the time, 1.05 to 1.07 of the allocation, level across the sizes). That
allocation is the pairs the preflight records, about 33 bytes a pair, which the owner rows above also show.

The structural preflight proves by objects whatever it can and leaves each algorithm it met in other objects paired
with the first one of its identity; the validation compares those pairs and does not walk the graph again
(`WrittenDeclarations.PairsAgree`). A first form of the rule scanned the whole graph whenever one identity was met in
two objects, and the owner shapes then cost 1.23 to 1.43 of the earlier time and 1.55 to 1.84 of its allocation. A
second form kept a run table of the rebuilt lists and member records, so that a cache key could read them as one;
review found it quadratic in the number of rebuilt objects, and keys now read the declaration identity
(`ScopeChainIdentity`, `PropertyBindingIdentity`), never storage. The earlier rules ran their own scans on a repeated
algorithm or alias, which is why the first three rows and the alias row are faster now.
`DeclarationAdmissionTests.RebuiltOwnerLists_AreComparedAsPairs_NotByASecondWalkOfTheGraph` pins the work by count.
The measuring probe is a scratch program and is not tracked.
The owner accepted this cost on 2026-12-11 as a small fraction of admission time.

## Host-built `.Algorithm` member routes (HP-35, 2026-12-07)

In source, an alias `A = Box.Algorithm` whose receiver statically declares `Algorithm` is an ordinary static path. The
front end records its structural verdict on the edge (`ElaboratedMissSelection` `Never`), so
`AliasTargetRows.IsRuntimeRow` is false and the alias chase asks for no route. A host-built tree carries no verdict, so
the same edge is a runtime row. C#'s chase decides it during the run (`NavigateRoute` → `IsAlgorithmIntrinsicEdge`):
a declared member is a static step and only a structural miss takes the intrinsic. Lean's alias step decides it the same
way (`aliasStepIsRuntime` → `aliasRouteIsIntrinsicWith` → `selectDotEdge`). Lean models no front-end verdict, so it
takes this step for the source controls too. The binding a call through `A` publishes under is the origin binding (C#
`AliasOriginBinding`, Lean `aliasOriginBinding?`). The host-parent cases HP-35a…n compare outcome, payload, value
identity and named cache entries:

- HP-35a and HP-35b: a declared callable `Algorithm(k) = k + 1` and a declared value `Algorithm = 7`. The route selects
  the member: `A(5)` is 6 and `A` is 7.
- HP-35c and HP-35d: a ticking member. `A()` publishes under Box's `Algorithm` and never under `A` (OD-E), and
  `Box.Algorithm` and the bare `A` reuse that entry: 1, 1, 1 with one tick.
- HP-35e and HP-35f: the dotted receiver `Outer.Box` (7) and an alias receiver `B = Box` (6).
- HP-35g and HP-35h: inside `F(1)`, the attached `A` reads a local-only member `Algorithm = y + 0` (1). After the
  exported `P = A` detaches `F(1)`, the route still selects the member, and its access is refused as
  `localOnlyProperty [Algorithm, captured]`.
- HP-35i: Box is a clause family that declares `Algorithm` only in a branch. The result is
  `localOnlyProperty [Algorithm, conditional]`, never the intrinsic.
- HP-35j, the miss control: Box declares no `Algorithm`, so the intrinsic route over Box's value 5 is refused as `type`,
  and `Box` is published.
- HP-35k and HP-35l: the ordinary-source controls of HP-35a and HP-35d, judged by `exposureAgrees`. They give the same
  values and entries over the static path.
- HP-35m and HP-35n (2026-12-08): HP-35d's rows read bare first, `A, A(), Box.Algorithm`, host-built and as
  ordinary source (judged by `exposureAgrees`). The bare `A` is the first to decide the route, through the value chase,
  and publishes under Box's `Algorithm`; the explicit `A()` after it is a fresh call that leaves that entry in place
  (OD-E): 1, 2, 1 with two ticks and one entry, none under `A`. Call first (HP-35d) gives 1, 1, 1 with one tick.

Both engines agree on every case. `AlgorithmMemberAliasRouteTests` checks the C# observations.

- every host case's edge is a runtime row and none of the source controls' is;
- the run-level settled route decisions are the same on the generic evaluator and the forced async twin. HP-35a…f,
  HP-35i and HP-35m each have one static decision and HP-35j one runtime decision. In HP-35g and HP-35h the decision
  depends on access to a local-only member, which prevents settlement. The three source controls take the static path
  directly;
- the rejections' payloads and the publications.

`CoreTests/AliasForwarding.lean` (§ HP-35) guards Lean's route decision: static for a declared member, also through
`Outer.Box`, and for a branch-only member, and runtime for a miss. It also guards the origin binding: Box's (or
`Outer.Box`'s) `Algorithm`, and none for a miss or a branch-only member. These are finite guards on matched inputs. The
success-only retention of plan routes is covered under *Plan-route failure contexts* above. Callee and receiver
transport has its own rule under CR-13 and CR-15. Commit `4fc09ff5` already made a refusal leave the cell slot
available for retry.

## Supply-time route classification (Option S, 2026-12-07)

Lean's `supplyNeed` classifies nothing: supplying a cell runs nothing, and an `.Algorithm` alias's route is decided
(`aliasStepIsRuntime`, `EvalBody.projectNeedWritten`'s `throughAlias`) only when the identity is demanded. C# classifies
each supplied reference cell when it is supplied, as identity-only or as a runtime projection
(`Evaluator.ReferenceReachesRuntimeAlias`, `DotPathReachesRuntimeAlias`). Until the owner decision of 2026-12-07
(Option S) that classification decided an unsettled `.Algorithm` route over a runtime receiver by projecting the
receiver: the route chase nested a projecting structure chase. Establishing a callee cell (`InvocationPlan.CalleeCell`,
here a loop step's) therefore ran the receiver's effects, which ordinary source observes. In each program below
`F(y) = { R = y ⏎ A = R.Algorithm ⏎ … }` receives `y` as `Mark(tick(), Cap(…)).Algorithm`, where
`Mark(t, v) = if(t >= 0, v, v)` delays the reference behind an effect:

- L1i and L1m (`Box(k) = k + 1`, and `Box` declaring a member `Algorithm`): `repeat(A(1), 0), tick()` projected `y`
  at the loop setup and ran the `tick()` inside `Mark`. C# gave `S[1, 2]`, Lean `S[1, 1]`.
- RS (`Ref = Cap(K(1))`): `repeat(A(1), tick()), tick()` projected `y` before `repeat` demanded its count. C# gave
  `S[3, 3]`, Lean `S[2, 3]`.
- On the asynchronous routes the setup reached that runtime projection synchronously and threw
  `UnreachableException` (META-S3-0b, missing async resolution site): L1i, L1m, RS, the running member-route step and
  the owner brief's R1/R2 (`F(Cap(Box(0)).Algorithm)` with an asynchronous host operation `Pause`).

C# now classifies without projecting (`AliasChase.SupplyClassification`, `Evaluator.StructureMayReachRuntimeAlias`). A
settled route decision is reused and a static one is made from static facts as before. A decision that would have to
project a runtime receiver leaves the route open, and the cell becomes a runtime projection whose CALLABLE is resolved
through the synchronous or asynchronous path when it is demanded (`ProjectThroughAlias`, whose route decision still
projects, as `throughAlias` does). D1 and D2 keep their demanded `IllegalInEval` result. In RS the change in effect
order changes the iteration count and the result.

**C#-only work at supply time.** Classifying a supplied reference whose head is an alias can add C#-only alias chase
visits at supply time, before any demand; Lean's `supplyNeed` makes none and visits the alias only when a demand chases
it. The supply-visit study of 2026-12-08 (`docs/design/experiments/alias-scope-identity/supply-visit/`,
[README](experiments/alias-scope-identity/supply-visit/README.md)) traces this for the six consulted-level `row-alias`
cases in which C# makes one such visit. A reused settled route decision that read projections also checks the run's
continuation there (`SettledRoute`, through `EvaluationBudget.CheckContinuation`). That check is a C#-only supply-time
checkpoint, and it does not fire in the six studied cases, whose classification reuses no route decision.

The canonical cases `loop-step-runtime-alias-callee-setup-projects-nothing` (L1i; the plain-step and `Arguments`
controls are its probes), `loop-step-runtime-alias-member-route-setup-projects-nothing` (L1m; its probe runs the step:
`notAnAlgorithm`) and `loop-step-runtime-alias-callee-projects-when-the-step-runs` (RS; its probe reuses the route
`A(5)` settled: `S[6, 3, 3]`) in `conformance/features/loop-steps.json` pin the results; the generated
`lean/LanguageSpecCases.lean` guards the three cases, and the surface runners check the probes. The rows X11–X11l of
`RuntimeCallableAliasCorpusTests` run the same programs, with asynchronous receivers and cancellation, on the generic,
optimized and asynchronous engines, recording the old outcomes in their `Was` notes. `SupplyTimeClassificationTests`
runs them on the public synchronous and asynchronous entry points with a genuinely asynchronous host operation (R1
`S[1, 1]`, R2 the ordinary `ArityMismatch`). It also covers a required projection that awaits one, the captured callee
cell's kind through the META seam (the declared-member D1/D2 are now runtime projections, the static S1 is still
identity-only). After D1 settles the declared-member route, a fresh callee cell in that activation is identity-only.
After a step limit becomes terminal, fresh classification observes the limit and the installed cell stays in place.
The same suite covers a runtime alias reached through a receiver's member and host cancellation during a required
projection. An unused step leaves its receiver's `Stop` uncalled.

**Further sites (2026-12-08).** The differentials also cover sites that the cases above leave unguarded: a
`map` callback, a forwarded callable, an extension-fallback callee and the inline route `(R.Algorithm)(1)`. Each program
passes `y = Mark(tick(), Cap(Ref())).Algorithm` with `Ref = Cap(K(1))` and `K(x) = x + 1`, and each row ends with
`tick()`, so its value shows how many receiver projections ran before it. In a scratch differential, Lean and current
C# agreed on every program below and on each case's probes. The maintained Lean guards cover the four programs,
and `KatLangArityLaws/SupplyTimeClassificationGuards.lean` checks their final tick counts. The values in brackets are
the synchronous results from a scratch build that restored the supply-time classification from before Option S
(`61e70712^`). Its asynchronous engines threw `UnreachableException` in the first three programs:

- a map callback, `map([], A), map([tick(), tick()], A)[1], tick()`. Option E gives `S[L[], 3, 4]`.
  The empty map applies nothing. The second map finishes its input (1 and 2) before projecting `y` (3).
  The earlier comparison gave `S[L[], 2, 3]` [`S[L[], 3, 3]`] when indexing demanded just one item.
- a forwarded callable, `Pass(A), Fwd(A, tick()), tick()`: `S[0, 2, 3]` [`S[0, 3, 3]`]. `Pass(f) = G(f)` forwards
  to the unused parameter of `G(f) = 0`. `Fwd(f, t) = Use(f, t)` forwards to `Use(f, t) = if(t > 0, f(t), 0)`,
  which reads `t` (1) before its call projects `y` (2).
- extension fallback, `repeat(5.A(), 0), repeat(5.A(), tick()), tick()`: `S[5, 6, 3]` [`S[5, 7, 3]`]. `5` has no
  member `A`, so `5.A()` calls the alias. The unused first loop projects nothing; the second demands its count (1)
  before its first iteration projects `y` (2).
- the inline route, `repeat((R.Algorithm)(1), 0), tick()`: `S[1, 2]` [the same] until the owner decision of
  2026-12-09, `S[1, 1]` since (next paragraph). Setting up the loop established the written step's route, and that
  decision projected `y` although no iteration ran (CR-13, D-4). Through the alias `A = R.Algorithm` the same loop gives
  `S[1, 1]`. A counted inline step, `repeat((R.Algorithm)(1), tick()), tick()`, gave `S[3, 3]`, where the alias form
  gives RS's `S[2, 3]`.

No alias owns a cache entry. The receiver's callee `Ref` is published once, when the alias is first used, and not at
all in the unused inline case. The canonical cases `runtime-alias-map-callback-projects-when-applied` and
`runtime-alias-forwarded-callable-projects-when-called` (`conformance/features/runtime-aliases.json`) and
`loop-step-extension-runtime-alias-projects-when-the-step-runs` and the inline case (now
`loop-step-inline-algorithm-setup-projects-nothing`, `loop-steps.json`) pin the results, their probes and the
publications (§ Cache publications).

**The inline step's route waits for its first iteration (owner decisions 2026-12-09, Options 2 and 1).** The inline
route above was the one Option S site where the two step forms still differed. Now a loop setup whose step is an
`.Algorithm` invocation — `(R.Algorithm)(1)`, `R.Algorithm(1)`, `(y.Algorithm)(1)` or `G.Algorithm(1)` —, whatever
its receiver, leaves the route unset: it prepares the written supply (the `.Algorithm` and member
routes' bundle alike) and establishes the callee link `R.Algorithm` without a route, and the first iteration's
projection decides the edge member-first, as the alias does (`call-by-need.md` D-4; Lean `NeedPlan.loopDefersRoute`,
C# `Evaluator.LoopDefersRoute`). In a scratch differential (2026-12-09) over the receiver `Mark(tick(), Cap(Ref()))`,
the inline call form, the dot form, the parameter receiver and the alias `A(1)` gave the same value, `tick()` count,
step count (C# `ConsumedSteps`) and publications on the generic, optimized, suspending asynchronous and forced-twin
routes, and Lean the same values:

| Row | Value | Ticks | Steps | Publications | Before (inline forms) |
| --- | --- | --- | --- | --- | --- |
| `repeat(STEP, 0), tick()` | `S[1, 1]` | 1 | 1 | none | `S[1, 2]` |
| `repeat(STEP, 1), tick()` | `S[2, 2]` | 2 | 6 | `Ref=1` | `S[2, 2]` (receiver at the setup) |
| `repeat(STEP, 2), tick()` | `S[3, 2]` | 2 | 7 | `Ref=1` | `S[3, 2]` (receiver at the setup) |
| `repeat(STEP, tick()), tick()` | `S[2, 3]` | 3 | 6 | `Ref=1` | `S[3, 3]` |

The receiver runs once, at the first iteration's projection, after the count; the second iteration reuses the callee.
A failing receiver `Boom(tick(), Cap(Ref()))` (`t / 0`) gives `S[1, 1]` with zero iterations and the receiver's
`DivisionByZero` inside `repeat` with one (1 tick) or a counted step (2 ticks, the count first) in every form; before,
the inline forms failed at the setup in all three. Host cancellation inside the receiver (`Stop`) never happens with
zero iterations and ends the one-iteration run with the caller's token on every C# route. What stays at the setup:
a route already recorded, the checks of the step's shape (`5.string().repeat(tick())` is `NotAnAlgorithm` before the
count) and the route of every other dotted member step (below). One difference between the forms remains and is not
about timing: through an
alias, a `.Algorithm` target whose RUNTIME receiver declares a member `Algorithm` is refused (`IllegalInEval` "callable
alias target R.Algorithm is not a name or a declared member path", `NotAnAlgorithm` as a loop step), while the inline
step calls that member (`S[10, 2]` with one iteration over `public Algorithm(z) = z * 10`); with a static receiver
both forms call it. The spec cases `loop-step-inline-algorithm-setup-projects-nothing`,
`loop-step-inline-algorithm-projects-when-the-step-runs` and
`loop-step-inline-algorithm-failing-receiver-fails-at-the-first-iteration` pin the Lean side, with tick guards in
`SupplyTimeClassificationGuards.lean`; `SupplyTimeClassificationTests` pins the matrix, the failing receiver and the
cancellation on every C# route. The rows X12–X12k of `RuntimeCallableAliasCorpusTests` run the sites, with
asynchronous receivers and step limits, on the generic, optimized and asynchronous engines.
`SupplyTimeClassificationTests` runs them through the public synchronous and asynchronous entry points with a
genuinely asynchronous host operation `Pause`: an unused site never runs the receiver, and a used one runs it exactly
once.

**Every spelling checks the member at the first iteration (owner decision 2026-12-09, Option 1).** Option 2 as first
built deferred only a receiver it classified as runtime (a parameter head, or a path through an alias binding) and
kept a static receiver's route at the setup, on the claim that this moved nothing observable. Reviewer 1 refuted it
with `G(x) = { public Algorithm = x; 0 }`, whose member cannot be read outside a call of `G`. A scratch differential
(2026-12-09) at `4ed3d112`, on the Option 2 build and on the final build, over the C# public synchronous and
asynchronous entry points, the generic and optimized evaluators and the forced twin, and Lean (`runResultM`):

| Step (zero / one / `tick()` iterations) | `4ed3d112` | Option 2 build | Final |
| --- | --- | --- | --- |
| `G.Algorithm(1).repeat(N)` | refused / refused / refused, 0 ticks | the same | `1` / refused / refused after 1 tick |
| `R = G`, `R.Algorithm(1).repeat(N)` | refused / refused / refused, 0 ticks | `1` / refused / refused after 1 tick | the same as the Option 2 build |
| `Use(o) = o.Algorithm(1).repeat(N)`, `Use(G)` | refused / refused / refused, 0 ticks | `1` / refused / refused after 1 tick | the same as the Option 2 build |
| `repeat((G.Algorithm)(1), N)` | `1` / refused / refused after 1 tick | the same | the same |
| `R = G`, `repeat((R.Algorithm)(1), N)` | `1` / refused / refused after 1 tick | the same | the same |
| `A = G.Algorithm`, `A(1).repeat(N)` | `1` / refused / refused after 1 tick | the same | the same |

Every refusal is LocalOnlyProperty, with 0 steps (1 for the parameter spelling's call of `Use`). Two further
observations move with the check, both making the dotted spelling agree with the grouped and alias ones. The member's
admission record (ledger R-1) is made at its selection: HP-32g's program (`algorithm-route-dot-form-refuses-binding-reuse`)
with `repeat(v, 0)` in place of `Cap(v).Arguments.count` was refused with [A, exported, namedAliasReuse] in both
engines and now gives `S[7, L[6], 5, L[6]]` with `P` published once, as its grouped twin always did
(`loop-step-algorithm-member-admission-waits-for-the-first-iteration`). And an explicit spread among the step's
arguments now runs before the check: `G.Algorithm((1 / 0)*).repeat(0)` was LocalOnlyProperty and is `DivisionByZero`,
as `A((1 / 0)*).repeat(0)` always was. A static receiver that declares `Algorithm` still calls it in every form
(`Obj.Algorithm(1).repeat(2)` is `100`). Unchanged at the setup, and so still differing between the dotted and grouped
spellings, is the route of another dotted member step `t.N(args)`, which decides the step's bundle: with
`G2(x) = { public F = x; 0 }`, `G2.F(1).repeat(0)` is refused (0 ticks with a `tick()` count) while
`repeat((G2.F)(1), 0)` is `1`, and over the runtime receiver `y` above, `repeat(R.Step(1), 0), tick()` is `S[1, 2]`
while `repeat((R.Step)(1), 0), tick()` is `S[1, 1]` (`loop-step-member-route-is-decided-at-the-setup`). The spec cases
`loop-step-algorithm-member-check-*` pin the six spellings in Lean, with tick guards in
`SupplyTimeClassificationGuards.lean`, and `SupplyTimeClassificationTests` on every C# route. (Superseded by the owner
decision of 2026-12-10, C2-1, `call-by-need.md` D-4: one timing rule for every spelling; the static spellings are
refused before running, and the spelling dimension of these cases is gone.)

HP-35's bare-first order is the host-parent pair HP-35m and HP-35n (§ Host-built `.Algorithm` member routes). A private
declared `Algorithm` was probed the same way, host-built and as source: `A(5)` over `Algorithm(k) = k + 1`, and the
ticking member read bare first. Each gave the same values, ticks and entries as its public counterpart in both engines,
and the same C# route decisions. It takes the same route, so it was not added as a case.

## Planned-loop temp family (F01 follow-up)

The follow-up of § 7 of the 2026-11-20 C#/Lean differential bug hunt, on the
contract of F01 Option A above: a small deterministic generator family of
`repeat` and `while` steps (`PlannedLoopTempFamily`, checked by
`PlannedLoopTempFamilyTests`, Lean half in the generated
`lean/CoreTests/PlannedLoopTempFamily.lean`, flag
`KATLANG_REGENERATE_PLANNED_LOOP_TEMP_FAMILY`). It is separate from SEM-2B and
from the hand-written F01 table. The plan-retention gate differential (E-21)
checks all 36 programs against their encoded trees.

**The family.** Every step `Step(n, acc)` declares the same four temps:

- `T = n * 2`, the F01 anchor: pure, plannable and local-only, read k times in
  every state-forming round.
- `F = n * 10 + tick()`, the fallback temp: the planner cannot plan the
  `tick()` call.
- `K = 7`, exported and self-contained. A `while` step's continuation row
  `n + K <= R + 7` reads it once more in every round, the false round included.
- `U = n + 100`, declared and never demanded.

The rows are `n + 1`, `acc + (T + K)×k` (each group with `+ F` on the fallback
path) and, for `while`, the continuation row. Each case runs its loop in two
activations (two root rows, initial accumulators 0 and 100) at activation depth
0 (the step at the root), 1 (inside `Run(b)`) or 2 (inside `Outer(c)` around
`Run(b)`). Depth, the round count R ∈ {1, 2, 3} and the reuse k ∈ {1, 2, 3}
follow the L9 orthogonal array (each pair of levels of two factors exactly once)
for each loop kind and path: 36 cases.

- *Planned path.* F is undemanded, so every row is planned: T and K live in
  frame slots, F's refusal is recorded and U is planned and never read.
- *Fallback path.* The accumulator row reads F, which has no plan. The planner
  withdraws every temp plan ("local properties require the shared generic cache
  in a partially planned loop"), and the accumulator and continuation rows run
  generically inside the optimized loop, through the run's cache.

**Expectations.** `PlannedLoopTempFamily.Predict` simulates the arithmetic and
the reads in evaluation order (a `while` round's continuation row first) under
the approved reading. A round publishes each temp it demands once, later reads
in the round reuse that value, an undemanded temp does no work, and `tick()`
advances once per establishment of F. That gives the neutral observation, the
four per-name counts (zeros are watched), the tick count and the optimized
route's frame-slot split (the planned path's T and K, nothing on the fallback
path). Nothing is copied from a run.

**What the approved route policy compares.**

| Observation | Routes | Compared with |
| --- | --- | --- |
| Neutral observation (value, root emitted count) | generic, optimized, suspending async; each ordinary and with retained invocation plans (`InvocationPlanTestSeam`) | the constructed one |
| Value, host-call log | both engines, the engine's async twin, generic, optimized, forced twin (`SixRouteAgreement`) | the constructed value; no host call |
| Final `tick()` output in a second run with that row appended | the same six routes | constructed tick count plus one; no host call |
| Publications per binding name | generic and optimized, both passes | each other and the constructed counts |
| Publication total | suspending async | generic |
| `tick()` count (run budget) | generic, optimized, suspending async | the constructed count |
| `obs`, `cacheEntries` for the four names, `cacheTotal`, `tickTotal` | Lean | the constructed values |

Route-specific observations, never compared with Lean, are:

- the storage split on the optimized route: frame slots against the constructed
  split, and the run cache's own store count (all publications on the generic
  route, the rest on the optimized one);
- the planner's path, read from the observed optimized run's diagnostics in
  both passes: one plan build and execution per activation, the plan identity,
  every temp's and row's plan or refusal, and the number of generic row
  evaluations;
- the publication order and the operational counters (steps, checkpoints, peak
  depth, materialized items), between generic and optimized and between the two
  passes.

The async cache reports only the publication total. The public engines expose
ticks through the extra output row and have no cache observer. The supplementary
readout run is C#-only. Lean checks the original program. The whole family is in the
shared domain: the tick counter is modeled language state, and Lean's
`tickTotal` reads the final `EvalState.tickCounter` under `publicationsOf`'s
completion rule (four hand-written state guards).

**Telling the readings apart** (`Readings_AreToldApartExactlyWhereTheVariedDimensionsReachThem`).

| Rejected reading | Told in | Changes the value in |
| --- | --- | --- |
| The exported temp keeps one run entry | every case (two activations) | no case |
| One entry per loop execution | R ≥ 2 or `while` | R ≥ 2 |
| Keyed by the outermost invoked owner | depth ≥ 1 and (R ≥ 2 or `while`) | depth ≥ 1 and R ≥ 2 |
| Every read evaluates and publishes | k ≥ 2 or `while` | fallback path, k ≥ 2 |
| Demanded temps never publish | every case | no case |

So each dimension is needed: without depth ≥ 1 the outermost-owner key is the
round itself, without R ≥ 2 or a `while` a loop's memo is the round's, and
without k ≥ 2 or the `while` row's extra read a temp is read once per round.
Where the value does not change, only the publication guards tell the reading.

**Negative controls.** `PerturbedRecorder_IsRejectedExactlyWhereTheFamilyCanTellIt`
puts a perturbed `ZeroArgPublicationObserver.PublicationRecorder` on the two
synchronous cache-recording routes. The async route keeps the reference cache.
For each perturbation the test pins, case by case, the requirement of the
policy that rejects it. It also pins where the constructed expectations alone
reject it, with no route compared with another.

| Perturbation | Rejected by the policy | Rejecting requirement | Constructed expectations alone |
| --- | --- | --- | --- |
| Planned slot reports dropped (the observer before F01) | the 18 planned cases | per name | the same 18 |
| Run-wide key (one entry per binding and run) | all 36 | per name; async total on the fallback path | all 36 |
| T's and K's slots reported under each other's names | the 18 planned cases | per name for `while`, order for `repeat` | the 9 planned `while` cases |
| Every read evaluates afresh | the 30 with k ≥ 2 or `while` | per name; async total on the fallback path | the same 30 |
| Every reuse counted as a publication | the same 30 | the same | the same 30 |

The unperturbed recorder is rejected nowhere. On the fallback path both
synchronous routes share the perturbation, so their per-name comparison cannot
see it. The async reference route's total or the constructed expectations
reject it there.

**Lean model mutants (2026-11-21, scratch copies outside the tree, not in the
suite).** Each copy holds the model and this module and was built with `lake
build CoreTests.PlannedLoopTempFamily`. The unmutated copy passed every guard.

| Mutant of `KatLang.lean` | Failing case guards (of 252) |
| --- | --- |
| The cache key loses its binding context and environment (one entry per binding and run) | 174: T, K and the total in all 36 cases; F and the tick count in the 18 fallback cases; `obs` in 30 (the six one-round planned cases keep their value) |
| The key's property name is wrong (`binding.name ++ "'"`) | 90: exactly the T and K name guards of every case and the F guards of the fallback cases; `obs`, totals and tick counts pass |
| Every read misses (`lookup []`) | 24: `obs` and `tickTotal` of the 12 fallback cases with k ≥ 2. Every cache guard passes, because Lean's `insert` keeps one entry per key, so only the tick effect shows the evaluation count |

The first mutant reached Lean's 100-error limit under `lake build`, so its
count comes from `lake env lean -DmaxErrors=5000`. Logs are in
`artifacts/validation/plt-probe/lean-mutants/`.

**Cost (2026-11-21).** The module is 80,747 bytes with 262 guards: seven per
case (`obs`, four names, the total and the tick count), the five cache-state and
four tick-state guards, and one count guard. `lake build CoreTests` built it in
10 s, and the model alone builds in 14–15 s in a scratch copy. The C# class (82
tests) runs in about 2 s.

**Not covered.** The family does not cover explicit temp calls (`T()`), alias
temps, failing temps or handovers (the F01 table covers them). It also leaves
out host operations, cancellation and resource limits.

## Consulted-level re-entry family (2026-12-02; extended 2026-12-03, 2026-12-04 and 2026-12-06)

The witness family of THE CONSULTED LEVEL IS A LANDING
(`language-rules/evaluator-and-hosting.md`): a small deterministic generator
(`SemanticGrammar.BuildConsultedLevelReentry`, enumerated by `ConsultedLevelReentryFamily` with
the grammar's `ChoiceTreeChooser` and checked by `ConsultedLevelReentryFamilyTests`,
Lean half in the generated `lean/CoreTests/ConsultedLevelReentryFamily.lean`,
flag `KATLANG_REGENERATE_CONSULTED_LEVEL_REENTRY_FAMILY`). It grows the frontend
fuzz seed `px_consulted_level_reentry` and the four hand-written re-entry shapes
of `ExposureConsultedLevelLandingTests` into ordinary-source variants. The seed
file stays in the frontend corpus unchanged, and it is one generated case byte
for byte (`clr/root-level/name-member/row-name`). The landing tests' deeper
shape is another, also byte for byte (`clr/wrapped-both/qualified-nested/deeper-qualified`).
The fuzz host's `frontend-reentry-source`
command lists every ID and emits the source of a selected ID (`dotnet/fuzz/README.md`).
The family is an exposure
corpus: its clean programs join the plan-retention gate differential (E-21) and the
Q-59 corpus comparison, and its module runs no program.

**The family.** Every program declares `L(z)` with `open T.U`. `U`, declared in
`L`'s own member `T`, reads a binding by its bare name. `D` reads `U`'s `C`
through the open and adds `0`, the absence series' call to `Apply`, or the
mixed-footprint series' `if(false, Q1.V + …, 0)`.
`L`'s output is its inside reader `B`, `N(2)` for the nested holder, or
`B + Missing` in the recovery tree.

| Factor | Levels |
| --- | --- |
| Inside route | `L.D`; `A.D` with `A = L` declared inside `L`; `A.D` with `A = L` declared beside `L`; `M.L.D`, through the enclosing `M`'s name |
| Inside holder | `public B = …`; a block held by a call argument, `Apply({ public K = … ⏎ K })`; a block held by a list item, `[{ public K = … ⏎ K }][0]`; `L`'s own member `N(w) = { public B = … + w ⏎ w }` (absence series only) |
| Outside reader, after `L` | an output row's block, `{ public X = Apply(L.D) ⏎ X }.X`; a sibling's member, `P(p) = { public X = L.D ⏎ p }` with the row `L(1)`; one level further down, in `P`'s `R(r)`, with the row `L(1) + P(3)` |
| Outside route | `L.D`; `A.D` through the alias beside `L`; `M.L.D` |
| Binding | Re-entry reads `L`'s own `z` at the root, `z` inside `M(m)`, or `z + m`. Controls read `M`'s `m` and omit `z`. Both sides of the bound-owner and mixed-footprint pairs also read every enclosing `vk`. |
| Absent owners (absence, shared-settlement and mixed-footprint series only) | none, 16 (`SettlementShare.MaxFootprint`) or 17 root-level owners `Qk(ak) = { public V = ak ⏎ V }` in the absence series, 15, 16 or 17 in the shared-settlement series, with `D` reading `C + Apply([Q1.V, …])`; 6, 7 or 8 in the mixed-footprint series, with `D` reading `C + if(false, Q1.V + …, 0)` |
| Recovery (one case and its control) | `open T.U, Nowhere, Apply`, the row `B + Missing`, and the sibling `P(p)` without its output row |
| `M`'s own reader (shared-settlement series only) | `public Z = M.L.D + m`, declared in `M` after `P` |
| Enclosing owners (bound-owner and mixed-footprint series only) | 13, 14, 15 or 16 (`MaxFootprint - 3` to `MaxFootprint`) owners `Wk(vk)` nested around `M` in the bound-owner series, 8 (`MaxFootprint / 2`) in the mixed-footprint series, the first outermost. Each one's output is its call of the next, `Wk(k)`, and the innermost's is `M(1)`. `U` also reads every `vk`, and the program declares no `Apply` |

The base's 27 re-entry cases take every (inside route, holder, outside reader)
of the first three routes and holders once. Their binding is `(r + i + o) mod 3`
over the three re-entry levels and their outside route is the alias where
`(r + 2i + o) mod 3 = 1`, with `r`, `i`, `o` the factor positions. So each
binding meets each level of every other factor three times, and the alias meets
each level three times. Each control repeats its re-entry case with `m` alone:
54 cases. The extensions follow, and the base keeps its order, IDs, sources and
Lean definitions:

| Group | Re-entry cases | Shape |
| --- | --- | --- |
| Qualified re-entry | 9 | inside route `M.L.D`, every base (holder, outside reader) once; binding `z` where `i + o` is even, else `z + m`; outside route `(i + 2o) mod 3` over name, alias and `M.L.D` |
| Absence series | 3 | the landing tests' deeper shape (`z + m`; `M.L.D` read from `N(w)` inside `L` and from `P.R`), then the same with 16 and 17 absent owners |
| Recovery tree | 1 | the sibling-member reader at the root (`z`, `L.D` both ways) with four front-end diagnostics |
| Shared-settlement series (2026-12-04) | 3 | the absence series' program with `M`'s own reader `Z`, at 15, 16 and 17 absent owners |
| Bound-owner series (2026-12-04) | 4 | the qualified member holder with the deeper reader (`z + m`, `M.L.D` both ways) inside 13, 14, 15 and 16 enclosing owners whose parameters `U` reads |
| Mixed-footprint series (2026-12-06) | 3 | the bound-owner series' program inside 8 enclosing owners, with `D` also reading the members of 6, 7 and 8 absent owners in a branch no run takes |

With a control for each re-entry case, the family has 100 cases; 98 are clean
(94 and 92 before the mixed-footprint series, 86 and 84 before the bound-owner
series).

**Expectations, constructed from the exposure rule.** `D`, `U` and the inside
readers `B` and `K` require the binding at their own positions: `z` at `L`, `m`
at `M`. The nested holder's `N` is exported, and its `B`, one level below `L`,
requires the binding and `N`'s `w`. `L` and an alias of it require what is bound
above `L`. The outside reader keeps only what its own check site reaches (Q1):
never `L`'s `z`, `m` when `M` binds it, and `R`'s `r`. For the same reason `D`
requires no absent owner's `ak`, while each `Qk.V` requires its own. `M`'s own
reader `Z` is such an outside reader at `M` itself and adds `m`, so it requires
`m` at position 0 alone. In the bound-owner and mixed-footprint series `U` also reads every
enclosing owner's `vk`, so each declaration that requires what is bound above
`L` requires every `vk` too: the innermost owner's one level above `m`, and each
further owner's a level higher. `M` requires them from position 0, each `Wk`
requires the parameters of the owners around it, and the outermost owner is
exported. Every other declaration is exported, and the recovery
tree's declarations are classified like their clean counterparts'. In the base and the nine qualified pairs, `B` is
`1`, or `Apply`'s `0` when `K` is a call argument. The row reader's row is `0`,
and the series' row `L(1) + P(3)`, which is `N(2) + R(3)`, is `5`. The row of
the bound-owner and mixed-footprint series is `B + R(3)`, `4`: no run takes the
branch that reads the absent owners. The recovery
tree's diagnostics and their spans are constructed too, in reporting order:
`ExplicitParametersRequireOutput` at `P`'s `p`, `UndeclaredIdentifier` at
`Missing`, `UnresolvedOpenTarget` at `Nowhere` and `IllegalInOpen` at `Apply`,
which has a parameter and so is no provider. Every engine refuses the recovery
tree with exactly those diagnostics.

**Reads that can never pass (2026-12-10).** Since the owner decision of 2026-12-09
(Option B; `language-rules/ownership-and-lookup.md`, THE NEVER-PASSING READ) a clean
case whose text holds a read that can never pass where it is written is refused
before it runs, and its constructed diagnostics are those reads, each
`LocalOnlyProperty` at its written path (`ConsultedLevelReentryCase.ExpectedNeverPassingReads`):
`D`'s read of each absent owner's `Qk.V` (the absence, shared-settlement and
mixed-footprint series), and in a re-entry case the outside reader's read of `D`
and `M`'s reader `Z`'s, since `D` needs `L`'s `z` (a control's `D` needs only `m`).
57 of the 98 clean cases hold such a read; their classifications are unchanged,
and the values above are those of the other 41 and of the trees themselves.

**Generated, admitted and checked.** No rule excludes a case from the C#
checks. The two recovery trees have no Lean program, because the exposure
judgment concerns elaborated source and Lean has no surface front end. E-21 and
the Q-59 corpus walk exclude them as invalid front-end programs.

| Check | Side | Cases |
| --- | --- | --- |
| Frontend fuzz target (`FrontEndInvariants.Check`), with wrapper parity and input independence sampled; every source is load-free and skips module stages 8 and 9 | C# | 100 |
| Exactly the constructed diagnostics (none, or the recovery tree's four); Footprint and ExactBoundOwners publish the Unshared settlement's diagnostics and metadata; no unsupplied requirement | C# | 100 |
| Every declaration's classification, names and owner positions against the constructed ones | C# | 100 |
| Value on both engines and the async twin against the constructed one, or a `ParseFailure` with the constructed diagnostics | C# | 100 |
| The absence record's limit, through `SettlementAbsenceOverflows` in every share mode (below) | C# | the 6 absence-series cases |
| A reused record: overflows, frames, exact-key hits and refusals with and without `Z`'s read, in every share mode (below) | C# | the 6 shared-settlement cases |
| A reused settlement past its footprint's limit with every absence record complete: exact-key hits, overflows and refusals with and without `U`'s reads of the enclosing owners, in every share mode (below) | C# | the 8 bound-owner cases |
| A reused settlement past its footprint's limit only with its present and missing memberships together: exact-key hits, overflows, refusals and absence tests, with and without `U`'s reads of the enclosing owners and with and without `D`'s reads of the absent owners, Footprint and ExactBoundOwners against Unshared (below) | C# | the 6 mixed-footprint cases |
| A host-built level that names what `D` reads: no requirement, no overflow, the same metadata in every share mode (below) | C# | the shared-settlement program at 15, 16 and 17 names, re-rooted (not a family case) |
| Structural preflight admits the tree; plan-retention gate verdict (none may capture calls) | C#, Lean `MayCaptureCallsCorpus.lean` | 98 |
| Lean's own derivation (`derivedExposures`, carried metadata erased) states the constructed classification of every declaration (`derivesExactly`) | Lean | 98 |
| Q-59: the carried metadata is the derived one (`disagreements`), and the missing-capture, spurious-capture and wrong-owner controls hold (`failedControls`) | Lean `ExposureJudgmentCorpus.lean` | 98, all controlled |
| Lean's never-passing judgment (`neverPassingReads`) refuses exactly the constructed reads, by member, owner and parameter (`refusesExactly`); C# reports exactly the same reads | Lean, C# | 98 (57 refused) |

*The controls' counts are pinned per list (2026-12-04).* Until then
`ExposureJudgmentCorpus.lean` pinned the number of programs its controls change
for this family alone, as a literal, and required only a positive count on
three other lists. `MayCaptureCallsLeanArtifactTests` owns the lists, so it now
also states, per list of source programs, in how many programs C# published a
local-only member (`languageSpecProgramsWithLocalOnlyMember` and its five
siblings in the generated `MayCaptureCallsCorpus.lean`), counted from the
published metadata by the harness's one requirement walk. The hand-maintained
file requires `controlled` to find a local-only member in the derived
classification of exactly that many programs of each list, keeps the positive
floor on the four lists that hold such programs, and requires every program of
this family's list to be one. It holds no such number itself. On 2026-12-04 the
counts are 161 of 752 language-spec programs, 66 of 2,808 explorer programs, 44
of 735 generated programs, 0 of 12 loaded-module programs, 36 of 36 planned-loop
programs and 92 of 92 here: 399 of 4,435. The first five counts match Lean's
earlier `controlled` results. The re-entry list gained eight controlled programs,
up from 84. The six equalities are checked by `lake build KatLangArityLaws`. The generator's class
keeps the counts as floors (`ControlRatchet_EverySourceListKeepsItsProgramsWithLocalOnlyMembers`).
On 2026-12-06, with the mixed-footprint series, they are 163 of 755, 66 of
2,808, 44 of 735, 0 of 12, 36 of 36 and 98 of 98: 407 of 4,444. The other
changes are three language-spec programs added on 2026-12-05 and 2026-12-06,
two of them with a local-only member. Adding the portable HP-32f and HP-32g
controls on 2026-12-07 raises the language-spec count to 165 of 757 and the
overall count to 409 of 4,446. The floors include both controls. On 2026-12-10
the owner decision of 2026-12-09 (Option B) makes a source program that holds a
read that can never pass parse-level, refused before it runs, so such programs
leave the language-spec and explorer lists, and the owner decision of the same
day that judges an alias row where it is written, whatever reads it, takes
`open-reference-checked-where-it-is-opened` out as well: 138 of 731 and 64 of
2,806 (194 of 786 and 66 of 2,808 before), with 44 of 735, 0 of 12, 36 of 36
and 98 of 98 — this family keeps its refused trees, whose refusal its Lean
module guards —: 380 of 4,418. The two floors follow, to 138 and 64.

**Different cases.** The 100 programs publish 100 different parse and requirement
fingerprints. The protected outside readers `X` sit at six positions: the root's
row block, `P.X` and `P.R.X`, and the same three inside `M`; the shared-settlement
series adds `M`'s own reader `Z`, the bound-owner series puts `M.P.R.X`
inside 13 to 16 enclosing owners, and the mixed-footprint series inside 8. Inside readers select the same member through
four routes from four holders. The four hand-written shapes have no alias route,
list holder, deeper reader at the root, outer-binding control, absent owner,
reader declared in `M` itself, enclosing owner or diagnostic.

**The absence record's limit (2026-12-03).** No level of either reader's chain
holds a `Qk`, so each absent owner is one entry in the absence record of every
settlement that reads `D`'s walk. The share counts the frames whose record
became unavailable (`FrontEndTraversalObservations.SettlementAbsenceOverflows`).
Footprint, ExactBoundOwners and Unshared report the same counts:

| Absent owners | Re-entry case | Control |
| --- | --- | --- |
| 0 (the hand-written shape) | 0 | 0 |
| 16 | 3 | 0 |
| 17 | 6 | 6 |

In the control the record for `D` lists the absent owners alone. It holds 16 entries.
In the re-entry case the outside reader's records also list `L`, whose `z` its
chain lacks, so they overflow already at 16. At 17 the records computed on `L`'s
chain, which list the owners alone, overflow as well. `ConsultedLevelReentryFamilyTests`
checks those count relations at the current `MaxFootprint`. It also replaces
the outside read with `public X = r`. With only the inside read, the counter is
zero at 16 owners and positive at 17 in every mode. Replacing the inside read
with `public B = w` as well gives zero at 17. These C# controls keep every
`Qk.V` in `D`. The frame that crosses the limit was identified on an
instrumented scratch build (below). The inside settlement is `D`'s seed, keyed
at `M`'s level, computed from site `L` and landed at `L`. At 16 owners its
record keeps 16 entries and is not shareable. At 17 the frame logs the 17th entry
as an overflow and the record is unavailable. In production all six cases
publish the Unshared metadata.

**The record's three other mechanisms (2026-12-04).** The absence series fills
its records with missing owners only. The 2026-12-03 follow-up named three more
mechanisms to check. The absence record tracks names looked up from the site
and propagates a reused result's unavailable record. The separate footprint
tracks membership in the bound-owner set. Existing lower-level coverage was:

| Mechanism | Existing tests |
| --- | --- |
| Absent names | `ExposureSettlementFootprintTests.AnAbsenceRecord_AnswersOnlyASiteWhoseChainLacksWhatItNames` and `AnUnavailableAbsenceRecord_AnswersItsOwnSiteOnly_AndIsNeverReadAsEmpty`, on records and chains the tests build |
| A reused unavailable result | `ExposureCheckSiteTests.TheAbsenceRecord_IsCompleteAtItsLimit_AndUnavailableBeyondIt` covers same-site reuse from 16 foreign owners. The shared-settlement series below additionally checks propagation into the reader's own record. |
| A footprint past its limit | `ExposureSettlementFootprintTests.AnOverCapFootprint_FallsBackToExactKeys` (the nested-owner chain at 16 and 17 owners), `WithoutAUsableFootprint_ASettlementAnswersItsExactBoundOwnersOnly` and `ARelevantBoundOwner_ChangesTheAnswer_AndItsFootprintKeepsTheTwoApart` |

*Ordinary source cannot put a name in the absence record.* A name enters a record only through
`SummaryScope.TryResolveRequirement`, for a requirement without an owner
(`NoteSiteName`). The resolver records the lookup even when it finds a binder.
The dependency graph qualifies a name with its owning
algorithm. The resolver's single-name walk takes the owner from the scope that
declares the parameter (`ElaboratedPropertyScope.OwnerAlgorithm`). That owner
is null only on a level built from a `ScopeCtx` a host constructed directly,
because every evaluator-wired scope has an owner. A scratch copy of the working
tree whose resolver only adds an event log logged no owner-less requirement
and no absent name over 24,000 archived frontend fuzz programs, the 2,821
explorer programs, the 103 frontend seeds, the 744 generated programs, the 888
language-spec programs and the 80 family sources of 2026-12-03, in Footprint.
Outside the family no program overflowed an absence record or a footprint, and
none reused an unavailable result. So the family has no case for absent names.
The unit tests above remain their coverage.

*A host-built level cannot either (2026-12-04, follow-up).* The exposure run
does not read a host level's `ScopeCtx.Parameters`. `PropertyExposureResolver.Resolve`
judges the tree through its analysed static structure, and there a level
without an owner is an algorithm with the host level's opens and properties and
no parameters (`AnalyzedStaticStructures`, `ScopeBody`). So a host level's names
bind nothing in this run: a read of one is no requirement, with or without an
owner, and no name reaches a record. A scratch probe on a copy of production
whose resolver only adds an event log ran the shared-settlement
program with `D` reading `Apply([n1, …, nK])` under four roots: the names as
root properties; the same tree re-rooted under a host level that names them,
with those properties removed; the program as the body of `H(n1, …, nK)`; and
that body re-rooted under a host level that names them. With 1, 15, 16 and 17
names, with and without `Z`, in three modes, the 96 runs logged no owner-less
requirement, no name lookup and no name entry, no record overflowed, and the
three modes published the same metadata for each tree. Under
`H` every `nk` is a requirement of `D` one level above `m`. Under the host level
`D` requires `z` and `m` alone. `AHostBuiltLevel_BindsNoName_SoNoNameReachesAnAbsenceRecord`
keeps that as the applicable control, at 15, 16 and 17 names: the owned program
requires every `nk`, the hosted one none, no record overflows at 17 names
although one that listed them beside `L` would, and every share mode publishes
the same metadata. So a record's names stay reachable only where a test builds
the record or the chain itself (the unit tests above). Whether the evaluator
lets a reader use a member that requires a host level's name is the host-parent
corpus's question (HP-05, HP-18), not this run's.

*The shared-settlement series: a reused unavailable result.* It is the absence
series' program with `M`'s own reader `public Z = M.L.D + m`, declared after `P`,
at 15, 16 and 17 absent owners. The resolver settles `Z` first. Its walk
settles `D`'s seed at `M`'s level from `M` itself. Footprint keeps that seed as
a candidate while its footprint is complete and under its exact bound-owner
key once the footprint overflows. ExactBoundOwners uses the exact key in every
case. The inside reader, checked
from `L`, meets that settlement next. The outside reader `X`, checked from `M`
again, meets it last. The instrumented copy logged that settlement in each
case:

| Absent owners | Re-entry case (`z + m`) | Control (`m` alone) |
| --- | --- | --- |
| 15 | 16 entries (`L` and the owners), footprint 16; the inside reader is refused because its chain holds `L`; `X` takes it | 15 entries; the inside reader and `X` take it |
| 16 | unavailable, exact entry; the inside reader is refused (another site); `X` takes it and absorbs the unavailable record | 16 entries; the inside reader and `X` take it |
| 17 | as at 16 | unavailable, exact entry; refused to the inside reader; `X` takes it and absorbs the unavailable record |

`ConsultedLevelReentryFamilyTests` checks this through the existing counters,
against the same program with `public Z = m`. The table gives the Footprint
counts, with the program without `Z`'s read in parentheses. ExactBoundOwners
counts the same frames, overflows and refusals, and its hits are never
candidate hits.

| Case | Absence overflows (every mode) | Settlement frames: Footprint | Unshared | Exact-key hits added | Refusals |
| --- | --- | --- | --- | --- | --- |
| Re-entry, 15 | 0 (0) | 100 (96) | 150 (112) | 0 | 1 |
| Re-entry, 16 | 6 (3) | 105 (101) | 158 (118) | 1 | 1 |
| Re-entry, 17 | 9 (6) | 110 (106) | 166 (124) | 1 | 1 |
| Control, 15 | 0 (0) | 82 (96) | 150 (112) | 0 | 0 |
| Control, 16 | 0 (0) | 86 (101) | 158 (118) | 0 | 0 |
| Control, 17 | 9 (6) | 110 (106) | 166 (124) | 1 | 1 |

The test asserts the relations, not the numbers. `Z`'s read adds overflows
exactly when its record is unavailable, and every mode counts the same: where
`X` absorbs the reused unavailable record, Footprint counts what Unshared counts
when `X` computes its own. The counter counts frames, not entries. A frame whose
record became unavailable counts once, whether its own walk overflowed or it
absorbed an unavailable record.
In the sharing modes the read adds fewer settlement frames than there are
absent owners, and in Unshared more. In the two controls with a complete record
it removes frames, because the inside reader takes `Z`'s record instead of
walking. In Footprint, `Z`'s read adds one exact-key hit exactly when the record
is unavailable: `X`'s reuse of the exact entry. Each sharing mode refuses
exactly one settlement, the inside reader's, in every re-entry case and in the
17-owner control, and none in the other two controls. The program without `Z`'s
read refuses none. Both sharing modes publish the Unshared diagnostics and
metadata for all six generated cases and their six `Z = m` measurement controls.
All six generated cases join the Q-59 comparison.

*A footprint past its own limit.* Every settlement key in the series binds no
owner. A settlement past the footprint limit answers its exact bound owners only
(none here), so it changes only how the share keeps the settlement, as an exact
entry instead of a candidate. It never changes which settlement answers. The
instrumented log shows the footprint crossing its limit one frame above `D`'s
seed, from 15 owners in the re-entry case and 16 in the control. That frame
adds one membership to the seed's full footprint, and the reader's `M.L.D`
reference takes the result as exact, while the absence records stay complete.
On the reused settlement both limits are crossed together at 16 owners in the
re-entry case and 17 in the control, because every membership `D`'s walk reads
from `M` is an owner that `M`'s chain lacks.
Separating them there needs a present or bound owner in that walk: the
bound-owner series below. The footprint tests above cover a footprint past its
limit under different bound owners.

*The bound-owner series: the footprint's limit alone (2026-12-04, follow-up).*
Resolving an owner-qualified requirement tests whether its owner is bound.
In this series a present membership comes from a reference that has left the
owner's body through its output. An unbound owner found on the chain below the level
is a landing there, and that settlement is not kept. So the series lets the
inside reader's reference escape. `public B = M.L.D` is `L`'s output, `L(1)` is
in `M`'s, and `M(1)` and each `Wk(k)` are the output of the owner around them.
The reference is settled again at every level above `L`, with the owners it has
left bound. `U` reads `z + m + v1 + … + vk`, so at the root `D`'s walk reads a
present membership for every enclosing owner, for `M` and, in the re-entry
case, for `L`. None is an absence-record entry. The instrumented copy logged
two settlements of `D`'s seed under those bound owners at each level: the first
through `L`'s output while the level's summary settles, with a footprint of
present memberships only and an empty absence record, and then the reference's
own, which takes the first from the share. That reuse is a candidate hit while
the footprint holds at most 16 memberships and an exact-key hit past it. Footprint:

| Enclosing owners | Memberships at the root: re-entry, control | Exact-key hits: re-entry | Control | Settlement frames: re-entry | Control |
| --- | --- | --- | --- | --- | --- |
| 13 | 15, 14 | 0 | 0 | 349 | 344 |
| 14 | 16, 15 | 0 | 0 | 369 | 364 |
| 15 | 17, 16 | 2 | 0 | 391 | 384 |
| 16 | 18, 17 | 4 | 2 | 413 | 406 |

The two exact-key hits at each level past the limit are the reuse of the
`T.U` open reference and the reuse of `D`'s seed. The trace shows both at the
root at 15 owners in the re-entry case, at the root and `W1` at 16, and at
the root alone at 16 in the control. ExactBoundOwners counts 18, 19, 21 and 23 hits in the
re-entry case and 18, 19, 20 and 22 in the control, none a candidate hit, and
Unshared settles 350, 370, 392 and 414 frames (350, 370, 390 and 412). In every
mode and at every count no absence record becomes unavailable, no absence test
runs and no kept settlement is refused for its record: the series crosses the
footprint's limit and nothing else. `TheBoundOwnerSeries_PassesTheFootprintLimit_WhileEveryAbsenceRecordStaysComplete`
asserts the relations, not the numbers: an exact-key hit exactly when the
root's memberships are past `MaxFootprint`, twice as many one owner later, and
the control one owner behind. It also runs each program with `U` reading
`z + m` (or `m`) alone. That twin binds the same owners and reads the
membership of `M` and, in the re-entry case, `L` only, and it has no exact-key
hit at any count: the limit counts memberships read, never owners bound. All eight cases publish the
Unshared diagnostics and metadata in both sharing modes, and all eight join the
Q-59 comparison.

Two scratch rounds chose the shape. Every variant of both publishes the same
metadata in all three modes, and none overflows an absence record. The first
set the shared-settlement program inside 0, 1 and 13 to 18 enclosing owners
(256 variants: the parameters read in `D` or in `U`, the inside reader `N`'s
member or `L`'s own `B` in `L`'s row, with and without `Z`, and `X` in `R`'s
row or not). A settlement past the limit was reused only where the inside
reader is row-held, and in none of the 128 variants whose reader stays in `N`,
where no owner is bound. Reads in `U` gave two exact-key hits per level past
the limit and reads in `D` one. With `Z`, or with `X` in `R`'s row, a re-entry
variant also ran absence tests and refused a settlement, so the series has
neither. The second round (192 variants of the qualified shape) read the
parameters in `D` through `Apply([v1, …])`. The root's settlement then read the
live summary of `Apply` and was not kept, and the first exact-key hit came one
owner later. Hence the reads are in `U`'s binding row and the series declares
no `Apply`.

*The mixed-footprint series: present and missing memberships together
(2026-12-06).* The bound-owner series reads present memberships only, and the
absence and shared-settlement series read missing ones only. This series
reuses a settlement whose footprint passes the limit only with both kinds. It
is the bound-owner series' program inside 8 enclosing owners, with `D` also
reading `Q1.V + … + Qq.V` of 6, 7 or 8 root-level owners in the branch of
`if(false, …, 0)` that no run takes. At the root `D`'s walk reads a present
membership for every enclosing owner, for `M` and, in the re-entry case, for
`L`, as in the bound-owner series. It also reads a missing membership for every
`Qk`, which no level of either reader's chain holds, so each `Qk` is an entry
of the absence record as well. So the re-entry case reads 16, 17 and 18
memberships at the root and the control 15, 16 and 17, while either kind alone
stays at 10 or fewer and no absence record holds more than the `Qk` and `L`.
The instrumented copy logged every exact-key reuse with the composition of the
settlement it took, all of them `D`'s seed under its exact bound-owner key. At 7
absent owners the root's has 10 present and 7 missing memberships and a
complete record of the 7 owners. At 8 the root's has 10 and 8, and `W1`'s
level's 9 and 8. The control's at 8 has 9 and 8, at the root. No exact entry
was replaced in any mode. Footprint:

| Absent owners | Memberships at the root: re-entry, control | Exact-key hits: re-entry | Control | Settlement frames: re-entry | Control | Absence tests: re-entry | Control |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 6 | 16, 15 | 0 | 0 | 655 | 636 | 108 | 98 |
| 7 | 17, 16 | 1 | 0 | 720 | 697 | 122 | 111 |
| 8 | 18, 17 | 2 | 1 | 785 | 760 | 136 | 123 |

ExactBoundOwners counts 46, 52 and 58 hits in the re-entry case and 46, 51 and
57 in the control, none a candidate hit, and keeps 254, 278 and 302 exact
entries without replacing one. Unshared settles 686, 756 and 826 frames (686,
754 and 824). In every mode no absence record becomes unavailable and no kept
settlement is refused for its record. `TheMixedFootprintSeries_PassesTheFootprintLimit_OnlyWithBothKindsOfMembership`
asserts the relations, not the numbers: an exact-key hit exactly when the
root's present and missing memberships together are past `MaxFootprint`, twice
as many one absent owner later, the control one owner behind, and absence tests
in both sharing modes but none in Unshared. It runs two twins of every case.
With `U` reading `z + m` alone, the root still reads two present memberships
(`M` and `L`) and all the missing ones. The outer-binding control reads only
`M` among those two. With `D` reading `C + 0`, the root reads the present
memberships alone. Both twins reuse footprint candidates at every count. Only
the twin that still reads `Qk.V` checks a nonempty absence record, and neither
twin has an exact-key hit in Footprint. Every case and twin publishes the Unshared diagnostics and metadata
in Footprint and ExactBoundOwners (the scratch probe saw one metadata hash per
program over all 18 programs and three modes), every run returns `4`, and all
six cases join the Q-59 comparison. The shape was chosen on the scratch round
of 2026-12-06 (48 variants: 7 or 8 enclosing owners with 7 or 8 absent owners,
15 absent owners alone and 14 enclosing owners alone, each as a re-entry case,
a control and a `z + m` twin). With the absent owners passed to an `Apply`
declared at the root, the first exact-key hit came one absent owner later, as
the bound-owner round saw with `Apply([v1, …])`. With `Apply` declared in `L`
the counts equal the dead branch's, which declares nothing more.

**Without the landing (scratch, 2026-12-02; not in the suite).** Two exports
of `e4731b63`: production, whose `PropertyExposureResolver.cs` is byte-identical
to this revision's (SHA-256 `d1eb69bd…`), and the same tree without the guarded
call `if (isConsultedLevel) self.NoteSiteLanding(checkedFrom.Depth);` in
`PendingResolution.ResolveReference` (`c0f0fb55…`).

- *Exploration* (the scratch generator before the family existed): 360
  variants over the five factors, `z`, `z + m` or `m` alone, and the outside
  reader declared before or after `L`. All 360 publish the same diagnostics and
  metadata in Footprint, ExactBoundOwners and Unshared, and the constructed
  classification and value above hold for all 1,080 (variant, mode)
  observations. Without the landing, exactly the 162 variants whose `U` reads
  `L`'s `z` and whose outside reader follows `L` change, in Footprint and
  ExactBoundOwners only. In each, the one changed declaration is the outside
  reader, which gains `z@-1`, and a row reader's run becomes
  `LocalOnlyProperty(X)` (54 variants). None of the 90 outer-binding variants
  and none of the 144 variants with the outside reader first changed. So the
  family writes the outside reader after `L` and uses the outer binding as its
  control.
- *The family's own tests on that build*: 37 of 112 fail. The admission test
  fails on exactly the 27 re-entry cases, each at the frontend fuzz invariant
  (`X` requires `z` at owner depth -1); the run test fails on the 9 re-entry
  cases with a row reader (`LocalOnlyProperty(X)`); the Lean-module test fails
  because that export has no module. No control fails any test.
- *Lean*: that build's regenerated module differs from this one in exactly 27
  lines, each a re-entry case's tree carrying `("z", none)` on `X`; every
  constructed derivation guard still holds on those trees, because the
  derivation erases the carried metadata. The Q-59 comparison (`exposureAgrees`
  with the C# prelude) reports exactly the 27 re-entry cases, and none of the
  production trees.

**The extension without the landing (scratch, 2026-12-03; not in the suite).**
Three copies of the working tree over `d6de3b3d`, made without any Git
operation. The production copy's resolver is `d1eb69bd…`. A second copy
removes the same call (`c0f0fb55…`). A third is instrumented (`ab0a5b49…`).
Its three seams are off by default: skip the landing, truncate an absence record
past its limit instead of making it unavailable, and log every completed keyed
settlement and every overflow. With the seams off, its probe output equals the
production copy's on all 80 sources in all three modes (240 blocks of
diagnostics, declarations, settlement counters, metadata and run values).

- *Exploration before the extension*. 54 qualified variants cover `z` or
  `z + m`, three holders, three outside readers and three outside routes. All of
  them gain `z@-1` on the outside reader without the landing; none of their 27
  `m` variants changes. Absence records grown by 14 to 18 sibling owners, or by
  a chain of 14 to 18 nested owners, behave alike on the base's member holder
  with a row or sibling reader. Without the landing the re-entry case changes up
  to 16 owners and, from 17, only if the record is also truncated. No control
  changes. Recovery trees of the sibling-member shape with four diagnostics
  need the landing too.
- *Probe of the 80 family sources*. The probe ran Footprint, ExactBoundOwners
  and Unshared with the landing present and removed. It ran truncation alone in
  Footprint, and truncation with the landing removed in both sharing modes.
  In production every case publishes the same diagnostics and metadata in
  all three modes, with nothing unsupplied. Without the landing exactly 39
  re-entry cases change, in Footprint and ExactBoundOwners only: the 27 base
  cases, the 9 qualified ones, the series at 0 and 16 owners, and the recovery
  tree. Of the 12 additional detections in the family, the zero-owner program
  already had a hand-written landing test. In each case only the outside reader
  gains `z@-1`, and the runs of the 12 row-reader re-entry cases become
  `LocalOnlyProperty(X)`. The series
  at 17 changes only with the landing removed and the record truncated.
  In Footprint, truncation alone preserves every published classification but
  reduces the overflow counter to zero in the 16-owner re-entry case and both
  17-owner cases. Every outer-binding control preserves its classification in
  every observed variant.
- *The family's tests on the landing-removed build*: 53 of 165 fail. Admission
  fails on the same 39 re-entry cases, each at the frontend fuzz invariant (`X`
  requires `z` at owner depth -1). The run test fails on the 12 row-reader
  re-entry cases (9 base, 3 qualified), and the Lean-module test fails because
  the trees differ. The absence-series test fails in Footprint: without the
  landing the outside reader takes the inside settlement at 16 owners instead of
  computing its own record, so no frame overflows there. No control fails, and
  the 17-owner case passes every test.
- *Lean*: that build's regenerated module differs from this one in exactly 38
  lines. Each is a clean re-entry tree with `z` added to `X`'s carried
  requirements, and every derivation guard still holds on them. The Q-59
  comparison (`exposureAgrees` with the C# prelude) reports exactly those 38
  cases, and none of the production trees. Per corpus list the Q-59 controls
  change 161, 66, 44, 0, 36 and 78 programs: 385 in all.

**The mechanisms without their rules (scratch, 2026-12-04; not in the suite).**
Five copies of the working tree over `45d8e5ac`, made without any Git
operation. The production copy's resolver is still `d1eb69bd…`. Each other copy
changes one statement of `PropertyExposureResolver.cs`, matched exactly once.
Each copy was built and ran two test sets: the family class (178 tests) and
`ExposureSettlementFootprintTests`, `ExposureCheckSiteTests` and
`ExposureConsultedLevelLandingTests` (105 tests). A probe compared each copy's
diagnostics, metadata, unsupplied requirements, run values and counters with
production's, for all 86 sources in all three modes. The six series sources
equal the round of scratch variants they were taken from: the same counters
and metadata in every mode, and the same value. On production their
`public Z = m` twins give the counts in parentheses above.

| Mutation | Family class fails | Lower-level classes fail | Published changes in the family |
| --- | --- | --- | --- |
| None | 0 | 0 | none |
| An unavailable record answers every site (`HoldsFrom`) | 4: admission of the 16- and 17-owner re-entry cases of the shared-settlement series, the Lean-module test, the series test | 4: `AnUnavailableAbsenceRecord_…`, the check-site test at 16 and 17 owners, `SettlementsFromIncompatibleSites_AreKeptApart_AndAnExactEntryGivesWay(footprints: False)` | those two cases in both sharing modes: the inside reader takes `Z`'s unavailable record and its `B` loses `z`. The 17-owner control takes it too and changes counters only |
| A reused result's unavailable record absorbed as its empty one (`AbsorbRecord`) | 1: the series test (overflows) | 0 | none. The overflow counter drops by 3 in both sharing modes, in the three cases whose reused record is unavailable |
| A footprint past its limit truncated instead of exact | 1: the series test (exact-key hits) | 1: `AnOverCapFootprint_FallsBackToExactKeys` | none. Footprint work grows wherever a footprint passes its limit (both series, from 15 or 16 owners), and in Footprint `X`'s exact-key hit becomes a candidate hit |
| The landing removed | 56: admission of 41 re-entry cases, the 12 row readers' runs, the Lean-module test, both series tests | 7: the landing tests | 41 re-entry cases, no control |

Without the landing the 39 re-entry cases of 2026-12-03 change as before, in
Footprint and ExactBoundOwners. The shared-settlement series adds two more, at
15 and 16 owners, and in ExactBoundOwners only: `X` gains `z@-1` there, while
Footprint publishes production's metadata. At 17 owners nothing changes. The
two mutations that change no published metadata also ran a wider set: every
test whose full name contains `Exposure` or `Settlement`, and
`FrontEndCaptureOwnerDepthInvariantTests` (1,133 tests), all of which pass on
production. The reused-record mutation fails only the shared-settlement series
test there. The truncated
footprint fails it, `AnOverCapFootprint_FallsBackToExactKeys` and three
`ExposureSettlementFrameChargeTests`.

**The bound-owner series without the landing (scratch, later on 2026-12-04; not in the suite).**
Copies of the working tree over `6b494372`, made without any Git operation.
The production resolver is still `d1eb69bd…`, and the landing-removed one is
`c0f0fb55…` again. Instrumented copies of both ran the probe over the 94
sources in three modes (282 blocks each). Production publishes one metadata per
source in all three modes, with nothing unsupplied. Without the landing 45
re-entry cases change, in 88 (case, sharing mode) blocks, each by `z@-1` on the
outside reader, and no control (0 of 47): the 39 cases of 2026-12-03 and the
four bound-owner cases, at every count, in both sharing modes, and the
shared-settlement cases at 15 and 16 owners in ExactBoundOwners alone. The runs
of the 12 row-reader cases become `LocalOnlyProperty(X)`. The bound-owner cases
need the landing for the same reason as their base shape: the outside reader in
`P.R` would take the inside reader's settlement of `D`'s seed.

*Why ExactBoundOwners alone changes at 15 and 16 owners.* In the
shared-settlement series `Z`'s walk settles `D`'s seed first, from `M`: the
result is `m`, and the record lists `L` and the owners. In production the
inside reader is refused that settlement, because its chain holds `L`. It
computes its own from `L`, which lands at `L`. A settlement with a landing
below its key's level stands from one site only, so the share does not keep it
(the log's `not-shared`, site depth 3). Without the landing the same settlement
has no landing. Its result holds `z` and `m`, its record lists the owners
alone, and the share keeps it. The two modes keep it differently:

- Footprint keeps the settlements of one content and level side by side and
  asks them in order. At 15 owners both are candidates, and `Z`'s, kept first,
  answers `X`, which asks from `Z`'s own site. At 16 owners `Z`'s is an exact
  entry (17 memberships), asked before any candidate. `X` publishes
  production's `m`.
- ExactBoundOwners keeps one settlement per key, and an entry that does not
  hold from a new settlement's site gives way to it
  (`SettlementsFromIncompatibleSites_AreKeptApart_AndAnExactEntryGivesWay`).
  The inside reader's settlement replaces `Z`'s (the log's `kept-exact
  replaced=True`). `X` then asks from `M`, the key's own level. A record is
  tested on the levels from the asking site up to the key's level, exclusive,
  so from that level no level is tested, and `X` takes the inside reader's
  result: `z@-1`.

At 17 owners the inside reader's record is past its limit, so it is unavailable
and answers its own site only: `X` computes its own in both modes, and nothing
changes. The production log holds no replacement in any of the 282 blocks, and
the landing-removed one 14. So this is the lost landing seen through
ExactBoundOwners' one-entry rule, not a second difference between the modes:
with the landing the inside settlement is never kept, and the replacement never
happens.

*The mutations again, with two more.* Seven plain copies of the same working
tree, six of them with one statement of `PropertyExposureResolver.cs` changed
(matched exactly once), each built and run on the family class (196 tests) and
the three lower-level classes (105 tests). The two new mutations move the
footprint's limit by one membership in each direction.

| Mutation | Family class fails | Lower-level classes fail |
| --- | --- | --- |
| None | 0 | 0 |
| The landing removed | 62: admission of 45 re-entry cases, the 12 row readers' runs, the Lean-module test, all three series tests and the host-built control | 7: the landing tests |
| An unavailable record answers every site | 4, as before: admission of the shared-settlement re-entry cases at 16 and 17 owners, the Lean-module test, the shared-settlement test | 4, as before |
| A reused result's unavailable record absorbed as its empty one | 1, as before: the shared-settlement test | 0 |
| A footprint past its limit truncated instead of exact | 2: the shared-settlement test and the bound-owner test (`bound-15`: no exact-key hit at 17 memberships) | 1: `AnOverCapFootprint_FallsBackToExactKeys` |
| The footprint's limit one membership later (17 kept as a candidate) | 2: the same two; the bound-owner test at the same place | 1: `AnOverCapFootprint_FallsBackToExactKeys` |
| The footprint's limit one membership earlier (16 already exact) | 2: the same two; the bound-owner test at `bound-14`, two exact-key hits at 16 memberships | 2: `AnOverCapFootprint_FallsBackToExactKeys`, `FootprintWork_StaysProportionalToTheFrames` |

The bound-owner test fails on the landing-removed copy at its own comparison:
the program whose `U` leaves the enclosing owners unread publishes `z` on `X`
in the sharing modes there. The host-built control fails on it too, because the
re-rooted program is a re-entry program and its `X` gains `z@-1` in
ExactBoundOwners. Neither record mutation touches the bound-owner series, whose
absence records never fill.

**The mixed-footprint series without the landing, and the limit's mutations
(scratch, 2026-12-06; not in the suite).** Copies of the working tree over
`01faea9e`, with this change's generator, tests and Lean module, made without
any Git operation. The production resolver is still `d1eb69bd…`. An
instrumented copy (`9b947aad…`) logs every settlement kept, reused, replaced or
refused, with the present and missing memberships it read; its landing-removed
twin (`037b065f…`) differs from it by the guarded call alone. A plain copy and
three mutants of it ran the test sets below.

- *Probe of the 100 family sources* (300 blocks per build: diagnostics,
  metadata, unsupplied requirements, counters and run values). With the landing
  every source publishes one metadata in all three modes, with nothing
  unsupplied. Without it 48 re-entry cases change, in 94 (case, sharing mode)
  blocks, each by `z@-1` on the outside reader, and no control (0 of 50): the
  45 cases of the bound-owner round and the mixed-footprint series' three, in
  both sharing modes, except the shared-settlement cases at 15 and 16 owners,
  which again change in ExactBoundOwners alone. The runs of the 12 row-reader
  cases become `LocalOnlyProperty(X)`. The mixed-footprint cases need the
  landing for their base shape's reason: the outside reader in `P.R` takes the
  inside reader's settlement of `D`'s seed. Over that series and its twins (18
  programs, 54 blocks) neither log holds a replaced exact entry, so they change
  without the one-entry rule taking part.
- *The family's tests on the landing-removed copy*: 66 of 209 fail. Admission
  fails on the 48 changed cases, the run test on the 12 row readers, and the
  Lean-module test, all four series tests and the host-built control fail too;
  the mixed-footprint test fails at its comparison with Unshared (`X` gains `z`).
  Among the lower-level classes the 7 landing tests fail, of 105.
- *Lean*. That copy's regenerated module (454,404 bytes, with the same 99
  guards) differs from this one in exactly 45 lines. Each is a clean re-entry
  tree whose `X` carries `z` among its required names at no owner position
  (`("z", none)`): the 46 cases that change in Footprint, less the recovery
  tree. A check file per module, the module under another namespace plus the
  Q-59 comparison of its carried trees (`exposureAgrees` with the C# prelude),
  ran with `lake env lean` in the checkout's built environment (about 35 s
  each). Every derivation guard holds on both modules. On the landing-removed
  module the comparison reports exactly those 45 cases, the four bound-owner
  re-entry cases (`bound-13` to `bound-16`) and the three mixed-footprint ones
  among them, and on this module none. For each of `bound-13`, `bound-14`,
  `bound-15` and `bound-16`, both C# sharing modes gave the outside reader
  `X` the extra capture `z@-1`. Unshared kept its original captures and the
  production-mode run still returned `4` on the scratch build. Lean derived
  the original capture list in all four cases. The two shared-settlement trees
  that change only in ExactBoundOwners are included in both modules, carrying
  Footprint's unchanged metadata.
- *Census of the single-entry policy, with the landing* (the instrumented
  copy, Debug, each parse cancelled after 30 s). Every source of the
  differential corpora — 891 language-spec, 2,821 explorer, 744 generated, the
  100 family cases and 103 frontend seeds — and the 24,000 archived fuzz
  programs of the off-chain differential were parsed in all three modes. On the
  4,659 corpus programs the three modes publish the same diagnostics and
  metadata, and no exact entry is replaced in any mode. Of the archive, 23,986
  programs returned within the cap in every mode. Their metadata differs from Unshared's in 19
  (program, mode) pairs of 12 programs, each one a refusal of the reference by
  the static work bound (`StaticStructureLimitExceeded` in place of the tree):
  Unshared in all 12, ExactBoundOwners as well in 5, while Footprint completes
  every one. The 14 programs that passed the 30 s cap ran again on the plain
  copy (all within 13 s): 7 publish one metadata in all three modes (3 of them
  refused by the work bound in every mode), and in the other 7 the reference is
  refused again (Unshared in 7, ExactBoundOwners in 3). The 38 follow-up records
  cover 37 distinct programs because `f33_04210` occurs in both input lists.
  Both sharing modes complete on 26 of these programs and publish the same
  diagnostics, classifications and captures, including the complete requirement
  fingerprints of nested declarations. As on 2026-11-29, a pair refused by the work bound is excluded:
  no completed classification or capture differs. Footprint, production's
  share, replaced no exact entry in any program. ExactBoundOwners replaced 127
  entries in 12 archived programs, every one of them malformed (13 to 137
  front-end diagnostics) and every one publishing Unshared's metadata. In two
  of them a key was replaced more than once in one parse: `g22_04637` (13 keys,
  two to four times each; 3,506, 5,169 and 6,722 settlement frames in
  Footprint, ExactBoundOwners and Unshared) and `f33_05180` (one key twice;
  193, 251 and 316 frames). An independent replay of the 37 sources returned
  results for all 111 parses, including static work refusals, with the landing
  enabled and no timing cutoff. It counted each
  successful replacement by cache instance and the same `SettlementShare.Key`
  equality the exact-entry dictionary uses. This supplies the missing counts
  for the timed-out modes and verifies the repeated keys independently of their
  printable labels. Of the 13 repeated keys in `g22_04637`, eleven were
  replaced twice and two four times.
- *The limit's mutations*. Each mutant changes how
  `PendingResolution.Frame.NoteMembership` limits the footprint, matched
  exactly once. Each ran the family class (209 tests), the three lower-level
  classes (105) and the wider set of every test whose full name contains
  `Exposure` or `Settlement` with `FrontEndCaptureOwnerDepthInvariantTests`
  (1,136), all of which pass on the plain copy.

| Mutation | Family class fails | Lower-level classes fail | Wider set fails |
| --- | --- | --- | --- |
| The limit counts the owners bound instead of the memberships read: every membership is recorded, and a settlement with more than 16 bound owners keeps no footprint (`Complete`) | 3: the bound-owner test at its twin, whose `U` reads none of the enclosing owners' parameters and must take no exact-key hit; the mixed-footprint test (`absent-7`: no exact-key hit at 10 present and 7 missing memberships); the shared-settlement test (no exact-key hit from `Z`'s read at 16 owners) | 2: `AnOverCapFootprint_FallsBackToExactKeys` (6,092 frames past the limit against 4,874 under it), `FootprintWork_StaysProportionalToTheFrames` (refused with `StaticStructureLimitExceeded`) | 15: the shared-settlement test and 14 frame, footprint-work and retained-weight bounds |
| The limit counts present memberships alone | 2: the mixed-footprint test (`absent-7`, as above) and the shared-settlement test, whose reused settlement binds no owner | 0 | 1: the shared-settlement test alone |
| The limit counts each kind separately (16 present and 16 missing memberships are still a footprint) | 1: the mixed-footprint test (`absent-7`, as above) | 0 | 0 |

**Which cases distinguish what.**

| Regression | Distinguished by |
| --- | --- |
| The landing removed | 48 re-entry cases (2026-12-06, with the mixed-footprint series; 45 with the bound-owner series, 41 before it): admission (the frontend invariant or the metadata comparison), the 12 row readers' runs, all four series tests and the host-built control. Lean Q-59 saw the 45 clean ones that change in Footprint (2026-12-06; 38 on 2026-12-03); the shared-settlement cases at 15 and 16 owners change in ExactBoundOwners only, so only the C# mode comparison sees them |
| An absence record past its limit truncated instead of unavailable | the absence-series counter assertions in Footprint distinguish the observed truncation build. The 17-owner re-entry case also changes its published classification when the landing is removed as well |
| An unavailable record answering another site | the shared-settlement series at 16 and 17 owners: admission (both sharing modes) and the series test's refusal count. At the lower level, `AnUnavailableAbsenceRecord_AnswersItsOwnSiteOnly_AndIsNeverReadAsEmpty` and the check-site test |
| A reused result's unavailable record absorbed as its empty one | the series test's overflow assertion alone: no published change in the family, and no other failure among 1,133 exposure and settlement tests |
| A footprint past its limit truncated instead of exact | the shared-settlement test's exact-key hit assertion, the bound-owner test's (no absence record involved), `AnOverCapFootprint_FallsBackToExactKeys` and three `ExposureSettlementFrameChargeTests`; no published change in the family |
| The footprint's limit moved by one membership, either way | the bound-owner test at the first count past the moved limit (17 memberships with no exact-key hit, or 16 with two), the shared-settlement test and `AnOverCapFootprint_FallsBackToExactKeys`. The shape test ties the series' owner counts to `MaxFootprint` |
| The limit counting owners bound instead of memberships read | the bound-owner test's twin, which binds the same owners with `U` reading none of their parameters and must have no exact-key hit. Run as a mutation on 2026-12-06: the mixed-footprint and shared-settlement tests and two lower-level tests catch it too |
| The limit counting present memberships alone | the mixed-footprint test (no exact-key hit at 10 present and 7 missing memberships) and the shared-settlement test, whose reused settlement binds no owner. The bound-owner series reads present memberships only and passes |
| The limit counting each kind of membership separately | the mixed-footprint test alone: neither kind passes the limit by itself there |
| The inside re-entry no longer crosses the limit | the absence-series test compares the inside reader alone at the limit and one past it, then removes that read at the same owner count. The shape test ties the generated owner counts to `MaxFootprint` |
| Lost landing on the outer-binding controls | all 50 retain their published classification (2026-12-06; 47 with the bound-owner series, 43 before it) |

The earlier hand-written comparisons stay in
`artifacts/validation/consulted-level-landing-2026-12-02/` (ignored). The
2026-12-02 inputs, tools, observations, TRX results and Lean outputs are in
`artifacts/validation/consulted-level-reentry-family-2026-12-02/` (ignored), and
the extension's are in `artifacts/validation/consulted-level-reentry-extension-2026-12-03/`
(ignored). The 2026-12-04 tools, inputs, probe outputs, mutant summaries and
validation logs are in `artifacts/validation/consulted-level-mechanisms-2026-12-04/`
(ignored), and the bound-owner series' (the two exploration rounds, the
production and landing-removed probes with their event logs summarized, the
host-built probe, the seven mutant runs and the validation logs) in
`artifacts/validation/consulted-level-bound-owners-2026-12-04/` (ignored). The
mixed-footprint round's (the exploration rounds, the probes of both builds,
the Lean check files and their outputs, the agreement census, the mutant test
summaries and the validation logs) are in
`artifacts/validation/q59-mixed-2026-12-06/` (ignored).

**The owner decisions of 2026-12-05.** The owner approved keeping both
policies this family exercises. The two decisions are recorded separately, each
beside the rule it concerns, and they describe current behavior: no program,
classification, test or Lean artifact changed.

- *Recovery coverage* (`language-rules/ownership-and-lookup.md`, MALFORMED
  SOURCE STAYS OUTSIDE THE JUDGMENT). C# checks malformed-source recovery
  trees, their diagnostics and their refusal at source evaluation: here the two
  recovery cases, whose classification the family also pins in C#. Lean's Q-59
  judgment independently derives the exposure classification of valid
  elaborated programs: here the 92 clean cases. A future extension to recovery
  trees should identify the specific editor or diagnostic behavior that needs
  an independent check.
- *Cache reuse* (`language-rules/evaluator-and-hosting.md`, THE LANDING IS
  KEPT). C# retains THE CONSULTED LEVEL IS A LANDING: a lookup that relies on
  the reader's chain reaching a scope records that scope, so a cached answer
  from inside it cannot give an outside reader a capture with no reachable
  owner. The decision is reopened if a concrete input demonstrates a useful
  reuse opportunity for a narrower rule and comparisons against unshared
  resolution establish equivalent classifications on the existing domains. Any
  implementation or research proposal for such a rule stays separate.

Both decisions cite the maintained family (`ConsultedLevelReentryFamily`, built
by `SemanticGrammar.BuildConsultedLevelReentry`, checked by
`ConsultedLevelReentryFamilyTests` and the generated
`lean/CoreTests/ConsultedLevelReentryFamily.lean`), the source report of the
mechanisms round ("Test namespace re-entry with missing names, reused absence
records and bound-owner overflow": shared Agents task
`434faa511e8e4a6d8b2dbf958fb10c49`, execution
`9f1efa67d8d44e15b4d1db3338588744`, committed as `0fe40fa0`) and the dated
comparisons above. Each count keeps the date, domain and provenance it was
recorded with:

| Recorded | Domain | Without the landing | Provenance |
| --- | --- | --- | --- |
| 2026-12-02 | the 54-case family, exports of `e4731b63` | 27 re-entry cases change, no control; Lean's Q-59 comparison reports the same 27 | scratch builds, not in the suite (Without the landing) |
| 2026-12-03 | the 80-case family, copies over `d6de3b3d` | 39 re-entry cases change, no control; the Q-59 comparison reports the 38 clean ones | scratch builds, not in the suite (The extension without the landing) |
| 2026-12-04 | the 86-case family, copies over `45d8e5ac`: 258 (case, mode) records | 41 cases change (39 in Footprint, 41 in ExactBoundOwners), every one a re-entry case | the source report: the implementer's scratch mutant runs, and its reviewer's independent comparison of all 258 archived records, not a rerun of the mutant (The mechanisms without their rules) |
| later on 2026-12-04 | the 94-case family, copies over `6b494372`: 282 blocks per build | 45 re-entry cases change, in 88 (case, sharing mode) blocks; all 47 outer-binding controls keep their classification | the bound-owner round (shared task `f37ad4c0fb3d4281812010f5812e86b3`, execution `2f99de173f3a4dbeae3cd1d32790c03d`, committed as `e12c01bb`): the implementer's instrumented probes, both traces parsed again by its reviewer (The bound-owner series without the landing) |
| 2026-12-06 | the 100-case family, copies over `01faea9e`: 300 blocks per build | 48 re-entry cases change, in 94 (case, sharing mode) blocks; all 50 outer-binding controls keep their classification; the Q-59 comparison of the regenerated module reports the 45 clean ones that change in Footprint | the mixed-footprint round (Agents task `9d14a6d6ecbf446a8119b5fb070027bb`): the implementer's instrumented probes and Lean check files (The mixed-footprint series without the landing) |

At that point C# checked all 94 cases, and Lean independently checked the 92
valid elaborated programs among them (Generated, admitted and checked). The
family's generator, tests and Lean module are unchanged from `e12c01bb` to
`2f4ec505`, the `main` these decisions were recorded over. Since 2026-12-06 the
family has 100 cases: C# checks all of them and Lean the 98 clean ones.

**The owner decision of 2026-12-06.** The owner approved Option 1: the
exact-key share keeps ONE settlement per key, and an entry that does not hold
from a new settlement's site gives way to it
(`language-rules/evaluator-and-hosting.md`, ONE SETTLEMENT PER EXACT KEY). The
rule, its explanation (THE ABSENCE RECORD) and its unit test
(`SettlementsFromIncompatibleSites_AreKeptApart_AndAnExactEntryGivesWay`)
already stated the policy, so no rule, program or classification changed. The
landing and the recovery domain stay as decided on 2026-12-05. The evidence is
production's: with the landing every family case, the mixed-footprint series
and its twins included, publishes the Unshared diagnostics and metadata in both
sharing modes, and the instrumented copy replaced no exact entry in any of the
family's 300 blocks. Over the differential corpora and the 24,000 archived
fuzz programs (Census of the single-entry policy, above) no completed
classification or capture differs between the modes, and Footprint replaced no
exact entry. ExactBoundOwners replaced entries only in malformed archived
programs, which publish Unshared's metadata, and replaced one key more than once
only in two of them. Such programs are refused at source evaluation and stay
outside the judgment (the recovery decision above), so they are not the
supported input the reopening condition asks for, and no benefit of keeping
several settlements was measured. The one replacement the family has shown is
the landing-removed comparison's (Why ExactBoundOwners alone changes at 15 and
16 owners, above), scratch evidence of the lost landing and not production
behavior. The question is reopened only if a supported input under these rules
shows one key replaced repeatedly and a measurable benefit from keeping several
applicable settlements per key.

**Cost.** On 2026-12-02 the module was 132,712 bytes with 55 guards. `lake build
CoreTests.ConsultedLevelReentryFamily` took 13 s, and rebuilding
`MayCaptureCallsCorpus` and `ExposureJudgmentCorpus` with the new list took 41 s
and 26 s. On 2026-12-03 it was 216,090 bytes with 79 guards: one derivation guard
per clean case and the count guard. The same three builds took 11 s, 34 s and
27 s. The C# class (165 tests) ran in about 3 s. On 2026-12-04 it is 268,806
bytes with 85 guards. Other Lean changes since the last local build made
`lake build CoreTests KatLangArityLaws` a parallel rebuild of 246 modules (34
minutes), in which the three modules took 28 s, 51 s and 70 s. The C# class
(178 tests) runs in about 4 s. With the bound-owner series, later that day, the
module is 388,739 bytes with 93 guards: the eight new trees, 15 to 18 owners
deep, are 120 KB of it. After an unrelated Lean commit the same command rebuilt
93 modules in 26 minutes, in which the three took 41 s, 99 s and 131 s; the
last now evaluates `controlled` on all six lists. The C# class (196 tests) runs
in about 6 s. With the mixed-footprint series, on 2026-12-06, the module is
452,439 bytes with 99 guards: the six new trees, 10 owners deep with 6 to 8 more
at the root, are about 63 KB of it. Elaborating a copy of the whole module with
the Q-59 comparison of its 98 trees (`lake env lean`, the scratch check files
above) takes about 35 s. The C# class (209 tests) runs in about 8 to 13 s.

**Not covered.** A level a module load supplies, and the evaluator's view of a
host-built tree. The recovery tree is C# only (above). No tree puts a name in
an absence record through the exposure run, ordinary or host-built, so only the
unit tests reach absent names (above). Every settlement key in the
shared-settlement series binds no owner, so its reused settlement's memberships
are all missing ones, and its absence record and footprint cross their limits
together. The bound-owner series crosses the footprint's limit with present
memberships alone, under one set of bound owners per level, and the
mixed-footprint series only with both kinds together, its absence records far
from their limit. A settlement past that limit that is asked under different
bound owners and refused stays with the footprint tests above. No family case
replaces an exact entry while the landing is in place; the replacement the
landing-removed comparison shows stays scratch evidence (above). The landing-removed
trees are compared in Lean by scratch check files only (2026-12-02, 2026-12-03
and 2026-12-06), never by the suite. The recovery domain, the landing and one
settlement per exact key are kept by the owner decisions of 2026-12-05 and
2026-12-06 (above), each with the condition for revisiting it. The family pins
today's classification only.

## Module programs (MODULE-DIFF-1 pilot)

The pilot uses sixteen named programs drawn from `ModuleIdentityTests`,
`ModuleHygieneTests`, the Q-60 witnesses of `ModuleCapabilityTransparencyTests`
and the enclosing-inference witness of `FixedVerdictTests`.
The fixtures in `ModuleDifferentialCorpus` specify the
expected values, emitted counts, error payloads, diagnostic positions and requested
URLs. `ModuleRouteAgreement.Modules` serves ten fixed files in memory and raises a
local error for a missing URL. Each parse and engine run gets a fresh downloader.

| Fixtures | Hand-written expectation |
| --- | --- |
| `same_url`, `nested_first`, `distinct_url` | A direct holder and a nested import of the same canonical URL read one cached tick. Both declaration orders yield `(1, 1, 2)`, including a fresh explicit call. Giving the direct holder identical bytes under a distinct URL yields `(1, 2, 3)`. |
| `module_shadow`, `inline_shadow` | A module reads the prelude's `sum` and returns 3. The same body written inline reads the caller's `sum` and returns 999. |
| `one_provider`, `two_providers`, `written_ambiguity` | A receiver-decided fallback returns 10 with one provider. Two providers give a runtime `ambiguousOpen` naming `F`. Writing the ambiguous name directly gives a C# front-end diagnostic at the name. |
| `missing_module`, `selected_branch` | A missing file gives a positioned `LoadFetchFailed` after one request. A deferred branch fetches nothing during parsing, fetches once when selected, and returns 1. |
| `holder_and_definition`, `definition_shares_module` | Q-60's program: `Catalog = load(u)` is the module holder and `Quote(x) = load(u)` holds the same module as one nested block. `Catalog.Currency` reads the module's member, `Quote.Currency` misses structurally and calls the program's `Currency`, and `Quote(3)` returns the module's output: `('EUR', 'fallback', 10)`. When the module's output row computes with its own ticked member, the holder's member read, two calls of `Quote` and a fresh explicit member call give `(1, 100, 100, 2)`: one declaration, under either spelling of its address. |
| `explicit_member_argument`, `no_implicit_argument`, `holder_needs_argument` | The module's output row needs an input that the module does not define (`public Price(n) = n * 10` and the row `Price(x)`). `Catalog.Price(3)`, `Catalog(3)` and `Quote(3)` over `Quote(x) = Catalog.Price(x)` give 30 each. `Quote(3)` over `Quote(x) = load(u)` is `unresolvedImplicitParams` naming the module's own `x`, although the definition binds a parameter of that name: loading passes no argument. A bare read of the holder is `arity` (1, 0). The two failures are the block arm and the property arm of the one zero-argument value-demand law (Lean `zeroArgumentDemandError?`). |
| `enclosing_inference` | MOD-10's witness as a completed program, loaded at the root. `Y` opens the module `public k = 5` and declares `X = k`, so `Y.X` is 5 and not the program's `P.k`. `Y.X.foo` then falls back to `foo`, `Outer` infers `foo` and the closed `G` reads it. `Outer(Seven)` over `Seven(*xs) = 7` reaches `Seven` once through `G()` and once through the fallback, which gives 14. |

**Compared with Lean.** Thirteen admitted programs have a FORMAL-06 `obs` guard over the
encoded tree and the fixture's expected observation. The three runtime failures (the
ambiguity and the two missing inputs) also have a Q-67 `errorObs` guard. Both sides check
plain and counted evaluation. C# checks
the public asynchronous engine against the same values, counts and error details.
The dependent E-21 artifact checks the plan-retention gate on those thirteen trees.

**C# only.** Each fixture runs with the in-memory files supplied in both orders.
Each order must meet the same per-URL request counts and pinned outcome. The
encoded trees must also match for a given source. Parser and public-engine
diagnostics are checked by code and span. The deferred branch runs on the public
engine and on both asynchronous evaluator routes. A refused parse or a tree
admitted with a deferred region has no Lean evaluator guard. The encoder itself
refuses the deferred tree as evaluator evidence, and the harness requires exactly
that refusal. Any other encoder refusal fails the test.

**Loader facts only C# observes.** The downloader records one request for the canonical
URL even when a site spells it `https://MODS.test:443/./stamp.kat#alias`. C# decides
which definition becomes the module holder, places the same declaration inside `Quote`,
and infers the input of the separately elaborated module. The Lean guards start from
that tree, with its module and member identities and its parameter lists already encoded.
They check the member read, lexical fallback, shared tick, nested output, missing-input
errors and a parameter captured from an enclosing inferred list. The tree contains no request
history. `enclosing_inference` is agreement on a completed program. It says nothing about when
a loading clause fetches or reports, which `FixedVerdictTests` checks in C# alone.

Lean consumes the tree the C# front end elaborated. The pilot covers numeric, string and
sequence results, the provider error and the two missing-input errors above. It measures
neither downloader
request order nor cache-entry counts, structural keys, host events, scheduling,
cancellation, resource limits, or editor behavior.

## Demand, effects and model boundaries

ModelCProductionTests, ArgumentDemandOrderTests, ModelCPropagationTests and
NeedCellTests already independently assert unused/required computations,
spread formation, cardinality precedence, first demand order, single flight,
sticky failures, projections and cache separation. FailureTerminalityWitnessTests
adds exact six-route logs for root rows, map/filter/reduce and repeat/while,
no partial successful value, and two independently failing demanded cells.

Lean CoreTests/ModelC already observes suspended/completed cells, unchanged
work on repeated successful/failed demands, shared clause attempts, slice
transport, callable projection and the separate property cache. These are
bounded one-sided heap witnesses, not shared universal operational traces.
Host operations remain C#-only. R3 (October 2026) adds kernel theorems for the
Lean BINDER's boundary event schedule (`KatLangArityLaws/BinderTrace.lean`,
`FamilyDispatch.lean`, `BinderCorrespondence.lean`): they are binder-level laws over the Lean model, not a
shared universal operational trace of the evaluator, and say nothing about C#.

When Q-67 landed (`091ddca4`, 2026-10-15), no case was newly excluded: the
explorer's eleven exclusions remained its parse/front-end cases and its
nineteen internal-node cases stayed same-AST comparable (the internal-node
cases were later removed by Q-53 in `9cb1eb2f`, 2026-12-17), while the
canonical specification's twenty-two numeric/native exclusions kept their
handwritten intent expectations and exact-ID ratchets. The explorer's
collection invariants already used independent structural expectations. For
current partitions and exclusions, see
[Current comparison coverage](#current-comparison-coverage).

Both generator prompts retain their generated canonical-example block (161
examples of the then 448-case specification when Q-67 landed in `091ddca4`,
2026-10-15; the block header records the current count and is verified by
`LanguageSpecArtifactsGeneratorPromptTests`). Twenty
selected handwritten result claims (ten per prompt) now use the existing TutorialCorpus grammar
and TutorialResultSweepTests assertion, with exact first-row inventories.
This includes the corrected `Many` counts and the decimal Order claim.

The prompts' other examples are indented rows annotated with `# result`
comments, a convention the tutorial grammar does not read (independent review,
2026-10-15: before it, the text prompt's dozens of concrete annotated rows, such
as `Values[1]  # 20`, could be edited with no test failing). Every such row
outside a fence is now classified by its verbatim text in
`PromptFile_AnnotatedExampleRowsExecuteOrAreExempt`: 86 of the 104 distinct
rows execute in their example's context with the annotated display, evaluation
error or front-end rejection, and 18 carry an explicit exemption (network module
loads and rejected load forms, metavariable illustrations, definition
annotations whose claims follow in prose). An unclassified or stale row fails
the census. Claims written inside prose sentences remain outside mechanical
verification, as in the tutorial. The untracked LLM generator harness is an
experimental generation/validity tool, not a result oracle.

Final execution counts, runtime measurements, mutations and Constitution
preservation are recorded in `artifacts/validation/q67-differential-observations/`.

## Generated grammar-aware cases (SEM-2B)

The SEM-2B generator (`dotnet/fuzz/README.md` § Grammar-aware semantic testing) judges
every generated case with these same observations — SEM-2A's typed structural
value and `kl-struct-v1` identity, the root emitted count as its own facet, the
`MetamorphicErrorDetail` strict policy between profiles of one source — plus an
exact host-event log from a deterministic fixture. Its expectations are
constructed by the generator, not observed from a run. Their confidence comes
from C# profile parity (generic, optimized, asynchronous twin, public sync and
async engines, a fresh re-run) together with those independent constructed
anchors.

Since SEM-2C every valid generated case also has a per-case Lean guard in
`lean/CoreTests/SemanticGeneratedCases.lean` (`SemanticGeneratedLeanArtifactTests`).
The guarded program is the case's IDENTITY-PRELUDE member — the base source
with `trace(x) = x` and `wait(x) = x` prepended in place of the host operations
Lean does not model — encoded from its real elaborated AST. C# checks that
member against the constructed expectation, and the guard pins its FORMAL-06
neutral observation (plus the Q-67 `errorObs` payload where shared). The
case's transformation members (`alpha-rename` always, `declaration-reorder`
when the root has two or more declarations) are guarded the same way with the
identity prelude; C# also checks the SEM-2B runner's member relation
(SemanticEqual to the base, `Normalized` errors: equal neutral text), and each
member guard pins the BASE member's neutral text. The guards do NOT observe the
host-operation programs in Lean (their relation to the identity-prelude members
is C# evidence), host events, async suspension or cancellation, or optimizer
paths.

The named tick block (`sys/tick/…`, 23 cases since 2026-11-21) observes
evaluation order through `tick()` rather than host events. The counter is
language state Lean models, and its values are part of the result. These
guards therefore check, on Lean, the order inside `map`, `filter` and
`reduce` callbacks, `repeat` and `while` rows, and selectors. They also check
member reads through transparent references and forwarding carriers, and the
per-activation lifetime of two nested parameterized owners' local properties.
The block's three fault shapes trace their ticks: which ticks ran before the
fault is C# host-event evidence, and Lean checks the error kind. Each shape's
named rejected reading (`dotnet/fuzz/README.md` § Families and interactions) is a C#
control of the anchor's sensitivity. It is not a Lean mutation test.
