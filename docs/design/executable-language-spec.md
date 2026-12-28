# The Executable Language Specification

This document is the maintainer guide for KatLang's canonical executable
specification. Contributors author shared source programs and expectations in
`conformance/features/`. The existing consumers are the Lean model, the C# implementation, `tutorial.md`,
and the katlang-generator prompt files. It complements (and does not replace)
the semantic explorer described in
[sequence-boundary-audit-2026-07.md](sequence-boundary-audit-2026-07.md).

## 0. The rules in brief

The rules `AGENTS.md` § Executable language specification summarizes, in full. The sections below are the maintainer detail.

- [The shared feature files](../../conformance/README.md) are the canonical executable specification: named cases with stable IDs and HAND-WRITTEN canonical expectations. Never regenerate its expectations from observed behavior — a failing `LanguageSpec*` test means either fix the implementation or edit the canonical case in a reviewed diff.
- Same-program fidelity: the Lean program of every Lean-comparable case in BOTH differential corpora (`LanguageSpecCorpus` and `SemanticExplorerCorpus`) is DERIVED from the source's real elaborated AST through `dotnet/tests/KatLang.Tests/LeanAstEncoder.cs` — never authored by hand and never rebuilt by test-side parser-rule templates. C#-only cases carry an explicit non-blank `LeanExclusionReason`, a hand-authored LanguageSpec Lean program requires the exceptional `LeanProgramOverride` + `LeanOverrideReason` (currently unused), and per-corpus exact-ID exclusions plus `FidelityRatchet_*` tests pin the derived-case partitions. The host-built AST corpus `HostParentDifferentialCorpus` (HOST-DIFF-1, pre-wired `ScopeCtx` parents, `lean/CoreTests/HostParentDifferential.lean`) encodes the SAME constructed graph C# evaluates, one host-scope token per original `ScopeCtx` object. All current host-parent cases compare C# and Lean, including HP-25a…h. In each of those eight cases, both engines must admit the late execution and agree on its value and cache publications. The generated module reports the measured case totals. Three coverage metrics have lower bounds in `HostParentDifferentialTests` (§ 4). ZERO-ARGUMENT CACHE PUBLICATIONS (KL-06) are compared across C# and Lean for every host-parent case, including HP-25a…h, and on a pilot in each source corpus — four cases, one per class, plus the reviewed additions in the language specification (`CachePublicationPilotTests`): no observation, a completed run with an empty cache and a completed run with entries are three different states, and a `SpecCase.ExpectedCachePublications` is hand-written like every canonical expectation (`docs/design/differential-observations.md` § Cache publications). A PUBLICATION is the first establishment of a zero-argument property's reusable value in its owning invocation (F01, owner decision 2026-11-21): a planned loop round keeps a step property in its frame slot and reports that store (`LoopRunFrame.EstablishTempSlot`, `IPlannedLoopPublicationObserver`), so it counts like a cache store on every route and in Lean (`PlannedLoopPublicationTests`, hand-maintained `lean/CoreTests/PlannedLoopPublications.lean`; the generated temp family `PlannedLoopTempFamilyTests` / `lean/CoreTests/PlannedLoopTempFamily.lean` checks planned, fallback, exported and undemanded temps against constructed expectations, `docs/design/differential-observations.md` § Planned-loop temp family). The third generated corpus, `lean/CoreTests/SemanticGeneratedCases.lean` (SEM-2C, `SemanticGeneratedLeanArtifactTests`), covers every valid SEM-2B generated case (`SemanticCorpus.All()`, kinds `ValidSuccess`/`ValidRuntimeFailure`; invalid front-end cases are excluded by kind): for each case the test builds an IDENTITY-PRELUDE member, the base source with `trace(x) = x` and `wait(x) = x` prepended in place of the host operations Lean does not model, checks that its parse is clean and its C# result is the generator's constructed expectation, and encodes its real elaborated AST; the member is built only in that test (never a `SemanticCase.Members` entry). The case's `alpha-rename` and `declaration-reorder` members get the same prelude and guard, checked in C# against the SEM-2B runner's member relation (SemanticEqual to the base, `Normalized` errors), each guard pinning the base member's neutral text; the host-operation programs, host events, async and optimizer paths stay C# evidence. The encoder is FAIL-LOUD: extend it deliberately (with reviewed goldens in `LeanAstEncoderTests`) rather than approximating, and expected strings in encoder tests are manually reviewed constants. See § 5.
- GENERATED from it (do not edit by hand): `lean/LanguageSpecCases.lean` and the `=== BEGIN GENERATED: katlang-spec-examples ===` block in both generator files; regenerate all three together ([testing-and-validation.md](../testing-and-validation.md) § Regenerating generated artifacts). `lean/SemanticExplorerCases.lean` is the second GENERATED Lean/C# differential corpus (from `SemanticExplorerCorpus`; see `docs/design/sequence-boundary-audit-2026-07.md`): a failing `#guard` there is a Lean/C# divergence — or a Lean-internal plain/counted mismatch — on that case; after an intentional semantics change regenerate it the same way.
- Tutorial examples marked `<!-- spec:case-id -->` are verified against the corpus (source and expected output) by `TutorialSpecTests`; when changing a linked example, update the canonical case and the tutorial together.
- EVERY tutorial fence followed by a `**Result(s):**` claim is executable documentation: `TutorialResultSweepTests` runs it through `KatLangEngine.Run` and display-matches the claim — no marker needed, so an ordinary new example enters the sweep automatically. A genuinely non-standalone example (e.g. one needing a network downloader) carries `<!-- spec:skip nonblank reason -->` before the fence; the skip inventory is exact-pinned, and result-bearing coverage is monotonic (pinned minimum baseline — removing an existing claim requires a reviewed ratchet reduction, while additions need no pin edit). The shared grammar lives in `TutorialCorpus` and fails loudly on malformed/detached claims, so a result claim can never silently drop out of verification. Every tutorial example is a complete program followed by its `[Open in Playground](https://katlang.org/#1/…)` line, the code link of its exact source (`TutorialPlaygroundLinkTests`); after changing an example, regenerate the links (`KATLANG_REGENERATE_TUTORIAL_PLAYGROUND_LINKS`, [testing-and-validation.md](../testing-and-validation.md) § Regenerating generated artifacts).
- Output-only verification is not a semantic pin (SYN-12): a tutorial example can print the documented number for the wrong reason (an indented `Inner = v + 1` beneath `Outer(v) = Inner` is a ROOT property whose `v` is forwarded through the closed list, not a nested property reading the parameter of its owner). The high-risk explanations — lexical ownership, visibility/export, property-first dot-call resolution, clause-family arity, sequence-value pattern kinds, the call/value boundary, Grace order — are therefore ALSO pinned by `dotnet/tests/KatLang.Tests/LanguageSpec/TutorialSemanticContractTests.cs` through the elaborated AST (`Property.Exposure`, `Params`), the semantic model (`FindResolutionAt` declaration spans), and structured `DiagnosticCode`/`KatLangErrorCode` values; extend it, and the corpus, when such an explanation changes.
- When language behavior intentionally changes, update the affected canonical cases in the same task as the Lean/C#/tutorial/generator changes.
- Maintainer guide: the sections below (partitions, counts, how to add cases, worked example).

## 1. Where the canonical cases live

The [conformance manifest](../../conformance/cases.json) lists the authored JSON files in reader order. The .NET adapter loads each case as a `SpecCase`, then derives its Lean program where applicable. Each case carries a stable kebab-case
`Id`, a `Category`, the KatLang `Source`, an expected `Outcome`
(Evaluates / EvalError / ParseError), and **hand-written canonical
expectations**: emitted count, optional display checks on the completed result, raw value shape in the
neutral `S[...]` encoding, stable error category, optional probes
(equality / `count` / `.count` / indexing observations), an optional Lean AST
construction, and a reader-facing explanation.

The governance rule that makes this corpus canonical: **expectations are
never regenerated from observed behavior.** If a test in this system fails,
either the implementation drifted (fix the implementation) or the language
intentionally changed (edit the canonical case in a reviewed diff, then
regenerate the derived artifacts).

The [exposure-shape cases](../../conformance/features/exposure-shapes.json) cover the container, member route, capture position and access site. The feature file holds each program and its reviewed expectation. `PortableConformanceTests` checks that every matrix cell is represented. Both evaluators enforce the exposure classification, and since Q-59 the classification each Lean-guarded case's encoded tree carries is compared with Lean's exposure judgment (`exposureAgrees` over `languageSpecPrograms`, `lean/KatLangArityLaws/ExposureJudgmentCorpus.lean`). Since the owner decision of 2026-12-09 (Option B), a case whose read through a statically known receiver can never pass where it is written is a parse-level `ParseError` with `LocalOnlyProperty`, refused before the program runs; [never-passing-reads.json](../../conformance/features/never-passing-reads.json) holds the rule's witnesses and controls, Lean judges the same reads with `neverPassingReads` (`lean/CoreTests/NeverPassingReads.lean`), and `ExposureJudgmentCorpus.lean` requires that no Lean-guarded case holds one (`neverPassingRefusals`).

THE DEFERRED-BRANCH ROUTE of that matrix is C#-ONLY and is NOT part of this
corpus: a clause that loads its module on demand needs a downloader and
`KatLangEngine.RunAsync`, and Lean has no deferred-region model. Its cells
(`ExposureShapeSpecFamily.DeferredCells`: the four containers, both capture
positions, the container declared at the site or in the loaded module, and
the same access sites and row orders) are generated in the .NET test project, carry
hand-written expectations too, and are run by
`ExposureShapeDeferredRouteTests` with a counting in-memory downloader — a
selected materialization, its eager twin and a never-selected zero-download
control per cell, with their own coverage checks.

Contrast with `SemanticExplorerCorpus` (same test project): the explorer is a
generated cross-product corpus whose Lean artifact pins *observed* C#
behavior for bounded differential validation. The explorer answers "do Lean
and C# agree everywhere in this bounded space?"; the language spec answers
"do Lean, C#, the tutorial, and the generator all match what we *decided* the
language does?". Both corpora are kept disjoint (enforced by
`Schema_IdsDoNotCollideWithExplorerCorpus`), and their counts are never
summed into one total.

## 2. How each layer consumes the corpus

| Layer | Consumer | Drift signal |
|---|---|---|
| Other implementations | Read every [shared feature file](../../conformance/README.md) directly | a runner reports the case ID and failed expectation |
| C# engine | `LanguageSpecRunnerTests` runs every case + probe through `Parser.Parse` / `Evaluator.RunCounted` / `KatLangEngine.Run` (via `SemanticExplorerHarness`) | test failure |
| Lean model | Generated `lean/LanguageSpecCases.lean` checks each comparable main case and each comparable standalone probe against its canonical neutral observation | `lake build LanguageSpecCases` failure |
| tutorial.md (linked) | `<!-- spec:case-id -->` markers before fences; `TutorialSpecTests` verifies source + expected output against the case | test failure |
| tutorial.md (all result claims) | `TutorialResultSweepTests` executes every fence followed by a `**Result(s):**` claim through `KatLangEngine.Run` and display-matches the claim (section 6a) | test failure |
| tutorial.md (playground links) | `TutorialPlaygroundLinkTests` requires every fence to be followed by `[Open in Playground](https://katlang.org/#1/…)`, the code link of its exact source (section 6a) | test failure |
| tutorial.md (semantic claims) | `TutorialSemanticContractTests` pins the ownership, binding, visibility, clause-arity, pattern-kind, call-boundary, and Grace-order FACTS behind the high-risk explanations through the elaborated AST, the semantic model, and structured codes (SYN-12B) — an output-only claim can print the right number for the wrong reason | test failure |
| generator prompts | marker-delimited generated block in `.github/agents/katlang-generator.agent.md` AND `docs/prompts/katlang-generator.txt`, rendered from cases flagged `IncludeInGeneratorPrompt` | staleness test failure |

The Lean/C# trust boundary: the two implementations are never executed in one
process. Both are checked against the SAME canonical neutral observation
string — C# at `dotnet test` time, Lean at `lake build` time, coordinated by
the committed generated artifact. A representable case on which they disagree
cannot pass both stages.

## 3. Partitions and counts

Every case is in exactly one of three partitions (identity enforced by
`Partition_CountsReconcile`):

- **Lean-guarded** — `LeanProgram` is set; the case is emitted into
  `lean/LanguageSpecCases.lean`.
- **parse-level** — `Outcome == ParseError`. Surface implementations check these cases. Lean has no surface parser. These cases may state their lexical/front-end reason in
  `LeanExclusionReason` (required for STR-03); they still count only as parse-level,
  never as model divergences.
- **C#-only** (the .NET/Lean report label) — a shared evaluation case outside the Lean model; requires an explicit
  `LeanExclusionReason` naming the reviewed model divergence (the
  Decimal128-vs-Lean-Int numeric family or the unmodeled Math-native
  surface; the numeric boundary itself is defined by the "Core numeric
  semantics" row in `dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md`). An integer-looking
  source is not automatically Lean-comparable: Decimal128 precision/range can
  diverge from unbounded `Int` before the result is observed.

The [Decimal128 domain cases](../../conformance/features/decimal-arithmetic.json) apply to every implementation of that tier. Compare the [OP-07](../constitution/constitution.md#law-op-07) result class, infinity sign, signed zero, exact controls and emitted count. A library's own answer on an invalid input cannot serve as the expectation. Test approximation accuracy separately. See the [Math audit](math-domain-audit-c73.md).

Surface runners execute every probe as a standalone program. Independently of the parent case's partition, the writer cleanly parses each comparable probe, passes its elaborated root through `LeanAstEncoder`, includes the row-input facts and guards its hand-written `expectedNeutral` (value and emitted count or error category). A probe outside the model carries its own nonblank `leanExclusionReason`. Examples include Decimal128 quantum and signed-zero distinctions in written declarations and unmodeled native Math members. The inline probes have a separate `specProbeIds` count. The other corpora that import named case definitions continue to use the main programs.

Counts are never maintained by hand. The generated Lean artifacts embed an id
list plus `#guard <list>.length == N` where the list is built by the emission
loop and `N` is computed independently from the corpus partition — so a
generation bug fails `lake build`, not a comment. Machine-readable partition
summaries are written to `LanguageSpecReport.json` (and the explorer's
`SemanticExplorerReport.json`) in the test output directory.

## 4. What is generated (never edit by hand)

- `lean/LanguageSpecCases.lean` — regenerate with
  `$env:KATLANG_REGENERATE_LANGUAGE_SPEC = "1"; dotnet test .\dotnet\KatLang.slnx --filter LanguageSpecArtifacts`
- `lean/SemanticExplorerCases.lean` — regenerate with
  `$env:KATLANG_REGENERATE_SEMANTIC_EXPLORER = "1"; dotnet test .\dotnet\KatLang.slnx --filter SemanticExplorerLeanArtifact`
- the `=== BEGIN GENERATED: katlang-spec-examples ... ===` block inside both
  generator prompt files — regenerated by the same `LanguageSpecArtifacts`
  filter run as the spec Lean artifact.
- KL-06 cache-publication pilots (in the three artifacts of this list that
  hold source programs: the two above and `SemanticGeneratedCases.lean`
  below): four existing cases per corpus also guard the zero-argument cache
  entries their run published — a success with entries, a success with an
  empty cache, a failure after a publication and a failure before any.
  The language specification also guards `algorithm-route-argument-count-permits-binding-reuse`
  (HP-32a), a second success with entries, and three more successes with entries:
  its controls `algorithm-route-value-use-reuses-the-binding` (HP-32f) and
  `algorithm-route-dot-form-reuses-the-binding` (HP-32g), and
  `exported-property-reads-through-callable-of-its-own-call` (Option K), which were
  failures before any publication, under the names `…-refuses-binding-reuse` and
  `exported-property-refused-through-callable-of-its-own-call`, until the owner
  decision of 2026-12-12.
  It also guards four Option S sites (2026-12-08): three more successes with
  entries (`runtime-alias-map-callback-projects-when-applied`,
  `runtime-alias-forwarded-callable-projects-when-called` and
  `loop-step-extension-runtime-alias-projects-when-the-step-runs`) and one more
  success with an empty cache (the unused inline step, now
  `loop-step-inline-algorithm-setup-projects-nothing`), and, since the owner
  decision of 2026-12-09, the running inline step
  (`loop-step-inline-algorithm-projects-when-the-step-runs`), a further success
  with entries. `cache-collecting-read-member` and `cache-collecting-member-read` each guard one publication of `H`, one of `Coll` and a total of two.
  For each SEM-2C pilot case, the cache check on its alpha-rename member
  compares only the total. Other programs in these three corpora have no cache
  observation, which leaves open whether the cache was empty.
  `LanguageSpecRunnerTests` checks C# against each hand-written
  `SpecCase.ExpectedCachePublications`. The other two corpora use a reviewed
  table that C# must match during generation. `CachePublicationPilotTests` pins the exact
  guard lines. See [current comparison coverage](differential-observations.md#current-comparison-coverage).
- `lean/CoreTests/HostParentDifferential.lean` (HOST-DIFF-1, imported by the
  canonical `CoreTests` target) — the HOST-BUILT AST differential corpus
  `HostParentDifferentialCorpus` includes both directly constructed ASTs
  and trees elaborated from source. Only a subset has pre-wired `ScopeCtx`
  parent chains (a shape no source program has). C# evaluates each graph on
  every route (plain, counted, generic, optimized, suspending async) and
  `LeanAstEncoder` encodes that same graph. Guards pin the neutral observation
  and the published zero-argument cache entries per watched or published name and in total,
  on failing cases too. A failed run's final state keeps what its successful
  owners published (KL-06, HP-16a–c). On every successful case a `structural`
  guard also pins the C# `kl-struct-v1` identity of the value against the
  test-side Lean exporter `lean/CoreTests/StructuralIdentity.lean` (KL-07
  pilot, HP-17a/b; `docs/design/differential-observations.md`). A case with a
  reviewed `tick()` count (`HostParentCase.ExpectedTickCount`) also guards the
  final `tickCounter` of Lean's counted run at that count. The guard reads it
  through `finalCounter`, which is `none` for an incomplete run, so a count of
  `0` is evidence of a completed run. Since 2026-12-09 the
  generator first requires the same count of C#'s generic, optimized and
  suspending async routes (the plain and counted routes report none;
  `HostParentDifferentialTests.RequireReviewedTicks`), so these guards compare
  the two engines, and
  `TickGuards_CSharpCountsEveryReviewedTickCount_OnTheSyncAndAsyncRoutes` pins
  the list of those cases. Since 2026-12-11 every case that names a tick
  builtin or executes `tick()` on any route must have such a count, `0`
  included: the generator refuses a case without one and names it
  (`HostParentDifferentialTests.ReviewedTicks`). The harness also requires
  those three routes to end with one count on every case, reviewed or not
  (`HostParentDifferentialHarness.RequireTickAgreement`). HP-18
  (EXPORTED-DETACHED, November 2026) holds MIS-EXPOSED trees, a property declared
  exported that reads an input of the call around it. Since the owner decision of
  2026-12-12 both evaluators answer where the read runs inside the owner's call,
  which supplies the input, and refuse it from a static owner (`unknownName` at the
  parameter's value read, where it is invoked and where it is transported;
  `localOnlyProperty`); until that decision they refused a detached owner's read
  too. Six correctly classified controls keep their values. Every host level is encoded
  with its OBJECT's host-scope token (`PropertyIdentity.host`, one per
  original `ScopeCtx` by reference, HOST-LEAN-O6). An evaluator-owned level is
  encoded with its declaration's number, which scope comparison, callable identity
  and the component tokens of the keys read. The encoder keeps context-qualified property
  provenance for cache and alias shapes. It emits exact owner positions when
  nonempty, and an explicitly empty list only where that changes access (KL-04,
  HP-05j/k; a hand-written Lean guard in `lean/CoreTests/NameOwnership.lean`
  pins the same absent-versus-empty pair without the encoder).
  The generated module's `*CaseIds.length` guards check its partition. On 2026-12-01 (`c9b40505` with the
  planned-invocation receiver and dotted receiver-head witnesses HP-24g…r), all 228 cases were comparable and 125
  had pre-wired parents. There were 344 named cache guards, 268 on the 138 successful cases and 76 on the 90 failing
  cases. Later that day the early-route witnesses HP-25 and the further receiver shapes HP-26 brought the corpus to
  254 cases, 246 comparable (125 with pre-wired parents). In the eight remaining cases, HP-25a…h, only Lean
  repeated the receiver lookup. The guards pinned each engine's own observation until the engines agreed on
  2026-12-05. The plain sites' demand-order witnesses HP-27 brought the corpus to
  258 cases, 250 comparable (125 with pre-wired parents), and the
  invoke-site witnesses HP-28 (2026-12-02) to 266 cases, 258 comparable (125 with pre-wired parents). The source
  witnesses of three alias studies, HP-29…31 (2026-12-04), brought it to 275 cases, 267 comparable (125 with pre-wired
  parents): the propertyless-alias reuse refusal and its reader-first `unknownName(y)` control (HP-29, an R-1 family),
  VALUE reads of an `.Algorithm` alias over a dot-result receiver with their inert control (HP-30, Lean 18's SRC_STATE),
  and the activation experiment's link chains and nested activated levels (HP-31). Their trees are the front end's
  own classification, so each also guards `exposureAgrees`, and `!exposureAgrees (eraseExposure …)` when it carries a
  local-only member.
  The `.Algorithm` route classification's source witnesses HP-32 (2026-12-05; ledger R-1, owner decision of 2026-12-04)
  brought it to 284 cases, 276 comparable (125 with pre-wired parents): a held `(Box.Algorithm)(5)` whose route is only
  classified before an exported reader reuses the retained cell (the argument count, the argument index, the zero-round
  loop setup, a later consumption under `Q`, a second exported reader) and the controls `v + 0`, the direct dot form and
  the owner brief's `Example(y)`, each also judged by `exposureAgrees`.
  The eleven host-built duplicate-name cases HP-33 brought the total to 295 cases, 287 comparable (131 with pre-wired parents).
  The 26 alias declaration cases HP-34 brought the total to 321 cases, 313 comparable (132 with pre-wired parents).
  Since the owner decision of 2026-12-05 on held member calls, HP-25a…h require both engines to agree on their
  late executions, which both refused until the owner decision of 2026-12-12 and answer since. The ordinary-source witnesses HP-25o…t add W, WC1, WC2 and a repeated invocation
  with its controls, each judged by `exposureAgrees`. The host-built collision control HP-29c (the owner decision of
  2026-12-04 on the reason of the unnamed alias's reuse refusal) is a conditional member whose refusal has the same
  description, name and exposure as HP-29a's former refusal. HP-29c kept the default reason until the field was
  removed on 2026-12-14. Its shared payload remains `[alias, conditional]`. All 328 cases were comparable, including 132 with
  pre-wired parents. Since 2026-12-06 every program of HP-22…28 whose tree is the front end's own classification is
  judged as well (58 more), so 82 cases guarded `exposureAgrees` and the 78 that carry a local-only member also guarded
  `!exposureAgrees (eraseExposure …)`; no case, observation or other guard changed. The cases had 554 named cache
  guards, 376 on the 187 successful cases and 178 on the 141 failing cases. The twelve HP-35 cases (2026-12-07) are
  host-built aliases `A = Box.Algorithm` whose run-decided route selects a declared `Algorithm` member, with a
  structural-miss control and two ordinary-source controls judged by `exposureAgrees`. They brought the total to 340
  cases, all comparable (132 with pre-wired parents): 84 cases guarded `exposureAgrees`, the same 78 also guarded the
  control, and the 581 named cache guards were 396 on the 196 successful cases and 185 on the 144 failing cases.
  From the owner decision of 2026-12-07 the refusals of named aliases carried the reason `namedAliasReuse` (until option
  B was implemented on 2026-12-13; the reason was then removed from both engines): the payload guards of HP-19a, c, d,
  e, p, u, x, z, HP-20a, d, f, h, HP-22b, e, g and HP-32f/g appended it; no case, count or floor changed.
  Later on 2026-12-07 the alias declaration rule's host-built written-target comparison HP-36 (20 cases) and its
  declaration fields HP-37 (17), the reference heads through a pre-wired host level HP-33l…o (4) and the copies of
  one declaration under the open walk HP-38 (8) brought the total to 389 cases (136 with pre-wired parents), and
  Option K's worksheet with its two successful controls HP-39 (2026-12-08, judged by `exposureAgrees`) brought it to 392.
  Since 2026-12-08 HP-19's and HP-20's eight correctly classified controls, HP-19g/n/r/s/t/w and HP-20c/g, are judged as
  well. The corpus records the source of every tree that is the front end's unchanged classification; that record, the
  reviewed list in `HostParentDifferentialTests` and each case's claim must name the same cases, and re-parsing each
  recorded source must give the case's tree.
  HP-40 adds 17 host-built direct member selections and seven named cache guards on its five successful controls.
  HP-41 (2026-12-08) adds three host-built readers of one body that declares `D` twice and has no output: the
  property read and the anonymous row, refused with `duplicateProperty`, and the explicit call, `missingOutput`, with
  five named cache guards on these three failing cases.
  The held member call's HP-25u/v/w, the algorithm body rule's constructed-anew twins HP-15f…j with the declaration
  structure cases HP-42 (DECON-CACHE-2's HP-15a…e are refused in both engines since that rule), the bare-first
  `.Algorithm` member route HP-35m/n and the numbers in a static alias target HP-36u/v (all 2026-12-08) bring the
  corpus to 433 cases, all comparable. The replay of the copies HP-38i…m (2026-12-09; owner decision
  on list storage, option A: each copy with a rebuilt list read alone, the algorithm body refusal, its fresh-declaration
  control and the alias field refusal) brings it to 438, all comparable, with nine named cache guards on the three
  successes and four on the two refusals. The duplicate refusal of an `open` target's member step HP-43
  (2026-12-09; owner decision, option 1) adds 26 host-built cases, all comparable, two of them under a pre-wired host
  level (HP-43q/r), with sixteen named cache guards on its six successful controls and 49 on its twenty failing cases.
  The held plan evidence join's window witness HP-25x and the crossed member miss HP-43aa (both 2026-12-09) add two
  comparable failing cases.
  The duplicate name rule (2026-12-10; owner decision, option A-1) turned fourteen controls of HP-33, HP-40 and HP-43
  into refusals, and the one declaration rule (2026-12-10; owner decision, option B-2) changed the outcome of
  seventeen cases without adding one: HP-34u, HP-37n, HP-38a, b and e, HP-42a and h are refused wherever their two
  declarations are declared; HP-14k, l and o and HP-38c and d, whose copies build an equal list again, are one
  declaration (one callable, one provider); HP-37l and m and HP-38i and j cache their member once; and HP-42g is
  one declaration under two pre-wired host parents. The pre-wired scope of a written block (2026-12-11; owner
  decision on the Codex review's finding 1) adds four host-built cases, all comparable: the copies HP-42j and k,
  whose `open` target or member is pre-wired under another host level, are refused, and HP-42l (one parent
  object) and HP-42m (one member record held by copies of two declarations) succeed with five named cache guards
  each; HP-42j, k and l have a pre-wired host level.
  Counted on 2026-12-11 over `2394af51`, all 470 cases are comparable (142 with pre-wired parents). Of these, 99 guard
  `exposureAgrees`: HP-25u…x and HP-35n joined the judged cases, and HP-22l left them when the front end began to refuse
  its source before it runs (owner decision of 2026-12-09, Option B). The 92 of the 99 that carry a local-only member
  also guard the control, and the 872 named cache guards are 475 on the 225 successful cases and 397 on the 245 failing
  cases. Each successful case also has a structural guard, with two additional negative cross-checks for HP-17a/b.
  Since the owner decision of 2026-12-12 (option B with B1 (ii), implemented 2026-12-13 over `8483ed50`), 80 of
  the failing cases answer, HP-22o reaches another refusal and HP-18g publishes `P` and `Q` before its refusal: the
  884 named cache guards are 603 on the 305 successful cases and 281 on the 165 failing cases.
  Removing the bookkeeping of detached evaluation (2026-12-13, over `96fdabb3`) changed no case, cache guard or floor.
  It retired 1,240 guards that compared the `open`-target admissions and the held plan events' admission evidence.
  Removing the internal sequence join and the empty sequence's depth (Q-53; 2026-12-17, over `7e54444b`) kept every
  id. HP-10i now reads the written groups `((), 1)` and `(()*, 1)` as two host properties, one more success guard,
  and HP-36r compares `()` with `[]`. The new control HP-36w holds `()` and `(())`, one written target with two
  spans. All 471 cases are comparable, and the 887 named cache guards are 604 on the 305 successful cases and 283 on
  the 166 failing cases.
  The three lower bounds in `HostParentDifferentialTests` are `MinimumComparableCases` (471),
  `MinimumComparableCasesWithPreWiredParents` (142) and `MinimumSuccessCacheGuards` (604).
  Each coverage-drop control subtracts one from its measured metric and requires the reduced corpus to fall
  below the floor. When a metric grows, raise the corresponding floor in the same change.
  The module's genuine Lean-only observations sit under `LEAN ONLY` comments and are not compared with C#:
  HP-30's `nextRuntimeDeclaration` counters, which count the runtime declaration identities Lean assigned in each run.
  `HostParentDifferentialTests` checks that this inventory matches the generated module.
  [HostParentRoutes.lean](../../lean/CoreTests/HostParentRoutes.lean) imports those same programs for the
  hand-written Lean checks of route selection and execution. It keeps the recorded route and VALUE state in
  HP-25a…w, the invocation ticks in HP-28a…h, the allocation order of the plain supplied calls in HP-24f and HP-27a
  and that of the plain dotted plans in HP-26k and HP-27c.
  A future reviewed model divergence would be excluded from the
  comparable partition by exact id and pinned on BOTH sides (the Lean value by
  a generated guard, the C# value by `HostParentDifferentialTests`). Regenerate with
  `$env:KATLANG_REGENERATE_HOST_PARENT_DIFFERENTIAL = "1"; dotnet test .\dotnet\KatLang.slnx --filter HostParentDifferential`
- `lean/CoreTests/SemanticGeneratedCases.lean` (SEM-2C, imported by the
  canonical `CoreTests` target) — the SEM-2B generated corpus
  (`SemanticCorpus.All()`): one guard per VALID case (`ValidSuccess` and
  `ValidRuntimeFailure`; the invalid front-end cases are excluded by kind,
  and an exact-id exclusion map with reasons is empty). Most generated
  programs call the host operations `trace(x)`/`wait(x)`, which Lean does
  not model, so `SemanticGeneratedLeanArtifactTests` builds each case's
  IDENTITY-PRELUDE member — the base source with `trace(x) = x` and
  `wait(x) = x` prepended — checks that it parses cleanly, that its C#
  result equals the generator's constructed expectation (value and emitted
  count, or error kind) and that its neutral observation is the expected
  one, and encodes its real elaborated AST with `LeanAstEncoder`. The member
  exists only in that test; SEM-2B members, descriptors and replay are
  unchanged. The case's SEM-2B transformation members (`alpha-rename`, and
  `declaration-reorder` when the root has two or more declarations) are
  guarded the same way with the identity prelude, checked in C# against the
  runner's member relation (SemanticEqual to the base, `Normalized` errors),
  each guard pinning the base member's neutral text. The host-operation
  programs, host events, async suspension and cancellation, and optimizer
  paths remain C# evidence. Partition, case and member coverage ratchets,
  case/program/byte caps sized from the measured Lean build cost, and the
  injective `case_…` name mangling (with `_alpha`/`_reorder` member
  suffixes) are pinned by the test class. Regenerate with
  `$env:KATLANG_REGENERATE_SEMANTIC_GENERATED = "1"; dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter SemanticGeneratedLeanArtifact`
- `lean/CoreTests/FrontEndDecisionCases.lean` (imported by the canonical
  `CoreTests` target) — the FRONT-END DECISION differential. The corpora
  above evaluate a tree C# already elaborated; this artifact guards the
  elaboration decisions themselves against the Lean front-end
  specification functions on the semantic explorer, LanguageSpec, all SEM-2B base and transformation sources with the
  identity prelude, and the tutorial's source fences, and on the front-end witnesses (`FrontEndWitnesses.cs`): small programs
  that each show one lifting or forwarding decision, with their own alpha-rename and declaration-reorder members, since no
  SEM-2B member holds a lifted or refused reference. The partition counts syntax failures and unresolved `load` separately.
  `FrontEndDecisionCorpus` compares the detected nodes and ownership facts with `selectOwnedDeclaration`, `elaboratesToParameter`
  and `elaborateOpenHead`, the family heads with `familyLiftingSignature?`, and `liftingSlotRole` with the entire role table and
  with the role of every written slot the pipeline's output shows (a lifted reference, one left bare where its lift was available,
  or an unliftable-family diagnostic on the reference). `shouldTreatAsImplicitParam` checks the detector's inference decisions at each candidate name, using the
  resolved providers before exposure classification when a lookup site has opens. Where exposure classification changes that
  tree, the same probes are asked over the classified tree as well (`afterExposureAt`, ledger FD-P1): each probe
  `ExposureSensitivePromotions` lists must be refused there as a local-only read, and every other one must answer as at
  detection. `forwardingSource` checks each requested
  capture against the actual synthesized argument, plus a refused forward where it names one binding. A bare-forwarding diagnostic identifies its own parameter even beside a pattern-form refusal. `conflictingOwnedNames`
  and `validOwnedDeclarations` check the collision diagnostics of the complete pipeline. CLAUSE GROUPING is compared directly
  (Q-35): on the clause-grouping witnesses (`ClauseGroupingDifferential.cs`, complete programs) and on every clause group of
  the LanguageSpec programs the parser accepts, the parser records each group's ordered pre-grouping clauses and the result
  of its own `Algorithm.ElaborateClauseGroup` call (`Parser.ParseSyntaxObservingClauseGroups`), Lean's
  `Algorithm.elaborateClauseGroup` is applied to the encoded clauses, and `groupsAs` requires C#'s result, compared whole
  through the total structural printer; a family whose first clause writes an `open` beside an open-less sibling also checks
  the modeled X-10 copy (`exposesFirstBranchOpenLeak`). In the C# mutation experiment, `groupsAs` detects both copying
  and moving the first branch's opens, including inline targets. The separate leak guard detects the copy on the named
  target in `PriceFor`. A LanguageSpec group with no Lean spelling (a META
  binder, a Grace marker in a raw body, a literal the core cannot spell) is excluded by enumerated reason, any other refusal
  fails generation, and groups that print identically share one guard. The
  correspondence ledger records the scope, counts, what the output cannot show, and the by-shape supply the owner decision
  of 2026-12-16 removed: FD-F1 (superseded) and FD-F2 (resolved). Every forwarded input is now the binding of the name its
  callee requests, as `forwardingSource` answers.
  `FrontEndDecisionLeanArtifactTests` pins the artifact, partition, each corpus's coverage baseline row (ledger FD, "Coverage
  baseline"; its FD-P1 control measures count the emitted detector/control pairs), the grouped-collector occurrences that
  are selected by name, each witness's
  reviewed decisions and its member relation, each grouping witness's reviewed groups (`ClauseGrouping_ShowsTheReviewedGroups`),
  and the LanguageSpec groups' exclusions and floors (`ClauseGrouping_CorpusExclusionsAreTheEnumeratedReasons`,
  `ClauseGrouping_CorpusCoverageCannotSilentlyShrink`).
  To add a witness, add it to `FrontEndWitnesses.All`, write its reviewed decisions in `WitnessDecisions`, regenerate, and raise
  the witnesses' baseline row; a grouping witness goes to `ClauseGroupingDifferential.Witnesses` with its reviewed groups. A
  corpus input count or guarded measure below its row fails `CoverageRatchet_GuardedDecisionsCannotSilentlyShrink`: as an ACCIDENTAL LOSS while
  the corpus's ids and sources are unchanged, to be fixed, or as a CORPUS REVISION, whose row is replaced by the observed one
  the failure prints only when the revision removes that coverage on purpose, recorded in the ledger. Regenerate with
  `$env:KATLANG_REGENERATE_FRONT_END_DECISIONS = "1"; dotnet test .\dotnet\KatLang.slnx --filter FrontEndDecisionLeanArtifact`
- `lean/KatLangArityLaws/MayCaptureCallsCorpus.lean` (built by the canonical
  `KatLangArityLaws` target; ledger E-21) — the PLAN-RETENTION GATE
  differential. For every Lean-comparable program of the six evaluation corpora
  (LanguageSpec, the semantic explorer, the SEM-2C
  generated cases, the host-built HOST-DIFF-1 corpus, the module pilot and the
  planned-loop temp family) and of the consulted-level re-entry family, an
  exposure corpus, one guard pins C#'s
  verdict of `AstStructuralPreflight.MayCaptureCalls` (J7) against Lean's
  `Expr.mayCaptureCalls`. The file imports those corpus modules and re-emits no
  program: `MayCaptureCallsLeanArtifactTests` re-encodes each tree and requires it
  to equal the definition the corpus module holds, and every program without a
  guard is excluded by a counted rule. For each list of source programs it also
  states in how many programs C# published a local-only member, the number
  `KatLangArityLaws/ExposureJudgmentCorpus.lean` requires its controls to change
  (Q-59). Regenerate AFTER any of the seven corpus
  artifacts with
  `$env:KATLANG_REGENERATE_MAY_CAPTURE_CALLS = "1"; dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter MayCaptureCallsLeanArtifact`
- `lean/CoreTests/ModuleDifferential.lean` (MODULE-DIFF-1, imported by the
  canonical `CoreTests` target) evaluates thirteen elaborated programs from the module
  identity, hygiene, open-provider, Q-60 holder and enclosing-inference fixtures. Three C#-only cases cover
  a front-end rejection, a failed fetch, and a deferred module region.
  `ModuleDifferentialTests` compares the C# and Lean observations against the
  corpus's hand-written expectations. The channel inventory is in
  `docs/design/differential-observations.md` § Module programs. Regenerate with
  `$env:KATLANG_REGENERATE_MODULE_DIFFERENTIAL = "1"; dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter ModuleDifferential`
- `lean/CoreTests/PlannedLoopTempFamily.lean` (the KL-06 F01 temp family, imported
  by the canonical `CoreTests` target) evaluates the 36 generated planned and
  fallback `repeat`/`while` steps of `PlannedLoopTempFamily`, each guarded on its
  neutral observation, per-name publications, publication total and `tick()`
  count at the expectation the generator constructs. `PlannedLoopTempFamilyTests`
  checks the same expectations on the C# routes. Regenerate with
  `$env:KATLANG_REGENERATE_PLANNED_LOOP_TEMP_FAMILY = "1"; dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter PlannedLoopTempFamilyTests.GeneratedLeanModule`
- `lean/CoreTests/ConsultedLevelReentryFamily.lean` (imported by the canonical
  `CoreTests` target) is an exposure artifact, not an evaluation artifact: it
  holds the 98 clean generated programs of `ConsultedLevelReentryFamily`,
  readers that re-enter a consulted level by name, through a transparent alias
  or through the enclosing namespace's name, eight of them inside 13 to 16
  enclosing owners and the last six inside 8 with 6 to 8 absent owners read too,
  each with an outer-binding
  control, as their unmodified front-end trees, and guards each with Lean's
  own exposure derivation at the classification the generator constructs. The
  family's 2 recovery trees are not in it: the exposure judgment concerns
  elaborated source. It runs no program. `ConsultedLevelReentryFamilyTests`
  checks the same classification on the C# side for all 100, and
  `KatLangArityLaws/ExposureJudgmentCorpus.lean` compares the trees' carried
  metadata with the derivation (Q-59). Regenerate BEFORE
  `MayCaptureCallsCorpus.lean` with
  `$env:KATLANG_REGENERATE_CONSULTED_LEVEL_REENTRY_FAMILY = "1"; dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter ConsultedLevelReentryFamilyTests.GeneratedLeanModule`

The six evaluation artifacts above embed the same observation machinery (`neutral`,
`errCategory`, `runCountedM`, `obs`, and Q-67's `sharedError`/`errorObs`),
emitted from the single C# constant `LeanObsTemplate.SharedDefinitions`. `obsOf` and
`errorObsOf` classify the outcomes of the two Lean routes before any error is read. An
incomplete route (`EvalOutcome.incomplete`, RUN-03) is neither a value nor an error, so it
satisfies no completed expectation, also when both routes are incomplete. Each artifact
guards this on hand-written outcomes (`LeanObsTemplate.AppendRunOutcomeContracts`). The
counted runner `runCountedM` admits its program through the model's admission
prefix `withAdmittedProgram` (the incoming check of the program as received,
declaration identification, then the public admission entry), the ONE
definition `runResultM` uses too, so a change to that
prefix needs no regeneration; only its root step, which keeps the emitted count,
is its own. The helpers observe a `ProgramCase`: a program with the root-row
input facts its elaborated root carries (Q-42, Lean `RootRowInputs`). A case definition stays a plain
`Expr`, which coerces to a case with no facts; a guard that runs a program whose
root carries facts names them inline, `(withRootRows case_x [[], ["x"]])`, as
`LeanAstEncoder.RunReference` prints it from `LeanAstEncoder.EncodeRootRowInputs`
(evaluator-and-hosting.md § Missing root inputs follow output-row order). When
adding an error kind, extend `errCategory` and `sharedError` there AND
`DifferentialErrors.Observe` (the C# category and payload policy that
`SemanticExplorerHarness.ErrorCategory` delegates to) together, record its
reviewed policy (a constructor-projection golden in `DifferentialErrorContracts`,
or the host-only inventory of `DifferentialObservationTests` for a C#-only
kind), then regenerate all six evaluation artifacts with their registered flags.
The front-end decision artifact calls the model's specification functions directly.
The gate differential imports the Lean gate and checks it on the existing corpus definitions.

One more evaluation module embeds the same definitions and is NOT generated:
`lean/CoreTests/PlannedLoopPublications.lean`, the KL-06 F01 table (imported by
the canonical `CoreTests` target). It is hand-maintained and has no flag, and
`PlannedLoopPublicationTests` checks its text, so no regeneration run updates
it. When `LeanObsTemplate.SharedDefinitions`, `CacheObservationDefinitions` or
the five state guards of `AppendCacheObservationContracts` change, copy them
into the module above its marker lines by hand. To add or change a case, edit
the table of `PlannedLoopPublicationTests`, then copy the text that its failing
`LeanTable_HoldsTheSameProgramsAndExpectations` prints between the module's
marker lines. Review the diff, rerun the class, and build `CoreTests`.

Q-67 adds a separate structured-error projection (`DifferentialErrors` /
`sharedError`, guarded by `errorObs`), while preserving the FORMAL-06 neutral
contract. COLL-05 uses the supplementary payload for the first invalid numeric
item. An ordinary `type` case without a payload requires its absence on both
sides. Public-engine failures are checked too, including the distinction
between root output absence, dynamic evaluation failure and front-end rejection.
See [Differential observations](differential-observations.md) for the complete
constructor policy, route matrix and model boundaries.

A regeneration run WRITES the artifact and then FAILS BY DESIGN (also when the
content did not change): it is a regeneration, not a verification, and its
result must never read as green. `scripts/validate-all.ps1` removes every
`KATLANG_REGENERATE_*` variable from its process before it builds, so it never
regenerates anything. The shared contract and the flag registry are
`dotnet/tests/KatLang.Tests/Infrastructure/ArtifactRegeneration.cs`; the same
discipline governs the public API baseline
(`dotnet/tests/KatLang.Formatting.PublicApi.Tests/PublicApiBaseline.txt`,
`KATLANG_REGENERATE_PUBLIC_API`).

After any regeneration: review the diff, clear the flag, rerun the normal
verification, then run the corresponding `lake build` target.

## 5. How to add a new case

1. Add one case to the appropriate JSON file in `conformance/features/`. Choose a stable ID and a category declared in `conformance/cases.json`. Write the expectations from
   the *language rules* (AGENTS.md, the audit doc, the tutorial) — then let
   the runner tell you if the implementation disagrees. Do not paste observed
   output without checking it against the documented rules first.
   A Lean-guarded case may also state `ExpectedCachePublications` (KL-06
   pilot): the property names with the number of zero-argument cache entries
   the run published, a name at zero being watched and unpublished. Write it
   from the cache rule (one entry per resolved binding whose outermost
   evaluation succeeded; a failed owner publishes nothing; a failed run keeps
   what was published before the failure). Leaving it out means no cache
   observation, which is not the same as an empty cache. A case beyond the
   four-class pilot is admitted by id and class in `CachePublicationPilotTests`
   (`Pilot.AdditionalCases`), whose coverage check fails until it is.
2. Decide the partition. The ordinary path needs NOTHING beyond the source:
   the corpus derives `LeanProgram` from the source's real elaborated AST
   through `LeanAstEncoder` (M11), so a same-program differential case cannot
   be authored with two unrelated program definitions. Only two explicit
   deviations exist, both schema-enforced and count-ratcheted
   (`FidelityRatchet_LeanGuardedCoverageCannotSilentlyShrink`):
   - `LeanExclusionReason` — the case runs on surface implementations (an intentional Lean model
     divergence, e.g. decimal semantics outside the Lean Int core or the
     unmodeled Math-native surface);
   - `LeanProgramOverride` + `LeanOverrideReason` — an exceptional,
     deliberately hand-authored Lean construction (not same-program-verified;
     currently unused).
   If the encoder refuses a shape, corpus construction fails naming the case:
   either extend `LeanAstEncoder` deliberately (with reviewed goldens in
   `LeanAstEncoderTests`) or exclude the case with a reviewed reason.
   Pre-wired parent scopes are encoded (HOST-DIFF-1): an algorithm with a
   host-built `Parent` is `Algorithm.withParent (some (ScopeCtx.mk …)) …`
   over its ordinary text, each level an ownerless `ScopeCtx.mk parent params
   opens props [] [] none none`; the sharing pre-pass walks parent scopes by
   object identity, and a property shared across encodings gets its shared id
   per (host scope OBJECT, property OBJECT). Evaluator-created scopes (internal
   owner/activation) and graphs the evaluator's structural preflight refuses
   (cycles, over-deep chains) stay refused with a precise reason.
   A tree whose admitted graph holds a deferred module region (the
   admission walk's `HasDeferredModuleRegion`: a load-bearing branch's
   placeholder at any depth, host-wired parent scopes included) is outside
   the modeled domain: every tree entry point refuses it as Lean evaluator
   evidence, the default `LeanEncodingDomain`, because the placeholder's body
   is provisional and Lean has no deferred regions. Only a syntax-only or
   diagnostic comparison that never reaches Lean may print it, by passing
   `LeanEncodingDomain.SyntaxOnly`; for every other tree both domains print
   the same text.
   Large host graphs use context-qualified Lean `let` terms instead of expanding
   every shared path; the graph-size estimate saturates and is computed once per
   node. Both sharing walks and printing traverse zero-weight spread
   chains iteratively, matching the evaluator's accepted structural domain.
   Exclusion IDs are pinned exactly in both corpora, and blank exclusion or
   override reasons are schema errors; a case cannot move out of derivation by
   merely toggling a boolean or incrementing a permissive count.
3. `dotnet test ./dotnet/KatLang.slnx --filter LanguageSpec` — the runner verifies the C# side.
4. Regenerate the spec artifacts (section 4), review the diff, and
   `lake build LanguageSpecCases` — the guard verifies the Lean side.
5. Optionally link it in the tutorial (section 6) or flag it for the
   generator prompts (`IncludeInGeneratorPrompt = true`, then regenerate).

## 6. How tutorial examples reference cases

Put an HTML comment marker on its own line immediately before the example's
opening fence:

```markdown
<!-- spec:take-single-survivor -->
```

`TutorialSpecTests` then enforces: the marker resolves to an existing case id
(renames fail), each id is linked at most once, the fence text equals the
canonical `Source` byte-for-byte, and the expected output matches the
canonical display through whichever convention follows the fence —
`**Result:** `value``, `**Result:** error — ...`, or a `**Results:**` fence
(blank lines inside a results fence are presentation-only grouping and are
ignored for comparison). Fences whose expectations live in trailing
`# value` comments are covered by the comment-claims lint when the
value-literal claims line up one-to-one with display rows.

Keep prose free: only the marked source and its stated outputs are pinned.
Markers are invisible in rendered Markdown.

## 6a. The tutorial result-claim sweep (M13)

Independently of markers, **every** tutorial fence whose next non-blank line
is a result claim is executable documentation. `TutorialResultSweepTests`
executes the fence source through the public runtime (`KatLangEngine.Run`,
default options and normal resource limits) and compares the canonical
display (`RunResult.ToDisplayString()`, line endings normalized to `"\n"`)
against the claim. No marker is required — writing

````markdown
```
1 + 2
```

**Result:** `3`
````

automatically enters the sweep. The recognized claim forms (shared grammar in
`TutorialCorpus`, exercised on synthetic markdown by
`TutorialCorpusParserTests`):

- `**Result:** `value`` — one display row, matched exactly (Decimal128
  quantum, signed zero, `NaN`/`Infinity` and sequence/list delimiters
  included). A longer matching backtick run may delimit a value that itself
  contains a shorter backtick run;
- `**Results:**` (or `**Result:**`) followed by a bare fenced output block —
  one display row per non-blank line (blank rows are presentation-only
  grouping);
- `**Result:** error — ...` — the source must parse cleanly and fail
  evaluation (`EvalFailure`/`NoProgramOutput`; a parse failure or a
  successful evaluation fails the sweep). A generic error label promises only
  that classification. The tutorial's detailed error labels also name a
  specific failure family, so their complete source/prose inventory is pinned
  and checked through public `KatLangErrorCode` values (never rendered-message
  substrings) by
  `DetailedErrorClaims_MatchTheirReviewedStructuredErrors`.

Every example, with or without a claim, is followed by one more line, its
playground link: `[Open in Playground](https://katlang.org/#1/<payload>)`, the
code link (`CodeLink.Encode`) of the fence's exact source, as the first
non-blank line after the claim (after the fence when there is none). The
grammar reads it as ordinary prose. `TutorialPlaygroundLinkTests` checks every
link; after changing an example, run that class once with
`KATLANG_REGENERATE_TUTORIAL_PLAYGROUND_LINKS=1`, which rewrites the links and
then fails by design.

The front-end decision corpus also reads each example's source and identifies
it by fence order. When adding, editing, removing or reordering examples changes
the generated decisions or their IDs, regenerate `FrontEndDecisionCases.lean`
with `KATLANG_REGENERATE_FRONT_END_DECISIONS=1` and include it with the tutorial edit.
An edit that leaves the tutorial with fewer fences or less guarded coverage than its row of the
front-end coverage baseline fails as a tutorial CORPUS REVISION. When the edit
removes that coverage on purpose, replace the row with the observed one the
failure prints and record the change in the correspondence ledger (FD,
"Coverage baseline"); otherwise restore the coverage.

The deliberately narrow fence contract is a column-zero, untagged, exactly
three-backtick fence; tagged, indented/list/blockquote, longer, and trailing-
space fence forms are not KatLang source fences. If any such unsupported form
is paired with a label-like Result line, parsing fails conspicuously. The label
lint is likewise fail-loud for plain `Result:`, changed emphasis/casing,
indentation, list/blockquote/heading placement, a claim not directly following
a source fence, an unterminated fence, or a Results label without an output
block. Whitespace-only separator lines count as blank. A formatting near-miss
therefore cannot silently drop a result claim out of verification. Accounting
is a pinned partition identity:
result-bearing fences = engine-verified + explicitly skipped, with the exact
skip inventory pinned in `SkipInventory_IsExactlyTheReviewedSet`.
Result-bearing coverage is additionally **monotonic**
(`CoverageRatchet_ResultBearingClaimsCannotSilentlyShrink`): new claims are
automatically accepted and tested with no pin to update, while removing an
existing claim requires deliberately lowering the pinned baseline in the same
reviewed diff.

The escape hatch for a genuinely non-standalone example is an explicit
reviewed skip on the marker line before the fence:

```markdown
<!-- spec:skip module loading needs a host-configured network downloader -->
```

The reason is mandatory and non-blank (a blank reason fails parsing), a skip
on a claim-less fence fails, and adding or removing a skip must update the
pinned inventory in the same diff. That inventory pins the complete section,
source, claim kind/display, and reason while deliberately ignoring line
numbers, so moving an unchanged example within its section is stable but
source/result/reason drift is reviewed. Use a skip only for structural reasons
(needs a downloader/host setup, intentionally illustrative); a stale result,
an inconvenient harness, or a real bug is never a skip reason. Examples with
nondeterministic output (e.g. `Math.Random`) must not carry an exact
`**Result:**` claim — describe the range in prose instead. Seeded evaluation
(`RunOptions.RandomSeed`, September 2026) does not change this: the tutorial
sweep and the canonical corpora run unseeded, the corpora carry no per-case
`RunOptions`, and no random case belongs in `LanguageSpecCorpus` or the
semantic-explorer corpus (Lean models no random execution). Seeded random
behavior is pinned by the C#-only `dotnet/tests/KatLang.Tests/Randomness/` suites
against a test-side oracle instead (`docs/design/seeded-randomness-2026-09.md`).

Blank lines inside a fenced Results block remain presentation-only grouping
and are removed before comparison, matching the pre-M13 marker convention.
Consequently that form cannot encode an empty-string row among other output
rows; no current claim needs that shape. KatLang string literals cannot span
physical lines and have no escapes (STR-03), so multiline string values are not
another ambiguity. If a
future tutorial example needs to distinguish an empty row or zero emitted rows
structurally, give it a marker-linked canonical case (raw value + emitted-count
pin) instead of relying on the display-only fenced form.

## 7. Running all validation

`pwsh .\scripts\validate-all.ps1` runs the fast tier of the C# suite (spec
runner, tutorial checks, generator-block freshness, artifact freshness,
partition identities; none of them is in the slow tier), `git diff --check`,
and all Lean targets including `LanguageSpecCases`. `-Tier Full` adds the slow
tier (AGENTS.md § Test tiers).

## 8. Verification levels (use these words)

- **Theorem-level**: general laws proved over total functions of the real
  model (`lean/KatLangArityLaws.lean`: `normalize_idempotent`,
  `orphanFree_normalize`, capture canonicity, the spread/capture round-trip,
  shallow slot combination as capture on canonical slots, the repeated-spread
  reopening laws) and over the paper algebra (`lean/CoreArityAlgebraProofs.lean`).
  These cover the normalization/binding fragment and the total helpers the
  evaluator calls only — the evaluator itself is `partial` and is NOT covered
  by theorems.
- **Bounded differential validation**: the generated `#guard` corpora
  (explorer + language spec). Say "generated guards over the representable
  partition", never "formally verified evaluator".
- **Parser-level cases** run on surface implementations. Lean has no surface parser.
- **Cases beyond the Lean model** carry an explicit Lean exclusion reason, for example decimal display. They remain part of surface conformance.

## 9. Worked example: one case through all four layers

Case `take-single-survivor` lives in [collection-builtins.json](../../conformance/features/collection-builtins.json).
source `take(((1, 2), (3, 4)), 1)`, canonical display `[(1, 2)]`, canonical
neutral `ok raw=L[S[1, 2]] n=1`, probes for `count(...)` = 1, non-equality
with `(1, 2)`, and re-spreading the result (`take(...)*` is the kept pair).

1. **C#**: `LanguageSpecRunnerTests.Case_MatchesCanonicalExpectations`
   parses and evaluates the source, asserting the neutral observation and
   display; the probes run the same way.
2. **Lean**: the generated `lean/LanguageSpecCases.lean` contains
   `def case_take_single_survivor` (the equivalent AST: a `take` call on a
   block-of-blocks) and
   `#guard obs case_take_single_survivor == "ok raw=L[S[1, 2]] n=1"`. The
   related general law — collection results are exact lists whose one-item
   boundary is never erased — is the theorem side: the
   `makeCollectionListResult` pins in CoreTests plus
   `makeCollectionListResult_exact` in `KatLangArityLaws`.
3. **Tutorial**: a tutorial fence links to a case through a marker such as
   `<!-- spec:take-single-survivor -->`; editing a linked fence or its result
   claim without updating the corpus fails `TutorialSpecTests`. (The
   learning-path tutorial introduces `take` in its collection-operations
   overview and currently links neither this case nor the composite
   `take-family-tutorial` case.)
4. **Generator**: the case is flagged `IncludeInGeneratorPrompt`, so both
   prompt files' generated block teaches
   `take(((1, 2), (3, 4)), 1)` → `[(1, 2)]` with the exact-list
   explanation, and goes stale (test failure) if the canonical case changes.

## 10. Known limitations

- Parse-level cases pin the structured `DiagnosticCode` family of the
  expected diagnostic (schema-required since the structured-code work) plus,
  sparingly, a message fragment for deliberately worded diagnostics; Lean
  still verifies nothing at parse level.
- Surface runners check probes and display expectations. Lean has no display layer.
- The generator harness (`experimental/prompts/katlang-generator-harness.ps1`)
  and its test-case JSON are untracked and outside this system; only the two
  tracked prompt files participate. Prompt examples outside the generated
  block remain hand-maintained. Twenty selected standalone result claims now
  use the existing tutorial fence/claim grammar and execution assertion through
  `PromptFile_HandwrittenResultClaimsExecute`; exact inventories prevent those
  examples from silently dropping out. Every indented example row annotated with
  a `# result` comment is classified by its verbatim text in
  `PromptFile_AnnotatedExampleRowsExecuteOrAreExempt`: it executes with its
  annotated display or error code, or carries an explicit exemption reason
  (module loads, metavariable illustrations, definition annotations); an
  unclassified or stale row fails. Claims inside prose sentences remain
  outside mechanical verification, as in the tutorial.
- Every tutorial fence with a `**Result(s):**` claim is engine-verified by
  the sweep (section 6a) or carries an explicit reviewed `spec:skip` reason;
  only claim-less fences remain outside mechanical output verification —
  examples with nondeterministic output, such as random numbers, and
  illustrations whose inline `# error:` comment describes a rejected
  program. A claim-less fence that a spec marker links to a canonical case
  (such as the tutorial's rejected same-line and clause-arity programs) is
  still verified through that case (section 6). Marker linkage stays the
  stronger pin — it additionally ties an example to canonical raw structure,
  emitted count, and structured error identity.
