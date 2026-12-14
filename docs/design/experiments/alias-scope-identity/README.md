# Alias scope identity with the activation chain held fixed

> **13 December 2026: this kit no longer compiles against `main`.** The last recorded run of the whole kit is on `53606aeb` (6 December 2026), with the files of `f77cc470`. No build includes it. It stays unrepaired, as the record of the experiment.
>
> - `ScopeIdentity.lean`, and the `CrossExposure.lean` of the [preceding experiment](../alias-chase-key/README.md) that this kit also replays, were changed in `0b3f0295` (7 December) for option D. Both compile up to `f0bf90a7` (11 December).
> - The next commit, `2d8f1734`, removed the two admission diagnostics they expect, `propertyIdentityConflict` and `ownerViewConflict`. `e03032f0` removed the view tokens (`PropertyIdentity.sharedView`) and `PropertyIdentity.callableDeclaration`, which `instrument.py` also uses. The constructor `AliasBindingCellKey.key` went on 13 December ([ledger § Retired frozen claims](../../formal-correspondence-ledger.md#retired-frozen-claims)).
> - The study in [supply-visit](supply-visit/README.md) uses none of these names. Since 2026-12-13 it uses one removed name of its own, `EvaluationBudget.ActivationWatermark` (its README).

Before option D, an admitted, hand-built Lean input could use the same binding cell for two reads of one alias declaration through different owner views. The two reads returned `(10, 10)`. Giving the views fresh property identities or distinct component tokens produced two cells and `(10, 100)`. The C# control that permutes the same declarations produces two cells. Its actual Lean encoding does too.

**Since 7 December 2026 the witness is refused.** The owner approved option D: public Lean admission now applies two declaration identity rules after identification and before evaluation (`declarationIdentityViolation?` in `lean/KatLang.lean`). An explicit shared property identity must denote one property definition. An owner declaration with distinguishably different property lists must give each view its own view token. An identical unmarked list remains admissible even when identification assigns fresh syntax numbers to its members. The unmarked permutation breaks both rules. It is refused with the property identity conflict, so it no longer runs. Fresh slot identities alone, or view tokens alone, fix one rule and leave the other broken, so those trees are refused too. Only the distinctly encoded permutation, with view tokens and fresh slot identities, still returns `(10, 100)` from two cells. The unmarked copy and the tokened copy keep their outcomes. [§ Outcomes under option D](#outcomes-under-option-d-7-december-2026)

This is a witness about the information supplied with a Lean tree. The 4 December census found no corresponding difference on its encoded host graphs or ordinary source. It compared actual C# visited-set decisions and cell lookups with a scope proxy, and measured Lean cell counts and neutral outcomes. Only the witness and host controls received the more detailed Lean key checks below.

On 6 December 2026 the kit traced both engines on all 524 inputs with a C# alias visit or store lookup. Cell-sharing partitions agreed across routes with the activation chains held fixed, including for new source that reaches cells through `open` and modules. The traces also show memo-associated differences in chase paths, six source cases with a first visit only in C#, and eleven cases with an unsuccessful value-view lookup only in Lean. [Per-decision comparison](#per-decision-comparison-6-december-2026)

The baseline was `3b739837`. The experiment and review ran on `b034fedc`. The intervening commits kept the C# key implementation, `LeanAstEncoder.cs` and `CrossExposure.lean` intact. Lean gained nominal chase and cell keys in `ad394a6f` and `e056260a`, and a pure public admission check in `29b3b919`. The final intervening commit, `b034fedc`, concerned heap-insertion proofs and their ledger. The original activation-chain investigation was shared task `de519d731c464a0e835f79ab35275ee7`, execution `9e6f1cbce22145f98e235f28637bc454`. [Preceding experiment](../alias-chase-key/README.md)

## What is compared

| Component | C# | Lean |
|---|---|---|
| Chase visit | `AliasChaseVisit.Of` takes the alias declaration, `StructuralOwnerIdentity.FromScope(step.Parent)` and the nearest activation. | `aliasChaseKey` keeps host and component marks by depth. Its remainder includes the callable declaration, the printed parent `cacheScopeShape` and the activation at every level. |
| Binding cell | `ZeroArgPropertyCacheKey.ForAliasBindingCell` takes the alias declaration, run and environment identity. A property-held alias uses `PropertyDeclaringOwner.CacheIdentityOfLevel`. A literal uses its structural scope. | `aliasBindingCellKey` keeps host and component marks, the callable declaration, the scope-owner key and the binding context. A property-held alias uses `propertyKeyOwner`, including the owner's declaration ID. A literal uses the printed scope shape. |
| Opens and properties | `ScopeChainIdentity.ChainsEqual` compares each list by reference. Two empty lists compare equal. Ownerless host levels also compare by reference. | `cacheScopeShape` preserves the parent chain, recursively shaped opens and shaped properties, including their property identities. It clears the level's binders, output, branches, activation and ID. Nested algorithm declaration IDs are cleared by `cacheAlgorithmShape`. The keys compare the resulting printed text. |
| Input provenance | A record copy can keep its declaration and replace either list. A `Property` object has one value. | Identification preserves explicit shared property IDs and otherwise assigns fresh syntax IDs to unmarked slots. The encoder keys shared owned properties by structural owner and property object, and shared host properties by property object. Host scope objects have their own tokens. When a declaration has distinct list components, or an alias literal is shared, the encoder annotates owned component views. |

These distinctions concern the existing printed shape. Component marks are separate key fields. A property-held alias can also carry its owner's view ID in the printed remainder.

## C3 and the runtime witness

The starting point is the pair in [CrossExposure.lean](../alias-chase-key/CrossExposure.lean). Two slots keep their names and exposures while the alias declarations inside them swap places. Under the supplied invocation both binding contexts are `some 3`. The unmarked Lean pair has equal binding-cell keys. The C# control builds the public graph, jointly encodes it with `LeanAstEncoder.EncodeExpr`, and checks equality of binding, environment and run identities and inequality of owner identities. Replaying that emitted expression gives two different Lean keys. These are direct key calls. Both aliases have the parameter row `p`, whose binding-cell operation returns its supplied parameter cell in both evaluators. The Lean equation is proved by `rfl`. [ScopeIdentity.lean](ScopeIdentity.lean)

To reach the store, the runtime witness uses the row `Pick(tick()).Algorithm`. An invocation of `F(k)` reads through owner views L and M. In the permutation, `L.A(1)` reads an exported slot and `M.B(1)` reads a local-only slot of the same declaration. On demand the first receiver selects `Ten`. A separately demanded second receiver selects `Hun`. The modified exposure and sharing are explicit inputs to the fixture.

| Prepared input | Reads | Result | Recorded Lean cells |
|---|---|---|---:|
| Unmarked permutation, owner `.shared 20`, slot identities `.shared 10` and `.shared 11` reused in both views | L.A, M.B | `(10, 10)` | 1 |
| Same permutation, unmarked slots get fresh property identities during identification | L.A, M.B | `(10, 100)` | 2 |
| Same permutation and shared slot IDs, distinct `.sharedView` tokens | L.A, M.B | `(10, 100)` | 2 |
| Unmarked copy, same slots in the same order | L.A, M.A | `(10, 10)` | 1 |
| Same copy with distinct view tokens | L.A, M.A | `(10, 100)` | 2 |

The table records the outcomes until 7 December 2026. `observe` reads the result and final `EvalState.aliasCells` of a public `runResultM`; another guard checks admission after identification. Separate key-level guards supply a common activation and binding context and compare both the binding-cell and chase keys. The numbers 0 and 3 in that control are fixture inputs. The witness invokes two separate chases, so its equal unmarked chase keys do not establish a cycle.

### Outcomes under option D, 7 December 2026

`ScopeIdentity.lean` now pins these outcomes. `err` means the run was refused at admission and recorded no cell.

| Prepared input | First admission diagnostic | Result | Recorded Lean cells |
|---|---|---|---:|
| Unmarked permutation, shared slot IDs | property identity 10 for two definitions | `err` | 0 |
| Permutation with fresh slot identities, no view tokens | owner declaration `shared 20` with two lists | `err` | 0 |
| Permutation with shared slot IDs and view tokens | property identity 10 for two definitions | `err` | 0 |
| Permutation with fresh slot identities and view tokens | none | `(10, 100)` | 2 |
| Unmarked copy, same slots in the same order | none | `(10, 10)` | 1 |
| Copy with view tokens | none | `(10, 100)` | 2 |

The former run of the unmarked permutation was pinned in `lean/KatLangArityLaws/IdentityCoherenceAdmission.lean`, which kept the admission check of `99b3aa48` as a frozen copy; that module was retired on 12 December 2026 ([ledger § Retired frozen claims](../../formal-correspondence-ledger.md#retired-frozen-claims)). `lean/CoreTests/DeclarationIdentityCoherence.lean` covers each rule alone, the combined tree, the order of the diagnostics and the controls. The key-level guards in § "Why the unmarked pair merges" still hold: they call the key functions directly, without admission.

The per-decision comparison below ran on `53606aeb`, before option D. Its “Unmarked Lean trees” table and the census totals describe that revision. The current trace check expects the three refused inputs to produce zero cells and no alias decisions on either route.

## Encoded C# controls

The census starts from cleanly elaborated source and constructs three host graphs. For each of six C# routes it checks the actual slot lookups, their hit/miss decisions, the complete activation chain including absent levels, and the binding, run and environment identities.

| Graph | C# result | C# cells per route | Actual Lean encoding | Lean cells, plain / counted |
|---|---|---:|---|---|
| One owner object reached twice (`witness-dag`) | `(10, 10)` | 1 | Plain | 1 / 1 |
| Record copy, new list of the same property objects (`witness-copy`) | `(10, 100)` | 2 | Views | 2 / 2 |
| Record copy, alias declarations permuted across slots (`witness-c3`) | `(10, 100)` | 2 | Views | 2 / 2 |
| Property-free parents with distinct opens lists (HP-14q) | `(7, 7)` | 2 | Views | 2 / 2 |
| Same parents sharing their opens list (HP-14r) | `(7, 7)` | 1 | Views | 1 / 1 |

In both two-cell witness graphs, the recorded Lean keys differ in component marks **and** printed remainder. HP-14q isolates the contribution of the marks. Its two recorded keys have identical host marks and printed remainder, different component marks, and different cell addresses. HP-14r demonstrates why the value alone cannot distinguish the two cases. The guards in the generated `ScopeIdentityReplay.lean` read the actual entries on the encoded programs.

## Census and limits

This section records the census of 4 December 2026 on `b034fedc`. The kit as committed in `4bdff5ff` checks that snapshot. [§ Per-decision comparison](#per-decision-comparison-6-december-2026) reruns it on `53606aeb`.

The scratch probe snapshots the **live visited set** immediately before the production insertion. This includes nested structure visits until their actual unwind. A visit flip means C# added a key while a proxy-equal key was in that same set at that instant. Two independent chases in one run can each legitimately add their first key. For cells the probe records the first store lookup, read-only value-view lookups and successful insertions separately. The census checks for raced second lookups and replays membership from recorded insertions. Routes with no events establish zero cells.

The visit proxy keeps the declaration and each activation reference. At each level it retains the host object, opens count and ordered property objects, and omits owned component marks. The cell proxy uses the same structural comparison under the production binding, run and environment identities. Comparing opens counts drops information independently of how expressions are printed. Treating equal encoded property IDs as referring to one C# property object relies on the encoder's identity allocation and on the corresponding runtime scopes reaching those encoded lists. The census checks list provenance against the input graph and prelude. This check alone does not establish a correspondence between two executions.

The table excludes the three extra witness graphs. Each case executed on the five routes of `HostParentDifferentialHarness.Observe` and one forced async route. Counts include repeated observations across routes.

| Corpus | Cases | Cases with visits | Visits | Cycles | Cases with cell lookups | Lookups | Hits | Insertions | Proxy cell flips |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Host-parent | 266 | 152 | 3,850 | 0 | 134 | 2,330 | 1,340 | 966 | 6 |
| Host-built alias cases | 2 | 2 | 36 | 6 | 0 | 0 | 0 | 0 | 0 |
| Consulted-level source | 92 | 46 | 612 | 0 | 0 | 0 | 0 | 0 | 0 |
| Targeted source | 12 | 12 | 374 | 0 | 10 | 286 | 124 | 144 | 0 |
| Module source | 12 | 3 | 36 | 0 | 0 | 0 | 0 | 0 | 0 |
| Language-spec source | 752 | 125 | 2,072 | 30 | 16 | 308 | 128 | 156 | 0 |
| Semantic-explorer source | 2,808 | 120 | 1,542 | 0 | 6 | 174 | 84 | 90 | 0 |
| **Total** | **3,944** | **460** | **8,522** | **36** | **166** | **3,098** | **1,676** | **1,356** | **6** |

Of the 8,522 live visits, 8,486 were first insertions. There were zero proxy merges against active visit keys, visit or cell replay mismatches, proxy refinements or list-provenance violations. The six corpus cell flips all come from HP-14q, one per route. The separate `witness-copy` has the same six proxy cell flips. The emitted Lean programs disambiguate both. Seven host-parent fixtures carried component views (HP-14k/l/n/o/q/r and HP-15e). Every census graph encoded. The three omitted module fixtures are two front-end refusals and a deferred region.

The Lean driver covers every case with a cell lookup, including the three witness graphs. Plain and counted cell totals equal every C# route's count for all 169 cases. The neutral outcome agrees in 161. HP-25a through HP-25h each produced the exact outcomes pinned separately for the two engines in `HostParentDifferentialCorpus`.

*Superseded 5 December 2026:* the preceding paragraph records the 4 December census on `b034fedc`, when HP-25a through HP-25h were reviewed divergences. The owner decision on the held member call (ledger R-1, `42ac2ebd`) gave them one outcome in both engines, and the 6 December rerun below compares them with the other cases. Since 7 December 2026 the host-parent artifact also compares their held plan events (`heldPlanEvents`): the route, each execution and the callee projection, in order, with attachment, verdict and publications.

**Ordinary source.** All 3,676 sampled source cases encoded without component views and had zero proxy flips. Only 32 reached a cell lookup, and none of those were module cases. The parser and evaluator's reuse of declaration lists motivates the source comparison. The census checks only the lists actually visited. The shared owner, copied property list and cross-exposure permutation in the controls are host constructions.

**Comparison boundary.** The C# trace establishes actual C# first visits and cell hits. The Lean driver observes final cell totals and outcomes on cell-lookup cases. Except for the targeted key and tick controls, it cannot identify which Lean reads shared a cell or whether individual Lean visits matched C# visits. A reverse split can be hidden by an equal total, and outcomes on visit-only cases were not compared with Lean in this experiment. The rerun of 6 December traces the Lean decisions themselves, compares them read by read and visit by visit, and compares outcomes on visit-only cases too ([§ Per-decision comparison](#per-decision-comparison-6-december-2026)).

## Per-decision comparison, 6 December 2026

The census above compares Lean only through cell totals and outcomes. This rerun also traces Lean's decisions and compares each C# run with each Lean run of the same case, decision by decision: which aliases a chase visits, which visits find a cycle, in which order a chase moves, and which reads share a binding cell. It ran on `53606aeb`.

### Revision and inputs

`53606aeb` is 27 commits after `b034fedc`. It contains `f40754ce`, whose nine host-parent cases (HP-29a/b, HP-30a–c, HP-31a–d) cover `.Algorithm` value reads, nested activations and the S6 refusal with its reader-first control. It also contains the later host-parent cases HP-32a–i (`4a01da7a`), HP-33a–k (`7a88d2ac`), HP-34a–z (`06bc4999`), HP-25o–t (`42ac2ebd`) and HP-29c (`ca6c4339`). These 62 cases are the whole growth of the host-parent corpus, from 266 to 328 cases: 36 of them visit an alias, 21 look up a binding cell, and HP-34x is the eighth fixture encoded with component views. Consulted-level source grew from 92 to 98 cases and language-spec source from 752 to 755. HP-25a through HP-25h, reviewed divergences on 4 December, now have one outcome in both engines.

**Open and module source.** No module case of 4 December reached a binding cell. The new `open-module` corpus has 16 programs that do. Each parses without diagnostics over seven module files that a test downloader serves (`ModuleRouteAgreement.Modules`), and each pins its outcome. Each reads a runtime-target alias, `Pick(tick()).Algorithm` or the parameter member `b.G`, through one of these: a module path; two holders of one canonical URL; twin URLs with the same text; an `open` beside a path; opens in two blocks and inside calls; a module's static alias to a nested module's alias; a module whose own `open` provides its alias's target; a local-only alias in a called member; an own declaration that shadows an opened one; an inline `open { … }` block; two blocks with the same text. As in the witness, `(10, 10)` is one cell and `(10, 100)` two: two holders of one URL share a cell, while twin URLs and same-text blocks do not. Lean runs the encoded elaborated program with the loaded modules in place, so loading itself is not compared.

### Method

**Lean trace.** `instrument.py` now also copies `KatLang.lean` into the scratch tree and adds `dbgTrace` at three decisions: each visit of `resolveAliasChase` against its visited list, each store lookup of `aliasBindingCellRecorded` (hit or miss) and each read-only lookup of `valueViewCell?`. Every traced definition returns its production value. A line names the alias's declaration and own property, the activation at every level of its declaring chain, and the decision. A visit line adds hashes of the printed key and of each key in the visited set. A lookup line adds the cell's address and hashes of the printed cell key and of the alias's chase key. The driver announces each run, so the trace splits by run. The kit also runs the driver against the repository's own build, and the two outputs must be identical. They are.

**C# record.** The probe's lookups now also record the chase key of the alias whose cell they read. Two decisions that C# skips are recorded as well. A J is a visit that the static-end memo replaces: `PeekAliasTargetMemo` in `ChaseAlias`, or `ReadAliasTargetMemo` in `AdvanceStep`, returns the remembered end. An R is a settled route decision that `SettledRoute` reuses. `csharp-events.tsv` lists each run's events with run-local tokens.

**Matching.** Each C# run (six routes) is compared with both Lean runs (plain and counted). A read that obtains a cell is identified by its kind, alias declaration, own property name, activation chain and chase key. Establishments and the first occurrence of each distinct (read identity, cell) pair anchor a single one-to-one renaming in observation order. The search extends this renaming to the visit keys. The checks require the following.

- Each read identity uses the same cells in the same order after collapsing consecutive reads of the same cell. The kit reconciles the C# event stream with the census and the Lean establishments with the final store. It reports unsuccessful read-only probes separately.
- Distinct visit decisions agree on declaration, own property, activation chain, key and first visit or cycle. In six named source cases the check instead requires exactly one C# first visit of `A` with that case's activation shape and an empty active path, against an empty Lean trace.
- Every C# chase step occurs in Lean. Every additional Lean step enters a key with a recorded C# J or leaves a key with a recorded C# R in that run.
- Each C# visit has the ordered prefix of a Lean visit with the same key and decision, allowing only keys recorded at J skips to be omitted. Lean supplies its active list directly. C# orders the live set by each member's last successful insertion. Each nonempty prefix must itself have been entered earlier, and each cycle must find its key already active.

The renaming covers the activation token at every level of every chain, so activations stay fixed: C# reads under two activations cannot match Lean reads under one. Repetitions are not compared, because C#'s memos and asynchronous retries and Lean's re-walks repeat decisions.

### Results

The census, over every C# run on six routes, in the columns of 4 December:

| Corpus | Cases | Cases with visits | Visits | Cycles | Cases with cell lookups | Lookups | Hits | Insertions | Proxy cell flips |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Host-parent | 328 | 188 | 5,152 | 0 | 155 | 3,136 | 1,888 | 1,224 | 6 |
| Host-built alias cases | 2 | 2 | 36 | 6 | 0 | 0 | 0 | 0 | 0 |
| Consulted-level source | 98 | 52 | 684 | 0 | 0 | 0 | 0 | 0 | 0 |
| Targeted source | 12 | 12 | 374 | 0 | 10 | 286 | 124 | 144 | 0 |
| Module source | 12 | 3 | 36 | 0 | 0 | 0 | 0 | 0 | 0 |
| Open and module source | 16 | 16 | 310 | 0 | 16 | 286 | 148 | 138 | 0 |
| Language-spec source | 755 | 128 | 2,138 | 30 | 18 | 362 | 164 | 174 | 0 |
| Semantic-explorer source | 2,808 | 120 | 1,542 | 0 | 6 | 174 | 84 | 90 | 0 |
| **Total** | **4,031** | **521** | **10,272** | **36** | **205** | **4,244** | **2,408** | **1,770** | **6** |

As on 4 December, there were no live visit flips, proxy merges against active visit keys, visit or cell replay mismatches, proxy refinements or list-provenance violations, and the six cell flips are HP-14q's. The Lean driver now covers every case with a C# alias visit or a store lookup: 524 cases including the three witness graphs, 208 of them with a cell lookup. In all 524, the plain and counted Lean runs record the cell count of every C# run, and the outcomes agree.

The structure columns below count the first C# run against the plain Lean run, once per case. A cell is shared when more than one read identity uses it. The census keeps the host-parent corpus together for comparison with 4 December. The tables below split it by input provenance. The scratch kit records the root returned by each clean `SourceProvenance.ParseValid` and checks reference identity against the root actually evaluated. Of the 328 host-parent fixtures, 90 pass their original parse root through, including all nine programs from `f40754ce`. The other 238 supply host graphs, including modified exposure, rewired parents and renamed declarations. Of the 188 host-parent driver cases, 87 are ordinary source and 101 are host inputs.

**Encoded host inputs.**

| Corpus | Cases | Run pairs | Failed pairs | Visit decisions | Cycles | Chase steps | Read identities | Cells | Shared cells |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Witness graphs | 3 | 36 | 0 | 5 | 0 | 0 | 5 | 5 | 0 |
| Host-parent, constructed or modified | 101 | 1,212 | 0 | 143 | 0 | 9 | 81 | 81 | 0 |
| Host-built | 2 | 24 | 0 | 6 | 1 | 4 | 0 | 0 | 0 |
| **All** | **106** | **1,272** | **0** | **154** | **1** | **13** | **86** | **86** | **0** |

**Ordinary source.**

| Corpus | Cases | Run pairs | Failed pairs | Visit decisions | Cycles | Chase steps | Read identities | Cells | Shared cells |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Host-parent, original parse root | 87 | 1,044 | 0 | 134 | 0 | 9 | 123 | 123 | 0 |
| Module | 3 | 36 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| Open and module | 16 | 192 | 0 | 27 | 0 | 4 | 23 | 23 | 0 |
| Consulted-level | 52 | 624 | 0 | 84 | 0 | 16 | 0 | 0 | 0 |
| Targeted | 12 | 144 | 0 | 32 | 0 | 7 | 24 | 24 | 0 |
| Language-spec | 128 | 1,536 | 0 | 205 | 1 | 25 | 31 | 29 | 2 |
| Semantic-explorer | 120 | 1,440 | 0 | 159 | 0 | 13 | 16 | 15 | 1 |
| **All** | **418** | **5,016** | **0** | **644** | **1** | **74** | **217** | **214** | **3** |

All 6,288 run pairs passed the stated checks, including the 72 pairs with the named C#-only visit. No read identity uses two cells, and every pair establishes its cells in the same order. In `runtime-alias-cell-read-and-path-share-one-call` and `runtime-alias-cell-explicit-call-is-fresh` (language-spec), one alias read under two activation chains, its owner's level unactivated in one and activated in the other, shares one cell. In `special__huntA3Cache1C07RuntimeMemberValueOnly` (semantic-explorer), a store lookup and a value-view lookup of one alias read one cell. These are the three cells with multiple distinct read identities in the structure columns. The summary prints their readers and corresponding cell tokens.

**Chase differences.** The table counts run pairs. Every C# edge has a Lean counterpart. A C# visited set can be a strict subset of its counterpart. The witness graphs, host-built cases and original module corpus show none of the chase differences in this table.

| Difference | Host-parent | Open and module | Consulted-level | Targeted | Language-spec | Semantic-explorer |
|---|---:|---:|---:|---:|---:|---:|
| A Lean chase step that C# skips | 92 | 0 | 96 | 8 | 24 | 0 |
| A C# visited set strictly inside a Lean one | 24 | 12 | 0 | 0 | 0 | 0 |
| A Lean visited set that no C# visit has | 96 | 0 | 96 | 12 | 24 | 12 |
| A chase that only C# makes | 0 | 0 | 72 | 0 | 0 | 0 |

Each pair with a skipped step has exactly one, 220 in all. In 204 of them, the step enters an alias whose visit a C# J replaced. In the other 16, it leaves an alias whose route decision an R reused. Where a C# visited set lies strictly inside a Lean one, every missing key is a visit that a C# J replaced (48 keys over all pairs). A Lean visited set that no C# visit has belongs to a decision that C# also makes. Over all pairs, 412 such sets extend a C# set of the decision and 84 are smaller than one. The other 12, all in the language-spec case `reference-and-carrier-transport-the-whole-definition`, are neither. The ordered-prefix check runs from C# to Lean. The reverse counts above describe differences between the sets observed across repeated visits.

The chases that only C# makes come from six consulted-level cases with root-level, wrapped-level or wrapped-outer `row-alias` bindings. In each run, C# makes one first visit of `A = L`, and Lean makes no alias decision. Each program's result is `{ public X = Apply(A.D) ⏎ X }.X`, inside `M(1)` for a wrapped binding, and `Apply(f) = 0` leaves that argument unread. The C# visit comes from supply-time classification of `A.D`. The two `wrapped-both` cases visit nothing because they contain no runtime-target alias to enable classification. Skipping classification changes no outcome on the five traced C# routes and no publication or checkpoint count on the three routes that expose these totals. See the [supply-visit follow-up of 8 December 2026](supply-visit/README.md).

**Unsuccessful value-view lookups.** C# recorded 66 misses across six routes in eight cases. Lean recorded 48 across two routes in nineteen cases. Only Lean probed for an absent cell in eleven cases, including all three original module driver cases. Each miss returned no cell, so it contributes no member to the sharing partition. The summary lists the eleven cases.

**Unmarked Lean trees.** The five Lean-only trees of `ScopeIdentity.lean` § 2 run through the same trace. Each is compared with every C# run of the witness graph it stands for. A read is shown by its slot, `*` for a miss or `+` for a hit, and the cell's Lean address.

| Lean tree | C# graph | Lean reads | Expected | Result |
|---|---|---|---|---|
| Unmarked C3 | `witness-c3` | `A*1 B+1` | differs | differs |
| C3 with fresh property identities | `witness-c3` | `A*1 B*11` | matches | matches |
| C3 with component views | `witness-c3` | `A*1 B*11` | matches | matches |
| Unmarked copy | `witness-copy` | `A*1 A+1` | differs | differs |
| Copy with component views | `witness-copy` | `A*1 A*11` | matches | matches |
| Unmarked copy | `witness-dag` | `A*1 A+1` | matches | matches |

The unmarked trees read one cell where the C# graphs they stand for read two, and the comparison rejects them. The same unmarked copy matches `witness-dag`, whose second read really reaches the first one's owner.

**Mutants.** Each edit keeps the plain Lean run's cell count. The kit rejected all 42 swaps of hits between two cells, 517 changes of a first visit to a cycle (with the key added to its active prefix), and 15 swaps of adjacent steps in a three-key path. It also rejected removing an active level from one cell read in all 151 applicable cases and adding an unrelated cell-free first visit in all 524 cases.

### Limits of the comparison

- This is scratch evidence: both engines are instrumented in a scratch tree, and no test or CI job runs the kit. The tables are a snapshot of `53606aeb`, and `summarize.py` fails when a corpus changes size.
- The unmarked trees and their annotated Lean-only controls are hand-built. Encoded host inputs include the witness graphs, the constructed or modified host-parent inputs and the two host-built cases. Ordinary source includes the unchanged parse roots in the host-parent corpus and the source corpora, including loaded modules. Every ordinary-source input in this census encoded without component views.
- Only the traced decisions are compared: chase visits, store and value-view lookups, and C#'s J and R skips. Repetition counts, the position of a J or R in its run and every other evaluator decision are not compared.
- The Lean driver selects inputs using the C# census. It does not measure activity exclusive to Lean on inputs outside that selection. The six named C#-only traces are checked individually.
- Tokens are run-local. C# names objects by reference and keys by production equality. Lean names visit keys by a hash of their printed text and cells by address. Two distinct Lean visit keys with one hash would merge. For established cells, the trace checks the hit/miss history and a one-to-one correspondence between addresses and hashes of printed keys in every run.
- Lean receives each program after C#'s elaboration and module loading.

## Reproduce

From the repository root, use PowerShell 7, Python 3.10 or later, the project's .NET SDK, and the toolchain named in `lean/lean-toolchain`. Build the `KatLang` Lean target in `lean/` first. The kit checks its freshness.

```powershell
pwsh -NoProfile -File docs/design/experiments/alias-scope-identity/reproduce.ps1 -Repository .
```

The script copies tracked .NET and conformance sources and `lean/KatLang.lean` into a new scratch directory, instruments both copies and runs one filtered census test. It replays the Lean witness and the original C3 alongside the actual emitted controls and runs the driver against the repository's build. It then builds the instrumented `KatLang.lean` in the scratch tree, runs the driver again there, and checks the tables and the per-decision comparison. The path printed at startup contains build and test logs, emitted programs, `out/csharp.tsv`, `out/csharp-events.tsv`, `out/lean-cases.tsv`, `out/lean-out-repository.tsv`, `out/lean-out.tsv`, `out/lean-trace.log` and `out/summary.txt`. On 6 December a full run took six to eight minutes. To run phases separately, use `-Phase CSharp`, `-Phase Lean` and `-Phase Summarize` in order with the same `-Scratch` directory. CSharp requires an empty directory.

| File | Purpose |
|---|---|
| [ScopeIdentity.lean](ScopeIdentity.lean) | Parameter-row equation, runtime witness (refused since option D), controls, recorded-key checks |
| [AliasScopeIdentityProbe.cs](AliasScopeIdentityProbe.cs) and [instrument.py](instrument.py) | Scratch instrumentation of the C# decisions and the Lean trace |
| [AliasScopeIdentityCensus.cs](AliasScopeIdentityCensus.cs) | C# fixtures including the open and module sources, event analysis, the per-run event record and Lean driver generation |
| [summarize.py](summarize.py) | Coverage, replay, outcome and count checks; the per-decision comparison, the unmarked Lean trees and the mutants |
| [reproduce.ps1](reproduce.ps1) | Serial build, census, Lean replay, both driver runs and summary |
