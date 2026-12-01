# Reusing the output seed of a completed module that a branch holds

> **December 1, 2026 at `1f2f60b8`: keeping the two views apart in the summary memo, or binding a contextual hit to the requested view, removes the extra footprint membership at its source.** With either memo, on every route and in the reference mode, the 22-link program is accepted after 13,518 units like under the direct shortcut and A2, a module with a general output row is charged the lower amount too, and all eleven arms agree on public outcomes and downloads over 3,946 corpus programs. Binding with fresh copies at every hit charges more in 35 programs; no other candidate charged more or refused where today's route accepts in a bounded search of 8,266 programs. Neither memo removes the walk of the resolved view. Apart staged additional classified summaries at member reads. Bind staged the same summaries as production. The November 27 allocation and held-only retention measurement is rebuilt from current source, and the public boundary is pinned in the slow tier. [Views](#the-views-kept-apart-or-a-hit-bound-to-the-requested-view-december-1-2026)
>
> **Re-measured on November 30, 2026 at `3517aac1`: the charge can decide a refusal.** Walking the resolved view still costs a later reader something, and ordinary source turns it into a different public outcome with no host limit set. A branch that reads the owner-bound member inside sixteen nested owners, in the first link of a 22-link branching chain, is refused at its second selection on today's route (`StaticStructureLimitExceeded`, the operation's work bound of 1,147,904 units, stopped at a settlement frame). The direct shortcut and the A2 redirect both return its value after 13,518 units. With 21 links every route accepts. The shipped empty shortcut shows the same difference the other way round: the same member in a module with no opens and no rows succeeds today and is refused when its walk is forced, and in the reference mode. [Limits](#limits-whether-the-charge-can-decide-a-refusal-november-30-2026)
>
> **What changed since November 29.** The two- and three-unit differences quoted below (368 against 366, 213 against 211, the 40 and 41 differing programs, the six of the shipped shortcut) are gone: all 3,517 programs of the Q1 and direct-shortcut corpora now charge every route the same static ledger. They came from a settlement that had found an owner on no level of its site's chain being kept for its exact bound owners only. The owner decision on off-chain exposure lookups ([brief](offchain-exposure-owner-decision-brief-2026-11.md), option C; `evaluator-and-hosting.md`, THE ABSENCE RECORD; commit `30b9149c`) keeps such a settlement by its footprint for the site it was computed from. The figures in the sections dated November 27 to 29 are those of their commits. The earlier member-evaluation and retention figures are historical measurements.

**Owner decision requested, November 27, 2026. Prefer A2 for repeated member reads, for the bounded class of Q2 and with the charge reference of Q1 decided. Defer B.** A2 redirects the superseded resolved root R to the classified view C at the same sealed table T and scope K. It reuses the existing whole-summary entry. On the 4,000-member output-row layout the first selection over earlier content costs 77,216 KiB, then about 370 KiB per selection. Current policy spends about 61,760 KiB each time. A1 retains only the settled output seed for the new entry and needs a separate check on the views used to compute it. It is materially cheaper in live memory when branches hold modules without reading members. Owner approval of A2 should include that retention cost. B would move work and retention to first publication, including modules never read again. All three are proposals.

**Q1 is false for the bounded class under the current charge contract.** The class is a successfully registered source module with a superseded user root and zero output rows or one literal row. Q2 establishes an empty settled root seed throughout this class. Whole-summary reuse also affects which member seeds a later lookup receives, and an owner in one of those seeds changes what a later settlement can reuse. On November 29 the smallest witness cost a later selection 368 units of static work on the existing route and 366 under A2. That witness now costs both routes the same, and the difference that remains is larger: it is exponential in a chain's length and reaches the work bound (the note above). Keep the existing route under the current contract. Changing the reference charge and accepting whole-summary retention for a module that a branch only holds are separate owner decisions. [Q1 evidence](#q1-a2-retargeting-at-a-module-root)

**The direct shortcut for that class changes the same charge (November 29, 2026).** Returning the empty seed without walking the module retains nothing and leaves keeping to the member read. It gives the same values, exposure metadata and diagnostics wherever both routes are accepted, and it charged two or three units of static work fewer at later selections of the same kind of program. The tested shape, publication identity and holder checks all admit a counterexample. Production keeps the existing predicate. [Direct shortcut](#a0-for-the-bounded-class-the-direct-shortcut-evaluated-november-29-2026-not-adopted)

**Three separate things.** *Current policy* is unchanged by this brief: the shipped shortcut keeps its class, every other module is walked, and nothing is kept for a module with rows or opens. *The charge reference* is the owner decision the limits experiment sharpens: today a module's literal row or root open, which contributes nothing to any seed, decides whether such a branch is accepted. *Held-only retention* is A2's own cost and is untouched by either: the direct shortcut retains nothing for a module a branch only holds, A2 retains its whole summary.

The brief cites triage task `fe76f3feff744f8ea0e0fa3b95a6527d` at `35270a2b`. The historical measurements quoted here are from the archived review of the subsequent branch-owned repair, task `2e5c2fa9218b44aaaa1ff39266f9d2d1`, commit `7de84650`. This investigation started on clean `main` at `22dd3dd49714adcac9cbc50a2dff89bc5953164e`. [Current module rule](language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) · [Lean/C# alignment](../../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md) · [Pinning tests](../../dotnet/tests/KatLang.Tests/CompletedProviderSummaryTests.cs)

These options concern C# front-end work sharing. Lean does not model the exposure summary or deferred module lifecycle. The acceptance criteria are identical values, exposure metadata, diagnostics and resource charges. The last criterion needs a reference: the charge of today's later selection and the charge of a summary computed over one view of the module differ in some programs (Q1).

## Where the cost comes from

In `G(n) = { L = load('lib')  …  L.F(n) }`, two exposure requests read the module. Each selected branch is a materialization with its own summary memo.

1. **The property's output seed.** The branch level's summary walk asks `CollectSharedAlgorithmSummarySeed` for the output seed of `L`'s value. That value is the RESOLVED module root R the loader hands to the unit (`ModuleUnitRegistry`). `ChildContext` places R at its own publication: the sealed table T of the operation that completed the module, key K. Exposure has since replaced T's view at K by the CLASSIFIED view C and marked R as the superseded view (`MarkSupersededModuleView`). The request is not exact, so `GetAlgorithmSummary` never keeps it. `CollectScopeBodySummary` walks every member to reach the sibling fixed point that the output rows and opens read.
2. **The member path.** The charge of `L.F(n)` asks for C at its exact completed context. That is `Key(null, K)` in the asking unit's table and `Key(T, K)` at the module's publication. These requests can be kept.

Since 7de84650 a user module with no opens and no output rows skips request 1 (`SummaryMemo.HasEmptyCompletedModuleOutput`). Its seed is empty by construction. In the measured member-read layouts with output rows or opens, request 1 leaves contextual results in the memo. At 40 members, the keep window of request 2 recorded 40 taints per later selection, each a contextual hit on a result from request 1. These selections traverse members twice and publish no entry. A branch with no member read has only the first request.

The probe recorded these facts (scratch probe build of `22dd3dd4`; its output is in the investigation artifacts):

| Fact | Observed |
| --- | --- |
| Context of request 1 | sealed table T of the completing unit; T names C, R carries the superseded mark for T and K; `ModuleUnitRegistry.HasCompleted(R)` |
| R against C | every member body is a distinct object (41 of 41 at 40 members), with the same declaration and the same `Property.Exposure`; output rows are the same objects; open rows are rewritten copies |
| Settled output seed of a module root | `SettledAtPrelude`: no references, no visible names, only required names and owner-qualified parameters. **Empty in every measured layout**, including a lifted root parameter (`q + 1`), a root elaborated to a callable alias (`public K = q + 1` / `K`) and a clause family row |
| Static ledger | identical work, metadata, peak and storage units at every selection, for the baseline, the non-strict A1 prototype and A2, shared or unshared (1,000 members, four layouts). Walks over sealed facts charge nothing; the aggregate source charge is untouched. This holds for those layouts only: a branch that reads one owner-bound member twice was charged two or three more units of work when its memo held the resolved view's results (Q1), until the absence record of November 29, and a reader inside sixteen owners still is charged more (Limits) |
| Ownership | `OwnerQualifiedParameter` and `SummaryReference.ContentKey` distinguish owners by reference. With `public FB(x) = T2.Q(x) + Helper(x)`, request 1 binds `FB`'s escaping references to R's `FB` node. Request 2 receives these contextual results, so C's member summary can already carry R's owner nodes within a materialization. The window rejected that summary. Values and exposure metadata agreed on this witness. |

The last row constrains every option. A kept summary must be computed over **one view** of the module. Otherwise later adopters receive owner identities that their own computation would not produce, and the verifying mode cannot always tell: a verifying adopter that walks R first mixes in the same way.

## Measured cost

Release harness on Windows x64, fixed in-memory downloader, six selections, KiB allocated on the materializing thread. Members are `public F_i(x) = Helper(x) + i`, at 1,000 / 4,000 members. Layouts follow `CompletedProviderSummaryTests.Owned`: each branch opens `tiny`, holds `L = load('lib')` and reads `L.F_i(n)`. Values were identical in every run and mode.

| Layout | Today (HEAD), later selections | A1 strict | A2 |
| --- | --- | --- | --- |
| No opens, no rows (control) | 20,218 / 76,959 once (keeps), then 237 / 370 | 20,282 / 77,209 once, then about 237 / 370 | 20,282 / 77,208 once, then about 237 / 370 |
| Output row `F0(3)` | **16,298 / 61,760 every selection**, nothing kept | 16,469 / 62,239, 20,287 / 76,651, then 237 / 370 | 20,287 / 77,216 once, then 237 / 370 |
| Module opens `tiny2` | **16,298 / 61,760** | 16,470 / 62,616, 20,286 / 77,213, then 243 / 375 | 20,288 / 77,214, then 242 / 376 |
| Opens, member reads `Z` | **16,308 / 61,770** | 16,481 / 62,251, 20,299 / 76,663, then 244 / 377 | 20,300 / 77,227, then 244 / 377 |
| Output row, parse completed the module | 18,703 / 71,403 at selection 0, then 16,297 / 61,760 | 18,873 / 72,014, 20,285 / 77,214, then 237 / 370 | 22,690 / 86,613 at selection 0, then 237 / 370 |
| Source report layout (`L.F_i(n)` only) with `F0(3)` | 16,228 / 61,686–62,061 | — | 20,216 / 77,141, then 167 / 297 |
| Branch opens the module (`open 'lib'`), module with a row | 371 / 597 (already cheap) | unmeasured | 370 / 597 |

The historical source layout measured 15,851 / 60,558–60,796 KiB with `F0(3)` and 19,893 / 75,859 KiB for the plain module's keeping selection. A second Release run paired allocation with traversal counters in separate processes on current `main`, using four branches and the second of two rounds. The source layout with `F0(3)` cost about 16,227 / 61,686 KiB at each later selection with sharing enabled or disabled. With an open and a member read it cost about 16,297 / 61,759 KiB. Both made 2,003 / 8,003 member evaluations per later selection, with zero keeps or adoptions. The plain source layout made those same evaluations at selection 1, kept two entries for 20,149 / 76,885 KiB, then made one member evaluation at selections 2 and 3. Without sharing it repeated 2,003 / 8,003 evaluations.

**Retained memory** (heap after full collection with the program alive, shared minus unshared, 1,000 / 4,000 members): today 1,438 / 5,585 KiB for the plain layout's three entries and 0 for modules with rows or opens. A2 and A1 strict retain 1,439 / 5,586 KiB for those modules, the same as the plain layout. A1's own entries hold an empty seed and a key. The non-strict A1 prototype retained 1,494 / 5,805 KiB because its kept member-path entry held seeds computed over R.

**Retention without a member read.** Four branches held `L = load('lib')` but returned `W(n)` from `tiny`. At 4,000 members current policy allocated about 47,781 KiB per later selection with `F0(3)` and 47,779 KiB with an open. A1 strict and A2 both reached about 136–138 KiB. A2 published one whole-summary entry. After full collection its live heap exceeded the current-policy process by 3,100.4 KiB with the output row and 3,100.5 KiB with the open (about 796 KiB in either 1,000-member case). A1 strict was within 1 KiB of current policy in all four comparisons. These are differences between processes with the program alive. A1's separate output store is outside the prototype's whole-summary entry count.

## Options

### A0. A constant empty seed for every completed exact module root

This generalizes the 7de84650 shortcut. It would use no new storage for an output seed. The unbounded A0 proposal has no measurements. Exactness requires every successfully completed, eligible module root to settle to an empty output seed. The representation can retain required names and owner-qualified parameters. The seven probe logs show 88 empty seed observations, including repeated requests. They do not establish the invariant. Keep this option deferred.

### A0 for the bounded class: the direct shortcut (evaluated November 29, 2026; not adopted)

This narrows A0 to the class of Q2, where the empty seed is established, and needs no store. For a registered resolved root with any admitted root opens and no output row or one literal row, return a fresh empty seed where the 7de84650 shortcut does, outside a keep window, and leave the member path to its own exact request. A branch that only holds such a module would stop walking it, and nothing would be retained for it. Production code is unchanged. The comparison ran in the Q1 scratch build on clean `main` at `5be755da` (no production change since `461bb33c`), with the identity conditions of Q1's boundary decided before the seed is returned.

| Member evaluations per later selection, 24 / 240 members | Today | Direct shortcut |
| --- | --- | --- |
| Held-only, URL open, any one literal, or URL open plus number | 26 / 242 at every selection | 1 / 1, nothing kept or published |
| One member read, same six shapes | 51 / 483 at every selection, nothing kept | 51 / 483 once (the member read keeps the module's summary), then 1 |
| Held-only, dotted open | 27 / 243 at every selection | 1 / 1, nothing published |
| One member read, dotted open | 57 / 489 at every selection | 57 / 489 once, then 1 |
| Either branch, output row `F0(3)` (outside the class) | 26 / 242 and 51 / 483 | unchanged |
| Either branch, no opens and no rows (the shipped shortcut) | 1, and 51 / 483 once | unchanged |

The dotted open `open T2.N` adds a property holding the provider. At the last selection the experimental own-holder shortcut gives equal traversal counters at both widths in fourteen newly admitted layouts and the two existing empty controls. The ordinary route has width-independent counters only in the two controls.

**Same results, different charge.** 3,493 programs (the 2,324 hand-built ones of Q1, nine reduced witnesses and the 1,160 conformance programs) gave the same values, materialization results with their refusal diagnostics, exposure metadata and download counts on both routes and in the verifying mode. The static ledger differed in 41 programs, all hand-built and one of them the reduced witness below, and in no conformance program: two or three units of work fewer at each later selection (130 selections), and no other ledger field. The A2 redirect changed it in 40 of the 2,324. Taking the shortcut only for a holder in the completing unit's own content leaves 33 programs. The other eight hold a class module in a member of a module with an output row, where the shortcut would apply inside that module's ordinary walk. This is the difference of Q1, item 5: skipping the walk of the resolved view leaves a later exact read with the classified view's own seeds. The shipped shortcut has it on its own class (22 selections of this corpus against the reference without the share).

**The tested eligibility checks admit the counterexample.** What differs is produced by whatever reads the module later in the same materialization: a second read by the branch (`minimal`, `ownedpath`), or two members of the held module that read a nested class module, each read once by the branch (`nestedliteral`). A branch that reads nothing afterwards is unaffected in every measured layout. The same module root and publication provenance occur with and without those later reads. Q1's experimental owner-free control (The charge) walks a cold summary and its descendants, which spends the width-dependent work this shortcut would save. No cheap sufficient condition for wide modules was established. The `FB.Hold` module of Q2 showed no difference in any of its 120 programs.

**Smallest counterexample.** The module `public FB(x) = { Inner = { public Y = x } ⏎ Inner.Y }` with the literal row `7`, held by a branch whose body is `L = load(…)`, `Unused = L.FB(n)` and the row `L.FB(n)`. Each later selection is charged 213 units of static work today and 211 with the shortcut. With the branch of Q1's witness the same module gives 368 and 366. A root open instead of the row or together with it, the other literal kinds and the dotted open `open T2.N` give the same difference of two.

**Consequence.** Under the current charge contract the shortcut keeps its class of no opens and no rows. The direct shortcut depends on the same owner decision as A2, the charge reference, and on that decision alone: it retains nothing for a held module, substitutes no member map and leaves keeping to the member read. Deferring the walk until a later request could observe it would keep today's charge only if the trigger covered the module and every module it loads, and the deferred walk reproduced the order-dependent state of the original one. That design is unexamined.

### A1. An output-seed-only entry for the exact root, sealed table and scope

This is the source report's proposal. Key `(R, T, K)` by reference. Eligible when no keep window is open, `ModuleUnitRegistry.HasCompleted(R)`, T is sealed, not failed and not the asking unit, `T.Facts(K)` holds a non-provisional body under a completed inherited chain (`HoldsInheritedCompletedBody(K, C)`), and either T names R itself or R carries T's superseded mark for K. The entry stores the output seed only, with the walk's context-independence flag. It is computed inside a keep window, stored only when that window kept every condition and the seed carries no anchored reference, staged by the attempt and published with its unit. Adoption hands out a clone and records context use when the computation used it.

Three requirements follow from the facts above.

- **Dependency views.** R and its members are inputs to the walk, while T names C and C's member views. `NoteProviderWindowBody` consequently taints an R walk. Even the prototype labelled *strict* accepts the same declaration anywhere in T below the root check, without establishing ancestry or exact occurrence. `CompletedStaticStructures.Child` has view-specific paths for ambiguous definitions and projected occurrences. Safe A1 needs an exact R-occurrence to sealed-occurrence correspondence for every differing dependency. Refuse the entry if any pair is ambiguous, provisional or uses an attempt-specific representative. Same declaration, name, URL or source text is insufficient.
- **No view mixing.** The first prototype allowed R-window results to satisfy C windows, publishing C's member-path entry with R's owners. Strict A1 separated the two classes of windows. Its R-window set is shared by all R windows in the memo. Any production version must also establish compatibility between the exact roots, tables, scopes and dependencies of two R windows before treating a memo hit as verified.
- **Origins and verification.** Compare the R output against an independent unshared R walk. A settled root seed contains no anchored reference, so its clone needs no origin translation. Dependency lookups must still select the same provider declaration and origin key, including through opens. Preserve owner-qualified names and context use. Check cancellation on the hit path and publish staged seeds only with a successful unit.

With a member read, strict A1 reaches steady state on the third selection over earlier content. The non-strict prototype spent about 69,869 then 55,613 then 370 KiB at 4,000 members with `F0(3)`, but published mixed owner identities. For the held-only layouts, strict A1 reached steady state on the second selection over earlier content.

### A2. Answer the superseded root through the exact request for the classified view (recommended)

For the proposed redirect, check the registered R, its publication and superseded-view identity, the sealed successful T, K, and `HoldsInheritedCompletedBody(K, C)` before substituting. When T already names R, the ordinary exact request can use R itself. A2 can then return a clone of `GetAlgorithmSummary(C, exactContext: (T, K)).OutputSeed`. The scratch redirect handled only a superseded `Algorithm.User` module. Its alias-root witness therefore exercised the ordinary path. The prototype left the inherited-chain test to `CompletedProviderKey`, which runs after the body has been selected and the memo consulted. A refused keep does not undo substitution. Q1 and Q2 were examined on every redirected path for the bounded class, with every condition decided before C is requested (Q1, The boundary). Every other shape takes the original R path.

- **Dependency views.** Reuse the existing strict keep window for C. Unverified contextual memo hits, attempt-specific representatives and provisional body reads prevent publication. A pre-window memo hit can still supply a result to the current computation. An independent comparison must cover it as well.
- **Provider and origin identities.** Preserve each open selection's kind, target scope, `OpenProviderIdentity` and declaring level at the lookup occurrence. Preserve each pending reference's head and member path, bound owners, open path and selection. `StoredForm` strips resolution-local requirement views. At adoption the same key in a foreign sealed table acquires the adopter's requirement view, while an origin relative to the computing unit maps to the adopter's own unit. A settled root output has no anchored references. The whole-summary entry also contains member seeds, which can have them.
- **Ownership.** The `FB` witness exercises member seeds with bound owners. A settled root output can carry owner-qualified parameters despite having no pending references. For the bounded class it carries none (Q2). The member seeds of the two views name different owner objects, and that is observable in settlement reuse (Q1).
- **Failed and cancelled attempts.** Keep entries local to the attempt until `ModuleUnits.Publish` runs under the loader gate. A refused, cancelled or abandoned attempt drops its staged entries and leaves previously published ones visible. A retry uses the last successful registry. A1 would need the same boundary for its additional store, including its isolation tests.

With a member read, the first selection over earlier content keeps the summary (20,287 / 77,216 KiB for the output-row layout). Later selections cost about 237 / 370 KiB. When the parse completed that module, selection 0 pays 22,690 / 86,613. The measured ledger is identical across modes for the tested layouts, and lower by two or three units of work per later selection in the programs of Q1. The held-only result above shows the extra memory cost of retaining C's member seeds.

### B. Keep a unit's own summary when it first publishes (separate decision)

Today the selection that completes the module keeps nothing. Its contexts are its own, so `HoldsInheritedCompletedBody` refuses them. The next selection summarizes the module again and keeps it; with A2 this covers rows and opens too. B would stage, at the first selection, what that selection already computed over R in its own table, so the second selection would adopt.

- **Savings.** The keeping selection: 20,218 → about 237 and 76,959 → about 370 KiB per module completed by a branch and selected again.
- **Costs.** The plain layout's keeping selection minus an unshared selection is 3,926 / 15,204 KiB. This is a proxy for current staging overhead. B's separate owner correspondence and origin handling have no measured upper bound. Today's three-entry steady state (1,438 / 5,585 KiB live) gives a retention comparison for a module selected only once. B's own first-publication entry count and retention are unmeasured.
- **Re-anchoring.** Origins at the computing unit's table must remain T for `Key(T, K)` adopters but must become the adopter's unit for `Key(null, K)` adopters. `Entry.ComputedBy` maps the computing table to the adopter's unit, so B needs two stored forms or key-aware re-anchoring.

## Proof obligations

### Q1. A2, retargeting at a module root

**Obligation.** Show that independent R and C walks preserve required names, owner-qualified parameters, context dependence and all provider and origin selections used to derive them. `Retarget` and `RetargetProjection` check declaration identity, and `RewriteDotCall` preserves stored dot-edge facts. Neither establishes equality of every child context. `ChildContext` reads carried publications, `Child` can disambiguate by exact view, and exposure can attach a new `DeferredRegion` to a provisional branch. Compare the old R walk with the redirected result in a fresh unshared memo over equivalent lookup facts, including opens, alternate occurrences, reach projections and provisional dependencies. Compare exact owner identities, or use an explicitly justified occurrence mapping. End-to-end equality on empty outputs cannot discharge Q1.

**Result (November 29, 2026; clean `main` at `461bb33c`).** A scratch build compared the two requests at every real output request a deferred materialization makes for a registered resolved root: the existing one, `GetAlgorithmSummary(R)` below its holder, and the redirect, `GetAlgorithmSummary(C, exactContext: (T, K))`. Production code is unchanged. 3,484 programs ran in twelve configurations each (today's route twice, the reference without the share, the redirect, two speculative variants, the redirect for every output shape, three verifying runs, and both routes again with the comparisons below switched on). 2,324 are hand-built: 24 module shapes under ten root shapes and twelve holders, four selections each, 1,764 of them inside the bounded class of Q2 and 195 with a refused selection. 1,160 are the 580 evaluating conformance sources, each once as a member block of a class module and once as a module with its own rows.

1. **The returned seed.** The output seed was empty for both views in all 28,684 class requests compared, as Q2 proves. It was also empty in the 14,800 requests outside the class, which is evidence about general rows and no proof.
2. **Independent walks.** At each compared root, fresh unshared memos produced the same output and member maps after mapping each R owner to the C body at the same child position. The experiment checks matching node kinds, member names, shared declaration identity, and a one-to-one body mapping. It compares required and visible names, qualified parameters, and ordered references with their origin table, scope, path, selection, open-path flag and bound owners. Published scope keys compare by identity. For an unpublished key, its parent occurrence, declaration and binding region identify it. Root walks also agreed on the ordered trace of entered contexts and local-member decisions, and on whether they used context. The descendant checks covered 155,176 body observations below class roots. The branch body contexts and the root summaries also cover dependencies that do not have a standalone published body.

   The probe records fact addresses from both root walks and compares their effective answers through both memos. Each provider slot compares its kind, exact target and full `OpenProviderIdentity` declaring chain. The enclosing key identifies its declaring level. The comparison also covers receiver/open selections, provisional overrides, member and parameter maps, and unavailable or ambiguous open names. `RequirementContext` can install a memo-local body for a provisional context. Comparing only the underlying sealed table would miss that distinction. The two walks agreed across 307,042 address observations with facts and 18,818 provider slots at those addresses. Repeated queries across runs contribute to these counts. These observations support the lookup comparison for the exercised occurrences. The structurally established result for all class members is Q2's empty root seed.
3. **Alternate occurrences, projections and deferred dependencies.** Some source programs registered ambiguous child declarations. The two walks still selected the same occurrence at every observed body. None of the source programs registered a region reach. A separate host-built control gives one shared body two occurrences under different declaring chains. Their provider identities and scope keys differ. Only the directly published occurrence passes `HoldsInheritedCompletedBody`, which requires a direct completed entry at every level. This exercises the reason a body or declaration match alone cannot authorize the redirect. The control does not establish equivalence for projected descendants of an otherwise eligible root. Retain the ordinary route where that correspondence is uncertain. Modules holding a load-bearing branch exercised a refused keep on the live route (1,102 requests across configurations). [Projection control](../../dotnet/tests/KatLang.Tests/SignatureSelectionReviewRegressionTests.cs)
4. **Return paths.** Counts pooled across experimental routes and configurations were 32,086 adoptions, 49,903 contextual hits, 4,530 context-independent hits, 13,998 computed keeps and 1,102 computed refusals in the original sweep. In the hand-built class programs, 12,855 of 17,903 exact reads of known classified bodies returned R-owned seeds on the existing route. The bounded redirect returned no R-only owner in 28,427 such reads. Including the wrapped conformance programs gives 15,048 of 22,988 existing-route reads and zero of 36,992 redirected reads. The live comparison also checks the complete result against an independent exact C request at that occurrence, using the occurrence map for the existing route and exact owners for the redirect.

   Priming with a context-dependent R root reproduces the Q2 pre-window hit. C returns the very same summary and the attempt stages nothing. In the two class corpora this happened 26,608 times. In the other 2,076 controls, R was independent, so C missed the object-keyed cache and computed and kept its own summary. Priming only a resolved member can taint C's computation and return an R-owned seed with nothing staged. An ownerless or independent member can instead give an ownerless result or allow a clean keep. The two `FB` controls in the library tests discriminate the hazardous paths. An empty returned root seed or a refused keep says nothing by itself about the owner of a member in that memo.
5. **What differs: settlement reuse, and with it static work.** A reference that escapes a parameter-owning body is bound by that body, R's in a walk of R and C's in a walk of C. A consumer settles the reference from the table. It anchors the selected member's seed through the owner levels the table names (`AnchorPublishedSeed`), which qualifies a requirement with C's body whichever view produced the seed. With C's seed the requirement's owner is among the bound owners and is discharged (`TryResolveRequirement`). With R's seed it is not: the lookup finds C's body on no level of the reader's chain, charges nothing, and reports an off-chain owner, after which the run's settlement share keeps that settlement for its exact bound owners only. In the witness, the corresponding requirement sets are both empty. The later reader is outside this completed module. Reuse is what changes. A second read of the member under a wider bound-owner set settles the reference and its seed again, and each settlement frame is one unit of static work.

The smallest witness is the module `public FB(x) = { Inner = { public Y = x } ⏎ Inner.Y }` with the literal row `7`, held by a branch that reads `L.FB(n)` in a property it never evaluates and again in its row. A later selection takes 10 settlement frames and 368 units of static work today and 8 and 366 under the redirect. The same module without the row takes 8 and 366 today in the shared modes, through the empty shortcut, and 10 and 368 in the reference mode. In the corpora the redirect changed static work in 40 programs: 32 class programs and 8 outside the class that hold a class module below a walked root. The change was two or three units fewer at each later selection (127 selections). No other ledger field changed. Values, materialization results with their refusal diagnostics, exposure metadata and download counts were the same in all 3,484 programs, in the shared and in the verifying mode. Running today's route twice gave identical counters throughout.

This source witness falsifies charge equivalence for the class. Q2's root-seed proof and the agreement of the independent walks in these samples do not repair the downstream difference. The existing empty shortcut already has the same effect in six hand-built programs.

**The boundary.**

- **Identity conditions.** The redirect was taken outside a keep window, in a resolution that has a share and a completing unit, when the registry maps R to a user view C, R's publication carries the superseded mark with R itself as the marked view, T is sealed, not failed and not the completing unit, the ordinary child context of R is T and K, T names C at K, and `T.HoldsInheritedCompletedBody(K, C)`. Together they say that C at T and K is the published definition of the R a property holds. All of them are read from identities and completed facts before C is requested, so a refusal leaves no speculative state behind. Each held at all 238,668 requests for a registered root made with a share. The only refusals were the 25,787 requests of the reference mode, which has no share. R carried no publication entry in any request.
- **The class.** The output-shape test (no row, or one number, Boolean, string literal or empty sequence) is the limit of Q2's proof. It is not the limit of an observed difference. The redirect for every output shape gave the same values, diagnostics and exposure metadata as today's route in all 3,484 programs, and outside the class it changed static work in the same way, in 12 programs.
- **The charge.** The experimental owner-free route computes C in a fresh memo with a private attempt. Its cold keep must succeed, and every algorithm summary in that memo must be free of bound owners and owner-qualified parameters. An adopted root alone cannot certify the descendants it skipped. Rejection discards the private memo and its staged entries before the ordinary R request in the live memo. Acceptance makes the exact C request in the live memo. This is an experimental control, not a proof of universal eligibility. The cold control matched the existing ledger in all 3,484 programs. It accepted none of the 10,466 hand-built requests that reached the owner check and 2,256 of 3,546 such requests in the conformance corpus. The probe also checks that the private walk leaves the live context-use counter, both summary cache counts and the staged and published entry counts unchanged. Total rejected work, allocation and wall time are outside the five observed static-ledger fields.
- **The refused keep.** Both using the empty returned seed and discarding a private refused computation gave the same measured outcomes. A live refused computation still populates its memo. A guard that needs to reject the computation must decide before the live request or run in an isolated memo and attempt.

Under the existing acceptance criteria, use the ordinary R request wherever exact charge parity is unestablished. The witness rules out enabling A2 on the entire literal/zero-output class, even with all the root identity checks. The isolated owner-free experiment gives one narrower boundary that matched the observed charges. No minimal or universally charge-preserving nontrivial predicate follows from the sweep. If the owner changes the reference charge, the tested candidate also requires the identity conditions, the Q2 output class and an unambiguous occurrence mapping for every dependency.

**Limits.** The experiment compared deterministic outcomes and static counters on one machine. It recorded ledgers when deferred exposure returned successfully and compared the diagnostics from refused materializations separately. It did not inject cancellation, force a refusal at the two-unit margin, or measure allocation, concurrency or held-only retention. The first two are the subject of the limits experiment of November 30. The additional checks in the scratch build can call cancellation checkpoints with a non-cancelled token. All measured charge differences were downward. The direction on an untested shape remains open because an off-chain owner can also disable discovery of reusable settlement components. Alias roots are outside the redirect.

### Q2. A2, ownership

**Obligation.** Module hygiene places a module's lexical root at the prelude. `TryResolveRequirement` first tests the exact owner against the supplied bound-owner set and calls `NoteMembership(owner, bound)`. Only an unbound owner reaches the chain lookup. Even two absent owners produce footprints indexed by different objects. Establish that substitution preserves membership answers, off-chain handling, subsequent settlement reuse and ledger charges at every consumer, or prove that eligible settled outputs carry no differing owner. Hygiene alone does not prove this obligation.

**Result (November 28, 2026 at `57117d21`; its facts were confirmed again at `461bb33c`).** Established for a bounded class, open for general output rows. Take a successfully loaded, registered source module with a superseded `Algorithm.User` root, any valid opens and arbitrary members, whose elaborated output has no row or one row that is a number, Boolean, string literal or empty sequence. Both views give it an empty settled output seed, so substituting that seed gives every consumer the same memberships, footprint and settlement work attributable to the seed. The reason is structural. An ordinary property base is its child's output seed, and only the module's opens and output rows select contributions from the sibling map. An admitted open is a name or an algorithm head under argumentless dot edges: it contributes nothing, or an open-path reference that cannot import a member and that prelude settlement drops. A literal row contributes an empty seed. So no member seed reaches this root seed, whatever owner it carries. A general row (a call, a block, a clause family, an alias) has no such guarantee from its syntax, although every root seed observed was empty: 88 observations in the first probe and 43,484 requests in the Q1 corpora.

Below the root the owners do differ. With `public FB(x) = { Hold = x + 1 ⏎ T2.Q(x) + Hold }`, the member seed of `Hold` requires `x` of R's `FB` in one view and of C's `FB` in the other, and a settlement site inside C's `FB` resolves the first to nothing, off the chain, and the second to one requirement on it. The later external reader in the Q1 witness sees the difference in settlement reuse.

### R. B, retargeting a whole summary

**Obligation.** Retain an occurrence-specific correspondence from each original body and scope to its final sealed view, including branches and reach projections. A shared body may have several occurrences. Rebuild every owner-qualified parameter, bound-owner reference and derived content key against the correct final owner. Preserve every selected provider, reference path, key, binding region, origin role and context-use decision. Exclude provisional dependencies, later `CompleteLookups` overrides and attempt-local representatives. Verify the staged whole summary against fresh unshared walks of the sealed body for both `Key(T, K)` and `Key(null, K)`, including re-anchoring where the computing table plays two roles. A changed selection, requirement, diagnostic or ledger charge is a semantic difference and rules that entry out. B also needs cancellation and failure isolation after retargeting and before publication.

## Limits: whether the charge can decide a refusal (November 30, 2026)

**Question.** Q1's limits left one thing untested: no refusal had been forced at the margin of the charge difference. Can ordinary source, under the limits a host can set, turn that difference into a different acceptance of the same selection?

**Result (clean `main` at `3517aac1`; production code unchanged).** Yes. The difference the November 29 witnesses showed is gone. A larger one remains, and it decides a refusal under the bound admission gives the program, with nothing configured.

### The arms

Every arm ran the same source through the public entry `KatLangEngine.RunAsync` in a scratch build, and its ledgers were read after the run.

| Arm | Output request for a completed module's resolved root | Share |
| --- | --- | --- |
| today | the shipped empty shortcut for a module with no opens and no rows, the ordinary walk otherwise | shared |
| forced walk | the ordinary walk always: the shipped shortcut is switched off | shared |
| direct | an empty seed without a walk for the class of Q2 (the candidate of November 29) | shared |
| redirect | the A2 redirect for the class of Q2 | shared |
| reference | the ordinary walk, nothing adopted or kept | none |

The forced walk separates the walk itself from everything else the reference mode changes. On every program below it is charged exactly what the reference is charged.

### What a host can set

| Bound of a static operation | Value | Moved by a host |
| --- | --- | --- |
| work | 16,384 + 1,024 per admitted node and edge | no setting raises or lowers it |
| reads | 65,536 + 4,096 per admitted node and edge | no setting raises or lowers it |
| ledger storage | one slot per 64 bytes of `SourceProcessingLimits.MaxStaticStructureBytes` | lowered with the envelope |
| query entries | the smaller of one per KiB of the envelope and 4,096 + 128 per node and edge | lowered with the envelope |
| admitted nodes and edges | envelope / 32 and envelope / 8 | lowered with the envelope |

For matched completed operations the only differing counter was work. The probe compares adapter work, metadata units, peak storage and storage at exposure completion and after the run. A refused arm can stop before the other arm incurs later charges. So the one bound that can see the difference is a bound no host setting moves, and two programs have adjacent work bounds only by differing in admitted nodes and edges, 1,024 units apiece. Each settlement frame of an exposure run costs one unit of work (`PropertyExposureResolver.SettlementFrameWork`), charged to the ledger of the operation that completes the unit. For a selected branch that is its materialization, whose bound is measured from the loaded body.

A ledger is charged further after exposure ends (471 units against the 380 that the Q1 sections would quote for the minimal witness). Acceptance depends on the whole charge, so the figures in this section are whole-operation charges unless they say otherwise.

### The earlier witnesses no longer differ

The Q1 sweeps, the direct-shortcut sweeps and the five arms above were run again over the hand-built corpus (2,324 programs), the nine reduced witnesses and the conformance corpus (1,184 programs, 592 evaluating sources wrapped two ways). No program differs between any two routes in outcome, materialization diagnostics, exposure metadata, downloads or any ledger field. The minimal witness charges its later selections (380, 140, 9177, 9700, 9665) in 8 settlement frames on today's route, under the redirect and in the reference mode. Its whole charge is 471 units under a bound of 259,072.

Walking the resolved view still leaves resolved owners in later reads: on today's route such a settlement makes absence tests that the other route does not (211 selections of the hand corpus). Each of them holds from the site the settlement was computed from and costs nothing.

### What still differs: one footprint membership

A settlement is reused under other bound owners where every bound-owner membership it read has the same answer. It records those reads as its footprint, at most sixteen of them (`SettlementShare.MaxFootprint`). One that reads a seventeenth is kept for its exact bound owners only.

- **Classified seed.** The member's reference `Inner.Y` is bound by the classified `FB` node, and the requirement it settles names that node. The requirement is discharged by an owner its own reference binds. Such a read does not reach the enclosing settlements (`Frame.AbsorbFootprint`).
- **Resolved seed.** The reference is bound by the resolved `FB` node, and the requirement still names the classified one (`AnchorPublishedSeed`). The membership is read as absent (`SummaryScope.TryResolveRequirement`), and an absent read reaches every settlement that reaches the member. Each of them carries one membership more.

With fifteen owners both routes stay within a footprint. With sixteen the walked route is one over it. The program is a branch that holds the module of Q1's witness (`public FB(x) = { Inner = { public Y = x } ⏎ Inner.Y }` with the literal row `7`), declares nested owners `O1(p1)` to `On(pn)` around a branching chain (`P0 = { public A(x) = L.FB(x) + p1 + … + pn }`, `P1 = { public A(x) = P0.A(1) + 1 }`, then `Pi = { public A(x) = P(i-1).A(1) + P(i-2).A(1) }`), and returns `L.FB(n) + O1(1) * 0`. A first branch has completed the module. The second selection is charged, at 12 links:

| Nested owners | today, forced walk, reference | direct, redirect |
| --- | --- | --- |
| 13 | 7,264 | 7,264 |
| 14 | 7,695 | 7,695 |
| 15 | 8,143 | 8,143 |
| 16 | 11,412 | 8,608 |
| 17 | 13,296 | 11,894 |
| 18 | 15,197 | 13,795 |

At sixteen owners and 12 links the walked routes take 3,753 settlement frames against 949, store 3,071 settlements against 709, and get 681 footprint hits against 239. Check-site work is the same (3,369 units) and no absence test is charged. The stage that spends the difference is the settlement frame.

Among 429 further programs (eleven owner-sensitive modules, three roots, thirteen holders, four selections each) the arms differ under one holder only, a six-link chain inside sixteen owners: by 108 or 216 units at each later selection of 27 programs. Seventeen owners around a single read, components, sibling chains, forward references, nested readers and open walks show no difference.

### The first differing public outcome

Sixteen owners, the module with the literal row, second selection. Bounds are the admitted ones.

| Links | Work bound | today, forced walk, reference | direct, redirect |
| --- | --- | --- | --- |
| 20 | 1,090,560 | accepted, 148,890 units | accepted, 12,536 |
| 21 | 1,119,232 | accepted, 233,747 | accepted, 13,027 |
| 22 | 1,147,904 | **refused** | accepted, 13,518 |

At 22 links today's route returns `RunResult.EvalFailure` with one error. The candidates return `Success` with the values `1 1`.

```
StaticStructureLimitExceeded at [84:1, 84:6): while evaluating call to G1: Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (1147904). This bound scales with the size of the analyzed program (16,384 + 1,024 per node and edge) rather than with the host's static-structure envelope, so no envelope setting raises or lowers it.
```

The refused charge is a settlement frame (`PendingResolution.ChargeFrame`), requested with 1,147,904 units charged. With that one ledger's bound lifted in the scratch build the same operation is charged 4,051,100 units. At 21 links the walked route's settlement share reaches its capacity (524,288 units of retained weight, `SettlementShare.DefaultCapacity`, against 14,353 on the other route), and past it nothing more is kept.

A root open (`open 'tiny2'`) in place of the row gives the same result: at 22 links the walked arms are refused at the work bound of 1,170,432 and the candidates are charged 13,518 units.

The same three programs, exported as files, give the same three results on the unmodified library through the public engine alone: `Success 1 1` at 21 links, the refusal above at 22, and `Success 1 1` at 22 links for the module without the row.

### Adjacent supported host limits

For the same 22-link literal-row source, the first accepting `MaxStaticStructureBytes` on the direct route is **2,248,704 bytes**. Only this supported host option changes between the two runs. All refusals below are `RunResult.EvalFailure` with one `StaticStructureLimitExceeded` at `[84:1, 84:6)` while evaluating `G1`.

| Host envelope | Today, forced walk, reference | Direct shortcut, A2 redirect |
| --- | --- | --- |
| 2,248,703 bytes | Refused at a settlement-frame charge, work bound 1,147,904 | Refused at the metadata storage bound of 35,135 slots |
| 2,248,704 bytes | Same work refusal at the same charge | `Success 1 1` |

The extra byte admits one more 64-byte storage slot. It allows the candidates to finish. The walked arms exhaust their source-derived work allowance at either setting. At that charge all three have identical counters for adapter work (1,970), metadata (23,704), peak storage (28,926) and current storage (28,926). The storage refusal at the lower setting is a different reason for the same public diagnostic code.

### Adjacent work bounds in the scratch probe

No host setting gives two adjacent work bounds, so this part replaces the bound of one ledger in the scratch build. For the 21-link program:

| Replaced work bound | today, forced walk, reference | direct, redirect |
| --- | --- | --- |
| 13,026 | refused | refused |
| 13,027 to 233,746 | refused | accepted |
| 233,747 and above | accepted | accepted |

The bound is inclusive, and each arm is accepted exactly when the bound covers its whole charge. At 13,027 the walked arms report the work refusal at the 21-link program’s call site, stopped at a settlement frame. For the minimal witness no bound separates the arms: 470 refuses all of them and 471 accepts all.

### The shipped shortcut has the same accounting

The member in a module with no opens and no rows is the shipped shortcut's own class. There today's route is the one that skips the walk.

| Sixteen owners, second selection | today (shipped shortcut), direct, redirect | forced walk, reference |
| --- | --- | --- |
| 21 links, bound 1,117,184 | accepted, 13,027 | accepted, 233,747 |
| 22 links, bound 1,145,856 | accepted, 13,518 | **refused** (4,051,100 with the bound lifted) |

Production therefore accepts the branch for the module without the row and refuses it for the module with the literal row `7`, and its shared modes accept a program that the reference mode refuses. The tests that compare the modes read values, exposure metadata and downloads at sizes where both are accepted.

The six archived cases are `minimal/none/lazy-second-read`, `ownedpath/none/lazy-second-read` and `nestedliteral/none/` with `twice`, `lazy-second-read`, `root-also` and `all-members`. The six programs in which Q1 found the shipped shortcut charging less than the reference were the same accounting. Both commits around the off-chain decision were measured with this probe (the earlier one without the two charge names it does not have).

- **`e58d2ae4`, the commit before it.** Q1's sweep finds the six again: two units fewer than the reference at each later selection of `minimal` and of four `nestedliteral` holders, three in `ownedpath`. It also finds the redirect's 40. Through the public engine the forced walk is charged exactly what the reference is charged in every program where either differs from today's route (ten programs: two units more at 21 selections, three at 4). The candidates are charged two or three units less than today's route in the twins with a literal row or an open (60 programs). A replaced bound separates the arms there too: Q1's witness is accepted from 457 units by the candidates and from 459 by the walked routes. The walk cost far more in a chain than it does now: at 12 links, 39,581 units inside thirteen owners against 4,699, and inside sixteen owners the walked routes were refused at 20 links.
- **`30b9149c`, the commit of that decision.** All of those differences are gone together, in both sweeps. The footprint difference is exactly what it is at `3517aac1`: the same 27 programs, the same owner table, the same refusal at 22 links.

In these witnesses the shipped shortcut and the two candidates differed from the walked routes for the same reason, the resolved owner in a later read's seed. The absence record removed its cost where the settlement's site decides reuse. The footprint still counts it.

### Controls

- **Other ledger fields.** The five public-engine arms compare adapter work, metadata units, peak storage and current storage on matching completed exposure runs. At the 22-link boundary the probe separately compares the walked arms at their common work refusal and all five arms on completing that selection with sufficient work allowance.
- **Supported host limits.** For each `SourceProcessingLimits` setting, the smallest value at which the sixteen-owner program of 12 links still returns its unlimited result, and the result one unit below it where that value is supported, are the same on all five arms although their work differs (11,412 against 8,608). `MaxStaticStructureBytes`: 1,686,784, below it the metadata storage bound of 26,355 slots. `MaxAggregateSourceLength`: 3,882, below it `AggregateSourceLengthExceeded` at the branch's `load`. `MaxSourceLength`: 3,734, below it `SourceLengthExceeded`. `MaxModuleCount`, `MaxModuleDepth` and `MaxDiagnosticCount`: 1, the smallest supported setting for each.
- **Cancellation.** A live token on both run options changes no outcome, ledger, bound or charge count on any arm. A token cancelled when the second materialization starts, or at its first, middle or last settlement charge, ends every arm in `OperationCanceledException` carrying the run's token, never in a refusal. On the refused 22-link program the same holds up to the last charge the bound admits.
- **Determinism.** Every program of the two corpora and of the 429 was run twice on today's route, with identical outcomes, ledgers and bounds.

### What this means for the decision

- **Current policy.** Nothing changes. The shipped shortcut keeps its class and every other module is walked. That policy already makes a literal row or a root open, which contribute nothing to any seed (Q2), decide whether such a branch is accepted.
- **The charge reference.** "A later selection may pay for settlement over the classified view alone" is no longer a question of two or three units. Under either answer some program changes between accepted and refused: adopting the direct shortcut or A2 for the class accepts the 22-link program that is refused today, and withdrawing the shipped shortcut would refuse the one that is accepted today. No program was found that a candidate refuses and today's route accepts, and none was ruled out.
- **Held-only retention.** Unchanged and separate. The direct shortcut reaches the same charge as A2 here and retains nothing for a module a branch only holds; A2 retains its whole summary (3,100 KiB at 4,000 members, measured on November 27).
- **A third way.** Keeping the two views apart in the summary memo, or binding a contextual hit's references by the view that was asked for, would remove the extra membership at its source and with it this difference, for every module shape. It is the proposal listed under On owner approval, and it changes the same charge. Both were built and compared on December 1 ([Views](#the-views-kept-apart-or-a-hit-bound-to-the-requested-view-december-1-2026)).

`CompletedProviderSummaryTests.WalkingTheResolvedView_CostsEveryLaterReaderOneFootprintMembership` pins the mechanism on production code at sizes that cost a few thousand frames: equal frames with fifteen owners, and with sixteen more frames on every walked route, growing faster than the chain while the skipped route's grow by a constant per link.

### Limits of this experiment

- The November 30 script checks three controls on the unmodified library. The December 1 slow test covers both adjacent lengths for each of the three root shapes and checks per-module fetches. [The public boundary in the slow tier](#the-public-boundary-in-the-slow-tier)
- The mechanism was read from the code and confirmed by the owner-count and counter measurements. It was not proved to be the only remaining difference. Thirteen holders and eleven modules is a small space.
- One machine, deterministic counters. No allocation, latency or concurrency was measured.
- The adjacent-bound table uses a scratch seam, because no supported setting moves the work bound. The admitted-bound results use none.
- A token cancelled at the very charge the bound refuses ended in cancellation on every walked arm. That result was recorded and not required: a frame's charge observes no token.

## The views kept apart, or a hit bound to the requested view (December 1, 2026)

**Question.** The limits experiment traced what still differs to one footprint membership: the summary memo answers a later exact read of the classified view C with the entry that the walk of the resolved view R computed at the same facts and scope key, and that entry's reference is bound by R's node. The brief named two ways to remove it at its source. Does either remove the membership, what does it do at the known boundary, does it ever charge or refuse more than today's route, and what does it keep?

**Result on the production baseline `1f2f60b8`.** Both memos removed the extra off-chain membership in the measured boundary cases on the shipped route, the forced walk and the reference without sharing.

- **The charge.** Every route then charges what the skipped routes charge: inside sixteen owners the walked route's 11,412 units become 8,608, and the 22-link selection that today's route refuses at its work bound is accepted after 13,518 units, as under the direct shortcut and A2. Walking the resolved view and the share stop mattering to the charge: the forced walk and the reference agree with the shared route in every measured program.
- **Public outcomes and ledgers.** Over 3,946 corpus programs on eleven arms, public outcomes, downloads and every ledger field other than work agree with today's route. The two candidate memos and the direct shortcut reduce work on the same 18 programs. The unmodified forced walk and reference charge more on nine no-row controls. Over the 3,517 hand and conformance programs, Apart and Bind with Q1's oracles also match production's materializations with their diagnostics and its exposure metadata. Outside the class of Q2, where the direct shortcut and A2 do not apply, the memos still lower the charge.
- **How Bind is built matters.** In 35 hand-corpus programs, fresh copies cost one extra settlement frame and one unit of work. Preserving seed identity avoids that increase. All 35 completed under the admitted bound. Apart, the identity-preserving Bind, the direct shortcut and A2 charged no program more and refused none that today's route accepts, in the 3,946 corpus programs and in 4,320 generated ones.
- **Keeping, work and retention.** Bind stages the same completed summaries as production in the measured programs. Apart also keeps the classified summary at a member read of a module with rows or opens, as today's route does for a module without them. Neither removes the walk of the resolved view, so a branch that holds such a module still pays its width at every selection; the direct shortcut and A2 remove that walk. Rebuilt from current source, the held-only measurement of November 27 holds: at 4,000 members today's route allocates 47,498 KiB at every later selection of a branch that only holds the module, the direct shortcut 137 KiB and retains nothing, and A2 55,357 KiB once, then 138 KiB, retaining its whole summary (2,940 KiB). The memos allocate there what today's route allocates.

### The two memos

Both were built into the Q1 scratch build (`ViewProbe.cs`, routed by `instrument.py` through every contextual read and write of `GetAlgorithmSummary`) beside production's memo, and each combines with every route and share mode.

- **Apart.** A contextual entry answers only the body it was computed for: the memo is keyed by facts, scope key and body. The resolved walk and the classified exact read never share an entry.
- **Bind.** Production's entries. A hit computed for one view of a registered module and requested for the other is answered with every owner it names, the bound owners of its references and the qualifying owners of its owner-qualified parameters, replaced through the occurrence map of that module's pair (Q1's structural pairing, `Q1ViewsOf`). Each stored summary and seed is rebound once per pair and direction, so the rebound copies hold their parts as the stored ones do. Two weaker forms are controls: the union of every pair's map, and fresh copies at every hit.

A keep window sees the stored entry in every mode, so what a window counts as reuse is production's. No eligibility condition, splice charge or summary rule of production was changed. Every arm runs through `KatLangEngine.RunAsync`: the five arms of the limits experiment, and Apart and Bind each on today's route (`apart`, `bind`), on the forced walk (`apart-forced`, `bind-forced`) and in the reference mode without the share (`apart-reference`, `bind-reference`).

### The membership disappears

The heavy program of the limits experiment at 12 links, second selection: whole work, and what its settlements read (footprint overflows / off-chain owners).

| Nested owners | today, forced walk, reference | direct, redirect | all six memo arms |
| --- | --- | --- | --- |
| 13 to 15 | 7,264 · 7,695 · 8,143 (0 / 1) | the same (0 / 0) | the same (0 / 0) |
| 16 | 11,412 (466 / 1) | 8,608 (0 / 0) | 8,608 (0 / 0) |
| 17 | 13,296 (699 / 1) | 11,894 (466 / 0) | 11,894 (466 / 0) |
| 18 | 15,197 (932 / 1) | 13,795 (699 / 0) | 13,795 (699 / 0) |

The off-chain owner is the classified `FB`, which the resolved seed's reference does not bind. With either memo the reference is bound by the classified node, the membership is present and self-bound, and no settlement outgrows the footprint at sixteen owners (1,315 settlement charges in the run against 4,119). From seventeen owners every arm overflows on the program's own owners, and the memos stay with the skipped routes.

### Acceptance at the known boundary

Second selection, sixteen owners, under the admitted bound. "Refused" is `StaticStructureLimitExceeded` at the work bound, stopped at a settlement frame.

| Module, links | today | forced walk, reference | direct, redirect | all six memo arms |
| --- | --- | --- | --- | --- |
| literal row, 20 / 21 | 148,890 / 233,747 | the same | 12,536 / 13,027 | 12,536 / 13,027 |
| literal row, 22 / 23 | refused / refused | refused / refused | 13,518 / 14,009 | 13,518 / 14,009 |
| no opens or rows, 21 / 22 | 13,027 / 13,518 | 233,747 / refused | 13,027 / 13,518 | 13,027 / 13,518 |
| root open, 21 / 22 | 233,747 / refused | the same | 13,027 / 13,518 | 13,027 / 13,518 |

With the refused ledger's bound lifted the walked arms are charged 4,051,100 units at 22 links and 6,548,008 at 23. On completing each selection every arm has the same adapter work, metadata, peak storage and storage. The memos accept the module without opens or rows on the forced walk and in the reference mode, which are refused without a memo.

### Corpus results and memo comparisons

- **The hand corpus** (Q1's 2,324 programs and nine witnesses) and **the conformance corpus** (1,184 programs): every arm equals today's route in outcome, materializations, every ledger field and downloads. Today's route met 1,094 and 182 off-chain owners there, the forced walk and the reference 1,243 and 182, the direct shortcut and A2 229 and 14, the memo arms 0 and 14. The 14 are off-chain owners of their own: no view is involved.
- **The 429 owner-sensitive programs** of the limits experiment: every memo arm charges less than today's route in the 18 sixteen-owner chains and the same elsewhere, exactly the direct shortcut's and A2's charge in all 286 programs of the class. Footprint overflows over the corpus: 4,890 today, 5,514 on the forced walk and in the reference mode, 3,642 on every candidate.
- **Outside the class.** For a module with a general output row the direct shortcut and A2 do not apply and charge what today's route charges; the memos do apply. Inside sixteen owners, `opposite/minimal/row/16/chain-first` costs each later selection 5,512 units on today's route and 5,404 with either memo.
- **The memo census.** In live runs, production answered an exact request for a classified body with the resolved view's entry 28,842 times over the hand corpus and 3,921 times over the conformance corpus. Every hit across bodies was such a pair. Under Apart such a request misses and computes the classified body. With Q1's oracles switched on, production's live exact reads of classified bodies returned resolved-owned seeds 17,703 times over the hand corpus, Apart's and Bind's never. Each of Bind's 187,783 and 39,495 rebound hits equalled the requested body's own summary from a fresh memo without the share: names, qualified parameters by owner identity, and references in order with their origins, paths, selections and bound owners. Every oracle run matched a production run in outcome, materializations, exposure metadata, downloads and ledgers.

### The opposite direction

- **Fresh copies charge more.** Bind with fresh copies at every hit charges each later selection one settlement frame and one unit of work more than today's route in 35 hand-corpus programs, every one a module that holds a nested class module. The reduced witness (`witness/fresh-copy-bind`) charges 151 units at its second selection on today's route, the memos, the direct shortcut and A2, and 152 with fresh copies:

  ```
  lib:    T4 = load('…/litmod.kat')     litmod: public FB(x) = {
          public F0(x) = T4.FB(x)                   Inner = {
          public F1(x) = T4.FB(x)                       public Y = x
          7                                         }
                                                    Inner.Y
  branch: L = load('…/lib.kat')                 }
          L.F0(n) + L.F1(n)                     7
  ```

  The rebound content is the requested view's own, and the oracle compares content. Exposure settlement keeps its per-part results by the part object (SEED PARTS, QUALIFIED SEED PARTS, PATH PARTS), so a part that two rebound summaries hold as two copies is settled twice. Rebinding each stored seed once avoided that extra charge in the measured programs. A union of every pair's map with that discipline charged what today's route charges in every hand-corpus program.
- **No other candidate charged more.** Apart, the identity-preserving Bind, the direct shortcut and A2 never charged more and never refused where today's route accepts, in the 3,946 corpus programs on eleven arms, in a generated family of 1,320 programs and in a random family of 3,000. The generated family puts the limits corpus's eleven modules under four roots (no opens or rows, a literal row, a root open, a general row) and reads them inside 0, 1, 15, 16 or 17 owners in six placements: one read, the first, the last or every link of a branching chain, two chains, a recursive component. The random family (seed 20261201) draws a module, a root, 0 to 18 owners, a chain of 1 to 9 links, a component or a single read, and read arguments from the link's parameter, a constant or an owner's parameter. The memos charged less than today's route in 171 and 56 of them, the direct shortcut and A2 in 120 and 37.
- **What the negative search does not cover.** It is a finite set of shapes, with at most eighteen owners and four selections, chains of at most nine links outside the heavy program, and modules of at most a few members outside Q1's `wide`. It compares deterministic counters on one machine. Settlements kept by footprint rather than exact owners, and summaries kept and adopted where today's route computed them, are the mechanisms through which a memo could charge more elsewhere. They were exercised only as far as these families reach. Nothing here is a proof.

### Keeping, work and retention

- **What is kept.** Bind stages the same completed summaries as production. Its keep windows still read the resolved view's entries (1,541 staged summaries over the hand corpus and 417 over the conformance corpus, today's counts). Apart's windows do not: a member read of a module with rows or opens keeps the classified summary, as today's route does for a module without them (6,889 and 1,479 staged; 10,750 and 2,255 adoptions against today's 2,281 and 814; the direct shortcut stages 5,416 and 1,479). Under Apart a request that production answers with the resolved view's entry computes the classified body instead.
- **The work.** No memo removes the walk of the resolved view: a branch that holds a module with rows or opens evaluates its width at every later selection under either memo, as today.

**The rebuilt measurement** (`probe/Retention.cs`). Six branches each open `tiny` and hold `L = load('lib')` of a module with 250, 1,000 or 4,000 members `public F_i(x) = Helper(x) + i`. A held-only branch returns `W(n)`; a member-read branch adds `L.F_i(n)` for a member of its own. The first selection completes the module and first publishes it. Each configuration runs in its own Release process twice, and the second round is measured: the KiB allocated on the materializing thread at each selection, and after the last one the heap the program holds (live heap after clearing process-wide probe roots, with the program alive, minus the same with it released). The harness also collects with the probe roots still live and prints their incremental heap, including Bind's scratch occurrence maps. The counters come from a second process with traversal observations attached. 4,000 members, a module with a literal row:

| Arm | First publication (held-only) | Held-only: first later / each later selection | Held | Member read: first later / each later selection | Held |
| --- | --- | --- | --- | --- | --- |
| today | 212,880 | 47,498 / 47,497–47,499 | – | 61,740 / 60,271–61,741 | – |
| direct | 211,297 | 137 / 136–137 | 0 | 76,944 / 355–357 | +5,568 |
| A2 | 211,386 | 55,357 / 138–139 | +2,940 | 76,946 / 355–357 | +5,568 |
| Apart | 212,958 | 47,558 / 47,558 | 0 | 121,983 / 47,478–47,602 | +5,568 |
| Bind | 213,157 | 47,768 / 47,767–47,769 | 0 | 81,585 / 78,024–78,275 | +93 |

"Held" is the heap held by the program against today's route in the same configuration. Member evaluations per later selection (the checked counters): held-only, 4,002 today and under either memo, 1 under the direct shortcut, 4,002 then 1 under A2; member read, 8,003 today and under Bind, 8,003 then 1 under the direct shortcut and A2, and 12,004 then 4,002 under Apart, which walks the resolved view, computes the classified one and keeps it at the first later selection. Bind copies every rebound summary and seed, so its later member reads allocate about 27% more than today's. The held-only allocation differences for Apart and Bind are within the observed process noise. The held-heap delta excludes process-wide probe roots and cannot price a production occurrence map.

- **Across widths** (250 / 1,000 / 4,000 members): today's route allocates 3,185 / 12,496 / 47,498 KiB at each later held-only selection; A2 retains 187 / 756 / 2,940 KiB for a held-only branch; a kept member-read module (direct shortcut, A2, Apart, and today's module without opens or rows) holds 355 / 1,434 / 5,568 KiB; Apart's later member reads allocate 3,233 / 12,565 / 47,600 KiB against today's 4,145 / 16,279 / 61,741 and the direct shortcut's 185 / 223 / 355.
- **Outside the class.** With the general row `F0(3)` the direct shortcut and the bounded redirect do not apply; A2 for every row (the form the November 27 figures measured) retains 2,940 KiB for a held-only branch at 4,000 members.
- **Against the November 27 record:** 47,498 against 47,781 KiB per later held-only selection, A2's held-only retention 2,940 against 3,100.4 KiB (756 against about 796 at 1,000 members), 61,740 against 61,760 KiB per later member read, A2's keeping selection 76,946 against 77,216 KiB, and today's three kept entries of the module without opens or rows 1,434 / 5,568 against 1,438 / 5,585 KiB.
- **Noise.** Identical work differs by up to 3% between processes and selections: on the general-row module, today's route allocated 48,657–48,908 KiB per later held-only selection and the direct arm, which does not apply there, 47,499–47,501. Live-heap differences between processes follow the held column within about 80 KiB, except under Bind (1,620 KiB live against 93 held for a member read), where the process keeps memory after the program is released. These are single-machine allocations and heaps; nothing was timed.

### The public boundary in the slow tier

The nightly and release theory `CompletedProviderSummaryTests.ALaterSelectionInsideSixteenOwners_IsRefusedAtTwentyTwoLinks_OnlyWhereTheResolvedViewIsWalked` exercises all six combinations of the two adjacent lengths and the three root shapes from the limits experiment. On the shipped library a literal row and a root open both succeed at 21 links and report the work bound at the final call at 22. A plain module succeeds at both lengths. Each case checks that the host downloads the module once and its open target once when present. The tracked reproduction at `3aac3cff` checks three of these cases on the shipped library and uses a scratch build for its root-open comparison. The fast theory `ALaterSelectionInsideSixteenOwners_IsAcceptedOnEitherSideOfTheRefusal` retains the adjacent accepted controls, alongside the existing footprint mechanism test.

### What this means for the decisions

- **The charge reference.** Both memos apply to contextual hits regardless of root shape. The shipped route, forced walk and reference agreed on charge for each memo wherever all three were compared. In every measured program it accepted what the direct shortcut and A2 accept. Keeping today's reference rules both memos out. Bind in production would need the occurrence map at retargeting and once-only rebinding; Apart needs neither and computes the classified view where production reuses the resolved one.
- **Retention.** Bind staged the same completed summaries as production. Its separate occurrence maps and rebound copies still cost memory. Apart keeps a module's classified summary at its member reads whether or not the module has rows or opens, which the shipped shortcut already does for modules without them, and nothing for a branch that only holds the module. The direct shortcut keeps nothing for a held-only branch, A2 its whole summary.
- **The work.** No memo removes the resolved walk. A branch that holds a module with rows or opens still evaluates its width at every selection, as today. That saving is the direct shortcut's or A2's, and it waits on the charge reference too.

### Limits of this experiment

- Both memos are scratch builds compared through the public engine and Q1's oracles. A production design would key Apart's memo or carry Bind's occurrence map through retargeting, and its window and keep rules would need the share's isolation and verification evidence again.
- The occurrence map is the structural pairing Q1 checked. In live runs 1,071 hits of the hand corpus belonged to two registered pairs (a nested module); there the union of the maps charged what the pair's own map charged.
- Footprint overflows and off-chain owners are probe counters on the settlement's own membership reads, not traversal observations of the library.
- The opposite-direction search is the finite one above.
- The compatibility runs cover the six classes listed under Compatibility evidence; the rest of the suite was not run against either memo.

## Compatibility evidence

The investigation built each scratch alternative into the test project through an MSBuild targets override. The original runs covered six classes (509 tests each): `CompletedProviderSummaryTests`, `CompletedModuleSpliceTests`, `DeferredInlineOpenTargetExposureTests`, `DeferredAttemptCacheRetentionTests`, `DeferredMaterializationCancellationTests` and `DeferredRegionSourceAccountingTests`. Under A2 and strict A1, 502 passed. Seven deliberately pin the current policy's cost and failed under each alternative. The review extended the alternating-URL cases to four selections of each module and added a post-refusal publication assertion.

| Test | Pins | A2 | A1 strict |
| --- | --- | :-: | :-: |
| `BranchOwnedModuleWithOutputOrOpens_SummarizesBothViewsAtEverySelection_AndKeepsNothing` (5 layouts) | both views walked at every selection, nothing kept | flips | flips |
| `BranchOwnedModuleWithOpensOrOutput_UsesTheOrdinaryOutputSummary` (2) | every selection evaluates at least the width | flips | flips |
| `OutputSeedWitnesses_AreTheSameWithAndWithoutTheShare` (16 witnesses) | values, exposure metadata and downloads equal shared, verified and unshared | – | – |
| `TheResolvedAndTheClassifiedView_SummarizeAlikeUnderDifferentOwners_AndOneMemoMixesThem` (7 module shapes) | the pair's identity facts; empty output seeds and equal member seeds under different owner objects in independent memos; the two memo controls | – | – |
| `WalkingTheResolvedView_CostsALaterExactReadItsSettlementReuse` | two more settlement frames at a later selection wherever the resolved view was walked; equal values and exposure metadata | flips for the literal row | unexamined |
| `AttemptsHoldingAModuleWithAnOutputRow_PublishNothingWhenRefusedOrCancelled` | refused and cancelled attempts publish nothing; reference diagnostics | – | – |
| `ABranchThatCompletesAModule_KeepsNothingOfItsOwn_AndTheNextSelectionKeeps` | today's first-publication policy | – | – (flips under B) |
| Other compatibility cases, including `AdoptedSummaries_AreTheOnesEachMaterializationWouldCompute` | corpus equality, isolation, census, cancellation | – | – |

The direct shortcut was built into the test project the same way on November 29, 2026, as a change of the shortcut's shape condition alone. Of the 272 tests of `CompletedProviderSummaryTests`, 252 passed and 20 pin today's route:

| Test | Pins | Direct shortcut |
| --- | --- | :-: |
| `AModuleWithOpensOrALiteralRow_IsStillWalked_AndALaterReadPaysTheReferencesFrames` (eight class shapes and a call row) | the reference's frames in every mode at each selection, the module's summary never kept, two frames more than the module the shipped shortcut skips | flips for the eight class shapes: 8 frames against the reference's 10 |
| `ABranchThatOnlyHoldsAModuleWithOpensOrALiteralRow_PaysItsWidthAtEverySelection_AndKeepsNothing` (seven class shapes) | a held-only branch evaluates at least the width at every later selection and keeps nothing | flips |
| `ABranchThatOnlyHoldsAModuleWithNoOpensOrRows_DoesNoWorkInItsWidth_AndKeepsNothing` | the shipped shortcut's control: no work in the width, nothing kept or published | – |
| `BranchOwnedModuleWithOutputOrOpens_SummarizesBothViewsAtEverySelection_AndKeepsNothing` | both views walked at every selection, nothing kept | flips for the three layouts with opens |
| `BranchOwnedModuleWithOpensOrOutput_UsesTheOrdinaryOutputSummary` | every selection evaluates at least the width | flips with opens |
| `WalkingTheResolvedView_CostsALaterExactReadItsSettlementReuse` | two more settlement frames wherever the resolved view was walked | flips for the literal row |
| `OutputSeedWitnesses_AreTheSameWithAndWithoutTheShare`, the corpus in the verifying mode and every other test | values, exposure metadata, downloads, isolation | – |

Both tables are those of their dates. Since the absence record the frame expectations of `WalkingTheResolvedView_CostsALaterExactReadItsSettlementReuse` and of `AModuleWithOpensOrALiteralRow_IsStillWalked_AndALaterReadPaysTheReferencesFrames` are zero and hold on either route. The second test's member-evaluation and kept-summary assertions still pin today's walk. `WalkingTheResolvedView_CostsEveryLaterReaderOneFootprintMembership` (November 30) pins what remains of the charge: inside sixteen owners every walked route, the literal row's included, takes more frames than the skipped one. Its literal-row expectations would flip under A2 and under the direct shortcut. That follows from the experiment's arms, which take the skipped route's charge there. Neither alternative was built into the test project for this test.

The two memos of December 1, 2026 were built into the test project the same way, in a scratch copy of the tracked tree with the experiment's instrumented library and the memo chosen by the environment variable `Q1_MEMO` (`reproduce.ps1 -Compatibility`). The six classes above (545 tests, the slow test of December 1 included) all pass on that build with production's memo.

| Test | Pins | Apart | Bind |
| --- | --- | :-: | :-: |
| `WalkingTheResolvedView_CostsEveryLaterReaderOneFootprintMembership` | inside sixteen owners every walked route takes more frames than the skipped one | flips (6 links: 491 frames on both) | flips |
| `ALaterSelectionInsideSixteenOwners_IsRefusedAtTwentyTwoLinks_OnlyWhereTheResolvedViewIsWalked`, the two refused rows | the 22-link refusal with a literal row or a root open | flips (accepted) | flips (accepted) |
| `TheResolvedAndTheClassifiedView_SummarizeAlikeUnderDifferentOwners_AndOneMemoMixesThem` (7 shapes) | a memo that summarized the resolved view answers the classified request with that summary | flips | – |
| `BranchOwnedModuleWithOutputOrOpens_SummarizesBothViewsAtEverySelection_AndKeepsNothing` (5 layouts) | nothing kept for a module with an output row or opens | flips (2 kept) | – |
| `AModuleWithOpensOrALiteralRow_IsStillWalked_AndALaterReadPaysTheReferencesFrames` (9 shapes) | the walked module's summary is never kept | flips | – |
| Every other test of the six classes | | – | – |

Bind leaves the memo controls of `TheResolvedAndTheClassifiedView_…` green because their hand-built memos carry no loader registry, from which the scratch Bind takes its occurrence map. A production Bind that carries the map with the views would meet those controls as well.

The sharing-disabled witnesses compare values, exposure metadata of materialized bodies and total fetch counts. Distinct URLs serving identical text exercise declaration separation, and two modules opening different providers of `Z` make selection observable in the result. In the measured programs the settled output was always empty, so these end-to-end observations cannot distinguish exact reuse from returning an empty seed. The current verifier checks adopted entries. It does not compare the substituted root with an independent original walk. The Q1 comparison supplied that walk in a scratch build. The mode comparisons of these tests cover values, exposure metadata and downloads. They do not compare settlement frames, which already differ between the shared modes and the reference mode where the empty shortcut applies. Strict A1's experimental second store also needs its own publication and rollback observation.

## On owner approval

- **The charge reference.** Decide whether a later selection may pay for settlement over the classified view alone. The current policy charged two or three extra units in the November 29 witnesses and charges none there since the absence record. What it still costs is one footprint membership, and with it, inside sixteen owners, the footprint: at its admitted work bound a selection is refused that the classified view alone would settle in a few thousand units ([Limits](#limits-whether-the-charge-can-decide-a-refusal-november-30-2026)). The shipped shortcut already charges its own class the lower amount, so the choice is between two references that both exist in production today, and either choice changes which programs are accepted. Under the current contract, keep the ordinary R fallback for those shapes. The direct shortcut for the bounded class waits on this decision and on no other: it retains nothing for a held module. If the charge may change, extend the shape condition of the shipped shortcut with the identity conditions of Q1's boundary and update the five pins listed under Compatibility evidence and the literal-row expectations of `WalkingTheResolvedView_CostsEveryLaterReaderOneFootprintMembership`.
- **A2.** Accept the whole-summary retention cost for held-only branches before approving a redirect. Limit it to the bounded class of Q2 and to dependencies whose occurrences and provider selections can be justified under Q1. Decide eligibility before C is requested in the live memo. Keep other shapes on the existing path. Test cheap eligibility conditions before computing a context (the prototype added about 0.3% to the plain layout's keeping selection). After a policy change, update the seven cost pins, the literal-row expectations of `WalkingTheResolvedView_CostsALaterExactReadItsSettlementReuse`, the rule, the alignment manifest and the class remarks. Extending the class to general rows needs a proof that their root seeds are empty or carry no differing owner.
- **Independent of A2.** The memo keys a contextual result by facts and scope, so a context-dependent resolved result can satisfy an exact classified request at the same facts and key, including in reference mode. Keeping the two views apart in the memo would remove the difference at its source. It changes the same charge, and it is a separate proposal. Both of its forms were measured on December 1 ([Views](#the-views-kept-apart-or-a-hit-bound-to-the-requested-view-december-1-2026)). Approving either approves the classified view as the charge reference for every module shape. Apart keeps the classified summary at member reads of modules with rows or opens, which needs the retention decision too; Bind needs an occurrence map carried through retargeting and must rebind each stored seed once. Neither removes the walk of the resolved view. After a change, update the pins listed under Compatibility evidence.
- **B, if approved later:** build the R→C node mapping during `RetargetTree`, stage both stored forms with the attempt, and pin its first-selection cost and its retention.
- A production change touches exposure and caching, so it is V3 on the final tree: one fast-tier .NET phase, one `Tier=Slow` run of the classes AGENTS.md names for exposure and deferred branches and for run caches and identity-keyed stores, and all seven Lean targets.

## Verification of this decision brief

The experiment affects the decision material, the scratch reproduction and focused tests (V1). Build the core and CLI test projects and use `dotnet test <project> --no-build --filter` with the following filters. Check the final diff and whitespace, including new experiment files.

- Core fast tests use `Tier!=Slow&(FullyQualifiedName~KatLang.Tests.CompletedProviderSummaryTests.|FullyQualifiedName~KatLang.Tests.Infrastructure.SlowTierInventoryTests.|FullyQualifiedName~KatLang.Tests.LanguageSpec.MaintainedDocumentationConsistencyTests.|FullyQualifiedName~SignatureSelectionReviewRegressionTests.ALaterUnit_ProjectsBelowAnEarlierUnitsReach_AndEarlierKeysReadItsFacts)`.
- Core slow tests use `Tier=Slow&FullyQualifiedName~KatLang.Tests.CompletedProviderSummaryTests.`.
- CLI tests use `FullyQualifiedName~CliApplicationTests.MaintainedDocs_NeverNameTheRemovedSeedSpelling`.

The November 27 measurements, probes, prototype sources and test logs were written to `artifacts/validation/outseed/`, an ignored directory of the checkout the investigation ran in. **That archive is not available, and its location could not be established** (checked November 30, 2026 on MODA, the machine of the Q1, direct-shortcut and limits work). No directory of that name exists on either of its drives. The artifacts cleanup of November 27 did not move it: its ledger (`artifacts/cleanup-2026-11-27/moved-files.csv`) has no such path, and it ran fourteen hours before this brief was first committed. The task that produced the measurements (shared report `947714d8f1414f17b0f0029e540562c4`) is not in the machine's task store, and no Claude Code or Codex session log of that day on the machine mentions the directory. The allocation, retention and traversal figures of the sections dated November 27 therefore stand on this brief's own record of them and can be measured again only by rebuilding the harness. What can be reproduced from the checkout is the Q1, direct-shortcut and limits experiments below and the tracked tests. On December 1 the held-only and member-read measurement was rebuilt from current source in the experiment's probe (`-Retention` below; [Keeping, work and retention](#keeping-work-and-retention)). The A1 prototype and the paired counters harness were not rebuilt. Later evidence on MODA is in the ignored directories `artifacts/validation/outseed-q1/`, `outseed-direct/`, `outseed-review-20261129T023536Z/` and `outseed-limits-20261130/`.

The paired reviewer run of November 27 used `HARNESS_SHARE=Shared` and `Unshared` in separate Release processes: `dotnet KatLang.Benchmarks.dll <alloc|counters> <report-prop|report-prop-out|owned-open> <1000|4000> 4 2`. The held-only run used `retained` with `held-only-out` and `held-only-open`. Its `review/commands.log` recorded the exact invocations and library fingerprints. These are single-machine allocations and live-heap comparisons. No latency measurement or formal equivalence proof was performed.

**Reproduce the November 29 Q1 measurements with the script and library in `5be755da`.** The measured production baseline was `461bb33c`. Its successor contains the reproduction script. From the checkout root run `pwsh -NoProfile -File docs/design/experiments/completed-module-q1/reproduce.ps1 -Repository .` with Python 3 and the SDK in `global.json`. The script copies the current library sources to a new temporary directory, verifies each instrumentation anchor, builds the probe and runs the minimal witness and both corpora. It prints the directory containing the full build, witness, core and conformance logs. Add `-WitnessOnly` to reproduce the 368/366 difference alone. The experiment is separate from the shipped library. The Q2 report and inputs are archived under task `9fc0b208713a4a30af0ec67254956280`. [Reproduction script](experiments/completed-module-q1/reproduce.ps1)

**Reproduce the November 29 direct shortcut with the script and library in `e8a60be7`.** The measured production baseline was `5be755da`. Add `-Direct` to the same command. After the minimal witness the script runs only the direct routes: the smallest counterexample (213 and 211), both corpora against today's route, the reference and the verifying mode, and the counters at 24 and 240 members. Two additional controls exercise a lone empty sequence and a dotted open on the same reduced owner-sensitive program. The probe repeats eligible requests in a separate memo with an open keep window and checks that they compute a summary and stage nothing. It checks the 41 and 33 ledger differences, the absence of any other difference, and the sixteen layouts whose last selection no longer depends on the width.

**The script follows the library it copies.** It instruments the current sources, so its expectations are those of the commit it is run at. The figures of November 29 (368 against 366, 213 against 211, the 40 and 41 differing programs) reproduce with the script of the commits named above. With this revision of the script and the production library at `3517aac1`, the default run and `-Direct` check that no route differs in any ledger field.

**Reproduce the limits experiment from the revision containing this section** (production baseline `3517aac19162d54818fcd373c0a102e95c5272f5`). Add `-Limits` to the same command (about fifteen minutes). After the minimal witness the script runs the five arms through the public engine: both corpora (no difference), the 429 owner-sensitive programs (work differs under the sixteen-owner chain only), the owner counts 13 to 18, the chain lengths 20 to 23 for the module with the literal row and for the module without it and 21 to 22 for one with a root open, the adjacent replaced bounds at 21 links and for the minimal witness, every supported source-processing limit at 12 links, the adjacent host-envelope settings at 22 links, and cancellation on an accepted and on the refused program. It then exports the three boundary programs as files and runs them on an uninstrumented copy of the library through `KatLangEngine.RunAsync` alone (`public-check/`). It fails when a figure of the Limits section does not reproduce. The probe's `limits-detail <program> <materialization>` prints one selection's traversal counters per arm in evaluation order, and `limits-list heavy/<root>[+inside][@owners]/<links>/<padding>` prints a program.

**Replay the six historical cases.** From the revision containing this section, run the same script with `-Repository . -SixAt e58d2ae4`, then with `-Repository . -SixAt 30b9149c`. It reads each pinned library tree from Git into a temporary directory and compares each named case on the shipped, forced-walk and unshared routes. Before the change, `nestedliteral/none/root-also` also differs on the first selection because the root has already loaded the module. After the change every delta is zero.

**Reproduce the view-specific memo experiment and the rebuilt measurement from the revision containing the section of December 1** (production baseline `1f2f60b894c70977f0965245a0bc911a68468bd9`). Add `-Views` to the same command (about twenty minutes). After the minimal witness the script runs the eleven arms through the public engine: the owner counts 13 to 18, the chain lengths 21 and 22 for the module with the literal row and for the module without opens or rows, the hand, conformance and owner-sensitive corpora, the Bind variants over the hand corpus and the fresh-copy witness, the generated and random opposite-direction families, and the memo census and Q1's oracles under each memo. It checks the boundary outcomes and charges, corpus comparisons, census and oracle results. `views-detail <program> [materialization]` prints one selection's counters per arm with the probe's footprint counts, `views-program <name>` runs one program on every arm, `views-files <directory> [arms]` runs programs kept as files, and `views-list opposite/…` or `views-list random/<seed>/<index>` prints a generated program and its modules. `views-list witness/fresh-copy-bind` prints the reduced witness with both modules. Add `-Retention` instead (about ten minutes) for the rebuilt allocation and retained-heap matrix: every arm, the four module roots and both holders at 250, 1,000 and 4,000 members, one child process per configuration for allocation and heap and another for the counters. It checks the counters; allocation and heap are printed. Add `-Compatibility` for the six-class compatibility check. Those runs built the test project against the same instrumented library in a scratch copy of the checkout and selected the memo with the environment variable `Q1_MEMO` (`Production`, `Apart` or `Bind`).

The production-code tests cover all four admitted literal kinds, the two memo-priming controls, the frames of a walked and a skipped resolved view (equal for the second read of Q1's witness, unequal inside sixteen owners), and, for every shape of the class, the reference's frames on today's route and a held-only branch's cost at two widths.
