# Naming the module behind a module elaboration error · December 2026

**Decided 2026-12-21.** The owner chose option (c), structured origin, under [MOD-11](../constitution/constitution.md#law-mod-11). Section 5's declaration-token index now supplies the innermost URL to all elaboration reports, including delayed checks and materialization inside an imported family. The two `rate` cases now name `shared.kat` and `valid.kat` respectively in both text and `RelatedModule`. Elaboration retains no module positions. The [companion decision](malformed-source-loading-owner-decision-brief-2026-12.md#2-what-should-the-module-diagnostic-contain) covers syntax. The assessment below records the earlier behavior, proposals and costs.

**Historical baseline.** A module can parse and still fail elaboration, for example with `F() = missing`. Its `UndeclaredIdentifier` then appears at the first import site the front end reaches in the importing document. The message gives neither the module's URL nor a position in it. With a nested or shared import, that site can belong to a different, valid module. The smallest reliable fix is to name the **innermost module's canonical URL** in the message. For the closed-list check, prefix its existing message with `[while loading <url>]`. The loader would associate the module root’s declaration token with its canonical URL. The proposed prefix identifies the two modules in this example. The code, count, order and caller-relative primary span stay the same, as do the public API, the AST shape, the coordinate space and the fetch policy. Changing the message text is an owner decision, like D-B in the [malformed-source brief](malformed-source-loading-owner-decision-brief-2026-12.md). The front end retains nothing from which a module position could be recovered. A position would need new retained metadata and a decision on the coordinate contract. Observations use `main` at `fc71146f`.

## 1. A reproducible example

With a deterministic in-memory downloader, two modules contain the same declaration `Scaled() = rate * 10`. Only the module that declares `rate` is valid.

| Module | Text |
| --- | --- |
| `valid.kat` | `public Shared = load('https://modules.example/shared.kat')` · `rate = 3` · `Scaled() = rate * 10` · `public Value = Scaled()` |
| `shared.kat` | `Scaled() = rate * 10` · `public Value = 1` |
| `twin.kat` / `faulty.kat` | as above without the nested import, with `public Value = 2` in `faulty.kat` |
| `elab.kat` | `F() = missing` · `public Value = 10` · `Value` (the module of the malformed-source brief) |

```katlang
Lib = load('https://modules.example/valid.kat')
S = load('https://modules.example/shared.kat')
Lib.Value + S.Value + Probe()
```

Both async surfaces request `valid` and then `shared` once, report one `UndeclaredIdentifier` at **1:1–1:4**, and evaluate nothing. That span is `Lib`, the holder of the valid module. The message is *“Identifier 'rate' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list.”* followed by the closed-list remedy. The document's own import of the faulty module, `S` on line 2, gets no report. In `valid.kat` the user finds `Scaled() = rate * 10` directly below `rate = 3`, so the reported site shows no fault. Parsing `shared.kat` as a document reports the error at its own **1:12–1:16**, while `twin.kat`, with the same declaration, parses cleanly.

| Document (`Probe()` after the imports) | Requests | `ParseAsync` and `RunAsync` |
| --- | --- | --- |
| `M = load(elab)` | elab | `UndeclaredIdentifier` 1:1–1:2 (`M`), `ParseFailure`; the malformed-source brief's direct case |
| `open 'elab'` | elab | the same code at the URL literal, 1:6–1:40 |
| `Twin = load(twin)`, `Faulty = load(faulty)` | twin, faulty | 2:1–2:7: the faulty module's own holder |
| `Lib = load(valid)`, `S = load(shared)` | valid, shared | 1:1–1:4: the valid module's holder |
| `S = load(shared)`, `Lib = load(valid)` | shared, valid | 1:1–1:2: the order alone moves the report to `S` |
| `Lib = load(valid)` only | valid, shared | 1:1–1:4, although the document never imports `shared.kat` |
| A selected branch holding `M = load(elab)` | none, then elab | `ParseAsync` reports nothing. `RunAsync` calls `Probe()` once and returns `EvalFailure` at the branch's `M`, 3:3–3:4, with *while evaluating call to F:* before the same text |
| A selected branch holding `Lib` and then `S` | none, then valid, shared | 3:3–3:6, the branch's `Lib` |
| The same branch, not selected | none | `43` |

Move `rate = 3` from `valid.kat` to the start of `shared.kat`, keeping the root exactly as printed. Now the unbound `rate` is in `valid.kat`. Both surfaces still request the same URLs in the same order and give exactly the same message, code and caller span at `Lib`. In either version the eager run returns `ParseFailure` before `Probe()`. Even the fetch log together with the root error cannot distinguish these two cases. A selected branch adds the call context to its error text. [`ModuleElaborationOriginTests`](../../dotnet/tests/KatLang.Tests/ModuleElaborationOriginTests.cs) pins each row on both surfaces. Its direct row repeats `MalformedSourceLoadingDecisionTests.AModuleElaborationError_KeepsItsOwnCode_AtTheDeclaringName`.

## 2. Where the association to the module is still known

| Stage | What is known | Anchor |
| --- | --- | --- |
| Fetch and parse | the canonical URL, the text and the located syntax root, all as locals. Only a failed **parse** is summarized here (`InvalidLoadedSource`, `ReservedLoadBinding`, `ModuleNestingTooDeep`). | `ModuleLoader.FetchAndSpliceAsync` |
| Import view | located → locationless, once per fetched module. The module's coordinates end here, and the rewriter's memo dies with it. | `ModuleLoader.ToImportView` |
| Nested loads | Diagnostics for loads written inside the module are positioned at the outer site. The root is then marked with `IsModuleElaborated`. | `EnterNestedTraversal`, `FetchAndSpliceAsync` |
| URL cache | `_cache[url] = CachedModule(View, Closure, LoadTargets)` when the module's nested walk reported no error. An elaboration error is not a loader error, so `shared.kat` is cached and shared like a valid module. A module whose parse fails is not cached. | `ModuleLoader._cache`, `CachedViewOf` |
| Splice | `AlgorithmExpr(view)` with the load call's span. `M = load(…)` makes the view the holder's value, and the URL literal leaves the tree. | `ProcessLoadAsync`, `MergeLoadDirectiveBody` |
| Detection | `ProcessModuleRoot` elaborates each view **once** per operation (the `ModuleUnits` memo) and reports into the operation's bag. Its site is the walk state `DetectionRun.ImportSite`. `EnterImportSite` changes it only for an edge with a span, so a nested view keeps the **outermost** site. `CollectUndeclaredNames` finds no located occurrence and falls back to that site. | `ParameterDetector`, `ImportSite.OfProperty` / `OfBlock` |
| Later passes | Resolution and the collision, open-provider and output validators carry the same walk state, and exposure classifies each unit once. The published declaration is a new instance with the **same declaration token**: `Alias(User, Expr)` keeps it. | `Algorithm.Declaration` |
| Deferred branch | The region records the site it was reached under (`null` for the document's own text) and the chain of enclosing module URLs. For a family written in a module, its own module is the last entry. A root-document family has an empty chain. Materialization uses the same loader, cache and unit registry. | `DeferredModuleRegion.ImportSite` / `ImportChain` |

The loader therefore holds URL → view, and that exact instance is the one the detector receives (`TheLoaderCachesTheFaultyView_AndEveryImportSharesThatOneLocationlessInstance`). The module root's declaration token survives every pass and is distinct for every fetched module (`ValueEqualityConfusesTheTwoModules_ButTheModuleRootsDeclarationTokenTellsThemApart`). When a pass reports, it holds the view or its successor and the outermost site, but no URL or position. Recording the URL at successful cache insertion would avoid retaining origins for failed or unfinished walks.

## 3. Can the module position be recovered?

**No.** `ToImportView` removes every location by design, under the [one-coordinate-space rule](language-rules/evaluator-and-hosting.md#one-coordinate-space-per-result), whose “NOT modeled: no source identity” is deliberate. Once `FetchAndSpliceAsync` returns, nothing retains the module text or its located tree: the cache keeps the view, the closure's source length and the load targets. Moving a blank line from the end of the downloaded text to its start changes the name’s line while preserving the program, source length and locationless syntax. Recovering a written position would require retaining new metadata.

| Recovery | Cost |
| --- | --- |
| Retain each module's located tree and invert the import-view memo, mapping view nodes to located nodes | Memory for the loader's lifetime, which is the program's lifetime when deferred regions exist. Every later rewrite that creates nodes (nested-load spines, detection, resolution, alias conversion) must keep the map current, or retain an explicit link to the original occurrence. For this error a narrower side table could store the original spans of written name occurrences during import conversion. The closed-list walk would then need to retain which occurrence it selected, including when a check is deferred. |
| Retain each module's text and elaborate the module again as its own document on the error path | Replaying the faulty leaf locates this example, but replaying an importer can yield another import-site span. Eager parsing alone does not select a deferred branch. Matching a replay to the original occurrence would need separate work, a retained source snapshot and a way to avoid further requests or budget charges. |
| Keep a module span on each view node in an equality-transparent slot | Contradicts the locationless view and its tests. Every node grows. Synthesized nodes still have none. |

The primary span can remain caller-relative with any of these designs. The owner would need to choose which module locations to retain and how to expose them. Exposing the position as structured data is the malformed brief's D-D: a public `Diagnostic`/`KatLangError` change. Putting “line L, column C” into the message avoids the API change, as Q-62's `ReservedLoadBinding` summary does, but it still needs one of the retained forms above.

## 4. Repeated imports and a context-free origin

All imports of one URL share one locationless view: the holder `S`, `valid.kat`'s `Shared` and `CachedViewOf(shared)` are one instance, and the published tree keeps that sharing. The passes elaborate it once and report once, at whichever import site the traversal reaches first.

- **Inferring the origin from the caller span can blame the wrong module.** The import site, and any module derived from it, is the outermost edge. For the distinguishing example that is `valid.kat`, and which edge it is depends on the order of the declarations.
- **An origin keyed by value also blames the wrong module.** Locationless rows with the same spelling are equal records with equal hashes. Looking up the shared row in a value-keyed dictionary containing the outer row returns `valid.kat`. Either URL can overwrite the other for equal rows. A reference-keyed table keeps them apart.
- **A context-free origin per module unit is right.** Key the module root's declaration token, and treat the innermost unit on the walk as the current module. The token identifies the source unit wherever it is imported. The primary span still depends on the traversal and evaluation can add call context. A token alone cannot identify the importing edge or an occurrence within the unit.

## 5. The smallest reliable way to name the module

1. At successful cache insertion in `FetchAndSpliceAsync`, record *declaration token → canonical URL* in the loader-owned `ModuleUnitRegistry`, which the parse and every materialization of the document already share. A cache hit reuses the view and its token, so the index stays bounded by `MaxModuleCount`.
2. At `ParameterDetector.ProcessModuleRoot` set the active origin to that unit’s URL, and restore the previous origin on exit. Keep the existing import-site span. Attach the origin where `CollectUndeclaredNames` falls back to that span, and capture it alongside the span in `DeferredUndeclaredNames`. A pass starting inside an imported family’s deferred body needs an initial origin from its nonempty `ImportChain`. A root-owned region starts without an origin. Entering a further unit replaces either starting value.
3. In `ReportUndeclaredName`, prefix the retained diagnostic text with the module-warning presentation, `[while loading <url>]`, preserving the formatter’s line breaks. Caller-authored name errors keep their own wording. `ModuleLoadTarget.EchoWrittenText` truncates after 200 UTF-16 code units. Two admitted URLs differing only beyond that point can display identically even though the internal origin selects the correct unit. If readers must distinguish those URLs, the owner must choose a disambiguating presentation.

The code, the diagnostic count and order, the primary span and the once-per-unit rule stay unchanged. No public member, AST field or equality changes, nor do the coordinate space and fetching. The index is an inverse of facts the loader already holds, not new source metadata. A message change needs no Lean edit, and Lean has no model of loading.

**Historical prototype evidence.** The implementer’s detector-only prototype exercised direct imports, nested and repeated imports, and imports in a selected root-owned branch. Its probe reports show the innermost URL with the same codes, spans and fetches. The patch captures deferred name checks but does not initialize an enclosing origin for a pass starting inside an imported family’s deferred body. Its first broad comparison had 90 failures across 16,491 tests (80 missing fixture files in the export, one source-provenance guard on the test file and nine changed-message expectations). The repaired export’s focused rerun had nine changed-message failures in 579 tests.

**Broader message policy.** Applying the prefix to other elaboration reports at an import site would also involve signature-analysis records, the resolver, the collision, open-provider and inferred-output validators, and the deferred forwarding diagnostic. Inventorying references to `ImportSite` gives candidate sites to inspect. It does not prove complete coverage or decide how loader refusals, structural limits and runtime errors should read.

## 6. What needs an owner decision or new metadata

| Question | Needs |
| --- | --- |
| Name the module in the message | An owner decision on message text, like D-B. Hosts that match messages see a change. A new internal token-to-URL association is needed. It requires no retained module text or coordinates, public API change or extra fetch. |
| Which module | Recommended: the innermost module unit, as here. The import edge's module repeats the wrong-module blame of section 4. |
| Where the report sits | Keep the first import site. Reporting at the document's own import of the faulty module would need every site of the unit, would change spans, and would have nowhere to go in the nested-only row. |
| Line and column in the module | New retained metadata (section 3) and a decision on the coordinate contract. Structured exposure is D-D and a public API change. |
| Relation to D-B | One decision can cover both summaries: the module's first parse error and the module's elaboration report. |

## Evidence

[`ModuleElaborationOriginTests`](../../dotnet/tests/KatLang.Tests/ModuleElaborationOriginTests.cs) pins section 1 on `Parser.ParseAsync` and `KatLangEngine.RunAsync` with a fresh in-memory downloader per call. It also pins the cache, sharing, value-equality and declaration-token facts through friend access. The malformed-source brief's observations supply the syntax-error side. Its `elab.kat` rows M09 and R14 match the direct row above, and its R15 shows the document's own `F() = missing` at its written name, 2:7–2:14. Its nested syntax failure names the inner URL at the outermost directive. Section 5 proposes a related presentation for elaboration. The public-API probe, its stock and prototype reports, the prototype diffs and the test logs are under `artifacts/validation/module-elaboration-origin-2026-12/`. The decision above supersedes the original open question.

To reproduce the public examples and identity checks, run the following command from the repository root with regeneration flags unset.

```powershell
dotnet test ./dotnet/tests/KatLang.Tests/KatLang.Tests.csproj --filter 'FullyQualifiedName~KatLang.Tests.ModuleElaborationOriginTests'
```
