# Alias scope identity with the activation chain held fixed

An admitted, hand-built Lean input can use the same binding cell for two reads of one alias declaration through different owner views. The two reads return `(10, 10)`. Giving the views fresh property identities or distinct component tokens produces two cells and `(10, 100)`. The C# control that permutes the same declarations produces two cells. Its actual Lean encoding does too.

This is a witness about the information supplied with a Lean tree. The census found no corresponding difference on its encoded host graphs or ordinary source. It compared actual C# visited-set decisions and cell lookups with a scope proxy, and measured Lean cell counts and neutral outcomes. Only the witness and host controls received the more detailed Lean key checks below.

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

`observe` reads the result and final `EvalState.aliasCells` of a public `runResultM`; another guard checks admission after identification. Separate key-level guards supply a common activation and binding context and compare both the binding-cell and chase keys. The numbers 0 and 3 in that control are fixture inputs. The witness invokes two separate chases, so its equal unmarked chase keys do not establish a cycle.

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

**Ordinary source.** All 3,676 sampled source cases encoded without component views and had zero proxy flips. Only 32 reached a cell lookup, and none of those were module cases. The parser and evaluator's reuse of declaration lists motivates the source comparison. The census checks only the lists actually visited. The shared owner, copied property list and cross-exposure permutation in the controls are host constructions.

**Comparison boundary.** The C# trace establishes actual C# first visits and cell hits. The Lean driver observes final cell totals and outcomes on cell-lookup cases. Except for the targeted key and tick controls, it cannot identify which Lean reads shared a cell or whether individual Lean visits matched C# visits. A reverse split can be hidden by an equal total, and outcomes on visit-only cases were not compared with Lean in this experiment.

## Reproduce

From the repository root, use PowerShell 7, Python 3.10 or later, the project's .NET SDK, and the toolchain named in `lean/lean-toolchain`. Build the `KatLang` Lean target in `lean/` first. The kit checks its freshness.

```powershell
pwsh -NoProfile -File docs/design/experiments/alias-scope-identity/reproduce.ps1 -Repository .
```

The script copies tracked .NET and conformance sources into a new scratch directory, instruments the C# copy and runs one filtered census test. It replays the Lean witness and the original C3 alongside the actual emitted controls, then runs the driver and checks the tables. The path printed at startup contains build and test logs, emitted programs, `out/csharp.tsv`, `out/lean-cases.tsv`, `out/lean-out.tsv` and `out/summary.txt`. To run phases separately, use `-Phase CSharp`, `-Phase Lean` and `-Phase Summarize` in order with the same `-Scratch` directory. CSharp requires an empty directory.

| File | Purpose |
|---|---|
| [ScopeIdentity.lean](ScopeIdentity.lean) | Parameter-row equation, admitted runtime witness, controls, recorded-key checks |
| [AliasScopeIdentityProbe.cs](AliasScopeIdentityProbe.cs) and [instrument.py](instrument.py) | Scratch instrumentation of production decisions |
| [AliasScopeIdentityCensus.cs](AliasScopeIdentityCensus.cs) | C# fixtures, event analysis and Lean driver generation |
| [summarize.py](summarize.py) | Coverage, replay, outcome and count checks |
| [reproduce.ps1](reproduce.ps1) | Serial build, census, Lean replay and summary |
