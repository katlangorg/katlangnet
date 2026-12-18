# Alias chase key: the whole activation chain (Lean) and the nearest activation (C#)

> **13 December 2026: this kit no longer compiles against `main`.** The last commit on which it ran is `5f21ea3a`
> (4 December 2026), with the files of `85a0e9e9`, where the kit was added. No build includes it. It stays unrepaired,
> as the record of the experiment.
>
> - `ActivationKey.lean` and `instrument.py` rebuild the textual chase key, which `ad394a6f` replaced later on
>   4 December. `ActivationKey.lean` compiles up to the commit before, `e12c01bb`.
> - `CrossExposure.lean` was changed in `0b3f0295` (7 December) to expect a diagnostic of that commit's admission rules,
>   so it no longer fits `5f21ea3a`. It compiles up to `f0bf90a7` (11 December); the next commit, `2d8f1734`, removed
>   the diagnostic.
> - The two frozen modules and the `hostKeyPrefix` that the note below names were retired on 13 December. `e03032f0` is
>   the last commit that has them ([ledger § Retired frozen claims](../../formal-correspondence-ledger.md#retired-frozen-claims)).

4 December 2026, at `5f21ea3a`. This is a follow-up to the Lean 14 research report, "Investigate typed alias keys".
The source is shared task `8e313615dc9b4b68a679350b33ae70bc`, execution `7605e2c2bce64eef9de45bf11eafdb5b`.
Its §7 distinguishes C3 (binding cells across exposures) from C4 (activations in chase visits).

The report's research baseline was `0e9571bd`. Between it and `5f21ea3a`, neither key and no activation writer
changed. The only commit that touched `KatLang.lean` in that range is about the body admission decision.

> Later in December 2026 the chase key became a nominal key (`AliasChaseKey`, ledger E-35) with the same remainder,
> equal for exactly the same aliases. `ActivationKey.lean` and `instrument.py` rebuild the former textual key, so the
> kit builds only against a checkout from before that change, such as `5f21ea3a`. That textual key was frozen as
> `AliasChaseKeyCorrespondence.legacyAliasChaseKey`. The binding-cell key that `CrossExposure.lean` compares became a
> nominal key the same way (`AliasBindingCellKey`, ledger E-36); its textual form was frozen as
> `AliasBindingCellKeyCorrespondence.legacyAliasBindingCellKey`, and the two made the same comparisons.
> The former host and component prefixes come from `hostKeyPrefix`, which later revisions define in
> `KatLangArityLaws/HostScopeIdentity.lean` instead of `KatLang.lean`. `ActivationKey.lean` imports that module.
> `instrument.py` patches `KatLang.lean`, which cannot import it, so the patch defines `akeyHostKeyPrefix` with the
> same calculation.

> **Later work (19 December 2026).** For the production proof adapting §4 to public entry and
> recursive requests, see [E-37 in the ledger](../../formal-correspondence-ledger.md#evaluator-and-heap)
> and its [C# activation audit and controls](../../formal-correspondence-ledger.md#e-37-activation-identity-in-the-c-evaluator).
> The results below describe the dated experiment.

## Result

- **The two keys.** Lean keys a chase step by the activation of every level of the alias's declaring chain. C# keys
  it by the nearest activation of that chain.
- **When they could differ.** At fixed declaration and structural scope, equal nearest activations with different
  outer activation chains can give different visit decisions. Inspection of the activation writers and re-anchoring
  paths in both evaluators supports a fixed outer chain for each activation minted during evaluation.
- **What is proved.** On chains that keep that property, the two activation components carry the same information.
  This is kernel-checked under that hypothesis (`ActivationKey.lean` §4). The whole-run invariant itself is not
  proved.
- **Fixtures.** Both keys partition the 21 inputs built from existing fixtures alike. None of them has
  more than one activated level.
- **Census.** It ran 3,924 cases through C# in both arms and the 449 of them with a C# chase visit through Lean. It
  found no difference attributable to the activation choice in visits, cycles or recorded outcomes.
- **The control.** It changes an outer activation and keeps the nearest one. The nearest-activation key merges
  every such control and the whole-chain key splits it: on the Lean fixtures, at 5,730 C# visits and at 1,736 Lean
  visits.
- **Cross-exposure binding cells (C3).** A hand-built, jointly prepared Lean tree preserves the permuted member
  declarations. Supplying the report's one invocation gives equal cell keys. A public C# tree can express the
  permutation, and its encoding preserves distinct component marks for the owners. Both C# and that encoding
  separate the cells in the same key comparison. Ordinary-source reachability remains open.

## The two keys

| Component | Lean `aliasChaseKey` (`lean/KatLang.lean:8218`) | C# `AliasChaseVisit` (`dotnet/src/KatLang/Evaluator.Aliases.cs:98`) |
|---|---|---|
| Declaration | `PropertyIdentity.callableDeclaration` of the alias's id | `Algorithm.Declaration`, by reference |
| Declaring scope | host-token and component prefixes, then `cacheScopeShape` of the chain (a value) | `StructuralOwnerIdentity.FromScope`: each level's opens and properties by reference, ownerless host levels by object |
| Activations | `ScopeCtx.activationChain` (8179): every level's activation, innermost first | `AliasMemoOwner` (1249) = `DeclaringActivation`: the activation of the nearest activated level |
| No declaration id | adds `cacheAlgorithmShape` of the alias | not needed: every C# alias has a declaration token |

**What the keys decide.** Both keys serve one decision, the chase's visited set:

- **Lean.** A step whose key is already in `visited` is the alias cycle (`resolveAliasChase`, `KatLang.lean:11730`).
- **C#.** `AliasChaseMachine.Visit` (line 819) adds the key to the frame's set, and a refused add is the cycle (line
  376). That set is shared by nested structure chases and undone after them. C# compares the same key once more
  when a retried asynchronous resolution resumes a parked chase (`TryResume`, line 254).

**C#'s memos.** C# also uses the nearest activation to own its pure memos: static ends, route decisions and the
head level. Lean has no such memos. This experiment measures the chase decisions. The memo owner rests on the same
domain argument.

**The declaring-scope component differs too.** Lean compares a value shape, C# compares references. That is a
separate difference. Each chase experiment compares activation choices within one evaluator, holding its other
key components fixed. The C3 experiment examines the cell's declaring owner separately.

## Input domain: where the keys could differ

Take one declaration and one structural component. The two activation components carry the same information when
the chain above the nearest activated level is fixed from the moment that activation exists. Both evaluators keep
this property:

- **Lean.**
  - Only `recordParameterActivation` (`KatLang.lean:4707`) mints an activation id: a push onto `lexicalActivations`.
  - Only two places put an activation on a level. `enterAlgorithmBody` (4727) uses
    `a.asScopeCtx.withActivation id`, over the algorithm's parent at entry. `wireSelectedBranchBody` (5050) uses
    `.mk callee.parent … (some id) …`.
  - `anchorChain` (4393) and `scopeInContext` (4408) keep an activated level with everything above it. They
    re-parent only static levels.
  - No other constructor copies an activation onto a new parent. `withActivation` has one use.
- **C#.**
  - `ParameterActivation.Capture` (including its indexed arm in `Evaluator.LexicalActivations.cs`) creates each
    activation installed on a level. The unavailable-parameter sentinels never appear on a level.
  - Only two places set an activation on a level: `EnterAlgorithmBody` (532, a new `ScopeCtx(algorithm.Parent, …)`)
    and `ChildOfConditionalCall` (`Evaluator.cs:558`).
  - `AnchorParents` (685) returns at the first activated level.
  - `Reparent` (742) copies only the scope `AsScopeCtx` built, which has no activation, and the static levels below
    the anchor.

Public Lean entry first runs `identifyPropertyExpr`. Its `identifyPropertyScope` clears prewired activations.
A public C# input can construct host levels, while `ScopeCtx.Activation` is internal. For runs starting at
these entries with stable input trees, the writer inspection supports one outer chain per activation. Under that
condition, the nearest activation and the chain's length determine the whole activation chain. Both evaluators
include chain length in their structural comparison.

`ActivationKey.lean` §4 states this as `MintedChain outer`: every activated level `k` sits over `outer k`. Two
theorems are kernel-checked:

- `activationChain_eq_iff_nearest`: take two chains with one `outer` and the same shape component. Their whole
  activation chains are equal exactly when their nearest activations are.
- `nearest_does_not_determine_chain`: without the hypothesis, the implication fails.

**What is not proved.** That every chain a run builds satisfies `MintedChain`, with one `outer` for the whole run.
This is a whole-run state invariant, like `ChainRecorded` in `KatLangArityLaws/NavigationAdmission.lean` §2, which
also has only its writer-level lemma. The census checks the invariant at every visited step. The production follow-up is recorded in E-37.

## Evidence

### 1. The prepared-input fixtures (`ActivationKey.lean` §2)

The file uses the following existing fixture constructors to build 21 key inputs:

- `KatLangArityLaws/RuntimeAliasGuards.lean`: `keyedAlias` with both exposures, without an activation and under
  activations 0, 1 and 2, plus two declaring owners.
- `CoreTests/HostScopeIdentity.lean` §4 and §9: `aliasUnder` over host levels, over block levels with two host
  ancestors and over owned views, plus a view identity.
- `KatLangArityLaws/NavigationRereadGuards.lean`: `Chain.ctx` with `Box`, `AB` and `AB2`, selected by the evaluator's
  own lookup.

The file rebuilds the key as `chaseKeyWith`, with the activation component as a parameter. The theorem
`chaseKeyWith_chain`, proved by `rfl`, shows that the rebuilt key with the whole chain is the production
`aliasChaseKey`. So the nearest-activation key differs from the production key only in that component.

The checks:

- Both keys induce the same equality on all 21 fixtures (`samePartition`).
- The pinned activation guard (`RuntimeAliasGuards.lean:451`) also holds for the nearest key.
- Two sequences have the same cycles under both keys: a carrier passed on and back, and the chain `AB2 → AB → Box`
  with a revisit.
- No fixture has more than one activated level, so these fixtures cannot tell the keys apart.

### 2. The control: a changed outer activation (`ActivationKey.lean` §3)

The control alias is declared in `G(y)` inside `F(x)`, with both exposures:

| Pair | Activation chains | Nearest | Lean keys | Nearest keys | First cycle (Lean / nearest) | Mint-consistent |
|---|---|---|---|---|---|---|
| reachable: two calls of `F` | `[1, 0]`, `[3, 2]` | 1, 3 | differ | differ | none / none | yes |
| control: outer activation changed | `[1, 0]`, `[1, 2]` | 1, 1 | differ | **equal** | none / **1** | **no** |
| control: outer level activated | `[1, none]`, `[1, 0]` | 1, 1 | differ | **equal** | none / **1** | **no** |
| control: static block below `G` | `[none, 1, 0]`, `[none, 1, 2]` | 1, 1 | differ | **equal** | none / **1** | **no** |

- On every control, the nearest-activation key reports a cycle where Lean takes the second step.
- Every control puts one activation over two outer chains, which the input domain excludes.
- Exposure is not part of either activation component. Both exposures give the same decisions. Their keys never
  meet, because their declaring shapes differ.
- A mutant copy of the file with one guard flipped fails, so the guards do run.

### 3. Census over matched corpora

`reproduce.ps1` copies the tracked sources to a scratch directory, and `instrument.py` patches them there.

**C# probe and routes.** The chase's visit decision and its resume comparison go through `AliasChaseKeyProbe`. Each
case runs on six routes:

- the five routes of `HostParentDifferentialHarness`: plain, counted, generic observed, optimized observed and the
  suspending async route;
- the forced asynchronous twin: `RunCountedObservedAsync` with a run-scoped async cache and no suspension. Like the
  harness's async route, it retries resolutions, and a retry can resume a parked chase.

**What is recorded.** At every visit the probe records the production key, the activation of every level of the
declaring chain, and whether the visited set took the key. Per run, the census counts:

- **cycles**: refused adds;
- **revisits**: a key already seen in the run;
- **FD violations**: one production key with two different chains. This is where a whole-chain key would decide
  differently;
- **mint violations**: one activation over two outer chains;
- **resume disagreements**.

**The C# control.** After the run, every visit with an activation gets a control: the same step with one outer
activation changed, built from record copies. A control is sensitive when the production key and the nearest
activation stay equal while the chain differs and the arm's actual `AliasChaseVisit.Of` gives the expected
second insertion decision (cycle for nearest, continue for chain). Every control is also offered to `LeanAstEncoder`.
All 5,730 are refused at its evaluator-created scope check. This tests the changed-activation controls only.

**The mutant arm.** `ALIAS_CHASE_KEY_MODE=chain` adds the whole chain to the visited key, and every case runs again. Both arms leave pure memo ownership intact.

**Corpora:**

- **host-parent**: the 266 prepared trees of the matched Lean/C# differential corpus;
- **host-built**: the two runtime-chase trees of `CallableAliasBindingIndirectionTests`: a cycle closed through an
  `open`, and a shared alias revisited elsewhere;
- **consulted-level**: the 84 clean re-entry cases;
- **targeted**: 12 sources (in the census class) with aliases under up to three activated levels, runtime rows,
  carriers passed on, and `.Algorithm` link chains inside activations;
- **language-spec**: the 752 LanguageSpec cases with a derived Lean program;
- **semantic-explorer**: the 2,808 Lean-representable explorer cases.

C#, production arm. Each row is identical in the mutant arm. “Runs” counts routes with a visit.
The cross-arm outcome is the neutral value and emitted count on success, or the error category on failure.

| Corpus | Cases | With visits | Runs | Visits | Cycles | Revisits | Activated | ≥ 2 activations | Max | FD | Mint | Resumes | Controls (sensitive, refused) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| host-parent | 266 | 152 | 912 | 3,850 | 0 | 2,680 | 2,846 | 14 | 2 | 0 | 0 | 0 | 2,846 |
| host-built | 2 | 2 | 12 | 36 | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| consulted-level | 84 | 38 | 228 | 516 | 0 | 96 | 498 | 378 | 2 | 0 | 0 | 0 | 498 |
| targeted | 12 | 12 | 72 | 560 | 0 | 224 | 454 | 354 | 3 | 0 | 0 | 12 | 454 |
| language-spec | 752 | 125 | 750 | 2,072 | 30 | 878 | 1,374 | 52 | 2 | 0 | 0 | 0 | 1,374 |
| semantic-explorer | 2,808 | 120 | 720 | 1,542 | 0 | 588 | 558 | 24 | 2 | 0 | 0 | 0 | 558 |
| **all** | **3,924** | **449** | **2,694** | **8,576** | **36** | **4,472** | **5,730** | **822** | **3** | **0** | **0** | **12** | **5,730** |

- **Arms agree.** The two arms are identical on all 3,924 cases: neutral outcome, visit counts, cycle counts, revisits and resume comparisons.
- **Resumes.** None of the 12 resume-key comparisons disagrees.
- **Cases with nested activations.** Six comparisons occur in `nested-route-reuse` and `nested-link-chain`.
  Both cases visit aliases under two activated levels. The probe counts comparisons per case.
- **Twin and harness agree.** The forced twin reports the harness's outcome on every case.
- **Visits without a control.** The 2,846 visits without any activation have no control. No visit with an
  activation lacked an outer level. No visit needed a copied host level.

**The Lean trace.** The scratch copy of `KatLang.lean` traces every visit of `resolveAliasChase` (`akeyTrace`).
Each trace line holds:

- the hash of the production key and of the nearest-activation key;
- the visited set's answer;
- the activation chain;
- the nearest activation;
- the control: the chain with one outer activation changed, and whether that splits Lean's key and keeps the nearest
  key.

**The driver.** The census writes a Lean driver with every case that has a C# visit. That is 449 cases, all
Lean-representable. Each case runs counted and plain, as the generated artifacts' `obs` does.

**Per-run checks.**

- **FD.** The map from the nearest key to the Lean key must be one-to-one. Then an arm keyed by the nearest
  activation takes exactly the same visited-set decisions, so no second Lean build is needed.
- **Reverse map.** The map from the Lean key to the nearest key, as a sanity check.
- **Mint consistency.**
- **The controls.**

| Corpus | Runs | Visits | Cycles | Activated | ≥ 2 activations | Max | FD | Reverse FD | Mint | Controls (sensitive of built) | No control |
|---|---|---|---|---|---|---|---|---|---|---|---|
| host-parent | 304 | 1,138 | 0 | 796 | 4 | 2 | 0 | 0 | 0 | 796 of 796 | 342 |
| host-built | 4 | 12 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| consulted-level | 76 | 176 | 0 | 170 | 132 | 2 | 0 | 0 | 0 | 170 of 170 | 6 |
| targeted | 24 | 228 | 0 | 170 | 130 | 3 | 0 | 0 | 0 | 170 of 170 | 58 |
| language-spec | 250 | 720 | 8 | 430 | 16 | 2 | 0 | 0 | 0 | 430 of 430 | 290 |
| semantic-explorer | 240 | 632 | 0 | 170 | 8 | 2 | 0 | 0 | 0 | 170 of 170 | 462 |
| **all** | **898** | **2,906** | **10** | **1,736** | **290** | **3** | **0** | **0** | **0** | **1,736 of 1,736** | **1,170** |

- **Outcomes.** On the 449 driver cases, Lean reports the C# neutral outcome on 441. Six driver cases have zero
  visits on both Lean routes. The two routes ran for all 449.
- **The other eight** are HP-25a to HP-25h, the reviewed receiver-head divergences. They are excluded from that
  comparison only, and their visits are counted.
  *Superseded 5 December 2026:* this records the census at `5f21ea3a` (4 December). The owner decision on the held
  member call (ledger R-1, implemented in `42ac2ebd`) made C# select the member again at every execution, as Lean
  does. HP-25a to HP-25h have had one outcome in both engines since then and are comparable host-parent cases. Since
  7 December 2026 the host-parent artifact also compares their held plan events, the route, each execution and the
  callee projection, with Lean's (`heldPlanEvents`, `HeldPlanEventTrace`). The census was not rerun.
- **Visit counts are not comparable across engines.** C# skips visits on static-end memo hits and runs six routes;
  Lean visits every step and runs two.

### 4. Cross-exposure binding cells (Lean 14, C3)

The report's C3 has two owner views with the same declaration. Each has an exported property and a local-only
property in the same order. Only their property **algorithm identities** swap. Looking up the same alias
declaration therefore selects the exported property in the first view and the local-only property in the second.
One activation, index 0, owns an invocation with binding context 3. The two environment components are both
`some 3`. There is no changed outer activation in this example.

| Input or observation | What the replay checks |
|---|---|
| Hand-built Lean tree | `CrossExposure.rawPair` puts both owners in one expression with explicit shared owner, member-algorithm and property identities. Admission accepted the pair on the research baseline. Since option D, it reports `propertyIdentityConflict 10 "A" "A"` before evaluation. The direct key comparison still finds equal cell keys under the supplied invocation, with opposite exposures, equal printed cache shapes and no component marks. |
| Publicly constructible C# tree | `WriteCrossExposurePair` copies an owner with a different nonempty property list and uses the same two alias declarations in opposite slots. The public input contains no activation. Applied afterward to both views, one invocation gives the same binding, run and environment components. The production cell-key comparer separates the owners. |
| Encoder output for that tree | `LeanAstEncoder.EncodeExpr` processes both views together. Its `SharedDeclarations` detects their different components and `AlgorithmIdentity` emits distinct nonzero `sharedView` tokens for the one owner declaration. The replay jointly prepares the emitted expression and checks the same alias, opposite exposures and context 3. The owner marks survive and the Lean cell keys differ. Two prewired ownerless host objects would likewise receive distinct host tokens. |

These are key comparisons. The invocation is supplied to the key builders after preparation. The input tree's
acceptance does not establish that executing its rows produces both observations. The unmarked C3 pair is
representable as a hand-built Lean input. The encoder can express the permutation while preserving the owner
distinction that the original identification omits. A single declaration can have multiple property lists.
No ordinary source has been established that reaches the reported cell identification.

## Kept apart

- **Lean 18, second-chase error propagation.** A later chase can observe state retained after an earlier failure.
  The initial visited list for Lean's invocation and value chases is empty, while nested structural chases inherit
  their enclosing structure visits. This experiment varies the visit key. It makes no determination about
  propagation of the earlier failure.

- **Receiver witness W.** The separate replay in `docs/design/experiments/receiver-head` concerns an
  ordinary-source receiver. The census includes the related host fixtures HP-25a to HP-25h in the visit
  measurements and excludes their reviewed divergences from the engine outcome comparison.
  *Superseded 5 December 2026:* those divergences were resolved by the held member call decision (`42ac2ebd`).
  W and its controls are now the host-parent source witnesses HP-25o to HP-25t, compared in both engines.

## Remaining decision

Keep the existing chase-key representations on this evidence. The conditional theorem, writer inspection and
matched runs support that choice. A whole-run proof that every reachable chain satisfies `MintedChain` would
justify depending on the invariant if Lean's specification is narrowed in future. The C3 cell identification
poses a different question about inputs carrying declaration IDs without component provenance. This experiment
establishes a model-level example and its encoded control. Any language decision would need a source witness.

## Assumptions and limits

- **Coverage.** The census covers only the corpora listed above. Lean runs only the 449 cases with a C# chase visit.
- **No visit has more than three activated levels.** Three levels occur only in the targeted sources.
- **Targeted error outcomes.** Four targeted sources end in an error: `link-chain` (arity), `nested-algorithm-link`
  (type), and `nested-route-reuse` and `nested-link-chain` (missing output). Their chases still run, with 8 to 106
  visits each. Both C# arms and Lean report the same errors.
- **The Lean arm.** The Lean comparison relies on the per-run bijection between the two keys, not on a second Lean
  build. Lean key strings are compared by their 64-bit hash.
- **Parked chases.** All recorded resume-key comparisons come from three targeted `.Algorithm` sources.
  `link-chain` contributes six, `nested-route-reuse` two and `nested-link-chain` four, across all six routes.
- **Later corpus cases (2026-12-04).** `link-chain`, `nested-route-reuse`, `nested-link-chain` and `three-levels` are
  now the host-parent differential cases HP-31a–d (`docs/design/differential-observations.md`, *Alias-study source
  witnesses*). Their generated guards compare the shared outcome, not the keys. This record's figures, including
  the 266 host-parent trees, are as measured at `5f21ea3a`.
- **The structural component.** The chase census holds it fixed within each evaluator. The C3 comparison addresses cell owners only.
- **Domain citations.** The input-domain section cites the minting and re-anchoring code as read at `5f21ea3a`. A
  new writer of `Activation` or `withActivation` would need the same check.

## Files

| File | What it is |
|---|---|
| `ActivationKey.lean` | Lean evidence: the two keys on the imported fixtures, the controls and the conditional theorem |
| `CrossExposure.lean` | jointly prepared C3 model fixture and the predicate also applied to the encoder output |
| `AliasChaseKeyProbe.cs` | C# probe; `instrument.py` installs it in the scratch library |
| `AliasChaseKeyCensus.cs` | C# census class (scratch test project); it writes the TSV tables and the Lean driver |
| `instrument.py` | Patches the scratch copy: the C# visit and resume decisions, the mutant arm's key component, and the Lean visit trace |
| `summarize.py` | Tables, checks and the verdict line; exits 1 on any difference |
| `reproduce.ps1` | Copies, instruments, builds and runs every phase |

## Reproduce

Run the scripts from the checkout containing this experiment. Set `$baseline` to a separate checkout of the
measured revision, `5f21ea3a`. Use PowerShell 7, Python 3.10 or later, and the .NET SDK and Lean toolchain
specified by that revision.

```powershell
$kit = (Resolve-Path docs/design/experiments/alias-chase-key).Path
$baseline = (Resolve-Path 'path/to/5f21ea3a-checkout').Path
pwsh -NoProfile -File "$kit/reproduce.ps1" -Repository $baseline
```

- **What it does.** The script copies the tracked `dotnet/` and `conformance/` trees and the root build files into a
  new temporary directory, then runs `instrument.py`. It then runs three phases in order: CSharp (build, then the
  census in both arms), Lean (build the patched `KatLang.lean`, check the C3 replay, then run the driver) and Summarize.
- **Output.** It prints the tables above and the verdict line
  `the two keys decide alike on every visit of every run`. On a difference it prints the difference and exits 1.
- **Phases.** The default uses fresh scratch storage. For separate phases, start with `-Phase CSharp -Scratch <empty-directory>`, then pass the same directory to `-Phase Lean` and `-Phase Summarize`.
- **C3 output.** Each C# arm writes its actual encoding to `out/cross-exposure-*.lean`. The Lean phase checks their agreement and runs `CrossExposureReplay.lean`, which contains the raw fixture and the emitted pair. Its log is `cross-exposure.log`.

Use the same baseline to build the imports and run the kit's Lean evidence file:

```powershell
Push-Location "$baseline/lean"
lake build KatLangArityLaws.RuntimeAliasGuards KatLangArityLaws.NavigationRereadGuards CoreTests.HostScopeIdentity KatLangArityLaws.HostScopeIdentity
lake env lean "$kit/ActivationKey.lean"
Pop-Location
```

The evidence file prints nothing and exits 0 when its checks pass.
