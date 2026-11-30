# Which static lookups a root open can skip

**Owner decision requested, November 30, 2026. Recommend D: share the ordinary owner walk across cycle strata. Reject B. Treat C as a separate engine change.** On a root-open chain `open AN` / `A0 = Lib` / `Ai = Ai−1`, a link adds 51 static-query entries, against 36 for the same chain under a body open. The 15 extra entries are the opened-name search that each alias body starts while the owner walk of its row's name is still Unknown. That search can establish Q1's lower bound `Bound`, and cyclic inference depends on it:

- **B, dropping the search, changes inference.** A body below a circular owner is reported as circular as well (reduced counterexample below).
- **C, delaying the search until ordinary work is quiescent, preserves the ordinary least solution** under the engine contract below. The differential found the same observed answers. C brings the root open to 34 entries per link, but can also refuse a source that production admits under the same envelope.
- **D, sharing the ordinary owner walk across strata, removes four entries per link on each of the three bare routes.** The shared equation gives the same owner fact. Some work, read and certificate counters rose, so the measurements establish no general admission guarantee.

Production keeps its equations, admission policy and limits pending this decision.

Reviewed on `main` at `30b9149c`, after the nested receiver stack repair `57117d21` and the query-reuse change `1708b36f`. The source reports are the shared tasks *Reduce front-end query growth for long static open-reference chains* (its follow-ups) and *Make nested static open receiver walks stack-safe*. The second report was not available locally; its landed commit was checked directly. [Resolver design, § 3](static-structure-resolver-2026-10.md) · [Q1 contract](static-structure-query-contracts-2026-10.md) · [Lean/C# alignment](../../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md)

## The current cost

`OpenReferenceChainStaticWorkTests` pins the keys each further bare link adds. The C# harness counts below agree with it.

| Further link | Entries | Q1 | Q3 | Equation computations |
| --- | ---: | ---: | ---: | ---: |
| Root open | 51 | 27 | 17 | 93 |
| Body open | 36 | 12 | 17 | 63 |
| Dot route | 34 | 12 | 15 | 69 |

The root open adds exactly these keys over the body open (`ARootOpenLink_AddsExactlyTheOpenedNameSearch_OverABodyOpenLink`), in each of the three strata None, Lower and Formation:

- `OpenedBinding` for the row's name at the alias body, the program root and the prelude (3 × 3);
- the root's `OpenMatches` (3);
- the root's `DeferredOpenPresence` (3).

`StaticStructureQueries.Binding` computes the `Default` projection, which Q3's row target requests in each cycle stratum, and the `InferenceBinding` projection, which Q6 requests in Formation. Both first check for a written parameter or declaration at the current level. After that miss, `Default` reads the current level's `OwnedBinding`. `InferenceBinding` starts that walk at the parent to exclude the candidate's own inferred parameter. A non-bottom owner fact other than `Missing`, including `Bound`, is sufficient to return. With `Missing` and visible opens, the result is the opened binding. With Unknown and visible opens, a non-bottom, non-missing opened answer establishes `Bound`:

```csharp
if (owned.Kind != StaticFactKind.Missing && !owned.IsUnknown) return owned;
if (!context.HasOpens) return owned;
var opened = reader.Read(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OpenedBinding, name, stratum));
return owned.IsUnknown ? opened.Kind is StaticFactKind.Missing or StaticFactKind.Unknown ? StaticFact.Unknown : StaticFact.Bound : opened;
```

The engine is FIFO. A link's binding is computed before its owner walk, whose keys are still new. The owner walk soon finds the root's declaration, so the search answer is never used. The keys it created remain entries, and entries are permanent. Under a body open the link bodies see no `open`, so the search never starts. The root open target's chain walk in the None and Lower strata (`OpenStructure`, 2 keys per link) is demanded only by those strata's searches, so a change that avoids the searches removes 17 entries per link.

`Bound` refines to a parameter, a declaration or ambiguity (`StaticStructureQueries.IsRefinement`). It means that the name is bound although the selection is unresolved, so promotion is impossible. Structural readers treat it as unknown (`HasUnknownSelection`). Q6 treats it as definite: an inference binding of `Bound` makes the name no input of the body (`StaticStructureInputs.IsInput`). The engine solves from Unknown, and an ordinary dependency cycle receives no seed. A classification that is still Unknown at quiescence reaches Q7 as Unknown and is reported as `SelfDependentInferredParameters`.

## The lower bound is needed: B is rejected

**Reduced counterexample** (`TheOpenedNameSearch_DecidesABodyBelowACircularOwner`):

```text
L = { public x = { public x = 1 } }
P = {
    N = {
        open L
        public S = x
        0
    }
    N.S.x
}
5
```

`P`'s classification of `x` has two consistent answers. If `x` is `P`'s input, `S = x` reads that parameter, so the fallback `x` of `N.S.x` can be selected. If `x` is not an input, `open L` makes `S` a reference to `L.x`, which declares `x`, so the fallback is never selected. With no unique grounded answer, `P` is reported as circular. `S`'s own `x` is bound either way. The opened search finds `L.x` while `P`'s ownership is Unknown, and `Bound` decides that `S` has no input. Production reports one diagnostic, for `P`. Under B, the `Default` and `InferenceBinding` facts of `S`'s `x` stay Unknown, as do `IsInput` and `Inputs` of `S`. B therefore also reports `Cannot infer parameters for 'S' because their classification is circular (x)`. With `P(x)` written, the owner walk decides `S`'s `x` as that parameter on both routes, with no diagnostic.

B's equation is pointwise below production's, so its least solution is below production's. This counterexample shows that the inequality can be strict. On 16,483 programs extracted from the tests, B differs exactly on the four approved A.3 self-dependent witnesses (`StaticStructureWitnessSources`, A.3.1, A.3.2, A.3.3a and A.3.3b): nested bodies under an `open` become circular as well. The existing `AliasUnifyThirdReviewRegressionTests.ABodyWhoseInputsHaveNoConsistentAnswer_EndsItsRepetition_WithinItsBound` already fails under B, as do the new attribution and counterexample tests and the key-count and boundary pins (five failures in a mutation run).

## C: delay the search until quiescence

C keeps the equation and changes when its last branch is evaluated. While the owner fact is Unknown, the binding answers Unknown and asks the engine for one more run when ordinary work is quiescent. That run is a full evaluation of the production equation, and every later run of the key is full. A refined owner fact reruns the key earlier, as before. The scratch implementation adds a per-entry flag and a FIFO queue to `StaticQueryEngine.Get`, drained after the ordinary queue and before the decision observers, and creates no entry.

**Ordinary equations, within one admitted, uncancelled solve.** Hold the input syntax and imported facts fixed. Let F be the ordinary monotone equations with the same decided path outcomes and μF their least solution.

1. Every value C publishes is at most μF. Each step either leaves the key at Unknown or publishes F applied to a state that is at most μF by induction.
2. A key that still needs the opened search has a pending full run. A key that settles its owner first can discard the pending run because its new answer already uses the full equation. At finalization every reached ordinary key has evaluated the full equation on its last reads. A refinement of any such read would have queued the reader again.
3. Extend C's final state by μF on the keys C never reached. Each reached equation consulted only reached keys on its final branch, so its value is unchanged by the extension. At every unreached key, monotonicity and step 1 give F(extension) ≤ μF. Thus the extension is a pre-fixed point and bounds the least solution from above. Step 1 supplies the reverse inequality on reached keys.

Under the engine contract, successive consumers whose requests depend on earlier answers therefore see the same results. This argument needs a separate premise for `Follow`. A pure reference cycle receives OD-D's `Refused` value; the ordinary equations alone would allow bottom. The engine requires a successor to be definite and permanent before committing the edge. Extending the result to the mixed engine assumes that its path decisions and closure observers respect that contract under both schedules. The differential tests that premise on the reported inputs. Across a deferred compilation it also checks examples where different sets of external facts were frozen. There is no general end-to-end proof for that boundary.

C saves 17 entries and 31 computations per root-open link. The root open then costs what the dot route costs: 34 entries and the same admission boundaries. **Its admission effect is not monotone.** On a minority of programs the delayed facts are missing when other work needs them:

- In 12,614 of 79,237 programs the largest certificate callback graph grows, up to 3.4 times (17 → 58 live records). In the three largest cases inspected, the peak moves from an `EmptyOpenNamespace` certificate to a `MissSelection.FallbackParticipation` certificate. That certificate must over-approximate bindings that the production search had already decided.
- In 6,290 programs work grows, by at most 29.8%. Reads grow in 1,644 programs (at most 27.3%) and peak storage in 550 (at most 4.9%).
- In 22 programs entries grow, by at most 14.4% (250 → 286). In one of them, `open { public S = … }, L0` makes `S` ambiguous. The early search would have decided that ambiguity immediately. Without it, other computations walk `L0.S`.
- The identity of the refusing bound can change at an edge. At 1 MiB a 26-link root-open chain is refused by both routes. Production refuses it through the certificate callback graph's entry bound, C through the engine entry bound. The diagnostic code is the same, but its sentence differs.

B shows the same certificate growth, so the growth comes from the missing early facts and not from the extra full runs. Placing the queue later would delay those facts further, so it is not expected to remove the growth (not measured).

## D: share the ordinary owner walk across strata

`OwnedBinding` reads its level's written parameters and declarations, Q6's `IsInput` (which has no stratum) and the same projection in the same stratum at its parent. Fix the Q6 answers, including Unknown. At the outermost level there is no parent read, so all three copies agree. At each child, the local inputs and the parent's answer agree by induction on lexical depth. This holds for every Q6 assignment, including ones in which Q6 depends back on ownership. Substituting the common walk into Q6 thus gives the same feedback equations. Equivalently, iteration from bottom keeps the three copies equal at every simultaneous step, so identifying them preserves the least solution.

In `StaticKeys.cs`, `StaticQueryKey.Project` already canonicalizes `OpenHeadBinding` to Formation. D canonicalizes `OwnedBinding` to Formation **within its own projection**. These projections have different root and prelude rules. Key equality retains the projection, contextual scope, name and other fields. Opened-name and target-cycle keys keep their stratum. `TheOwnerWalk_HasTheSameFact_InEveryStratum` compares the kind and selected scope/property identity on the chain families, the reduced counterexample, A.3.2 and a strata-0 witness. A mutant whose None-stratum owner walk ignores the level's own input fails five of its ten programs.

D removes 4 entries per link on all three bare routes: two owner-walk keys at the alias body and two at the root. Across the measured corpora it never increases entries, dependencies or peak storage. Worklist events grow in 2 programs (at most 1.1%), charged work in 10 (at most 3.5%), reads in 388 (at most 6.6%) and a certificate peak in 10 (at most 1.49 times). Checking both sides of the byte envelope in whole KiB for those ten certificate cases, D admitted each at a lower setting than production.

## Measurements

Deterministic counts come from a scratch build of `30b9149c`. Its production setting reproduces the three bare-route key counts pinned in `OpenReferenceChainStaticWorkTests`. To repeat the per-link measurement, parse the fixture's `Source(family, n)` with `Parser.ParseObserved` at 100 and 200. Subtract `StaticQueryEvaluations.Count` (distinct keys) and `StaticQueryEvaluationCount` (equation computations) respectively, then divide by 100. For an edge, set `RunOptions.SourceProcessingLimits.MaxStaticStructureBytes` on `Parser.Parse` and check the two adjacent lengths for `StaticStructureLimitExceeded`. The bare sources contain no loads or imported static facts.

The scratch harness used modes `0` (production), `1` (B), `2` (C), `0s` (D) and `2s` (C + D). For example, its commands were `keysmode 2 root-open 100 100`, `boundarymode 0s root-open 1048576 16 20` and `deferred 0 2`. The harness and campaign outputs were local validation artifacts. The tracked production checks can be run with `dotnet test dotnet/tests/KatLang.Tests --filter FullyQualifiedName~OpenReferenceChainStaticWorkTests`.

| Configuration | Root open | Body open | Dot | Root-open computations |
| --- | ---: | ---: | ---: | ---: |
| Production | 51 | 36 | 34 | 93 |
| B (drop) | 34 | 36 | 34 | 62 |
| C (delay) | 34 | 36 | 34 | 62 |
| D (share) | 47 | 32 | 30 | 91 |
| C + D | 30 | 32 | 30 | 60 |

Last admitted chain length, with the next length refused (binary search, both builds deterministic):

| Route, envelope | Production | B or C | D | C + D |
| --- | ---: | ---: | ---: | ---: |
| Root open, 1 GiB (default) | 20,556 | 30,836 | 22,306 | 34,947 |
| Root open, 64 MiB | 1,281 | 1,923 | 1,390 | 2,179 |
| Root open, 1 MiB | 16 | 25 | 18 | 29 |
| Body open, 1 GiB | 26,883 | 26,883 | 29,955 | 29,955 |
| Body open, 64 MiB | 1,676 | 1,676 | 1,868 | 1,868 |
| Dot route, 1 GiB | 30,836 | 30,836 | 34,947 | 34,947 |
| Dot route, 64 MiB | 1,923 | 1,923 | 2,179 | 2,179 |

Both sides of the shifted 1 MiB and 64 MiB edges were checked for every variant. A program that production refuses but a variant admits has the diagnostics, elaborated-tree digest and consumer answers that production gives under a larger envelope. For example, the 17- and 25-link root opens at 1 MiB under C match production at 2 and 4 MiB, and the 1,282- and 1,923-link ones at 64 MiB match production at 128 MiB. Each variant's first refused length reports `StaticStructureLimitExceeded`.

Release `Parser.Parse` times in milliseconds are the median of three fresh processes (`DOTNET_TieredCompilation=0`, one Windows machine, the scratch build in each setting):

| Root-open links | Production | C | D | C + D |
| --- | ---: | ---: | ---: | ---: |
| 5,000 | 845 | 532 | 791 | 515 |
| 10,000 | 1,994 | 1,318 | 1,860 | 1,251 |
| 20,000 | 4,270 | 2,789 | 4,367 | 2,835 |

At 10,000 links the root open allocates 601.2 MiB in production, 484.8 under C, 594.2 under D and 465.5 under both. Under D, the 10,000-link body open takes 1,442 → 1,391 ms (549.9 → 522.0 MiB) and the dot route 1,108 → 1,077 ms (451.9 → 426.7 MiB).

**Differential.** The scratch harness compared the two settings in the same process for each of 79,237 inputs: 96 members of 16 chain families, 2,658 conformance sources and probes, 16,483 test literals and 60,000 seeded programs. The seeded programs vary nested inferring bodies, written, dotted, inline and member-path opens at the root and in bodies, shadowing, prelude names, fallback cycles, reference chains, genuine reference cycles and explicit parameter lists. The observations were ordered diagnostics and digests of the public elaborated tree and consumer key/fact-kind pairs. The harness also compared rendered values on shared engine-key labels. It groups by source location and declaring context, renders some payloads by type, and cuts a tree walk at depth 400. Equality here is evidence about those observations. Seven loading programs additionally ran through `KatLangEngine.RunAsync` with an in-memory downloader, including selected deferred branches. C, D and C + D agreed on the recorded outcomes and common fact summaries. B reported the counterexample's extra diagnostic inside a deferred branch.

Two existing corpus controls isolate the owner ordering. In `hunt-open-owner-walk-before-opens`, every setting evaluates the enclosing `X = 9` in the presence of an opened `X = 1`. In `hunt-open-prelude-before-opens`, every setting reports the bare prelude `count`'s arity error with an opened `count = 7`. The explicit-parameter control of the circular witness evaluates to 5 in every setting.

| Configuration | Observable differences | Different common fact summaries | Entries | Programs with more entries |
| --- | ---: | ---: | ---: | ---: |
| B (drop) | 4 test literals (the A.3 witnesses) and the counterexample | yes | fewer | 22 |
| C (delay) | 0 | 0 | 31,387,446 → 28,223,270 (−10.1%) | 22 |
| D (share) | 0 | 0 | 31,387,446 → 29,106,244 (−7.3%) | 0 |
| C + D | 0 | 0 | 31,387,446 → 27,357,865 (−12.8%) | 8 |

## Which inputs change admission

Admission charges actual work against operation-scaled bounds (`StaticStructureAdmission`). For a program of `facts` admitted nodes and edges under an envelope of `E` bytes:

| Bound | Size | What these proposals move |
| --- | --- | --- |
| Entries | min(E / 1 KiB, 4,096 + 128 · facts) | the keys removed per link. Under C, rarely, keys that a delayed decision makes other work create |
| Callback-graph entries | entries + live certificate records ≤ the entry bound | under B and C, larger `FallbackParticipation` graphs; D increases the peak in 10 programs |
| Work | 16,384 + 1,024 · facts | computations and adapter work: fewer per link, more on C's minority |
| Reads | 65,536 + 4,096 · facts | the same |
| Storage | E / 64 slots | 4 per entry, 2 per dependency, the read-buffer reservation, metadata, leases and callback records |
| Refinements | 4 per key | no refusal difference in any compared program |
| Deferred units | 2 metadata slots when freezing a new eligible fact, then 8 retained slots plus the length of any array payload in the next unit | the set of exported keys can differ. `Freeze` skips unresolved selections and pending matches. Context and syntax indexes also have retained charges |

C can change charged work when a name below an open has undecided ownership. D can share an entry when the same contextual owner walk is demanded at multiple strata. Either affects the admission verdict only when a bound is crossed. For example, at 1 MiB production admits the root-open fixture through 16 links, D through 18, C through 25 and C + D through 29. At 26 links C and production both refuse, with different bound details.

The opposite direction can also be observed. In this reduced source both opens provide `S`, and the receiver in `S.N` requires selection:

```text
L0 = { public S = P.R }
P = {
    open { public S = 12 }, L0
    S.N
}
P
```

In whole KiB the first envelope that completes analysis is 299 for production, 314 for B or C, 296 for D and 310 for C + D. Each immediately smaller envelope refuses. At 299 KiB production reports `AmbiguousOpen`; C also reports `StaticStructureLimitExceeded` at the 4,784-slot storage bound. At 314 KiB both complete with the ambiguity alone. Replacing `S.N` by `S` gives a control: production and C both complete at 285 KiB and both refuse at 284 KiB.

Stack and cancellation require separate observations. The iterative resolver and nested-receiver stack fixture exercise traversal depth. The semantic differential compares answers when both routes complete within their envelope. The engine polls cancellation before each computation. In the scratch C queue, `TryQuiescent` can skip several obsolete records before returning a runnable entry; those skips have no cancellation poll or work charge, and the extra queue has no storage charge of its own. The experiments used no cancellation injection on the variants. A production C design would have to specify and measure those costs and polling points.

## Nested receiver source witness

The shared corpus had no source program for nested member receivers: the Lean guards of `57117d21` are host-built (`afReceiverChain*` in `CoreTests/AliasForwarding.lean`). `open-nested-member-receivers-reach-the-written-depth` in `conformance/features/member-and-open-paths.json` adds one. Its member `N` alternates between two libraries. `C3 = C2.N`, `C2 = D2.N`, `D2 = C1` and `C1 = C0.N` nest three member-path receivers with a bare reference between two of them. Opening `C3` and `C2` gives the hand-derived `S[2, 1]`. The control, `dot-nested-member-receivers-reach-the-written-depth`, reads the same references through ordinary dot access and gives the same answer. Both are Lean-guarded through the encoder-derived program (`LanguageSpecCases.lean`). The witness is small, so it pins answers only. Deep chains on small threads stay in `EvaluatorOpenChainStackProcessTests`, and cancellation inside the walk stays in `OpenStructureChainTests`.

## Owner decisions

1. **D:** adopt it as a key-projection change beside `OpenHeadBinding`. It moves the pinned counts (51 → 47, 36 → 32, 34 → 30) and the 1 MiB root-open edge (16 → 18), with the boundaries above.
2. **C:** an engine extension that brings root opens to dot-route admission. It is worth having only if long root-open chains matter and the minority increases are acceptable. Before landing it, a follow-up should explain why `FallbackParticipation` certificates grow and whether they can read the same decisions.
3. **B:** keep it rejected unless the language accepted reporting nested bodies under a circular owner as circular, which would be a semantic change.
