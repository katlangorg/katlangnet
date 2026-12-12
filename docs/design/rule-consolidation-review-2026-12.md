# One rule in place of many: duplicate names, declaration identity, detached reuse and `Algorithm` · December 2026

**Status update, 2026-12-11.** The owner made the following decisions on 2026-12-10. The original review follows.

- **A-1 (§2)** landed in [`70429f81`](https://github.com/katlangorg/katlangnet/commit/70429f817f184e3e77cc64a3bab7ad4e8a2e713b). The owner dropped the held opened-provider task (A5).
- **B-2 (§3)** landed in [`2d8f1734`](https://github.com/katlangorg/katlangnet/commit/2d8f17346ae5d5b2c610cd50a5f37651b94942f3), with follow-up commits [`804b137a`](https://github.com/katlangorg/katlangnet/commit/804b137aca7022d5b7f561ed056ecc04c8e0dbd4) and [`01a8ce32`](https://github.com/katlangorg/katlangnet/commit/01a8ce326859d21c55e6e205b3bdf6c45b328bd5).
- **C1-c2 (§4)** is the direction for detached reuse, starting with the model. The [owner-establishment model](detached-reuse-owner-establishment-model-2026-12.md) landed in [`7cbc547f`](https://github.com/katlangorg/katlangnet/commit/7cbc547f0ffec0a88396a49d646607d43ea562b0). R-1 remains in force.
- **C2-1 (§4.3, option C-2)** selects ordinary member lookup for `Algorithm` with its fallback on a miss. It is implemented over `9e8d6d07`, with the owner's two decisions of 2026-12-11 on its delivery: the changed outcomes are confirmed, and a chain of `.Algorithm` links over a receiver without that member needs host stack in proportion to its length.

The [Constitution review log](../constitution/constitution-review-log.md) records A-1 and B-2 under 2026-12-10 and C2-1 under 2026-12-11.

**Status: a review that prepares owner decisions. It changes no rule.** No source, test, Lean file, generated file, rule document, ledger row or Constitution text was changed for it. Observations are from `main` at `f59c8c0d` on 2026-12-09.

**What it finds.** In three areas one underlying rule is enforced one route, one field or one spelling at a time. Each area has a basic rule that covers most of the special cases. The witnesses below distinguish the options on current `main`. They give lower bounds on the programs affected.

| Area | Recommended basic rule | What it replaces | Programs that change |
| --- | --- | --- | --- |
| A. A name declared twice | A submitted program in which any level declares a name twice is refused before evaluation (A-1) | Repeated refusals at body entry, parent lookup, direct selection and navigation of open targets, plus the held provider rule | Host-built trees whose duplicate nothing reads today (§2.4) |
| B. One identity, one declaration | Every occurrence of a declaration identity is the same written declaration, compared whole, with one listed set of permitted differences (B-1) | Six conflict kinds in Lean, two comparison files in C# | An alias with conflicting targets in different owners becomes invalid. Provider and cache outcomes also depend on how the owner defines a view (§3.4) |
| C1. Detached reuse | A binding is established under its own owner, whoever demands it first, so a retained result needs no record of what its computation read (C-1, mechanism (c2)) | The input record of R-1, its enumerated read sites and the emission of its two reuse-refusal reasons | Programs that R-1 refuses today and some that fail in one row order only (§4.5) |
| C2. The member name `Algorithm` | `Algorithm` is an ordinary member name with one fallback on a miss; selection is decided when a supply needs it and access when the edge is used (C-2) | The spelling tests in alias classification, loop setup and route recording | Dotted loop steps over a static receiver, aliases through a run-time alias (§4.5) |

**How to read the evidence.** A statement marked **[run]** is an output observed in this review on `f59c8c0d` through the public entries `KatLangEngine.Run` and `RunAsync` (source) or `Evaluator.Run` and `RunAsync` (a host-built tree); the synchronous and asynchronous results agreed for every witness. **[read]** is a statement taken from reading source, Lean or documents at that revision, and was not executed. **[judgment]** is this review's assessment. Every "after" outcome under a candidate rule is a judgment: no candidate was implemented.

## 1. Method and measures

- **Witnesses.** The original probe ran 118 programs (35 in A, 30 in B, 53 in C). Four additional review witnesses cover a legal clause group, an alias shared between owners and a runtime loop step at two counts, each through both public entries. A host-built tree is written below in KatLang notation with ` / ` between lines, and marked *host-built* where source cannot express it. §8 gives the commands. For A and B the inventory's HP IDs refer to `HostParentDifferentialCorpus`, the checking class `HostParentDifferentialTests` and the generated Lean guard file `CoreTests/HostParentDifferential.lean`. The proof modules named without a path are under `lean/KatLangArityLaws/` unless identified as core guards.
- **Compiled programs.** [run] The census examined 2,698 available roots from 2,816 sources and probes in `conformance/features/*.json`. It skipped ten texts containing `load(` and obtained no root for 108 others. Of 9,379 declaration identities, none is held by two algorithm objects. A positive control (the tree of B-V1 below) reports one. So no compiled program of that corpus holds two views of one declaration. Programs that load modules were not measured.
- **The triage figures, rechecked.** [run] `AdmissionViolation` in `lean/KatLang.lean` has 13 constructors at `aa559c29` and 22 at `acb2cf2a` and at `f59c8c0d` (the triage said 12 and 21; the growth of nine agrees). The seven documents under `docs/design/language-rules/` (README included) were 556,504 bytes at `640c11d5` (2026-10-15) and are 1,955,162 bytes now. The Constitution has 51 dated notes at `f59c8c0d` and had 50 at `acb2cf2a`; a text search finds `R-1` in 15 of them and `.Algorithm` in 11 (the triage said 17 and 12; the difference is in what counts as citing).
- **Where the rules are counted.** [run] Counting text lines, including definitions and comments, `lean/KatLang.lean` mentions `memberDuplicate?` on 15 lines, `parentPropertyDuplicate?` on seven and `openTargetHeadDuplicate?` on four. The literal `"Algorithm"` occurs on seven lines. The later removal estimates use textual references as an upper bound on the affected surface. They do not measure independent semantic rules.

The triage and execution revisions differ by one commit. At `f59c8c0d`, the new host-parent open-lookup evidence in `HostParentDifferentialTests` does not change A-U7. Earlier decisions A3, A4, B6, B7 and G6 were already on the triage baseline. The inventories use decision dates where known and mark queued work separately.

## 2. Area A — a name declared twice

A valid source scope has one property per name after clause grouping. For example, `F(0) = 1` followed by `F(n) = n` and `F(0)` returns `1` [run, Review-A0]. Those clauses form one property. Two ordinary definitions of the same name produce a diagnostic wherever they stand. [run] `Mid = { D = 1 / D = 2 / 0 }` followed by `5` is `DuplicateProperty` ("Property 'D' is already defined.") although nothing reads `Mid`, and so is a duplicate inside a never-called `F(x)`. Only a tree a host builds reaches the evaluator with one. Everything in this area is about those trees.

### 2.1 Inventory

| # | Rule | Decided | Where it lives | Problem it solved |
| --- | --- | --- | --- | --- |
| A0 | The parser refuses a second definition of a name in any algorithm, evaluated or not | Present by 2026-04-06 (`adbfd4ed`) | Constitution PROP-01 and RUN-07(e); `Parser.cs`, `ParserTests.Parse_DuplicateProperty_ReportsError` and the mixed-visibility and clause-pattern controls | The law itself |
| A1 | An algorithm whose body is entered is checked for a duplicate before its output | 2026-04-06 (`fe613f6a`), body-entry order pinned 2026-12-08 (`afbb29d5`) | Lean `ActivatedBody.admissionError?`; C# `Evaluator.OutputRowsAccessError` and `AlgorithmAccessors.FirstDuplicateProperty`; ledger E-27, E-34; `BodyAdmission*.lean`; `WideBodyDuplicatePropertyCheckTests`; HP-41 | A host-built body with a duplicate |
| A2 | A parent search refuses when the nearest level declaring the name declares it twice | 2026-12-05, option 2 of mutation-campaign gap G3 | PROP-01 qualification; `ownership-and-lookup.md` § Ownership-first lookup; ledger E-29; Lean `parentPropertyDuplicate?`; C# `Evaluator.TryFindParentProperty`; `ParentPropertyLookup.lean` and its guards; `StructuralParentLookupTests`; HP-33a…o | A host level whose body is never entered was searched and its first declaration chosen |
| A3 | A dot edge `R.n` refuses when `R` declares `n` twice, on every use, before access and before a miss route | 2026-12-07, option 2 (landed in `69d57772`) | PROP-01 qualification; `ownership-and-lookup.md` § Dot-call resolution and missing members; ledger E-39, E-30; Lean `memberDuplicate?`; C# `Evaluator.LookupMemberNotingRepeat`, `PropertyBindingIndexCache`; `DotMemberDuplicateRefusal.lean` and its guards; `DotMemberDuplicateRefusalTests`; HP-40a…q | A dot edge reads a receiver's structure without entering it |
| A4 | An `open` target's member step through `R.n` refuses in the same way | 2026-12-09, option 1 (`7aece404`) | The same PROP-01 qualification; ledger E-39; Lean `openTargetHeadDuplicate?` and the step check; `OpenStepDuplicateRefusal.lean` and its guards, `OpenStructureHeadCheck.lean`, `OpenTargetHeadPrecheck.lean`; C# `ResolveOpenPropAccess` for the written edge and `OpenStructure` for a crossed reference, Lean `resolveAlgForOpen` and `openNavigateWith`; `OpenTargetStepDuplicateRefusalTests`; HP-43a…aa | The `open` route walked target steps with a lookup of its own |
| A5 | A name that an opened provider declares twice is refused | Decided 2026-12-09, option 1; not implemented, task held | Lean `lookupOpenProperties` still selects through `lookupPropDefPublic?`, the first public declaration; C# `LookupOpens` and `LookupPublicPropBinding`. HP-43 covers target navigation, while A-U7 and its variants exercise the provider itself | The opened-name search is a fourth lookup with its own selection |
| A6 | Loop-step bodies repeat the body check | Body rule retained across loop strategies, consolidated 2026-12-02 and made pure 2026-12-04 | C# `Evaluator.Loops.cs` (`FirstDuplicateProperty`), `LoopOptimizer.cs` | The optimized loop paths bypass the ordinary body entry |
| A7 | Qualifications that each route rule carries | With A2…A4 | "A nearer unique declaration still shadows it", "a duplicate of another name refuses nothing", "before its access is checked, before either declaration runs and before a miss route is taken" | Each fixes how far one route's refusal reaches and when |

### 2.2 Candidate rules

- **A-1, the whole program.** A submitted program in which any algorithm or host-supplied parent scope declares a name twice is refused with `DuplicateProperty` before any row is evaluated, in Lean and in C#. A body that does not exist at admission is checked when it is produced.
- **A-2, one selection.** Selecting a name from a level's declarations refuses with `DuplicateProperty` when that level declares the name more than once, whichever lookup asks. A duplicate that no selection meets refuses nothing.
- **A-3, the list as it stands.** Each route keeps its own refusal, and the held task adds the opened-provider route.

### 2.3 How each special case falls under each candidate

| Special case | A-1 whole program | A-2 one selection | A-3 keep |
| --- | --- | --- | --- |
| A0 parser | Unchanged; A-1 is the same law for trees | Unchanged | Unchanged |
| A1 body admission | Covered and removable for a submitted tree. Kept only for a body produced later | **Inconsistency needing a decision:** it refuses a duplicate of a name nothing selects, which A-2 says refuses nothing | Kept |
| A2 parent search | Covered and removable | Covered: one instance of the selection | Kept |
| A3 dot edge | Covered and removable | Covered | Kept |
| A4 `open` target step | Covered and removable | Covered | Kept |
| A5 opened provider | Covered and removable at lookup | Covered if multiplicity counts private as well as public declarations (A-U7p/q). Counting visible declarations only would preserve both values | Kept as the held change |
| A6 loop-step bodies | Covered and removable | As A1 | Kept |
| A7 qualifications | All three disappear: no admitted level holds a duplicate | Become one sentence of the selection rule | Kept, one set per route |
| Which error wins when a row before the duplicate fails | Covered. Admission precedes row errors, so the duplicate wins (A-U11). A separate ordering decision governs two admission failures | Unchanged | Unchanged |

### 2.4 Consequences

**Programs whose outcome changes under A-1.** All are host-built; all [run]. Under A-1 each becomes `DuplicateProperty` before any row. Under A-2 the rows marked † change at the read if multiplicity counts all declarations of the selected name. Pure selection would also admit entered bodies with an unused duplicate: A-T2 would return `0`, A-T3 `5`, A-T6 `3` and A-U10b `7` where they report `DuplicateProperty` today. Keeping A1 as an explicit exception preserves those four refusals. A-3 keeps A1 and changes the opened-provider reads when the held decision lands.

| Id | Host-built tree | Today |
| --- | --- | --- |
| A-U1 | `Mid = { D = 1 / D = 2 / 0 }` / `5` | 5 |
| A-U2 | `Mid = { D = 1 / D = 2 / E = 5 / 0 }` / `Mid.E` | 5 |
| A-U3 | `D(r) = 999` / `Mid = { E = 1 / E = 2 / 0 }` / `Mid.D`: a miss beside a duplicate takes the extension | 999 |
| A-U4 | `F(a, b) = b` / `F(Mid.D, 5)` over two `D`: the selection is never demanded | 5 |
| A-U5 | `F(x) = { D = 1 / D = 2 / x }` never called / `5` | 5 |
| A-U6 | A host level `{ W = 1 / V = 5 / W = 2 }`; a child reads `V` | 5 |
| A-U7 † | `Mid = { public D = 1 / public D = 2 }` / `Inner = { open Mid / D }` | 1; with the declarations reversed, 2 |
| A-U7c † | The same with `D(x)` declared twice, called `D(3)` | 13, the first declaration |
| A-U7p, A-U7q † | The first and second definitions return 1 and 2. In A-U7p only the second is public. In A-U7q only the first is public | `2` and `1`, respectively |
| A-U8 | The opened provider duplicates another name; the reader reads `E` | 5 |
| A-U10 | A clause family whose unselected branch body holds a duplicate | 1 |
| A-U11 | Rows `(1 / 0), Mid.D` over two `D` | `DivisionByZero` (A-1: `DuplicateProperty`) |
| A-U13 | An alias with two own `X` that nothing reads | 5 |
| A-U14 | A host level with a duplicate that the child's own declaration shadows | 7 |
| X-A1, X-A2 † | The root, or a host level, opens a provider declaring `D` twice and reads `D` | 1 |

**Programs that are refused today and stay refused under A-1** [run]: a dot read `Mid.D` over two `D`, the value of `Mid`, a root with two `D`, a host level read through a parent search, an `open Mid.D` step, a called `F` whose body holds a duplicate, a host level declaring `F(x)` twice and called, a selected clause body, a carrier alias read by `A.X`, and `Mid.Arguments` over two members named `Arguments`. Each is `DuplicateProperty` today at the route that meets it.

**The precedent for A-1.** [run] The evaluator already refuses a tree before any row for a shape that nothing reads: a never-called `F(x)` with written parameters and no output (`ExplicitParametersRequireOutput`), a never-called clause family with unequal branch arities (`BranchArityMismatch`), and a never-read alias `A = 1 + 2` (`IllegalInEval`). RUN-07(e) lists these as the pre-evaluation gate and states that static errors reject the program whether or not anything is demanded. `DuplicateProperty` is the one front-end family of PROP-01 that the gate does not repeat for host-built trees.

**The pinned corpus.** [read] Of the 18 cited host-parent controls, 14 return a value today (HP-33g/h/i/j/k/n, HP-40n/o/p/q, HP-43u/v/y/z). Four already fail for another reason (the missing member or provider in HP-43w/x/aa and missing output on the explicit call in HP-41c). A-1 changes the former to refusals and can change which error the latter report. Keep both the positive controls and priority witnesses when consolidating the route tests.

**Lean impact.** [judgment] A-1 is one more check in `checkProgramAdmission` and `checkAlgorithmAdmission`: a graph traversal checking each ordered property list once (`Algorithm.findDuplicatePropName` already defines the first duplicate for an algorithm; include `ScopeCtx` lists as well). Its position in the admission order decides which error wins for a tree that breaks two rules, and is pinned once. After it, the duplicate arms of `parentPropertyDuplicate?`, `memberDuplicate?`, `openTargetHeadDuplicate?` and `ActivatedBody.admissionError?` cannot fire on an admitted program. Removing them needs one invariant, that each reached level is duplicate-free, whether it came from the admitted graph, evaluator construction or a later materialization. The C# host contract requires collections to stay fixed during a run. Revalidate each new submission. No preservation theorem was checked here. Keeping them as unreachable arms needs no proof and removes no code. A bridge from the current check to the new admitted set would add proof work. Earlier admission layers range from 236 to 524 lines; that is context for cost, not a required layer size. A-2 changes body admission if the pure selection reading is adopted. It puts the lookup checks behind one selection function and changes `lookupOpenProperties`.

**Performance risk.** [judgment] Low for A-1. The C# gate already visits every node of the submitted graph once, and the duplicate verdict of a property list is already computed and kept per list (`PropertyBindingIndexCache`). The new cost is that verdict for lists nothing reads: linear in the declared names, with the existing hashed path above 16 names. It should be measured on a wide host tree before it is adopted. A-2 adds a multiplicity check on the provider route and must preserve the indexed wide-list lookup. A-3 keeps that localized cost and the current admission checks.

**What could be removed under A-1.** [judgment, upper bounds from file sizes] C#: up to 11 refusal sites and the repeat-noting lookups. Tests: `DotMemberDuplicateRefusalTests` (376 lines), `OpenTargetStepDuplicateRefusalTests` (465), `WideBodyDuplicatePropertyCheckTests` (374) and the duplicate part of `StructuralParentLookupTests` (551), replaced by one admission table. Lean: these routes have proof and guard modules such as `DotMemberDuplicateRefusal` and `OpenStepDuplicateRefusal`. Their existing theorems and historical premises still need to be accounted for. The savings estimate assigns zero deletions to frozen modules, guards and ledger history. About 5,700 characters of active lookup guidance are candidates for compression under A-1. A-2 could instead consolidate the selection checks while keeping lazy timing and its tests. A-3 removes no route code, guards or documentation.

### 2.5 Owner decision A

Source cannot express these programs, so the examples are host-built trees. The source form shows what the same law already does to written programs.

```katlang
Mid = {
  D = 1
  D = 2
  0
}
5
```

As source this is `DuplicateProperty` at parse time. As a host-built tree it returns `5` today.

1. **Option A-1, refuse the whole program (recommended).** The tree above is `DuplicateProperty` before any row, like the source. The opened-provider case (`Inner = { open Mid / D }` over two public `D`, which returns 1 or 2 by declaration order today) is refused at admission.
2. **Option A-2, refuse at the selection.** The tree above stays `5`. A read of `D`, by any route including the opened one, is `DuplicateProperty`. One further choice is needed: whether a body that is entered still refuses a duplicate of a name nothing reads.
3. **Option A-3, keep the routes.** Release the held task and add the opened-provider refusal on the provider lookup.

**Recommendation: A-1.** It has no exception and one sentence. It is what source already does, so a host-built tree and a written program follow one law. It needs no lookup route to know about duplicates, which is what a second implementation can follow. It does not conflict with lazy timing: a duplicate is the shape of a declaration list, not a computation, and RUN-07(e) already refuses shapes before running. It is the rule that the stated preference "statically impossible programs are refused before running" describes. Its cost is the visible change of §2.4 for hosts that submit a tree with an unread duplicate, and 14 cited successful corpus controls and four existing error-priority controls.

## 3. Area B — one declaration identity, one declaration

A host shares a declaration identity by copying an algorithm record and changing a field (`a with { … }` in C#; an explicit identity number in a hand-built Lean input). The evaluator's keys read that identity, so two different things under one identity can stand for each other. Each rule below closes one field.

### 3.1 Inventory

| # | Rule | Decided | Where it lives | Problem it solved |
| --- | --- | --- | --- | --- |
| B1 | Two aliases of one declaration in one declaring scope name one written target | 2026-12-04, option B | Constitution FWD-03, first host qualification; Lean `aliasDeclarationViolation?` (`aliasTargetsAgree` over the printed written target); C# `AliasDeclarationTargets.cs`; `AliasDeclarationConverse.lean`, `CoreTests/AliasDeclarationIdentity.lean`; `AliasDeclarationConflictAdmissionTests`; HP-34, HP-36 | One binding cell served two targets |
| B2 | They also agree in kind, own `open` targets and own declarations | 2026-12-07, option 2 | FWD-03, second qualification; Lean `aliasDeclarationFieldViolation?`; frozen layer `AliasFieldAdmission.lean`; `AliasDeclarationFieldAdmissionTests`; HP-37 | The same for the other fields of an alias |
| B3 | A number in a written target is its stored representation | 2026-12-08, option 2 | FWD-03, third qualification; C# admission; `AliasDeclarationTargets.SameLiteralRepresentation` compares all 128 bits. `LeanAstEncoder.RequireParsedRepresentation` rejects a literal where encoding would lose this distinction; HP-36u, v | `1` and `1.0` printed alike in one engine only |
| B4 | One shared property identity is one property definition; one owner declaration with different property lists needs distinct view tokens | 2026-12-07, option D; Lean only | RUN-07(e); `evaluator-and-hosting.md` § Zero-argument property cache (identity rules); Lean `declarationIdentityViolation?`; `IdentityCoherenceAdmission.lean`, `CoreTests/DeclarationIdentityCoherence.lean` | A hand-built input merged two owner views into one cell |
| B5 | One owner declaration with different `open` lists needs distinct view tokens (Lean only); two standalone algorithms of one declaration have one written body (both engines) | 2026-12-08, option 4 | RUN-07(e); Lean `declarationStructureViolation?`; C# `AlgorithmDeclarationBodies.cs`; `DeclarationStructureAdmission.lean`, `CoreTests/DeclarationStructure.lean`; `AlgorithmBodyAdmissionTests`; HP-42 | A copy with a changed body ran under the original's keys |
| B6 | An alias's own lists are compared by their written contents, and a rebuilt list is another view | 2026-12-09, option A | FWD-03, fourth qualification; `AdmittedAliasViewReplayTests`; HP-38a…m | Recorded the existing meaning of list storage |
| B7 | An elaboration that changes a written body has an identity of its own, so compiled programs are judged like any other | 2026-12-09, option 2 (`cd429b75`) | RUN-07(e); C# `FrontEndElaborations`, `DeclarationIdentity.Written`, `AlgorithmBodyAdmissionTests.DifferingElaborations_OfASharedBody_HoldTheirOwnIdentities_OfOneWrittenDeclaration`. Lean receives the identified tree; E-6 applies ordinary admission | The compiler's own output broke B5 |
| B8 | Apply the same body check when a selected deferred branch first materializes, before evaluating or publishing it | 2026-12-09, option 1, queued | C# `AlgorithmDeclarationBodies.Scan` visits a placeholder's host parent and skips its unavailable body. `DeferredBodyEvaluatorAdmissionTests` pins the separate structural boundary. Lean has no downloader or deferred compiler. No landed cross-materialization identity guard was found at this revision | A conflict can span the initial graph and the newly available body, or two reached materializations. Comparing only the new body with itself misses both |
| B9 | A submitted tree holds none of the four internal pipeline steps | 2026-12-08, option 4; Lean only | RUN-07(e); Lean `internalStepViolation?`, constructors `internalMaterializer`, `internalMapElement`, `internalFilterVerdict`, `internalTakeVerdict`; `MaterializerAdmission.lean`, `InternalStepAdmission.lean` | A hand-built input could call an evaluator-internal step |
| B10 | The frozen layers | With each rule | `PureAdmission`, `TypedAdmission`, `HostActivationAdmission`, `AliasFieldAdmission`, `IdentityCoherenceAdmission`, `MaterializerAdmission`, `InternalStepAdmission`, `DeclarationStructureAdmission` (3,230 lines) | Each added check keeps the former check provable |

[read] Lean holds five occurrence structures and six comparators for B1…B5, and six `AdmissionViolation` constructors. C# holds two comparison files of 566 and 516 lines that already share one written-target comparison.

### 3.2 Candidate rules

- **B-1, one comparison with one list of permitted differences.** All occurrences of an identity in one program, including a later materialization, must agree on the written declaration across declaring scopes. Wiring and sharing may vary, and a standalone owner's opens and own properties may vary only as a distinct view.
- **B-2, no views in a submitted program.** Every occurrence of a declaration identity is the same written declaration, compared whole, opens and own declarations included; only wiring and representational sharing may differ. Equal rebuilt lists denote the same view for provider and cache identity, and a change to their written contents requires a fresh declaration.
- **B-3, the rules as they stand,** with deferred materializations added as the next one.

**The internal-step reservations are one rule** under every candidate: *a submitted program holds no evaluator-internal operation.* [read] `internalStepViolation?` currently tests the entire input up to four times. Priority is materializer, map, filter, take, regardless of traversal order. One constructor can carry the operation and retain all four messages and that priority. A one-pass implementation can remember the highest-priority operation seen. C# has no corresponding public builtin value. Normal source `map`/`filter`/`take` still create internal steps during evaluation.

### 3.3 How each special case falls under each candidate

| Special case | B-1 one comparison | B-2 no views | B-3 keep |
| --- | --- | --- | --- |
| B1 alias target | Covered by whole comparison. Removing the declaring-scope restriction changes Review-B1 | Covered with the same change | Existing exception for distinct declaring scopes is kept because their binding cells differ |
| B2 alias kind, opens, own declarations | Covered | Covered | Kept |
| B3 numbers by stored representation | Covered: "written" means the stored form, stated once (B-T6 and B-C4 below) | Covered | Kept, stated per rule |
| B4 property identity | Covered: a property is a declaration compared whole | Covered | Kept |
| B4, B5 owner views and owner opens | **Real exception to keep:** explicit views let one written body resolve names in different environments | Covered for written declarations. Module provenance and invocation wiring still need their own identities | Kept |
| B5 algorithm body | Covered | Covered | Kept |
| B6 rebuilt alias lists | **Inconsistency needing a decision** (I-1 below) | Covered: a rebuilt list with the same contents is the same declaration | Kept |
| B7 elaboration identities | **Real exception to keep:** the front end's link from an elaboration to its written declaration | The same | Kept |
| B8 deferred materializations | Covered: the same comparison, applied when the body is produced | Covered | A new rule |
| B9 internal steps | Covered by the independent internal-operation rule | The same | Four constructors today. The independent merge can also be chosen with B-3 |
| B10 frozen layers | Kept. The older theorem domains and statements are independent obligations | Kept for the same reason | Kept; additional premises may require another bridge |

**What the comparison reads.** Compare variants and their written payload: parameter/branch patterns and ordered rows, alias target and kind, and property name, visibility, exposure, owner metadata and declared algorithm. Compare numeric literals by stored representation. A reference to a nested declaration compares its identity and the nested declaration is checked in its own right. Source spans, inferred provenance, cache/activation state and front-end bookkeeping are outside the written body. Wiring (parent and arguments), DAG sharing versus repetition, and freshly allocated but structurally equal syntax need no fresh identity. An explicit shared property ID still denotes one property definition. For B-1 only, different ordered opens or properties may form distinct **standalone owner** views. An alias's own resolving lists belong to its written declaration, so a change of content there needs a fresh identity. The treatment of equal rebuilt lists in provider/cache keys is a separate observable choice (I-1 and X-B4). Preserve current first-violation priority and field-specific messages independently of how many constructors implement the check.

**Three differences in view behavior.** All [run] on host-built trees.

- **I-1, an alias's views and an owner's views behave differently.** Two aliases of one declaration, the copy holding a rebuilt own-declaration list with the same member, opened together and read: `AmbiguousOpen` ("Ambiguous open 'X': provided by A, B") (B-V3, HP-38c). Two namespaces of one declaration built the same way: `1`, one provider (B-V4).
- **I-2, the provider is the declaration but the member comes from the first view listed.** `A = { public X = 1 }` and its copy `B = { public X = 2 }` are one declaration with two views. `open A, B` then `X` is `1`; `open B, A` then `X` is `2`; no ambiguity is reported (X-B1, X-B1r). Read through dot edges the views stay apart: `A.X, B.X` is `(1, 2)` (X-B2).
- **I-3, the same change is refused for an alias and admitted for an owner.** An alias copy with different own opens or own declarations is refused before evaluation (B-T4, B-T5). A user algorithm's copy with different own declarations or opens is admitted and returns `(1, 2)` and `(10, 20)` (B-V1, B-V2).

Under B-1, retaining existing view keys leaves I-1/I-2 and X-B4 as observed. If each distinct namespace view counts separately as an opened provider, X-B1 and X-B1r both become `AmbiguousOpen`. Deduplicating aliases by declaration alone would also require a rule for the reached provider and its declaring scope: B-V3 reaches its provider through an alias's own list. I-3 is an explicit exception under B-1 (alias lists participate in target resolution), and covered under B-2 (all written lists participate). Under B-3 all three distinctions survive.

A fourth point is by reading. A C# view is identified by the storage of its lists, and Lean by a view token the encoder supplies; "a rebuilt list is another view" is therefore a statement about object identity in one host language.

### 3.4 Consequences

**B-1 strengthens alias admission.** [run, Review-B1] Put `One = 1` and `Two = 2` at the root. `L` and `R` each declare `A` and return `A`. Give the first alias target `One` and the second target `Two` with a record copy of the first alias. Rows `L, R` return `(1, 2)` today. B-1 and B-2 refuse with `IllegalInEval` before those rows. B-3 preserves `(1, 2)`. The legitimate wiring control B-W1 keeps the identical written body in two scopes. A storage-only refactor could preserve both results, but would need an explicit scope exception to the proposed program-wide rule. [run] Today's refusals, all `IllegalInEval` before evaluation: differing output rows (B-T1, also when nothing reads the copy, B-T1u), parameters (B-T1p), alias targets (B-T2), alias kind (B-T3), alias own opens (B-T4), alias own declarations (B-T5), and `1` against `1.0` as stored (B-T6), while `1 == 1.0` is `true` at run time (B-C4). Controls: a declaration constructed anew, an unchanged copy and a row rebuilt alike are admitted (B-C1…C3), and one body under two parents returns `(10, 20)` (B-W1).

**Under B-2 these host-built programs change.** [run] for today's value.

| Id | Host-built tree | Today | B-2 |
| --- | --- | --- | --- |
| B-V1 | `A = P` with its own `P = 1`; a copy `B` with its own `P = 2`; rows `A, B` | `(1, 2)` | Refused: own declarations differ |
| B-V2 | `G` opening `L`; a copy `H` opening another provider; rows `G, H` | `(10, 20)` | Refused: opens differ |
| X-B1, X-B1r | Two views with different `X`, opened together | `1` or `2` by the order of the targets | Refused |
| B-V3 | Alias copy with a rebuilt list holding the same member, both opened | `AmbiguousOpen` | `1`: one declaration, one provider |
| B-V4 | Namespace copy built the same way | `1` | `1` |
| X-B4 | One shared property `X = tick()` in separately rebuilt owner lists. Read `A.X, B.X` | `(1, 2)` | `(1, 1)` when the equal rebuilt lists are one cache view. X-B5 already does this for the same owner object |

[run] The census found no declaration held by two algorithm objects in the examined roots. [judgment] There is therefore no measured compiled counterexample to B-2's program-wide algorithm comparison. This census does not test cache or provider identity after canonicalization. [read] Loaded modules are the case not measured; the Lean model marks them with `moduleView` tokens, so the loader may present one module declaration under more than one view, and B-2 would then need the loader to give each such view an identity of its own as B7 did for elaborations.

**Lean impact.** [judgment] B-1 replaces five occurrence collectors and six comparators by one collector and one comparison that returns the first differing field, and six constructors by one with that field as payload; with the internal steps merged, `AdmissionViolation` goes from 22 constructors to 14. Agreement on the new, stricter admitted set would need a proof. A bridge must preserve the older layer's domain and diagnostics, including distinct-scope aliases that the program-wide rule would now refuse. B-2 could canonicalize equal views and remove the need for distinct tokens for rebuilt lists. Removing `sharedView` and `moduleView` entirely would require showing how the remaining module and wiring identities preserve the guarantees behind `ownerViewConflict`, `ownerOpensConflict` and the encoder's view provenance. That is a change to key derivation (`sameDeclaringScope`, the cache owner components) and to ledger rows E-6, E-8a, E-35 and E-36, and is the larger proof change of the two.

**Performance risk.** [judgment] A whole comparison may revisit shared subgraphs or retained materializations. Memoizing compared node pairs and tracking the first declaration per identity avoids repeated expansion. B-2 must also compare or canonicalize nonempty lists by content where today's fast path uses object identity. No performance bound or benchmark is established here.

**What could be removed.** [judgment, upper bounds] B-1: one of the two C# comparison files' walks (about 500 lines) and the per-rule halves of `AliasDeclarationConflictAdmissionTests` (900), `AliasDeclarationFieldAdmissionTests` (344) and `AlgorithmBodyAdmissionTests` (898), which become one table keyed by the differing field; five redundant identity constructors and three redundant internal-step constructors (22 − 5 − 3 = 14); a common live rule for future fields. B-2 in addition: `AdmittedAliasViewReplayTests` (285), the HP-38 family (13 rows), and the active view qualification of FWD-03 could be consolidated. The frozen `IdentityCoherenceAdmission` and `DeclarationStructureAdmission` proofs remain historical obligations. B-3 saves no comparison code or identity guards and adds materialization coverage.

### 3.5 Owner decision B

Source cannot hold one declaration twice, so the example is a host-built tree. Schematically in C#, with `a` an algorithm `{ public X = 1 }` and `two` an algorithm `{ 2 }`:

```csharp
Algorithm.User b = a with { Properties = [new Property("X", two, IsPublic: true)] };
// a and b share one declaration identity; b declares X = 2
// root: A = a, B = b, Inner = { open A, B / X }
```

Today `Inner` is `1`, and `2` when the targets are written `open B, A`.

1. **Option B-1, one comparison, views kept (recommended).** Review-B1 becomes an admission refusal. The six conflict kinds become one comparison with one stated list of permitted differences. The owner also settles I-1 to I-3 as one statement of what a view is: either a view is a provider of its own everywhere (then the example above is `AmbiguousOpen`, as two aliases already are), or it never is (then the two aliases are one provider and return the member).
2. **Option B-2, one comparison, no views.** The example above is refused before evaluation; the host constructs `B` anew. A rebuilt list with the same contents is the same declaration. This sets aside the second half of the decision of 2026-12-09, option A ("a rebuilt list is another view").
3. **Option B-3, keep the separate rules.** The queued task adds the materialization rule as the next one.

**Recommendation: B-1 now, with the view question decided in the direction of B-2.** B-1 makes a changed alias a fresh declaration even under a different owner. Existing owner views remain valid. Decide whether deduplication uses the view reached by the provider or just its declaration; I-1 and I-2 show the visible cost of either answer. B-2 is the rule without an exception and the one a second implementation can state without object identity, and the census found no repeated algorithm object identities in its measured compiled graphs that would require conflicting views. It reverses a decision made today and depends on the unmeasured module case, so it should be taken as its own decision once that case is known. The internal-step merge is independent and can be taken with any option.

## 4. Area C — detached reuse (R-1) and the member name `Algorithm`

### 4.1 Inventory: detached reuse

An exported property is evaluated detached from its enclosing calls, and a read that reaches an input of a detached invocation is refused where it happens (E-22, PROP-08, RES-08). A runtime-target alias keeps its resolved callable in a binding cell with the lifetime of a property entry (E-20). R-1 adds an input record to that cell.

| # | Rule | Decided | Where it lives | Problem it solved |
| --- | --- | --- | --- | --- |
| R1 | A retained runtime-alias cell records the activations its computation read, and refuses reuse to a reader that detaches one of them | 2026-11-24, repaired the same day | Constitution PROP-08; `evaluator-and-hosting.md` § Detached evaluation of exported properties (retained runtime-alias cells); ledger R-1 (33,473 characters); Lean `CellInputs`; `RetainedCellReuse.lean`, `CellInputsErasure.lean`; `DetachedExportedEvaluationTests`; HP-19…29, HP-32 | A falsely exported reader took a cell that depended on its own call's input |
| R2 | The record is made at an enumerated list of read sites; that the list is complete is not proved | Ledger R-1 ("NOT PROVED") | Ledger R-1, eight evidence-comparison sites; `OpenConsumptionTrace.cs`, `HeldPlanEventTrace.cs` | — |
| R3 | The `open` route records every admitted step of every consulted level's targets where the selection is used | 2026-11-26; 2026-11-29, Option C | Constitution note; `r1-open-target-owner-decision-brief-2026-11.md` | `open` targets read inputs through a walk of their own |
| R4 | Detachment covers the enclosing calls only, so a returned callable keeps its value in both row orders | 2026-11-27 | Constitution note; HP-23a…n | The first rule refused correctly classified programs |
| R5 | R-1 is reachable from ordinary source | 2026-12-02, evidence | `docs/design/experiments/receiver-head/` | — |
| R6 | Classifying `(t.Algorithm)(args)` records nothing; the member is recorded where it is consumed | 2026-12-04 | Constitution note; `call-by-need.md` (the route); conformance `algorithm-route-argument-count-permits-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse` | Counting a held call's arguments recorded an input no one read |
| R7 | A held member call `t.N(args)` records at classification and at every execution | 2026-12-05, Option A | Constitution note; HP-25o…t | C# and Lean disagreed on when the held call records |
| R8 | The refusal names its reason: an alias with a name, or an unnamed one | 2026-12-04 and 2026-12-07 | Constitution notes; `RetainedCellReuseMessageTests`; HP-29 | One message served two different situations |
| R9 | Static exposure follows only what a declaration statically selects; following a returned callable adds no requirement | 2026-12-06, Option K | Constitution note; RES-08; conformance `exported-property-refused-through-callable-of-its-own-call` | The static question the R-1 records left open |
| R10 | A loop step whose `Algorithm` route is deferred records that member only at its first iteration | 2026-12-09 | D-4; conformance `loop-step-algorithm-member-admission-waits-for-the-first-iteration` | Follows from the loop-step timing of §4.2 |

**Which reads R-1 actually covers.** The 2026-11-24 repair distinguishes four events. A cell notes an existing activation when it reads a captured parameter, reads a local-only property, or gains access to a local-only member through a dot, alias path or opened name. The fourth event is the admitted target steps of a consumed opened-name lookup (2026-11-29). Consulted levels are visited nearest first, targets in resolution order before provider deduplication, and path steps before the selected member. Failed lookups, raw rereads, exported steps, and fresh activations created by the cell's own work contribute no input. Notes propagate through nested reuses only for dependencies of the receiving cell. `AliasCellInputs` in `Evaluator.RetainedCells.cs` and Lean `CellRecords.admit`, `CellRecords.lateRefused` and `noteCellInput` implement the distinction. Reuse of either VALUE or CALLABLE checks known dependencies before running that channel. A later input read is checked while serving the detached reader. Counting a lazy list does not prohibit a later attached reader from forcing its element. These qualifications, the two distinct refusal payloads and the distinction between an enclosing call and a returned callable are observable. The ledger proves exactness **for the note trace**. Coverage of every possible semantic input read and E-22 reader independence are separate open claims. [Ledger R-1 and E-22](formal-correspondence-ledger.md) · [Constitution decision lineages](../constitution/decision-lineages.md)

**Where the route evidence lives.** `HostParentDifferentialTests` compares the HP inputs with `lean/CoreTests/HostParentDifferential.lean`. The dated R-1 open-target lineage records ordered open admissions on Nov 30, the supplied-link callee, invocation receiver and dotted receiver head on Nov 30–Dec 1, early route reuse and plain supplied plans on Dec 1, and callee rereads on `Invoke()` on Dec 2. Dec 8 adds attribution by held plan cell and its open evidence. These are observations of consumers, not additional kinds of input. The R-1 proof and guard modules (`RetainedCellReuse.lean`, `CellInputsErasureGuards.lean`) and C# `DetachedExportedEvaluationTests`, `HeldPlanEventTraceTests` pin different parts of that claim. [Open-target rule and dated evidence](../constitution/decision-lineages.md) · [Receiver-head replay](experiments/receiver-head/README.md)

### 4.2 Inventory: the member name `Algorithm`

| # | Rule | Decided | Where it lives | Problem it solved |
| --- | --- | --- | --- | --- |
| G1 | `t.Algorithm` selects a declared member first; on a miss it projects the callee of a call reference; it never takes the lexical extension | META-S3-1, 2026-10-19 | `call-by-need.md` § Callable projection; Constitution CR-14, CR-15, CR-16, DOT-03, DOT-09; Lean `algorithmIntrinsicRoute`, `algorithmCalleeOf`; C# `AstHelpers.AlgorithmIntrinsicName` | The projection itself |
| G2 | The plan route: `.Algorithm` is a route of its own on a structural miss, with the link `t.Algorithm` as callee | META-S3-4 | `call-by-need.md` (the route, CR-13, CR-15); Lean `linkEdge?`; C# `Evaluator.cs` (`edge.Name == "Algorithm"`) | A captured call must know its callee without running it |
| G3 | The route check records nothing for the grouped form (R6) and the dot form records (R7) | 2026-12-04, 2026-12-05 | As R6, R7 | As R6, R7 |
| G4 | A callable alias target is a runtime-row candidate when its argumentless edge is spelled `Algorithm` or its head is a parameter | FWD-02, META-S3-2 | `ownership-and-lookup.md` § Runtime-target callable aliases; Lean `Expr.isRuntimeAliasRow` (`member == "Algorithm"` or parameter-headed), `aliasRouteIsIntrinsicWith`; C# `AliasTargetRows.IsRuntimeRow`; HP-35 | An alias of a projection has no static target |
| G5 | A member `Algorithm` declared twice is refused before the miss route | 2026-12-07 | E-39 (A3 above) | The miss route hid the duplicate |
| G6 | A loop step through an edge spelled `Algorithm` decides no route at the loop's setup; its route and member check wait for the first iteration | 2026-12-09, Options 2 and 1 (`08eb5420`) | Constitution CR-9, CR-13 (loop qualifications), pointers in CR-17, LOOP-05, LOOP-08; `call-by-need.md` D-4 ("ONE EXCEPTION"); Lean `loopDefersRouteIn`, `deferredCalleeCell`, `loopCalleeCell`; the 18 `loop-step-algorithm-member-check-*` cases and five related ones in `conformance/features/loop-steps.json` | A zero-iteration loop ran a receiver or refused a member it never used |
| G7 | Queued: an alias of a runtime alias selects a member `Algorithm` like every other spelling | Queued at 2026-12-09 | D-4 names it as "the alias's own rule … unchanged" | G4 does not follow an alias of a parameter |
| G8 | Held: a runtime receiver's member access is checked at a dotted loop step's first iteration | Held at 2026-12-09 | Today's D-4, `SupplyTimeClassificationTests`, C-L8 and Review-C0/C1 | G6 covers the spelling `Algorithm` only |
| G9 | A statically provable read outside the required owner would be refused before running | 2026-12-09, Option B, queued | Current RES-08, PROP-08 and the E-22 runtime access check. C-P1…P5 distinguish an evaluated read from an untaken or unused one. No landed static-refusal guard for this decision was found | Static impossibility would otherwise surface only on demand |
| G10 | Defer receiver projection at supply time. An unsettled `.Algorithm` edge that may need a runtime receiver forms a projection cell without demanding the receiver | 2026-12-07, Option S | `call-by-need.md` § Runtime aliases, Async and recognition; C# `IsRuntimeProjectionSource`, `SupplyCell`, `ReferenceReachesRuntimeAlias`; Lean `supplyNeed` makes no classification. `SupplyTimeClassificationTests`, `SupplyTimeClassificationGuards.lean` | Supplying an unused argument could otherwise run its receiver or lose an async failure |
| G11 | A plan or supplied link retains its first successful callee or receiver transport. A refusal remains retryable on that cell, and a route failure retains its own context | 2026-12-04 (route), 2026-12-06 option A (transport) | CR-13/CR-15, `NeedLink.receiverCell`, `NeedPlan.calleeCell`, `LinkSuspension.PublishReceiver`, `InvocationPlan.PublishCalleeCell`; `SuccessfulTransportPublicationTests`, `TransportRefusal.lean`, `CoreTests/PlanRouteFailureContext.lean` | A failed attempt must neither displace a success nor install a permanent transport refusal |
| G12 | An explicitly spread receiver takes the ordinary extension route, including for a lexical `Algorithm`. On a non-spread structural miss the intrinsic introduces no inferred parameter or navigable member namespace. The editor distinguishes the declared member from the builtin | META-S3-1, 2026-10-19 | DOT-03/DOT-09, CR-14/16; `AstHelpers`, `SemanticModelBuilder`, `IsAlgorithmLinkBody`; `CallReferenceS3AlgorithmTests` pins spread, implicit parameters, formula lifting, editor identity and both link channels. `AlgorithmProjectionGuards.lean` pins the Lean projection | Keeps ordinary user names usable and prevents a missing member from manufacturing a callable binding |

**The fallback and the loop order.** On a non-spread miss, CR-14 requires a call reference of the current run. Bare VALUE reads its captured callee's VALUE. A supplied link's CALLABLE projects the same callee and an explicit call invokes it afresh with the new arguments. CR-15 shares one receiver cell and CR-16 preserves the receiver's demand, effects and failures without executing the captured call or preparing its old arguments. A selected member, including a duplicate or an inaccessible member, never falls through to that link. The static structure/exposure path likewise treats a missing `Algorithm` edge as runtime where a link is allowed; an `open` target still requires a statically admissible form. See `IsAlgorithmIntrinsicRoute`, `StaticStructureQueries.IsAlgorithmLink`, Lean `linkEdge?` and the exposure path walker, `CallReferenceS3AlgorithmTests`, `AlgorithmProjectionGuards.lean` and HP-43x. [Callable projection and generalized capture](language-rules/call-by-need.md#callable-projection-ralgorithm-meta-s3-1-2026-10-19) · [Open targets](language-rules/ownership-and-lookup.md)

For an unclassified loop step through `Algorithm`, both its member and fallback routes have the written arguments and the argumentless edge as callee. CR-13 permits establishing that one cell **before** the route; D-4 gives capture → supply (including explicit spreads) → `repeat` count → first iteration's receiver demand, selection, access and record. At zero iterations none of those last operations occurs. A failing spread can therefore win even with count zero. An already recorded route is reused. Non-call and value-intrinsic step shape errors stay at setup, ahead of the count. For another dotted spelling the extension prepends the receiver, so route resolution can already demand it at setup; today's access check also happens there. For a grouped `(t.N)(args)` the written supply is fixed and its callee can wait. C# `LoopDefersRoute`, `PrepareLoopInitialState`, `EstablishDeferredCalleeCell` and the async path implement D-4. Lean `loopViewCells` and `loopCalleeCell` have the corresponding order. [CR-13 and D-4, including spread and count witnesses](language-rules/call-by-need.md) · [Loop-step witnesses](../../conformance/features/loop-steps.json)

### 4.3 Candidate rules

- **C-1, detached reuse without a read list.** Establish a binding lazily under its own owner and detachment, independently of the first reader, and reuse by binding identity. Section 4.5 compares that policy (c2) with recomputation per detachment (a), refusing cross-reader reuse (b), and using the first reader's context with the current property key (c1).
- **C-2, `Algorithm` is an ordinary member name.** `t.Algorithm` selects `t`'s declared member like any `t.N`, and only on a miss takes its one fallback, the callee of a call reference, where an ordinary nonintrinsic name takes the lexical extension. Selection is decided when a supply depends on it; access is checked, and anything recorded, when the edge is used.
- **C-3, keep current semantics.** Judge a retained alias's reads by R-1 and keep the documented `Algorithm` routes and timing rules.

### 4.4 How each special case falls under each candidate

| Special case | C-1 no read list | C-2 ordinary member | C-3 keep |
| --- | --- | --- | --- |
| R1 the input record | Covered and removable under (a), (c1), (c2); (b) keeps a mark of who established | — | Kept |
| R2 the enumerated read sites | Removable from reuse admission. E-22's enforcement at the actual read remains a separate obligation | — | Kept; completeness stays unproved |
| R3 the `open` route's recording | Removable | — | Kept |
| R4 enclosing calls only | **Real exception to keep:** it defines detachment, not the record | — | Kept |
| R6, R7, G3 when a route records | Removable: nothing is recorded | Without C-1, **an inconsistency needing a decision:** the dot form records at classification and the grouped form does not (X-C1, X-C2 below) | Kept |
| R8 the two reuse reasons | Removable | — | Kept |
| R9 Option K | Kept: static exposure follows the written selection. E-22 separately enforces a reached read at runtime | — | Kept |
| R10 loop-step record timing | Removable | Covered by the timing sentence | Kept |
| The property cache | **Inconsistency needing a decision under every candidate:** a property entry is not judged as an alias cell is (X-C11…X-C14 below). (a) and (c2) put both stores under one rule; C-3 leaves two | — | Two rules |
| G1 the non-spread miss fallback | — | **The one real exception kept**, with its reason: a call reference has a callee and no lexical reading | Kept |
| G2 the route | — | Covered: the member route and the fallback's link | Kept |
| G4 alias classification by spelling | — | **Inconsistency needing a decision:** an alias target should be classified by what it denotes (C-Q2…C-Q5 below) | Kept; G7 adds one case |
| G5 duplicate before the miss route | — | Covered by area A | Kept |
| G6 the loop-step exception | — | Covered: `Algorithm` needs no selection for its supply because its fallback is not the extension; the exception becomes a consequence. The access half applies to every name (C-L1, C-L2 below) | Kept |
| G7 alias of a runtime alias | Independent | Covered by resolving the denoted member. `C-Q6` also changes from `NotAnAlgorithm` as a step to a call of the declared member | Kept as a pending extension of G4 |
| G10 supply-time projection | Independent | Covered by demand timing. Selection that requires the receiver waits until an observation needs it | Kept to avoid running an unused receiver |
| G12 spread, inference, navigation and editor treatment | Independent | Covered by the ordinary spread rule and the single fallback; a miss continues to carry no structural namespace | Kept for the same reasons |
| G11 successful transport only | Independent | Kept. Transport can fail and a later request can succeed even on one link | Kept for the same reason |
| R5 ordinary-source reachability | Keep the source witnesses as controls of any new semantics | Independent | Keep to demonstrate the limits of static exposure |
| G8 the held task | — | Covered by the timing sentence for every receiver and every name | A new qualification |
| G9 static refusal | Unchanged | Decides the static-receiver witnesses before running | Unchanged |

### 4.5 Consequences

For the comparison below, (a) partitions both stores by the set of detached enclosing activations and recomputes on a miss. Policy (b) refuses a detached reader attempting to use a result established elsewhere. Policy (c1) uses the E-20 binding key but lets the first reader supply the computation context, as the property witness does today. Policy (c2) uses the same key and takes the context from the binding’s own owner.

**The two stores today.** [run] One dependence on an enclosing call's input, retained once in an alias cell and once in a property entry:

```katlang
Cap(meta r) = r
Inc(x) = x + 1
Dbl(x) = x * 2
F(y) = {
  Pick(k) = if(y == 1, Cap(Inc(0)), Cap(Dbl(0)))
  P = A(5) + 0
  Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
  Cap(Sel(0))
}
B = F(1).Algorithm
A = B(0).Algorithm
B(7), A(5), B(1)
```

```katlang
Cap(meta r) = r
F(y) = {
  Pick(k) = if(y == 1, 100, 200)
  P = V + 0
  Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
  Cap(Sel(0))
}
B = F(1).Algorithm
V = B(0)
B(7), V, B(1)
```

| Id | Rows | Today | (a) recompute | (b) refuse | (c1) plain entry | (c2) own detachment |
| --- | --- | --- | --- | --- | --- | --- |
| X-C11 | alias: `B(7), A(5), B(1)` | `LocalOnlyProperty`: "Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call." | `UnknownName(y)` | Refused | `(7, 6, 6)` | `(7, 6, 6)` |
| X-C12 | alias: `B(7), B(1), A(5)` | `UnknownName(y)` | `UnknownName(y)` | `UnknownName(y)` | `UnknownName(y)` | `(7, 6, 6)` |
| X-C13 | property: `B(7), V, B(1)` | `(7, 100, 100)` | `UnknownName(y)` | Refused | `(7, 100, 100)` | `(7, 100, 100)` |
| X-C14 | property: `B(7), B(1), V` | `UnknownName(y)` | `UnknownName(y)` | `UnknownName(y)` | `UnknownName(y)` | `(7, 100, 100)` |
| X-C15, X-C16 | `A(5), F.P` and `V, F.P` | `(6, 6)` and `(100, 100)` | Unchanged | Unchanged | Unchanged | Unchanged |

So today the alias cell fails in both row orders with two different errors, the property entry succeeds in one order and fails in the other, and `P` read from outside every call returns the value in both. The same holds for a number retained from a member function ([run] X-C7, X-C8: `(41, 41)` against `UnknownName(y)`). A pattern search of `evaluator-and-hosting.md` and `call-by-need.md` found no sentence on a detached reader reusing a property entry, and the review knows of no pinned case for the pair; that is not proof that none exists. It is reported as an inconsistency for the owner, not as a defect.

**Other R-1 witnesses.** [run] today; "after" by judgment.

| Id | Program | Today | Under C-1 |
| --- | --- | --- | --- |
| C-R1 (HP-25o) | The held member call executed under an exported `Q` | `LocalOnlyProperty`: "Property 'Mk' on `Box` is local-only because it depends on parameter 'y' …" | Unchanged: this is the refusal at the read |
| C-R3 (HP-25u) | The same with `A(1)` before `B(1)` | `LocalOnlyProperty` at `P`: cannot reuse exported alias 'A' | (a): what `P`'s own computation gives. (c): `P` succeeds; the later `Q` is refused as C-R1 |
| C-R4, C-R5 (HP-29a, b) | A reuse of an alias with no name, in both orders | `LocalOnlyProperty` (unnamed alias) and `UnknownName(y)` | (a) and (c2): `UnknownName(y)` in both orders |
| X-C1, X-C2 | A held call counted by `A(1)`, written `Box.Mk(5)` or `(Box.Mk)(5)` | Dot form `LocalOnlyProperty`; grouped form `(7, [6], 1, [6])` | (c): `(7, [6], 1, [6])` for both forms |
| X-C5, X-C6 | A root alias whose target ticks, read attached and by an exported reader | `(8, 6, 2)` and `(6, 8, 2)`: one evaluation | (a): the target runs twice in one order, `(8, 6, 3)`. (b): refused. (c): unchanged |
| C-R2, C-R6, C-R7 | Controls that succeed | `(7, [6], [6], 1)`, `((6, 6), (10, 10))`, `(6, 7, 2)` | Unchanged except tick counts under (a) |

**Assessment of the mechanisms.** [judgment]

- **(b) refuse** rejects programs that are harmless today (X-C5, X-C13). Not recommended.
- **(a) recompute** needs no record and gives a detached reader exactly what its own computation gives. It gives up "at most one evaluation per binding per owning invocation" where an attached and a detached reader share a binding, so effect counts change in programs that work today, and it turns the successful order of the property pair into the failing one.
- **(c1) plain entry** removes the most and matches the property cache as it is, but it restores for alias cells the dependence on row order that R-1 was introduced to remove.
- **(c2) own detachment** predicts one evaluation per binding and the same value in both row orders of this pair, the outcome `F.P` already returns. It leaves refused what E-22 refuses at a read: a call the detached reader itself makes into its own invocation (the pinned Option K case), a lazy position it forces (C-R1), a local-only binding of the detached call. It is a change to when detachment applies and it turns today's refusals X-C11 and X-C1 into values. Nothing of it was implemented or run.
- Removing the dependence record removes the need to enumerate reads **for reuse admission**. Each alternative still needs a rule for a later demand of a lazy result or returned callable. A warm property entry can answer without executing any of the original reads (X-C13). Owner-based establishment would deliberately permit some values that R-1 currently refuses. The remaining E-22 checks alone do not prove that change safe. The rule must specify whose activation governs future VALUE, CALLABLE and lazy element demands, preserve refusals at a reader's own inaccessible input, and account for effects and publication. Reader independence remains open.

**`Algorithm` witnesses.** [run] today; "after" by judgment.

| Id | Program | Today | Under C-2 |
| --- | --- | --- | --- |
| C-A1…C-A4 | Declared `Box.Algorithm(5)`, intrinsic `R.Algorithm(5)`, numeric receiver `5.Algorithm` with lexical `Algorithm(x) = 99`, and `R.Algorithm.n` with extension `n(f) = f(41)` | `6`, `6`, `TypeMismatch`, `42`; control `5.Foo` is `99` | Unchanged: this is the one fallback |
| C-L1 | `G(x) = { public Algorithm = x / 0 }` / `G.Algorithm(1).repeat(0)` | `1` | `1` until G9 is implemented; then refused before running |
| C-L2 | The same with the member spelled `F`: `G.F(1).repeat(0)` | `LocalOnlyProperty` at the setup | `1`, like `Algorithm` and like the grouped `repeat((G.F)(1), 0)` (C-L3, `1` today); then as C-L1 |
| C-L4…C-L7 | One iteration, or a `tick()` count, either spelling | `LocalOnlyProperty` | Unchanged |
| C-L8 | A run-time receiver, `repeat(R.Step(1), 0), tick()` | `(1, 2)`: the receiver runs at the setup | `(1, 2)`: the supply depends on whether `Step` is a member or the extension. The access check moves to the first iteration |
| C-L9, C-L10 | `repeat((R.Step)(1), 0), tick()` and `repeat((R.Algorithm)(1), 0), tick()` | `(1, 1)` | Unchanged |
| C-L11, C-L12 | `5.Inc().repeat(0)` and `.repeat(2)` | `5` and `7`: the extension route decides the supply | Unchanged |
| C-Q1 | `F(y) = { R = y / R.Algorithm(5) }` / `F(Box)` | `6` | Unchanged |
| C-Q2 | `R = y / A = R.Algorithm / A(5)` | `IllegalInEval`: "callable alias target R.Algorithm is not a name or a declared member path" | `6` |
| C-Q6 | `repeat(A(5), 1)` with `A = R.Algorithm` as in C-Q2 | `NotAnAlgorithm` | `6` |
| C-Q3 | `R = y / A = R.Inc / A(5)` | `ArityMismatch`: "Property 'Inc' on `R` expects 1 parameter, but was called with 0 arguments." | `6` |
| Review-C0/C1 | In C-L8 change only `public Step(z) = z * 10` to `public Step(z) = z + k` and use counts 0 and 1. `Box(k)` has no available invocation at the read | `LocalOnlyProperty` on `R.Step` for both counts | For a runtime target whose identity remains unknown until setup, the receiver still ticks at setup. Count 0 would return `(1, 2)`; count 1 would refuse at the iteration |
| C-Q4, C-Q5 | `A = y.Algorithm / A(5)` and `A = y.Inc / A(5)` | `6` and `6` | Unchanged |
| C-P1…C-P5 | `G.Algorithm` or `G.F` outside a call of `G` | `LocalOnlyProperty`, `1`, `5`, `LocalOnlyProperty`, `LocalOnlyProperty`, respectively | Timing alone changes the zero-iteration C-P5 to `1`. With G9 all five directly name a statically identifiable owner and would be refused before running |

So the spelling decides today in three places that C-2 removes: whether a zero-iteration dotted step over a static receiver is refused (C-L1 against C-L2), whether a counted held call records (X-C1 against X-C2, where the written form decides), and whether an alias through `R = y` works at all, with a different error per spelling (C-Q2 against C-Q3, both against C-Q4 and C-Q5). One spelling difference stays, with a reason: on a miss `Algorithm` has a fallback that is not the lexical extension, so its supply never depends on the selection (the route distinction in D-4; C-L8/C-L9 independently isolate the effect of grouping).

**G9 and the loop-step decision.** [judgment] The six spellings of the D-4 witness `G(x) = { public Algorithm = x / 0 }` all return `1` with zero iterations today. G9 would refuse the statically provable cases, including the direct `G.Algorithm` case, before any row. Proving the same fact through `R = G`, an alias chain, or a parameter supplied `G` depends on the static analysis G9 adopts. A spelling or a possible runtime target alone does not establish impossibility. Unknown targets keep the D-4 timing. The two should be specified together.

**Lean impact.** [judgment] C-1 could remove `CellInputs` and its notes from the live evaluator. `RetainedCellReuse.lean` (598 lines), `CellInputsErasure.lean` (1,608), ledger R-1 and E-22/E-31/E-36/E-37 describe proofs or premises affected by the change. These counts measure proof impact. A change to the live law would need a new correspondence statement and a bridge to the old claims. Mechanism (a) changes the key of two stores; (c2) changes where the detached set is taken from when a binding is established, which touches the statements of E-20, E-22 and E-23 and every HP-19…29 and HP-32 row that pins a reuse refusal. C-2 removes the spelling test from `Expr.isRuntimeAliasRow` and narrows `loopDefersRouteIn` to "the supply does not depend on the selection"; the route proofs (CR-9, CR-13, E-13, E-21) are restated, not removed.

**Performance risk.** [judgment] C-1 removes work: no note at each read, no check at each reuse. (a) adds repeated evaluation, unbounded in the cost of the repeated target. (c2) needs access to a binding's owner context without retaining completed invocations unnecessarily. C-2 can avoid work for an unused step, but caching a selected member separately from its access check must preserve counts, effects, failure context and cancellation. No performance claim was measured.

**What could be removed.** [judgment, upper bounds] Under C-1: the 150 Lean mentions and 50 C# code lines of the record; `RetainedCellReuseMessageTests` (385 lines) and the reuse-refusal part of `DetachedExportedEvaluationTests` (3,860); the trace assertions specifically about R-1 in `OpenConsumptionTrace.cs` (1,284 lines total) and `HeldPlanEventTrace.cs` (661 total). Both traces also verify evaluation order or attribution. The historical decisions and frozen proofs contribute zero estimated deletions. HP-19…29 and HP-32 become compatibility witnesses. The two public `LocalOnlyProperty` reasons could cease to be emitted for reuse; changing the published enum is a separate compatibility decision. C-3 removes no code, tests, guards or documentation. Under C-2: the D-4 exception paragraph and the loop qualifications of CR-9 and CR-13 reduce to one timing sentence; of the 18 `loop-step-algorithm-member-check-*` cases the spelling dimension becomes redundant; the alias spelling rule and its HP-35 controls.

### 4.6 Owner decision C

The two complete programs in §4.5 distinguish reuse policies. In the alias program both row orders fail today, for different reasons. In the property program only the order that establishes the entry first succeeds. These two source examples distinguish the independent timing and lookup choice:

```katlang
G(x) = {
  public F = x
  0
}
G.F(1).repeat(0)
```

This reports `LocalOnlyProperty` now. Renaming `F` to `Algorithm` returns `1`. G9 would refuse the statically provable access under either name before running.

```katlang
Box = {
  public Algorithm(k) = k + 1
  public Inc(k) = k + 1
  0
}
F(y) = {
  R = y
  A = R.Algorithm
  A(5)
}
F(Box)
```

Today this reports `IllegalInEval`. Writing `A = R.Inc` reports `ArityMismatch`; writing either member directly on `y` returns `6`.

| Owner option | Detached reuse | Member lookup and timing |
| --- | --- | --- |
| C-I. Establish under the binding's owner and use ordinary member selection | C-1(c2) predicts `(7, 6, 6)` and `(7, 100, 100)` in both row orders. A known reuse refusal can become a successful read. The rule must still enforce the reader's own accesses when a lazy position is eventually demanded | C-2 gives `1` for the unused loop step before G9 and `6` for both alias spellings. Runtime receivers are demanded when needed to determine the supply, and member access waits for an iteration |
| C-II. Recompute per detachment and adopt the common access timing | C-1(a) predicts `UnknownName(y)` for both stores in both orders. A binding can run once per distinct detachment, with observable extra effects as in X-C5 | The unused step returns `1` before G9. Today's distinct alias errors survive until the queued alias decision lands |
| C-III. Keep R-1 and current member rules | The two existing error kinds, warm property outcome and evaluation counts stay as measured. R-1 remains qualified by the completeness of its read list | The loop and alias examples retain their current outcomes; queued and held work would extend those rules |

**Recommendation.** Adopt C-I's ordinary-member rule with Option B limited to statically established impossibility. Treat owner-based establishment as a language change to decide on its own merits. Retain R-1 until a Lean model accounts for the two row orders, both channels, effects, and late demands under C-I. C-II is a viable read-list-free choice if the owner accepts repeated evaluation. The two columns can be decided independently; refusing all detached reuse and plain first-reader cache keying are compared in §4.5.

## 5. The five board tasks under each option

Status and dates for pending work are from the supplied brief. The dispositions below address those tasks as written. Each task is kept in its current disposition under options from an independent area unless an interaction is stated.

| Board task | Disposition |
| --- | --- |
| Queued — make an alias of a runtime alias select a member `Algorithm` like every other spelling | **C-I: change** to the ordinary-member rule for any spelling, including C-Q3. **C-II and C-III: keep** the queued alias decision. |
| Queued — reject a read of a parameter-dependent member outside its owner before the program runs | **Keep under all options.** At a statically identifiable invalid edge the refusal precedes even a zero-iteration loop. At a runtime-dependent edge the chosen lazy timing remains observable. |
| Queued — hold deferred branch materializations to the one-written-body rule | **B-1 and B-2: change** to apply the same program-wide identity comparison when the body becomes available, against previously admitted declarations. **B-3: keep.** **A-1: keep** this identity obligation at that boundary, where the general duplicate-name rule would also apply. |
| Held — refuse a name that an opened provider declares twice | **A-1: drop** the separate task, because the provider fails admission. **A-2: change** it to an application of the selection rule, including how visibility affects multiplicity. **A-3: keep** the approved per-provider refusal. |
| Held — check a runtime receiver's member access at a dotted loop step's first iteration | **C-I and C-II: change** it to the common access-timing rule. A receiver needed for selection can still run at setup, as Review-C0 illustrates. **C-III: keep** the held decision. |

## 6. Other areas with the same pattern

Listed without analysis.

- Exposure and the RES-08 qualifications: check sites (2026-11-29, option C), the exposure judgment (Q-59), Option K, and what remains of them once statically impossible programs are refused before running.
- The reasons of `LocalOnlyProperty` and the context frames of a detached refusal, added one route at a time (2026-12-04, 2026-12-07, 2026-12-08).
- "Only a success is retained", stated separately for a plan's route (2026-12-04) and for transport of the callee cell (2026-12-06).
- Host scope tokens: the misplaced-token rule, the coherence rule and the incoming check before identification.
- The Lean encoder's refusals of literals it cannot represent, added per position: alias targets, own opens, clause patterns.
- The pre-evaluation gate's shape rules, each mirroring one parser diagnostic for host-built trees.
- The readers of the body admission (prepared output, written slot, two loop row readers), each asking the one decision.
- The separate structural-miss rules of the other intrinsic members `Arguments`, `Invoke` and `string`.
- The evidence sites of the `open`-target rule, compared one site at a time.

## 7. Assumptions and limitations

- **"Option B, 2026-12-09"** is not recorded in the repository at `f59c8c0d`. This review takes the brief's sentence as its definition: statically impossible programs are refused before running.
- **Linked work.** Four completed source reports were read by the execution IDs supplied with the brief: `d26a66803c6449b7a8c884e0588728d4` (open steps), `6981fde70643403898640cba5665056a` (resolving alias fields within one context), `a7df00f5821846a382cfbf90a37e25fa` (owner opens and standalone bodies), and `5c539a89fdba415ba509d8b82da8fbf9` (compiled elaboration identities). The direct-dot report `6df99c17caa04fa7b3243866a1f8da43` was unavailable in the local store. Its landed implementation and tests are in `69d57772`. The five pending briefs were unavailable in that store. Their status is the owner's supplied status; implementation status was checked against `main`. Relative to triage, `f59c8c0d` added open-lookup evidence in the host-parent corpus and diagnostic checks, without implementing the held provider refusal.
- **Nothing was run in Lean.** Every Lean statement is from reading `lean/KatLang.lean` and the proof modules. The C# outcomes for the witnesses that already exist as HP rows are compared with Lean by the repository's own corpus, which was not re-run here.
- **Every "after" outcome is a judgment.** No candidate rule was implemented.
- **Removal estimates** are upper bounds on live decision sites and active rule text. Test-file line counts size the affected surface, including controls that stay. Every frozen layer retains its statements, assumptions and supported imports. A retirement proposal requires a Lean-checked replacement. This report supplies none and budgets zero deletions from those layers. [Ledger retention rules](formal-correspondence-ledger.md#frozen-proof-layers) (replaced by the owner decision of 2026-12-11)
- **The compiled-program measurement** uses the probe's literal `load(` text filter, walks the available roots through public properties and reads their declaration slot by reflection. It is not a loader, is not a proof over all compiler output and does not traverse future deferred materializations.
- **Mechanism (c2)** is this review's own formulation and was not checked against earlier records. The completeness of the R-1 notes and reader independence in E-22 remain separate open questions. Neither establishes the predictions for (c2).

## 8. Reproducing the observations

The witness code and full outputs are local scratch files under `artifacts/validation/rule-consolidation-review/`. The probe references the `KatLang` project and uses its public surface only, except the census, which reads one internal slot by reflection for measurement.

```text
cd artifacts/validation/rule-consolidation-review
dotnet build probe/Probe.csproj -c Release --artifacts-path build
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll A  out-A.txt
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll B  out-B.txt
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll C  out-C.txt
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll X  out-X.txt
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll X2 out-X2.txt
dotnet build/bin/Probe/release/RuleConsolidationProbe.dll census out-census.txt <repository>/conformance/features
```

Each witness entry gives the source text or tree description and the results of both public entries. The scratch project is local to this review. A clean checkout can reconstruct the new scope witness with the public constructors below. The sample uses a .NET console project referencing `dotnet/src/KatLang/KatLang.csproj`.

```csharp
using System.Numerics;
using KatLang;

static Expr Name(string name) => new Expr.Resolve(name);
static Algorithm.User Body(Property[] properties, params Expr[] rows) =>
    new(null, [], [], properties, new OutputBundle(rows));
static Property Number(string name, int n) =>
    new(name, Body([], new Expr.Num((Decimal128)n)));

var alias = new Algorithm.Alias(null, [], [], Name("One"));
var left = Body([new Property("A", alias)], Name("A"));
var right = Body([new Property("A", alias with { Target = Name("Two") })], Name("A"));
var root = Body([Number("One", 1), Number("Two", 2), new("L", left), new("R", right)],
    Name("L"), Name("R"));
var program = new Expr.AlgorithmExpr(root);
var sync = Evaluator.Run(program);
var asyncResult = await Evaluator.RunAsync(program);
```

Both entries return the sequence `(1, 2)` [Review-B1]. This is the complete Review-C0 source. Change the count from `0` to `1` for Review-C1. Both give `LocalOnlyProperty` on current `main` through `KatLangEngine.Run` and `RunAsync`.

```katlang
Cap(meta r) = r
Mark(t, v) = if(t >= 0, v, v)
Box(k) = {
  public Step(z) = z + k
  k
}
F(y) = {
  R = y
  repeat(R.Step(1), 0), tick()
}
F(Mark(tick(), Cap(Box(0))).Algorithm)
```
