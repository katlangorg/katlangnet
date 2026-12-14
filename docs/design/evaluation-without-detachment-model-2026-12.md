# Evaluation without detachment: the candidate rule, its model and the comparison (December 2026)

**Status.** On 2026-12-11 the owner asked to reconsider detached evaluation, model first; the request replaces the pending
decision on the open questions of the [C1-c2 model](detached-reuse-owner-establishment-model-2026-12.md) (§8). This document
compares today's rule with the candidate rule the owner stated, by executable models in both engines. **Nothing here is
decided.** EXPORTED-DETACHED, the returned-callables rule of 2026-11-27, Option K (2026-12-06) and ledger R-1 stay in force;
no production code, law, public behavior or existing pin changed. Measured over `main` @ `1fd5dd4d` (triage baseline
`3e9d8b4f`; C2-1 "`Algorithm` is an ordinary member name" and the two never-passing-read gap fixes had landed). The
candidate was then carried onto `661f7f83`, one front-end commit later, where the counterexample replay gave the same
table (§8); the survey was not repeated there. *(2026-12-13: on 2026-12-12 the owner decided option B with B1 (ii) and B2.
§9 measures B1 (ii) over `a9710c6e`. As written, condition 4 fails on one host-built tree, which starts no exported
calculation. On 2026-12-13 the owner read the condition as a test of the rule, so B1 (ii) holds and task 2 can start.
The rules named above stay in force until the decision is implemented.)*

- The Lean model: [`WithoutDetachmentModel.lean`](experiments/without-detachment/WithoutDetachmentModel.lean)
  (until 2026-12-13 `lean/KatLangArityLaws/WithoutDetachmentModel.lean`, a leaf module of the `KatLangArityLaws` target,
  which the removal of the bookkeeping of detached evaluation moved out of the build, see the kit's README; it imports
  `KatLang` only and states no theorem).
- The [replay kit](experiments/without-detachment/README.md) defaults to the counterexamples and their controls.
  The earlier [survey tables](experiments/without-detachment/results-2026-12-12.md) cover the sample described in §2.3.
  They omit the reverse orders of the host counterexamples. The reviewed results immediately below supersede the
  survey's order verdict.
- The [survey of B1 (ii)](experiments/without-detachment/results-2026-12-13.md) (2026-12-13) covers §9's inputs, the reversed
  host-built, forced and captured trees included.

## Stop condition reached on C1 and C4

The smallest reproducer in the kit needs no `open`, alias, module or effect. Build a root with an exported property
`P` whose only row is **`Expr.Param("x")`**, plus `G(x)` whose row reads `P`. No lexical ancestor of `P` binds `x`.
This is a **host-built tree**. Ordinary source would go through parameter inference. See
[`FreeParameterTree`](experiments/without-detachment/Witnesses.cs) with `invoke: false` and both values of `reverse`.
Without detachment, the unowned name reads the first caller's inherited binding. The key for `P` belongs to the run,
so both callers receive that first value. The result changes even after mapping rows back to their original positions.

| Input, in execution order | Today | No detachment | Empty tiers only | C1-c2 required owners |
| --- | --- | --- | --- | --- |
| Free, `G(7), G(9)` | `UnknownName(x)` | **`(7, 7)`** | `UnknownName(x)` | `UnknownName(x)` |
| Free, `G(9), G(7)` | `UnknownName(x)` | **`(9, 9)`** | `UnknownName(x)` | `UnknownName(x)` |
| HP-18a, existing host-parent pin | `UnknownName(x)` | `S[1, 1]` | `UnknownName(x)` | `UnknownName(x)` |
| RunScopedReader, forced `F.P`, `F(1), F(2)` | C# `UnknownName(y)`, Lean `((6,6),(10,6))` | **`((6,6),(10,6))`** | as today in each engine | `UnknownName(y)` |
| RunScopedReader, forced `F.P`, `F(2), F(1)` | C# `UnknownName(y)`, Lean `((10,10),(6,10))` | **`((10,10),(6,10))`** | as today in each engine | `UnknownName(y)` |
| D2.1, ordinary source, `X.Algorithm(0), B(1)` | `(2, 2)` | `(2, 2)` | `(2, 2)` | `LocalOnlyProperty(Q)` |
| D2.2, ordinary source, `B(1), X.Algorithm(0)` | `UnknownName(y)` | `(2, 2)` | `(2, 2)` | `LocalOnlyProperty(Q)` |

The three C# routes agreed, with zero ticks and zero draws throughout. Lean ran all four policies on each program.
In both orders of Free, C# charged 2 steps, 3 checkpoints, depth 2 and 0 materialized items today and with empty tiers.
Without detachment those counts were 4, 6, 2 and 2. RunScopedReader used 7, 28, 4 and 0 versus 12, 61, 4 and 6.
The [source of the two D2 programs](experiments/owner-establishment/Witnesses.cs) is `NestedLocalProperty`.

The counterexamples stop this proposal. The remainder records evidence already collected, including the narrower
variant. **Recommendation** — keep Option K and the C1-c2 questions open. Clearing inherited tiers prevents the first
failure, but the second survives in the authoritative Lean model. No further variant has been tested or adopted.

## Findings

1. **C1 (key soundness) fails for host-built trees** (§4.1). In the 43,673-program survey no ordinary source
   counterexample was identified. The argument for source is informal. Two host-built shapes fail:
   - (a) **a name no level binds**, read by an exported property from its reader's inherited tiers. In
     HP-18a, an exported host property `P = x` read by `G(1)` and `G(2)` returns `S[1, 1]`, the first caller's `x` (today
     `UnknownName(x)`). This is the "read a caller's binding" cause detachment was added for, and lexical-only reads do
     not remove it: a name with no lexical owner still reads the context's tiers.
   - (b) **a local-only binding reached through a chain with no activation**, whose key takes its binding context from the
     access context, inside an exported run-scoped calculation. Witness: `DetachedExportedEvaluationTests`'
     `RunScopedReader` with `F.P` forced exported: `((6, 6), (10, 6))` (today C# `UnknownName(y)`; **today's Lean already
     gives the same wrong value**, the one C#/Lean disagreement the C1-c2 replay recorded).

2. **The narrower change** — exposure is static; an exported calculation starts with no inherited need cell and no value
   (the tier-clearing half of `EvalCtx.detach`), and nothing else of detachment: no watermark, no detached owners, no reuse
   judgment — **removes (a) in both engines** (§3, §4.5). In the survey, excluding timeouts and stack, depth and step
   limits, the two C# modes differ on 5 programs, all host-built (HP-18a, HP-18b, this replay's `C5-host-free-exported` and
   `C5-host-free-invoked`, and `RunScopedReader`, which C# refuses under it and Lean does not, (b)); in Lean on the first four.
3. **C2** (§4.2). No observed source value changed in the comparable runs. Across all inputs, 1,019 refusals became
   values and 15 became other refusals. The remaining full records comprise 7,518 unchanged outcomes and one
   timeout-dependent route discrepancy. The survey compressed another 35,120 records (§2.3).
4. **C3** (§4.3). No effect or charge difference was found for matching outcomes including the diagnostic in the
   comparable full records. Eight changed diagnostics retain the same error kind and payload but cost more steps.
5. **C4 fails** (§4.4). The survey's 14 effect exceptions exclude both host pairs in the stop table. Neither pair
   uses an effect. The narrower change retains the second order dependency in Lean.
6. **C5** (§4.5). The inline and reference paths and the eager forwarding twin give the right value inside and a
   refusal outside. Actual deferred forwarding fails at materialization. Of 149
   forced-exposure trees of the two detached test classes, 138 give exactly what the correctly classified program gives
   (ticks, draws and charges included), 10 are refused outside the owner, and one gives a wrong value, `RunScopedReader` (b).
   The cached free-name reads in (a) give wrong values without detachment. Fresh `P()` invocations instead
   return each caller's own input. Clearing inherited tiers refuses both forms.
7. **C#/Lean.** Lean ran 8,388 programs four times each (today, both variants, C1-c2 with required owners). Today and both
   variants agree with C# on every program except the engines' existing boundary (184 programs, the same in every mode: Lean
   has no Math or host surface and uses `Int` numerics) and `RunScopedReader` (b).
8. **Inventory** (§6): the candidate retires ledger rows R-1 and E-22's detachment clauses, `RetainedCellReuse.lean`,
   `DetachedEvaluation.lean`'s detachment laws, about 400 lines of `KatLang.lean`, `Evaluator.RetainedCells.cs`, the
   watermark machinery, the two public reuse reasons and the "while evaluating property P" frame. Forced into the candidate,
   156 of the 355 tests of the two detached test classes fail (155 under the narrower change); the whole fast tier's list is
   in §6.4.
9. **Recommendation** (§7). Keep Option K pending an owner decision on (b).

## 1 The rules compared

| Rule | What an exported calculation runs in | Reuse of a retained cell | Source |
| --- | --- | --- | --- |
| **today** | the reader's call stack and binding context, no inherited need cell or value, a watermark and the binding's enclosing calls as detached owners (`EvalCtx.detach`); served while it runs (`servingDetached`) | judged against the reader (R-1) | production C# and `KatLang.lean` |
| **none** (the candidate) | the reader's context and values, unchanged | no judgment, inert records in C# | `DetachedEvaluationTestSeam.DisableDetachmentAndRetainedCellJudgment` (scratch), Lean `Variant.none` |
| **tiers** (the narrower change) | the reader's context with no inherited need cell and no value | no judgment, inert records in C# | `DetachedEvaluationTestSeam.KeepOnlyEmptyTiers` (scratch), Lean `Variant.tiersOnly` |
| **c2+req** | the owner's establishment context (C1-c2 with required owners) | owner-established, no record | `OwnerEstablishmentModel.lean`, `Policy.requiredOwners`, Lean only |

What stays in every rule, as the brief requires: the static exposure judgment (Q-59); member accessibility (a local-only
member read outside its owner's call is `LocalOnlyProperty`, RES-08's single check); Option B's never-passing reads;
lexical-only captured reads (a captured parameter is read through its lexical owner's activation, `UnknownName` without one);
the inner-property lifetime rule (one exported value per declaring scope and owning invocation, the run where no call owns
the chain); Q-37 and the effect rules. Under **none** and **tiers** no context is ever detached, so every read-site refusal
that exists only for a detached activation (a captured parameter's `.unavailable` through a detached owner, a local-only
member's or property's detached refusal, an `open` step's) never fires; a read through an owner with no activation is still
refused.

### 1.1 The candidate rule, as tested

> Exposure is static: it decides who may read a member (accessibility) and how long its value lives (cache scope). A
> computation reads what it lexically reaches, with the same result whoever demands it first. There is no detached
> evaluation, no detached owner set or watermark, and no reuse judgment of retained cells.

### 1.2 The narrower change

The same, plus one sentence: *an exported calculation — a property-style read's calculation, a re-entrant calculation, a
qualifying zero-supply invocation, the row of an exported runtime-alias binding cell — starts with no inherited need cell and
no value.* It preserves today's binding-context rules within each engine. These disagree for the fallback key in
§4.1(b). Empty inherited tiers alone do not ensure reader independence.

## 2 How it was run

### 2.1 C# survey

The replay exports the working tree to a scratch directory and instruments the export only
([`instrument.py`](experiments/without-detachment/instrument.py)); the checkout's production code is unchanged.

- **Switches.** `DetachedEvaluationTestSeam` gains, beside the mutation guards' own, `DisableDetachmentAndRetainedCellJudgment`
  (both flags off), `KeepOnlyEmptyTiers` (both off, and `Evaluator.DetachedEvaluation` returns the reader's context with
  `NeedEnv = []` and an empty value environment that keeps the reader's binding identity) and `Production`; a whole test run
  can be forced into one mode with `KATLANG_EXPERIMENT_DETACHMENT`. `EvaluationBudget` counts the detachment points a run
  reaches (`DetachedEvaluation` calls).
- **Routes.** Every program runs in three modes on three routes: the generic and the optimized synchronous observed run and
  the forced asynchronous twin (`RunScopedAsyncZeroArgPropertyResultCache`), each on its own 256 MiB-stack thread, with the
  random seed 20261212 and a 120 s timeout.
- **What is recorded** per route: the outcome (`ok raw=… n=…` or the error category), the shared error payload, the formatted
  diagnostic (up to 600 characters in the survey), the `tick()` count, the number of raw 64-bit draws from the seeded stream,
  the charges (steps, expression
  checkpoints, peak depth, materialized items) and the detachment points. A second today run checks that the observation is
  stable (it was, on every witness).
- **The two detached test classes** run with a capture hook at `Evaluator.PrepareAdmittedRun`: every distinct program they
  evaluate is recorded, and each forced-exposure tree (`MisExposed`) is recorded with its correctly classified twin (the same
  source, no flag forced). The classes themselves pass in today's mode under the capture (355 of 355).

### 2.2 Lean

`WithoutDetachmentModel.lean` is the live `evalStep` with four arms replaced and every other arm delegated:
`evalZeroArgPropertyAccessCounted` (the publication law over the reader's context and values, or with empty tiers),
`aliasValue`, `resolveAliasChase` and `aliasOriginBinding?` (the binding cell established in the using context, no input
record, no reuse judgment). The live run enters detachment through the exported branches of
`evalZeroArgPropertyAccessCounted` and `aliasCellContext`. The separate `EvalCtx.forExposure` helper also mentions
`detach` but the evaluator does not call it. Since no
context is detached and no input record exists, every R-1 note and reuse judgment the delegated arms reach is inert. The
replay generates drivers that import the model beside `CoreTests.HostParentDifferential` and
`KatLangArityLaws.OwnerEstablishmentModel` and run each program four times: today's `runCountedM`, the two variants, and C1-c2
with required owners.

### 2.3 The programs

| Group | Programs | What |
| --- | --- | --- |
| REVIEW, RECON, NEW, DEFECT, RETRY, LOOP | 189 | the C1-c2 witness list and selected orders, ordinary root execution only |
| RH | 646 | the receiver-head replay's sources and sampled permutations |
| CF | 434 | evaluation cases and probes of `call-reference-demand.json`, `loop-steps.json` and `exposure-shapes.json`, with selected orders |
| HP | 951 | every host-parent corpus case (HP-01 … HP-43, 470 cases) and selected orders of ordinary-source cases |
| C1 | 140 | the new witnesses built to break key soundness (§4.1), including 24 of 120 orders for C1-nested |
| C5 | 37 | the audit's three routes with and without a forced flag, host-built false flags, cache sharing (§4.5) |
| DE, DP | 369, 13 | every distinct program `DetachedExportedEvaluationTests` and `DetachedPlannedLoopModeTests` run |
| conformance | 2,621 | every case and probe of `conformance/features/*.json` the front end accepts |
| tutorial, generator | 172, 157 | the tutorial's blocks; the generator-prompt cases and the agent guide's fences |
| explorer, generated, reentry | 2,806, 735, 41 | the explorer, SEM-2B and consulted-level re-entry corpora |
| test literals | 34,362 | accepted candidates from the literal scanner (55,939 distinct candidates, omitting interpolation and short strings) |

The 2,397 witnesses and 382 captures reuse the earlier replay's builders. **Exact coverage of all 798 historical inputs
in every row order was not established.** Against the [December 11 table](experiments/owner-establishment/results-2026-12-11.md),
784 of 798 group/id pairs occur verbatim. Five CF ids and nine DE labels are absent. The loop-step corpus changed in
`1fd5dd4d`, the survey deduplicates source strings, and DE labels depend on which test encountered a tree first.
An id match alone cannot establish tree identity. RECON uses the earlier reconstructions. RETRY runs the ordinary rows,
without the earlier internal second demand following a caught failure. The counterexamples stop an exhaustive campaign.

The survey recorded 35,120 programs with no detachment point compactly after comparing the modes. Only the generic
outcome, ticks, draw count, steps, depth and materialized items survive in those records. The other 8,553 programs have
per-route records. Lean produced complete four-policy results for 8,388. Of the remainder, 97 have no Lean text
(the encoder refuses deferred regions and non-integer or quantum-bearing numbers, and two
2⁴⁰-path shared trees are not encoded), 67 are decided by a host limit or charged more than 100,000 steps in C#
(`range(1, 999999999)` stops at `CollectionSizeLimitExceeded` in C# and not in Lean, RUN-03), and one test literal of
60,043 steps was stopped after twenty minutes in Lean and is not compared there. This is
`RuntimeAliasCellLifetimeTests.cs:443`, a 20,000-round alias loop. The original driver for chunk 0330 failed, with
19 of its 20 inputs recovered separately. That run remains incomplete.

## 3 Results per family

Counts by group for the survey, using the C# generic route or the asynchronous twin alone for deferred regions.
The comparable full records agree across available routes on outcome, payload, ticks, draws and charges.
The family tables and changed programs are in
[`results-2026-12-12.md`](experiments/without-detachment/results-2026-12-12.md).

| Group | Programs | today → none | today → tiers | none → c2+req (Lean) | C# = Lean today / none / tiers |
| --- | --- | --- | --- | --- | --- |
| REVIEW | 16 | 9 same, 7 refusal→value | as none | 16 same | 16 / 16 / 16 of 16 |
| RECON | 64 | 44 same, 20 refusal→value | as none | 64 same | 64 / 64 / 64 of 64 |
| NEW | 82 | 67 same, 15 refusal→value | as none | 56 same, 26 value→refusal | 82 / 82 / 82 of 82 |
| DEFECT | 8 | 6 same, 2 refusal→value | as none | 3 same, 5 value→refusal | 8 / 8 / 8 of 8 |
| RETRY, LOOP | 4, 15 | all same | as none | all same | all |
| RH | 646 | 262 same, 384 refusal→value | as none | 97 same, 549 value→refusal | 646 / 646 / 646 of 646 |
| CF | 434 | 365 same, 69 refusal→value | as none | 433 same, 1 value→refusal | 434 / 434 / 434 of 434 |
| HP | 951 | 639 same, 310 refusal→value, 2 refusal→other refusal | 641 same, 308 refusal→value, 2 other | 646 same, 303 value→refusal, 2 other | 951 / 951 / 951 of 951 |
| C1 | 140 | 74 same, 66 refusal→value | as none | 28 same, 88 value→refusal | 116 / 116 / 116 of 116 |
| C5 | 37 | 26 same, 8 refusal→value, 3 refusal→other refusal | 28 same, 6 refusal→value, 3 other | 26 same, 9 value→refusal | 35 / 35 / 35 of 35 |
| DE | 369 | 243 same, 116 refusal→value, 10 refusal→other refusal | 244 same, 115 refusal→value, 10 other | 224 same, 137 value→refusal, 5 other | 365 / 366 / 365 of 366 |
| DP | 13 | 10 same, 3 refusal→value | as none | 8 same, 3 value→refusal | 11 / 11 / 11 of 11 |
| conformance (cases, probes) | 258 + 524 recorded, 1,839 counted | 3 + 2 refusal→value | as none | 1 value→refusal | 763 / 763 / 763 of 767 |
| tutorial, generator | 56 + 56 recorded, 217 counted | all same | as none | all same | 98 / 98 / 98 of 107 |
| explorer, generated, reentry | 1,082 + 452 + 20 recorded, 2,028 counted | all same | as none | all same | all |
| test literals | 3,326 recorded, 31,036 counted | 3,311 same, 14 refusal→value, 1 host limit | 3,312 same, 14 refusal→value | 3,199 same, 13 value→refusal | 3,041 / 3,041 / 3,041 of 3,212 |

The C#/Lean differences in the conformance, tutorial and test-literal rows are the engines' boundary, the same in every
mode (184 programs: Lean has no `Math` member, `random`, `abs`, `sqrt` or `pi`, and its `Int` numerics have no `-0` and no
fractions). The one mode-dependent disagreement is DE `RunScopedReader` (§4.1 (b)).

Across all inputs, including host and forced trees, 757 `LocalOnlyProperty` refusals (at the read of a local-only member or
property of a detached call), 162 `UnknownName` refusals (a captured parameter of a detached call) and 100 R-1 reuse refusals
(today `NamedAliasReuse` in 94 recorded programs and `UnnamedAliasReuse` in 7, order variants counted; the 101st, a
host-limit control, becomes `CollectionSizeLimitExceeded`) become values. In the comparable survey records,
tutorial, generator, explorer, SEM-2B and re-entry
are unchanged, the conformance changes are exactly Option K's case `exported-property-refused-through-callable-of-its-own-call`,
the two R-1 cases `algorithm-route-value-use-refuses-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse` and
probes 2 and 3 of `loop-step-algorithm-member-admission-waits-for-the-first-iteration`, and the 14 test literals belong to
the detachment and R-1 test classes (`DetachedInputDiagnosticContextTests`, `SuccessfulTransportPublicationTests`,
`LocalOnlyReasonPublicContractTests`, `InnermostEvalErrorPublicContractTests`, HP-25's held-call sources).

### 3.1 The review's and C1-c2's witnesses

| Id | today | none = tiers | c2+req |
| --- | --- | --- | --- |
| X-C11 `B(7), A(5), B(1)` | `LocalOnlyProperty [A, exported, NamedAliasReuse]` | `(7, 6, 6)` | `(7, 6, 6)` |
| X-C12 `B(7), B(1), A(5)` | `UnknownName [y]` | `(7, 6, 6)` | `(7, 6, 6)` |
| X-C14, X-C8 (exported reader first) | `UnknownName [y]` | values | values |
| HP-29a/b (C-R4, C-R5) | refusals | `(7, 1, 6)` / `(7, 6, 1)` | `LocalOnlyProperty [alias, conditional, UnnamedAliasReuse]` |
| D2.1 / D2.2 (`X.Algorithm(0), B(1)` and the reverse) | `(2, 2)` / `UnknownName [y]` | `(2, 2)` in both | `LocalOnlyProperty [Q, captured]` in both |
| D1.1 / D1.2 | `(6, 6)` / `UnknownName [y]` | `(6, 6)` in both | `(6, 6)` / `LocalOnlyProperty [A, captured]` |
| D4 (control) | `(1, 6)` | same | `LocalOnlyProperty [alias, …]` in both |
| N1a, N1p, N2p (a lazy position or returned callable forced by the exported `P`) | value or `UnknownName [y]` by order | value in every order | `UnknownName [y]` in every order |
| N3b, N5b (an invocation entered by the detached `P`) | values | same | `UnknownName [y]` |
| N4p (Q-37 re-entry) | `UnknownName [y]`, 1 or 0 ticks | `(1, 1)`, 2 ticks in both orders | `(1, 1)`, 2 ticks |
| WarmPosition, InvokePublishes | `(3, 3)` or `UnknownName [y]` by order | value in both orders | as today (order-dependent) |
| N5, N5v, RetryAlias, RetryProperty | `DivisionByZero` | same | same |
| N6, N6b (effects on both stores) | values, 3 and 2 ticks in every order | same | same |
| N7, N7b, N7c (loops of 1 … 16) | values | same | same |

The owner's D2.2 (the brief's example) is `UnknownName(y)` today and `(2, 2)` in both row orders under the candidate and the
narrower change.

## 4 The claims

### 4.1 C1: key soundness

**The claim.** Without detachment, every input that an exported property's computation, or an exported alias's binding
cell, can read is fixed by its cache key — declaring scope and owning invocation, or the run where no call owns the declaring
chain — so no two readers share an entry or cell whose computation would read different inputs.

**The argument for elaborated source.** A calculation's result is a function of what it reads. Without detachment it runs in
its reader's context, so the question is which parts of that context it can read:

1. *Its rows and their lexical chain.* The rows are the declaration's. The chain's activations at and above the owning
   invocation are fixed by the key (the owning invocation's activation was entered with one wired parent). An activation
   below it on the chain was recorded by a property-style read (CACHE-OWNER-D1): it binds no supplied argument — a
   collecting-only owner binds the empty supply — and it inherits its declaring activation's binding context, so it is fixed
   by the declaration and the owning invocation.
2. *Captured parameters* are read through the lexical owner's activation (lexical-only reads, kept), so through (1); an owner
   with no activation is `UnknownName` for every reader.
3. *Bindings it reads* return their own key's entry. An exported key depends only on declaration and owning invocation. A
   local-only key is the binding context of the nearest activated level of the binding's own chain — on the chain of (1), or
   on the chain of a callable or value obtained under (4). It falls back to the access context's binding context only on a
   chain with no activated level, which elaborated source reaches only through a static path from outside the owner's call:
   such a read is refused before the run (RES-08, the never-passing read) or at the read (the accessibility check). An
   exported calculation never reads a local-only binding by a written path: the exposure judgment would charge the
   requirement (Q-59), and the binding would not be exported.
4. *Values it obtains* — callables, call references, lazy positions, held plans — come from (1)–(3) or from its own work, and
   carry their creators' chains and contexts; by induction over the evaluation they are fixed by the keys of the bindings
   they came from.
5. *The reader's inherited tiers* (need cells and values) are consulted only for a name that no level of the lexical chain
   binds (`capturedParameter`'s `own` case for a name the head does not bind). The front end binds every name it elaborates,
   so elaborated source has none.
6. *Effects* (`tick()`, the random stream) belong to the run and are drawn by whichever calculation runs first: C4's
   legitimate exception.

This argues for key soundness in elaborated source, subject to the reachability premise in (3) and to effects.
The experiment does not prove that premise or reader independence for every evaluation.

**The witnesses built to break it** ([`Witnesses.cs`](experiments/without-detachment/Witnesses.cs), sampled as in §2.3. The
116 programs Lean can run agree with C# in every mode, and the 24 of the deferred branch are C#-only.)

| Witness | Shape | today | none = tiers |
| --- | --- | --- | --- |
| C1-structural | `F.P` (run-scoped) and `P` of `F(1)` and `F(5)`, all calling the `Get` of `F(1)`'s `Sel(0)` | refused in 6 of 24 orders | `(2, 2, 2, 2)` in every order |
| C1-nested | the exported `Q` of each call of `G`, inside `F(1)` and `F(10)` and from outside, reaching `F(1)`'s input | `UnknownName [y]` | `(6, 6, 6, 6, 6)` |
| C1-other-invocation | `P` of every invocation calls `F(2)`'s `Get` | `UnknownName [y]` | `(2, 2, 2, 2)` |
| C1-open, C1-open-outside | `A` reads `Q` through `open Lib`, `Q` reaches `F(1)`'s input | `UnknownName [y]` | `(1, 1, 1)`, `(1, 1)` |
| C1-held | a held `Box.Mk(5)` of `F(1)` executed by `P` of `F(1)` and `F(2)` | `LocalOnlyProperty [Mk]` in 2 of 6 orders | `(6, 6, 6)` |
| C1-loop-calls, C1-loop-temp | an exported property of each call a round makes; an exported temp of the step | `(S[38, 5], 5)`, `(S[6, 3], 4)` | same, same ticks (planned and generic) |
| C1-loop-optionk | Option K's case read by every round | `UnknownName [y]` | `(S[3, 3], 1)` |
| C1-deferred | an exported `T` of a load-bearing clause (asynchronous route) | `(5, 5, 5, 1)` | same |
| C1-module | an exported member of each call of a loaded module's `G` | `(12, 13, 1, 13)`, 1 tick | same |

**The counterexamples (host-built trees).** Both shapes need a tree the front end never produces.

- **(a) A name no level binds** — the pinned HP-18a has an exported host property `P = x` on a level
  that names no parameter, read by `G(1)` and `G(2)` through an `open`: today `UnknownName(x)`, under none `S[1, 1]`, the first
  caller's `x` (the corpus's own comment: "Formerly S[1, 1]"). `C5-host-free-exported` reduces this to the Free tree
  in the stop table. Its two possible results are `(7, 7)` and `(9, 9)`.
  *Why:* the name is not lexical, so lexical-only reads do not reach it; the calculation reads the reader's inherited tier and
  publishes the result under a key no reader fixes. This is exactly the tier half of `EvalCtx.detach`, and the narrower change
  keeps it: `UnknownName(x)` in both engines, as today.
- **(b) A local-only binding on a chain with no activation**, keyed by the access context, inside an exported run-scoped
  calculation. Witness: `RunScopedReader` of `DetachedExportedEvaluationTests` (its mutation guard pins this outcome as "the
  wrong shared value detachment still prevents"):

  ```katlang
  Cap(meta r) = r
  Inc(n) = n + 1
  Dbl(n) = n * 2
  Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
  F(y) = {
    A = Sel(y).Algorithm
    P = A(5) + 0
    A(5), B
  }
  B = F.P + 0
  F(1), F(2)
  ```

  with `F.P` forced exported (the front end classifies it local-only and refuses `F.P` before the run). The run-scoped `B` is
  first calculated inside `F(1)`; `F.P` reaches the local-only alias `A` through `F` with no activation, so `A`'s key takes the
  access context's binding context — `F(1)`'s — and finds the cell `F(1)`'s own row established: `B` is 6, and `F(2)` reads it.
  Under none: `((6, 6), (10, 6))`. Today's **Lean** gives the same value with detachment, because `EvalCtx.detach` keeps the
  reader's binding context; today's C# refuses only because a detached context's cleared need tier changes the identity the
  fallback reads (`AliasBindingCellKey` passes the shared `NoBindingCellValues` to `BindingContextIdentity`, bypassing
  the identity carried by `DetachedValueEnvironment` once `NeedEnv` is empty), so the row runs again and is
  refused at `y`. Under the narrower change C# refuses as today and Lean gives the value as today. (b) is a property of the
  key's fallback on unactivated chains, not of detachment in Lean.

**Verdict.** C1 fails for host-built trees. No ordinary-source counterexample was found. The narrower change removes (a). Failure (b) is
already present in today's Lean and remains under both changes in Lean (question 1, §7).

### 4.2 C2: source programs change only from refusal to value

No program changes from a value to a refusal or to another value, in any group, on any route (the host-limit outcomes of 56
deep-recursion and timing stress literals excluded; they are decided by the host stack or the probe's timeout and are listed
in the summary). Under none: 1,019 refusal→value, 15 refusal→other refusal; under tiers: 1,014 and 15. The 15 other refusals
are runs that now get further: the same payload at a later row (a structural or opened read from outside the owner, which a
first row's detached refusal used to hide: C5's three `-outside` witnesses, `LocalOnlyStructuralStep_NamesTheRefusedMember#1`,
`LocalOnlyOpenedMember_IsLocalOnlyProperty_InBothRowOrders#1`, `OutsideRead_IsRefused_WithAndWithoutDetachment#1`/`#2`,
HP-18g), the program's own later failure (`SupplyFormsBeforeSelectorDemandOrRepeatCount#4`, `#6`, `#8`: `DivisionByZero` or
`BadIndex` instead of the detached transport's `UnknownName(y)`), the ambiguity a detached open step used to hide (HP-22o and
its DE twin: `AmbiguousOpen(G)`), and the host-limit control `R1_AKnownDependentCell_IsRefusedBeforeItsChannelRuns#5`/`#6`
(`CollectionSizeLimitExceeded`).

**Verdict.** No lost or changed source value observed in the comparable sample. The counts above mix source and host programs.

### 4.3 C3: unchanged outcomes keep their effects and charges

For matching outcomes including the recorded diagnostic, the comparable full records agree on `tick()` count,
draw count, steps, expression checkpoints, peak depth and materialized items on every available C# route.
If an error is identified by kind and shared payload alone, the eight later-row errors in §4.2 **change charges**.
For example, forcing `F.A` exported in `C5-inline-head-outside` gives `LocalOnlyProperty(Q)` in both modes.
Today `F(1)` fails after 2 steps. Without detachment `F(1)` succeeds and the later `F.A` fails after 4 steps.
The diagnostic loses the call frame. **Verdict.** C3 depends on including the changed diagnostic in the outcome.

### 4.4 C4: one outcome in every row order

The survey compared rows in their original positions over the orders it recorded. Failures were compared by kind
and shared payload. Its counts below exclude the two host reversals in the stop table. The first three rows
measure C# only.

| Rule | Order-dependent families | Of which only through `tick()` |
| --- | --- | --- |
| today (C#) | 81 | 14 |
| none (C#) | 14 | 14 |
| tiers (C#) | 14 | 14 |
| c2+req (Lean) | 16 | 13 |

The 14 exceptions under none — C1-loop-temp, C1-loop-calls, C5-sharing-forced, the three `hunt-meta-*` conformance families,
HP-23m, HP-35l, HP-35n, X-C5, C-R7, N5b, N6 and N6b — each read `tick()`, and the rows that differ are those whose value is a
tick count or depends on which row's calculation ran first: the effect's first demand, not a binding's reader. C1-c2 with
required owners keeps D1, WarmPosition and InvokePublishes order-dependent without any effect (its §4.5: a memoized lazy
position and a retained plan route keep their first demand's result); without detachment both orders of each give the same
value. **Verdict.** C4 fails. Free and RunScopedReader both change without an effect under the candidate.
The latter also changes in Lean today and with empty tiers.

### 4.5 C5: misclassification

**The audit's three routes** (forced exported with `MisExposed`; the correctly classified control beside each):

| Route | Program | today | none = tiers |
| --- | --- | --- | --- |
| inline-block head | `F(y) = { A = { Sub = { Q = y + 1 } }.Sub.Q + 0 ⏎ A }`, `F(1), F(2)` | `LocalOnlyProperty [Q]` | `(2, 3)`, the correct program's value |
| | the same, `F(1), F.A` | `LocalOnlyProperty [Q]` | `LocalOnlyProperty [Q]` (refused outside) |
| transparent-reference target path | `Lib = { Sub = { Q = y + 1 } } ⏎ L = Lib.Sub ⏎ A = L.Q + 0` | `LocalOnlyProperty [Q]` | `(2, 3)`; outside `LocalOnlyProperty [Q]` |
| deferred-branch forwarding, eager twin | `U = { public X = y * 10 }`, `F(n) = { open U ⏎ X }`, `R = F(1)` in `G(y)` | `UnknownName [y]` | `(10, 20)`; outside `UnknownName [y]` |
| deferred-branch forwarding, the module loaded in the branch | `open 'https://mods.test/x10.kat'` in `F(n)` | `DeferredBranchForwardsEnclosingParameter` at materialization | same: the front end's step (3) refuses before any flag matters |

The first two routes and the eager twin give the right value inside the owner and a refusal outside it. A falsely
exported property is keyed per owning invocation, so it computes inside each call exactly what its local-only twin computes,
and outside every call its captured reads find no activation. The actual deferred branch is refused during materialization.
It supplies no inside-owner value or outside-owner comparison.

**Host-built trees with a false `Exported` flag.** Of the 149 forced-exposure trees of `DetachedExportedEvaluationTests` and
`DetachedPlannedLoopModeTests`, under none:

| Outcome against the correctly classified twin | Trees |
| --- | --- |
| the same outcome, `tick()` count, draws and charges (10 of them tick) | 138 |
| a refusal outside the owner where the twin is refused differently (the never-passing read's `LocalOnlyProperty [P]` against the forced tree's `UnknownName(y)` or `LocalOnlyProperty [Q]`) | 10 |
| **a wrong value**: `WithoutDetachment_TheSameTreesAreNotRefused#5`, `RunScopedReader` (§4.1 (b)) | 1 |

Under the narrower change C# refuses the last one too (and Lean does not). Host-built free names (§4.1 (a): HP-18a, HP-18b,
`C5-host-free-exported`) are wrong values under none and refusals under the narrower change; `C5-host-free-invoked` (`G(x) = P()`,
a fresh invocation per reader) is `(7, 9)` under none and `UnknownName(x)` under the narrower change and today.

**Where a false flag changes cache sharing and effect counts.** The 138 matching twins include ten that tick.
Inside the owner, the local binding context and owning invocation keep the measured entries separate across calls.
On an unactivated chain the local-only key can fall back to the reader's binding context, while the exported key can
share one run-wide entry. Accessibility still comes first. In `C5-sharing-forced`,
`F(y) = { P = if(true, tick(), y + 0) ⏎ P }` with `G(k) = F.P + k`, the rows `G(1), G(2), tick()` give
`(2, 3, 2)` with two ticks. The correctly classified tree stops at `LocalOnlyProperty [P]` with zero ticks.
This tests changed admission and subsequent reuse. It does not show two successful local reads becoming one.
The host root controls `C5-host-sharing-local` and `C5-host-sharing-exported` both give `(8, 10, 2)` with two ticks.
The separate unowned-name local control `C5-host-free-local` already gives `(7, 7)` today in both engines.

**Verdict.** No wrong value observed on the audit routes. The two host-built failures in §4.1 stand.

## 5 Proposed rule text (proposed, not adopted)

Draft for comparison only. Drop the sentences marked † for the candidate as stated. Neither text resolves §4.1(b).

**PROP-08**, title: *Storage follows the declaring binding and its owning invocation: every actual call of an owner has fresh
inner bindings, reads in one call share them, and an exported binding no call owns is one value per run.
Exposure determines accessibility and cache scope.*

Replace the bullets from "An exported property differs from a local-only one in accessibility and detachment" through the
held member call, and the host contract, by:

- An exported property may be read from outside its owner's call. Its key uses the owning invocation or the run where
  no call owns the declaring chain. A local-only property keeps its declaring binding context and access requirements.
- A calculation reads what it lexically reaches. Every calculation of a binding — a property-style read's miss, a re-entrant
  calculation (Q-37), a qualifying zero-supply invocation (PROP-06), the row of a runtime-alias binding cell — runs under the
  binding's key in the context of the evaluation that demands it: a captured parameter through its lexical owner's activation
  (`UnknownName` when the owner has none), a member through RES-08's one check, a callable or value through the chain it
  carries. † An exported calculation starts with no inherited need cell and no value, so a name no level of its chain binds
  finds nothing (`UnknownName`).
- A retained binding — a property entry or a runtime-alias binding cell — is reused by its key. There is no record of a
  calculation's reads and no reuse judgment.
- Following a call result or a returned `.Algorithm` value adds no requirement and no refusal: the callable's own chain
  supplies its inputs, whoever calls it.
- *Host contract (FORMAL-08).* A captured parameter read requires its own lexical activation. † An exported calculation
  starts with empty inherited tiers. A free host parameter can otherwise read the caller's binding.
  The contract for a cached alias reached on an unactivated chain remains open (§7, question 1).

**RES-08**, qualification "Values carry no requirements (Option K)": keep the classification sentences; replace "What such a
value leads an exported evaluation back to …" by: *A computation that follows such a value reads its inputs through the
value's own chain. Following the value introduces no additional refusal.* Replace the lifetime sentence by
*Exposure selects the access rule and cache scope. Captured reads follow lexical ownership.*

**`SEMANTIC-ALIGNMENT.md`.** Row "Exposure enforcement: detached evaluation of exported properties and lexical-only captured
reads (EXPORTED-DETACHED…)" becomes "Exposure is static (accessibility and cache scope) and captured reads are lexical-only":
(1) † an exported calculation starts with empty inherited tiers (Lean `exportedEntry` of the model, C# the `NeedEnv`-free
branch of `DetachedEvaluation`); (2) unchanged: a captured parameter operation goes through its lexical owner's activation or
is `UnknownName`; (3) a local-only member is inaccessible outside its owner's activation (RES-08); the retained-cell judgment,
the watermark, the detached owners, the reuse reasons and the detached-input frames are deleted. Row "Zero-argument property
cache semantics" keeps its key law and loses "the context and values are … the DETACHED context for an exported one". Row
"Member accessibility" loses the detached-activation clause of `memberAccessible?`.

## 6 Inventory: what the candidate retires

*(2026-12-13: the third task of the owner's decision removed this inventory's bookkeeping from both engines over
`96fdabb3`, with no change of outcome, and the two reasons of § 6.3 from the public enum. What went is listed in the
[formal correspondence ledger § Retired frozen claims](formal-correspondence-ledger.md#2026-12-13-the-bookkeeping-of-detached-evaluation)
and in the Constitution's review log. The counts below are those of the measurement.)*

### 6.1 Lean

- **`lean/KatLang.lean`** (detachment): the `EvalCtx` fields `detachedBefore`, `outerDetached`, `detachedOwners`; `isDetached`,
  `servingOwners` and `servingOwners_contains`, `usableActivation`'s detached case, `detach`, `attachedLevel`, `reattach`,
  `forExposure`; `chainActivations`; `localOnlyReadRefused`, `detachedReadDescription`, `noteLocalOnlyRead`; the exported
  branch of `EvalBody.evalZeroArgPropertyAccessCounted` and of `aliasCellContext`; the detached case of `capturedParameter`.
  About 150 lines.
- **`lean/KatLang.lean`** (R-1): `EvalCtx.inputRecord`, `EvalState.cellInputs`; `CellInputs` (with `note`, `dependsBelow`,
  `dependsFor`, `refusalFor`, `admit`) and `CellRecords` (with `note`, `noteReads`, `lateRefused`, `admit`); `cellInputsAt?`,
  `noteCellInputsAtOne`, `noteCellInputsAt`, `lateRefusedFrom`, `cellInputsStep` and its laws, `noteCellInput`,
  `EvalState.noteInput`, `noteMemberAccess`, `noteOpenAdmission`, `noteOpenAccess`, `servingDetached`, `aliasReuseRefusal`,
  `recordCellInputs`, `aliasBindingCellRecorded`, `admitReaderAt`, `judgeRetainedCellReuse`, `reuseRetainedCell`;
  `LocalOnlyReason.namedAliasReuse` and `.unnamedAliasReuse`. About 400 lines (the C1-c2 report measured 386 for the record
  part at `f0bf90a7`). `KatLang.lean` names these 217 times.
- **Law modules**: `DetachedEvaluation.lean` (942 lines, 75 theorems: the detachment laws go; `captured_read_is_lexical`,
  `static_owner_read_refused` and the unavailable-owner laws for an owner with no activation stay) and `RetainedCellReuse.lean`
  (598 lines, 51 theorems). The frozen layer E-31 (`CellInputsErasure.lean` 1,608 lines and `CellInputsErasureReplay.lean`,
  with `CellInputsErasureGuards.lean`) is retired by the change that breaks it (ledger § Frozen proof layers); 77 Lean files
  name the machinery (with `KatLang.lean`, the five files above, the two models and the generated host-parent corpus) (`EvaluatorCacheLaws` 49 references,
  `HeapInsertionBinderExits` 34, `AliasBindingCellStateTransport` 30 (retired on 2026-12-13), `NavigationReread` 25, `ActivationChainMinting` (E-37)
  among them) and are restated where they unfold a changed definition.
- **Hand-written guards to review**: `CoreTests/PropertyCachePublication.lean`, `CoreTests/HostScopePropertyCache.lean`,
  `CoreTests/HostScopeIdentity.lean`, `NavigationContractGuards.lean` (`MisExposed.mis_exposed_is_refused`).
- **Ledger rows**: R-1 (33,473 characters) retired; E-22 keeps clause (ii) for owners with no activation and loses (i), the
  detached half of (ii)–(iv) and R-1's exception; E-31 stays historical; E-20 loses the reattach clause; E-23, E-36 and E-37
  are restated where they name `reuseRetainedCell` or the detached context. The models of this document and of C1-c2 have no
  ledger row.

### 6.2 C#

- `Evaluator.RetainedCells.cs` (377 lines: `AliasCellInputs`, `RetainedCellAdmission`, `RetainedCellValue`,
  `RetainedCellRecord`); `Evaluation/OpenSelectionObservations.cs` keeps only what other traces use; `Evaluation/
  DetachedEvaluationTestSeam.cs`.
- `Evaluator.DetachedOwnerSet` (46 references in 6 files), `EvalCtx.DetachedBefore` (25), `DetachedOwners`, `ServingOwners`,
  `Detach`, `Reattach`, `InputRecord`, `MarkInputRecord`, the annotated call-stack node (`AnnotatedReadOnlyList`, 28
  references), `DetachedEvaluation` and `DetachedValueEnvironment` (kept as the tier-clearing helper under the narrower
  change), `IsDetached`/`IsDetachedOwner`, `EvaluationBudget.ActivationWatermark`, `ServingDetached`, `EnterServing`,
  `RetainedCellGate`, `DetachesExportedEvaluations`, `JudgesRetainedCellReuse`, `NeedCell`'s serving stack and
  `PendingOwners`, `ParameterActivation.UnboundDetached`.
- The watermark-aware memos `AliasMemoDetached` and `OpenLevelResolutionBound` become plain memos.
- `DetachedLocalOnlyRead`, `AdmitMemberAccess` and `AdmitOpenAccess` (the R-1 notes), `UnknownName.DetachedOwnerSerial` and
  `LocalOnlyProperty.DetachedOwnerSerial`, and the "while evaluating property P" frame of detached refusals
  (`FrameDetachedInputRefusal`, `FrameExportedAliasRowRefusal`, `FinishSuppliedCallable`'s framing, the formatter's
  property-frame exemption).
- The async twins of each, and `TwinNormalizationTests`' pinned differences where a pair changes.

### 6.3 Public surface

`LocalOnlyPropertyReason.NamedAliasReuse` and `UnnamedAliasReuse` are no longer given (today 94 and 7 of the recorded
programs carry them; none under either change; C1-c2 with required owners gives `UnnamedAliasReuse` in 15). They stay in the public enum unused, or a breaking change removes them
(`PublicApiBaseline.txt`, `LocalOnlyReasonPublicContractTests`, `LeanLocalOnlyReasonPatternTests`). The detached-input
diagnostic text ("… the enclosing call to F, …") and the property frame disappear with the refusals.

### 6.4 Pins whose expected outcome changes, by kind

- **C# tests, the two detached classes** (forced into each mode; all pass today): 156 of 355 fail under none and 155 under
  the narrower change — 46 methods of `DetachedExportedEvaluationTests` (the refusal pins, section 5c's R-1 pins, the mutation
  guard `WithoutDetachment_TheSameTreesAreNotRefused` and the R-1 guard `R1_WithoutTheReuseJudgment_…`) and 3 of
  `DetachedPlannedLoopModeTests` (the executed detached reads). The one test that fails only under none is the guard's
  `RunScopedReader` row.
- **C# tests, the whole fast tier and the other test projects**: §6.4.1.
- **Conformance** (hand-written expectations): `exported-property-refused-through-callable-of-its-own-call`,
  `algorithm-route-value-use-refuses-binding-reuse`, `algorithm-route-dot-form-refuses-binding-reuse`, probes 2 and 3 of
  `loop-step-algorithm-member-admission-waits-for-the-first-iteration`; with them their `LanguageSpecCases.lean` guards.
- **Host-parent corpus** (C# pins and the generated `HostParentDifferential.lean`): 84 of 470 cases — HP-18 (11), HP-19 (15),
  HP-20 (7), HP-21, HP-22 (13), HP-23 (3), HP-24 (3), HP-25 (19), HP-26 (3), HP-27, HP-28, HP-29 (2), HP-32 (3), HP-35 and
  HP-39 (one each); under the narrower change HP-18a and HP-18b keep their refusals.
- **The receiver-head replay**: its pinned refusals (W, WC1, WC3, WC4, M2C3, M2C4 and their orders) become values.
- **Other generated Lean corpora**. No change observed on the surveyed explorer, SEM-2B and re-entry inputs.
  Front-end decisions, may-capture and the module corpus were not measured under the candidate.
- **Documents**: PROP-08 and RES-08 (§5), the 83 mentions of R-1 in the Constitution, `evaluator-and-hosting.md` § Detached
  evaluation of exported properties, `ownership-and-lookup.md`'s PARAMETER CHANNELS entry, AGENTS.md's PARAMETER CHANNELS and
  RETAINED ALIAS CELLS entries, `SEMANTIC-ALIGNMENT.md` (§5), the ledger (§6.1), `decision-lineages.md` § R-1.

#### 6.4.1 The whole fast tier

Forced into the candidate, the fast tier of the scratch `KatLang.Tests` (67,730 test cases, 33 minutes) has 371 failures.
Re-running the 167 failing methods in today's mode in the same build yielded 16 failures among 3,325 tests.
Four involve the export's missing Git repository (`ContinuousIntegrationPolicyTests` and the semantic campaigns).
Twelve involve `AliasUnify*ReviewRegressionTests`. All twelve failed on `main` @ `1fd5dd4d` with detachment in force.
The intervening commit `661f7f83` changed static inference and updated one expectation. The missed-path case of
`NestedOwnersOverALinkReceiver_AreDetectedInLinearWork` now requires `TypeMismatch` because `.Algorithm` receives
the number 0 under C2-1. The other eleven checks kept their expectations.
The remaining 355 failing cases in 19 classes passed on the scratch baseline. This is a differential inventory. Some cases inspect traces
or mutation guards, and several check many expectations at once. For the narrower change only the same 167
methods were re-run. Failures unique to that change elsewhere are unmeasured.

| Class | none | tiers | What it pins |
| --- | --- | --- | --- |
| `DetachedExportedEvaluationTests` | 153 | 152 | detached refusals, R-1 judgments, the mutation guards |
| `HostParentDifferentialTests` | 62 | 62 | whole-corpus checks over HP-18 … HP-39 (the generated artifact, ratchets, open-consumption traces, held-call witnesses) |
| `DetachedInputDiagnosticContextTests` | 46 | 46 | the detached-input diagnostic and the property frame |
| `SuccessfulTransportPublicationTests` | 21 | 21 | transports refused under a detached reader |
| `RetainedCellReuseMessageTests` | 19 | 19 | the reuse refusals' messages |
| `HeldPlanEventTraceTests` | 16 | 16 | R-1 record traces of held plans |
| `PropertyKeyDepthTests` | 9 | 9 | detached reads keyed at depth |
| `HeldMemberCallExecutionTests` | 8 | 8 | the held member call refused under a detached reader |
| `LanguageSpecRunnerTests` | 8 | 8 | the five conformance cases and probes of §6.4 |
| `DetachedPlannedLoopModeTests` | 3 | 3 | executed detached reads in planned rounds |
| `AlgorithmMemberAliasRouteTests` | 2 | 2 | reuse refusals on the `.Algorithm` member route |
| `CachePublicationPilotTests`, `DifferentialObservationTests`, `ExposureCensusHarnessTests`, `ParameterOwnershipTests`, `PropertyObservationSourceMappingTests`, `ZeroArgPropertyCacheScopeTests` | 1 each | 1 each | a detached refusal or an observation of one |
| `HostScopePropertyCacheTests` (H6e), `OutermostPropertyCachePublicationTests` (the guard tree `pubDynamicReadIsRefused`) | 1 each | 0 | an exported host property reading its reader's free name |

The three cases that pass under the narrower change are the two free-name pins and the mutation guard's `RunScopedReader`
row. Forced into the candidate, `KatLang.Formatting.PublicApi.Tests` fails 7 of 278 (six `LocalOnlyReasonPublicContractTests`
on the reuse reasons and `InnermostEvalErrorPublicContractTests.NestedAliasRefusal_IsTheOriginalRefusalBeneathEveryFrame_OnBothEngineRoutes`;
all 278 pass today) and `KatLang.CLI.Tests` none of 1,963. The slow tier was not run forced.

### 6.5 What changes for hosts

- A host-built tree with a false `Exported` flag can return a value for an inside-owner read that previously failed.
  An outside read can still fail for lack of an activation, succeed without demanding that input (§4.5), or return a
  wrong shared value (§4.1). A false flag is unsafe.
- A host-built name that no level binds: today refused in an exported calculation and read from the reader in a local-only
  one; under the narrower change the same; under the candidate also read from the reader in an exported one.
- `KatLangError` messages lose detached-input context and the associated property frame. A later error can replace
  the old refusal, changing `InnermostEvalError` and the structured payload (§4.2).
- The two public reuse reasons (§6.3).
- No `RunOptions`, entry point or callback changes.

## 7 Questions for the owner, and the recommendation

**Keep Option K with the [C1-c2 questions](detached-reuse-owner-establishment-model-2026-12.md#8-open-questions)
open.** This leaves D2 order-dependent. The empty-tier variant would give D2 one value and eliminate the free-name
failure. It still gives two different effect-free results for RunScopedReader in Lean while C# refuses both.
That disagreement predates the proposal. Retaining Option K preserves the existing C# refusal without adopting
a new rule that lacks the claimed key guarantee. Question 1 needs an owner decision before changing that contract.

Questions:

1. **(b), the unactivated-chain key inside an exported calculation** (host-built only). Today's Lean gives the wrong shared
   value `((6, 6), (10, 6))`; today's C# refuses by a key-identity effect of the cleared need tier; the narrower change keeps
   both. Options: (i) accept it as a host-contract limit; (ii) give an exported calculation a fresh binding context too, so a
   fallback key never names a reader's (not measured here: it changes keys computed inside exported calculations on
   unactivated chains, which elaborated source never reaches, §4.1 (3)); (iii) refuse a local-only binding reached through a
   chain with no activation from inside an exported calculation.
2. **The public reasons** `NamedAliasReuse` and `UnnamedAliasReuse`: keep them unused in the enum, or remove them in a breaking
   change.
3. **The proof chain.** The owner stopped extending it; retiring `RetainedCellReuse.lean` and the detachment laws is a deletion,
   and the frozen E-31 layer needs the ledger's retention process. Is a Lean-checked replacement wanted for the narrower
   change's one rule (an exported calculation's empty tiers), or is the executable model and the replay the evidence?
4. **The forced-exposure test suites** (`DetachedExportedEvaluationTests` § 5c–5e, HP-18 … HP-29, the receiver-head replay):
   rewrite them as pins of the new outcomes, or retire them with the machinery.

## 8 Verification, assumptions and limits

**Independent counterexample replay** (December 12). From the repository root run
`pwsh -NoProfile -File docs/design/experiments/without-detachment/reproduce.ps1 -Repository . -Phase Counterexample`.
The scratch build and one recording test passed. The seven programs produced 63 primary C# observations plus 21
repeat baseline observations and 28 of 28 Lean observations. No route or repeat discrepancy appeared.
The driver checks the two distinct host failures and both ordinary D2 orders explicitly. The review logs are
`C:\Temp\wd-review-f163\probe.log`, `probe\counterexample.log`, `probe\out\counterexample.jsonl`,
`probe\out\lean.tsv` and `probe\out\lean\chunk-0000.lean.log` under that review directory.

**The same replay over `661f7f83`** (December 12, second review). One commit landed after the first review: runtime
member inference is decided from pre-existing ownership, a change to the front end's static structure queries with its
tests and rule text. It changed no evaluator file, Lean file or corpus. The same command over that base passed with the
same observations: one recording test, seven programs, 63 primary and 21 repeat C# observations, 28 of 28 Lean
observations, the charges of the stop table, and no route or repeat discrepancy. The logs are in the ignored
`artifacts\validation\without-detachment-review2-20261212\replay` (`replay.log`, `counterexample.jsonl`, `lean.tsv`,
`summary.md`). Everything else in this document was measured over `1fd5dd4d`.

**Earlier survey and implementation checks** (before the review changes). Logs in `C:\Temp\wd2` for the
survey (`out\record.log`, `lean-run.log`, `out\lean-failures.txt`, `out\pins-*.trx`) and `C:\Temp\wd\v2`
for the focused checks (`test.log`, `test-final2.log`, `lean-arity.log`). These are separate from final checkout validation.

- **The model builds**: `lake build KatLangArityLaws.WithoutDetachmentModel`, and with
  `CoreTests.HostParentDifferential` and `KatLangArityLaws.OwnerEstablishmentModel` for the drivers.
- **The C# replay** ran from the kit (`reproduce.ps1 -Phase CSharp`, scratch `C:\Temp\wd2`, 45 minutes); the capture of the two
  detached test classes was then re-run on the same export with the twin registration applied (the edits `instrument.py` now
  makes), 355 of 355 tests passing. The Lean drivers ran in 420 chunks of 20 (one chunk re-run without its 60,043-step literal);
  the summary and the tables were generated from those outputs (`replay.py summarize`, `tables.py`).
- **The pin runs** (§6.4): the two detached classes today and forced into each rule; the whole fast tier forced into the
  candidate with the attribution re-runs; the CLI and public-API test projects forced and today.
- **Repository validation, level V2** (recorded before it ran): the candidate changes no production code, test code, law or
  generated artifact; it adds a leaf Lean module to the `KatLangArityLaws` glob, an experiment kit under
  `docs/design/experiments/` and design and Constitution records, which only the scanning tests read
  (`MaintainedDocumentationConsistencyTests` reads every `lean/**/*.lean`, `LeanLocalOnlyReasonPatternTests` every Lean file
  and every `.cs` under `docs/design/experiments/`, `ReleaseVersionSourceTests` and `ArtifactRegenerationPolicyTests` the
  scripts and text files). Scope: build `KatLang.Tests`; run those four classes and the two detached test classes; build the
  `KatLangArityLaws` target; `git diff --check`. Results, over `main` @ `1fd5dd4d` with this candidate: the build passed;
  623 of 623 tests passed (`MaintainedDocumentationConsistencyTests` 173, `LeanLocalOnlyReasonPatternTests` 32,
  `ReleaseVersionSourceTests` 37, `ArtifactRegenerationPolicyTests` 26, `DetachedExportedEvaluationTests` 333,
  `DetachedPlannedLoopModeTests` 22); `lake build KatLangArityLaws` completed (298 jobs; its warnings are the existing lints of
  untouched modules); `git diff --check` reported nothing, and the checkout's status and HEAD were the same before and after.
  After the implementer's last edits, the four scanning classes ran again on that text: 268 of 268
  passed, and `git diff --check` reported nothing.
  The implementer's V2 run omitted the fast-tier phase of `validate-all.ps1`, the slow tier, the other six Lean targets and
  `check-frozen-layer-citations.ps1` (no frozen layer is touched).

Assumptions and limits:

- **No C# implementation of either change.** The C# side is the existing mutation-guard seam with two experiment switches
  in a scratch copy; the inert R-1 bookkeeping still runs there (records are made, never judged). The Lean side is a model beside
  the live evaluator. Neither is a candidate implementation.
- **The witnesses are a sample.** The source corpora are the maintained ones; the argument of §4.1 is informal.
- **Lean coverage**: 8,388 of the 8,553 recorded programs; the others are named in §2.3. Lean has no deferred-module form, so
  the deferred and module witnesses are C#-only there (the static-load module witness ran in Lean).
- **Survey row orders**. The survey considered permutations only when its splitter recognized the last line as
  all root rows. It generated up to 24 orders and deduplicated sources within groups. It kept the captured host trees
  in their supplied order. The independent replay above explicitly reverses both failing host examples.
- **Host-limit outcomes** (56 recorded programs: stack, depth, steps or the probe's timeout) are excluded from C2, C3 and the
  route checks, and the corpus count of front-end-accepted test literals varies by about 3% between runs (a literal whose
  elaboration exhausts the 1 MiB stack of a pool thread); every accepted literal is compared across modes.
- **The forced runs' attribution**: a test that fails under a forced mode is attributed to the rule only if it passes in today's
  mode in the same scratch build (§6.4.1).
- **HP-ids "DE"**: the brief's "HP and DE cases of `HostParentDifferentialCorpus`" are read as the corpus's HP cases (it has no
  other prefix) together with the C1-c2 replay's DE group, the programs of `DetachedExportedEvaluationTests`.

## 9 B1 (ii), measured: an exported calculation inherits nothing from its reader (2026-12-13)

**Status.** On 2026-12-12 the owner decided option B with B1 (ii) and B2. Static exposure determines who may read a
member and how long its value lives. An exported calculation inherits no need cell, value or binding context from
its reader. The decision removes the watermark, the detached owner set, the read records, R-1's reuse judgment
and the refusals they alone give. B2 removes `NamedAliasReuse` and `UnnamedAliasReuse` from the public enum. B3 re-pins
surviving rules and retires tests of deleted machinery alone. The decision awaits implementation
(`decision-lineages.md` § R-1, item 5, and the review log). B1 (ii) is option (ii) of question 1 in
§7, which §1–§8 did not measure. This section is the first of the decision's three tasks: a measurement over `main` @
`a9710c6e` that changes no production code, law or pin. The second task starts only if the rule holds.

**Verdict: B1 (ii) holds.**

Conditions 1, 2, 3 and 5 hold as written. Condition 4 holds as the owner read it on 2026-12-13: it tests the rule, so
it covers the families that start an exported calculation (§9.6). As written, over every family, it fails on one
host-built control. The measurement stopped there, as its brief required, until the owner answered. The control is
recorded as a limit of the host contract, and task 2 can start.

**The control that fails condition 4 as written.** The smallest failing witness
is `C5-host-free-local`, built by [`FreeParameterTree`](experiments/without-detachment/Witnesses.cs) with
`PropertyExposure.LocalOnlyCapturedAncestorParameters` and `invoke: false`. Its root has no parameters. It declares
private local-only `P` whose only row is `Expr.Param("x")` and whose required ancestor names are `["x"]`.
The sibling `G(x)` reads `P`. These are host-supplied nodes. Ordinary source does not supply that exposure and free
parameter combination.

| Root rows | C# generic, optimized and async | Lean | Ticks / C# draws |
| --- | --- | --- | --- |
| `G(7), G(9)` | `(7, 7)` | `(7, 7)` | 0 / 0 |
| `G(9), G(7)` | `(9, 9)` | `(9, 9)` | 0 / 0 |

With no lexical owner for `x`, the first read takes the reader's input. Both reads use the same root binding for
`P`, so the second reuses the first value. Reordering the results back cannot remove the difference. This happens
under `today`, `none`, `tiers` and `fresh`. Lean records one property entry in each run, and C# counts zero detachment
points. The new entry rule fixes the forced `RunScopedReader` but never runs on this tree. Only the separate
C1-c2 model with required owners gives `UnknownName(x)` in both orders. §9.6 gives the question this raised and the
owner's answer.

### 9.1 The rule, and the identity each engine replaces

The rule as measured: *an exported calculation (a property-style read's calculation, a re-entrant calculation, a
qualifying zero-supply invocation, the row of an exported runtime-alias binding cell) starts with no inherited need cell,
no value and a fresh binding context.* It is the narrower change of §1.2 with a fresh binding context.

Each engine replaces the binding identity inherited by the calculation.

- **Lean** replaces `EvalCtx.bindingContext`. `EvalCtx.bindParameters` mints a fresh identity from the counter
  `EvalState.nextBindingContext`, at every binding boundary. The model's `Variant.freshContext` enters an exported
  calculation with `needBindingContext { ctx with needEnv := [] } []` and the empty value environment. Today's
  `EvalCtx.detach` and `Variant.tiersOnly` keep the reader's binding context.
- **C#** replaces the context's binding-context identity, `Evaluator.BindingContextIdentity`. That identity is the need
  tier a binding boundary minted, even an empty one (CACHE-OWNER-D2), and otherwise the value environment's identity. The
  scratch switch `fresh` makes `Evaluator.DetachedEvaluation` return the reader's context with
  `NeedEnv = MintNeedBindingContext([], [], [])`, a new empty `BoundNeedEnv`. Its value environment is a
  `DetachedValueEnvironment` over that tier: empty, with the tier as its identity. Today and `tiers` keep the reader's
  identity in that value environment.

The two are the same rule. Each engine mints the identity with the function its own binding boundaries use (C#'s
`MintNeedBindingContext` is the counterpart of Lean's `needBindingContext`), applied to no binding over no inherited
tier. In both, the entry is a binding boundary that binds nothing, and its identity equals no other context's. The same
four readers see it in both engines:

| Reader | Lean | C# |
| --- | --- | --- |
| the key of a local-only property on a declaring chain with no activated level | `propertyKeyBindingContext` | `ZeroArgPropertyCacheKey.EnvironmentIdentity`, given the access identity |
| the key of a local-only alias cell on such a chain | `aliasCellBindingContext` | `AliasBindingCellKey` |
| the identity a property-style read gives a parameterless or collecting-only owner on such a chain (CACHE-OWNER-D1) | `EvalBody.evalPropertyDemandCounted` | `DeclaringBindingIdentity(…) ?? BindingContextIdentity(…)` in `Evaluator.Builtins.cs` |
| an activation recorded inside the calculation | `recordParameterActivation` | `ParameterActivation.Capture` |

An exported key reads none of them. It is keyed by its owning invocation, or by the run where no call owns the chain:
Lean's `propertyKeyBindingContext` returns the owning invocation, and C#'s `EnvironmentIdentity` ignores the access
identity. Under `tiers` the engines differ at the second reader. Lean keeps the reader's context, and C#'s alias key reads
the identity of the shared empty environment `NoBindingCellValues` (§4.1 (b)). Under `fresh` both read the entry's own
identity.

### 9.2 Method

The kit gained the mode on both sides, and nothing else changed in it except what the measurement needs.

- **Lean**: the third variant `Variant.freshContext` of the model. `exportedEntry` is now a state action, because minting a
  binding context advances `EvalState.nextBindingContext`. The other two variants are unchanged.
- **C#**: the third switch of the scratch seam (`instrument.py`): `EmptyTiersInFreshBindingContext`, and
  `KATLANG_EXPERIMENT_DETACHMENT=fresh` for a forced run. The probe runs every program in all four modes on the three
  routes, and `replay.py` runs Lean five times per program: today, the three variants and C1-c2 with required owners.
- **Orders.** The kit reverses multiple reader rows at the root or, when the root's only row names a parameterless
  `Run` body, in that body. The tree builder adds an `@rev` member. The source splitter also supplies reverse orders
  for forced and host trees built from permuted text.
- **Records**: each record names its kind (`source`, `classified`, `host`, `forced`, `captured`), and the summary opens
  with the five conditions of B1 (ii) and their verdicts (`replay.py summarize`). Condition 4 counts effects observed
  in the engine and mode being compared. For a family with multiple orders and zero detachment points, the kit checks
  each order across the four modes in C# and, where available, Lean. A mode that changes an outcome fails the
  condition even if the change makes the orders agree. The summary records any effect-free order dependence that
  persists across modes as a failure under the original wording.
- **Pins**: the two detached classes run today and forced into each rule. The whole fast tier runs forced into `tiers`
  and into `fresh`, and every method either run failed is re-run in today's mode in the same build.

The inputs are the kit's: the witnesses, the corpora and the captures of the December 12 survey, recorded again over
`a9710c6e`. The earlier scratch records were all still present (`C:\Temp\wd2`, `C:\Temp\wd\v2`,
`C:\Temp\wd-review-f163` and `artifacts\validation\without-detachment-review2-20261212`), so none had to be
regenerated. The December 12 records supply the reference for condition 5.

### 9.3 Results: the five conditions

The C# survey recorded 8,777 full records and 35,185 compressed corpus records (the December 12 survey: 8,553 and 35,120
over `1fd5dd4d`). Of the full records, 7,773 are source programs: 7,674 elaborated from source and 99 host-parent cases
the front end classified. The other 1,004 are trees: 494 host-built, 217 forced and 293 captured, 222 of them reversed
copies. Lean ran 8,613 programs five times each (43,065 observations). Of the other 164, 97 have no Lean text and 67 are
decided by a host limit or charged more than 100,000 steps or materialized items in C#, as in §2.3. The test literal
`RuntimeAliasCellLifetimeTests.cs:443`, which the December 12 run stopped, ran to completion and gave `20000` in all five
runs, as in C#.

1. **Source observations match `tiers` where comparable.** The recorder attempted all three C# routes for 7,773 full
   source records. Only the async route evaluates the 26 deferred programs. Lean outcomes and ticks agree between
   `tiers` and `fresh` for the comparable source records. Two test literals differ in C# only in which route reaches the
   probe's 120-second cancellation first: `EvaluationCancellationTests.cs:412` and `LoopNestingLimitTests.cs:989`, two
   deliberately long loops. They are host-limit outcomes and are excluded, as in §2.3. The 35,185 compressed programs
   reached no detachment point, so all four modes run them identically by construction. In C#, no record of any kind
   differs between `tiers` and `fresh` in outcome, diagnostic, ticks, draws, steps, checkpoints, depth or materialized
   items on any route, apart from those two literals.

   §4.1 (3) argued informally that elaborated source never reads a key that falls back to the access context. The one
   reader of §9.1 whose reach that argument does not cover directly is the CACHE-OWNER-D1 identity of an owner with no
   activated declaring level, such as a collecting-only owner at the root. Twelve targeted programs, outside the kit's
   inputs, read such an owner's members inside an exported property and outside it (`C:\Temp\wd3\probes.tsv`). The front
   end refuses the eleven that read a member depending on the owner's parameter from outside the owner, before the run
   (the never-passing read of RES-08: "Property 'V' on `Only` is local-only because it depends on parameter 'xs' of
   `Only`, and no call of `Only` can be active where this read is written."). The twelfth, `P = Only + 0` beside `Only`,
   reads the owner's run-scoped value. It gives `S[2, 2]` with one tick and the same charges in all four C# modes, and
   `S[2, 2]` with one tick in all five Lean runs.
2. **`RunScopedReader` with `F.P` forced exported is `UnknownName(y)` in both row orders and both engines: holds.** The
   counterexample phase runs both orders explicitly. The survey adds the mutation guard's tree, captured from
   `DetachedExportedEvaluationTests` as `WithoutDetachment_TheSameTreesAreNotRefused#5`, and its reversed copy. C# refuses
   all four with `UnknownName(y)` under `tiers` and under `fresh`. Lean refuses them under `fresh`; under `tiers` it gives
   `S[S[6, 6], S[10, 6]]` as written and `S[S[10, 10], S[6, 10]]` reversed.
3. **The free-name trees and HP-18a stay refused, as under `tiers`: holds.** `Free` and `Free@2.1`,
   `C5-host-free-exported` and `C5-host-free-invoked`, HP-18a and HP-18b, each in both orders, are `UnknownName(x)` under
   `tiers` and `fresh` in both engines.
4. **No family that starts an exported calculation is order-dependent without an effect, in either engine: holds, as
   the owner read the condition. As written, over every family, it fails on one family in both engines.** Of 6,929
   families, 394 have multiple recorded orders. Of those, 222 contain an `@rev` tree and 392 have Lean observations.
   A family is order-dependent when its members' outcomes differ after restoring the written order of the rows.
   Failures are compared by kind and payload.

   | Rule | Order-dependent (C# / Lean) | Of which without an effect (C# / Lean) |
   | --- | --- | --- |
   | today | 111 / 112 | 68 / 69 |
   | none | 48 / 48 | 5 / 5: `C5-host-free-local`, `C5-host-free-exported`, `RunScopedReader`, HP-18a, HP-18b |
   | tiers | 44 / 45 | 1 / 2: `C5-host-free-local`; Lean also `RunScopedReader` |
   | fresh | 44 / 44 | 1 / 1: `C5-host-free-local` |
   | c2+req (Lean) | — / 43 | — / 3: D1, WarmPosition, InvokePublishes (§4.4) |

   Under `fresh` the 43 families with an effect are the same in both engines. Each reads `tick()`, and the rows that differ
   are those whose value is a tick count or depends on which row's calculation ran first (§4.4). The reversed trees add
   29 to the 14 of §4.4: the host roots `C5-host-sharing-local` and `C5-host-sharing-exported`, 17 host-built host-parent
   cases, and ten captured or forced trees of `DetachedExportedEvaluationTests` (two
   `ReturnedCallable_EveryCallHasItsOwnActivation_SharedWithinTheCall`, three `NeutralityPin_ChargesWhatAnAttachedRunCharges`
   and five `R1_IndependentAndFreshlyOwnedCells_AreShared`). The 44th family, `C5-host-free-local`, has no effect.
   The table at the start of §9 gives both outcomes. It reaches no detachment point in any mode on any route, and each
   of its two members has one outcome in all four modes in both engines.
5. **C# and Lean agree on every program outside the engines' known boundary: holds.** Under `fresh`, 184 programs differ
   between the engines, each identically in every mode: the boundary of §3 (Lean has no `Math` member, `random`, `abs`,
   `sqrt` or `pi`, and uses `Int` numerics). They match December 12's 184 by group, ID (file for test literals), source,
   outcomes and ticks. Four test literals moved within their files. No other comparable program differs under `fresh`.
   Two programs differ between the engines in some
   modes only, the forced `RunScopedReader` and its reversed copy. Under `today` and `tiers` Lean gives the values of
   condition 2 and C# refuses. Under `fresh` the engines agree.

### 9.4 Inventory for task 2

**Host-built, forced and captured trees whose outcome differs from `tiers`.** In C#, none. In Lean, two: the forced
`RunScopedReader` and its reversed copy, which `tiers` gives the values of condition 2 and `fresh` refuses with
`UnknownName(y)`, as C# does under both. The reason is §9.1's second reader. `F.P` reaches the local-only alias `A`
through `F` with no activation, so `A`'s key takes the calculation's binding context. Under `tiers` that is the first
reader's context in Lean, so `A` finds the cell that `F(1)`'s own row established (§4.1 (b)). Under `fresh` it is the
entry's own context, so the row runs again and is refused at `y`.

**Sharing and cost.** `fresh` changes a key only where §9.1's readers fall back to the access context. That happens on a
declaring chain with no activated level inside an exported calculation. There, `tiers` shares an entry or cell with the
reader (in Lean, and in C# for property keys) or with every other exported calculation of the run (C#'s alias keys),
and `fresh` separates that key from the reader's. In C#, no comparable record costs more or less under `fresh` than
under `tiers` on any route. Steps, checkpoints, depth and materialized items are equal, apart from the two
timeout-bound literals of condition 1. Lean has no charges, and its
retention (alias cells and property entries at the end of a run) is the same under `tiers` and `fresh` for every program
with the same outcome; the forced `RunScopedReader` keeps two alias cells and no property entry under `fresh`, against
two cells and two entries under `tiers`. Both orders of that tree lose reuse of the reader's alias cell in Lean and
stop before publishing the two values. The C# charge comparison shows no extra work. It does not count cache hits.

**Pins whose expected outcome changes under `fresh`**, compared with today, by kind, as §6.4 lists them for `tiers`:

- **The two detached test classes**: 155 of 355 fail forced into `fresh`, exactly the 155 that fail under `tiers`. The
  one test that fails only under `none` is still the mutation guard's `RunScopedReader` row.
- **The whole fast tier**: forced into `fresh`, the scratch `KatLang.Tests` (67,953 test cases, 41 minutes) has 356
  failures in 157 methods, the same 356 as forced into `tiers` (44 minutes). Re-running the 157 methods in today's mode in
  the same build (3,293 cases) fails 4: `SemanticCampaignTests` (2), `SemanticExhaustiveCampaignTests` (1) and
  `ContinuousIntegrationPolicyTests` (1) need the Git repository the export lacks. The remaining 352 failures are §6.4.1's
  `tiers` column exactly: 152 in `DetachedExportedEvaluationTests`, 62 `HostParentDifferentialTests`, 46
  `DetachedInputDiagnosticContextTests`, 21 `SuccessfulTransportPublicationTests`, 19 `RetainedCellReuseMessageTests`, 16
  `HeldPlanEventTraceTests`, 9 `PropertyKeyDepthTests`, 8 `HeldMemberCallExecutionTests`, 8 `LanguageSpecRunnerTests`, 3
  `DetachedPlannedLoopModeTests`, 2 `AlgorithmMemberAliasRouteTests` and one each in the six classes §6.4.1 lists. The twelve
  `AliasUnify*ReviewRegressionTests` failures of December 12 no longer occur on this base. The other test projects were
  not run forced.
- **Conformance**: the same three cases and two probes as under `tiers`. `exported-property-refused-through-callable-of-its-own-call`
  gives `1`, `algorithm-route-value-use-refuses-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse` give
  values, and so do probes 2 and 3 of `loop-step-algorithm-member-admission-waits-for-the-first-iteration`.
  The three main cases have outcome, error and cache guards in `LanguageSpecCases.lean`. Each now publishes one
  `P`. The two probes are checked by the surface runners. Their parent case keeps its Lean guard and outcome.
  No other conformance case or probe changes, nor any tutorial, generator-prompt,
  explorer, SEM-2B or re-entry program.
- **The host-parent corpus**: 82 of its 470 cases change, the same 82 as under `tiers`: HP-18 (9), HP-19 (15), HP-20 (7),
  HP-21 (1), HP-22 (13), HP-23 (3), HP-24 (3), HP-25 (19), HP-26 (3), HP-27, HP-28 (one each), HP-29 (2), HP-32 (3), HP-35
  and HP-39 (one each). Of the 82, 80 turn refusals into values. HP-22o changes from
  `LocalOnlyProperty(Sub, captured)` to `AmbiguousOpen(G)`. HP-18g keeps `LocalOnlyProperty(Q, captured)`
  with a different C# diagnostic frame. Its Lean cache changes from empty to one `P` and one `Q`. HP-18a and HP-18b
  keep their refusals. The 82 count outcomes and diagnostic changes. The model omits R-1 records, so these counts
  do not inventory the trace assertions on deleted machinery.
- **The receiver-head replay**: 23 of its 30 sources change from a refusal to a value, in C# and in Lean alike, and so do
  384 of its 646 recorded orders, the same as under `tiers`: W, WI, WO, WC1, WC4, WOC1, S01 to S05, M1, M2, M2C1, M2C3,
  M2INV, M3, M4, M5, M9, M10, M11 and F1. Seven Lean guards emitted by
  [the replay](experiments/receiver-head/Program.cs) change. W and WC4 each change the outcome, error and cache
  checks. They now publish one `P` and one `Q` each. WC1 no longer matches W (its fourth item is `[6]` where W
  gives `1`). Both WC2 checks still hold.

**The host contract.** The owner accepted one limit on 2026-12-13 (§9.6). A host-built local-only property that
requires a name no enclosing level declares is outside the contract. `C5-host-free-local` gives `(7, 7)` or `(9, 9)` by
reader order, today and under the rule. `evaluator-and-hosting.md` § Detached evaluation of exported properties defines
only the falsely `Exported` twin. Task 2 rewrites that section and should state the limit there.

### 9.5 Runs and logs

The original recording runs used `main` @ `a9710c6e` on 2026-12-13. Three summaries read those records. The original
one under `C:\Temp\wd3` exempted the local-only control before the owner had decided the reading. The review's,
`C:\Temp\wd-review-16899\survey\out\summary.md`, applies condition 4 as written and fails it. The one made after the
owner's answer, `artifacts\validation\b1-ii-recheck-20261213\owner-reading\summary.md`, applies the owner's reading and
states the as-written failure beside the verdict. The two recorders, the model and the inputs are unchanged.

| Run | Time | Result | Logs |
| --- | --- | --- | --- |
| Counterexample phase (scratch `C:\Temp\wd3\cx`) | 07:47–07:50 | All 8 programs and 40 Lean observations met their expectations. This phase excludes the local-only survey control. | `C:\Temp\wd3\cx.log`, `C:\Temp\wd3\cx-summarize.log`, `cx\out\summary.md` |
| C# survey (`-Phase CSharp`, scratch `C:\Temp\wd3\sv`) | 07:50–08:36 | 8,777 full and 35,185 compressed records; the capture of the two detached classes passed 355 of 355 | `C:\Temp\wd3\sv-csharp.log`, `sv\out\record.log`, `sv\out\capture.trx` |
| Targeted probes (condition 1) | 08:36 | 12 inputs, 11 front-end refusals, one program evaluated in C# and Lean | `C:\Temp\wd3\probes.tsv`, `C:\Temp\wd3\probe\` |
| Pins (`-Phase Pins -FullPins`) | 08:37–10:04 | §9.4 | `C:\Temp\wd3\sv-pins.log`, `sv\pins-classes.txt`, `sv\pins-fast.txt`, `sv\out\pins-*.trx` |
| Lean (`-Phase Lean -Workers 2`) | 10:05–11:14 | 43,065 observations over 8,613 programs; 431 drivers, none failed. The driver holding `RuntimeAliasCellLifetimeTests.cs:443` took 43 minutes | `C:\Temp\wd3\sv-lean.log`, `sv\out\lean.tsv`, `sv\out\lean\` |
| Summarize | 11:15, 11:24, during review and after the owner's answer | Condition 4 fails as written and holds as the owner read it. [The dated tables](experiments/without-detachment/results-2026-12-13.md) include both orders of the witness. | Review: `C:\Temp\wd-review-16899\survey\out\summary.md`, `table.tsv`, `results.md`. After the answer: `artifacts\validation\b1-ii-recheck-20261213\owner-reading\summary.md`, `summarize.log` |

**Pre-review repository validation, level V2** (recorded at 10:15, before it ran; logs in `C:\Temp\wd3\validation`). The candidate
changes no production code, test code, law or generated artifact. It changes a leaf Lean module of the `KatLangArityLaws`
glob, the experiment kit under `docs/design/experiments/` and design and Constitution records, which only the scanning tests
read. The scope is December 12's: build `KatLang.Tests`; run the four scanning classes and the two detached test classes;
build the `KatLangArityLaws` target; `git diff --check`. Results over `main` @ `a9710c6e` with this candidate, 11:25 to
11:28: the build passed (`build.log`). 624 of 624 tests passed (`test.log`, `tests.trx`): `MaintainedDocumentationConsistencyTests`
174, `LeanLocalOnlyReasonPatternTests` 32, `ReleaseVersionSourceTests` 37, `ArtifactRegenerationPolicyTests` 26,
`DetachedExportedEvaluationTests` 333 and `DetachedPlannedLoopModeTests` 22. `lake build KatLangArityLaws` completed with
277 jobs (`lake.log`; its warnings are the existing lints of untouched modules). `git diff --check` reported nothing, and the
checkout's HEAD and status were the same before and after. After this paragraph was written, the four scanning classes
ran again on the final text and passed 269 of 269 (`rerun\test.log`), and `git diff --check` again reported nothing. Not
run: the fast and slow tiers, the other six Lean targets and `check-frozen-layer-citations.ps1` (no frozen layer is touched).

**Independent review.** Logs are under `C:\Temp\wd-review-16899`. The counterexample replay (`cx`) and C5 replay
(`c5`) reproduced all 50 C# records and all 240 comparable Lean observations exactly (`audit.log`). The survey
analysis (`survey.log`) uses the original observations and checks condition 5 against the December 12 records in
`C:\Temp\wd2\out`. Recounting the original forced-test TRX files gave the same inventory (`pins-classes.log`,
`pins-fast.log`). A separate Lean driver checked the named publications in §9.4 (`pins.lean`, `pins-lean.log`).
The V2 project build, 624 tests, 277-job Lean build and whitespace checks passed (`validation\steps.log`,
`validation\tests.trx`, `validation\lake.log`). The last text corrections concern this inventory and the review
record. Final check logs are under `final`.

**Second check of the records.** The 14 files of the candidate had the SHA-256 values of the review's final snapshot
(`final\paths-after.txt`), so its validation covers them. A separate script, which imports nothing from the kit,
recounted condition 4 from the original observations in `C:\Temp\wd3\sv\out`. It gave the table of §9.3, both outcomes of
the witness in every mode, on every route and in both engines, and the counts of §9.6
(`artifacts\validation\b1-ii-recheck-20261213\recount.py`, `recount.log`). The check added two parts of §9.6, what
the witness means for the rule and the question for the owner, and this paragraph. It ran no build and no test: the
added text is in this document alone, which no test reads.

**After the owner's answer.** `replay.py` now applies the owner's reading to condition 4, the kit's README describes
it, and no other file of the kit changed. Its summary was made again from the original observations (logs in
`artifacts\validation\b1-ii-recheck-20261213\owner-reading`: `summarize.log`, `summary.md`). The five conditions hold,
and condition 4 names the as-written failure. The summary differs from the review's in four places and nowhere else:
the heading of condition 4, a new sentence below it that states the as-written failure, the verdict line of
condition 4 and the stop line, which is gone. The regenerated tables are byte-identical to the dated
ones, and `table.tsv` to the review's. The counterexample phase's summary still gives "holds" five times
(`cx-summarize.log`). Four changed copies of the records show that the condition still fails on a family that starts
an exported calculation, and on one that starts none when a mode changes an outcome of it in either engine
(`negative_check.py`, `negative_check.log`). Repository validation is level V0. The changes made after the review are
in this document, the kit's README and `replay.py`, and the two Constitution records. No test, build or script of the
solution reads any of them. `git diff --check` reported nothing. The Lean model, the dated tables and the other seven
files of the kit keep the hashes the review validated.

**Review of the later edits (2026-12-13).** The five files changed after the review were compared with its snapshot,
rebuilt from `final\worktree-after.patch`; the other nine kept its hashes. Run again over copies of the original
observations, `replay.py summarize` and `tables.py` gave the dated tables byte for byte, the review's `table.tsv` and
the summary made after the answer, and the counterexample phase's summary gave "holds" five times. A check with the
kit's own definitions gave every number added after the review. Condition 4 still fails on each of the 67 families
that start an exported calculation when `fresh` takes today's outcomes there, in C# and in Lean separately, on the
forced `RunScopedReader` when Lean's `fresh` takes the values of `tiers`, and on the control when one route of one
mode changes its outcome. The statement on the host contract matches `Ast.cs` and the public API baseline:
`Property`, `PropertyExposure`, `Property.RequiredAncestorParameters` and `Expr.Param` are public, and the summary of
`PropertyExposure` requires a publicly constructed tree to supply accurate exposure. The review corrected three
passages of this section (the parts of §9.6 the second check added, the kit files the answer changed, and the
comparison of the summaries), one sentence of §9.6 (the C1-c2 model ran in Lean only) and the result sentence of
item 5 in `decision-lineages.md` § R-1. Its logs, and those of the repository validation of the whole candidate, are
in `artifacts\validation\b1-ii-review-20261213`.

**Check for a changed outcome that removes order dependence (2026-12-13).** In a copy of the observations, changing
the reversed control's `fresh` result from `(9, 9)` to `(7, 7)` made the two orders agree. The summary then skipped
the comparison across modes in that engine. Condition 4 now checks each order independently of whether the orders
still differ. The modified records fail the check in C# alone, Lean alone and both together. In the original survey
all 91 families with multiple orders and no detachment point keep each order's outcome across the four modes
where measured. The verdict stands.

Assumptions and limits:

- **No C# implementation.** The C# side is a third switch of the mutation-guard seam in a scratch copy; the inert R-1
  bookkeeping still runs there (records are made, never judged). The Lean side is a model beside the live evaluator.
- **The witnesses are a sample.** The argument of §4.1 (3) is informal; the targeted probes cover the one reader it does
  not reach directly.
- **Orders.** The kit reverses recognized multi-row host trees. Source keeps the survey's permutations, up to 24 per
  recognized source. A single recorded order gives no evidence about reordering.
- **Pins.** The slow tier, `KatLang.Formatting.PublicApi.Tests` and `KatLang.CLI.Tests` were not run forced into `fresh`.
- **Lean coverage.** 8,613 of the 8,777 full records. Lean has no deferred-module form, so the 26 deferred programs
  are C#-only. Already resolved module trees such as `C1-module` run in both engines.
- **Host-limit outcomes** (56 recorded programs) are excluded from the comparisons, as in §8.

### 9.6 After the stop: the recommendation, the question and the owner's answer

**Prefer B1 (iii) over B1 (i) for the exported case.** Under §7's option (i), accepting the unactivated chain as a
host-contract limit leaves the forced `RunScopedReader` with different answers in Lean and C#. Option (iii) would
refuse a local-only binding reached through an unactivated chain inside an exported calculation. That gives both
engines a common refusal point, at the cost of potentially rejecting reads that need no missing input. The exact
diagnostic and the effects on other trees are unmeasured.

Neither alternative as written addresses the failing witness. Its property is local-only from the start and its
free `x` has no lexical owner. Task 2 waited for the owner's answer below. The recommendation left the decision,
the measured rule and the laws unchanged.

**What the witness means for the rule** (second check of the records, 2026-12-13, before the owner's answer).

- **The witness is outside the rule's reach.** The rule changes how an exported calculation starts, and the control
  starts none. Option (i) is `tiers`, which gives the same two outcomes. Option (iii) refuses only inside an exported
  calculation, so by its statement it leaves them too; it was not measured. On the families that do start an exported
  calculation, the records hold nothing against (ii). Under today's rule 68 families are order-dependent without an
  effect in C#. The control is one of them, and the other 67 each reach a detachment point. None of the 67 is
  order-dependent without an effect under `tiers` or `fresh`, in either engine. Lean's 69th family under today's rule is
  the forced `RunScopedReader`. Of the three variants, only `fresh` removes it.
- **A host can build the tree, against the documented contract.** `Property`, `PropertyExposure`,
  `Property.RequiredAncestorParameters` and `Expr.Param` are public, so the tree can reach `Evaluator.Run*`. Its
  classification is inaccurate. `LocalOnlyCapturedAncestorParameters` with `["x"]` states that the call of an enclosing
  owner binds `x`, and no enclosing level declares `x`. The documentation of `PropertyExposure` requires a publicly
  constructed tree to supply accurate exposure, and `Evaluator.Run*` does not reclassify it. The rules define the
  outcome of the falsely `Exported` twin: `UnknownName`, in `evaluator-and-hosting.md` § Detached evaluation of exported
  properties ("What changed for hosts"). No rule defines the outcome of the falsely local-only one.

**The question for the owner.** Task 2 waited for one of two answers.

1. *Condition 4 tests the rule.* It covers the families that start an exported calculation. The control is then a limit
   of the host contract, the same as today, and is recorded as one. On this reading the five conditions hold, and task
   2 can start.
2. *Condition 4 is meant as written.* A rule for a host-built local-only property that requires a name no enclosing
   level declares comes first, with its own measurement. C1-c2 with required owners refuses the control with
   `UnknownName(x)`. That model ran in Lean only, as a rule of its own that keeps detachment, not combined with
   `fresh`. It keeps three families of its own order-dependent without an effect (§9.3, condition 4).

**The owner's answer (2026-12-13): the first.** Condition 4 tests the rule. B1 (ii) holds, and task 2 can start from
the inventory of §9.4. The control is a limit of the host contract. A host-built local-only property that requires a
name no enclosing level declares keeps the outcomes measured here, under today's rule and under the decided one
alike, and this task adds no rule for it. The recommendation between options (i) and (iii) at the start of this
section answered the stop and is no longer needed.
