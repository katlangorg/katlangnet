# Detached reuse under the binding's own owner: the C1-c2 rule and its model (December 2026)

**Status.** On 2026-12-10 the owner approved Option C1-c2 of the [rule consolidation review](rule-consolidation-review-2026-12.md) (§4.3–§4.5) as the DIRECTION for detached reuse, model first. This document states the rule, describes the executable model and reports what the model does on the witnesses. It changes nothing in the language: ledger R-1 stays in force until an implementation lands, the live Lean evaluator and the C# evaluator are unchanged, and every existing Lean/C# comparison still runs the live evaluator. Measured over `main` @ `f0bf90a7` (the triage baseline is `9697cb6d`). `main` moved to `2d8f1734` before this work landed; the replay was run again over that commit and gave the same results (§3.1).

- The model: [`OwnerEstablishmentModel.lean`](experiments/owner-establishment/OwnerEstablishmentModel.lean) (until 2026-12-13 `lean/KatLangArityLaws/OwnerEstablishmentModel.lean`, its own module of the `KatLangArityLaws` target, which the removal of the bookkeeping of detached evaluation moved out of the build, see the [kit's README](experiments/owner-establishment/README.md); it imports `KatLang` only, edits no frozen module, states no theorem and builds no bridge to `RetainedCellReuse.lean` or `CellInputsErasure.lean`).
- The replay: [`docs/design/experiments/owner-establishment/`](experiments/owner-establishment/README.md), which runs every witness through today's C#, today's Lean and the model.

**Findings.**

1. **C1-c2 can be stated, and modelled, without a list of reads** (§1.5). The model keeps one entry per activation (the detachment it was entered under) and the served set of the running evaluation. The brief's stop condition is not met.
2. **798 C# witnesses, 797 comparable in Lean.** C# and live Lean agree on 796, including ticks and shared diagnostic payloads. One forced-exposure host tree exposes an existing disagreement (§3.1). The C# collection-limit control is recorded separately.
3. **The review's predictions hold except for C-R4 and C-R5** (§3.2). The model gives the predicted (c2) outcome for X-C1, X-C2, X-C5–X-C8, X-C11–X-C16, C-R1, C-R2, C-R3, C-R6 and C-R7. For HP-29a/b (C-R4, C-R5) the review predicted `UnknownName(y)` in both orders, but the keying-activation variant gives **values**.
4. **The literal rule loses refusals at a reader's own inaccessible input** (§4.4). This is a defect: HP-29a, HP-29b and two new witnesses, D1.2 and D2.2; the smallest is D2.2. A local-only binding nested in an inner call of the detached call is keyed by the inner call, so E-22 (iv)'s keying-activation check does not see the detached `y` it requires. **A rule change fixes it**, and it needs only static facts: refuse a read of a local-only binding when any activation the binding requires is detached (§1.2, 6(c); `Policy.requiredOwners`). It refuses all four. HP-29 and D2 are then refused in both orders. D1's other order stays a value, as it is today, because a held plan's retained route skips the read (finding 5). It also closes a hole that exists today (D2.1). For an alias with no property of its own, the model approximates "required" by the whole declaring chain, and that over-refuses one control (D4). A precise version needs the front end to classify alias rows (open question 2).
5. **Row order** (§4.5). Owner-based calculation removes the order dependence of the review’s two binding pairs. Order still matters for demands that reuse a position, a plan route, or a fresh call’s publication (§4.5). Two results outside the binding stores still keep their first demand’s result, today and under c2:
   - **a lazy position** forced first by an attached row: N1p with rows `V[1], B(1)` gives a value, `B(1), V[1]` a refusal;
   - **a held plan's retained route**: D1 under required owners. A fresh call can also publish a property value created while detached (InvokePublishes).

   These counterexamples leave the stronger no-inaccessible-input requirement unresolved. Sections 4.5 and 8 give concrete rule choices.
6. **Nineteen values turn into refusals in ordinary source, in three classes** (§4.2). R4's and Option K's own cases keep their outcomes.
   - 10: a detached reader forces a lazy position or a held call that reads its own detached call (C-R1 class: N1a, N1p, RH-WC3, RH-M2C4);
   - 1: it invokes a returned callable into its own call (Option K class: N2p);
   - 8: a binding of an invocation entered by a detached evaluation keeps that detachment (N3b, N5b).

   In host trees with forced exposure, 25 more values become refusals at the read of a local-only alias of the detached call, the brief's third refusal at the read. Today R-1 admitted those because the cell's record showed no detached read.
7. **Effects and retention** (§4.6, §5).
   - Tick counts are unchanged wherever the outcome is (N6 in all 24 orders, N6b, X-C5, X-C6, C-R7).
   - No per-reader history accumulates on a model binding: the R-1 record of N7's one cell grows by one item per detached reader (16 at 16 iterations), and the model keeps none.
8. **Reuse reasons** (§8, open question 1). The literal model emits neither `NamedAliasReuse` nor `UnnamedAliasReuse` on any witness. With required owners, only the propertyless-alias refusal still uses `UnnamedAliasReuse` (4 witnesses), and that refusal is no longer a reuse.

## 1 The rule

### 1.1 Terms

A **retained binding** is a zero-argument property entry (the property cache; Q-37, CACHE-PUB-1) or the binding cell of a runtime-target alias (any non-parameter row; ledger E-20). Its **key** is today's (E-20, E-23, E-36): an exported binding's key names the owning invocation of its declaring chain, or the run when no call owns the chain; a local-only binding's key names the binding context of the nearest activated level of its declaring chain. An alias with no property of its own is keyed and treated as local-only (`aliasCellIsExported` is false for it). An **activation** is a lexical activation (`ParameterActivation`); an **invocation** is an activation an actual call made (`ownsInvocation`). A **detached** activation is one whose inputs an evaluation may not take (E-22 (i): an exported binding's evaluation detaches its enclosing calls).

### 1.2 Statement

The rule, as it would replace R-1's input records (ledger R-1, PROP-08's retained-cell clauses):

1. **OWNER.** An exported binding belongs to the nearest actual invocation of its declaring chain, or to the run if the chain has none. For a local-only binding, take the binding context in its key. Context zero belongs to the run. A context minted by an invocation belongs to that invocation, including when a chain with no activation takes its key from the access context. Otherwise use the nearest declaring activation. The model reports a missing owner if a nonzero context has neither. An activation retains the values and need cells it received at entry.
2. **ENTRY DETACHMENT.** Every invocation is entered under a detachment: the activations whose inputs the evaluation that entered it may not take — those detached in the entering context and those served (5) by the evaluation governing at entry. It is fixed when the invocation is entered and never changes. The run's is empty.
3. **ESTABLISHMENT.** An ordinary demand for a cold binding starts its calculation under its owner's entry detachment, an exported binding's also with its own enclosing calls detached, exactly as today (E-22 (i); R4: the enclosing calls and nothing else). The key is still computed at the request. A miss takes the owner’s binding context and input tiers. Exported calculations clear the tiers. Lexical wiring, the call stack and the plan keep their existing roles.
4. **REUSE.** After the local-binding read gate succeeds, a warm channel or property read reuses the outcome under its key without consulting the reads made during establishment. After a successful outermost property publication, ordinary reads reuse that entry. A runtime alias reuses one cell per key with separately memoized channels. A miss that fails to publish, re-entry and a fresh invocation have the behavior specified below. Q-37's re-entrant calculation of a property under construction and the explicit zero-supply invocation (5) are unchanged.
5. **GOVERNANCE.** Every evaluation is governed by a SERVED SET, the activations whose inputs it may not take. A binding's own computation — a property's calculation, an alias cell's VALUE and CALLABLE channels — is governed by the binding: the detachment of its establishment (3). Every other demand is governed by the evaluation that makes it, when it makes it: a lazy position of a binding's value forced later, a held plan or captured call executed later, a returned callable called later, and an explicit zero-supply invocation `P()`, which is the reader's own call (CACHE-PUB-1; today's context). Each of them also keeps the detachment of the context it was created in. Finishing the establishing reader does not transfer its authority to a later demander. A lazy value produced by a fresh invocation can carry its creation context into a publication (InvokePublishes). Call-by-need is unchanged: a lazy position is computed once, under the evaluation that forces it FIRST, and every later demand takes that value; a held plan's route, once classified, is retained (CR-13, CR-15). These two first-demand results are not bindings, and the rule leaves them as they are today (§4.5).
6. **REFUSALS STAY AT THE READ.** A read through an activation detached in the reading context or served by the governing evaluation is refused where it happens, with that read's own refusal (E-22 (ii)–(iv); PROP-08; the run-time half of RES-08): a captured parameter is `UnknownName`, a local-only member and an `open` step `LocalOnlyProperty`. In particular a detached reader is refused
   - (a) at a call it makes into its own invocation (Option K, R9: following a returned callable adds no static requirement; the call is the reader's own demand, so the read of the invocation's input inside it is refused);
   - (b) at a lazy position or held call it forces (C-R1, HP-25o), when it is the first to force it (clause 5);
   - (c) at a **local-only binding of a call it detaches**: a READ of a local-only binding is refused before anything is established or reused when an activation the binding REQUIRES is detached in the reading context or served — the activation keying it, the owner of each enclosing parameter its exposure names (`PropDef.requiredOwnerDepths`, else the nearest owner of each name) and, for an alias with no property of its own, which names no requirement, every activation of its declaring chain. The refusal is the binding's: `LocalOnlyProperty` with its name and exposure (for an alias with no name, today's placeholders).
7. **FAILED AND REFUSED ESTABLISHMENT.** A refusal by 6(c) happens before anything runs: nothing is established, nothing ticks, and the binding stays cold for the next reader. A failure inside the computation is the binding's outcome: an alias cell keeps it (E-20: a retained failure is never absence) and a failed property calculation publishes nothing (success-only publication), so the next demand of a property calculates again. Effects executed before a failure stay counted (RUN-09). An unhandled failure ends the public run (RUN-07). The internal retry driver in §4.6 checks the effects on a subsequent demand in the same evaluator state.
8. **INTENDED INVARIANT AND COUNTEREXAMPLES.** The intended invariant is that a detached evaluation never takes an input of an activation it detaches, neither by its own read (6, refused at the read) nor through a local-only binding that requires the activation (6(c), refused at the binding). A value it takes from an exported binding, or from a binding owned outside the activation, is that binding's owner's: its computation read under the owner's detachment, as static exposure permits (R9). This attributes a binding’s calculation to its owner. It does not establish the stronger invariant for all subsequent observations. D1.1 and WarmPosition.1 distinguish a legitimate owner read from a later reader obtaining an inaccessible result. The required-owner check is a partial repair. It does not hold for the two first-demand results of clause 5: a detached evaluation takes a lazy position an attached evaluation forced first, and executes a held plan through a route an attached evaluation classified first, without a read (§4.5; the same holds today).

Clause 6(c) is the one place where the rule goes beyond a literal transfer of today's E-22 (iv), which checks only the KEYING activation. The literal statement loses refusals (§4.4); the model runs both statements (`Policy.literal` and `Policy.requiredOwners`), and this document recommends the second.

### 1.3 Whose activation governs each demand

| Demand | Governed by | Its context's detachment | Example |
| --- | --- | --- | --- |
| A binding's establishment (first demand of a property's READ, of an alias cell's VALUE or CALLABLE) | The binding (its owner's entry detachment; an exported binding's enclosing calls) | The establishment context | X-C11: `A`'s row reads `y` through `B(0)` under the run, whoever reads `A` first |
| A later VALUE or CALLABLE demand of an established binding | A warm channel reuses its outcome. An unobserved alias channel can still run under the binding’s establishment detachment | — | X-C12: `P` reuses `A` |
| A lazy element of the binding's value forced later | The evaluation that forces it first; later demands take its value | The binding's computation context | N1: `P = V[1] + 0` is refused at `y` in `V`'s element, `V.count` and `V[0]` are not; after a row `V[1]`, `P` takes the forced element |
| A held plan or captured call executed later | The evaluation that executes it (a route already classified is reused) | The context that captured it | C-R1: `Q` executes the held `Box.Mk(5)`, refused at `Mk`; D1.1: the route an attached row classified is reused |
| A returned callable called later | The calling evaluation | The caller's, inside the callable's lexical chain | N2: `P = A(5) + 0` calls `Get`, refused at `y` |
| An explicit zero-supply invocation `P()` | The invoking evaluation (CACHE-PUB-1) | Today's | unchanged |
| Any of these after the establishing reader finished | As above: the demander, never the establisher | As above | N1, N2 in every row order |

### 1.4 What stays as it is

- **R4** (detachment covers the enclosing calls only): the model detaches exactly `chainActivations` of the binding (`EvalCtx.detach`), so a returned callable keeps its value in both row orders: the 14 HP-23 cases give today's outcome (§3.3).
- **R9, Option K** (static exposure follows the written selection only): the classification is an input of the model, which changes no exposure; the portable case `exported-property-refused-through-callable-of-its-own-call` and its two probes give today's outcomes (§3.3).
- **Option B** (a read that can never pass is refused before the program runs, landed in `60144566`): such a program never reaches an evaluator, so it never reaches the model either. Every source witness of the replay parses with `SourceProvenance.ParseValid`; the replay stops on a source error.
- **The keys and the publication law** (E-20, E-23, E-36, Q-37, CACHE-PUB-1): the model keys and publishes exactly as today. What changes is only the context a binding's computation runs in and what a reuse checks.

### 1.5 Why no list of reads is needed

The brief's stop condition — "stop and report if c2 cannot be stated without a list of reads, or if the model needs one" — is not met. The rule above refers to static facts (a binding's key, exposure and required owners), to one fact fixed when an invocation is entered (its detachment), and to one fact of the running evaluation (its served set). The semantic decision needs only those facts: one entry per activation and the served set. R-1 needs its record because it lets the first reader's context compute the binding and must later find out what that computation read; under C1-c2 the context is the owner's, so nothing about the computation has to be remembered. The read sites stay (6): they are where a read is refused, as in E-22, and their completeness stays E-22's open question (R2), but no history of those reads enters a binding’s reuse decision. Section 2.3 describes the inert scratch writes incurred by delegating to the live code.

## 2 The model

### 2.1 Running it

```lean
import KatLangArityLaws.OwnerEstablishmentModel
open KatLang KatLang.OwnerEstablishmentModel
-- Clause 6(c) as approved literally, or with required owners (§1.2):
#eval (modelRunCountedWithState .literal program rootRows).1
#eval (modelRunCountedWithState .requiredOwners program rootRows).1
```

`modelRunResultM` and `modelRunCountedM` are `runResultM` and the corpus's `runCountedM` over the model, with the same admission prefix, root wiring and run boundary. `modelRetention` and `liveRetention` read what a final state retains. The module builds with the `KatLangArityLaws` target (`lake build KatLangArityLaws.OwnerEstablishmentModel`, about 2 s after `KatLang`). The replay generates Lean drivers that import it next to `CoreTests.HostParentDifferential` and runs them with `lake env lean` (§3.1).

### 2.2 What it replaces

The live evaluator is open-recursive (`EvalCall`, `EvalRec`, `evalStep`); the model is `ownerStep`, the live `evalStep` with five arms replaced and every other arm delegated unchanged, under the same fuel search (`modelFuel`, `modelSearch`, `modelOp`).

| Arm | Today | Model |
| --- | --- | --- |
| `aliasValue` | `reuseRetainedCell` over `aliasBindingCell` | clause 6(c) (`refuseAliasRead`), `modelAliasBindingCell` (establishment in the owner's context), the VALUE channel governed by the binding (`governWith`) |
| `resolveAliasChase` | the runtime step `runtimeAliasStepWith`, a judged reuse | `modelRuntimeAliasStep`: 6(c), the cell, the CALLABLE channel governed by the binding |
| `aliasOriginBinding?` | `aliasBindingCell` | `modelAliasBindingCell` |
| `evalNeedUserSupply` | a value view's judged reuse | 6(c) and the governed VALUE demand |
| `evalZeroArgPropertyAccessCounted` | the reader's context, detached for an exported binding, served (`servingDetached`); E-22 (iv) for a local-only read | 6(c); a READ calculated in the owner's establishment context and governed by it; an explicit INVOCATION in today's context |

The model bypasses the production per-cell record creation (`recordCellInputs`, `aliasBindingCellRecorded`), the reuse judgment (`judgeRetainedCellReuse`, `reuseRetainedCell`, `CellRecords.admit`, `CellInputs.dependsFor`, `CellInputs.admit`), forwarding between records, `aliasCellContext`'s `EvalCtx.reattach`, `servingDetached` and the reuse refusal payloads (`aliasReuseRefusal`). Kept and changed: the read-site notes (`noteCellInput`, `noteMemberAccess`, `noteOpenAdmission`, `noteOpenAccess`; `noteLocalOnlyRead` becomes 6(c)) become one check against the governing evaluation's served set, with no record.

### 2.3 State

The model adds no field to `EvalState`. It keeps its state in `EvalState.cellInputs`, the one field the live evaluator leaves unused when no R-1 record is ever made: `serving` holds the served set, and `records` holds a marker record whose watermark and readers are the served set (so the live read-site notes refuse exactly a read through a served activation, `CellRecords.lateRefused`), a first-sight frontier, and one ENTRY per activation (its entry detachment). Every context of a model run is marked with the marker's address (`EvalCtx.inputRecord`). The delegated note code reads and writes the marker’s scratch `reads` list for deduplication within an evaluator step. The model discards these writes before and after each evaluator dispatch, including on failure. No binding can retrieve them on a later demand. The replay measures and checks the final state for leftover scratch reads and per-cell R-1 records. An implementation keeps the entry detachment on the activation itself and the served set on the evaluation, and needs neither marker.

**First sight.** An activation's entry is recorded at the first evaluator call whose context's lexical chain holds it (`noteFirstSight`), with the detachment fields of that context and the served set then in force: the body of a new activation is entered in some context and evaluated in contexts derived from it, so the first such call sees the detachment it was entered under. The contexts the model derives itself (an establishment) record their new activations directly. An owner with no entry when one of its bindings is demanded is reported loudly (`illegalInEval "owner-establishment model: activation N has no recorded entry"`); no replayed program reached it.

### 2.4 Limits of the model

- It is a model beside the evaluator, not a candidate implementation: it reuses the live read sites through the marker, so it enforces 6 exactly at today's enumerated sites (R2's open completeness question is unchanged), and it states nothing about C#.
- An explicit zero-supply invocation keeps today's context (§8, open question 6).
- Lean has no host limits: a C# run stopped by one (`CollectionSizeLimitExceeded`, RUN-03) is not run in Lean (one program, §3.1).
- No theorem: agreement with the live evaluator outside the five arms is by construction (delegation), and everything else is observed on the witnesses.

## 3 The witnesses

### 3.1 How they were run

The [replay](experiments/owner-establishment/README.md) ran on 2026-12-11 over `main` @ `f0bf90a7` with this document's files in the checkout. `main` then moved to `2d8f1734` (one written declaration per identity). That commit changes admission and the declaration component of the binding keys in both engines, which the model shares with the live evaluator, and none of the five arms the model replaces (§2.2). The replay ran again over it on the same day: the 798 C# records are the same, in another order, and `out/lean.tsv`, `out/table.md` and `out/summary.md` are the same byte for byte.

- **Today’s C#.** The scratch probe uses the host-parent harness to compare its C# routes, including structured diagnostic payloads and ticks. It captures the actual trees used by the detached-evaluation tests. When a test activates a mutation seam, the probe observes the tree in a separate production execution context. The original mutation test still exercises its seam. The filtered scratch run executes 333 detached-evaluation tests and one explicit witness test.
- **Today’s Lean and the model.** The 2,391 counted observations cover 797 programs. Each program starts from the live empty state or the model’s initial state. The three counted runs record outcome, diagnostic payload, tick count and retention. The replay verifies one observation per witness and policy and propagates driver failures. RETRY also guards both attempts against the independently measured C# trace.
- **Not run in Lean.** One program, `R1_AKnownDependentCell_IsRefusedBeforeItsChannelRuns#4` (`range(1, 999999999)`), stops at C#'s host limit `CollectionSizeLimitExceeded`. Lean has no such limit (RUN-03).
- **Production agreement.** Of 797 comparable witnesses, 796 agree. On the host tree `WithoutDetachment_TheSameTreesAreNotRefused#6`, the test forces `F.P` exported. Production C# returns `UnknownName(y)`. Live Lean returns `((6, 6), (10, 6))`. Both variants of the model return the C# refusal. All four runs record zero ticks. This is a value-to-refusal change against live Lean and agreement with production C#. On ordinary source the front end rejects the access before the run (`RunScopedReader_CorrectlyClassified_IsRefusedAtTheLocalOnlyMember`). The 333 original detached-evaluation test cases, including their mutation runs, still pass.
- **Classification baseline.** Changes are classified against today's Lean.

The complete table (798 rows: C# and Lean today, both forms of the model with ticks, agreement and class) is tracked beside the replay as [`results-2026-12-11.md`](experiments/owner-establishment/results-2026-12-11.md).

| Group | Programs | What |
| --- | --- | --- |
| REVIEW | 6 | The review's §4.5 alias and property pairs, verbatim (X-C11 to X-C16) |
| RECON | 9 | The review's witnesses whose programs it does not print, reconstructed (§9): X-C1, X-C2, C-R2, X-C5, X-C6, C-R7, X-C7, X-C8, C-R6 |
| NEW | 81 | The brief's new witnesses, each in every row order (§3.4) |
| RETRY | 4 | Independent attached and detached readers of the two failing bindings, both orders. Internal drivers continue with the same state after catching the first error. |
| LOOP | 15 | Retention under a loop of 1, 2, 4, 8 and 16 iterations (§5) |
| DEFECT | 8 | The lost refusal's smallest witnesses and their controls, both orders (§4.4) |
| HP | 154 | Host-parent corpus cases HP-19 to HP-29 and HP-32 (C-R1 = HP-25o, C-R3 = HP-25u, C-R4 and C-R5 = HP-29a and b) |
| RH | 30 | The receiver-head replay's `original.kat` and every variant of `witness.kat` |
| CF | 135 | Every case and probe of `call-reference-demand.json` and `loop-steps.json` that evaluates or fails in evaluation |
| DE | 356 | Every distinct program `DetachedExportedEvaluationTests` runs, including each case that pins a reuse refusal |

The reuse-refusal pins of `RetainedCellReuseMessageTests` run programs that are already in these groups:

- the receiver-head witness WC4, in the RH group;
- HP-19a, HP-29a and HP-29b, in the HP group.

Its other programs pin refusals that are not reuses: WC1 (RH), HP-29c (HP), and a conditional branch member written in the test itself.

### 3.2 The review's witnesses

The "Review (c2)" column is the review's §4.5 prediction (by judgment, not run). Tuples are row values, `[…]` a list, and a refusal is written as `Kind [names]`. C# and Lean agree on every row, so "Today" is both.

| Id | Rows | Today | c2 | c2+req | Review (c2) | Agreement |
| --- | --- | --- | --- | --- | --- | --- |
| X-C11 | `B(7), A(5), B(1)` | `LocalOnlyProperty [A, exported, NamedAliasReuse]` | `(7, 6, 6)` | `(7, 6, 6)` | `(7, 6, 6)` | Yes |
| X-C12 | `B(7), B(1), A(5)` | `UnknownName [y]` | `(7, 6, 6)` | `(7, 6, 6)` | `(7, 6, 6)` | Yes |
| X-C13 | `B(7), V, B(1)` | `(7, 100, 100)` | Same | Same | `(7, 100, 100)` | Yes |
| X-C14 | `B(7), B(1), V` | `UnknownName [y]` | `(7, 100, 100)` | `(7, 100, 100)` | `(7, 100, 100)` | Yes |
| X-C15 | `A(5), F.P` | `(6, 6)` | Same | Same | Unchanged | Yes |
| X-C16 | `V, F.P` | `(100, 100)` | Same | Same | Unchanged | Yes |
| X-C1 | held call, dot form `Box.Mk(5)` | `LocalOnlyProperty [A, exported, NamedAliasReuse]` | `(7, [6], 1, [6])` | `(7, [6], 1, [6])` | `(7, [6], 1, [6])` | Yes |
| X-C2 | grouped form `(Box.Mk)(5)` | `(7, [6], 1, [6])` | Same | Same | `(7, [6], 1, [6])` | Yes |
| X-C5 | ticking root alias, attached reader first | `(8, 6, 2)`, 2 ticks | Same | Same | Unchanged | Yes |
| X-C6 | the exported reader first | `(6, 8, 2)`, 2 ticks | Same | Same | Unchanged | Yes |
| X-C7 | number from a member function, attached first | `(41, 41)` | Same | Same | `(41, 41)` ("the same holds") | Yes |
| X-C8 | the exported reader first | `UnknownName [y]` | `(41, 41)` | `(41, 41)` | `(41, 41)` | Yes |
| C-R1 (HP-25o) | held member call executed under `Q` | `LocalOnlyProperty [Mk, captured]` | Same | Same | Unchanged | Yes |
| C-R2 | control | `(7, [6], [6], 1)` | Same | Same | Unchanged | Yes |
| C-R3 (HP-25u) | `A(1)` before `B(1)` | `LocalOnlyProperty [A, exported, NamedAliasReuse]` | `LocalOnlyProperty [Mk, captured]` | Same as c2 | `P` succeeds, the later `Q` refused as C-R1 | Yes. Without its last row, `B(2)`, the program gives `(7, [6], 1, [6])`, so `P` succeeds; with it, `Q` is refused at `Mk` (RH-WC4, the same program, run separately) |
| C-R4 (HP-29a) | `B(7), X.Algorithm(0), B(1)` | `LocalOnlyProperty [alias, conditional, UnnamedAliasReuse]` | `(7, 1, 6)` | Today's | `UnknownName [y]` | **No.** c2 loses the refusal (§4.4); c2+req refuses with the binding's placeholder payload |
| C-R5 (HP-29b) | `B(7), B(1), X.Algorithm(0)` | `UnknownName [y]` | `(7, 6, 1)` | `LocalOnlyProperty [alias, conditional, UnnamedAliasReuse]` | `UnknownName [y]` | **No**, as C-R4 |
| C-R6 | control | `((6, 6), (10, 10))` | Same | Same | Unchanged | Yes |
| C-R7 | control | `(6, 7, 2)`, 2 ticks | Same | Same | Unchanged | Yes |

The review's C-R4/C-R5 prediction assumed that the detached `P` demands the unnamed alias `{ y.M }` itself. It does not. The alias is keyed by `Sel(0)`'s binding context (E-20) and owned by the call `Sel(0)`, which the run entered when it established `X`. Under the literal rule, `P` therefore reuses a cell that read `y` legitimately, under its owner (§4.4).

### 3.3 The corpora

Changes against today's Lean, in the form "c2 / c2+req" where the two differ:

| Group | Programs | Same | Refusal → value | Value → refusal | Refusal → another refusal |
| --- | --- | --- | --- | --- | --- |
| REVIEW | 6 | 3 | 3 | 0 | 0 |
| RECON | 9 | 7 | 2 | 0 | 0 |
| HP | 154 | 92 / 93 | 4 / 2 | 6 | 52 / 53 |
| RH | 30 | 26 | 0 | 2 | 2 |
| CF | 135 | 131 | 4 | 0 | 0 |
| DE | 356 | 248 (one further C# host-limit case is outside this comparison) | 0 | 22 | 85 |
| NEW | 81 | 58 | 6 | 17 | 0 |
| LOOP | 15 | 15 | 0 | 0 | 0 |
| DEFECT | 8 | 6 / 3 | 2 / 0 | 0 / 3 | 0 / 2 |
| RETRY | 4 | 4 | 0 | 0 | 0 |
| **All** | **798 (797 comparable)** | **590 / 588** | **21 / 17** | **47 / 50** | **139 / 142** |

Two kinds of change never occur: no program changes from one value to another, and no program keeps its outcome with a different `tick()` count.

What stays the same:

- The 14 HP-23 cases (R4: returned callables in both row orders).
- HP-25o (C-R1).
- The Option K case `exported-property-refused-through-callable-of-its-own-call` and its two probes.
- Every CF case outside the four reuse-refusal pins.
- Every judged (front-end-classified) HP case except HP-25u, HP-29a/b and HP-32f/g.

### 3.4 The new witnesses

Every family runs in every row order. Its sources are in [`Witnesses.cs`](experiments/owner-establishment/Witnesses.cs) and, with each order's outcome, in the results table. In the table below, an order number in parentheses is the order's position in the enumeration. Values that differ only by permutation are the same outcome.

| Family | What it witnesses | Orders | Today (C# = Lean) | c2 | c2+req |
| --- | --- | --- | --- | --- | --- |
| N1p | A lazy element of a property entry forced later by the exported `P` (`V = B(0)`, `P = V[1] + 0`) | 6 | Value in 4 orders, `UnknownName [y]` in 2 | `UnknownName [y]` in all | As c2 |
| WarmPosition | Attached and detached readers force the same position | 2 | `(3, 3)` or `UnknownName(y)` | Same | Same |
| InvokePublishes | Detached `V().count` and attached `V[1]` | 2 | `(3, 2)` or `UnknownName(y)` | Same | Same |
| RetryAlias / RetryProperty | Driver catches the first failure and dispatches the second reader with the same stores | 2 per store | `DivisionByZero` twice, ticks 1 → 1 for the alias and 1 → 2 for the property | Same | Same |
| N1a | The same through an alias cell | 6 | Value in 4, `UnknownName [y]` in 2 | `UnknownName [y]` in all | As c2 |
| N2p | A returned callable in a property entry, invoked later by `P` (`P = V.Invoke() + 0`) | 2 | `(1, 1)` and `UnknownName [y]` | `UnknownName [y]` in both | As c2 |
| N2a | The same in an alias cell, called later | 2 | `UnknownName [y]` in both | Same | Same |
| N3a | Nested detachment: `P = G(2).Algorithm(1) + 0` reaches the exported `Q` of `G`, which reads the run's `A` | 6 | Value in 2 orders, `UnknownName [y]` in 3, `LocalOnlyProperty [A, exported, NamedAliasReuse]` in 1 | `(6, 6, 7)` in all, permuted | As c2 |
| N3b | An alias of an invocation `H(0)` that the detached `P` entered, first demanded by the root | 2 | `(6, 7)` in both | `UnknownName [y]` in both | As c2 |
| N3b-control | The same alias with `H` entered by the root | 1 | `(6, 7)` | Same | Same |
| N4p | Recursion through a property entry (`V` read again by `P` while `V` is calculated) | 2 | `UnknownName [y]` (1 tick, 0 ticks) | `(1, 1)`, 2 ticks, both | As c2 |
| N4a | Recursion through an alias cell | 2 | `DemandCycle`, 1 tick | Same | Same |
| N5 | A failed alias establishment (`Bad = Fail(tick()).Algorithm`), then `P` and `Q` | 6 | `DivisionByZero`, 1 tick | Same | Same |
| N5v | A failed property establishment (`BadValue = tick() / 0`) | 6 | `DivisionByZero`, 1 tick | Same | Same |
| N5b | N3b with effects: the establishment refused under its owner's detachment | 6 | Values, 2 ticks | `UnknownName [y]`, 1 or 2 ticks (the run ends at the refusal) | As c2 |
| N6 | Effects on both stores: a ticking root alias `A`, a ticking root property `V`, `P = A(5) + V`, `tick()` | 24 | Values, 3 ticks | Identical in all 24 orders | Identical |
| N6b | An invocation's property entry `T = tick() * 10` read by `P = T + 1` and by the row | 6 | Values, 2 ticks | Identical | Identical |
| D1 | A named local alias `A = y.M` of an inner call, reached through `X = B(0)`'s held call | 2 | `(6, 6)` and `UnknownName [y]` | `(6, 6)` in both | `(6, 6)` and `LocalOnlyProperty [A, captured]` |
| D2 | A local-only property `Q = y + 1` of an inner call, reached through the returned `Get` | 2 | `(2, 2)` and `UnknownName [y]` | `(2, 2)` in both | `LocalOnlyProperty [Q, captured]` in both |
| D2c | Control: `Q = k + 1` requires only the inner call's own input | 2 | `(1, 1)` | Same | Same |
| D4 | Control: an unnamed alias `{ z.M }` reading only the inner call's own `z` | 2 | `(1, 6)`, permuted | Same | `LocalOnlyProperty [alias, conditional, UnnamedAliasReuse]` in both |
| N7, N7b, N7c | Retention in a loop (§5) | 1 each at 5 sizes | Values | Same | Same |

## 4 Classification

### 4.1 Refusal → value (17 in both forms, and 4 more under c2 only)

All 17 are explained by the owner's inputs.

- **An exported binding owned by the run** whose computation reads `y` through a call into `F` (`A = B(0).Algorithm`, `V = B(0)` over `Get(k) = y + 40` or `Pick(k) = if(y == 1, 100, 200)`). Its owner may read `y`, so the detached `P` takes its value (R9). Today the alias is refused by R-1, because its record holds the read of `y` and `P` detaches it; a property computed for `P` first runs in `P`'s detached context. This covers 15 witnesses:
  - X-C11, X-C12, X-C14, X-C1, X-C8;
  - HP-32f, HP-32g;
  - the four CF pins: the cases `algorithm-route-value-use-refuses-binding-reuse` and `algorithm-route-dot-form-refuses-binding-reuse`, and probes 2 and 3 of `loop-step-algorithm-member-admission-waits-for-the-first-iteration`;
  - N3a.3 to N3a.6, the same for the run's `A` read through `G`'s `Q`.
- **Q-37's re-entrant calculation runs under the owner** (N4p.1, N4p.2). A calculation of `V` started inside `P`, including the second one started while `V` is under construction, runs under the run, takes the branch that reads `y`, and completes: `(1, 1)` with two ticks in both orders. Today a calculation of `V` started inside `P` runs in `P`'s detached context and is refused at `y`, after one tick when `V` is the first row and none when `B(1)` is.

The 4 more under c2 only are the lost refusals of §4.4: HP-29a, HP-29b, D1.2 and D2.2.

### 4.2 Value → refusal (47 under c2, 50 under c2+req)

- **(a) A reader with forced exposure reads a local-only alias of its own detached call: 25.** These are DE 19 and HP 6 (HP-19f, j, k, m, o and HP-25k). The reader is declared exported, although the front end classifies it local-only, and it reads `A`, a local-only alias of the call it detaches. It is refused at that read (§1.2, 6(c): the brief's "local-only binding of the detached call"). Today R-1 admits the reuse, because the cell's record holds no read of the detached call: the "independent cell", "freshly owned", open-route and count-only controls. With correct classification no such reader exists: a member that reads `A` requires `y` and is local-only (Q-59).
- **(b) A reader forces a lazy position or a held call that reads its own detached call: 10 (C-R1's class).**
  - N1a and N1p, four orders each: `P` forces `V[1]`, whose element reads `y`.
  - RH-WC3 and RH-M2C4: `Q` forces a held `Box.Mk(5)` that selects the local-only `Mk`.

  Today the read is admitted when an attached row established the binding. The read runs in the context the position or call captured, which does not detach `F(1)`, and no record refuses it:
  - a property entry (N1p) has no record;
  - an alias cell's record (N1a, RH-WC3, RH-M2C4) counts `F(1)`, entered inside the cell's own computation, as "the cell's own work, an input of no cell".

  Under the model the read is governed by the evaluation that forces it, and is refused in every order.
- **(c) A reader invokes a returned callable into its own call: 1 (Option K's class).** In N2p.1, `P = V.Invoke() + 0` runs `Get(0)`, which reads `y`. Today this is admitted after the root has established `V`; the model refuses it in both orders, as N2a is refused today.
- **(d) A binding of an invocation entered by a detached evaluation: 8.** These are N3b in both orders and N5b in all six. `H(0)` is entered by `P`, which detaches `F(1)`, so `H`'s local-only alias `A = B(t).Algorithm` is established under that detachment, and its row is refused at `y` even though the root demands it (`R(5)`). The control N3b-control, with `H` entered by the root, keeps its value. Today the alias row runs for whoever demands it. This is the model’s interpretation of clause 2 ("under its own owner and that owner's detachment, whoever demands it first"); open question 4 asks whether it is wanted.
- **Host-only inputs of the access context: 3.** The two hand-built `FreeParameter_WithNoLexicalOwner` rows have a property owned by the root and a free `x` that only its reader supplies. The read changes from 7 to `UnknownName(x)`, and the invocation from 6 to `NotAnAlgorithm`. An unused transported argument still gives 42. The third is the mis-exposed runtime-alias tree in §3.1. The root-owned binding cannot inherit the first caller’s `y`. Both variants refuse, agreeing with production C#.
- **(e) Required owners only: 3.**
  - D2.1 closes a hole of today's rule. The root establishes `Q`, and `P` then takes `y + 1` through `Get`, although it could not read `Q`.
  - D4.1 and D4.2 over-refuse. The unnamed alias `{ z.M }` reads only the inner call's own `z`, but the model's whole-chain approximation counts `F(1)` as required (open question 2).

### 4.3 Refusal → another refusal (139 under c2, 142 under c2+req)

136 of them are the forced-exposure reads of §4.2 (a). Their refusal moves to the read of the local-only alias, which carries the binding's own `LocalOnlyProperty` (`[A, captured]` or `[B, captured]`, reason `Exposure`). Each is refused before anything inside it runs. They change from:

| Today's refusal | Programs |
| --- | --- |
| The reuse refusal `[A, captured, NamedAliasReuse]` | 54 |
| A deeper read's refusal (`[Sub, captured]` 39, `[G, captured]` 12, `[Mk, captured]` 5, `[V, captured]` 1) | 57 |
| `UnknownName [y]` | 23 |
| `AmbiguousOpen [G]` (the ambiguity is never reached) | 2 |

Of the 107 changed DE programs against live Lean, two contain a free host parameter and 105 use an exposure override (`MisExposed`, `ExportedAlready`, or `Export(…, ["F", "P"])`). Of the 62 HP cases that change under c2, 57 are forced or host-built trees. The other five are ordinary source: HP-25u (C-R3) and the predicted HP-29a/b and HP-32f/g.

The remaining 3 are C-R3's class: HP-25u, RH-WC4 and RH-M2C3. `P` now succeeds and publishes, and the later `Q` is refused at `Mk` as in C-R1, as the review predicted. Required owners add D1.2, D2.2 and HP-29b (§4.4).

### 4.4 The defect: lost refusals of the literal statement

The literal clause 6(c) refuses a read of a local-only binding only through its KEYING activation, as E-22 (iv) does today. A local-only binding declared in an inner call of the detached call is keyed by the inner call. When that inner call was entered by an attached evaluation, the binding is established under the inner call's detachment, reads the detached `y`, and the detached reader takes the result: it observes an input it could not read directly. The smallest witness we found for a named property is D2.2:

```katlang
Cap(meta r) = r
F(y) = {
  P = X.Algorithm(0)
  Sel(k) = {
    Q = y + 1
    Get(j) = Q + j
    if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
  }
  Cap(Sel(0))
}
B = F(1).Algorithm
X = B(0)
B(1), X.Algorithm(0)
```

How each engine treats it:

- **What happens.** `X`, owned by the run, holds the callable `Get` of the call `Sel(0)`, which the run entered. The exported `P`, detached from `F(1)`, calls it. `Get` reads `Q`, which is local-only and keyed by `Sel(0)`'s activation; `P` does not detach that activation. `Q` is therefore established under its owner `Sel(0)`, reads `y`, and `P` obtains `y + 1`.
- **Today.** This order is refused at `y`, because `X` is computed in `P`'s detached context. The other order, D2.1, gives the value: that is today's own hole.
- **c2.** `(2, 2)` in both orders.
- **c2+req.** `LocalOnlyProperty [Q, captured]` in both orders, because `Q` requires `y` and `y`'s owner `F(1)` is detached for `P`.

The same loss appears in three more witnesses:

- **HP-29a and HP-29b** (C-R4 and C-R5), with the unnamed alias `{ y.M }` inside `Sel(0)`;
- **D1.2**, with the named alias `A = y.M`.

**A rule change fixes it**: clause 6(c) with required owners. The facts it reads are static. The front end's exposure classification already gives each local-only member its required owners (Q-59, `PropDef.requiredOwnerDepths`), so no list of reads is needed. `Policy.requiredOwners` restores the refusal on all four lost-refusal rows and keeps the control D2c, where `Q = k + 1` requires only the inner call. It leaves D1.1 as today (§4.5). An alias with no property of its own states no requirement, so the model checks its whole declaring chain. That approximation over-refuses D4. The precise rule needs the front end to classify the requirement of an alias row the way it classifies a member (open question 2).

### 4.5 Row order

Which non-effect families' outcomes depend on the row order:

| Engine | Families |
| --- | --- |
| Today (C# = Lean on these families) | D1, D2, N1a, N1p, N2p, N3a, WarmPosition, InvokePublishes |
| c2 | WarmPosition, InvokePublishes |
| c2+req | D1, WarmPosition, InvokePublishes |

In N5b, N6 and N6b the values change with the order only through `tick()`. Their tick counts are equal in every order, except N5b under the model, where the run ends at the refusal.

C1-c2 removes the dependence of a binding's establishment on its first reader. Two results that are not bindings keep their first demand's result, in the model as today:

- **A lazy position is call-by-need.** With rows `V[1], B(1)`, N1p's position is forced first by the root, and `P` takes `3`. With `B(1), V[1]`, `P` forces it first and is refused at `y`. WarmPosition runs both rows in both orders through production C#, live Lean and both policies. All four agree on `(3, 3)` and `UnknownName(y)`, with zero ticks.
- **A held plan's route, once classified, is retained (CR-13, CR-15).** In D1.1, the root's `X.Algorithm(5)` classifies the held `A(0)`'s route. `P`'s later execution then reaches `y.M` without reading `A`, so clause 6(c) has no read to refuse. Today gives the same value.

**A fresh call can establish a property entry.** InvokePublishes changes the detached reader to `P = V().count`. Rows `V[1], B(1)` return `(3, 2)`. Rows `B(1), V[1]` give `UnknownName(y)` when the root forces the list returned by the detached fresh invocation. Both outcomes hold in all engines at zero ticks. Keeping CACHE-PUB-1 unchanged makes an unqualified promise that every entry is established under its owner false. The owner must settle fresh-call publication before that promise can become a language rule.

Possible treatments of a warm position or a retained route need separate evaluation (open question 5):

- **a record of what the position or the route read**, which C1-c2 exists to remove; or
- **a further static rule**, applied at every demand to a position or a retained route that a detached evaluation takes:
  - a position: refuse it when it was created under an activation the evaluation detaches;
  - a route: re-check clause 6(c) for the route's callee binding.

### 4.6 Effects and publication

Tick counts:

- No program keeps its outcome with a different tick count.
- The effect witnesses keep today's counts in every order: N6 (24 orders, 3 ticks), N6b (6 orders, 2 ticks), X-C5, X-C6 and C-R7 (2 ticks).
- Counts change only with the outcome. In N4p, the re-entrant calculation completes under its owner (two ticks instead of one or none). In N5b, the run ends at the refusal (one or two ticks instead of two).

An ordinary read that finds a published value performs no second calculation. The distinction between one publication and one evaluation is observable in:

- Q-37's re-entrant calculation of a property under construction;
- a property whose calculation failed, which publishes nothing and is calculated again by its next demand.

What a refused or failed establishment leaves behind:

- **A clause 6(c) refusal** happens before the cell lookup or the cache, so it establishes and publishes nothing.
- **A failure inside an establishment, including a refusal at a read inside it,** is the binding's outcome:
  - the alias cell keeps it (RetryAlias: the second failure adds no tick);
  - a property publishes nothing (RetryProperty: the second failure adds one tick).
- **Public execution** ends at the first unhandled failure. **Same-state recovery** is tested by RetryAlias and RetryProperty. The internal drivers catch each row’s failure, keep its activation, stores and tick counter, and issue the second reader’s demand. Both reader orders yield division by zero twice. The alias ends the attempts at ticks 1 and 1. The property ends them at ticks 1 and 2. The public program still stops after one tick.

## 5 Retention

The LOOP witnesses (sources in `Witnesses.cs`):

- **N7**: a loop body that calls `F(n)`, whose exported `P` reads the run's alias `A`, n times.
- **N7b**: each iteration establishes a local cell that reads a run-scoped cell.
- **N7c**: each iteration publishes an exported lazy entry.

Each column below shows the size at n = 1, 2, 4, 8, 16. Alias cells and property entries are the same today and under the model; the R-1 record columns are today's, and the entry columns the model's.

| Witness | Activations | Alias cells | Property entries | R-1 records | R-1 record items (reads, readers, forwards) | Model entries | Model entry items (detached owners) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| N7 | 6, 11, 21, 41, 81 | 1 | 1, 2, 4, 8, 16 | 1 | 1, 2, 4, 8, 16 | 6, 11, 21, 41, 81 | 3, 5, 9, 17, 33 |
| N7b | 7, 12, 22, 42, 82 | 2, 3, 5, 9, 17 | 2, 3, 5, 9, 17 | 2, 3, 5, 9, 17 | 4, 8, 16, 32, 64 | 7, 12, 22, 42, 82 | 5, 8, 14, 26, 50 |
| N7c | 5, 10, 20, 40, 80 | 0 | 2, 4, 8, 16, 32 | 0 | 0 | 5, 10, 20, 40, 80 | 2, 4, 8, 16, 32 |

- **What is kept.** For each activation, the detachment it was entered under, fixed at entry. For each evaluation, the served set, held on the evaluation's stack and restored when it ends. For each binding, its outcome, exactly as today. Reuse accumulates no per-reader history on a model binding. Today one R-1 record per alias cell grows by an item for each detached reader admitted to it: N7's single cell holds 16 items after 16 iterations, kept for the whole run.
- **For how long.** An entry lives as long as its activation. Today's activations are kept for the run (`EvalState.lexicalActivations`), so a completed Lean run with A recorded activations holds at most A entry headers. Reachability-based reclamation and a byte cap for C# remain implementation questions.
- **Size.** The model copies each entry's detached owners, and the copies grow linearly in N7 to N7c (about 2n + 1 items for N7). More generally the stored list size is the sum of the owner-list and outer-watermark lengths across entries, in addition to the A headers. With up to A distinct owners per entry this can grow quadratically across nested calls. Sharing an immutable set can reduce duplicate storage; one reference per activation bounds references, not the backing sets or total bytes.
- **Growth shapes.** Detachments in a loop add one entry per new activation and nothing per binding or per reader (N7). Local cells per iteration (N7b) and lazy entries per iteration (N7c) grow exactly as the stores grow today.

## 6 Implementation scope

What an implementation of C1-c2 removes or changes, measured over `main` @ `f0bf90a7`. The line numbers are that commit's. At `2d8f1734` the two cited document parts have the same content further down: the part of `evaluator-and-hosting.md` at lines 705–775 (its retained-cell part from line 737), and PROP-08 from line 4701, before this change's own Constitution note.

**Lean, `lean/KatLang.lean`.**

- **Removed**: 30 definitions, 386 lines, about 30.5 KB:
  - the record types `CellInputs` (with `note`, `dependsBelow`, `dependsFor`, `refusalFor`, `admit`) and `CellRecords` (with `note`, `noteReads`, `admit`, `lateRefused`);
  - the record helpers `cellInputsAt?`, `noteCellInputsAtOne`, `noteCellInputsAt`, `lateRefusedFrom`, `cellInputsStep` (with its two laws), `noteCellInput` and `EvalState.noteInput`;
  - the reuse machinery `servingDetached`, `aliasCellContext` (its `EvalCtx.reattach` arm), `aliasReuseRefusal`, `recordCellInputs`, `aliasBindingCellRecorded`, `judgeRetainedCellReuse` and `reuseRetainedCell`.
- **Changed**:
  - the read-site notes `noteMemberAccess` (25 lines), `noteOpenAdmission` (12), `noteOpenAccess` (25) and `noteLocalOnlyRead` (10) become one check against the governing evaluation's served set;
  - `EvalCtx.inputRecord` (18 occurrences) and `EvalState.cellInputs` go;
  - `localOnlyReadRefused` becomes clause 6(c), which reads `PropDef.requiredOwnerDepths`, already in the tree.
- **Added**: an entry detachment on `ParameterActivation`, the establishment context, and the served set on the evaluation.
- **References**: `KatLang.lean` refers to R-1 223 times, and all of `lean/` 2,074 times.

**Lean proofs** (`KatLangArityLaws`).

- **Affected historical layers** (zero deletions budgeted by this model). Their existing imports, statements and assumptions remain supported. Any later retirement needs a Lean-checked replacement and the ledger’s compatibility process:
  - `RetainedCellReuse.lean`: 598 lines;
  - `CellInputsErasure.lean`: 1,608 lines;
  - `CellInputsErasureReplay.lean`: 108 lines;
  - `CellInputsErasureGuards.lean`: 252 lines.
- **Reworked**:
  - `EvaluatorCacheLaws`: 96 references;
  - `HeapInsertionBinderExits`: 60;
  - `DetachedEvaluation`: 41;
  - `AliasBindingCellStateTransport`: 38 (retired on 2026-12-13, [ledger § Retired frozen claims](formal-correspondence-ledger.md#retired-frozen-claims));
  - `ActivationChainMinting`, the E-37 module, which names `reuseRetainedCell`;
  - about 50 modules whose state frames carry `EvalState.cellInputs`.

**C#.**

- `dotnet/src/KatLang/Evaluator.RetainedCells.cs`: 377 lines, 23,740 bytes, removed.
- `Evaluation/OpenSelectionObservations.cs` (586 lines, 34,748 bytes), which observes the open consumptions R-1 notes: what remains is the served-set check at the same sites.
- `Evaluation/DetachedEvaluationTestSeam.cs` (59 lines): loses its reuse-judgment switch.
- About 116 reference lines across 15 files: `Evaluator.cs` 53, `NeedCell.cs` 12, `Evaluator.Aliases.cs` 11, `EvaluationBudget.cs` 10, `EvalError.cs` 8, `KatLangError.cs` 5, and others.
- Public surface: `LocalOnlyPropertyReason.NamedAliasReuse` and `UnnamedAliasReuse` (open question 1).

**Tests and traces.**

- `HostParentDifferential/OpenConsumptionTrace.cs` (1,284 lines, 92,013 bytes) and `HeldPlanEventTrace.cs` (661 lines, 43,511 bytes): the R-1 record traces.
- `RetainedCellReuseMessageTests.cs` (385 lines, 23,266 bytes): the reuse refusal messages.
- `DetachedExportedEvaluationTests.cs` (3,887 lines, 208,778 bytes): 107 programs change outcome against live Lean (106 against C#) (§4.2, §4.3), most of them in section 5c (`R1_…`), and the mutation guard `R1_WithoutTheReuseJudgment_…` loses its subject.
- The HP-19 to HP-29 and HP-32 pins: 62 changed outcomes under c2.
- Conformance: two cases of `call-reference-demand.json` and two probes of `loop-steps.json` turn from refusals into values.
- The receiver-head replay's pinned outcomes: RH-WC3, WC4, M2C3, M2C4.

**Documents.**

- The formal correspondence ledger: row R-1 (33,349 UTF-16 code units, excluding the line ending) is rewritten, and E-20, E-22, E-23, E-31, E-36 and E-37 are restated (§7).
- `language-rules/evaluator-and-hosting.md` § Detached evaluation of exported properties: lines 611–681, 50,624 bytes. Its "Retained runtime-alias cells" part (lines 643–681, 28,278 bytes) is replaced.
- The Constitution:
  - PROP-08's retained-cell bullets and host contract: lines 4692–4811, 16,669 bytes;
  - RES-08's run-time half;
  - the 83 mentions of R-1.
- `decision-lineages.md` § R-1.

## 7 The ledger rows, restated

These are proposals for when an implementation lands. The ledger is not edited by this task.

- **R-1 (DETACHED REUSE OF RETAINED RUNTIME-ALIAS CELLS) → OWNER ESTABLISHMENT.**
  - A retained binding, whether an alias cell or a property entry, is established at its first ordinary demand. An explicit fresh invocation can also publish, with the consequence in §4.5. An ordinary calculation runs under its owner's entry detachment and, for an exported binding, with its own enclosing calls detached. Later demands reuse it by key, with no read-history judgment.
  - A READ of a local-only binding is refused before anything is established or reused when an activation the binding requires is detached in the reading context or served by the governing evaluation (clause 6(c)).
  - Every other read through such an activation is refused where it happens, with its own refusal.
  - Evidence: this model and its replay. The open qualification "that the notes are ALL the input reads is NOT PROVED" becomes "that the read sites are all the input reads", which is R2's question, unchanged.
- **E-20 (ALIAS-CELL-LIFETIME).** Clauses (i) to (v) are unchanged: one key, one cell. A local-only alias's row is supplied in its owner's establishment context instead of "at the watermark of its declaring level, whichever reader reaches it first" (`EvalCtx.reattach`).
- **E-22 (EXPORTED-DETACHED).**
  - (i) holds for the binding's own computation, under its owner's entry detachment instead of the reader's context; the call stack and plan are still the reader's.
  - (ii) and (iii) are unchanged as refusals at the read, but R-1's exception ("unless, inside a retained cell's computation, the read lands below a reader admitted to that cell while a detached evaluation … is served") becomes "a read through an activation the governing evaluation serves is refused".
  - (iv) extends to alias cells and to the required owners.
- **E-23 (INNER-PROPERTY LIFETIME).** Keys and owning invocations are unchanged. (iv), "an entry held for a chain's owning invocation is what every later cacheable READ through that chain returns", still holds, except for reads refused by clause 6(c), which return nothing.
- **E-31 (read records and the watermark observer).** The historical watermark statement remains about R-1. A separate current-policy statement would describe the entry invariant: an activation's entry detachment is fixed when the activation is entered and contains every activation detached in the entering context or served by the evaluation that entered it.
- **E-36 (nominal `AliasBindingCellKey`).** Unchanged. `aliasBindingCellRecorded` goes, and with it the R-1 layer's erasure, which factored through the key (since 2026-12-13 it keeps the alias table as it is).
- **E-37 (activation chains at alias-chase visits).** `reuseRetainedCell` leaves the definitions list. The conditional public-run statement must be re-checked for the changed runtime step, where the cell is established in its owner's context.

## 8 Open questions

1. **Do the two public reuse reasons stop being emitted?**
   - **Literal statement.** Neither reason was observed. No witness emits `NamedAliasReuse` or `UnnamedAliasReuse`, against 66 and 1 in today's Lean (the same in production C#). A named alias's read is refused with `Exposure`; an exported alias is never refused.
   - **Required owners.** The refusal of an alias with no property of its own keeps today's placeholder payload, `alias`, conditional, `UnnamedAliasReuse` (4 witnesses). It now refuses a read rather than a reuse, so "cannot reuse" in its message is wrong for a first demand.
   - **Choices for the owner.** Retire both reasons (they remain in the public enum, unused, or are removed in a breaking change), or keep `UnnamedAliasReuse` with a new message.
2. **Clause 6(c): keying activation or required owners, and what does an alias with no property require?** The literal statement loses refusals (§4.4); required owners fix them using static facts. For a propertyless alias, the model's whole-chain approximation over-refuses (D4). A precise rule needs the front end to classify an alias row's required owners like a member's. Recommendation: required owners, with alias rows classified.
3. **Which payload should clause 6(c) carry?** The model gives the binding's `LocalOnlyProperty`, as E-22 (iv) does today. The review predicted `UnknownName(y)` for HP-29, the refusal of the required parameter's own read.
4. **Does an invocation entered by a detached evaluation keep that detachment for later attached demands?** The model assumes yes (N3b, N5b: the root's `R(5)` is refused). The alternative would narrow the owner's detachment to the activations the binding requires, so that `H`'s bindings could read `y` when the root demands them. That alternative needs care with lazy and returned results that cross the boundary.
5. **Should C1-c2 also cover the first-demand results that are not bindings?** These are memoized lazy positions and retained plan routes (§4.5). Today has the same gap. Options:
   - accept the gap;
   - adopt the static rules of §4.5, after a census of what they refuse;
   - or decide that a detached evaluation never takes a memoized position.
6. **Explicit zero-supply invocations (CACHE-PUB-1, Q-83).** `P()` is the reader's own call and can still establish an entry under the reader's context. InvokePublishes (§4.5) shows a later ordinary read can then fail. Should a qualifying fresh call establish the entry under the owner’s detachment, or should its reader-specific calculation be ineligible for publication?
7. **Re-entrant calculation (Q-37) under the owner.** N4p gains a value, and its tick count becomes two in both orders (today one or none): the calculations of `V` that `P` starts run under the run instead of the detached `P`. Is the effect count acceptable?
8. **Forced exposure, reader independence and read-site completeness.** The 107 changed DE programs are forced-exposure or hand-built trees. Of the changed HP cases, 57 are also forced or host-built. Those pins test the rule on trees the front end never produces, so whether they keep their purpose should be decided program by program. R2's open completeness question for the read sites is unchanged. Reader independence holds for establishment and not for the results of question 5.
9. **Proof and C# parity.** The model is Lean only and states no theorem. An implementation needs:
   - the entry invariant (E-31's replacement);
   - the clause 6(c) soundness argument against the exposure judgment;
   - the replay's outcomes pinned in both engines;
   - a C# design for entry detachments: `ParameterActivation` holds one reference, and the served set lives on the evaluation stack.

## 9 Verification, assumptions and limits

Verified, with commands run:

- **The model builds.** `lake build KatLangArityLaws.OwnerEstablishmentModel`, after the last edit.
- **The replay ran** on the revised model. The checked table records all three observations for each comparable case, and separately identifies the C# limit control.
- **Repository validation.** V3 covers the experimental cross-engine semantics. The required commands are the fast .NET phase, one slow run covering exposure, aliases and identity-keyed stores, and the Lean phase (all seven targets). The reviewer’s coordination receipt records exits, counts and log paths. No production C# evaluator, live Lean evaluator, frozen layer or existing comparison has been edited.

Assumptions:

- **RECON is a reconstruction.** The review's probe directory is not tracked:
  - X-C1, X-C2 and C-R2 use the receiver-head witness (`HeldMemberCallWitness`) with the review's rows;
  - X-C5, X-C6 and C-R7 use a ticking root alias, `Pick(tick()).Algorithm`, read through `F`;
  - X-C7 and X-C8 use a member function `Get(k) = y + 40`;
  - C-R6 uses the retained-alias fixture of `DetachedExportedEvaluationTests`.

  Each gives exactly the review's printed "today" outcome in both engines. That supports the reconstruction, but does not prove it is the review's program. On 2026-12-11 the owner accepted these nine reconstructions in place of the review's original programs, which exist only as untracked scratch files outside this checkout.

Limits:

- **First sight.** An activation's entry detachment is taken from the first evaluator call that sees the activation. No replayed program reached the model's missing-entry guard.
- **Read sites.** The model enforces refusals at the read through today's read sites.
- **No C# model.** There is no C# model, and no Lean proof relates the model to the live evaluator. The five replaced arms are observed on the witnesses, and the rest is delegation.
- **The witnesses are a sample.** The DE and HP groups are dominated by forced-exposure trees. The ordinary-source witnesses are REVIEW, RECON, NEW, DEFECT, LOOP, RH, the CF cases and the judged HP cases.
