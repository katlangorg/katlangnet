# KatLang Semantic Constitution: law summary

> **MOD-10, owner decision of 2026-12-14, option (c), implemented 2026-12-14 in C#.** One condition decides for every pass and every diagnostic of a loading clause whether a verdict is reported before the clause is selected: it reads only written text no module of the unit can change. No list of kinds is kept: the Grace and spread markers, collecting bindings, the output rule for inferred parameters, A1's self-dependent inference, the forwarding verdicts that read an inferred list, the clause's own declarations, absent or missing `open` targets and a directive's written form join where they are fixed, and a new code joins without a decision. A verdict waits only for a reason MOD-10 names, each with its witness. `Price(0) = 0 ⏎ Price(x) = x * load(u) ⏎ Price(0)` is now refused before any clause is selected. PAR-06, PAT-04, RES-05 and MOD-07 follow MOD-10.

> **The reason of a local-only refusal removed — owner decision of 2026-12-14, option (b), implemented and recorded 2026-12-14, Lean and C# together.** PROP-08: the reason that the note below left with one value goes too, the public enum `LocalOnlyPropertyReason` and the property `EvalError.LocalOnlyProperty.Reason` (a breaking change of the public API, named in the release notes) and Lean's `LocalOnlyReason`. A `LocalOnlyProperty` refusal is its description, name and exposure, and the exposure explains it. No outcome, diagnostic message or counter changes. The removed declarations are listed in the [formal correspondence ledger](../design/formal-correspondence-ledger.md#2026-12-14-the-reason-of-a-local-only-refusal).

> **The bookkeeping of detached evaluation and the reasons `NamedAliasReuse` and `UnnamedAliasReuse` removed — owner sub-decision B2 of 2026-12-12, implemented and recorded 2026-12-13, Lean and C# together.** PROP-08: the two reasons, which no refusal gives since the decision, are removed from the public enum (a breaking change of the public API, named in the release notes) and from Lean; `Exposure` is the one reason left *(2026-12-14, current-rule pointer: the reason is removed too; see the note above)*. The inert bookkeeping of detached evaluation is removed from both engines. No outcome changes. The retired laws are listed in the [formal correspondence ledger](../design/formal-correspondence-ledger.md#2026-12-13-the-bookkeeping-of-detached-evaluation).

> **Exposure is static, and an exported calculation inherits nothing from its reader — owner decision of 2026-12-12 (option B with B1 (ii) and B2), implemented and recorded 2026-12-13, Lean and C# together.** PROP-08, RES-08 and SEQ-02: exposure decides who may read a member and how long its value lives (PROP-08's title now ends "exposure decides accessibility and cache scope"). An exported calculation — a property-style read's calculation, a re-entrant calculation, a qualifying zero-supply invocation and the row of an exported runtime alias's binding cell — inherits no need cell, no value and no binding context from its reader. The watermark, the detached owners, the records of a retained cell's reads and the reuse judgment of retained cells (R-1) are deleted, which replaces EXPORTED-DETACHED, the returned-callables rule, Option K's run-time consequence, R-1 and the open C1-c2 questions. Member accessibility, never-passing reads, lexical-only captured reads and the inner-property lifetime rule are unchanged. In source programs only refusals change, to values: `exported-property-reads-through-callable-of-its-own-call` returns `1` (it was `UnknownName(y)`), `algorithm-route-value-use-reuses-the-binding` and `algorithm-route-dot-form-reuses-the-binding` answer, and so do two loop-step probes. `NamedAliasReuse` and `UnnamedAliasReuse` are no longer given and stay in the public enum until their removal *(2026-12-13, current-rule pointer: removed; see the note above)*. The laws of the deleted rules are retired in the [formal correspondence ledger](../design/formal-correspondence-ledger.md#2026-12-13-detached-evaluation-and-the-reuse-judgment-of-retained-cells), without a Lean-checked replacement. No law was added, retired or renumbered; PROP-08's title changed.

> **MOD-10, owner decision of 2026-12-12, option (b), implemented 2026-12-13 in C#.** For each listed form the front end reports a verdict before a loading clause is selected if it reads only written text no module of the clause can change. `H(0) = 42 ⏎ H(n) = { Tmp = load('lib') ⏎ Tmp + Missing } ⏎ H(0)` is refused at `Missing` without a fetch. With `open 'lib'` it still gives `42`. Fixed diagnostics follow the pass order of the clause without its load. MOD-10 lists the forms that wait for selection and why. RES-08, RUN-04, PAT-04, MOD-07 and MOD-11 follow it.

> **Frozen proof layers no longer constrain live rules — owner decision of 2026-12-11 (option (b)), implemented and recorded 2026-12-12, Lean only.** FWD-03 and RUN-07 (e) lose the clauses on Lean's explicit identities, and FORMAL-02 its sentence on the duplicate verdicts of Lean's lookups: Lean has no view tokens, no part for a property's own number and no duplicate verdict in a lookup, so its declaration rule reports the differing part in the order C# does and its admission is the one place that judges a duplicate. Those parts served only proofs about former rules, which are retired and listed in the [formal-correspondence ledger](../design/formal-correspondence-ledger.md#frozen-proof-layers). C# is unchanged, and no outcome of the maintained corpora changes. No law title, marker or registry status changed.

> **A branch-only read, and a read no module can change in a clause that loads one, are refused before the program runs — owner decisions of 2026-12-11 (questions 1 (a) and 2 (c)), implemented and recorded 2026-12-12; question 1 (a) in Lean and C# together, question 2 (c) in C# only.** RES-08's never-passing qualification now covers a written dot path whose statically known receiver is a clause family and whose step selects a member the family declares only inside its branches: `if(false, F.Box.K, 3)` over `F(0) = 0 ⏎ F(n) = { public Box = { public K = n ⏎ 0 } ⏎ Box.K }` was `3` and is refused at `F.Box` with the evaluator's own `LocalOnlyProperty` message. MOD-10's before-selection bullet is restated: a clause that loads a module reports, before it is selected and without fetching anything, the reads of its written text that can never pass and that no module can change — the head found by the owner walk without consulting any `open`, no step through an opened name or a load value, and no module able to change a declaration the read selects or what it requires: a declaration written outside the clause, or one the clause writes that reads no name a module may supply, no inferred parameter a module may add or take away, and no load value (`H(0)` over `H(n) = { open '…' ⏎ G.F(n) }` was `42` and is refused at `G.F(n)`). Every other verdict of the clause after parsing, a read of a member a module may change included, waits for selection, as the deferred-region decision of 2026-12-10 had it for all of them; RUN-04's deferred-unit qualification and one clause each of PAR-06 and PAT-04 follow. No law title, marker or registry status changed.

> **`Algorithm` is an ordinary member name, and one timing rule covers every loop step — owner decision of 2026-12-10 (Option C2-1), implemented and recorded 2026-12-11, Lean and C# together.** `t.Algorithm` selects a declared member exactly as `t.N` does, whatever the receiver, and only its structural miss takes the call reference's callee where another name takes the extension. A callable alias row is classified by what it denotes, never by its spelling (`R = y` / `A = R.Algorithm` is `A = y.Algorithm`; `A = R.Inc` is `A = y.Inc` and infers no parameter `Inc`). A selection is decided when a supply depends on it (a dotted loop step `t.N(args)` at the setup, an `Algorithm` or grouped step at the first iteration) and a member's access is checked when the edge is used, so every loop step's member is checked at its first iteration and never with zero iterations. CR-9 and CR-13 restate their loop qualifications as the one rule; CR-14, CR-15, CR-16, DOT-03 and DOT-09 gain a qualification; CR-17, FWD-02, FWD-04, LOOP-05 and LOOP-08 are restated. It supersedes the spelling-specific parts of the owner decisions of 2026-12-09 (Options 2 and 1). On 2026-12-11 the owner accepted the outcome changes the delivery reported, each of which now equals its directly spelled form, including that a member name over a receiver known only at run time is never an inferred parameter, and accepted that a chain of `.Algorithm` links over a receiver without that member nests one evaluation per link: C# gives it host stack in proportion to its length and stops with `EvaluationStackExhausted` beyond its thread's stack (C# only; no law changed). No law title, marker or registry status changed.

> **Two changed elaborations of one declaration hold one identity exactly when they are one written declaration — owner decision of 2026-12-11 on shared elaboration identities, implemented and recorded 2026-12-11, C# only.** A front-end pass gives a changed elaboration the identity of whichever earlier changed elaboration of its declaration it agrees with, and a new one only when it agrees with none, eagerly and for a deferred materialization alike (formerly an eager pass compared with its first changed elaboration only and could keep two agreeing ones apart). It finds the agreeing one through an index by fingerprint, read from exactly what the comparison compares. No value, diagnostic or count of the maintained corpora changes; source programs and loaded modules receive an elaboration identity only in the body of a deferred branch (the next note). No law title, marker or registry status changed.

> **A body that joins a program after admission holds the one declaration rule where it joins — owner decision of 2026-12-09 on deferred materializations (option 1), with option B-2, implemented and recorded 2026-12-11, and owner decision of 2026-12-11 on provisional views (option (b)), implemented and recorded 2026-12-12, C# only.** A deferred branch's provisional view (the content of its placeholder) and its materialization identify their elaborations as the program's passes do, sharing the identity of any earlier elaboration of the declaration they agree with, whichever branch a run selects first, so the materialization is the tree eager elaboration produces, with the same elaborations sharing an identity (every pass shares the identity of whichever earlier changed elaboration agrees; the note above); every run compares the body where it joins, at its selection and before evaluating any row of it, with the admitted program and the bodies it joined before, the body as the host wrote it with the program's other written forms, and a host's copy of a block of the branch with the form the copy's own identity names, and refuses a difference with admission's message; no written body of an unselected branch is read, and a refusal leaves the region's materialization to later runs (FWD-03, MOD-10). Source programs and loaded modules are unaffected; host-built trees that share a deferred body elaborated differently hold elaboration identities (values unchanged), and a joining host copy that changed a written declaration is refused at its selection, while an unchanged copy of a block that a placeholder's provisional view changed runs as the elaboration it is. No law title, marker or registry status changed.

> **The scope a written block is pre-wired under is part of what its holder writes — owner decision of 2026-12-11, implemented and recorded 2026-12-11, Lean and C# together.** A block a declaration writes is compared by its declaration and by the scope a host pre-wired it under (one `ScopeCtx` object or none), so a copy that wires such a block under another host level is refused before any row; only an occurrence's own parent and its arguments stay wiring. Lean's key component reads a level's declaration whenever its own lists declare something, marked with a view or not (the view marks were removed on 2026-12-12). Source programs and loaded modules are unaffected. No law title, marker or registry status changed.

> **One declaration identity is one written declaration — owner decision of 2026-12-10 (option B-2), implemented and recorded 2026-12-10, Lean and C# together.** FWD-03's host qualifications become one and RUN-07 (e)'s admission bullets for the alias, declaration identity and declaration structure rules become one: every occurrence of one declaration identity in a submitted program is the same written declaration, compared whole wherever it is declared (an alias's target, kind, own opens and own declarations; another declaration's kind, parameters and output rows or branches, own opens and own declarations; numbers by stored representation), and a difference is `IllegalInEval` before any row. Only the parent and the arguments differ between occurrences; a declaration has no views, so a list built again with the same contents is the same declaration for admission, providers and caches. It supersedes the per-field identity decisions of 2026-12-04 (option B), 2026-12-07 (option 2 and option D), 2026-12-08 (option 2 and option 4) and the second half of 2026-12-09 (option A). Source programs and loaded modules are unaffected; host-built copies that changed their own opens or declarations, or sat in another declaring scope, are refused now, and equal rebuilt lists are one declaration. No law title, marker or registry status changed.

> **A read that can never pass is refused before the program runs — owner decision of 2026-12-09 (Option B), implemented and recorded 2026-12-10, Lean and C# together.** RES-08 restates its qualification "a check that can never pass" and adds one: a written dot path whose receiver is statically known (a declaration reached directly, through transparent references or through the member an `open` provides) and whose selected member requires a parameter or clause binder of an owner that can never be active where the path is written is reported before the program runs, with `LocalOnlyProperty` at the path, wherever it is written — an untaken branch, an unused property, an alias row (whatever reads the reference, an `open` inside the owner included: owner decision of 2026-12-10), a loop step or an `.Algorithm` member step included. `if(1 == 0, G.F(1), 7)` and `F.H(1)` over the check-site example were values and are now refused before they run. Run-time receivers, host-built trees, detached exported evaluations and retained alias cells stay the evaluator's refusals, and a deferred module region's body is judged when it materializes (owner decision of 2026-12-10); no classification changes. No law title, marker or registry status changed. *(2026-12-13: detached exported evaluations and retained alias cells no longer refuse anything; see the note of 2026-12-13 above.)*

> **A level declares a name once, and admission checks it — owner decision of 2026-12-10 (option A-1), implemented and recorded 2026-12-10, Lean and C# together.** PROP-01's three host qualifications become one and RUN-07 (e) gains an admission bullet: a submitted program in which any level — an algorithm's declarations or a host-supplied parent scope's, read or not — declares a name more than once is refused with `DuplicateProperty` for the first repeated name before any row runs, whatever the visibility of the declarations, after the declaration rules and before the gate's walk; a body produced later is checked when it is produced. It supersedes the per-route duplicate decisions of 2026-12-05 (parent search), 2026-12-07 (dot edge) and 2026-12-09 (`open` target steps, and the opened-provider refusal that was never implemented): no lookup judges a duplicate or chooses a first declaration. Source programs are unaffected; host-built trees whose duplicate no lookup met, or a nearer declaration shadowed, are refused now. No law title, marker or registry status changed.

> **A loop step's `.Algorithm` route and member check wait for its first iteration — owner decisions of 2026-12-09 (Options 2 and 1), implemented and recorded 2026-12-09, Lean and C# together.** CR-9 and CR-13 gain a loop qualification: a loop setup whose step is an `.Algorithm` invocation (`G.Algorithm(1)`, `(R.Algorithm)(1)`), whatever its receiver, prepares the written supply and establishes the step's callee link without deciding the route, so the receiver runs and the member is selected and its access checked at the first iteration's projection, after `repeat`'s count, and never with zero iterations, as through the alias `A = R.Algorithm`. All six spellings of such a step over `G(x) = { public Algorithm = x; 0 }` give `1` with zero iterations and are refused at the first iteration with one; the dotted spellings were refused at the setup before. The setup keeps the checks of the step's shape that read no member and run nothing (an intrinsic-shaped step's refusal), a recorded route, and the route of every other dotted member step `t.N(args)`, which decides its bundle. No law title, marker or registry status changed.

> **Numbers in alias targets — owner decision of 2026-12-08 (option 2), implemented and recorded 2026-12-08.** FWD-03 gains a third host qualification: the written-target comparison of the alias declaration rule, and of an alias's own opens, compares a number by its stored `Decimal128` representation, all 128 bits, instead of by value. `1` and `1.0`, `1000` and `1e3`, `0` and `-0`, and NaNs that differ in sign or payload are different targets, so a host copy that changes only a number's representation is `IllegalInEval` before evaluation; identical representations, identical NaNs included, are one target. Numeric equality (`1 == 1.0`) is unchanged. Lean's `Int` literal has one representation per value, so these cases are C#-only; the Lean encoder prints a number in these positions only in the representation its digits parse to, and both engines agree on HP-36u/v. No law title changed, and no law was added, retired or renumbered.

> **Alias declaration fields — owner decision of 2026-12-07 (option 2), implemented and recorded 2026-12-07.** FWD-03 gains a second host qualification: two aliases of one declaration identity in one declaring level whose written targets agree must also agree on their kind, their own opens and their own declarations; a host-built tree in which they differ is `IllegalInEval` before evaluation, the written-target rule reports first, and the message tells the host to construct a new alias instead of copying one and changing that field. Lean and C# agree on HP-37a…q (a reference copied into a carrier, an open and a member changed, and their admitted controls). No law title changed, and no law was added, retired or renumbered.

> **R-1, the reason of a named alias's reuse refusal — owner decision of 2026-12-07 (option 2 of the task brief), implemented and recorded 2026-12-07, Lean and C# together.** PROP-08: a detached reader's refused reuse of the retained cell of an alias with a property of its own keeps the code `LocalOnlyProperty`, its position and the alias's actual name and declared exposure, and carries the public reason `NamedAliasReuse` (Lean `LocalOnlyReason.namedAliasReuse`); its message states the failed reuse. A direct access to a local-only member keeps the reason `Exposure`, the unnamed alias keeps `UnnamedAliasReuse`, and an error rebuilt from the earlier fields alone has the default reason. Outcomes, refusal timing and publications are unchanged. No law title changed, and no law was added, retired or renumbered. *(2026-12-13: no longer given — the reuse judgment is deleted, and `NamedAliasReuse` stays in the public enum until its removal; see the note of 2026-12-13 above.)* *(2026-12-13, current-rule pointer: removed from the public enum; see the note on the removal above.)* *(2026-12-14, current-rule pointer: the reason itself is removed, its default `Exposure` included; see the note of that date above.)*

> **CR-13 and CR-15, transport retention — owner decision of 2026-12-06 (Option A).** Implemented in `4fc09ff5` on 2026-12-06. The [CR-13](constitution.md#cr-13--the-callee-cell) and [CR-15](constitution.md#cr-15--the-link) records point to the decision. This note was added on 2026-12-09.

> **R-1, static exposure and returned callables — owner decision (Option K), recorded 2026-12-06; the existing semantics recorded.** RES-08 and PROP-08: a property's exposure is classified from the names, member paths and opens its declaration statically selects, including those declarations' enclosing-parameter requirements, and following a call result or a returned `.Algorithm` value adds no static requirement; an exported evaluation is refused where a read actually reaches an input of the particular enclosing invocation it detached, and another invocation of the same declaration is another identity. Structural access such as `F.P` stays available. Following a returned callable produces no declaration warning. Both engines agree on the portable case `exported-property-refused-through-callable-of-its-own-call` (`UnknownName(y)` before `P` publishes; its probes return `1`). No law title changed, and no law was added, retired or renumbered. *(2026-12-13: the static classification stands; following a returned value no longer refuses anything, and `exported-property-reads-through-callable-of-its-own-call` (formerly `exported-property-refused-through-callable-of-its-own-call`) returns `1`; see the note of 2026-12-13 above.)*

> **R-1, the reason of the unnamed alias's reuse refusal — owner decision of 2026-12-04 (option 2 of the task brief), implemented and recorded 2026-12-05, Lean and C# together.** PROP-08: a detached reader's refused reuse of the retained cell of an alias with no property of its own keeps the code `LocalOnlyProperty`, its position, its message and its placeholder fields, and carries the public reason `UnnamedAliasReuse` (Lean `LocalOnlyReason.unnamedAliasReuse`); only that refusal site gives it, and every other refusal, and every refusal written with the earlier fields alone, has the default reason. Both engines agree on the source witness S6 (HP-29a) and on a host-built conditional member with the same earlier fields (HP-29c). No law title changed, and no law was added, retired or renumbered. *(2026-12-13: no longer given — the reuse judgment is deleted, and `UnnamedAliasReuse` stays in the public enum until its removal; see the note of 2026-12-13 above.)* *(2026-12-13, current-rule pointer: removed from the public enum; see the note on the removal above.)* *(2026-12-14, current-rule pointer: the reason itself is removed, its default `Exposure` included; see the note of that date above.)*

> **R-1, the held member call — owner decision of 2026-12-05 (Option A), implemented and recorded 2026-12-05.** PROP-08: every actual execution of a held member call `t.N(args)` — its value and each `Invoke()` — selects `t.N` again under the access state of that execution, so a selection made while the enclosing call was attached grants no lasting right to run. C# now agrees with Lean on the host-parent witnesses HP-25a…h and on the replay witness W, which both engines refuse. No law title changed, and no law was added, retired or renumbered. *(2026-12-13: no reader is detached, so no execution of a held call is refused under one; see the note of 2026-12-13 above.)*

> **Alias declaration identities — owner decision of 2026-12-04 (option B), implemented and recorded 2026-12-05.** FWD-03 gains one host qualification: a host-built tree in which one declaring level holds two aliases of one declaration identity with different written targets is `IllegalInEval` before evaluation, and the message tells the host author to give the changed copy a fresh declaration identity. Lean and C# now agree on the source report's witnesses HP-34a…z (SYN_W refused, SYN_C1 returns `5`). No law title changed, and no law was added, retired or renumbered.

> **R-1, the `.Algorithm` route check — owner decision of 2026-12-04, implemented and recorded 2026-12-05.** PROP-08: deciding whether an argumentless `.Algorithm` edge denotes a declared member or the intrinsic performs the lookup, access check and route selection and records nothing on a retained cell; the member is recorded where evaluation consumes it. C# now agrees with Lean on the source witnesses HP-32a…i (AR-R1 returns `7, [6], 1, [6]` and publishes `P` once). No law title changed, and no law was added, retired or renumbered. *(2026-12-13: nothing judges the recorded member any more; see the note of 2026-12-13 above.)*

> **Plan-route failures — owner decision of 2026-12-04, implemented and recorded 2026-12-05.** [CR-2](constitution.md#cr-2--written-order-inert-capture): a plan's route is retained only once a classification succeeds; a failed classification is the failure of the operation that classified, with that attempt's full context, and a later route-dependent operation classifies again while the route is unset. C# now agrees with Lean on the frames reported by the re-entrant source witnesses. No law title changed, and no law was added, retired or renumbered.

> **Q-59 — owner decision of 2026-12-01, implemented and recorded 2026-12-01 (the exposure judgment).** For elaborated source, Lean independently specifies exactly which enclosing parameter or clause-binder bindings each declared member requires; an empty set makes the member exported, a nonempty set makes it local-only and names its owners; the optimized C# front end computes the same classification and bindings. Lean's `deriveExposure` is that specification, derived without reading the exposure metadata a tree carries; C# agreed on every compared program, so no behavior changed, and both evaluators keep enforcing the metadata they receive. RES-08 loses *(C#-only Open Q-59)* and PROP-08 *(Open Q-59)*; no law title changed, and no law was added, retired or renumbered.

> **Q-44 resolved by owner decision (recorded 2026-12-01).** [RES-01](constitution.md#res-01--the-owner-walk-the-nearest-owning-scope-that-declares-a-name-decides) gives the scoped rename law. FWD-02 records the forwarding consequences and retains its C#-only classification.

> **Q-41 resolved by owner decision on 2026-12-01.** [RUN-03](constitution.md#run-03--runtime-protection-is-host-policy-it-may-stop-a-run-never-redefine-it) records cancellation at engine entry and exit. RUN-01 covers strategy-neutral accounting on error paths and the host APIs for missing output. RUN-04 governs errors from source processing. Q-82 remains open under RUN-03.

> **Q-35 — owner decision of 2026-11-30, implemented and recorded 2026-12-01 (the authority of Lean's front-end helpers).** `selectOwnedDeclaration` is normative for a supplied owner chain and `Algorithm.elaborateClauseGroup` for a complete ordered group of clauses representable in both models; `shouldTreatAsImplicitParam` is a partial executable reference model of promotion, and the load prose stays descriptive (Q-63). Clause grouping is compared directly with the parser's own grouping call (formal correspondence ledger FD-11). The law headings follow `constitution.md`: no law title changed, no law was added, retired or renumbered, and no marker changed.

> **Q-40 — owner decision, implemented and recorded 2026-11-30 (C#-only host policy).** A successful structured evaluation stays successful when flattening its result would exceed the host's collection limit; only a request for the flat numeric projection (`RunResult.Success.TryGetHostAtoms`) can be refused on that bound, with `CollectionSizeLimitExceeded` at the first excess item, and the success stays usable. A host-operation return is admitted per value, every distinct nested list or sequence and every string, and adds no charge to the cumulative budgets; KatLang charges what it then constructs. The law headings follow `constitution.md`: no law title changed, and no law was added, retired or renumbered. RUN-03 loses *(Open Q-40)* and keeps *(Open Q-41)*; RUN-05 and RUN-06 keep *(C#-only)*.

> **Splice charging — owner decision of 2026-11-30 (option C′ of the splice-charge brief), implemented the same day in the C# module loader (C#-only host resource policy; no law title changed, no law added, retired or renumbered; no marker changes, MOD-09 keeps *(C#-only)*; no Q, PV or X status change):** the law headings and markers follow `constitution.md`. MOD-09's qualification "Every cache-hit splice is still charged" now states the charge: the source of the distinct modules the cached module resolved — itself and every module actually loaded while it was built, each canonical URL once, in UTF-16 code units — charged again at every further splice. A dependency reached along several import paths counts once per splice and no longer once per path; a module named only in an unselected deferred branch is not counted; distinct URLs count separately. The root and every module text accepted for parsing are charged as before.

> **Q-39 — owner decision of 2026-11-28, recorded and implemented 2026-11-30 (C#-only host resource policy).** Each executed round counts toward the work limit. Each loop that has started running and has yet to finish counts once toward the nesting limit, including while it waits for another calculation. A loop-step invocation charges one step and no dynamic depth. `EvaluationLimits.MaxLoopNesting` bounds the loops running at once (1,024 when unset, at most 4,096), and one loop more ends the run with the terminal resource failure `EvaluationLoopNestingExceeded`. The law headings follow `constitution.md`: no law title changed, and no law was added, retired or renumbered. LOOP-08 loses *(Open Q-39)*; RUN-03 loses it and keeps *(Open Q-40 Open Q-41)*.

> **Q-50 — owner decision, recorded 2026-11-30.** A sequence with one item is that item wherever a KatLang value is observed. A list retains its boundary at every length. A language guarantee: a property can return a number directly or several related values as a tuple, and a collecting parameter always receives a list, including for zero or one supplied item. The rule applies recursively through lists and sequences, empty sequences remain values, and a sequence with several items retains its own boundary. No behavior changed. Proved for the Lean evaluator over the public entry and every production operation (the formal-correspondence ledger, row E-25); tested, not proved, for C#. VAL-03 loses *(Open Q-50)*; no law title changed, and no law was added, retired or renumbered.

> **Q-62 — owner decision, recorded 2026-11-30; X-36 closed.** `load` is reserved for the module directive: a source declaration that introduces a binding named exactly `load` is the front-end error `ReservedLoadBinding` at the declared name, whether or not anything uses it. Every binding position is covered: an ordinary property or alias, an algorithm or clause name, a public, private or nested member, a parameter at any pattern depth, a collecting or `meta` parameter, and an assignment-deconstruction target. `Load` is an ordinary name, a bare `load` keeps `UnboundLoadReference`, and the directive call, a dot member and literal text are unchanged. A loaded module that declares the name is refused at the load site when its source is processed; a branch that is not selected fetches nothing. Source that declared `load` was accepted until this decision: rename the declaration and its uses. RES-06 loses its *(Open Q-62)* marker, and MOD-07 loses *(Open Q-62)* and keeps *(C#-only)*. No law title changed, and no law was added, retired or renumbered. Lean is unchanged: the rule belongs to source processing.

> **Exposure check sites — owner decision of 2026-11-29 (option C of the off-chain exposure brief), implemented the same day in the C# front end (no law title changed, no law added, retired or renumbered; no marker changes, RES-08 keeps *(C#-only Open Q-59)*; no Q, PV or X status change; uncommitted over `main` @ `55fcd177`):** the law headings and markers follow `constitution.md`. RES-08's qualification "a check that can never pass" now also says that a reader of such a member is charged nothing for the check, wherever the reader is written and by whichever route it reaches the member (`F.H(1)` is `1` for a reader `H` inside `F` of `Box.R`), and a new qualification says that a member's classification does not depend on which other declarations read it (an unrelated detached read no longer hides a requirement that can pass). Classification stays the C# front end's; Lean takes it as input.

> **Q-83 — owner decision, recorded 2026-11-29; existing behavior confirmed.** A qualifying explicit zero-supply call `B()` runs `B`'s body in a fresh invocation and, when it owns an empty entry and succeeds, establishes its output as `B`'s value. A local-only member evaluated inside the call belongs to that call, so a structural `B.V` in the declaring invocation keeps that invocation's own value: with `B = { V = k + tick() ⏎ V + 0 }` inside `F(k)`, the rows `B.V, B(), B, B.V` of `F(0)` give `S[1, 2, 2, 1]`. The question's second part, about calls through a runtime-target alias, is superseded by M4★ OD-E. PROP-06 loses its *(Open Q-83)* marker and keeps *(Open)*, the separate question about anonymous inline carriers. [C# regression tests](../../dotnet/tests/KatLang.Tests/ParameterlessOwnerEntryContextTests.cs) · [Lean regression guard](../../lean/CoreTests/PropertyCacheConsumers.lean)

> **R-1, the `open`-target rule — owner decision of 2026-11-29 (Option C), implemented the same day, Lean first (no law title changed, no law added, retired or renumbered; no marker changes, PROP-08 keeps *(Open Q-59)*; no Q, PV or X status change; uncommitted over `main` @ `c3359b09`):** the law headings and markers follow `constitution.md`. PROP-08's retained-cell bullet now also records, where a selection through the opens is used inside a retained cell's computation, every admitted local-only step of every target of every level the lookup consulted, before the provided member; its host contract no longer names an unrecorded `open`-target step. *(2026-12-13: the records this rule writes are no longer judged; see the note of 2026-12-13 above.)*

> **Q-60 — owner decision, recorded 2026-11-29.** `F(x) = load('…')` keeps the loaded module inside the definition: the written definition owns `x`, its single output row holds the module as one nested block, and the module keeps its own scope and members. Loading passes no implicit argument, establishes no parameter renaming and adds no members to `F`. The same ownership applies to the selected clause of a conditional algorithm, and the module-holder form `Catalog = load('…')` is unchanged. MOD-07 loses its *(Open Q-60)* marker and keeps *(C#-only)* and *(Open Q-62)*, the independent question about bindings named `load`. The editor now resolves a fallback through an explicitly empty-list definition even while its module is unavailable.

> **Q-42 — owner decision of 2026-11-28, implemented and recorded 2026-11-29.** A missing inferred input of the program root stops the run when evaluation reaches the first output row that requires it; earlier rows run in written order, with their failures and effects. Both error categories stay (`ArityMismatch` for a bare root row naming a parameterized callable, `UnresolvedImplicitParams` for a root formula over it). A root whose missing input no output row requires, and a host-built root, are still refused before any row. CALL-05, PAR-02, PAR-03 and RUN-07 lose their *(Open Q-42)* markers; PAR-03 keeps *(C#-only)*. No law title changed, and no law was added, retired or renumbered. Lean and C# changed together.

> **Q-58 and X-27 — owner decision of 2026-11-28.** `open` requires an empty effective parameter list on the final provider after signature completion. Written, inferred, lifted and collecting parameters count. An eligible provider with no members or only private members contributes zero names without a diagnostic. A lone `F([])` or `F(())` has one input that binds no name; Lean and C# admitted it until the repair of 2026-11-29, and it is now `IllegalInOpen` (MOD-04). No law title or marker changed for the repair. Q-42 remains open under CALL-05.

> **Q-84, assignment deconstruction of an argument view — 2026-11-28 (ONE owner decision, recorded from issue #207 and the brief of the task that implements it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-84 RESOLVED BY DECISION; uncommitted over `main` @ `ed225b1f`):** the law headings and markers follow `constitution.md`. CR-12 and VAR-05 lose their *(Open Q-84)* markers: assignment deconstruction unpacks an argument view into its effective argument positions, lazily, in Lean and C# together. Neither law gains a *C#-only* marker: the rule is modeled in Lean, and only the run-ownership checks and the reservation of the collected list are C#-only qualifications. SEQ-03, which carried the question in a note without a marker, has no marker to lose.

> **Q-46, the explicitly empty parameter list — 2026-11-28 (ONE owner decision of 2026-11-28, recorded and implemented by the task whose brief states it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-46 RESOLVED BY DECISION; uncommitted over `main` @ `4cb53c9b`):** the law headings and markers follow `constitution.md`. CALL-05, PAT-01 and SYN-09 lose their *(Open Q-46)* markers: a written parameter list is complete and may be empty, a single `F() = body` declares an ordinary algorithm with zero parameters, and a zero-arity clause family stays a host-built shape. CALL-05 keeps *(Open Q-58, Q-42)*, two independent questions. SYN-09 keeps *(C#-only)*: the head is a rule of the C# parser, and Lean has no parser. PAR-04, which states the closed list, already carried *(C#-only)* and no open marker.

> **Q-48, equal written output-row counts in a conditional algorithm — 2026-11-28 (ONE owner decision of 2026-11-28, recorded from the brief of the task that records it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-48 RESOLVED BY DECISION; uncommitted over `main` @ `ec7471a9`):** the law headings and markers follow `constitution.md`. PAT-03 loses its *(Open Q-48)* marker, because the owner keeps the rule that every clause of one conditional algorithm declares the same number of top-level output rows, counted as written. PAT-03 gains no *C#-only* marker: Lean's pre-evaluation validation and the C# front end both enforce the rule.

> **Q-49, the reachability warning after a catch-all — 2026-11-28 (ONE owner decision, recorded from the brief of the task that records and implements it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-49 RESOLVED BY DECISION; uncommitted over `main` @ `aac4b59d`):** the law headings and markers follow `constitution.md`. PAT-02 loses its *(Open Q-49)* marker: in a written clause family, each later, nonduplicate clause of the same arity after an unconditional catch-all gets one non-blocking `UnreachableClauseAfterCatchAll` warning, while every clause is kept and dispatch still selects the first match. PAT-02 gains no *C#-only* marker: the law is first-match dispatch, which Lean models, and the warning is one of the front end's static diagnostics, which are C#-only under FORMAL-02.

> **Q-47, collecting bindings inside clause-family patterns — 2026-11-28 (ONE owner decision, made on 2026-11-27 and recorded and implemented by the task whose brief states it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-47 RESOLVED BY DECISION; uncommitted over `main` @ `4fab2a56`):** the law headings and markers follow `constitution.md`. PAT-04 and VAR-02 lose their *(Open Q-47)* markers: a clause family has one fixed call arity, and within any argument a list or sequence pattern may contain collecting bindings under the ordinary structural-pattern rules, while a collector directly among a family's call arguments stays `InvalidCollectingBinding`. Lean and C# changed together, so neither law gains a *C#-only* marker.

> **Q-57, the position of `xor` on the precedence ladder — 2026-11-28 (ONE owner decision, made on 2026-11-27 and recorded from the brief of the task that records it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-57 RESOLVED BY DECISION; uncommitted over `main` @ `a11ad7fa`):** the law headings and markers follow `constitution.md`. OP-01 loses its *(Open Q-57)* marker, because the owner confirmed the order `or` < `xor` < `and` and adopted its rationale: each side of an exclusive choice can express a conjunction, and the whole choice can serve as one alternative in a larger disjunction. OP-01 keeps *(C#-only)*: the ladder is a rule of the C# parser, and Lean has no parser.

> **Q-51, a written spread right-hand side of assignment deconstruction — 2026-11-28 (ONE owner decision, recorded from the brief of the task that records it; no law title changed, no law added, retired or renumbered; ONE registry status change, Q-51 RESOLVED BY DECISION; uncommitted over `main` @ `1708b36f`):** the law headings and markers follow `constitution.md`. VAR-05 loses its *(Open Q-51)* marker, because the owner decided that a written spread right-hand side is captured by ordinary capture before deconstruction opens it one level, and keeps *(Open Q-84)*, the independent question about argument views.

> **Demand-driven evaluation: short-circuit `and`/`or` (#202), lazy `reduce` accumulators (#203), lazy collections and pipelines (#204) — 2026-11-26 (reconciliation with language changes already landed on `main`; owner decisions recorded from the record, none made here; five law titles changed, no law added, retired or renumbered; no Q, PV or X status change; uncommitted over `main` @ `c9116ed6`):** the law headings and markers follow `constitution.md`. BOOL-04 is restated for short-circuit `and` and `or` (issue #202) and loses its *(Open Q-57)* marker, because Q-57 now asks only about the `xor` tier, which OP-01 keeps; SEQ-02 and COLL-04 name the positions a list evaluates on demand (issue #204). OP-03 names its arithmetic scope, and VAR-03 distinguishes selective reads from whole reads of a collector.

> **Constitution catch-up — 2026-11-15 (reconciliation with language changes already landed on `main` since 2026-11-10; owner decisions recorded from the record, none made here; ONE new law, SUP-08; VAL-12 retired; no Q, PV or X status change; over `main` @ `9ec6bf3b`):** The law headings and markers follow `constitution.md`. VAL-02, OP-14, SYN-02 and SYN-15 are restated for the one raw single-quoted string spelling (STR-03, 2026-11-11: string interpolation and double-quoted strings were removed; a `"` is `UnsupportedDoubleQuotedString`), VAL-12 is retired, and SUP-08 *(C#-only)* is the new law for declaration-level output spreading (`A(x, y)* = …`; the static form of November 2026, with the owner decisions D1 and D2 of 2026-11-14). RUN-06 keeps its heading; its body now states `MinDecimalPlaces` and `MaxDecimalPlaces` (owner decision 2026-11-12). LOOP-05 now scopes its marker to *(C#-only: non-integral count rejection)*: the repeat driver is Lean-modeled, and the draft's dated note cites the production arm and driver theorems (E-15 task, `20742ba8`). Source tasks and evidence: the draft's note of the same date and `../constitution-catch-up-20261115/`.

> **Constitution marker check — 2026-11-10 (record correction; no rule text change; no owner decision; no Q, PV or X status change; over `main` @ `c48eb6f9`):** VAR-03, DOT-09 and MOD-03 no longer carry *(Open)*, in step with `constitution.md`: audit findings C-1 (DOT-09) and C-2 (MOD-03) were fixed in `a4181877`, and A-2 (VAR-03) was already recorded as resolved (`8a989f33` / `a6350e23`).

> **Q-66 dot funnel — 2026-11-08 (formal-evidence strengthening; DOT-03's *Open* marker removed because the Q-66 dot-funnel item that qualified it is proved; no rule text change; no owner decision; no Q, PV or X status change; uncommitted over `main` @ `b3cf5771`):** DOT-03 no longer carries *(Open Q-66)*; the draft states what Lean proves and under which premises (`lean/KatLangArityLaws/DotFunnel.lean`, `dot_funnel`), in step with `constitution.md`. Q-66 itself stays OPEN for its other items (`open-questions.md`). Evidence: `artifacts/validation/dot-funnel/`.

Derived from the headings of `constitution.md`, which is the one maintained edition. The former rules-only edition is retired: the constitution itself now leads with its rules. The pre-cleanup copy is `../constitution-cleanup-20261106/backup/constitution-summary.md`.


## VAL — Value model: kinds, canonical forms, value boundaries and counts

- **VAL-01** Every value is exactly one of six kinds, and kinds never convert
- **VAL-02** Strings are opaque scalar values with exact equality, produced only by literals, `.string` and the host
- **VAL-03** Sequences are canonical: there is no one-item sequence
- **VAL-04** `()` is a real value, never an absence and never an identity
- **VAL-05** An output-less algorithm is a container, not a value: "no output" is never the empty value
- **VAL-06** Every value boundary delivers exactly one value
- **VAL-07** Output rows are an item supply, not a value boundary
- **VAL-08** Element count, supplied items and emitted count are distinct measures
- **VAL-09** Values carry no provenance
- **VAL-10** A failure is not a value: a demanded failure ends the run, and nothing in the language can observe or recover from it
- **VAL-11** A numeric datum carries value and representation: equality ignores representation, observers may not *(C#-only)*
- **VAL-12** (retired: string interpolation was removed, STR-03)

## SEQ — Sequences, lists, and selection

- **SEQ-01** A list is a second collection kind whose own boundary is never normalized
- **SEQ-02** A list literal builds exactly one list from its written slots; each ordinary slot is a position evaluated at most once, when it is first read
- **SEQ-03** Collections are opened only by explicit openers, one boundary at a time: the kind-blind openers open both kinds alike, and a structural pattern opens only its own kind
- **SEQ-04** Selection chooses stored values and never opens them
- **SEQ-05** Selection positions are the target's zero-based one-level positions, and a missing position is an error

## SUP — Item supply: slots, spread, and capture

- **SUP-01** A supply is built slot by slot: each non-spread slot supplies exactly one item, each spread slot supplies its spread items
- **SUP-02** Spread opens exactly one boundary of its operand's value; any other value supplies itself
- **SUP-03** Spread-produced items are established items: no receiver ever reopens them
- **SUP-04** Stacked spread is composition through capture, never recursive flattening: `E**` means `(E*)*`
- **SUP-05** A spread is a slot-level construct, not a value: legal only as a whole slot, as a spread operand, or as the fluent receiver *(C#-only)*
- **SUP-06** Capture turns a supply into one canonical value: `()` for no items, the item itself for one, one sequence for several
- **SUP-07** A capture is a value, never an algorithm identity: no callable, no structural members, no open target
- **SUP-08** A declaration's output-spreading marker changes no algorithm: every eligible call that resolves statically to a marked declaration is elaborated as its written-`*` counterpart *(C#-only)*

## CALL — Calls, argument binding, and parameters

- **CALL-01** A call selects one callee identity first and binds against that callee's signature only
- **CALL-02** A user call forms one argument supply before any binding decision: each non-spread slot supplies a suspended computation of the caller, evaluated only if its value is demanded
- **CALL-03** A builtin callee forms its supply like every call; the builtin decides which non-spread slots it demands, and in what order
- **CALL-04** Arity counts supplied items, and a fixed parameter binds its item unchanged in every call form
- **CALL-05** A zero-argument value demand is accepted exactly when an ordinary zero-argument call can bind the callable
- **CALL-06** A written argument slot is evaluated at most once, on its first value demand, and that outcome is final for the call; a slot whose value is never demanded is never evaluated
- **PAR-01** A parameter binds on the value channel, the algorithm channel, or both, and owns its name on every channel
- **PAR-02** (retired: merged into RES-07)
- **PAR-03** A free name that nothing binds becomes an inferred parameter of the outermost inferring level whose own rows use it *(C#-only)*
- **PAR-04** An explicit parameter list is closed for its own level: nothing is inferred there, and forwarding never adds a parameter to it *(C#-only)*
- **PAR-05** An inferred signature lists the level's own names by first semantic occurrence, followed by the names it forwards *(C#-only)*
- **PAR-06** Grace `~` moves the OWN inferred parameters of the owner whose rows contain it; saturation is never an error *(C#-only)*
- **PAR-07** In a formula, a value-role reference to a callable that requires supplied arguments becomes a call that forwards the parameter bindings its site already sees; automatic forwarding never changes what an existing name refers to *(C#-only)*
- **PAR-08** Inferred signatures are selected jointly before any rewrite: a recursive inference that settles completes, and only a group with no unique grounded settled answer is refused *(C#-only)*

## NEED — Call by need: supplied computations, demand and transport

- **NEED-01** Supply computations in the caller environment
- **NEED-02** One immutable completed VALUE outcome
- **NEED-03** Executed demands determine effects
- **NEED-04** Ordered pattern inspection and shared clause supply *(Open)*
- **NEED-05** Whole-source validation, then runtime demand phases
- **NEED-06** CALLABLE projection and fresh invocation
- **NEED-07** Lazy supply, eager collection VALUE
- **NEED-08** Forwarding transfers supplies
- **NEED-09** Single flight, cycles, cancellation and resources
- **NEED-10** Retained ownership and separate property cache

## REF — Call references: `meta`, `Invoke`, `Arguments`, `Algorithm`

- **CR-1** META is a binder capability
- **CR-2** Written-order, inert capture
- **CR-3** Identity
- **CR-4** The reference value
- **CR-5** `R.Invoke()`
- **CR-6** Run scope
- **CR-7** Plan retention is decided once and is unobservable *(C#-only)*
- **CR-8** The view
- **CR-9** The view's supply
- **CR-10** Count and selection
- **CR-11** The cell-preserving spread
- **CR-12** Boundaries
- **CR-13** The callee cell
- **CR-14** The `.Algorithm` intrinsic
- **CR-15** The link
- **CR-16** What obtaining and using `R.Algorithm` does (qualified inertia)
- **CR-17** A builtin may declare META parameters

## VAR — Collecting bindings, deconstruction, and forwarding

- **VAR-01** A collecting binding collects exactly its allocated items as one exact list
- **VAR-02** One collector per pattern level; fixed positions bind from both ends first and the collector takes the exact middle
- **VAR-03** A collecting binding preserves its cells for re-spread, selective reads demand only the needed cells, and a whole read demands every cell
- **VAR-04** No binder carries supply provenance: binding sees only the supplied items
- **VAR-05** Assignment deconstruction is the explicit unpacking receiver
- **VAR-06** Deconstruction declares properties of the enclosing algorithm; its right-hand side is one row of that body, successfully evaluated at most once *(Open Q-70)*
- **FWD-01** Forwarding collected arguments re-spreads the collector's own cells: spread(collect(S)) = S
- **FWD-02** Bare forwarding reuses existing compatible bindings by name, and a written call means what it writes; every synthesized call forwards bindings unchanged and rebuilds each structural pattern as its own kind *(C#-only)*
- **FWD-03** Whole-algorithm transport: an open body whose one row is a bare algorithm reference is a transparent reference when unbraced and a structural forwarding carrier when braced, and neither owns a zero-argument entry
- **FWD-04** A runtime-target alias takes its callable from one binding cell per declaring activation: an identity of any arity is invoked freshly, absence leaves a value view, and a failure stays a failure

## DOT — Dot syntax: member access, the `.string` intrinsic, and extension calls

- **DOT-01** A declared structural member wins; the extension call happens only on a structural miss
- **DOT-02** Structural-first holds at every level of a chain, and navigation evaluates nothing
- **DOT-03** Extension fallback passes the receiver as the ordinary leading argument: `R.F(args)` ≡ `F(R, args)`
- **DOT-04** The fallback callee is resolved by ordinary callable resolution; a missing member on a known receiver falls back like any other
- **DOT-05** In parameter inference a dot edge contributes receiver, then member (only if the fallback may be selected), then arguments; a closed list checks a certain fallback name *(C#-only)*
- **DOT-06** Grace on a dot edge (`a~.t`, `a.~t`) only reorders inferred parameters; it never changes dispatch *(C#-only)*
- **DOT-07** A fluent receiver `R*.F(args)` is exactly the lexical call `F(R*, args)`; a grouped spread `(R*).F` is a capture receiver; a redundant group is erased
- **DOT-08** `.string` is a dot-only, zero-parameter intrinsic, selected on a structural miss
- **DOT-09** A dot expression carries one callable identity in every position: a structural path is its member, everything else is a value

## RES — Name resolution and ownership

- **RES-01** The owner walk: the nearest owning scope that declares a name decides
- **RES-02** `open` is consulted only after the whole owner walk; an opened name never overrides anything owned
- **RES-03** At the deciding open level one provider selects; two or more providers are an error, never a fall-through
- **RES-04** A name becomes an implicit parameter only when nothing declares it and no open provides it
- **RES-05** A property may not share a name with a parameter of its own or of any enclosing owner
- **RES-06** Builtins are ordinary, shadowable prelude bindings: the resolved identity decides, never the spelling or the argument count
- **RES-07** A name inside a declaration denotes what its declaration site sees (lexical scoping), never what the caller or opener sees
- **RES-08** Visibility selects; accessibility is checked on the selected member afterwards (K1-08)
- **RES-09** One resolution for every layer, position and execution path
- **RES-10** Declaration order within a scope is not observable

## MOD — The `open` declaration, `load`, and modules

- **MOD-01** An algorithm has at most one `open` declaration, written before its properties and output rows, with one comma-separated target list *(C#-only)*
- **MOD-02** An open target names an algorithm, never a value: a name, an argumentless dotted path, a brace block, or a module
- **MOD-03** Open targets resolve statically: the head through the owner walk and the direct chain, dotted steps through public members, and every written target must resolve
- **MOD-04** An open provider must need no call, and opening it neither activates nor evaluates it
- **MOD-05** `open` provides exactly the provider's own public members, and only to the opening body and its nested scopes
- **MOD-06** Opened members keep their definition site; inline open targets and every loaded module are rooted at the prelude
- **MOD-07** `load('url')` is a static source directive that splices a separately parsed module as the one prelude-rooted declaration of its canonical URL, and module elaboration transforms nothing else; `open 'url'` is `open load('url')` *(C#-only)*
- **MOD-08** A module has hygiene of its own: its free names resolve against the module itself and the prelude, never at the load site
- **MOD-09** One module per canonical URL per compiled program: every load and every open of it is the same declaration *(C#-only)*
- **MOD-10** A clause branch that owns a load materializes its modules only when selected, and then means exactly what eager elaboration would have produced *(C#-only)*
- **MOD-11** A module that is not loaded never becomes a value, and a program with a missing module is never evaluated *(C#-only)*

## PROP — Properties: declarations, demand, and one value per binding per owning invocation

- **PROP-01** Each name is bound once per algorithm; a property is never redefined or reassigned
- **PROP-02** A declaration evaluates nothing: a property body runs only when demanded
- **PROP-03** (retired: merged into RES-10)
- **PROP-04** A zero-parameter property is evaluated at most once for each resolved binding in its owning invocation: once per actual call of the owner around it, once per run where no call owns it
- **PROP-05** How a property's value is consumed never causes its body to run again
- **PROP-06** Only property-style reads reuse the entry: an explicit call invokes afresh and never reads or replaces it, a zero-supply call may only establish an empty one, and freshness is local *(Open)*
- **PROP-07** Cache identity is the resolved binding, never the spelling or the access path
- **PROP-08** Storage follows the declaring binding and its owning invocation: every actual call of an owner has fresh inner bindings, reads in one call share them, and an exported binding no call owns is one value per run; exposure decides accessibility and cache scope
- **PROP-09** A binding's entry is created only by its outermost evaluation, and only if it succeeds; the entry is final for the run

## BOOLCMP — Booleans, truth, comparison chains, and builtin `if`

- **BOOL-01** `true`/`false` are a scalar kind of their own, written only as reserved literals, with no Boolean-specific structural rules
- **BOOL-02** Only a Boolean has a truth value *(Open Q-54)*
- **BOOL-03** A Boolean is never a number: no numeric projection, no implicit conversion
- **BOOL-04** `and` and `or` evaluate their right operand only when their Boolean left operand does not decide; `xor` evaluates both operands, left to right, before validating either; `not` takes one Boolean
- **BOOL-05** Builtin `if` demands its Boolean condition first, then exactly the selected branch; the unselected branch is never demanded
- **CMP-01** The six comparison operators form one chain of adjacent links; a chain is one Boolean, `true` iff every link holds; parentheses end a chain
- **CMP-02** A chain evaluates every operand exactly once, left to right and incrementally; a `false` link never stops it; the first error does
- **CMP-03** `==` and `!=` are total, kind-exact structural equality over every value
- **CMP-04** Ordering (`<`, `>`, `<=`, `>=`) is defined only between numeric scalars
- **CMP-05** On the Decimal128 runtime tier, numeric equality is value equality — representation is not part of it — while ordering is IEEE *(C#-only)*

## OP — Operators and numerics

- **OP-01** Operators group by one fixed precedence ladder; `^` is right-associative and binds tighter than prefix minus *(C#-only)*
- **OP-02** Prefix `not` sits between the logical operators and the comparisons, and is never silently regrouped *(C#-only)*
- **OP-03** Arithmetic operators evaluate operands in source order before checking their kinds
- **OP-04** Arithmetic operators and Math functions take numeric scalars only: no vectorization, no identity element, no concatenation, no coercion
- **OP-05** A number is a 34-digit decimal floating-point value, and every arithmetic result is rounded once *(C#-only)*
- **OP-06** Division, `div` and `mod` by an evaluated zero-valued divisor is an error, never an IEEE infinity or NaN
- **OP-07** A violation of a numeric domain yields an IEEE value, not an error; IEEE special values are ordinary numbers *(C#-only)*
- **OP-08** `div` truncates the exact quotient toward zero, and `mod` is the matching remainder
- **OP-09** `^`, `pow` and `Math.Pow` are one operation; a zero base with any negative exponent is an error
- **OP-10** Numeric literals round to Decimal128. Overflow and rounding a written nonzero to zero are source errors *(C#-only)*
- **OP-11** Every spelling of a Math member is the same function; the spellings are nevertheless distinct bindings *(C#-only)*
- **OP-12** `avg` is the correctly rounded exact mean, independent of element order *(C#-only)*
- **OP-13** `min`/`max` are IEEE minimum/maximum: they return an input element, propagate NaN, and order the two zeros by sign *(C#-only)*
- **OP-14** `.string` renders a number as its canonical positional text; quantum, sign and specials are part of that string value *(C#-only)*

## ALGHO — Algorithms and the higher-order channel

- **ALG-01** A brace block is a scope-owning algorithm in every expression position
- **ALG-02** Algorithms are not values: only naming forms reach the algorithm channel, and no value is ever callable
- **ALG-03** (retired: merged into SUP-07)
- **ALG-04** (retired: merged into SYN-06) *(C#-only)*
- **ALG-05** Trailing-brace call: `F{…}` is exactly `F({…})` *(C#-only)*
- **ALG-06** (retired: merged into DOT-09)
- **ALG-07** Callable identity is the written declaration plus its captured activation
- **ALG-08** (retired: merged into RES-07)
- **ALG-09** (retired: merged into VAL-05)
- **ALG-10** Consumer-directed observation: a name resolves to one binding, and its consumer decides what to observe
- **HO-01** A callable passed by name is the same callable at the receiver
- **HO-02** The callback law: each element is one ordinary argument, and each callback call is the ordinary call
- **HO-03** A callback returns its ordinary call result: `map` stores it as one element, `reduce` passes it as the next accumulator; `filter` needs a Boolean
- **HO-04** Forwarding preserves the algorithm channel: invoking slots call the named callable, value slots read its value
- **HO-05** Recursion is by name, and every call is a fresh activation whose parameters shadow inherited bindings

## COLL — Collection builtins: one collection argument, one-level view, exact-list results

- **COLL-01** Each builtin has exactly one signature and one behavior contract; none is overloaded by the kind of its input
- **COLL-02** A collection builtin binds exactly one `collection` argument plus fixed controls; argument boundaries are never altered before binding
- **COLL-03** The bound collection is read through ONE post-binding level; `count` counts exactly those items
- **COLL-04** Collection-producing builtins return one exact list. Each consumer determines which positions it needs
- **COLL-05** Numeric collection builtins accept only single numbers; the empty-collection policy is fixed per builtin
- **COLL-06** Aggregates and sorts are defined over the viewed numbers: `order` is a stable ascending sort in which equal numbers tie, and `orderDesc` is its exact reverse *(Open Q-28)*
- **COLL-07** `distinct` and `contains` use the one structural equality of `==`, at the top level of the view
- **COLL-08** `take`/`skip` split the view at a whole-number count and saturate at both ends
- **COLL-09** `range(start, stop)` is the inclusive run of integers in either direction, as one exact list
- **COLL-10** `atoms` is the only recursive flattener and always returns one exact list of numbers

## PAT — Clause families and parameter patterns

- **PAT-01** A same-name clause group is classified as a whole: one literal-free binder/group clause is an ordinary algorithm, anything else is a clause family
- **PAT-02** A family call selects the first matching clause in written order; no match is NoMatchingBranch
- **PAT-03** A family has one outer call interface: every clause takes the same number of argument slots and writes the same number of output rows
- **PAT-04** A clause head is the complete input specification of its branch
- **PAT-05** A literal pattern matches only an equal value of its own kind
- **PAT-06** Structural pattern delimiters select the value kind they destructure: a parenthesized pattern matches sequence values only, a bracketed pattern list values only, and a one-item sequence pattern is invalid
- **PAT-07** A clause family demands only what its patterns inspect, and its binders keep both channels of their cells
- **PAT-08** An ordinary structural parameter pattern consumes one argument and opens that argument's value exactly one level, through its own kind
- **PAT-09** A repeated name is a compatibility constraint over independently supplied arguments, never a merge or a rebinding *(Open)*
- **PAT-10** A pattern list is inspected in written order after its cardinality check, and the first failure or conflict that inspection meets is reported
- **PAT-11** A clause family is an ordinary callable: it can be passed, called back and dot-called, its call result is one value, and a zero-argument value demand of it is NoMatchingBranch

## LOOP — `repeat` and `while`: stepping an explicit multi-slot state

- **LOOP-01** The initial state is one state slot per supplied argument of the captured step call
- **LOOP-02** Each iteration invokes the step on the current state as the ordinary call
- **LOOP-03** The step's emitted row supply becomes the next state; patterns bind, they never produce
- **LOOP-04** (retired: merged into LOOP-03) *(C#-only)*
- **LOOP-05** `repeat` invokes the step exactly `count` times, and `count` is a non-negative whole number *(C#-only: non-integral count rejection)*
- **LOOP-06** `while` reads its continuation flag first: the last effective output item is a Boolean flag, and `false` returns the state that entered the round
- **LOOP-07** The loop result is ONE value: the canonical capture of the final state's slots, one item at every receiver
- **LOOP-08** A loop step is an ordinary callable invoked over the current state supply

## SYN — Syntax and layout: vocabulary, rows, delimiters, separators, lines, and markers

- **SYN-01** Exactly ten words are reserved; every other identifier-shaped word is an ordinary name, and names are exact *(C#-only)*
- **SYN-02** Literal forms: unsigned decimal numbers, raw single-quoted strings, and the two Boolean keywords *(C#-only)*
- **SYN-03** `#` comments are invisible to the grammar, and a physical line ends only at a line feed *(C#-only)*
- **SYN-04** An algorithm body is a set of declarations plus an ordered list of output rows; there is no output keyword
- **SYN-05** Only a brace block (and the root) creates a scope; parentheses group and capture, brackets build lists, and indentation means nothing
- **SYN-06** Parentheses group syntax: a one-slot, non-spread group IS its content, so `E ≡ (E) ≡ ((E))` everywhere *(C#-only)*
- **SYN-07** On one physical line only a comma separates slots; a newline separates slots only where a list is open across lines; `;` is not KatLang syntax *(C#-only)*
- **SYN-08** Grammar role has priority across physical newlines *(C#-only)*
- **SYN-09** A call is written only as a same-line `(` or `{` after a callable name or argumentless dot edge; juxtaposition never calls and never multiplies *(C#-only)*
- **SYN-10** Declarations are line-anchored: each begins a line, its head never spans lines, and a head is never an operand *(C#-only)*
- **SYN-11** Star roles are syntactic; a line-final star is classified by attachment *(C#-only)*
- **SYN-12** Markers and special prefix roles require attachment; binary operators retain ordinary spacing *(C#-only)*
- **SYN-13** The grammar never consults meaning: no parse depends on arity, values, types, name resolution, or callee spelling, except MOD-07's `load(...)` open-target form check *(C#-only)*
- **SYN-14** Recovery is not grammar: recovery trees, stand-ins, delimiter repairs and clause-head confinement give malformed text no meaning *(C#-only)*
- **SYN-15** A string has one spelling, raw single-quoted text; a double quote is the targeted front-end error `UnsupportedDoubleQuotedString` *(C#-only)*

## RUN — Runtime transparency, evaluation outcome, host policy, and seeded randomness

- **RUN-01** The meaning of a program is independent of the execution route *(C#-only)*
- **RUN-02** The run is the unit of evaluation state
- **RUN-03** Runtime protection is host policy: it may stop a run, never redefine it *(Open Q-82)*
- **RUN-04** A source with any front-end error is never evaluated, and recovery gives malformed text no meaning *(C#-only)*
- **RUN-05** Host operations are ordinary prelude members; each executed call invokes the host exactly once *(C#-only)*
- **RUN-06** Presentation is not meaning: display settings change only rendered text *(C#-only)*
- **RUN-07** A run yields its output or exactly one error: errors are not values, cannot be caught, and end the run; the outcome is the first RAISED failure in the evaluation order the rules fix
- **RUN-08** Evaluation is strict except at a closed set of demand points, and "exactly once" has enumerated exceptions
- **RUN-09** `tick()` counts actual executions: one counter per run, advanced only when the primitive executes
- **RAND-01** One run-scoped random stream, consumed exactly where evaluation executes a random call *(C#-only)*
- **RAND-02** A seed is host configuration: it reproduces the stream, never memoizes, and has no source syntax *(C#-only)*
- **RAND-03** `random`/`randomInt` draw uniformly from a half-open interval, and validation precedes every draw *(C#-only)*

## FORMAL — Lean/C# correspondence: authority, model coverage, and what is proved

- **FORMAL-01** `lean/KatLang.lean` is the normative semantics of every construct it models
- **FORMAL-02** Lean models the elaborated core; surface syntax and front-end elaboration are C#-only, and both sides run the same elaborated program
- **FORMAL-03** Everything outside the Lean model is C#-only by design and must extend the modeled core conservatively *(C#-only)*
- **FORMAL-04** Numerics are two-tier: Lean's `Int` laws bind C# on the common exact integer subdomain, and Decimal128-only behavior has no Lean witness
- **FORMAL-05** Counted evaluation is the one meaning of an expression; plain evaluation is its value projection
- **FORMAL-06** Lean/C# agreement is defined on the neutral observation: structure, emitted count, and innermost error kind
- **FORMAL-07** Proofs cover total helpers and operation-level laws of the fuel-indexed evaluator core; whole-program evaluation is checked executably on bounded corpora
- **FORMAL-08** The constitution is stated over the source-reachable elaborated core; host-built shapes outside it are not constitutional
