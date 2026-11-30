# Asynchronous Evaluation Surface (Phase 2, August 2026)

Status: implemented at v0.8.169 (same related development set as the Phase 1 evaluation
cancellation work — deliberately no version bump). C#-only host-execution surface; no
Lean change (Lean models no host asynchrony).

Phase 3 (public asynchronous host operations, same set and version) is documented in
[the Phase 3 section below](#phase-3-public-asynchronous-host-operations-august-2026),
and Phase 4 (async-only source loading) in
[the Phase 4 section below](#phase-4-async-only-source-loading-august-2026).

## What was added

- Public async entry points mirroring the synchronous surface exactly:
  `Evaluator.RunAsync(expr)` / `(expr, limits)` / `(expr, limits, token)` →
  `Task<EvalResult<Result>>`, the same triple for `RunFlatAsync`, and
  `KatLangEngine.RunAsync(source, options?)` → `Task<RunResult>` with `Run`'s exact
  result/error projection (shared projection helpers, not a re-implementation).
  Parsing and front-end elaboration remain synchronous. (At Phase 2, module loading
  was synchronous too; since Phase 4 module acquisition is async-only and `RunAsync`
  awaits it — see the Phase 4 section.)
- Internal async entry points (`RunCountedAsync`, `RunCountedWithTopLevelPropertyAsync`,
  `RunCountedObservedAsync`) and the async TWIN FAMILY in `Evaluator.Async.cs` —
  `async ValueTask` mirrors of the counted evaluation family (~70 members), each marked
  `// MIRROR OF <sync name>`. (Since v0.8.190 the ENTRY funnels themselves are no
  longer hand-mirrored: run preparation — entry guards, fresh budget, structural
  preflight, pre-evaluation validation, root-context construction — is one shared
  synchronous sequence, `PrepareAdmittedRun`, reached through the per-family wrappers
  `PrepareSynchronousRun` / `PrepareAsyncTwinRun`, and the run-cache/host-operation
  pairing rule has one owner, `Evaluator.CreateRunScopedZeroArgPropertyResultCache`.
  The MIRROR discipline applies to the evaluating twin dispatch, which remains
  twin-specific; `RunEntryPreparationTests` pins the shared-preparation parity.)
- The async host-operation seam: `IAsyncZeroArgPropertyResultCache` (internal), with the
  run-scoped reference implementation `RunScopedAsyncZeroArgPropertyResultCache`, plus
  `GetOrBindAsync` on the internal deconstruction-binding cache.

## Architecture: the sync-delegating async twin spine

One decision per run, at the async entry point:

1. **Fast path** — the run has no component that can complete asynchronously: the
   zero-argument property cache does not implement the async seam and (since Phase 3)
   no asynchronous host operation is configured. This is every configuration without
   asynchronous host operations. The async entry executes the ORDINARY synchronous
   pipeline inline on the calling thread and returns a completed task. Results,
   diagnostics, budget verdicts, counters, optimizer eligibility, and stack behavior
   are those of the synchronous entry point by identity. No `Task.Run`, no
   `Task.Yield`, no thread placement — host scheduling remains the host's
   responsibility.
2. **Twin path** — a run component is async-capable. Evaluation runs through the twin
   family; the internal seam is awaited at every zero-argument property access and
   (since Phase 3) an asynchronous host operation is awaited at its wrapper-body site,
   so a `ValueTask` that has not completed suspends the whole evaluation spine and
   resumes it when the host operation finishes. This is the structural capability the
   surface exists for — adding an operation class means adding an await site in the
   already-async twin, nothing more, and Phase 3's public host operations are exactly
   that extension.

> **Update 2026-10-13 (X-40).** Since B2c (`8910bb61`, 2026-09-06, branch-lazy module
> loading) a third run component takes the twin path: a tree carrying a deferred module
> region, recognized from the tree itself (`DeferredModuleRegion.RequiresAsyncEvaluation`),
> whose selected branch's materialization can await the module downloader. The fast path
> above therefore also requires a tree without deferred regions, the twin path also
> suspends on that download, and the synchronous `Evaluator` entries reject such a tree
> before evaluating it. See Phase 4 § Entry-point routing and `evaluator-and-hosting.md`
> § Async evaluation and host operations.

### Why not the alternatives

- **Single async core shared by sync and async APIs**: rejected — per-node async
  state-machine overhead and changed frame sizes on the synchronous path would break
  both the performance contract and the calibrated stack-depth guarantees
  (`EvaluationLimits.MaxSupportedDepth`/`MaxSupportedAstDepth` are calibrated against
  the synchronous frames). Phase 2 left the synchronous evaluator byte-unchanged
  (apart from the `class` → `partial class` split); Phase 3 later added synchronous
  host dispatch to that semantic oracle without making its execution path async.
- **Suspend-by-unwinding + replay (React-Suspense style)**: rejected as semantically
  unsound — replay re-executes host-visible work (host cache seam invocations, the
  nondeterministic `Math.Random`), and memoizing async results by encounter order or by
  argument value is either misaligned under nondeterminism or wrong for effectful
  future operations.
- **Dedicated-thread blocking**: rejected — that is host-side thread offloading, which
  the surface explicitly must not be.
- C# has no zero-cost abstraction over "asyncness" of a method body (the red/blue
  function problem), so genuine suspension at arbitrary evaluation depth requires an
  async-colored recursion spine; the twin family is that spine, scoped to the exact
  recursion SCC through `Eval`/`EvalCounted` (~87 methods in the synchronous family;
  the twins mirror the counted side plus the root projections).

### Twin discipline (normative)

- A twin may call: other `*Async` twins; shared helpers verified not to evaluate
  expressions; and the synchronous evaluator's UNCHARGED leaf core (`EvalLeafUncharged`)
  only for proven-leaf dispatch kinds — never the plain `Eval` head, which charges the
  node's bulk-work checkpoint that the twin's counted head has already charged (that
  double charge made `repeat({x + 1}, 40960, 0)` need 41030 steps on the twin against
  41020 synchronously; `AsyncTwinDifferentialTests` pins the large-loop equality).
  The sync-delegable leaves are ENUMERATED EXPLICITLY in `EvalCountedAsync` — `Num`,
  `StringLiteral`, and `Grace` (the illegal-in-eval catch-all: a structured error, no
  child evaluation) — and the dispatch is a COMPILER-EXHAUSTIVE switch expression over
  the closed `Expr` hierarchy with no catch-all arm, mirrored case for case in the
  synchronous `EvalCounted` (September 2026; `CS8509` is a build error), so a newly added
  recursive `Expr` variant fails the build until it is given a twin case and can never
  silently fall through to synchronous child evaluation (it would have passed outcome
  differentials while bypassing the twin family). `AsyncExpressionDispatchTests` pins
  per variant that the twin path produces the synchronous outcome, pins that the
  declared leaves delegate exactly and touch neither cache seam, and proves per
  recursive variant (every meaningful child position, `SequenceConstruct` from a
  host-built tree) that an async-sensitive property access in a child routes through
  the ASYNC seam with genuine suspension and zero synchronous-seam accesses; its
  child-position table is ratcheted against the one test-side variant enumeration
  (`ExprVariantCatalog`). Adding an `Expr` variant therefore means satisfying the
  compiler in BOTH counted dispatches and giving that table a row.
- The twins are COUNTED-family mirrors. Where the synchronous family used a
  plain-evaluation wrapper, the twin awaits the counted core and projects its value —
  every such synchronous wrapper is exactly that projection, and the plain/counted
  value equivalence is a Lean-modelled invariant pinned by the explorer corpus.
- The twin root context pins the GENERIC loop and sequence strategies (loop
  optimization and pipeline fusion off). Limits never select the synchronous
  strategy or the async route. Limit verdicts are
  strategy-independent by the budget architecture, so this is an internal execution
  choice, not an observable one; a fail-loud guard
  (`ThrowIfAsyncStrategyPinningViolated`) turns a pinning violation into an
  `InvalidOperationException` instead of silent divergence. The optimized executors can
  be taught to cooperate with the twin family later (split "planned portion" from
  "fallback continuation") without an architectural change.
- Budget protocol, chokepoints, and cancellation are the SHARED code — `try/finally`
  around `TryEnterInvocation`/`TryEnterArgumentEvaluation` is mirrored verbatim, so
  Phase 1's conservation and cancellation-before-mutation contracts carry over
  unchanged. Cancellation surfaces as `OperationCanceledException` (supplied token)
  through the returned task, never an `EvalError`, never a retained binding.

### Twin-only structural-nesting stack backstop

Discovered by the probe suite: nested algorithm/capture bodies recurse through the twin
family without passing any invocation chokepoint (structural nesting charges no dynamic
depth), and the twins' async state-machine frames are larger than the calibrated
synchronous frames — a 120-level host-built nested-body chain overflowed the process on
a 1 MiB thread where the synchronous evaluator completes. Fix: the two row-loop funnels
every nested written structure passes through (`EvalOutputRowsPreparedCoreAsync`,
`EvalExplicitSequenceValueRowSlotsAsync`) carry a twin-only
`RuntimeHelpers.TryEnsureSufficientExecutionStack` probe returning the structured
`EvalError.EvaluationStackExhausted`. Like the invocation-chokepoint probe, it can only
stop a run EARLIER than a physical overflow, never change a completing run, and it
moves no budget counter. The synchronous path deliberately keeps its calibrated
no-per-node-probe policy — unchanged.

> **Update 2026-09-04 (audit finding K2-R1).** The same two funnels on the SYNCHRONOUS
> family (`EvalOutputRowsPreparedCore`, `EvalExplicitSequenceValueRowSlots`) now carry the
> identical probe: static nesting multiplied by dynamic recursion descended uncharged
> between two chokepoint probes and overflowed the process on a 1 MiB thread (the 90-byte
> `F(n) = {×30 F(n - 1) }×30` program) where this twin-only backstop already returned the
> structured error. The per-node policy is still unchanged — the probe is per row loop —
> and the twin may still stop earlier than the synchronous family on the same program. See
> `StructuralNestingStackBackstopProcessTests`; the depth note is in the git history of `SEMANTIC-ALIGNMENT.md`.

### Measured synchronous-completion stack capacity (1 MiB thread, `--async-stack-capacity`)

Largest recursion request completing without the structured stack backstop
(`>=ceiling` = the deterministic MaxDepth request cap of 127 was reached):

| shape                | sync Debug | twin Debug | sync Release | twin Release |
|----------------------|------------|------------|--------------|--------------|
| plain-clause         | 91         | 51         | >=ceiling    | 63–64        |
| through-if           | 35         | 19         | 52           | 25           |
| dotted               | 33         | 18         | 51           | 24           |
| collection-callback  | 21         | 11         | 31           | 15           |
| nested-bodies (AST)  | 149        | 86         | 149          | 114          |

In this measurement, the twin's per-level stack cost was roughly 1.8–2× the
synchronous cost for call-shaped recursion; this is not a fixed ratio or a host
contract. Beyond the boundary both paths stay structured
(`evaluationDepthExceeded` / `evaluationStackExhausted`). A genuine suspension unwinds
the evaluator frames that led to the await, but it does **not** promise a fresh
thread-pool stack: continuation thread and stack placement belong to the awaited host
operation and the runtime. The twin-only stack checks therefore remain part of the
post-resumption safety envelope. The synchronous guarantees and ceilings are untouched;
the twin path's reduced synchronous-completion capacity is documented and structured.
(At Phase 2 no public configuration reached the twin path; since Phase 3, a public
configuration containing an asynchronous host operation does, and these capacities and
structured outcomes apply to it unchanged.)

> **Update 2026-10-13 (X-40).** Since B2c a program carrying a deferred module region
> reaches the twin path too, so these capacities and structured outcomes apply to it as
> well.

The capacity sweep is a diagnostic characterization, not a semantic threshold. Near a
boundary, JIT/runtime stack-check placement can move the largest successful request by
one level (the Release plain-clause twin was observed at both 63 and 64); every request
beyond the available headroom still returns a structured resource error.

> **Update 2026-09-13 (pre-release audit finding F8).** The lower synchronous-completion
> capacity of the twin path reflects its larger frames during synchronous completion.
> Async state-machine storage and JIT frame layout contribute to that cost; neither
> the frame size nor a sync/async capacity ratio is a language guarantee. The shared
> budget counts the same dynamic depth on both paths, while the independent CLR
> `TryEnsureSufficientExecutionStack` backstop may trip earlier on the twin path.
> Runtime behavior and stack protection are UNCHANGED, and the
> limitation is now stated on the public surface: `EvaluationLimits.MaxDepth`, the
> host-operation `Evaluator.RunAsync` overload, and `KatLangEngine.RunAsync` document
> that a run taking the twin path may report `EvaluationStackExhausted` at a shallower
> recursion depth than the synchronous evaluator, that the exact depth is implementation-
> and platform-dependent, and that both outcomes are structured resource-limit errors.
> `AsyncStackDepthTests.PublicAsyncHostOperationSurface_DeepRecursion_FailsStructurallyNeverCrashes`
> pins that contract through the public overload without pinning any depth number.
>
> *Update, October 2026 (Q-09):* the public documents now state BOTH directions — a twin that
> genuinely suspends before descending resumes on a fresh stack and can go deeper — and that
> host-stack headroom is host policy that never depends on which limits are configured (Q-09a).
> The parenthetical above about configured budgets forcing the generic mode is historical: since
> Q-09b no limit selects a strategy, and every strategy charges every budget identically
> (`docs/design/language-rules/evaluator-and-hosting.md` § Limits observe a run; host-stack
> headroom is not semantic).
>
> *Update, 2026-11-14 (stack hop):* the reduced synchronous-completion capacity above no longer
> stops twin recursion. Where a twin is about to enter an invocation or argument-evaluation
> level, a row-loop funnel, or a need cell's asynchronous computation with the host stack below
> the runtime's reserve, it awaits `StackHop` and continues on a fresh thread-pool stack, so
> invocation recursion is bounded by the deterministic `MaxDepth` (on a 1 MiB thread, `F(120)`
> of `F(n) = if(n == 0, 0, F(n - 1) + 1)` completes and `F(200)` reports
> `EvaluationDepthExceeded`); such a run completes asynchronously. Synchronous helpers keep
> their backstops. The table above records the twin's capacity WITHOUT a hop, which is what the
> hop now extends; the renamed
> `AsyncStackDepthTests.PublicAsyncHostOperationSurface_DeepRecursion_ReachesTheDeterministicDepthVerdict`
> pins the public overload (`evaluator-and-hosting.md` § Limits observe a run).

## Divergence pinning

`dotnet/tests/KatLang.Tests/AsyncEvaluation/`:

- `AsyncTwinDifferentialTests` — the language-spec and semantic-explorer corpora
  through the twin path with OUTCOME equality against the sync default strategies and
  OUTCOME + OPERATIONAL-COUNTER equality (steps, peak depth, materialized items/string
  units) against the sync generic strategies, plus a full language-spec pass with
  GENUINE suspension (thread-hopping host yield) at every property access requiring
  identical outcomes and counters. The twin path must never touch the synchronous seam
  member (asserted).
- `AsyncEvaluationApiTests` — public fast-path identity (results, errors, limit
  verdicts, counters, engine projection and load-failure evaluation gating,
  synchronous completion of the returned task).
- `AsyncSuspensionTests` — construct-family suspension coverage, deterministic
  held-run incompleteness + correct resumption, cache-miss callback exactly-once/no-
  replay assertions, awaited host-exception identity + depth conservation, async
  deconstruction shared-bind reuse, concurrent sync/async lanes over one shared parsed
  root, resource-limit parity (originally retained-resource-limit parity; since Q-02,
  September 2026, a limit in an unused argument is terminal on both families).
- `AsyncCancellationTests` — the Phase 1 matrix on the async surface: already-cancelled
  evaluation and source-processing tokens (canceled task, token identity, nothing
  evaluated), mid-run via the async seam, completion-edge, cancellation while genuinely
  suspended, never-a-retained-error, uncancelled-token inertness, depth-conservation
  after unwind.
- `PreCancelledEntryTraversalTests` — SEC-F5: every public cancellation-capable
  `RunAsync`/`RunFlatAsync` overload observes an already-cancelled token right after
  argument validation, before the cache-pairing factory and route selection scan the
  host-built tree (an instrumented member collection records zero reads); null
  arguments keep precedence; uncancelled routing is unchanged. The internal twin
  funnels keep their cache-pairing guard ahead of the token (`RunEntryPreparationTests`).
- `AsyncRouteDecisionTests` — SEC-F5 follow-up (November 2026): on an uncancelled run with
  no asynchronous component, every public `RunAsync`/`RunFlatAsync` family and the internal
  funnels (the engine's factory-then-`RunCountedWithTopLevelPropertyAsync` sequence
  included, with and without a caller-decided fact) read an instrumented host-built graph
  exactly as often as their synchronous counterparts — one route walk per run; an
  asynchronous operation configuration decides no tree fact; a deferred-region root keeps
  the twin path, the synchronous rejection message and the internal cache-pairing message;
  `KatLangEngine.RunAsync`/`Run` cancel a pre-cancelled evaluation token with that token
  and invoke no host operation, and a front-end failure still wins over it.
- `AsyncStackDepthTests` — structured-outcome pins on 1 MiB / 384 KiB threads (the
  384 KiB flat-spine pin holds for the twin machine: it stays iterative, one async
  driver frame).

## Performance

`AsyncEvaluationBenchmarks` (BenchmarkDotNet, `dotnet/benchmarks/KatLang.Benchmarks`) compares
four modes per scenario: SyncOptimized (production baseline), SyncGeneric (the strategy
mode the twins mirror — fair twin baseline), AsyncFastPath (public `RunAsync`, default
cache), AsyncTwinPath (async-capable cache, no actual suspension).

Measured (Release, .NET 10; headline pairs re-run on an idle machine — the
allocation columns are exact):

- **Synchronous APIs**: unchanged by construction — the synchronous evaluator differs
  by one `partial` keyword; no code it executes was touched.
- **AsyncFastPath vs SyncOptimized** (idle-machine run): time identical within noise
  (ScalarHelperSumCalls 25.58 µs vs 25.84 µs; RepeatManyIterations 2,448 µs vs
  2,476 µs — the fast path keeps the OPTIMIZED loop executor, because it IS the
  synchronous pipeline); allocations +0.05 KB per run, exactly the completed `Task`
  plus async-method plumbing (41.46 KB vs 41.41 KB).
- **AsyncTwinPath vs SyncGeneric** (idle-machine run): allocations essentially
  IDENTICAL or lower (RepeatManyIterations 82,663 KB vs 82,666 KB;
  ScalarHelperSumCalls 37.56 KB vs 41.41 KB) — synchronously-completing
  `async ValueTask` twins keep their state machines on the stack and never box. CPU:
  +30% on the call/property-shaped scenario (33.58 µs vs 25.92 µs) and +17% on
  generic-loop-iteration-heavy work (33.0 ms vs 28.2 ms). A contended earlier full
  sweep additionally put the most callback-dense fused-pipeline-replacement shape
  (SequenceFilterCountEvenRange) at roughly 2–3× with high variance. This cost is
  pay-per-use: it exists only on runs that explicitly request async capability
  (since Phase 3, exactly the runs configured with asynchronous host operations), and
  a genuinely asynchronous workload's IO dwarfs it; sequencing-overhead reduction
  (e.g. per-subtree async-free fast paths inside the twins) is an available
  refinement, not an architectural change.

> **Update 2026-10-13 (X-40).** Since B2c the twin path is also taken, without an explicit
> request, by every run whose tree carries a deferred module region — even when no
> deferred branch is ever selected — so for such programs the cost above is no longer
> pay-per-use.

# Phase 3: Public asynchronous host operations (August 2026)

Status: implemented at v0.8.169 (same related development set — deliberately no
version bump). C#-only host-execution surface; no Lean change and NO KatLang language
change: async remains a hosting capability, never an `await` language feature.

## What was added

- `HostOperation` — one named host-provided operation, created with
  `HostOperation.Create(name, implementation, params parameterNames)` (synchronous,
  `Func<IReadOnlyList<Result>, CancellationToken, Result>`) or
  `HostOperation.CreateAsync(...)` (asynchronous,
  `Func<IReadOnlyList<Result>, CancellationToken, ValueTask<Result>>`). Names and
  parameter names must be valid KatLang identifiers (language keywords are not
  identifiers); reserved prelude names (builtins, `Math`, `load`) are rejected at
  construction.
- `HostOperations` — a validated immutable set (`HostOperations.Create(...)`,
  duplicate names rejected), safe to share across concurrent and sequential runs like
  `EvaluationLimits`. It precomputes and caches the extended runtime and semantic
  preludes, so runs sharing one instance share declaration identities.
- `RunOptions.HostOperations` — the engine-level opt-in
  (`KatLangEngine.Run`/`RunAsync`/`EvaluateToAtoms(Async)`/`EvaluateToString(Async)`,
  `Parser.Parse(source, options)`).
- `Evaluator.Run(Expr, HostOperations, EvaluationLimits?, CancellationToken)` and
  `Evaluator.RunAsync(Expr, HostOperations, EvaluationLimits?, CancellationToken)` —
  parsed-tree reuse: parse once with the names in scope, evaluate many times under any
  host configuration with matching names. Both overloads take every parameter
  explicitly, so existing call sites (including literal-null arguments) bind unchanged.
- Engine async conveniences `EvaluateToAtomsAsync` / `EvaluateToStringAsync` — thin
  mirrors of their synchronous counterparts over `RunAsync`.

## How a program reaches a host operation

The mechanism generalizes the EXISTING host-extension model — the built-in `Math`
module — rather than inventing a parallel subsystem:

- Each operation becomes one ambient PRELUDE property whose value is a parentless
  `Algorithm.User` with the operation's declared parameters and a single output row
  `Expr.NativeCall("host:" + name, parameterNames)`. `':'` cannot appear in a KatLang
  identifier, so host dispatch names can never collide with built-in native names
  (a host operation named `Abs` coexists with `Math.Abs`).
- Programs simply write `Data` or `Fetch(id)`. Resolution is the ordinary prelude
  fallback; program-defined properties shadow operations by ownership-first lookup;
  calls bind positionally under the ordinary arity rules; zero-parameter operations
  participate in the per-run zero-argument property cache with the Lean-modeled
  `A` vs `A()` distinction (property-style access reuses within the run context,
  explicit call `Data()` bypasses that property's cache entry).
- The front end resolves the names too: `FrontEndPipeline.Process(source, options)` /
  `Parser.Parse(source, options)` hand the configuration to
  `ParameterDetector.DetectPrevalidated`, which uses the configuration's extended
  SIGNATURE-ONLY semantic prelude — so a referenced operation name never becomes an
  implicit parameter. This is the same name-level agreement between the runtime and
  semantic preludes that `Math` relies on; the evaluator resolves against the
  configuration's extended RUNTIME prelude selected in `CreateRootCtx`.
- Dispatch happens where a Math native dispatches: the shared `EvalNativeCall`
  consults the run's registry first (synchronous operations), and the async twin's
  `EvalCountedAsync` carries ONE guarded `Expr.NativeCall` case that awaits an
  ASYNCHRONOUS operation's `ValueTask` — exactly the "adding an operation class means
  adding an await site in the already-async twin" extension Phase 2 was built for.
  (September 2026: every OTHER native now takes the twin's ordinary `Expr.NativeCall`
  case, `EvalNativeCallAsync`, because a wrapper's declared-argument read can demand
  an algorithm-channel binding's value and so re-enter an algorithm body; the member
  computation itself stays the shared pure `ApplyMathNative`.)
  The configuration itself rides the run-scoped `EvaluationBudget`
  (immutable configuration on the run-identity object), so the prelude choice and the
  dispatch registry can never disagree within a run and the hot by-value `EvalCtx`
  struct did not grow.

## Contracts

- **Invocation**: the delegate receives one evaluated `Result` per declared parameter,
  in declaration order (empty list for zero-parameter operations), plus the run's
  evaluation cancellation token. It must return a non-null `Result` (public
  constructors: `Result.Atom`, `Result.Str`, `Result.SequenceValue`,
  `Result.ListValue`); a null return is a fail-loud `InvalidOperationException` (host
  contract violation). One KatLang-level evaluation = exactly one invocation.
- **Canonical return values**: a SUCCESSFUL host return is normalized into KatLang's
  canonical `Result` representation (the existing `Result.Normalize` — sharing-
  preserving, identity on already-canonical values; lists and strings keep their exact
  opacity) at the host boundary, BEFORE the value is stored in the zero-argument
  property cache or consumed by evaluation. Host code can therefore hand back shapes
  ordinary KatLang construction would have canonicalized (`SequenceValue([Atom(1)])`,
  nested redundant empty sequences) without diverging from equal program-produced
  values at representation-sensitive rules (structural equality, visible-empty
  counting). One shared helper (`Evaluator.NormalizeHostOperationValue`) serves the
  synchronous dispatch and the async twin's await site, so sync/async cannot drift;
  failures (host exceptions, faulted awaitables, cancellation, diagnostics) are never
  routed through normalization. Since SEC-01-FU (October 2026) the same walk also ADMITS
  the value against the per-collection and per-string limits, charging nested structure
  work and observing cancellation (`Result.AdmitHostOperationValue`; see
  `language-rules/evaluator-and-hosting.md` § Budgets and cancellation, HOST-VALUE ADMISSION).
- **Suspension (exactly-once)**: an incomplete awaitable from an asynchronous
  operation suspends the whole evaluation spine — no thread is blocked, `RunAsync`
  does not imply background-thread execution, and thread placement of the resumption
  belongs to the host awaitable and the runtime — and resumes it at the same point
  when the operation completes. Nothing is replayed: suspension/resumption is the C#
  state machine of the twin spine, and the no-replay property is pinned with
  deterministically gated operations (nested depth, cache-hit/miss, per-element
  callback work).
- **Cancellation**: Phase 1 semantics unchanged. The operation receives the exact
  evaluation token (identity-comparable); a token cancelled while the run is
  suspended is observed as soon as evaluation resumes (a dedicated observation after
  the await, ahead of the next chokepoint), surfacing as
  `OperationCanceledException` carrying the supplied token through the returned task
  — never an `EvalError`, never a retained binding. A host that itself throws
  cancellation with the supplied token produces the same outcome. Budget conservation
  on unwind is the shared `try/finally` protocol.
- **Host exceptions**: evaluator/language failures remain KatLang errors (arity
  mismatches on host-operation calls are ordinary diagnostics); exceptions thrown by
  host delegates, and faulted awaitables, propagate to the host UNCHANGED, by
  identity — the same contract as the internal cache seam. A host wanting a
  KatLang-visible failure returns a value encoding it.
- **Synchronous compatibility**: synchronous operations work on every entry point and
  never wrap values in fake completed tasks. `KatLangEngine.RunAsync` with only
  synchronous operations keeps the synchronous FAST PATH (completes synchronously,
  optimizers eligible as usual). Synchronous entry points reject a configuration
  containing an asynchronous operation with `InvalidOperationException` BEFORE any
  parsing or evaluation.

> **Update 2026-10-13 (X-40).** A program carrying a deferred module region leaves the
> synchronous fast path even with only synchronous operations configured: since B2c it
> takes the twin path. `KatLangEngine.Run` rejects the downloader configuration that
> produces such a tree before parsing, and the synchronous `Evaluator` entries reject the
> tree itself before evaluating it.

## Routing (enforced, not documented)

`RequiresAsyncEvaluationPath` now names exactly two async-capable run components: an
async-capable zero-argument property cache (the internal Phase 2 seam) and a
configured asynchronous host operation. Enforcement:

- Public async entry points construct an async-capable run cache whenever the
  configuration contains an asynchronous operation (the twin path awaits the property
  seam, so the two capabilities travel together).
- Internal async entries fail loud (`InvalidOperationException`) if asynchronous
  operations are configured with a sync-only cache.
- Synchronous entries (`Evaluator.Run*`, `KatLangEngine.Run`,
  `EvaluateToAtoms`/`EvaluateToString`, and the internal sync family) throw before
  evaluating anything when the configuration contains an asynchronous operation.
- An asynchronous operation reaching the synchronous `EvalNativeCall` anyway is a
  fail-loud ownership violation (mirroring `ThrowIfAsyncStrategyPinningViolated`).
- A `HostOperations` set is immutable, so no asynchronous operation can APPEAR after
  routing committed to the synchronous pipeline.

> **Update 2026-10-13 (X-40).** Since B2c `RequiresAsyncEvaluationPath` names three
> components: a tree carrying a deferred module region is the third. It is paired with the
> async-capable run cache like an asynchronous operation
> (`CreateRunScopedZeroArgPropertyResultCache`), an internal async entry given a sync-only
> cache fails loud for it (`ThrowIfAsyncHostOperationsWithoutAsyncCapableCache`), and the
> synchronous `Evaluator` entries reject it
> (`ThrowIfDeferredModuleRegionsOnSynchronousEntry`).

> **Update 2026-11-09 (SEC-F5 follow-up, F0474–F0479).** The tree component is decided
> AT MOST ONCE per async entry call. The public `Evaluator.RunAsync` overloads (and so
> `RunFlatAsync`), `KatLangEngine.RunAsync` and `RunCountedObservedAsync` (when it builds the
> cache) call `Evaluator.DecideTreeRequiresAsyncEvaluation` once — skipping the walk
> entirely, `null`, when an asynchronous operation is configured — and hand the answer to
> the cache-pairing factory, to `RequiresAsyncEvaluationPath` and, on the fast path, to the
> synchronous preparation, whose `ThrowIfDeferredModuleRegionsOnSynchronousEntry` reuses it.
> An internal funnel given no fact lets the route rule decide it, still once, and reuses it
> the same way. The fact lives only in the call's synchronous prefix (nothing awaits and no
> host code runs before every consumer has read it); it is never stored on the tree, a
> cache, the options or a static, so routing is still answered by the tree. Routes, guard
> order, results, diagnostics and counters are unchanged; a run with no deferred region and
> no asynchronous operation now walks for routing once instead of three times (the
> factory, the route rule and the synchronous guard), the same single walk the synchronous
> entry's own guard makes. `KatLangEngine.RunAsync` (and, mirrored, `KatLangEngine.Run`)
> observes the evaluation token right after a successful front end, before that walk and
> before the run cache is built; a front-end failure still wins over a cancelled token.
> The structural preflight still makes its own walk (folding the route into it would move
> the pinned guard orders and the cache pairing). Pinned by `AsyncRouteDecisionTests`.

> **Update 2026-11-16 (pre-evaluation table reuse).** The fact is now
> `Evaluator.TreeRouteFact`: the same answer plus the number of distinct nodes the deciding walk
> visited. The fast path's synchronous preparation and the twin path's preparation hand that
> count to the structural preflight as its table's capacity — what the synchronous entry's own
> guard walk already did — so async-entry routes are presized too. The count is a capacity hint
> only and decides no route, refusal or verdict; like the answer, it lives only in the call. A
> twin run routed by an asynchronous host operation or an async-capable cache has no decided
> fact and starts from capacity 0, as before. Pinned by `PreEvaluationTableHandOverTests`.

Strategy pinning is unchanged from Phase 2: the twin path pins the generic
loop/sequence strategies; synchronous host operations on the synchronous pipeline
coexist with the optimizers untouched (the loop planner already rejects every
`NativeCall`/call shape a host operation can appear in, so loop steps containing host
operations fall back to the generic loop — pinned by test).

## Known limitations (documented and pinned)

- ~~Native-call wrappers referenced DIRECTLY as flat callbacks fail with
  `Unknown name: x`~~ — LIFTED August 2026, completed September 2026:
  native-call wrapper bodies (Math members and host operations together) read
  their declared argument names through `LookupNativeArgument`, which IS the
  `Expr.Param` value read (`EvalParamCounted` projected: counted environment,
  value environment, then the algorithm binding — the August version stopped
  after the value environment and still said `Unknown name: x` for an argument
  that bound only on the algorithm channel), so `[1, 2, 3].map(abs)`, `open Math` plus
  `[1, 2, 3].map(Abs)`, the qualified `[1, 2, 3].map(Math.Abs)`, and a host
  operation referenced directly as a flat callback bind the callback-bound
  element. The qualified spelling is gated on the resolved member's actual
  runtime-native wrapper, leaving general dotted algorithm identity unchanged;
  a same-named ambient value is never forwarded to host code (pinned by
  `DirectFlatCallbackReference_BindsCallbackArguments_LikeMathMembers`).
- Editor semantic models (`dotnet/src/KatLang/Semantics/`) keep their static prelude: hover/
  resolution does not surface host operations yet. Engine and evaluator behavior is
  complete; semantic-model awareness is deferred until an editor host needs it.
- `RunFlat`/`RunFlatAsync` have no host-operation overloads; use the engine
  conveniences or project a `Run` result (`RunResult.Success.Atoms`,
  `Result.ToHostAtoms`).

## Performance

- The no-configuration paths are unchanged in structure: `EvalNativeCall` gained one
  predicted-null registry check ahead of the built-in switch, `EvalCtx` did not grow
  (the configuration rides the existing `EvaluationBudget` reference), and the
  synchronous entry points gained one null-check guard each. The Phase 2 fast-path
  and twin benchmarks (`AsyncEvaluationBenchmarks`) remain the relevant
  characterization; host-operation runs add one prefix check, one dictionary lookup,
  and one read-only argument array per invocation. Configured runs skip the dictionary
  entirely for Math natives because their names lack the `host:` prefix.
  Native-signature integrity validation is an O(1) reference check on synthesized
  wrappers (only host-constructed native calls need an element comparison).
- Prelude extension cost is paid once per `HostOperations` INSTANCE (cached extended
  preludes), not per run.

## Divergence pinning

`dotnet/tests/KatLang.Tests/Hosting/`:

- `HostOperationApiTests` — construction validation, synchronous engine/evaluator
  behavior, argument order and full-value passing, shadowing, `Data` vs `Data()`
  cache contract, builtin-argument and loop-step paths, arity diagnostics, host
  exception identity, reentrancy, sync-entry rejection of async configurations, and
  the corpus-wide differential that an UNUSED configuration (sync or async) changes
  no language-spec program's outcome.
- `AsyncHostOperationTests` — fast-path routing with synchronous operations,
  deterministically gated genuine suspension/resumption (top-level and nested),
  exactly-once/no-replay, per-element callback suspension, cache-hit no-duplicate
  work, token identity, cancellation while suspended (evaluator-observed and
  host-observed), host exception and faulted-awaitable identity, depth conservation
  after host faults, concurrent independent runs, one shared configuration across
  concurrent runs, shared parsed tree under different host configurations with a
  synchronous lane completing while an async lane is suspended, sync/async semantic
  equivalence, and the async engine conveniences.

# Phase 4: Async-only source loading (August 2026)

Source-level execution is async-first end to end: obtaining source text for
`load(...)` has ONE contract,

```csharp
public Func<string, CancellationToken, ValueTask<string>>? DownloadCode { get; init; }
```

replacing BOTH former synchronous downloader properties (`Func<string, string>
DownloadCode` and `Func<string, CancellationToken, string>
DownloadCodeWithCancellation`) with no precedence rules, no compatibility shims, and no
sync-over-async bridge anywhere in the library. An in-memory host returns
`ValueTask.FromResult(text)` and the whole run completes synchronously; a networked host
awaits ordinary managed I/O (`httpClient.GetStringAsync(url, token)`) and source
processing genuinely suspends until the download completes. This is what lets a
WASM/browser host (KatLangWeb) replace a synchronous-XHR JS bridge with normal async
`HttpClient` networking.

## Pipeline shape

```text
KatLangEngine.RunAsync / Parser.ParseAsync
        ↓
FrontEndPipeline.ProcessAsync            (async source/module orchestration)
        ↓
await options.DownloadCode(url, token)   (per module, inside ModuleLoader.ElaborateAsync)
        ↓
Parser / lexer / elaboration passes      (synchronous CPU work, unchanged)
        ↓
Evaluator.RunAsync                       (async host operations may suspend again)
```

One run can suspend during BOTH source processing (module download) and evaluation
(asynchronous host operation). Parsing was NOT made async; only the orchestration that
genuinely awaits module acquisition is (`ModuleLoader.ElaborateAsync`,
`FrontEndPipeline.ProcessAsync`, and the entry points above them).

## Entry-point routing (mirrors the Phase 3 rule)

- `KatLangEngine.RunAsync` + the async conveniences and `Parser.ParseAsync` are
  canonical for module-loading source. With no downloader — or a downloader whose
  ValueTasks complete synchronously — they complete synchronously on the calling
  thread (no offloading, no artificial yielding).
- The synchronous source-level entry points (`KatLangEngine.Run` /
  `EvaluateToAtoms` / `EvaluateToString`, `Parser.Parse(source, options)`) are KEPT for
  downloader-less configurations: without module acquisition, source processing is pure
  CPU work, exactly parallel to the synchronous low-level evaluator over a constructed
  `Expr`. They cannot suspend, so a downloader-configured options object is rejected
  with `InvalidOperationException` BEFORE parsing (one enforcement point in the
  synchronous `FrontEndPipeline.Process(source, RunOptions?)`), deterministically and
  configuration-driven — the same fail-fast shape as the asynchronous host-operation
  rule. `load` syntax without a downloader keeps its established unavailability
  diagnostic. The former `Parser.Parse(source, downloadCode, allowedHosts)` overload
  and `ModuleLoader.CreateWithCancellation` are removed; the `ModuleLoader` constructor
  takes the async downloader and the source-processing token directly (token last).
- The low-level evaluator signatures are unchanged: `Evaluator.Run`/`RunFlat` stay
  synchronous primitives over already-constructed `Expr`, alongside the Phase 2
  `RunAsync`/`RunFlatAsync` twins. Trees carrying deferred regions require the async
  entries, including host copies and enclosing captures. Routing scans structural
  children iteratively by identity. Host flat-binder normalization is a `with` view of
  the branch body, so it carries the region, but demands the body only after argument
  binding, never during arity inspection.

## Loader traversal: routed sync/async walks

The loader's rewrite walk exists in two lock-step forms, routed per subtree:

- Load-FREE subtrees take the byte-unchanged calibrated SYNCHRONOUS walk
  (`ProcessAlgorithm`/`ProcessExpr`), preserving the measured stack envelope
  (~1,300-1,700 counted levels per 1 MiB; 640-cap boundary tests unchanged).
- Load-BEARING spines — the root-paths to unresolved `load` calls, marked up front by
  one linear `AstWalker` pre-scan whose reach is a superset of the walk's — take
  `// MIRROR OF`-tagged `async ValueTask` twins
  (`ProcessAlgorithmAsync`/`ProcessExprAsync`/`ProcessLoadAsync`/`FetchAndSpliceAsync`),
  so async state-machine frames are spent only where a suspension is possible.
  Measured spine cost: ~837 B/counted level Release (matching the ~0.83 KB/level the
  `NestedParseStackDebt` model prices) and ~1.1 KB/level Debug.
- Clause families are handled by ownership (B2c, branch-lazy module loading, September
  2026): a family's own open list (host trees) is shared by every alternative and rewrites
  eagerly as an open list, while each alternative branch body that owns an unresolved load
  is a DEFERRED module-elaboration region the walks never descend into. The region is
  carried by the placeholder body that stands for it (`Algorithm.DeferredRegion`, an
  equality-transparent record slot copied by `with`; September 2026, invalid-state audit
  §3.2 — the earlier `DeferredModuleRegions` weak registry and root mark are gone) with the
  family's load context, its counted depth (one level below the family — `CondBranch` is a
  depth membrane like `Property`), and the live traversal base; each rewriting front-end
  pass installs a fork of the region (plus its own context) on its output view, the
  declaration validator records its bindings in place, and every ordinary `with` view
  shares the region object. It is materialized only when evaluation selects the branch:
  `DeferredModuleRegion.MaterializeAsync` runs `ModuleLoader.LoadDeferredRegionAsync` (own
  pre-scan, the same routed walks, cache, cycle detection, policy, and budgets, diagnostics
  into a per-materialization list) and then the ordinary detector, resolver, and exposure
  passes under the contexts the eager passes recorded, serialized per loader by
  `MaterializationGate`. Nested families inside a materialized body are deferred again. A
  tree carrying deferred regions (recognized from the tree itself,
  `DeferredModuleRegion.RequiresAsyncEvaluation`) is evaluated by the async twin family
  only, with the async-capable cache. Previously the walks visited only the base `Algorithm`
  accessors, which are empty for a family, leaving a load under a conditional for the
  post-elaboration guard to report; an interim repair descended every branch eagerly.
- Deferred materialization is evaluation-owned (B2c hardening, September 2026): a region
  keeps ONE shared underlying run while a materialization is in flight; every evaluation
  that selects the branch joins it and waits with its own evaluation token, leaving at once
  (with that token's identity) when cancelled. The run's own token is cancelled exactly when
  its last consumer leaves; the run links that token with the source token before waiting
  for the loader gate, and `ModuleLoader.LoadDeferredRegionAsync` links it with
  the configured source-processing token into the active token every walk check and the
  downloader observe for the duration of the load (the linked source is disposed on the way
  out), so an in-flight download is aborted with the evaluation, nothing partial reaches the
  module cache, and the next selection starts a fresh run. Every unpublished attempt releases
  the cache-hit splices from its own walk and its uncached nested module walks exactly once
  (November 2026, audit F4). Module slots and source text admitted for parsing stay charged.
  Completed dependency modules remain reusable and keep what their own walks charged, including
  their own splices. Their next splice charges their distinct resolved closure again (each module
  the completed view resolved, once), so under an aggregate that exactly
  fits the program a retry can stay refused until the tree is parsed again. Publication and
  abandonment share a lock, and run cancellation
  sources are disposed after completion and any concurrent cancellation finish.
  The source-processing token stays
  authoritative and keeps its identity; ordinary eager loads observe only that token.
  Inline runs (November 2026, resource/cancellation audit F2 and F5): the starting
  consumer runs the work on its own stack OUTSIDE the region's run lock — as synchronously
  as the downloader allows, so the synchronous-completion contract holds, and after a
  genuine suspension it resumes wherever the downloader's awaitable completes — while
  joiners hold the lock only to count themselves and await the run's shared completion (a
  `TaskCompletionSource` created with the run, with asynchronous continuations, completed
  by the work after its own cleanup). Every consumer registers its evaluation token for as
  long as it waits, and the registration performs that consumer's ordinary, idempotent
  leave, so cancelling the last consumer cancels the run even while it runs inline on some
  consumer's thread: the downloader's token and the compile's checks observe it. A consumer
  whose own thread runs the work returns when the work next observes cancellation,
  suspends, or ends. A host token callback that throws while a leave cancels the run
  belongs to the abandoned run; it never replaces a consumer's cancellation and never
  escapes into the host's `Cancel()`. The region keeps a test-observable record of it: the
  exact count of abandoned runs (`AbandonedRuns`, incremented once, at the last consumer's
  leave) and a bounded summary of the most recent abandonment's callback failure
  (`LastAbandonmentFailure`: the thrown type, the flattened callback-failure count, and the
  first failure's type and message, each string bounded to 256 UTF-16 units plus a truncation
  marker). An unavailable or throwing host exception message is replaced by a fixed summary;
  diagnostic formatting never escapes into the host's cancellation. The record holds strings
  and a count only, never the run, its tasks, token sources, or exception graph, because the
  region lives as long as the tree. No `Task.Run`, yield, or thread is introduced.
- Reentrant selection (B16; owner decisions of November 10 2026: fail fast, then the
  conservative rule below adopted as the `RunOptions.DownloadCode` host contract). A region's
  load is in progress for the whole gate turn its work holds: every downloader call it makes
  and the parsing and elaboration of what they return, not only a running callback. Eager
  loads during parsing are unaffected, because no evaluation of the tree exists yet. A
  downloader can evaluate the very tree it is loading for: synchronously, after an `await`,
  or in a task it starts with its execution context flowing. That evaluation can select a
  branch of the same loader that isn't materialized yet. The selection would then wait for
  the load in progress, either through the same region's run (whose completion follows the
  load) or through the loader gate that run holds (any other region). If the downloader
  waits for the evaluation, that is a wait-for cycle that no token breaks, and with
  `CancellationToken.None` it hangs forever.
  Right after acquiring the gate, the work pushes a gate-turn frame into an `AsyncLocal`,
  scoped to the work's async method, and it ends the frame (clearing its gate reference)
  before releasing the gate. Only the downloader, the one piece of host code a turn runs,
  and what it starts in its flowed context can observe the frame; the frame chains the
  turns of nested loads of other trees that this context started. The frame lasts as long as
  the turn, not as long as one callback, because a later download of the same load can wait
  for work an earlier download started. A selection whose context
  carries a held turn on its own loader's gate is refused at once with an ordinary
  `ModuleRegionMaterializationFailed` carrying one `LoadCycle` diagnostic
  (`KatLangErrorCode.LoadCycle`, positioned at the branch's first load directive or its
  import site), never as cancellation and without needing a token. Precedence: a
  materialized region is always served, then a cancelled source-processing token wins, then
  a cancelled evaluation token, then the refusal. The refusal counts no consumer, makes no
  attempt and charges nothing, so the held run publishes normally and the same selection
  succeeds once the load has finished. Never refused: code that loads nothing, a
  materialized region, another parsed tree (another loader and gate), consumers from any
  other execution context (they join the run or queue for the gate as before), one
  evaluation selecting regions in turn, and a context captured during a turn and used after
  it ended.
  WHY A CONTRACT, NOT DETECTION. A wait-for cycle needs two edges: the selection waits for
  the turn (library-observable) and the downloader waits for the selection (host code: a
  blocking wait, or an `await` in the host's own state machine). The second edge is not
  observable. A downloader that runs `Task.Run(() => evaluate(root))` and then blocks on that
  task, and one that starts the same task and awaits an unrelated controller, are identical
  at the selection, and in the cyclic case nothing happens after it, so the verdict must be
  given there. Reviewer 2 executed the alternatives (narrowing to the synchronous downloader
  frame hangs on the asynchronous-continuation cycle and still refuses an independent probe;
  removing the guard hangs every real cycle; evidence in
  `artifacts/validation/deferred-reentrancy-closure/reviewer2-unified/`). So the library
  refuses every such selection: a refusal prevents a possible cycle and does not prove one,
  and flowed work the downloader never waits for is refused too.
  SUPPORTED PATTERN. Work a downloader starts that does not depend on the download must not
  carry the downloader's execution context: from inside the delegate, suppress flow around
  the scheduling call only (`using (ExecutionContext.SuppressFlow()) task = Task.Run(...);`,
  undone on the same thread before any `await`). It then waits for the load like any other
  concurrent evaluation. Suppressing flow also drops the caller's other ambient state
  (culture, tracing) for that work. Work that keeps the downloader's context is accepted
  only once the load has finished, and the delegate cannot observe that: the load goes on
  after the delegate returns, through parsing, elaboration and any further download.
  LIMITS. A downloader must never wait for an evaluation of the program it is loading for:
  moving that evaluation out of the downloader's context removes the refusal and leaves the
  deadlock. Waiting for an evaluation another context started, and a cycle through another
  tree's load that this context did not start (CROSS-TREE CYCLES below), are outside the
  guard. No deadlock freedom is claimed. Source-processing cancellation is not a deadlock
  fix and is not linked into joiner waits. `KatLangEngine.RunAsync` parses and evaluates one
  private tree per call, so only a host that evaluates a retained root through the
  `Evaluator` async entry points can meet the rule.
  CROSS-TREE CYCLES (characterized November 11 2026; the contract is unchanged). Across
  trees the guard covers exactly the loads this context STARTED. Tree 1's downloader
  evaluates tree 2; that selection starts tree 2's run in the downloader's context, so tree
  2's turn frame chains tree 1's (`HeldGateTurn.Enclosing`), and a selection of tree 1 made
  by tree 2's downloader is refused as `LoadCycle` without a token, through any number of
  trees, whether it would join tree 1's run or queue for tree 1's gate. A run that ANOTHER
  context started pushed its frame in that starter's context only, so an evaluation that
  waits for it, as a joiner of the run or as the starter of another region's run queued for
  that gate, carries no frame for it and is an ordinary consumer.
  Who can reach the uncaught cycle: a host that retains two or more parsed trees, evaluates
  them through the `Evaluator` async entry points, gives them downloaders that each wait for
  an evaluation of the other tree, and lets independent contexts (two concurrent requests)
  start the two loads. Each downloader's evaluation then waits for the run the other context
  started: tree 1's run waits for its download, the download for the evaluation of tree 2,
  that evaluation for tree 2's run, and symmetrically back. Started from one context alone,
  the same downloaders get the refusal instead.
  What the host observes: no refusal and no timeout. The waiting selections are counted
  consumers (or queued runs), both gates stay held, and no evaluation completes; blocking
  downloaders keep their threads. Cancelling an evaluation that STARTED one of the runs need
  not end it: the starter leaves with its own token (and returns, unless its thread is inside
  a blocking download), but a run that the other tree's waiting evaluation has JOINED keeps
  that consumer, so it is not abandoned, its downloader token is not cancelled, and an
  evaluation that was given only that token keeps waiting; when both runs are joined,
  cancelling both starters ends nothing. The cycle ends when a waiting evaluation's OWN
  evaluation token is cancelled (a joiner waits with that token; a queued run is abandoned at
  the gate by its last consumer's leave), or when a downloader stops waiting. It then unwinds
  as an ordinary cancellation of that one evaluation: each run publishes, or is abandoned and
  retried by a fresh run, the gates are released, and nothing is retained.
  How a host avoids it: never let a downloader wait for an evaluation of another retained
  tree whose own downloads can lead back to an evaluation of the tree being loaded. A host
  that cannot rule that out gives every evaluation a downloader waits for a deadline of its
  own (a token linked to the downloader's token and cancelled after a timeout) and stops
  waiting when it fires.
  `DeferredMaterializationCancellationTests` § 9 pins the cycles (no token, uncancelled,
  pre-cancelled, and source-cancelled tokens; an outer leave first; sync, `Task.Run`, and
  async downloaders; a later download of the same load waiting for work an earlier download
  started, which pins the frame's turn-long lifetime); § 9b pins the contract: flowed
  independent work that nothing waits for is refused for both regions, including while the
  downloader is still inside its synchronous call, while the same work scheduled under
  `SuppressFlow` waits for the load and succeeds, and the safe paths above succeed; § 9c pins
  the cross-tree cases: the started chain refused through two and three trees (blocking,
  `Task.Run`, and async downloaders; the region being loaded and the other one), and the
  cycle through runs other contexts started, which is not refused, outlives the cancellation
  of both starting evaluations, and is ended by a waiting evaluation's bounded token with
  the gates free and every region reusable afterwards.
- The pre-scan and BOTH walks probe the runtime's execution-stack reserve at every
  level; exhaustion (for example a host thread below the documented 1 MiB envelope, or
  Debug async-frame slack over the debt model at an extreme composition) unwinds to one
  structured `ModuleElaborationStackExhausted` diagnostic with the established
  placeholder root — never process death. The cumulative nested-load budget, the
  parser stack-debt coupling (unchanged 2/3 unit per live level — the multiplier that
  admits the supported 64-import top-level chains), and all `SourceProcessingLimits`
  ceilings are unchanged and revalidated by the `DeepNestedModuleChains` /
  `NearBoundaryShapes` subprocess probes in both configurations.

## Suspension, caching, cancellation, errors

- An incomplete `ValueTask<string>` suspends the elaboration at the fetch and resumes
  it there exactly once; the downloader is never re-invoked after a suspension.
  Caching is unchanged: each distinct successful URL is fetched once per elaboration
  scope (fresh `ModuleLoader` per front-end run), failed URLs are re-fetched per load
  site and never cached, including parents whose recursive dependency elaboration failed;
  cycles/domains/budgets behave identically. (Since the #13 audit, September 2026, every
  such re-fetch is a downloader invocation charged against `MaxModuleCount`, and the
  downloader receives the canonical module URL — see `language-rules/evaluator-and-hosting.md`.) Deferred diagnostics use the materialization's
  sink, never an already-published parse result's diagnostic list.
- For eager loads, the source-processing token is passed unchanged to the downloader and observed
  before AND after each fetch; the post-fetch observation also catches cancellation
  requested while a download was suspended, so a cancelled run never commits the
  fetched module. Host cancellation stays authoritative over a differently-faulted
  downloader, and the escaping `OperationCanceledException` always carries the exact
  configured host token even if the downloader faulted with its own cancellation token;
  a downloader's own cancellation/timeout without host cancellation remains the ordinary
  `load: failed to fetch` diagnostic. Source-processing and evaluation cancellation remain
  separate tokens; hosts may pass the same token to both. Deferred loads use the linked
  materialization token described above; source cancellation still wins and preserves its
  exact identity, while an individually cancelled consumer leaves with its evaluation token.
- Downloader failures keep the existing normalization, now uniformly: the `catch`
  around the await covers a synchronously-throwing delegate and a faulted awaitable
  identically → `load: failed to fetch '<url>': <message>`. Parse/elaboration failures
  inside downloaded source keep their established diagnostics. Since 2026-11-22 the message
  is read under a guard (`ModuleLoadTarget.EchoDownloaderFailure`): a `Message` getter that
  throws is replaced by the exception's type name instead of escaping the parse or the
  evaluator, and cancellation requested while it runs stays cancellation with the
  established token (`DownloaderFailureDetailTests`; `language-rules/evaluator-and-hosting.md`,
  "Retained parse results and downloader failure details").
- A retained tree uses its parse-time token for every deferred materialization. After
  cancellation, evaluation can reuse compiled branches. Selecting a branch that still
  needs compilation throws `OperationCanceledException` carrying the parse token, even if
  the run's evaluation token is live. Evaluate `ParseResult.Root` only when `HasErrors`
  is false. A recovery tree can download modules before branch compilation throws
  `InvalidOperationException` (`RetainedParseLifecycleTests`).

## Performance

Measured (Release, in-memory sync-completing downloader, small program): allocations
+512 B/run with one load (+0.7%) and +328 B/run for a downloader-configured run with no
loads (the linear pre-scan), timing within process noise (≤ ~5%); the downloader-less
synchronous path is byte-identical code. `ValueTask` end to end avoids per-node `Task`
allocation on synchronous completion.

## Divergence pinning

`ModuleLoaderAsyncTests` (genuine suspension incl. `IsCompleted` fast-path pins,
exactly-once fetch across suspension, nested suspension discovery order,
cancellation-while-suspended and after-module-returns, faulted-awaitable fetch
diagnostics, parse failure after suspension, module-load + async-host-operation
double-suspension composition, concurrent independent runs with reverse-order release,
tiny-thread reserve backstop), `ModuleLoaderCancellationTests` (async-contract
cancellation matrix incl. the synchronous entry points' downloader rejection),
`ModuleLoaderTests`, `SourceProcessingLimitsTests`, and the loader/front-end subprocess
probes in `AstStructuralDepthProcessTests`.

# Host termination carried by value (November 2026)

Finding 2 of the adversarial performance audit of 2026-11-21. C#-only host-execution
control of the twin path: no language, API or observable-outcome change, and no Lean
counterpart (the async surface has none).

## The defect

A run its host ends — a host operation's exception, a faulted host awaitable, host
cancellation — ends with an exception at the entry point. Thrown through the twin spine,
that exception crossed about twenty `async ValueTask` frames per KatLang call level. Each
`async` frame that faults freezes the exception's accumulated stack trace
(`AsyncValueTaskMethodBuilder.SetException`), and the frame that awaits it restores the
trace and extends it, so propagation through F frames copies O(F²) bytes. One host
failure or one cancellation therefore cost time and memory QUADRATIC in the evaluation
depth. The synchronous route unwinds natively and was not affected.

Measured on `b061a98d`, Release, one run after warm-up, `KatLangEngine.RunAsync` with an
asynchronous operation configured. The standalone probe counted process-wide first-chance
notifications during each run. The regression tests count only the host's exception object
or cancellations carrying that run's token.

| Program (innermost level calls the operation) | Depth | Before: allocated; raises | After: allocated; raises |
| --- | --- | --- | --- |
| `F(n) = if(n == 0, fail(1), F(n - 1) + 1)`, synchronous operation throws | 15 / 30 / 60 / 120 | 14.2 / 49.8 / 187.5 / 727.0 MB; 322 / 607 / 1,177 / 2,317 | 0.52 / 0.56 / 0.88 / 1.29 MB; 4 / 4 / 4 / 4 |
| same, asynchronous operation throws after `Task.Yield()` | 120 | 727.0 MB; 2,317 | 1.50 MB; 5 |
| same, the operation cancels the token and returns | 120 | 712.0 MB; 2,288 | 1.3 MB; 4 |
| same, cancelled while suspended, observed after the await | 120 | 501.1 MB; 2,316 | 1.50 MB; 4 |
| same, the operation throws `OperationCanceledException` with the run's token | 120 | 726.9 MB; 2,317 | 1.29 MB; 4 |
| clause family `F(0) = fail(1)` / `F(n) = F(n - 1) + 1` | 120 | 295.2 MB; 1,470 | 0.90 MB; 4 |
| callback `first(map([n - 1], F)) + 1` | 60 / 120 | 536.0 / 2,099 MB; 1,957 / 3,877 | 1.2 / 2.0 MB; 4 / 4 |
| loop step `R(n - 1).repeat(1)` (no depth charge) | 125 / 250 / 500 / 1,000 | 0.84 / 3.33 / 13.2 / 41.9 GB; 2,537 / 5,037 / 10,037 / 20,037 (10.4 s at 1,000) | 2.2 / 3.8 / 7.4 / 14.2 MB; 4 (67 ms at 1,000) |
| successful control (`pass(1)` in place of `fail(1)`) under `if` | 15 / 30 / 60 / 120 | 0.53 / 0.57 / 0.89 / 1.30 MB; 0 | unchanged |

A host-ended run now allocates what its successful control allocates, and the count of
raises does not depend on the depth.

## The design

The twin path's run entries open a boundary on the run's budget, close it on every exit
and rethrow:

```csharp
ctx.Budget.OpenHostTerminationBoundary();
try { result = await /* the root twin */; }
finally { ctx.Budget.CloseHostTerminationBoundary(); }
ctx.Budget.RethrowHostTermination();   // the retained exception, by ExceptionDispatchInfo
```

Inside the boundary an exception that ends the run is RETAINED once, where it arises, and
the run's marker — `EvalError.HostTermination`, an internal variant with no payload, code
or message — is returned as an ordinary failed `EvalResult`:

- the budget chokepoints (`CheckContinuation`, and with it every enter, charge and
  reservation) and the need cell's observation entry retain a cancellation instead of
  throwing it. The exception object is still the framework's own: one
  `ThrowIfCancellationRequested`, thrown and caught in one frame;
- the two host-operation sites catch what host code throws: the synchronous one in a
  helper both twins call, so their bodies stay mirrored, and the awaiting one around its
  `await`, where it also carries the post-await observation;
- a deferred region's materialization retains what the loader lets through.
  The family dispatcher and the `atoms` builtin also catch run cancellation at the
  return from their synchronous walks, before any recursive evaluator frame unwinds.

Three rules keep the outcome the one a thrown exception produced:

1. **First outcome wins.** The first retained exception is the run's outcome. A later one
   never replaces it and a retained resource limit never outranks it.
2. **Terminal.** The marker is terminal for the run like a resource limit: every
   chokepoint answers with it from then on, so nothing is evaluated after it.
   `EvalError.IsTerminalForRun` (a resource limit or the marker) is the evaluator's one
   test of "may this failure be treated as an ordinary one"; `IsResourceLimit` stays the
   public classification of a failure a host can receive.
3. **Same stored state.** A need cell, a runtime projection or a plan supply whose
   computation ends with the marker records the retained `ExceptionDispatchInfo` exactly as
   it records a thrown exception. Only the answer to an observer inside the boundary
   differs. A cell observer or a plan waiter receives the marker while the boundary
   is open. The test-side plan observer rethrows the original exception even if it
   wakes before the run closes. After closure, the stored exception is rethrown on
   the production path as well.

Both twins use the same plan-supply reader and synchronous host-operation helper.

## Alternatives considered

- **Keep throwing, with fewer frames per level.** Fusing twin state machines lowers the
  constant only: the cost stays quadratic, and the fused bodies would no longer mirror
  their synchronous counterparts.
- **Catch and rethrow at one frame per call level.** Still one throw and one stack-trace
  restore per level, on top of a `try`/`catch` in every invocation twin and, by the
  `MIRROR OF` rule, in its synchronous counterpart, whose frames are stack-calibrated.
- **A landing pad at the need cell only.** Cells already catch and store an exception, so
  converting there needs no twin edit, but not every call level has a cell (a clause
  family's recursion spine has none): the exception would still cross every frame between
  two cells.
- **Complete the root task out of band and abandon the suspended frames.** Constant cost,
  but the abandoned frames' `finally` blocks never run: depth releases, the property
  cache's ownership, need-cell flights and wait-for edges, plan waiters and the loader's
  gate would leak.
- **Classify the marker as a resource limit.** Every existing "terminal" guard would cover
  it without an edit, but `IsResourceLimit` is the public classification of a failure a
  host receives, and the limit paths retain what they are handed (`RetainTerminal`); a
  separate internal predicate keeps both honest.
- **Carry the exception on the synchronous route too.** Nothing to gain: the native unwind
  is linear, and every synchronous entry point would need the boundary.

## What still throws

Outside the boundary everything throws as before: the synchronous route, a budget built
below the entry points, every observation after the boundary closed, and the internal
META-receiver seam, which suspends the boundary around test code that reads an outcome as
an exception. Inside it, clause-family preparation and the `atoms` walk can throw
cancellation locally. Their immediate callers carry the outcome even when the entire
call chain above them contains no need cell. An unexpected exception elsewhere in
the evaluator or in the async cache seam still propagates by throwing.

What a host can still observe is the stack trace's content: it keeps the frames the
exception was thrown through up to the place it was retained, then the entry point's
rethrow frames, where it used to list every evaluator frame in between.

## Divergence pinning

`AsyncEvaluation/AsyncHostTerminationTests`; the full list is in
`language-rules/evaluator-and-hosting.md` § Budgets and cancellation, HOST TERMINATION IS
CARRIED BY VALUE ON THE ASYNC TWIN ROUTE.
