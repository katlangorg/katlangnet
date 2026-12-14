using System.Collections.Immutable;

namespace KatLang;

/// <summary>
/// Elaboration pass that resolves <c>load('url')</c> directives after parsing.
/// Eager regions load before parameter detection; conditional alternatives load on selection.
///
/// <para>
/// <c>load</c> is a source-elaboration directive, NOT a runtime callable.
/// Outside deferred branch regions, load calls are replaced with
/// <see cref="Expr.AlgorithmExpr"/> nodes containing the parsed remote algorithm.
/// A selected deferred region completes loading and front-end elaboration before its body runs.
/// A load the loader REFUSES — its position, target, policy, budget, fetch, or module source
/// fails — is reported at its site and LEFT IN PLACE as the written directive (never a stand-in
/// value), recorded in <see cref="RefusedLoads"/>: the module is missing, and the front end
/// elaborates the document provisionally around it exactly as without a downloader.
/// </para>
///
/// <para><b>Async-only module acquisition:</b> source text is obtained through ONE
/// asynchronous contract, <c>Func&lt;string, CancellationToken, ValueTask&lt;string&gt;&gt;</c>,
/// which every constructor REQUIRES — the loader owns no transport and ships no default
/// downloader, so all module bytes (and any transport policy such as redirect handling)
/// come from the host-supplied delegate.
/// <see cref="ElaborateAsync"/> genuinely suspends on an incomplete download and resumes
/// the elaboration at the same logical point when it completes — the downloader is never
/// re-invoked after a suspension, and there is no synchronous fetching path and no
/// blocking sync-over-async bridge anywhere in the loader. A downloader that completes
/// synchronously (for example <c>ValueTask.FromResult</c> over an in-memory map) keeps
/// the whole elaboration synchronous on the calling thread.</para>
///
/// <para><b>Traversal routing:</b> the rewrite walk exists in two lock-step forms. The
/// SYNCHRONOUS walk (<see cref="ProcessAlgorithm"/> / <see cref="ProcessExpr"/>) is the
/// stack-calibrated implementation and handles every subtree that contains no unresolved
/// load — it can never need to await. The ASYNC twins
/// (<see cref="ProcessAlgorithmAsync"/> / <see cref="ProcessExprAsync"/>) mirror it and
/// run only along load-bearing spines — the root-paths to unresolved load calls, marked
/// up front by one linear pre-scan (<see cref="MarkLoadBearing"/>) — so async
/// state-machine frames (measured several hundred bytes larger per level than the
/// calibrated synchronous frames) are spent only where a suspension is possible. Routing
/// happens per child through <see cref="RouteExprAsync"/> / <see cref="RouteAlgorithmAsync"/>.</para>
///
/// <para>Security: validates each source-written load target against the configured domain
/// allowlist before handing it to the downloader, and enforces size limits, cycle detection,
/// and optional host cancellation during source/module processing. Redirects and all other
/// transport behavior belong to the host-supplied downloader.</para>
///
/// <para><b>Internal by design (v0.8.188):</b> this is ONE stage of the authoritative
/// front-end pipeline (<see cref="FrontEndPipeline"/>), not a host-composable API —
/// the same boundary rule that internalized <see cref="ParameterDetector"/> and
/// <see cref="ImplicitArgumentResolver"/> in v0.8.187, and this stage is even more
/// incomplete: an <see cref="ElaborateAsync"/>-only tree has had NO parameter
/// detection (a spliced module's declared parameter references are still raw
/// <see cref="Expr.Resolve"/> nodes, so its algorithms cannot bind their arguments),
/// no implicit-argument resolution, and no property-exposure finalization (see
/// <c>FrontEndElaborationBoundaryTests</c>). Hosts get module loading through
/// <see cref="Parser.ParseAsync"/> / <see cref="KatLangEngine.RunAsync"/> with
/// <see cref="RunOptions.DownloadCode"/> and <see cref="RunOptions.AllowedHosts"/> —
/// the complete pipeline, including an in-memory downloader completing
/// synchronously exactly as it would here.</para>
/// </summary>
internal sealed partial class ModuleLoader
{
    private readonly Func<string, CancellationToken, ValueTask<string>> _downloadCode;
    private readonly CancellationToken _sourceProcessingCancellationToken;

    // The token the walks and the downloader observe RIGHT NOW. During initial elaboration it
    // is the configured source-processing token. While a deferred region materializes (under
    // the materialization gate) it is that token LINKED with the requesting materialization's
    // own token: a deferred materialization exists only because evaluation selected a branch,
    // so the requesting evaluation's lifetime cancels its module work — an in-flight download
    // receives the cancellation, the partial module never reaches the cache, and the budget
    // reservations roll back exactly as for host source cancellation (see
    // LoadDeferredRegionAsync). Ordinary eager loads never see anything but the configured
    // token, and the configured token keeps its IDENTITY whenever it is the cancelled one
    // (see ThrowIfCancellationRequested).
    private CancellationToken _cancellationToken;
    private readonly ModuleLoadTarget.AllowedHosts _allowedHosts;

    // Keyed by the CANONICAL module URL (ModuleLoadTarget), as are _inProgress and every
    // downloader request: identity, cycle detection, and transport name one resource.
    private readonly Dictionary<string, CachedModule> _cache = new();

    // The modules in progress around the walk's current position (see InProgressModules): the
    // initial elaboration's own instance, or a materialization's, installed and restored by its
    // walk-context scope. Replaced only by that scope, never shared between walks.
    private InProgressModules _inProgress = InProgressModules.ForElaboration();

    /// <summary>
    /// One module-cache entry: the caller-independent import view every splice shares, the
    /// view's DISTINCT RESOLVED CLOSURE, and the module's STATIC LOAD TARGETS.
    /// <para><see cref="Closure"/> is the set of modules the view resolved — the module itself and
    /// every module actually spliced while the view was built, each canonical URL once — with the
    /// sum of their accepted source lengths (<see cref="ResolvedModuleClosure"/>). A later
    /// materialization of the view may visit each of those distinct units again, so a cache hit
    /// charges that sum (see <see cref="ProcessLoadAsync"/>): once per splice, and never once per
    /// import path to a module inside it.</para>
    /// <para><see cref="LoadTargets"/> are the canonical URLs of every load WRITTEN in the
    /// module's text, each once: its eager loads and the loads inside its deferred branches,
    /// whatever their outcome. They are the module's edges in the static import graph that a
    /// deferred materialization's load-cycle check walks (<see cref="RefusesCycleClosingSplice"/>);
    /// see <see cref="MarkLoadBearingModule"/>. They are NOT the closure: a target written only in
    /// a deferred branch is an edge of the cycle check and no member of the closure.</para>
    /// </summary>
    private readonly record struct CachedModule(Algorithm View, ResolvedModuleClosure Closure, ImmutableArray<string> LoadTargets);

    /// <summary>
    /// The modules IN PROGRESS on the loader's import chain: the canonical URLs of the modules
    /// whose fetch and elaboration enclose the walk's current position, outermost first. It is a
    /// set for the cycle check (<see cref="ProcessLoadAsync"/>, step 4) and an ordered chain for
    /// the deferred regions the walk creates (<see cref="Snapshot"/>,
    /// <see cref="DeferredModuleRegion.ImportChain"/>). Every module frame enters it and leaves it
    /// in reverse order of entry (<see cref="FetchAndSpliceAsync"/>).
    ///
    /// <para>The initial elaboration's instance starts empty. A deferred materialization's
    /// instance starts as its region's recorded chain (<see cref="Installed"/>), installed by the
    /// materialization's walk-context scope for the duration of its walk and replaced by the
    /// displaced instance on every exit path. So a materialized body that loads a module on its
    /// chain is refused as <see cref="DiagnosticCode.LoadCycle"/> exactly as eager loading refuses
    /// a cycle, and a region the materialization defers records the installed chain plus the
    /// modules entered since.</para>
    /// </summary>
    private sealed class InProgressModules
    {
        private readonly HashSet<string> _set;
        private readonly List<string> _order;

        // The current chain as an immutable array, shared by every region deferred until the
        // chain next changes; default when stale.
        private ImmutableArray<string> _snapshot;

        private InProgressModules(ImmutableArray<string> installed, bool isMaterialization)
        {
            _set = new HashSet<string>(installed, StringComparer.Ordinal);
            _order = new List<string>(installed);
            _snapshot = installed;
            Installed = installed;
            IsMaterialization = isMaterialization;
        }

        /// <summary>The empty chain of an initial elaboration walk.</summary>
        internal static InProgressModules ForElaboration() => new([], isMaterialization: false);

        /// <summary>The chain of a materialization walk: the region's recorded chain.</summary>
        internal static InProgressModules ForMaterialization(ImmutableArray<string> chain) => new(chain, isMaterialization: true);

        /// <summary>The chain this instance started with: empty for an elaboration, the region's chain for a materialization.</summary>
        internal ImmutableArray<string> Installed { get; }

        /// <summary>True for a deferred materialization's walk: its splices are checked for load cycles.</summary>
        internal bool IsMaterialization { get; }

        internal int Count => _order.Count;

        /// <summary>True when every module frame that entered since the instance was created has left it.</summary>
        internal bool IsBalanced => _order.Count == Installed.Length;

        internal bool Contains(string moduleUrl) => _set.Contains(moduleUrl);

        /// <summary>True when <paramref name="moduleUrl"/> is on the installed chain (not a module entered since).</summary>
        internal bool InstalledContains(string moduleUrl) => _set.Contains(moduleUrl) && Installed.Contains(moduleUrl);

        internal void Enter(string moduleUrl)
        {
            _order.Add(moduleUrl);
            _set.Add(moduleUrl);
            _snapshot = default;
        }

        internal void Exit(string moduleUrl)
        {
            if (_order.Count <= Installed.Length || !string.Equals(_order[^1], moduleUrl, StringComparison.Ordinal))
                throw new InvalidOperationException("Internal error: a module frame left the module loader's import chain out of order.");

            _order.RemoveAt(_order.Count - 1);
            _set.Remove(moduleUrl);
            _snapshot = default;
        }

        /// <summary>The current chain, outermost first.</summary>
        internal ImmutableArray<string> Snapshot()
        {
            if (_snapshot.IsDefault)
                _snapshot = [.. _order];
            return _snapshot;
        }

        // The load-cycle check's verdicts for this materialization's installed chain
        // (RefusesCycleClosingSplice). A URL that reaches the chain keeps reaching it: during one
        // walk the loader's known modules only grow, and their recorded targets never change. A
        // URL that does not reach it is known only while the loader knows the same modules: a
        // newly cached module can add a path, so those verdicts are dropped at the next cache write.
        private HashSet<string>? _reachesChain;
        private HashSet<string>? _avoidsChain;
        private int _avoidsChainKnownModules;

        internal HashSet<string> ReachesChain => _reachesChain ??= new(StringComparer.Ordinal);

        /// <summary>The URLs known not to reach the chain while the loader knows <paramref name="knownModules"/> modules.</summary>
        internal HashSet<string> AvoidsChain(int knownModules)
        {
            if (_avoidsChain is null || _avoidsChainKnownModules != knownModules)
            {
                _avoidsChain = new(StringComparer.Ordinal);
                _avoidsChainKnownModules = knownModules;
            }

            return _avoidsChain;
        }
    }

    /// <summary>
    /// The aggregate source charged by the cache-hit splices of ONE walk frame — the root
    /// elaboration, a fetched module's nested elaboration, or one deferred materialization
    /// attempt. Eager cancellation rolls an abandoned frame's ledger back with its own
    /// source reservation. During deferred loading, an uncached module passes its splices to
    /// its enclosing ledger and keeps its source reservation. A cached module keeps both.
    /// A materialization attempt's ledger belongs to its region, which creates it
    /// (<see cref="CreateMaterializationLedger"/>) and releases it when the attempt publishes
    /// nothing, whatever the reason (<see cref="ReleaseUnpublishedSplices"/>). A release zeroes
    /// the ledger, so the rollback on cancellation during the load and the region's release
    /// never both subtract. Download charges are never on a ledger.
    /// <para>A fetched module's frame also gathers the module's distinct resolved closure
    /// (<see cref="Closure"/>): every module the frame splices joins it, and the cache commit
    /// seals it. The root walk and a materialization attempt cache no view and gather none.</para>
    /// </summary>
    internal sealed class SpliceLedger
    {
        internal bool IsMaterialization { get; init; }
        internal long Charged;

        /// <summary>The closure a fetched module's frame gathers; null for a frame that caches no view.</summary>
        internal ResolvedModuleClosure.Builder? Closure { get; init; }
    }

    /// <summary>
    /// A fresh splice ledger for one deferred materialization attempt. The region creates it
    /// under the materialization gate, passes it to <see cref="LoadDeferredRegionAsync"/>, and
    /// releases it through <see cref="ReleaseUnpublishedSplices"/> unless the attempt publishes.
    /// </summary>
    internal SpliceLedger CreateMaterializationLedger() => new() { IsMaterialization = true };

    /// <summary>
    /// Releases the cache-hit splices a deferred materialization attempt's own walk charged, for
    /// an attempt that publishes nothing: the program did not grow by them. Idempotent, because
    /// the ledger is zeroed, so the load's release on observed cancellation and the region's
    /// release for the same attempt subtract once. Downloads stay charged: the module slots, and
    /// the aggregate for text accepted for parsing, including modules that completed and were
    /// cached inside the attempt (the splices their own walks charged are not on this ledger, and
    /// their next splice charges their closure again). Called under the materialization gate.
    /// </summary>
    internal void ReleaseUnpublishedSplices(SpliceLedger ledger)
    {
        _budget.RollbackAggregate(ledger.Charged);
        ledger.Charged = 0;
    }

    // The diagnostics bag the walks report into: the elaboration's own bag during
    // ElaborateAsync, and a per-materialization bag while a deferred region is being
    // materialized (LoadDeferredRegionAsync swaps it under the materialization gate), so a
    // demand-time load never appends to a parse result that has already been published.
    private DiagnosticBag _sink;

    // The splice ledger of the walk frame currently running (part of the walk context).
    private SpliceLedger _spliceLedger = new();

    // B2c: materializations are serialized per loader exactly as initial elaboration is one
    // logical sequence — the walk memos, the in-progress module set, and the traversal base
    // are plain fields by that contract. Concurrent selections of one or several deferred
    // branches queue here; a region already materialized by the time its turn comes returns
    // the cached body without any loader work.
    private readonly SemaphoreSlim _materializationGate = new(1, 1);

    /// <summary>Deferred module regions this loader created during its most recent walk (test-observable).</summary>
    internal int DeferredRegionCount { get; private set; }

    /// <summary>
    /// The program's loaded module units (Q-32 I-U): the one elaborated declaration of each import
    /// view this loader spliced, published by the error-free front-end operations of its document —
    /// the parse, then each deferred materialization — so every operation of the program reaches
    /// one declaration per canonical URL (<see cref="ModuleUnitRegistry"/>).
    /// </summary>
    internal ModuleUnitRegistry ModuleUnits { get; } = new();

    // The load directives the most recent walk REFUSED — the root elaboration or one deferred
    // materialization, nested module walks included. A refused load keeps its written node in the
    // output (RefuseLoad), so these are exactly the unresolved directives the post-elaboration
    // invariant must accept: an unresolved load NOT in this set is one the traversal never
    // reached. Reference identity, because Expr is a record and two equal spanless directives of
    // module text are two sites. Replaced at each walk's START (never cleared at its end): the
    // front-end pipeline reads the root walk's set after ElaborateAsync returns.
    private HashSet<Expr> _refusedLoads = new(ReferenceEqualityComparer.Instance);

    /// <summary>
    /// The load directives this loader's most recent walk refused and left in place (see
    /// <see cref="RefuseLoad"/>), by reference identity.
    /// </summary>
    internal IReadOnlySet<Expr> RefusedLoads => _refusedLoads;

    /// <summary>
    /// The cached import view of the canonical module URL <paramref name="moduleUrl"/>, or null when the loader has none:
    /// the one view every splice of that module shares. Test-observable, never a decision input.
    /// </summary>
    internal Algorithm? CachedViewOf(string moduleUrl) => _cache.TryGetValue(moduleUrl, out var cached) ? cached.View : null;

    /// <summary>The configured host source-processing token — the authoritative cancellation identity.</summary>
    internal CancellationToken SourceProcessingCancellationToken => _sourceProcessingCancellationToken;

    /// <summary>
    /// The ONE cancellation observation of the loader's walks and fetches. The configured
    /// source-processing token is checked FIRST so that whenever the host cancelled source
    /// processing the thrown exception carries exactly that token (the established identity
    /// contract), and only then the active token — which additionally carries a deferred
    /// materialization's own cancellation while one is in flight.
    /// </summary>
    private void ThrowIfCancellationRequested()
    {
        _sourceProcessingCancellationToken.ThrowIfCancellationRequested();
        _cancellationToken.ThrowIfCancellationRequested();
    }

    private bool IsCancellationRequested
        => _sourceProcessingCancellationToken.IsCancellationRequested || _cancellationToken.IsCancellationRequested;

    /// <summary>The per-loader materialization gate (see <see cref="DeferredModuleRegion.MaterializeAsync"/>).</summary>
    internal SemaphoreSlim MaterializationGate => _materializationGate;

    // Reference-identity set of nodes with an unresolved load call at or beneath them —
    // the load-bearing spines. Populated by MarkLoadBearing before each tree is walked
    // (the root in ElaborateAsync, each fetched module in FetchAndSpliceAsync); RouteExprAsync /
    // RouteAlgorithmAsync consult it to decide sync vs async processing per child. Marking is
    // path-complete: every node from which the rewrite walk can reach a load is marked, so the
    // synchronous walk (entered only at unmarked nodes) can never encounter a load.
    // The set is cleared at the loader's elaboration boundary so a reusable loader does
    // not retain every caller-owned input tree for the rest of its lifetime.
    private readonly HashSet<object> _loadBearing = new(ReferenceEqualityComparer.Instance);
    private PlaceholderOpenBlocks? _placeholderBlocks;

    // DAG-safety memos of the rewrite walks. Load-free synchronous subtrees are keyed by
    // LoadContext alone. Load-bearing async-spine nodes additionally key by their effective
    // live traversal depth (`_nestedTraversalBase + depth`): a near-ceiling load can be rejected
    // before fetch while the SAME node reached on a shallower path is admissible, so reusing the
    // rejection across depths would change the pre-memo tree behavior. Routing is per-node
    // deterministic, and an entry is stored only AFTER the node's processing fully completed
    // (an async twin that suspends mid-node can never expose a partially processed node as done).
    // A shared load
    // CALL node is thereby processed once per constant (node, context, live-depth) region — one
    // budget charge, diagnostic, and splice there — while a genuinely depth-sensitive second
    // occurrence is rewritten independently. Distinct load nodes remain independent load sites.
    // Lazily allocated and cleared with _loadBearing at the loader's elaboration boundary; the
    // loader processes one logical elaboration sequentially, so plain fields suffice.
    private readonly Dictionary<Expr, Expr>?[] _exprWalkMemos = new Dictionary<Expr, Expr>?[4];
    private readonly Dictionary<Algorithm, Algorithm>?[] _algorithmWalkMemos = new Dictionary<Algorithm, Algorithm>?[4];
    private readonly Dictionary<Expr, Dictionary<int, Expr>>?[] _loadBearingExprWalkMemos =
        new Dictionary<Expr, Dictionary<int, Expr>>?[4];
    private readonly Dictionary<Algorithm, Dictionary<int, Algorithm>>?[] _loadBearingAlgorithmWalkMemos =
        new Dictionary<Algorithm, Dictionary<int, Algorithm>>?[4];

    /// <summary>
    /// Passive test-only traversal observer (see <see cref="FrontEndTraversalObservations"/>);
    /// null in production. Set before <see cref="ElaborateAsync"/> by measuring callers.
    /// </summary>
    internal FrontEndTraversalObservations? TraversalObservations { get; set; }

    /// <summary>
    /// Passive test-only clause-family duplicate-detection observer for every module parse this
    /// loader performs (see <see cref="PatternComparisonObservations"/>); null in production.
    /// </summary>
    internal PatternComparisonObservations? ComparisonObservations { get; set; }

    /// <summary>
    /// <see cref="RunOptions.AllowAnyHost"/> for this loader: when set, the allow-list the
    /// constructor built is replaced by <see cref="ModuleLoadTarget.AllowedHosts.Any"/>, so every
    /// host that passes the other load-target checks is admitted. The options boundary
    /// (<see cref="FrontEndPipeline.NormalizeHostAdmission"/>) has already refused the option
    /// together with a list.
    /// </summary>
    internal bool AdmitsAnyHost
    {
        init
        {
            if (value)
                _allowedHosts = ModuleLoadTarget.AllowedHosts.Any;
        }
    }

    // Run-scoped host-runtime budget: import depth, distinct-module count, per-module and aggregate
    // source length. Its immutable SourceProcessingLimits carry the effective ceilings; the mutable
    // counters are private to this run. The per-module source ceiling here (EffectiveMaxSourceLength)
    // replaces the former fixed 2 MiB "bytes" constant and is now measured in UTF-16 code units,
    // consistent with the main-program ceiling.
    private readonly SourceProcessingBudget _budget;

    /// <summary>
    /// Cumulative structural traversal ceiling for this loader's OWN recursive walk
    /// (<see cref="ProcessAlgorithm(Algorithm, LoadContext, int)"/> /
    /// <see cref="ProcessExpr"/> and their async twins), counting live levels ACROSS
    /// nested module loads: a nested load elaborates the fetched module while every
    /// parent traversal frame is still on the CLR stack, so per-module gating alone
    /// cannot bound the stack — a permitted chain of modules whose loads sit under
    /// deep container nesting stacks its levels multiplicatively. Process-isolated
    /// probes measured the SYNCHRONOUS walk's failure boundary on a 1 MiB thread at
    /// ~1,600-1,700 counted levels (Debug) and ~1,300-1,600 (Release) on its worst
    /// per-level shape, so 640 — the raw-syntax structural cap every single parsed
    /// module already satisfies — keeps a ≥2.0x margin in both configurations while
    /// admitting every previously supported ordinary module chain (top-level opens
    /// contribute only a few levels per module). Load-FREE subtrees always take that
    /// synchronous walk, so this calibration still holds for them unchanged; the
    /// async twin frames on load-bearing spines are heavier and their slack over the
    /// <see cref="NestedParseStackDebt"/> model is absorbed by the
    /// <see cref="FrontEndStack.Ensure"/> reserve backstop (see the debt model's
    /// doc for the combined argument).
    ///
    /// <para><b>Nested parses are covered too:</b> a nested module's PARSE also runs
    /// while the ancestor traversal frames are live, so every nested
    /// <c>Parser.ParseSyntax</c> call starts with a conservative stack DEBT converted
    /// from the live traversal levels (<see cref="NestedParseStackDebt"/>). The
    /// parser's own cumulative recursion budget (<c>Parser.MaxNestingDepth</c>, held
    /// to under half of a 1 MiB stack on its worst measured shape) then bounds
    /// loader frames plus parser frames together for a walk that starts near the top of
    /// its thread. A deferred region's walk starts on whatever stack evaluation has
    /// already used, so that bound is a shape bound only: the walk and the parse
    /// also probe the runtime's reserve at every level (<see cref="FrontEndStack"/>)
    /// and refuse structured, at a host-dependent point that is never promised.</para>
    /// </summary>
    internal const int MaxTraversalDepth = AstStructuralPreflight.RawSyntaxMaxAstDepth;

    /// <summary>
    /// Fixed per-nesting allowance for the constant intermediate frames between a
    /// parent traversal and a nested module's traversal
    /// (<see cref="ProcessLoadAsync"/> / <see cref="FetchAndSpliceAsync"/> plus
    /// routing and parser entry).
    /// </summary>
    private const int NestedSpliceFrameAllowance = 4;

    /// <summary>
    /// Minimum parser recursion budget (in <c>Parser</c> stack units) a nested module
    /// parse must have left after the loader's stack debt: even the smallest module
    /// (<c>public X = 1</c>) needs a few units, so when the debt leaves less than
    /// this, the load is rejected BEFORE downloading — known active stack debt already
    /// makes safe parsing impossible.
    /// </summary>
    private const int MinNestedParseBudget = 8;

    /// <summary>
    /// Converts live loader traversal levels into parser stack-debt units for the
    /// nested module parse that runs ABOVE those frames. Charging 2/3 unit per
    /// level models each level at ~0.83 KB against the parser's ~1.25 KB/unit —
    /// above the measured worst synchronous per-level cost (~0.8 KB across the
    /// measured Debug/Release boundaries), and this multiplier is what admits every
    /// supported ordinary module chain (64 top-level nested imports accumulate
    /// ~420 counted live levels, which a larger multiplier would reject).
    ///
    /// <para><b>Async-frame slack is carried by the reserve backstop, not this
    /// model.</b> Live cross-fetch levels are exactly the load-bearing spine, which
    /// the loader walks through its ASYNC twins; their state-machine frames measure
    /// several hundred bytes above the calibrated synchronous frames, so the real
    /// per-level cost can exceed this model's ~0.83 KB. Two mechanisms keep that
    /// safe: every walk level probes the runtime's stack reserve
    /// (<see cref="FrontEndStack.Ensure"/>), so a descent the model under-priced
    /// stops with a structured diagnostic instead of overflowing; and a nested parse
    /// is admitted only with <c>Parser.MaxNestingDepth − debt</c> units — near the
    /// debt ceiling that admitted budget (a few units ≈ KBs) is far below the
    /// reserve the last probed level guaranteed, while at shallow bases the real
    /// remaining stack dwarfs the admitted parse. Neither argument knows the stack the
    /// WALK started on, though: a deferred region's materialization runs on whatever
    /// stack evaluation has already used, so the debt is a shape bound only, and the
    /// parse itself also probes the reserve at every level (<c>Parser.EnterNestingLevel</c>
    /// and its post-parse validation walk, through <see cref="FrontEndStack"/>), refusing
    /// with the parser's budget diagnostic — classified here as
    /// <c>ModuleNestingTooDeep</c> — instead of overflowing. The subprocess probes
    /// (<c>DeepNestedModuleChains_ProbeChild</c>, <c>NearBoundaryShapes_ProbeChild</c>)
    /// revalidate these boundary shapes on dedicated 1 MiB threads in both
    /// configurations.</para>
    /// </summary>
    internal static int NestedParseStackDebt(int traversalBase)
    {
        if (traversalBase <= 0)
            return 0;

        var debt = ((long)traversalBase * 2 + 2) / 3;
        return debt >= int.MaxValue ? int.MaxValue : (int)debt;
    }

    /// <summary>
    /// Counted traversal levels held live by ancestor module elaborations while a
    /// nested module is being processed. Adjusted around the nested routed
    /// traversal call through a <see cref="WalkContextScope"/>, so downloader failures,
    /// cancellation, and nested rejections can never leak or corrupt it. Cache hits
    /// splice without re-traversal and charge nothing. The loader processes one
    /// logical elaboration sequentially (a suspension resumes the same walk, never a
    /// parallel one), so this stays a plain field across await boundaries.
    /// </summary>
    private int _nestedTraversalBase;

    /// <summary>
    /// The IMPORT SITE of the module content the walk is currently inside: the span, in
    /// the CURRENT document, of the load directive through which that content was demanded
    /// (the outermost one for a chain of nested loads), or null while the walk is over the
    /// document's own text. Module content carries no source locations of its own (see
    /// <see cref="ToImportView"/>), so every diagnostic the loader raises for a load written
    /// INSIDE a module — a failed fetch, a cycle, a policy rejection, a nested parse failure —
    /// is positioned here, at the site the current document wrote; a load written in the
    /// document keeps its own span. Part of the swappable walk context: a deferred region
    /// records the site its body was reached under and its materialization restores it.
    /// </summary>
    private SourceSpan? _importSite;
    private StateScopeStack _walkContextScopes;

    /// <summary>
    /// The loader's swappable WALK CONTEXT: the five fields a nested walk temporarily
    /// changes — the diagnostics bag (<see cref="_sink"/>), the live traversal base
    /// (<see cref="_nestedTraversalBase"/>), the active cancellation token
    /// (<see cref="_cancellationToken"/>), the import site (<see cref="_importSite"/>), and the
    /// frame's splice ledger (<see cref="_spliceLedger"/>).
    /// Constructing the scope captures the current values; the entry helper then installs
    /// the temporary ones; <see cref="Dispose"/>
    /// restores exactly the captured values — always from a <c>using</c>, so restoration
    /// runs on the ordinary return, on a structured rejection, on cancellation, and on a
    /// downloader exception alike, and no field can be left pointing at a finished walk's
    /// sink, base, token, or ledger. Scopes nest (a nested module load inside a deferred
    /// materialization): each restores what it displaced, in reverse order of entry. The
    /// default value installed nothing and restores nothing.
    ///
    /// <para>The scope also brackets the budget's live IMPORT DEPTH and the modules IN
    /// PROGRESS. A materialization scope resumes the import CHAIN its region recorded at deferral
    /// (<see cref="DeferredModuleRegion.ImportChain"/>, the module frames that enclosed the
    /// family): the budget's depth resumes at the chain's length, so the body's loads are judged,
    /// and reported, at the depth eager elaboration would use, and the chain is installed as the
    /// loader's in-progress modules (<see cref="InProgressModules"/>), so a load of a module on it
    /// is a <see cref="DiagnosticCode.LoadCycle"/> exactly as eagerly. Every other scope leaves
    /// both as they are. The walk's own module frames enter and exit inside the scope as usual,
    /// so at exit the depth must again equal the value the scope installed and the installed
    /// modules must again be exactly the chain: <see cref="Dispose"/> restores the displaced
    /// depth and the displaced in-progress modules on every exit path, and only then throws if
    /// either balance was broken.</para>
    /// </summary>
    private readonly struct WalkContextScope : IDisposable
    {
        private readonly ModuleLoader? _loader;
        private readonly DiagnosticBag _sink;
        private readonly int _nestedTraversalBase;
        private readonly CancellationToken _cancellationToken;
        private readonly SourceSpan? _importSite;
        private readonly SpliceLedger _spliceLedger;
        private readonly int _displacedImportDepth;
        private readonly int _installedImportDepth;
        private readonly InProgressModules? _displacedInProgress;
        private readonly StateScopeStack.Ticket _ticket;

        /// <summary>
        /// Captures <paramref name="loader"/>'s current walk context and, when
        /// <paramref name="resumedImportChain"/> is given (not <c>default</c>), resumes the budget's
        /// import depth at its length and installs it as the loader's in-progress modules.
        /// </summary>
        internal WalkContextScope(ModuleLoader loader, ImmutableArray<string> resumedImportChain = default)
        {
            // Built before anything is entered, so a failure here changes no state.
            var installedInProgress = resumedImportChain.IsDefault
                ? null
                : InProgressModules.ForMaterialization(resumedImportChain);
            _loader = loader;
            _sink = loader._sink;
            _nestedTraversalBase = loader._nestedTraversalBase;
            _cancellationToken = loader._cancellationToken;
            _importSite = loader._importSite;
            _spliceLedger = loader._spliceLedger;
            _ticket = loader._walkContextScopes.Enter();
            if (installedInProgress is not null)
            {
                var resumed = resumedImportChain.Length;
                try
                {
                    _displacedImportDepth = loader._budget.ResumeDepth(resumed);
                }
                catch
                {
                    loader._walkContextScopes.Exit(_ticket);
                    throw;
                }
                _installedImportDepth = resumed;
                _displacedInProgress = loader._inProgress;
                loader._inProgress = installedInProgress;
            }
            else
            {
                _displacedImportDepth = loader._budget.CurrentDepth;
                _installedImportDepth = _displacedImportDepth;
            }
        }

        public void Dispose()
        {
            if (_loader is null)
                return;

            _loader._walkContextScopes.Exit(_ticket);
            _loader._spliceLedger = _spliceLedger;
            _loader._importSite = _importSite;
            _loader._cancellationToken = _cancellationToken;
            _loader._nestedTraversalBase = _nestedTraversalBase;
            _loader._sink = _sink;
            var chainBalanced = true;
            if (_displacedInProgress is not null)
            {
                chainBalanced = _loader._inProgress.IsBalanced;
                _loader._inProgress = _displacedInProgress;
            }
            if (!_loader._budget.RestoreDepth(_installedImportDepth, _displacedImportDepth))
                throw new InvalidOperationException(
                    "Internal error: a module loader walk left an unbalanced import depth: a module frame did not exit inside its walk context.");
            if (!chainBalanced)
                throw new InvalidOperationException(
                    "Internal error: a module loader walk left an unbalanced import chain: a module frame did not leave the in-progress modules inside its walk context.");
        }
    }

    /// <summary>
    /// Enters the walk context of a deferred-region materialization
    /// (<see cref="LoadDeferredRegionAsync"/>): diagnostics go to the materialization's own
    /// bag, traversal depth is judged from the base the eager walk recorded for the
    /// region, loads inside the body are positioned at the import site the eager walk
    /// recorded for it, the import chain the eager walk recorded for it is resumed — the
    /// import depth at its length, and the chain as the modules in progress (the displaced
    /// depth and modules are restored when the scope ends) — every walk check and the
    /// downloader observe the linked token, and the body's cache-hit splices charge the
    /// materialization attempt's own ledger.
    /// </summary>
    private WalkContextScope EnterMaterializationContext(
        DiagnosticBag sink,
        int nestedTraversalBase,
        SourceSpan? importSite,
        ImmutableArray<string> importChain,
        SpliceLedger spliceLedger,
        CancellationToken cancellationToken)
    {
        if (importChain.IsDefault)
            throw new ArgumentException("A materialization resumes its region's recorded import chain.", nameof(importChain));

        var scope = new WalkContextScope(this, importChain);
        _sink = sink;
        _nestedTraversalBase = nestedTraversalBase;
        _importSite = importSite;
        _cancellationToken = cancellationToken;
        _spliceLedger = spliceLedger;
        return scope;
    }

    /// <summary>
    /// Enters the walk context of a fetched nested module's elaboration: the live
    /// traversal base and the import site change (every load written inside the module is
    /// positioned at the site the current document wrote for it), and the module's own
    /// cache-hit splices charge its own ledger; the bag and the token stay those of the
    /// enclosing walk.
    /// </summary>
    private WalkContextScope EnterNestedTraversal(int nestedTraversalBase, SourceSpan? importSite, SpliceLedger spliceLedger)
    {
        var scope = new WalkContextScope(this);
        _nestedTraversalBase = nestedTraversalBase;
        _importSite = importSite;
        _spliceLedger = spliceLedger;
        return scope;
    }

    /// <summary>Run-local state exposed internally for cleanup-invariant regression tests.</summary>
    internal int InProgressModuleCount => _inProgress.Count;

    /// <summary>
    /// The modules in progress, outermost first (the chain a region deferred now would record),
    /// exposed internally for scope-restoration regression tests; never a decision input.
    /// </summary>
    internal ImmutableArray<string> InProgressChain => _inProgress.Snapshot();

    /// <summary>
    /// Module URLs the deferred load-cycle check (<see cref="RefusesCycleClosingSplice"/>) has
    /// visited over this loader's lifetime: a test-observable work count, never a decision input.
    /// </summary>
    internal long LoadCycleReachVisits { get; private set; }

    /// <summary>
    /// The run's source-processing budget exposed internally for accounting regression tests
    /// (aggregate source, module downloads, live and peak import depth); never a decision input.
    /// </summary>
    internal SourceProcessingBudget SourceBudget => _budget;

    /// <summary>Run-local state exposed internally for cache-commit regression tests.</summary>
    internal int CachedModuleCount => _cache.Count;

    /// <summary>
    /// The walk context (<see cref="WalkContextScope"/>) exposed internally for scope-restoration
    /// regression tests: the sink by identity, the live traversal base, the active token, the
    /// import site, and the splice ledger by identity.
    /// </summary>
    internal (object Sink, int NestedTraversalBase, CancellationToken CancellationToken, SourceSpan? ImportSite, object SpliceLedger) WalkContext
        => (_sink, _nestedTraversalBase, _cancellationToken, _importSite, _spliceLedger);

    /// <summary>
    /// A fresh diagnostic bag for one demand-time materialization of a region this loader
    /// deferred, bounded by the run's configured diagnostic count: each materialization is its
    /// own operation with its own list (see <see cref="SourceProcessingBudget.CreateDiagnosticBag"/>).
    /// </summary>
    internal DiagnosticBag CreateDiagnosticBag() => _budget.CreateDiagnosticBag();
    internal SourceProcessingLimits ProcessingLimits => _budget.Limits;

    /// <summary>
    /// Creates a new ModuleLoader.
    /// </summary>
    /// <param name="diagnostics">The operation's diagnostic bag, shared with the parser.</param>
    /// <param name="downloadCode">
    /// Required host-supplied asynchronous code fetcher: URL and the configured
    /// <paramref name="sourceProcessingCancellationToken"/> → source text. A host with the
    /// source already in memory returns <c>ValueTask.FromResult(text)</c> and the whole
    /// elaboration completes synchronously. The loader owns no transport of its own —
    /// there is no default downloader, so all fetch behavior, including any redirect
    /// policy, belongs to this delegate.
    /// </param>
    /// <param name="allowedHosts">
    /// Set of allowed hosts (exact match or subdomain, compared in canonical IDNA form — see
    /// <see cref="ModuleLoadTarget"/>). Defaults to katlang.org only. The public options
    /// boundary (<see cref="FrontEndPipeline.NormalizeAllowedHosts"/>) trims entries and rejects
    /// blank ones before a loader exists; a blank or otherwise unusable entry that reaches a
    /// directly constructed loader admits nothing (<see cref="ModuleLoadTarget.AllowedHosts"/>).
    /// </param>
    /// <param name="sourceProcessingCancellationToken">
    /// Host cancellation for module fetching, parsing, and recursive module elaboration. The token
    /// is passed unchanged to <paramref name="downloadCode"/>. It does not apply to evaluator
    /// computation performed after elaboration.
    /// </param>
    /// <remarks>
    /// One loader instance is one module-elaboration scope: its cache and default budget are shared
    /// by every <see cref="ElaborateAsync"/> call on that instance. Because this AST-based
    /// constructor does not receive the original main-source text, its aggregate budget covers
    /// imported module source only. Normal parse/run entry points create an internal loader with
    /// the main source already charged.
    /// <para>An <see cref="OperationCanceledException"/> is propagated only when
    /// <paramref name="sourceProcessingCancellationToken"/> has been cancelled, and carries that
    /// exact token even if the downloader faulted with a different cancellation token. Downloader
    /// cancellation or timeout while the host token is not cancelled is reported as the ordinary
    /// <c>load: failed to fetch</c> diagnostic.</para>
    /// </remarks>
    public ModuleLoader(
        DiagnosticBag diagnostics,
        Func<string, CancellationToken, ValueTask<string>> downloadCode,
        IEnumerable<string>? allowedHosts = null,
        CancellationToken sourceProcessingCancellationToken = default)
        : this(
            diagnostics,
            downloadCode,
            allowedHosts,
            budget: null,
            sourceProcessingCancellationToken)
    {
    }

    /// <summary>
    /// Front-end entry point that threads the run-scoped <see cref="SourceProcessingBudget"/> so
    /// import depth, distinct-module count, and aggregate source are accounted across the whole run.
    /// The AST-based convenience constructor above delegates here with a fresh default budget, so a
    /// directly-constructed loader still enforces the always-active ceilings.
    /// </summary>
    internal ModuleLoader(
        DiagnosticBag diagnostics,
        Func<string, CancellationToken, ValueTask<string>> downloadCode,
        IEnumerable<string>? allowedHosts,
        SourceProcessingBudget? budget,
        CancellationToken sourceProcessingCancellationToken)
    {
        // No transport is ever substituted: a loader without a real downloader cannot
        // exist, so no module-loading network request can originate from KatLang itself.
        ArgumentNullException.ThrowIfNull(downloadCode);

        _sink = diagnostics;
        _downloadCode = downloadCode;
        _sourceProcessingCancellationToken = sourceProcessingCancellationToken;
        _cancellationToken = sourceProcessingCancellationToken;
        _allowedHosts = ModuleLoadTarget.AllowedHosts.From(allowedHosts);
        _budget = budget ?? new SourceProcessingBudget(null);
    }

    // ── Loader entry points ──────────────────────────────────────────────────

    /// <summary>
    /// Processes the entire AST, resolving all load calls, awaiting each module download.
    /// Returns a new AST with load calls replaced by algorithm-expression nodes.
    /// An incomplete download genuinely suspends the elaboration; it resumes at the same
    /// logical point when the download completes, and the downloader is invoked at most once
    /// per distinct successful module URL per loader instance.
    ///
    /// <para><b>Host-AST contract:</b> the root may be a preconstructed (host-built)
    /// AST. A non-recursive structural preflight runs BEFORE this pass's recursive
    /// traversal: a tree deeper than the raw-syntax structural cap (which every
    /// parsed module already satisfies, and which the synchronous walk was measured
    /// to survive with a ≥2x stack margin on the documented 1 MiB thread baseline —
    /// see <see cref="MaxTraversalDepth"/>), or a cyclic node graph, is rejected with
    /// one structured diagnostic and a placeholder root instead of being walked at
    /// process-terminating risk. Nested module loads are additionally bounded
    /// CUMULATIVELY: a load site's own traversal depth counts against the same
    /// ceiling for the module it loads, so stacked nested loads cannot multiply past
    /// the measured envelope. As a final fail-safe, both walks probe the runtime's
    /// stack reserve at every level (<see cref="FrontEndStack.Ensure"/>): a
    /// host-built composition that outgrows the actual thread stack despite the
    /// structural gates is rejected with a structured diagnostic, never a process
    /// crash.</para>
    ///
    /// <para><b>Shared subtrees (acyclic DAGs) are legal and DAG-safe:</b> the pre-scan
    /// and both rewrite walks are reference-identity memoized per elaboration, so work is
    /// bounded by distinct reachable (node, context) states for load-free regions and distinct
    /// reachable (node, context, live-depth) states on load-bearing spines — never by blindly
    /// expanding every root-to-node path. Rewritten output preserves the input's sharing whenever
    /// its rewrite context is the same. A load call node referenced several times at the same
    /// context and live depth is ONE load site (processed, budget-charged, diagnosed, and spliced
    /// once). LoadContext or
    /// near-ceiling live-depth differences intentionally split the rewrite because they can change
    /// validity; two distinct load nodes likewise remain two sites even when they name the same URL
    /// (which the per-URL module cache already downloads only once).</para>
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// The configured source-processing token was cancelled. Delivered through the returned
    /// task once the elaboration has started awaiting.
    /// </exception>
    public async ValueTask<Algorithm> ElaborateAsync(Algorithm root)
    {
        ThrowIfCancellationRequested();
        _refusedLoads = new(ReferenceEqualityComparer.Instance);
        // The root walk is one frame: its cache-hit splices charge this ledger, released if
        // observed cancellation abandons the walk (see SpliceLedger).
        var rootLedger = new SpliceLedger();
        var enclosingLedger = _spliceLedger;
        _spliceLedger = rootLedger;
        try
        {
            // Structural safety boundary for this recursive consumer: checked iteratively
            // before any recursive frame, cycle-aware, judging shared subtrees by their
            // longest path. Trees the front-end pipeline hands in are ParseSyntax-gated to
            // the same cap and always pass unchanged.
            if (AstStructuralPreflight.Check(
                    root,
                    MaxTraversalDepth,
                    AstConsumerProfile.FullyRecursive) is { } structuralRejection)
            {
                ReportSourceProcessingDiagnostic(AstStructuralPreflight.ToParseDiagnostic(
                    structuralRejection, MaxTraversalDepth));
                return new Algorithm.User(null, [], [], [], []);
            }

            Algorithm elaborated;
            try
            {
                MarkLoadBearing(root);
                elaborated = await RouteAlgorithmAsync(root, LoadContext.TopLevel, depth: 1).ConfigureAwait(false);
            }
            catch (FrontEndStackExhaustedException)
            {
                // The reserve backstop fired mid-walk: the composition outgrew the actual
                // thread stack despite the structural gates (for example a host thread
                // smaller than the documented 1 MiB envelope). Budget frames unwound
                // through their finally blocks; report one structured diagnostic and the
                // established placeholder root.
                ReportSourceProcessingDiagnostic(
                    SourceProcessingDiagnostics.ModuleElaborationStackExhausted(MaxTraversalDepth));
                return new Algorithm.User(null, [], [], [], []);
            }

            ThrowIfCancellationRequested();

            // Cache hits deliberately skip fetch, parse, and recursive loader traversal,
            // but a module cached at a shallow site may later be spliced under a much
            // deeper path. Re-check the FINISHED composition before this public boundary
            // returns it. The front-end pipeline repeats the same gate before its own
            // recursive load-invariant walk; this local check also protects callers that
            // use ModuleLoader directly.
            if (AstStructuralPreflight.Check(
                    elaborated,
                    MaxTraversalDepth,
                    AstConsumerProfile.FullyRecursive) is { } compositionRejection)
            {
                ReportSourceProcessingDiagnostic(AstStructuralPreflight.ToParseDiagnostic(
                    compositionRejection, MaxTraversalDepth));
                return new Algorithm.User(null, [], [], [], []);
            }

            return elaborated;
        }
        catch (OperationCanceledException) when (IsCancellationRequested)
        {
            // The abandoned walk keeps no splice: release what its own splices charged.
            _budget.RollbackAggregate(rootLedger.Charged);
            throw;
        }
        finally
        {
            _spliceLedger = enclosingLedger;
            _placeholderBlocks = null;
            _loadBearing.Clear();
            Array.Clear(_exprWalkMemos);
            Array.Clear(_algorithmWalkMemos);
            Array.Clear(_loadBearingExprWalkMemos);
            Array.Clear(_loadBearingAlgorithmWalkMemos);
        }
    }

    // ── Context tracking ────────────────────────────────────────────────────

    /// <summary>
    /// Tracks where a load call appears to enforce position restrictions.
    /// </summary>
    internal enum LoadContext
    {
        /// <summary>Top-level algorithm body.</summary>
        TopLevel,
        /// <summary>Right-hand side of a property definition (allowed).</summary>
        PropertyDef,
        /// <summary>Inside an Open list (allowed).</summary>
        OpenList,
        /// <summary>Inside a runtime expression (NOT allowed).</summary>
        RuntimeExpr,
    }

    // ── Load-bearing spine marking and routing ──────────────────────────────

    /// <summary>
    /// One linear pre-scan over <paramref name="root"/> that marks every node from
    /// which the rewrite walk can reach an unresolved load call (the load call itself
    /// plus its whole root-path). Marking stops upward at the first already-marked
    /// node — full-path marking makes "marked" upward-closed — so total marking work
    /// stays proportional to the marked spine. The scan's reach is a superset of the
    /// rewrite walk's reach (it is an <see cref="AstWalker"/>, which additionally
    /// visits patterns and stored fallback identities the rewrite walk leaves
    /// untouched, and it descends every conditional branch body while the rewrite
    /// walks defer load-bearing ones), so an UNMARKED node is proof its subtree
    /// elaborates without ever needing to await, and a MARKED branch body is exactly
    /// one that <see cref="DeferOrKeepBranches"/> must defer.
    ///
    /// <para><b>DAG-safety:</b> the scan is reference-identity memoized per call. A
    /// completed node's marked-ness is exactly "its subtree reaches a load", so a
    /// later reach of the same node object descends nothing: it marks the CURRENT
    /// root-path (stopping at the first already-marked ancestor) when the node is
    /// marked, and skips otherwise — every node from which a load is reachable still
    /// ends up marked, with total work bounded by the distinct nodes and edges rather
    /// than the number of root-to-node paths.</para>
    /// </summary>
    private void MarkLoadBearing(Algorithm root)
    {
        var marker = new LoadBearingMarker(_loadBearing, TraversalObservations, loads: null);
        marker.VisitAlgorithm(root);
        _placeholderBlocks = marker.HasSharedChildren && _loadBearing.Contains(root)
            ? PlaceholderOpenBlocks.Find(root, _loadBearing, _cancellationToken) : null;
    }

    /// <summary>
    /// <see cref="MarkLoadBearing"/> for a fetched module's import view, which also returns the
    /// module's STATIC LOAD TARGETS (<see cref="CachedModule.LoadTargets"/>): the canonical URL of
    /// every load written in the module's text — each load call the scan meets, eager or inside a
    /// deferred branch, at any position — once each. The scan already reaches every load (it
    /// descends the branch bodies the walks defer), so this costs no second traversal. The
    /// canonicalization is side-effect free: the written target (<see cref="WrittenLoadUrl"/>)
    /// passes the ONE admission check (<see cref="ModuleLoadTarget.TryAdmit"/>) without a
    /// diagnostic, a downloader call, or a budget charge, and a target that has no literal URL or
    /// fails admission contributes no edge (no load of it can ever be made).
    /// </summary>
    private ImmutableArray<string> MarkLoadBearingModule(Algorithm moduleRoot)
    {
        var loads = new List<Expr>();
        new LoadBearingMarker(_loadBearing, TraversalObservations, loads).VisitAlgorithm(moduleRoot);
        if (loads.Count == 0)
            return [];

        var targets = ImmutableArray.CreateBuilder<string>();
        var written = new HashSet<string>(StringComparer.Ordinal);
        var canonical = new HashSet<string>(StringComparer.Ordinal);
        foreach (var load in loads)
        {
            if (load.TryGetUnresolvedLoadArguments(out var args)
                && WrittenLoadUrl(args) is { } url
                && written.Add(url)
                && ModuleLoadTarget.TryAdmit(url, _allowedHosts, out var moduleUrl, out _)
                && canonical.Add(moduleUrl))
            {
                targets.Add(moduleUrl);
            }
        }

        return targets.ToImmutable();
    }

    private sealed class LoadBearingMarker(
        HashSet<object> marked,
        FrontEndTraversalObservations? observations,
        List<Expr>? loads) : AstWalker
    {
        private readonly List<object> _path = [];
        internal bool HasSharedChildren { get; private set; }

        // Completion-marked visited set: a node is added only after its subtree scan
        // finished, so its marked-ness is final whenever a later reach consults it
        // (the graph is acyclic — preflight-gated — so a re-reach during the node's
        // own scan is impossible).
        private readonly HashSet<object> _visited = new(ReferenceEqualityComparer.Instance);

        protected override bool VisitsExplicitParameterDeclarations => false;

        // SHARED-DAG RULE (AstWalker audit): this walker reads nothing from a clause head — it
        // overrides no binder hook, and a pattern holds no expression or algorithm — so the base
        // per-path head walk is skipped; a host-built head sharing nested groups costs nothing here.
        public override void VisitPattern(Pattern pattern) { }

        public override void VisitAlgorithm(Algorithm algorithm)
        {
            // The scan recurses the same depths the walks do (small walker frames,
            // preflight-gated), so it carries the same reserve backstop — on a host
            // thread below the documented envelope the scan must fail structured,
            // not by overflowing before the walk even starts.
            FrontEndStack.Ensure();
            if (_visited.Contains(algorithm))
            {
                HasSharedChildren = true;
                if (marked.Contains(algorithm))
                    MarkCurrentPath();
                return;
            }

            observations?.RecordLoaderMarkerExpansion();
            _path.Add(algorithm);
            try
            {
                base.VisitAlgorithm(algorithm);
            }
            finally
            {
                _path.RemoveAt(_path.Count - 1);
            }

            _visited.Add(algorithm);
        }

        public override void VisitExpr(Expr expr)
        {
            FrontEndStack.Ensure();
            if (_visited.Contains(expr))
            {
                HasSharedChildren |= AstTraversalDagSafety.HasTraversableExprChildren(expr);
                if (marked.Contains(expr))
                    MarkCurrentPath();
                return;
            }

            if (expr.TryGetUnresolvedLoadArguments(out _))
            {
                // Mark the load call and its live root-path; elaboration replaces the
                // whole call, so its argument slots are never walked. The upward stop
                // at the first already-marked node keeps repeated loads cheap.
                marked.Add(expr);
                MarkCurrentPath();
                _visited.Add(expr);
                loads?.Add(expr);
                return;
            }

            observations?.RecordLoaderMarkerExpansion();
            _path.Add(expr);
            try
            {
                base.VisitExpr(expr);
            }
            finally
            {
                _path.RemoveAt(_path.Count - 1);
            }

            _visited.Add(expr);
        }

        private void MarkCurrentPath()
        {
            for (var i = _path.Count - 1; i >= 0; i--)
            {
                if (!marked.Add(_path[i]))
                    break;
            }
        }
    }

    /// <summary>
    /// Routes one child algorithm: a load-bearing subtree continues through the async
    /// twin (it may need to await a download), anything else takes the calibrated
    /// synchronous walk and completes inline.
    /// </summary>
    private ValueTask<Algorithm> RouteAlgorithmAsync(Algorithm alg, LoadContext context, int depth)
        => _loadBearing.Contains(alg)
            // Clause families dispatch HERE, before any state machine is entered, to their
            // own twin: the ordinary-body twin keeps exactly its calibrated await sites and
            // frame, and a family level still costs one state-machine frame.
            ? alg is Algorithm.Conditional conditional
                ? ProcessConditionalAlgorithmAsync(conditional, context, depth)
                : ProcessAlgorithmAsync(alg, context, depth)
            : new ValueTask<Algorithm>(ProcessAlgorithm(alg, context, depth));

    /// <summary>MIRROR OF <see cref="RouteAlgorithmAsync"/> for expression children.</summary>
    private ValueTask<Expr> RouteExprAsync(Expr expr, LoadContext context, int depth)
        => _loadBearing.Contains(expr)
            ? ProcessExprAsync(expr, context, depth)
            : new ValueTask<Expr>(ProcessExpr(expr, context, depth));

    // ── Algorithm processing (synchronous walk: load-free subtrees) ──────────

    // The `depth` parameter mirrors the structural preflight's counting exactly (every
    // Expr/Algorithm node is one level; Property is a pass-through membrane), so the
    // cumulative nested-load guard in FetchAndSpliceAsync can judge the LIVE traversal
    // stack — parent frames plus the nested module's own depth — against the measured
    // ceiling. Frame-local by construction: no cleanup is needed on unwind.
    //
    // DAG-safety memo checks live INSIDE this frame (and the twins'), never in a wrapper:
    // an extra method (or async state machine) per recursion level would change the
    // calibrated one-frame-per-level stack shape this walk's measured envelope rests on.
    private Algorithm ProcessAlgorithm(Algorithm alg, LoadContext context, int depth)
    {
        FrontEndStack.Ensure();
        ThrowIfCancellationRequested();

        if (alg is Algorithm.Builtin) return alg;

        var memo = _algorithmWalkMemos[(int)context] ??= new(ReferenceEqualityComparer.Instance);
        if (memo.TryGetValue(alg, out var memoized))
            return memoized;

        TraversalObservations?.RecordLoaderWalkExpansion();

        Algorithm result;
        if (alg is Algorithm.Conditional conditional)
        {
            // A clause family (B2c): its family-owned open list (host trees only — parsed
            // families keep their opens on the branch bodies) is SHARED by every alternative
            // and is processed eagerly like any open list, while each alternative branch body
            // is a deferred module-elaboration region — see DeferOrKeepBranches. On this
            // synchronous walk the family is load-free, so every branch is simply kept.
            var newFamilyOpens = new List<Expr>(conditional.Opens.Count);
            foreach (var open in conditional.Opens)
                newFamilyOpens.Add(ProcessExpr(open, LoadContext.OpenList, depth + 1));

            result = conditional with
            {
                Opens = newFamilyOpens,
                Branches = DeferOrKeepBranches(conditional, context, depth),
            };
        }
        else if (alg is Algorithm.User user)
        {
            var newOpens = new List<Expr>(user.Opens.Count);
            foreach (var open in user.Opens)
                newOpens.Add(ProcessExpr(open, LoadContext.OpenList, depth + 1));

            var newProperties = new List<Property>(user.Properties.Count);
            foreach (var prop in user.Properties)
            {
                var processedValue = ProcessAlgorithm(prop.Value, LoadContext.PropertyDef, depth + 1);
                // The one definition-body rule of both walks. It never merges here: this walk
                // sees only load-free subtrees (a directive body is load-bearing and routes to
                // the async twin), so every written body, `P = { { ... } }` included, is kept.
                processedValue = MergeLoadDirectiveBody(prop.Value, processedValue);
                newProperties.Add(prop.WithValue(processedValue));
            }

            var newOutput = new List<Expr>(user.Output.Count);
            foreach (var expr in user.Output)
            {
                // In a property definition or open list body, output is allowed for load
                // At top-level, output is runtime
                var outputCtx = context is LoadContext.PropertyDef or LoadContext.OpenList
                    ? LoadContext.PropertyDef
                    : LoadContext.RuntimeExpr;
                newOutput.Add(ProcessExpr(expr, outputCtx, depth + 1));
            }

            result = user with
            {
                Opens = newOpens,
                Properties = newProperties,
                Output = newOutput,
            };
        }
        else
        {
            // The closed hierarchy has exactly three variants and the builtin returned above.
            throw new InvalidOperationException($"Unhandled algorithm variant: {alg.GetType().Name}");
        }

        memo[alg] = result;
        return result;
    }

    /// <summary>
    /// MIRROR OF the ordinary-body part of <see cref="ProcessAlgorithm"/> — keep in
    /// lock-step (clause families: <see cref="ProcessConditionalAlgorithmAsync"/>). Runs
    /// only on load-bearing spines (see <see cref="RouteAlgorithmAsync"/>); each child
    /// routes back to the synchronous walk the moment its subtree is load-free. The memo
    /// entry is stored only after the (possibly suspending) processing fully completed,
    /// from INSIDE this one state machine — no wrapper frame may join the recursion spine.
    /// </summary>
    private async ValueTask<Algorithm> ProcessAlgorithmAsync(Algorithm alg, LoadContext context, int depth)
    {
        FrontEndStack.Ensure();
        ThrowIfCancellationRequested();

        if (alg is Algorithm.Builtin) return alg;

        if (alg is not Algorithm.User user)
        {
            // Unreachable by construction: RouteAlgorithmAsync dispatches families to their
            // own twin (the builtin returned above). Fail loudly rather than rewrite a family
            // through the ordinary-body accessors, which are empty for it (the original
            // traversal gap).
            throw new InvalidOperationException(
                "Internal error: the ordinary-body async module-elaboration walk reached a clause family. " +
                "Families route through ProcessConditionalAlgorithmAsync.");
        }

        var memo = _loadBearingAlgorithmWalkMemos[(int)context] ??=
            new(ReferenceEqualityComparer.Instance);
        if (!memo.TryGetValue(alg, out var rewritesByDepth))
        {
            rewritesByDepth = [];
            memo[alg] = rewritesByDepth;
        }

        var effectiveDepth = checked(_nestedTraversalBase + depth);
        if (rewritesByDepth.TryGetValue(effectiveDepth, out var memoized))
            return memoized;

        TraversalObservations?.RecordLoaderWalkExpansion();

        var newOpens = new List<Expr>(user.Opens.Count);
        foreach (var open in user.Opens)
            newOpens.Add(await RouteExprAsync(open, LoadContext.OpenList, depth + 1).ConfigureAwait(false));

        var newProperties = new List<Property>(user.Properties.Count);
        foreach (var prop in user.Properties)
        {
            var processedValue = await RouteAlgorithmAsync(prop.Value, LoadContext.PropertyDef, depth + 1).ConfigureAwait(false);
            // The one definition-body rule, exactly as in the synchronous walk: only a body
            // WRITTEN as exactly one load directive becomes the module spliced for it.
            processedValue = MergeLoadDirectiveBody(prop.Value, processedValue);
            newProperties.Add(prop.WithValue(processedValue));
        }

        var newOutput = new List<Expr>(user.Output.Count);
        foreach (var expr in user.Output)
        {
            var outputCtx = context is LoadContext.PropertyDef or LoadContext.OpenList
                ? LoadContext.PropertyDef
                : LoadContext.RuntimeExpr;
            newOutput.Add(await RouteExprAsync(expr, outputCtx, depth + 1).ConfigureAwait(false));
        }

        var result = user with
        {
            Opens = newOpens,
            Properties = newProperties,
            Output = newOutput,
        };

        rewritesByDepth[effectiveDepth] = result;
        return result;
    }

    /// <summary>
    /// MIRROR OF the clause-family arm of <see cref="ProcessAlgorithm"/> — keep in lock-step.
    /// A separate twin rather than an arm inside <see cref="ProcessAlgorithmAsync"/> so the
    /// ordinary-body twin keeps exactly its calibrated await sites and frame; a family level
    /// still costs one state-machine frame because <see cref="RouteAlgorithmAsync"/> dispatches
    /// here before any state machine is entered. Same memo discipline as the ordinary twin:
    /// keyed by context and effective live depth, stored only after completion. Only the
    /// family-owned opens can await here: branch bodies are deferred, never descended
    /// (<see cref="DeferOrKeepBranches"/>).
    /// </summary>
    private async ValueTask<Algorithm> ProcessConditionalAlgorithmAsync(
        Algorithm.Conditional conditional, LoadContext context, int depth)
    {
        FrontEndStack.Ensure();
        ThrowIfCancellationRequested();

        var memo = _loadBearingAlgorithmWalkMemos[(int)context] ??=
            new(ReferenceEqualityComparer.Instance);
        if (!memo.TryGetValue(conditional, out var rewritesByDepth))
        {
            rewritesByDepth = [];
            memo[conditional] = rewritesByDepth;
        }

        var effectiveDepth = checked(_nestedTraversalBase + depth);
        if (rewritesByDepth.TryGetValue(effectiveDepth, out var memoized))
            return memoized;

        TraversalObservations?.RecordLoaderWalkExpansion();

        var newFamilyOpens = new List<Expr>(conditional.Opens.Count);
        foreach (var open in conditional.Opens)
            newFamilyOpens.Add(await RouteExprAsync(open, LoadContext.OpenList, depth + 1).ConfigureAwait(false));

        var result = conditional with
        {
            Opens = newFamilyOpens,
            Branches = DeferOrKeepBranches(conditional, context, depth),
        };
        rewritesByDepth[effectiveDepth] = result;
        return result;
    }

    /// <summary>
    /// MOD-07's definition-body rule, the ONE place module elaboration changes a written
    /// definition's shape: a body without parameters, an explicit parameter list, declarations
    /// or opens, whose sole WRITTEN row is a
    /// <c>load</c> directive — <c>P = load(u)</c>, and therefore <c>P = { load(u) }</c>, which
    /// the parser's one definition-body merge (SYN-05) already made the same body — IS the
    /// module the directive was replaced by, exactly as the parser makes <c>P = { module text }</c>
    /// the block itself. <paramref name="written"/> is the definition's body as the walk received
    /// it; <paramref name="elaborated"/> is that body after the walk.
    /// <para>
    /// The decision reads what was WRITTEN (the directive), never the elaborated shape alone
    /// (PV-02): a written <c>P = { { ... } }</c> — whose single row is an ordinary block, load-free
    /// or not, in the document or inside module text — was already merged once by the parser,
    /// and merging it again because it LOOKS like a spliced module made merely configuring a
    /// downloader change the members, signatures, and values of load-free source. Every other
    /// body is returned as elaborated: a refused directive (kept as written, so its row is no
    /// block), a deconstruction source (its right-hand side keeps its written boundary), and a
    /// parameterized definition (<c>F(y) = load(u)</c> keeps the module as one nested block
    /// output) behave exactly as before.
    /// </para>
    /// </summary>
    private static Algorithm MergeLoadDirectiveBody(Algorithm written, Algorithm elaborated)
        => IsModuleHolderDefinition(written)
            && elaborated is Algorithm.User { Output: [Expr.AlgorithmExpr(var module)] }
                ? module
                : elaborated;

    /// <summary>Whether a property body would become the module if its written directive were fulfilled.</summary>
    internal static bool IsModuleHolderDefinition(Algorithm body)
        => body is Algorithm.User
            {
                IsAssignmentDeconstructionSource: false,
                HasExplicitParameterList: false,
                ParameterPatterns.Count: 0,
                Opens.Count: 0,
                Properties.Count: 0,
                Output: [var writtenRow],
            }
            && writtenRow.TryGetUnresolvedLoadArguments(out _);

    // ── B2c: deferred module regions ────────────────────────────────────────

    /// <summary>
    /// The ONE owner of branch-lazy module loading's initial-elaboration rule, shared by both
    /// family walks. A branch body that the load-bearing pre-scan proved to contain no
    /// unresolved load is kept exactly as written (there is nothing to elaborate and the eager
    /// front end elaborates it in full). A LOAD-BEARING branch body is not descended: it
    /// becomes a deferred module-elaboration region — nothing under it is fetched, parsed,
    /// elaborated, or budget-charged until evaluation selects that branch — represented in
    /// the output tree by a fresh placeholder object (a shallow clone of the raw body, so the
    /// family keeps its written branch shape and output arity) that CARRIES its region
    /// (<see cref="Algorithm.DeferredRegion"/>) with this walk's context: the family's load
    /// context (the body inherits it exactly as eager elaboration would), the body's counted
    /// depth (<c>CondBranch</c> is a depth membrane, so one level below the family), the
    /// live traversal base, the import site, and the live IMPORT CHAIN: the canonical URLs of the
    /// module frames enclosing the family, outermost first, whose length is the live import
    /// depth (asserted, <see cref="CurrentImportChain"/>), so the branch's loads are later
    /// judged, and reported, at the depth eager elaboration would use, and refused as a
    /// <see cref="DiagnosticCode.LoadCycle"/> when they close a cycle through those modules. A
    /// deferral made during a materialization records the resumed chain plus the module frames
    /// entered since, so nested deferrals accumulate. A fresh placeholder per branch OCCURRENCE
    /// keeps regions distinct even when host branches share one raw body object (the clones
    /// share that body's declaration identity; region identity is the placeholder's own). A
    /// body that is itself a placeholder of an earlier elaboration is deferred over its
    /// region-free copy, so the earlier region can never surface through a materialization of
    /// this one.
    /// </summary>
    private IReadOnlyList<CondBranch> DeferOrKeepBranches(Algorithm.Conditional conditional, LoadContext context, int depth)
    {
        var branches = new List<CondBranch>(conditional.Branches.Count);
        foreach (var branch in conditional.Branches)
        {
            if (!_loadBearing.Contains(branch.Body))
            {
                branches.Add(branch);
                continue;
            }

            var rawBody = branch.Body.DeferredRegion is null ? branch.Body : branch.Body with { DeferredRegion = null };
            var placeholder = (_placeholderBlocks?.View(branch.Body) ?? rawBody) with
            {
                DeferredRegion = new DeferredModuleRegion(
                    this, rawBody, context, depth + 1, _nestedTraversalBase, _importSite, CurrentImportChain()),
            };
            DeferredRegionCount++;
            ReportFixedDirectiveForms(rawBody, context);
            branches.Add(branch with { Body = placeholder });
        }

        return branches;
    }

    /// <summary>
    /// THE FIXED DIRECTIVE VERDICTS OF A DEFERRED BRANCH (MOD-10, owner decision of 2026-12-14, option (c)). A directive of
    /// the branch's written text, a nested clause's included, that stands in a runtime position or whose argument is not
    /// one URL literal is refused whatever the branch's modules hold: it is reported when the branch is deferred, with the
    /// diagnostic its processing gives when the branch is selected (<see cref="ProcessLoadAsync"/>,
    /// <see cref="ExtractLoadUrl"/>), at this place of the walk, so before the diagnostics of every later pass. The walk
    /// passes the load context on as the elaborating walks do (<see cref="ProcessAlgorithm"/>, <see cref="ProcessExpr"/>
    /// and their twins), never enters a directive's arguments, and fetches, admits and charges nothing: a target's policy
    /// (<see cref="ModuleLoadTarget"/>), a cycle and every limit are host admission and acquisition, which the branch meets
    /// only when it is selected. Iterative, and each node is read once per load context, as the walks' memos read it.
    /// </summary>
    private void ReportFixedDirectiveForms(Algorithm body, LoadContext context)
    {
        // One set per load context, by reference, as the walks' memos are kept.
        var visited = new HashSet<object>?[4];
        var pending = new Stack<(object Node, LoadContext Context)>();
        var children = new List<(object Node, LoadContext Context)>();
        pending.Push((body, context));
        while (pending.TryPop(out var entry))
        {
            ThrowIfCancellationRequested();
            var (node, at) = entry;
            if (!(visited[(int)at] ??= new(ReferenceEqualityComparer.Instance)).Add(node)) continue;
            if (node is Expr load && load.TryGetUnresolvedLoadArguments(out var args))
            {
                ExtractLoadUrl(args, at, load.Span ?? _importSite);
                continue;
            }

            children.Clear();
            switch (node)
            {
                case Algorithm.Conditional conditional:
                    foreach (var open in conditional.Opens) children.Add((open, LoadContext.OpenList));
                    foreach (var branch in conditional.Branches) children.Add((branch.Body, at));
                    break;
                case Algorithm.User user:
                    foreach (var open in user.Opens) children.Add((open, LoadContext.OpenList));
                    foreach (var property in user.Properties) children.Add((property.Value, LoadContext.PropertyDef));
                    var rows = at is LoadContext.PropertyDef or LoadContext.OpenList ? LoadContext.PropertyDef : LoadContext.RuntimeExpr;
                    foreach (var row in user.Output) children.Add((row, rows));
                    break;
                case Expr.Call call:
                    children.Add((call.Function, LoadContext.RuntimeExpr));
                    foreach (var argument in call.Args) children.Add((argument, LoadContext.RuntimeExpr));
                    break;
                case Expr.AlgorithmExpr block:
                    children.Add((block.Algorithm, at));
                    break;
                case Expr.Capture capture:
                    foreach (var row in capture.Body) children.Add((row, at));
                    break;
                case Expr.Binary binary:
                    children.Add((binary.Left, LoadContext.RuntimeExpr));
                    children.Add((binary.Right, LoadContext.RuntimeExpr));
                    break;
                case Expr.Comparison comparison:
                    children.Add((comparison.First, LoadContext.RuntimeExpr));
                    foreach (var link in comparison.Links) children.Add((link.Operand, LoadContext.RuntimeExpr));
                    break;
                case Expr.Unary unary:
                    children.Add((unary.Operand, LoadContext.RuntimeExpr));
                    break;
                case Expr.Index index:
                    children.Add((index.Target, LoadContext.RuntimeExpr));
                    foreach (var selector in index.Selectors) children.Add((selector, LoadContext.RuntimeExpr));
                    break;
                case Expr.SequenceSpread spread:
                    children.Add((spread.Operand, at));
                    break;
                case Expr.SequenceConstruct construct:
                    children.Add((construct.Left, at));
                    children.Add((construct.Right, at));
                    break;
                case Expr.ListLiteral list:
                    foreach (var item in list.Items) children.Add((item, at));
                    break;
                case Expr.DotCall dotCall:
                    children.Add((dotCall.Target, dotCall.Args is null ? at : LoadContext.RuntimeExpr));
                    if (dotCall.Args is { } dotArgs)
                        foreach (var argument in dotArgs) children.Add((argument, LoadContext.RuntimeExpr));
                    break;
                case Expr.Grace grace:
                    children.Add((grace.Inner, at));
                    break;
                case Expr.Resolve or Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral
                    or Expr.EmptySequence or Expr.NativeCall or Algorithm.Builtin:
                    break;
                default:
                    throw new InvalidOperationException($"Unhandled node in {nameof(ReportFixedDirectiveForms)}: {node.GetType().Name}.");
            }

            // In the walks' order: the first child is read first.
            for (var index = children.Count - 1; index >= 0; index--) pending.Push(children[index]);
        }
    }

    /// <summary>
    /// The import chain a region deferred at the walk's current position records: the modules in
    /// progress, outermost first (<see cref="InProgressModules.Snapshot"/>; one shared array until
    /// the chain next changes). The CHAIN IS EXACT: each module on it was in progress while the
    /// next one was spliced into it, so the view of each contains the region, and a body that
    /// reaches any of them reaches the region itself. Its length is the live import depth by
    /// construction — every module frame enters the budget's depth and the chain together, and a
    /// materialization resumes both from one chain — which is why the region derives
    /// <see cref="DeferredModuleRegion.ImportDepth"/> from it; this asserts the agreement.
    /// </summary>
    private ImmutableArray<string> CurrentImportChain()
    {
        var chain = _inProgress.Snapshot();
        if (chain.Length != _budget.CurrentDepth)
            throw new InvalidOperationException(
                "Internal error: the module loader's import chain and its live import depth disagree.");
        return chain;
    }

    /// <summary>
    /// The loader half of materializing a deferred region (called by
    /// <see cref="DeferredModuleRegion.MaterializeAsync"/> under this loader's
    /// <see cref="MaterializationGate"/>): the region's raw body is walked exactly like a
    /// subtree of the initial elaboration — its own pre-scan, the routed sync/async walks,
    /// the same per-URL cache, cycle detection, policy checks, and budgets, judged at the
    /// depth, live traversal base, and import chain the eager walk recorded (the
    /// materialization's walk-context scope resumes that chain as the import depth and the
    /// modules in progress, and restores the displaced ones on every exit path) — with
    /// diagnostics reported into
    /// <paramref name="diagnostics"/> rather than the published parse result. Nested clause
    /// families inside the body are deferred again by the same rule. The composed body is
    /// then re-gated at both structural ceilings the eager pipeline applies (the raw-syntax
    /// cap after splicing and the elaboration ceiling), against the allowance left at the
    /// region's depth, and checked for unresolved loads outside nested deferred regions.
    /// Those are FRONT-END gates (unweighted, global ceiling): the evaluator admits the body
    /// separately, for each run that consumes it, under its own profile, effective limit, and
    /// placeholder prefix (<see cref="Evaluation.DeferredBodyAdmission"/>).
    /// The walk memos and the load-bearing set are cleared afterwards, as at the
    /// elaboration boundary.
    ///
    /// <para><b>Load cycles (owner decision 2026-11-15).</b> Deferred materialization agrees with
    /// eager loading on load cycles. With the region's chain installed as the modules in
    /// progress, a load of a module on it is refused at step 4 of <see cref="ProcessLoadAsync"/>,
    /// exactly as eagerly. And every module this walk splices — a cache hit, or a miss once it
    /// is fetched, elaborated and cached — is checked first for a path in the static import
    /// graph back to the chain (<see cref="RefusesCycleClosingSplice"/>), counting the loads
    /// written inside other modules' deferred branches, so the verdict does not depend on load
    /// order or cache state. Either refusal is a <see cref="DiagnosticCode.LoadCycle"/> at the
    /// load site, and the attempt publishes nothing, so the region's materialized body never
    /// contains its own placeholder: the composed program graph stays acyclic, as
    /// <see cref="Evaluation.DeferredBodyAdmission"/> assumes.</para>
    ///
    /// <para><paramref name="materializationCancellationToken"/> is the requesting
    /// materialization's own token (cancelled once no evaluation needs the region any more —
    /// see <see cref="DeferredModuleRegion.MaterializeAsync"/>). For the duration of this
    /// load it is LINKED with the configured source-processing token into the active token
    /// every walk check and the downloader observe, so an in-flight download is cancelled
    /// with the evaluation, nothing partial reaches the module cache, and unpublished splices
    /// roll back. Downloads and source admitted for parsing stay charged. The linked source is disposed on the way out, so no
    /// registration outlives the load. Cancellation identity: the configured
    /// source-processing token whenever it is the cancelled one, otherwise the linked token
    /// (the region maps that to the requesting evaluation's own token).</para>
    ///
    /// <para><paramref name="materializationLedger"/> is the attempt's own splice ledger
    /// (<see cref="CreateMaterializationLedger"/>): the body's cache-hit splices charge it. This
    /// load releases it when observed cancellation abandons the load; every other attempt that
    /// publishes nothing — a load failure, a front-end error in the body, a structural or stack
    /// refusal, abandonment during the compile or at publication — is released by the region
    /// (<see cref="ReleaseUnpublishedSplices"/>), exactly once. The attempt's downloads, and
    /// modules that completed inside it, stay charged.</para>
    ///
    /// <para><paramref name="moduleViews"/> is the attempt's view of the program's COMPLETED MODULE VIEWS
    /// (<see cref="CompletedModuleViews"/>; null without a registry): the composed-body gates take the published height
    /// of a completed view the body splices instead of walking it, and stage the height of every view they do walk, and
    /// the unresolved-load check does not enter a completed view. Both gates are judged from ONE walk at the raw-syntax
    /// cap, which measures the composed root's height: the elaboration ceiling is the same profile at a lower limit, so
    /// that height decides it, and only a rejection walks again, the ordinary way, for the established diagnostic. The
    /// splices themselves are unchanged: every splice still charges its closure, keeps its span, and reports what it
    /// reported.</para>
    /// </summary>
    internal async ValueTask<Algorithm> LoadDeferredRegionAsync(
        DeferredModuleRegion region,
        DiagnosticBag diagnostics,
        SpliceLedger materializationLedger,
        CompletedModuleViews.Attempt? moduleViews,
        CancellationToken materializationCancellationToken)
    {
        ThrowIfCancellationRequested();
        materializationCancellationToken.ThrowIfCancellationRequested();
        _refusedLoads = new(ReferenceEqualityComparer.Instance);

        using var linkedCancellation = CancellationTokenSource.CreateLinkedTokenSource(
            _sourceProcessingCancellationToken,
            materializationCancellationToken);
        // The attempt's cache-hit splices charge its own ledger. An attempt that publishes
        // nothing releases them (here on observed cancellation, otherwise in the region), so a
        // failed or cancelled selection does not drain the aggregate through splices. Its
        // downloads stay charged, including modules that completed and were cached inside it:
        // their next splice charges again, so under an aggregate that exactly fits the program
        // a retry can stay refused until the tree is parsed again (over-refusal only).
        try
        {
            // Restore the walk context before clearing the walk memos, and before disposing
            // the linked source, preserving the original unwind order. The scope also resumes
            // the import chain the region recorded (the import depth and the modules in
            // progress) and restores the displaced ones.
            using var materialization = EnterMaterializationContext(
                diagnostics, region.NestedTraversalBase, region.ImportSite, region.ImportChain,
                materializationLedger, linkedCancellation.Token);
            Algorithm loaded;
            try
            {
                MarkLoadBearing(region.RawBody);
                loaded = await RouteAlgorithmAsync(region.RawBody, region.Context, region.Depth).ConfigureAwait(false);
            }
            catch (FrontEndStackExhaustedException)
            {
                ReportSourceProcessingDiagnostic(
                    SourceProcessingDiagnostics.ModuleElaborationStackExhausted(MaxTraversalDepth));
                return region.RawBody;
            }

            ThrowIfCancellationRequested();

            // The raw-syntax cap after splicing, measuring the composed root's height (completed module views reused).
            var compositionLimit = MaxTraversalDepth - region.Depth;
            int composedHeight;
            var compositionRejection = moduleViews is null
                ? AstStructuralPreflight.CheckMeasuringHeight(loaded, compositionLimit, AstConsumerProfile.FullyRecursive, out composedHeight)
                : AstStructuralPreflight.CheckComposedModuleBody(loaded, compositionLimit, moduleViews, out composedHeight);
            if (compositionRejection is not null)
            {
                ReportSourceProcessingDiagnostic(AstStructuralPreflight.ToParseDiagnostic(
                    compositionRejection, MaxTraversalDepth, _importSite));
                return loaded;
            }

            // The elaboration ceiling: the same profile at a lower limit, decided by the measured height. Only a body that
            // exceeds it is walked again, by the ordinary gate, which positions the rejection as it always has.
            var elaborationLimit = EvaluationLimits.MaxSupportedAstDepth - region.Depth;
            AstStructuralRejection? elaborationRejection = null;
            if (moduleViews is { Shares: false })
            {
                // The unshared control runs both original gates, including on an admitted body.
                elaborationRejection = AstStructuralPreflight.CheckComposedModuleBody(loaded, elaborationLimit, moduleViews, out _);
            }
            else if (composedHeight > elaborationLimit)
            {
                elaborationRejection = AstStructuralPreflight.Check(loaded, elaborationLimit, AstConsumerProfile.FullyRecursive)
                    ?? throw new InvalidOperationException("Internal error: a composed body's measured height exceeds a limit its gate admits.");
            }
            if (elaborationRejection is not null)
            {
                _sink.Add(AstStructuralPreflight.ToParseDiagnostic(
                    elaborationRejection, EvaluationLimits.MaxSupportedAstDepth, _importSite));
                return loaded;
            }

            // A load this materialization REFUSED stays in place by design (its failure is
            // already reported, which fails the materialization); only a load the walk never
            // reached is the internal invariant violation.
            if (moduleViews is null
                    ? LoadElaborationGuard.TryFindFirstUnresolvedLoad(loaded, _refusedLoads, out _)
                    : LoadElaborationGuard.TryFindFirstUnresolvedLoad(loaded, _refusedLoads, moduleViews, out _))
                _sink.Add(LoadElaborationGuard.CreatePostElaborationInvariantDiagnostic(loaded, _refusedLoads, _importSite));

            return loaded;
        }
        catch (OperationCanceledException) when (IsCancellationRequested || linkedCancellation.IsCancellationRequested)
        {
            ReleaseUnpublishedSplices(materializationLedger);
            throw;
        }
        finally
        {
            // As at the elaboration boundary: the walk memos and the load-bearing set never
            // outlive one walk. The scope has already restored the enclosing walk context.
            _placeholderBlocks = null;
            _loadBearing.Clear();
            Array.Clear(_exprWalkMemos);
            Array.Clear(_algorithmWalkMemos);
            Array.Clear(_loadBearingExprWalkMemos);
            Array.Clear(_loadBearingAlgorithmWalkMemos);
        }
    }

    // ── Expression processing (synchronous walk: load-free subtrees) ─────────

    // The DAG-safety memo check lives INSIDE this frame (see ProcessAlgorithm's note): the
    // switch assigns `result` instead of returning so the memo store shares the one
    // calibrated frame per level.
    /// <summary>
    /// The comparison-chain arm of <see cref="ProcessExpr"/>, kept out of that calibrated
    /// frame: the first operand and every link operand are runtime expressions rewritten
    /// one level down, the link list keeping its instance when no operand changed.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private Expr ProcessComparison(Expr.Comparison comparison, int depth)
    {
        var first = ProcessExpr(comparison.First, LoadContext.RuntimeExpr, depth + 1);
        var links = AstHelpers.RewriteComparisonLinks(
            comparison.Links,
            operand => ProcessExpr(operand, LoadContext.RuntimeExpr, depth + 1));
        return comparison with { First = first, Links = links };
    }

    /// <summary>
    /// MIRROR OF <see cref="ProcessComparison"/> for the async walk (the link loop awaits,
    /// so it lives in its own state machine rather than enlarging
    /// <see cref="ProcessExprAsync"/>'s calibrated frame); like the synchronous helper it
    /// keeps the link list instance when no operand changed.
    /// </summary>
    private async ValueTask<Expr> RouteComparisonAsync(Expr.Comparison comparison, int depth)
    {
        var first = await RouteExprAsync(comparison.First, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false);
        List<ComparisonLink>? rewritten = null;
        var links = comparison.Links;
        for (var index = 0; index < links.Count; index++)
        {
            var link = links[index];
            var operand = await RouteExprAsync(link.Operand, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false);
            if (rewritten is null && !ReferenceEquals(operand, link.Operand))
            {
                rewritten = new List<ComparisonLink>(links.Count);
                for (var copied = 0; copied < index; copied++)
                    rewritten.Add(links[copied]);
            }

            rewritten?.Add(ReferenceEquals(operand, link.Operand) ? link : link with { Operand = operand });
        }

        return comparison with { First = first, Links = rewritten ?? links };
    }

    /// <summary>
    /// The selection arm of <see cref="ProcessExpr"/>, kept out of that calibrated frame: the
    /// receiver and every selector slot are RUNTIME expressions (a <c>load</c> there is refused
    /// like one in an operator operand), rewritten one level down in written order — receiver
    /// first, then the selectors left to right.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private Expr ProcessSelection(Expr.Index index, int depth)
    {
        var target = ProcessExpr(index.Target, LoadContext.RuntimeExpr, depth + 1);
        var selectors = new List<Expr>(index.Selectors.Count);
        foreach (var selector in index.Selectors)
            selectors.Add(ProcessExpr(selector, LoadContext.RuntimeExpr, depth + 1));
        return index with { Target = target, Selectors = selectors };
    }

    /// <summary>
    /// MIRROR OF <see cref="ProcessSelection"/> for the async walk (the selector loop awaits,
    /// so it lives in its own state machine rather than enlarging
    /// <see cref="ProcessExprAsync"/>'s calibrated frame).
    /// </summary>
    private async ValueTask<Expr> RouteSelectionAsync(Expr.Index index, int depth)
    {
        var target = await RouteExprAsync(index.Target, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false);
        var selectors = new List<Expr>(index.Selectors.Count);
        foreach (var selector in index.Selectors)
            selectors.Add(await RouteExprAsync(selector, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false));
        return index with { Target = target, Selectors = selectors };
    }

    private Expr ProcessExpr(Expr expr, LoadContext context, int depth)
    {
        FrontEndStack.Ensure();

        if (expr.TryGetUnresolvedLoadArguments(out _))
        {
            // Unreachable by construction: any subtree containing a load call is
            // marked load-bearing and routed through the async twin. Fail loudly
            // rather than fetch on a path that cannot await.
            throw new InvalidOperationException(
                "Internal error: the synchronous module-elaboration walk reached a load call. " +
                "Load-bearing subtrees must route through the async walk.");
        }

        // Childless leaves skip the memo: they rewrite to themselves in O(1) and can never
        // multiply traversal paths.
        Dictionary<Expr, Expr>? memo = null;
        if (AstTraversalDagSafety.HasTraversableExprChildren(expr))
        {
            memo = _exprWalkMemos[(int)context] ??= new(ReferenceEqualityComparer.Instance);
            if (memo.TryGetValue(expr, out var memoized))
                return memoized;

            TraversalObservations?.RecordLoaderWalkExpansion();
        }

        // Compiler-exhaustive over the closed Expr hierarchy: a new variant is a build
        // error here until it is classified (recursive rewrite or leaf). Keep this switch
        // and the async twin below in lock-step — the twin's statement form keeps a
        // runtime guard instead.
        //
        // Every rewrite is a `with` copy of the node: the record copy carries the node's
        // source span (and every other stored init-only fact) inside the copy constructor,
        // so this calibrated recursion frame holds NO span temporaries of its own. A
        // `new Node(...) { Span = expr.Span }` per arm would give each arm a hidden
        // return buffer and a copy of the 20-byte nullable span in THIS frame — enough,
        // in Debug builds, to push the synchronous walk's 1 MiB envelope below the gated
        // MaxTraversalDepth (measured while converting SourceSpan to a value type).
        Expr result = expr switch
        {
            Expr.Call call => call with
            {
                Function = ProcessExpr(call.Function, LoadContext.RuntimeExpr, depth + 1),
                Args = new OutputBundle(call.Args.Select(argExpr => ProcessExpr(argExpr, LoadContext.RuntimeExpr, depth + 1)).ToList()),
            },

            Expr.AlgorithmExpr block => block with { Algorithm = ProcessAlgorithm(block.Algorithm, context, depth + 1) },

            // Capture rows inherit the surrounding load context, exactly like
            // list-literal elements and internal sequence joins: `X = (load('url'), 1)`
            // elaborates where `X = [load('url')]` does.
            Expr.Capture capture => capture with
            {
                Body = new OutputBundle(capture.Body.Select(row => ProcessExpr(row, context, depth + 1)).ToList()),
            },

            Expr.Binary binary => binary with
            {
                Left = ProcessExpr(binary.Left, LoadContext.RuntimeExpr, depth + 1),
                Right = ProcessExpr(binary.Right, LoadContext.RuntimeExpr, depth + 1),
            },

            // The link loop lives in its own helper so this calibrated frame keeps its size.
            Expr.Comparison comparison => ProcessComparison(comparison, depth),

            Expr.Unary unary => unary with { Operand = ProcessExpr(unary.Operand, LoadContext.RuntimeExpr, depth + 1) },

            Expr.Index index => ProcessSelection(index, depth),

            // `with` keeps the stored spread-marker span intact alongside the node span.
            Expr.SequenceSpread spread => spread with { Operand = ProcessExpr(spread.Operand, context, depth + 1) },

            Expr.SequenceConstruct construct => construct with
            {
                Left = ProcessExpr(construct.Left, context, depth + 1),
                Right = ProcessExpr(construct.Right, context, depth + 1),
            },

            // List-literal elements inherit the surrounding load context,
            // exactly like capture rows (Expr.Capture) and internal sequence
            // joins: `X = [load('url')]` elaborates where
            // `X = (load('url'), 1)` does.
            Expr.ListLiteral list => list with
            {
                Items = list.Items.Select(item => ProcessExpr(item, context, depth + 1)).ToList(),
            },

            // `with` keeps every stored dot-edge fact (member span,
            // lexical fallback) intact — rebuilding positionally here
            // silently dropped the elaborated fallback identity for every
            // module-elaborated tree.
            Expr.DotCall dotCall => dotCall with
            {
                Target = ProcessExpr(dotCall.Target, dotCall.Args is null ? context : LoadContext.RuntimeExpr, depth + 1),
                Args = dotCall.Args is { } dotArgs
                    ? new OutputBundle(dotArgs.Select(argExpr => ProcessExpr(argExpr, LoadContext.RuntimeExpr, depth + 1)).ToList())
                    : null,
            },

            // `with` keeps the stored Grace weight intact — module
            // elaboration runs BEFORE parameter detection, so the
            // annotation is still live here.
            Expr.Grace grace => grace with { Inner = ProcessExpr(grace.Inner, context, depth + 1) },

            // Leaf nodes — no transformation needed
            Expr.Resolve or Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.NativeCall => expr,
        };

        if (memo is not null)
            memo[expr] = result;
        return result;
    }

    /// <summary>
    /// MIRROR OF <see cref="ProcessExpr"/> — keep in lock-step. Runs only on
    /// load-bearing spines; every child routes through <see cref="RouteExprAsync"/> /
    /// <see cref="RouteAlgorithmAsync"/> so load-free children complete inline on the
    /// calibrated synchronous walk. The LINQ projections of the synchronous walk are
    /// explicit loops here because their element rewrites may await. The DAG-safety memo
    /// entry is stored from INSIDE this one state machine, only after the (possibly
    /// suspending) processing fully completed — a shared load CALL node is fetched,
    /// budget-charged, diagnosed, and spliced exactly once per (node, context, live depth), and no
    /// wrapper frame joins the recursion spine.
    /// </summary>
    private async ValueTask<Expr> ProcessExprAsync(Expr expr, LoadContext context, int depth)
    {
        FrontEndStack.Ensure();

        // Childless leaves skip the memo, exactly as in the synchronous walk. Load-bearing
        // nodes key their rewrite by effective live depth as well as context (see the field
        // contract): depth can change a descendant load's pre-fetch admission verdict.
        Dictionary<int, Expr>? rewritesByDepth = null;
        var effectiveDepth = 0;
        if (AstTraversalDagSafety.HasTraversableExprChildren(expr))
        {
            var memo = _loadBearingExprWalkMemos[(int)context] ??=
                new(ReferenceEqualityComparer.Instance);
            if (!memo.TryGetValue(expr, out rewritesByDepth))
            {
                rewritesByDepth = [];
                memo[expr] = rewritesByDepth;
            }

            effectiveDepth = checked(_nestedTraversalBase + depth);
            if (rewritesByDepth.TryGetValue(effectiveDepth, out var memoized))
                return memoized;

            TraversalObservations?.RecordLoaderWalkExpansion();
        }

        Expr result;
        if (expr.TryGetUnresolvedLoadArguments(out var loadArgs))
        {
            result = await ProcessLoadAsync(expr, loadArgs, context, depth).ConfigureAwait(false);
            if (rewritesByDepth is not null)
                rewritesByDepth[effectiveDepth] = result;
            return result;
        }

        switch (expr)
        {
            // Every rewrite is a `with` copy, exactly as in the synchronous walk (the record
            // copy carries the span and every other stored fact).
            case Expr.Call call:
            {
                var newFunc = await RouteExprAsync(call.Function, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false);
                var newArgs = new List<Expr>(call.Args.Count);
                foreach (var argExpr in call.Args)
                    newArgs.Add(await RouteExprAsync(argExpr, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false));
                result = call with { Function = newFunc, Args = new OutputBundle(newArgs) };
                break;
            }

            case Expr.AlgorithmExpr block:
                result = block with
                {
                    Algorithm = await RouteAlgorithmAsync(block.Algorithm, context, depth + 1).ConfigureAwait(false),
                };
                break;

            case Expr.Capture capture:
            {
                var newRows = new List<Expr>(capture.Body.Count);
                foreach (var row in capture.Body)
                    newRows.Add(await RouteExprAsync(row, context, depth + 1).ConfigureAwait(false));
                result = capture with { Body = new OutputBundle(newRows) };
                break;
            }

            case Expr.Binary binary:
                result = binary with
                {
                    Left = await RouteExprAsync(binary.Left, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false),
                    Right = await RouteExprAsync(binary.Right, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false),
                };
                break;

            case Expr.Comparison comparison:
                // The link loop lives in its own twin so this calibrated frame keeps its
                // size (the loop's list and cursor would otherwise be hoisted here).
                result = await RouteComparisonAsync(comparison, depth).ConfigureAwait(false);
                break;

            case Expr.Unary unary:
                result = unary with
                {
                    Operand = await RouteExprAsync(unary.Operand, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false),
                };
                break;

            case Expr.Index index:
                result = await RouteSelectionAsync(index, depth).ConfigureAwait(false);
                break;

            case Expr.SequenceSpread spread:
                result = spread with
                {
                    Operand = await RouteExprAsync(spread.Operand, context, depth + 1).ConfigureAwait(false),
                };
                break;

            case Expr.SequenceConstruct construct:
                result = construct with
                {
                    Left = await RouteExprAsync(construct.Left, context, depth + 1).ConfigureAwait(false),
                    Right = await RouteExprAsync(construct.Right, context, depth + 1).ConfigureAwait(false),
                };
                break;

            case Expr.ListLiteral list:
            {
                var newItems = new List<Expr>(list.Items.Count);
                foreach (var item in list.Items)
                    newItems.Add(await RouteExprAsync(item, context, depth + 1).ConfigureAwait(false));
                result = list with { Items = newItems };
                break;
            }

            case Expr.DotCall dotCall:
            {
                var newTarget = await RouteExprAsync(
                    dotCall.Target, dotCall.Args is null ? context : LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false);
                OutputBundle? newArgs = null;
                if (dotCall.Args is { } dotArgs)
                {
                    var rewritten = new List<Expr>(dotArgs.Count);
                    foreach (var argExpr in dotArgs)
                        rewritten.Add(await RouteExprAsync(argExpr, LoadContext.RuntimeExpr, depth + 1).ConfigureAwait(false));
                    newArgs = new OutputBundle(rewritten);
                }

                // `with` keeps every stored dot-edge fact intact, as in the
                // synchronous walk.
                result = dotCall with { Target = newTarget, Args = newArgs };
                break;
            }

            case Expr.Grace grace:
                result = grace with
                {
                    Inner = await RouteExprAsync(grace.Inner, context, depth + 1).ConfigureAwait(false),
                };
                break;

            // Leaf nodes — no transformation needed
            case Expr.Resolve:
            case Expr.Param:
            case Expr.Num:
            case Expr.StringLiteral:
            case Expr.BoolLiteral:
            case Expr.EmptySequence:
            case Expr.NativeCall:
                result = expr;
                break;

            // Runtime exhaustiveness guard. The synchronous twin is a compiler-exhaustive
            // switch expression; this twin stays a statement because its arms await inside
            // loops, and extracting them into helpers would add async state machines to the
            // calibrated recursion spine. A new Expr variant that the compiler forces into
            // the synchronous switch must be classified here by hand — the guard turns an
            // omission into a loud failure rather than a load silently left unelaborated.
            default:
                throw new InvalidOperationException(
                    $"Unhandled Expr variant in {nameof(ModuleLoader)}.{nameof(ProcessExprAsync)}: {expr.GetType().Name}. " +
                    "Classify the new variant explicitly as a recursive rewrite case or an intentional leaf, mirroring the synchronous walk.");
        }

        if (rewritesByDepth is not null)
            rewritesByDepth[effectiveDepth] = result;
        return result;
    }

    // ── load processing ────────────────────────────────────────────────────────────────

    /// <summary>
    /// Elaborates one load call, <paramref name="load"/> (its arguments are
    /// <paramref name="args"/>). The call's OWN span — the load site in the current document,
    /// or null for a load written inside a module (its import view carries no locations) or in
    /// a spanless host tree — stays the span of the node spliced in its place, so a cached
    /// module view is never stamped with a caller position. Every diagnostic is positioned at
    /// the SITE: the call's own span when the document wrote it, otherwise the import site of
    /// the module content it lies in. A refused load returns the written call itself
    /// (<see cref="RefuseLoad"/>).
    /// </summary>
    private async ValueTask<Expr> ProcessLoadAsync(Expr load, OutputBundle args, LoadContext context, int depth)
    {
        var site = load.Span ?? _importSite;

        // 1–2. The same position, argument count and literal checks as before selection.
        var url = ExtractLoadUrl(args, context, site);
        if (url is null)
            return RefuseLoad(load);

        // 3. Target policy — the ONE admission point (ModuleLoadTarget): an HTTPS URL without
        // user information whose canonical host is allowed. From here on the target is its
        // canonical module URL — the identity the cycle check, the cache, the downloader, and
        // every diagnostic below share. Nothing above this line can invoke the downloader.
        var moduleUrl = AdmitLoadTarget(url, site);
        if (moduleUrl is null)
            return RefuseLoad(load);

        // 4. Cycle detection: the modules in progress — during a deferred materialization, its
        // region's recorded import chain plus the modules entered since (InProgressModules).
        if (_inProgress.Contains(moduleUrl))
        {
            ReportError(DiagnosticCode.LoadCycle, $"load cycle detected: {moduleUrl}", site);
            return RefuseLoad(load);
        }

        // 5. Cache check — an already-elaborated module splices without re-traversal
        // or re-download, so it charges no cumulative traversal depth, no module slot, and
        // never suspends. The cached instance is ONE caller-independent import view: the
        // splice stamps only the wrapper node with this site's span. A loaded module is a
        // hygienic unit rooted at the prelude (Q-31 H-P) that the front end elaborates ONCE per
        // program (Q-32 I-U: ModuleUnitRegistry), so a splice does not elaborate the module
        // again. A materialization that reaches the view still visits its distinct nested units,
        // so EVERY cache-hit splice is charged (MOD-09): the source of the view's distinct
        // resolved closure — the module and every module its view resolved, each canonical URL
        // once (CachedModule.Closure). The reservation reads the cached sum in constant time.
        // Source admission stays host policy over the program as written (Q-71 unchanged).
        if (_cache.TryGetValue(moduleUrl, out var cached))
        {
            // During a deferred materialization, a splice that closes a load cycle through the
            // region's import chain is refused before it is charged (RefusesCycleClosingSplice).
            if (RefusesCycleClosingSplice(moduleUrl, load))
                return RefuseLoad(load);

            // Reserved after the admission and cycle checks and before the view is used.
            if (!_budget.TryReserveAggregate(cached.Closure.SourceLength))
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.AggregateSourceLengthExceededBySplice(
                    moduleUrl,
                    cached.Closure.SourceLength,
                    checked(_budget.AggregateSource + cached.Closure.SourceLength),
                    _budget.MaxAggregateSourceLength,
                    site));
                return RefuseLoad(load);
            }

            _spliceLedger.Charged += cached.Closure.SourceLength;
            // The frame spliced this view: a module frame's own closure now holds everything the
            // view resolved (the root walk and a materialization attempt gather no closure).
            _spliceLedger.Closure?.Add(cached.Closure);
            return new Expr.AlgorithmExpr(cached.View) { Span = load.Span };
        }

        // 6. Fetch + parse + splice — the loader's one awaiting path.
        return await FetchAndSpliceAsync(moduleUrl, load, site, depth).ConfigureAwait(false);
    }

    /// <summary>
    /// Refuses one load directive whose failure the caller has just reported at its site: the
    /// directive stays in the output AS WRITTEN — no stand-in value is substituted, so the tree
    /// never claims the module is something it is not (a former <c>Num(0)</c> placeholder made
    /// every name the missing module would supply read as undeclared) — and it is recorded in
    /// <see cref="RefusedLoads"/>, which is what tells a refused directive from one the
    /// traversal never reached. The front end then elaborates the document provisionally
    /// around it (<c>FrontEndPipeline.FinalizeElaboration</c>), exactly as without a downloader.
    /// A synchronous leaf, so nothing joins the async spine's state machines.
    /// </summary>
    private Expr RefuseLoad(Expr load)
    {
        _refusedLoads.Add(load);
        return load;
    }

    /// <summary>
    /// DEFERRED LOAD CYCLES (owner decision 2026-11-15): during a deferred materialization, whether
    /// splicing <paramref name="moduleUrl"/> — a cache hit, or a miss once it is fetched, elaborated
    /// and cached — would close a module load cycle through the region's import chain (the
    /// installed <see cref="InProgressModules"/>). It does when the module reaches a URL on that
    /// chain in the STATIC IMPORT GRAPH: the recorded load targets
    /// (<see cref="CachedModule.LoadTargets"/>) of every module this loader knows, which include
    /// the loads written inside deferred branches, so the verdict is the cycle eager loading would
    /// report if every branch were loaded eagerly, independent of load order and cache state. The
    /// splice is then reported as <see cref="DiagnosticCode.LoadCycle"/> at the site of
    /// <paramref name="load"/> — its own span, or the import site of the module content it lies
    /// in, exactly as <see cref="ProcessLoadAsync"/> positions every load diagnostic — naming the
    /// module whose load closes the cycle, and the caller refuses the load (a refused miss stays
    /// cached: the module is valid, only this splice is refused). Outside a materialization, or
    /// for a region deferred outside every module (an empty chain), nothing is checked, so eager
    /// elaboration is unchanged.
    ///
    /// <para>An iterative walk with a visited set, called from the load frames and never
    /// recursing on the loader's spine: each URL is visited once, so one walk is bounded by the
    /// known modules and their recorded targets (<see cref="LoadCycleReachVisits"/> counts it).
    /// The verdicts are kept for the rest of the materialization (<see cref="InProgressModules"/>):
    /// a URL that reaches the chain is answered at once, and every URL a walk visited without
    /// reaching it is a known non-reaching leaf of later walks until the next module is cached.
    /// So a body that splices the same modules at many load sites walks their graph once per
    /// cache write, not once per site. The site is derived here from the load node, so those
    /// async frames gain no span copy.</para>
    /// </summary>
    private bool RefusesCycleClosingSplice(string moduleUrl, Expr load)
    {
        var inProgress = _inProgress;
        if (!inProgress.IsMaterialization || inProgress.Installed.IsEmpty)
            return false;

        var reachesChain = inProgress.ReachesChain;
        var avoidsChain = inProgress.AvoidsChain(_cache.Count);
        if (!reachesChain.Contains(moduleUrl))
        {
            if (avoidsChain.Contains(moduleUrl))
                return false;

            var visited = new HashSet<string>(StringComparer.Ordinal);
            var pending = new Stack<string>();
            pending.Push(moduleUrl);
            var reaches = false;
            while (pending.TryPop(out var url))
            {
                if (avoidsChain.Contains(url) || !visited.Add(url))
                    continue;

                LoadCycleReachVisits++;
                if (reachesChain.Contains(url) || inProgress.InstalledContains(url))
                {
                    reaches = true;
                    break;
                }

                if (_cache.TryGetValue(url, out var known))
                {
                    foreach (var target in known.LoadTargets)
                    {
                        if (!visited.Contains(target))
                            pending.Push(target);
                    }
                }
            }

            if (!reaches)
            {
                // Every URL the walk visited reaches only visited URLs and known non-reaching
                // ones, and none of them is on the chain.
                avoidsChain.UnionWith(visited);
                return false;
            }

            reachesChain.Add(moduleUrl);
        }

        ReportError(DiagnosticCode.LoadCycle, $"load cycle detected: {moduleUrl}", load.Span ?? _importSite);
        return true;
    }

    /// <summary>
    /// The written target of a load directive's arguments: exactly one string literal that is
    /// not lexer recovery text, or null. The ONE shape rule behind <see cref="ExtractLoadUrl"/>
    /// (which reports the other shapes) and the static load targets
    /// (<see cref="MarkLoadBearingModule"/>, which only reads it).
    /// </summary>
    private static string? WrittenLoadUrl(OutputBundle args)
        => args.Count == 1 && args[0] is Expr.StringLiteral { IsRecoveryLiteral: false } literal
            ? literal.Value
            : null;

    /// <summary>
    /// Validates the written directive in both walks. Its position is checked before its arguments.
    /// </summary>
    private string? ExtractLoadUrl(OutputBundle args, LoadContext context, SourceSpan? site)
    {
        if (context == LoadContext.RuntimeExpr)
        {
            ReportError(DiagnosticCode.InvalidLoadDirective, "load not allowed in runtime expression.", site);
            return null;
        }

        if (WrittenLoadUrl(args) is { } url)
            return url;

        // load must have exactly 1 argument slot (the URL)
        if (args.Count != 1)
        {
            ReportError(DiagnosticCode.InvalidLoadDirective, "load requires exactly 1 argument (a URL string literal).", site);
            return null;
        }

        // Recovery text is retained for analysis, never authorization to acquire source.
        // The lexer already reported the exact defect (even if the diagnostic list is
        // full); refuse this directive without adding a second report or calling the host.
        if (args[0] is Expr.StringLiteral { IsRecoveryLiteral: true })
            return null;

        // Not a literal — could be Resolve("url"), a variable, or any other expression
        ReportError(DiagnosticCode.InvalidLoadDirective, "load URL must be a literal (non-dynamic).", site);
        return null;
    }

    /// <summary>
    /// Applies the load-target policy (<see cref="ModuleLoadTarget.TryAdmit"/>) to a written
    /// target: its canonical module URL, or null after reporting the refusal at
    /// <paramref name="site"/>. A synchronous leaf, so the verdict's temporaries never join
    /// <see cref="ProcessLoadAsync"/>'s state machine on the nested-load spine.
    /// </summary>
    private string? AdmitLoadTarget(string url, SourceSpan? site)
    {
        if (ModuleLoadTarget.TryAdmit(url, _allowedHosts, out var moduleUrl, out var rejection))
            return moduleUrl;

        ReportError(rejection.Code, rejection.Message, site);
        return null;
    }

    /// <summary>
    /// Awaits the remote source code, parses it, runs load elaboration recursively,
    /// and returns an algorithm expression containing the loaded algorithm.
    /// <paramref name="depth"/> is the load site's own traversal depth within the
    /// module currently being processed; together with the traversal levels ancestor
    /// modules hold live it bounds the nested elaboration cumulatively (see
    /// <see cref="MaxTraversalDepth"/>). An incomplete download suspends HERE — the
    /// method resumes after the await with all validation, budget, and splice steps
    /// continuing exactly once; the downloader is never re-invoked for this fetch.
    /// <paramref name="load"/> is the load call (its own span is the spliced node's span, and a
    /// refused fetch returns it unchanged — see <see cref="RefuseLoad"/>);
    /// <paramref name="site"/> is where every diagnostic is positioned (see
    /// <see cref="ProcessLoadAsync"/>) and the import site of everything inside the
    /// fetched module. <paramref name="moduleUrl"/> is the admitted target's canonical
    /// module URL (<see cref="ModuleLoadTarget"/>).
    ///
    /// <para><b>Accounting.</b> Every downloader INVOCATION consumes one module slot
    /// (<see cref="SourceProcessingLimits.MaxModuleCount"/>), committed immediately before the
    /// call and kept whatever the call returns: a failed, null, oversized, or
    /// aggregate-rejected download still happened, and re-fetching it for free at every load
    /// site let a source bound only by its own length drive an unbounded number of transport
    /// requests. Aggregate source is reserved only for text accepted for parsing. Eager
    /// cancellation rolls back this frame's aggregate reservation, never its invocation.
    /// During a deferred attempt, admitted source stays charged, and splices of an uncached
    /// frame pass to the enclosing ledger for release with the unpublished attempt. Every check
    /// that can refuse a load without its content — depth, module count, cumulative nesting,
    /// and cancellation — runs BEFORE the slot is committed and the downloader invoked.</para>
    ///
    /// <para><b>The resolved closure.</b> The module's walk frame gathers the closure of every
    /// module it splices (<see cref="SpliceLedger.Closure"/>). An error-free walk seals it with
    /// the module's own accepted length and caches it with the view
    /// (<see cref="CompleteResolvedClosure"/>); the enclosing frame, which has now spliced this
    /// module, takes it into its own. A walk abandoned before the cache commit drops its builder.
    /// A retried fetch charges its accepted text and gathers a fresh closure. If a cycle check
    /// refuses the splice after the commit, the completed module stays cached.</para>
    /// </summary>
    private async ValueTask<Expr> FetchAndSpliceAsync(string moduleUrl, Expr load, SourceSpan? site, int depth)
    {
        // Import-depth ceiling: descend one level, or turn a would-be host stack overflow into a
        // structured diagnostic. Only reached on a cache MISS, so it bounds the true chain depth.
        // Paired with ExitModule in the finally below.
        if (!_budget.TryEnterModule())
        {
            ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.ModuleImportDepthExceeded(
                moduleUrl, _budget.CurrentDepth + 1, _budget.MaxModuleDepth, site));
            return RefuseLoad(load);
        }

        var hasAggregateReservation = false;
        var reservedSourceLength = 0;
        SpliceLedger? moduleLedger = null;
        try
        {
            _inProgress.Enter(moduleUrl);
            // Module-count ceiling, checked BEFORE downloading (this is a cache miss), so a run
            // past the ceiling never pays for another download.
            if (!_budget.CanReserveModule())
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.ModuleCountExceeded(
                    moduleUrl, _budget.ModuleCount + 1, _budget.MaxModuleCount, site));
                return RefuseLoad(load);
            }

            // Cumulative structural budget, pre-fetch half: when the parent traversal
            // levels alone exhaust the traversal ceiling — or leave the PARSER less
            // than a minimal useful recursion budget after the stack debt those live
            // levels impose — no module content could be admitted here, so reject
            // before paying for the download (matching the module-count check above).
            // The fetched tree itself is judged against the remaining traversal
            // allowance after parsing, below.
            var traversalBase = checked(_nestedTraversalBase + depth + NestedSpliceFrameAllowance);
            var nestedAllowance = MaxTraversalDepth - traversalBase;
            var parseStackDebt = NestedParseStackDebt(traversalBase);
            if (nestedAllowance < 1 || parseStackDebt > Parser.MaxNestingDepth - MinNestedParseBudget)
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.ModuleNestingTooDeep(
                    moduleUrl, MaxTraversalDepth, site));
                return RefuseLoad(load);
            }

            // Fetch. The await is the elaboration's genuine suspension point: an
            // incomplete ValueTask unwinds to the host until the download completes,
            // then processing resumes here exactly once. `catch` around the await
            // uniformly covers a synchronously-throwing downloader and a faulted
            // awaitable.
            string source;
            ThrowIfCancellationRequested();

            // The download is about to happen: it consumes its module slot now and keeps it
            // whatever the downloader returns (see Accounting above). The capacity check above
            // guarantees the reservation; the loader is sequential, so nothing ran in between.
            if (!_budget.TryReserveModule())
                throw new InvalidOperationException("Internal error: the module-count reservation checked before the fetch was lost.");

            try
            {
                source = await Evaluation.FoldTrampoline.InvokeExternal(_downloadCode, moduleUrl, _cancellationToken).ConfigureAwait(false);
                ThrowIfCancellationRequested();
            }
            catch (OperationCanceledException) when (IsCancellationRequested)
            {
                // Host cancellation is authoritative, including TOKEN IDENTITY. The
                // downloader may have faulted with its own timeout/cancellation token
                // while reacting to the request; normalize that race to the exact
                // configured source-processing token — or, for a deferred materialization
                // cancelled by the evaluation that requested it, to the active linked token
                // — instead of leaking the downloader's.
                ThrowIfCancellationRequested();
                throw; // Unreachable; keeps the compiler's flow analysis explicit.
            }
            catch (Exception ex)
            {
                // Cancellation is authoritative even if the downloader surfaced a different
                // exception while reacting to it. Only a still-active token permits a fetch
                // diagnostic (including downloader-owned cancellation/timeout exceptions).
                ThrowIfCancellationRequested();
                ReportFetchFailure(moduleUrl, ex, site);
                return RefuseLoad(load);
            }

            if (source is null)
            {
                ReportError(DiagnosticCode.LoadFetchFailed, $"load: fetch for '{moduleUrl}' returned no source text.", site);
                return RefuseLoad(load);
            }

            // Per-module source-length ceiling, checked after download and before parsing, so an
            // oversized module never allocates tokens or nodes.
            if (!_budget.SourceLengthWithinLimit(source.Length))
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.ModuleSourceLengthExceeded(
                    moduleUrl, source.Length, _budget.MaxSourceLength, site));
                return RefuseLoad(load);
            }

            // Aggregate-source ceiling: reserved only for text accepted for parsing; a rejected
            // reservation leaves the aggregate unchanged (the module slot stays consumed — the
            // download happened). Eager cancellation rolls this active frame's aggregate
            // reservation back while unwinding. Deferred attempts keep it to bound repeat parsing.
            // This accepted length is what the module contributes, once, to its own resolved
            // closure and to the closure of every view that resolves it (the cache commit below).
            var requestedTotal = checked(_budget.AggregateSource + source.Length);
            if (!_budget.TryReserveAggregate(source.Length))
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.AggregateSourceLengthExceeded(
                    moduleUrl,
                    source.Length,
                    requestedTotal,
                    _budget.MaxAggregateSourceLength,
                    site));
                return RefuseLoad(load);
            }

            hasAggregateReservation = true;
            reservedSourceLength = source.Length;

            // Parse the fetched source as raw syntax, then elaborate nested loads
            // locally. This parse RUNS ABOVE the loader's live traversal frames, so
            // it starts with the conservative stack debt computed before the fetch:
            // the parser's cumulative recursion budget then bounds loader frames plus
            // parser frames TOGETHER (see NestedParseStackDebt for the combined
            // stack proof). A module whose nesting no longer fits the indebted
            // budget is rejected by the parser at the crossing token, and reported
            // here on the established load channel at the load site.
            ThrowIfCancellationRequested();
            // The module's own lexical and syntax diagnostics are summarized at the load site
            // below, never spliced into this document's list, so they go to a bag of their own —
            // of the run's capacity, so a malformed module never holds more than one list's
            // worth while it is classified (classification reads reported codes, not stored ones).
            // Clause-family duplicate detection inside this parse observes the configured
            // source-processing token first, then the active (materialization-linked) token, with
            // the same identity rule as ThrowIfCancellationRequested (SEC-03).
            var syntaxResult = Parser.ParseSyntax(
                source,
                parseStackDebt,
                _budget.CreateDiagnosticBag(),
                ComparisonObservations,
                _sourceProcessingCancellationToken,
                _cancellationToken);

            if (syntaxResult.HasErrors)
            {
                ReportLoadedSourceError(syntaxResult, moduleUrl, source, site);
                return RefuseLoad(load);
            }

            // Propagate any non-error diagnostics (with context). The prefix is
            // presentation only; the structured code travels unchanged so the
            // nested diagnostic keeps its semantic family through the re-wrap. The
            // diagnostic's own span is positioned in the MODULE's text and never
            // leaves the loader: like the parse errors above, it is reported
            // at the site the current document wrote, so the parse result of this
            // document stays in this document's coordinate space.
            foreach (var diag in syntaxResult.Diagnostics)
            {
                _sink.Report(
                    diag.Code,
                    diag.Severity,
                    site,
                    (moduleUrl, diag.Message),
                    static report => $"[while loading {ModuleLoadTarget.EchoWrittenText(report.moduleUrl)}] {report.Message}");
            }

            // The nested walk's errors decide whether the module may be cached, by COUNT: the
            // run's bag may already be full, and a full bag must not make a failing module cacheable.
            var nestedErrorsBefore = _sink.ReportedErrorCount;

            // Cumulative structural budget, post-parse half: the parent modules' live
            // traversal levels, this load site's own path depth, and the fixed splice
            // allowance all count against the one measured ceiling the loader's
            // recursion is proven safe under, so the fetched module's tree must fit
            // the REMAINING allowance. Judged iteratively BEFORE the nested recursive
            // traversal (the unsafe tree is never walked recursively and never
            // rendered into the diagnostic); an unsafe nesting is one structured
            // diagnostic and a refused load (RefuseLoad). The committed source
            // reservation deliberately stays charged, exactly like a module whose
            // content fails to parse.
            if (AstStructuralPreflight.Check(
                    syntaxResult.SyntaxRoot,
                    nestedAllowance,
                    AstConsumerProfile.FullyRecursive) is not null)
            {
                ReportSourceProcessingDiagnostic(SourceProcessingDiagnostics.ModuleNestingTooDeep(
                    moduleUrl, MaxTraversalDepth, site));
                return RefuseLoad(load);
            }

            // The source-coordinate boundary: the parsed module's own coordinates end here.
            // What crosses into this document's result is the module's locationless import
            // view (see ToImportView), taken once, before the nested loads inside it are
            // elaborated and before it can enter the cache, so every later splice shares
            // one caller-independent view.
            ThrowIfCancellationRequested();
            var importView = ToImportView(syntaxResult.SyntaxRoot);

            // Recursively elaborate any load calls in the fetched module. The fetched
            // tree gets its own load-bearing pre-scan so its load-free subtrees take
            // the synchronous walk too. Loads written inside the module have no span of
            // their own: their diagnostics are positioned at THIS load's site. The scan also
            // yields the module's static load targets, recorded with its cache entry.
            var loadTargets = MarkLoadBearingModule(importView);
            Algorithm elaborated;
            // The module's frame: its cache-hit splices charge this ledger, and every module it
            // splices — fetched or cached — joins the closure the ledger gathers.
            moduleLedger = new SpliceLedger
            {
                IsMaterialization = _spliceLedger.IsMaterialization,
                Closure = new ResolvedModuleClosure.Builder(this),
            };
            using (EnterNestedTraversal(traversalBase, site, moduleLedger))
            {
                elaborated = await RouteAlgorithmAsync(importView, LoadContext.TopLevel, depth: 1)
                    .ConfigureAwait(false);
            }

            // Cancellation never commits a partial module. This check also observes cancellation
            // requested during parsing or recursive elaboration before the cache write.
            ThrowIfCancellationRequested();

            // Mark the module root BEFORE caching so cache hits splice the same marked
            // instance: the mark is where the front end and the semantic model recognize
            // an import view (its own content carries no source locations).
            if (elaborated is Algorithm.User moduleRoot)
                elaborated = moduleRoot with { IsModuleElaborated = true };
            if (_sink.ReportedErrorCount == nestedErrorsBefore)
            {
                // The frame's closure now holds every module this walk spliced: seal it with the
                // module itself and cache it with the view. A module whose walk failed or was
                // abandoned never gets here, and its builder is dropped with its ledger.
                var closure = CompleteResolvedClosure(moduleUrl, moduleLedger.Closure!, reservedSourceLength);
                _cache[moduleUrl] = new CachedModule(elaborated, closure, loadTargets);
                moduleLedger = null; // A completed frame keeps the splices its own walk charged.

                // During a deferred materialization, a fetched module's splice is checked like a
                // cache hit's, now that its load targets are recorded: the module stays cached
                // (it is valid; its download stays charged), only this splice is refused. A
                // module whose own elaboration failed is not checked: it is not cached, and its
                // failure already fails the attempt.
                if (RefusesCycleClosingSplice(moduleUrl, load))
                    return RefuseLoad(load);

                // The enclosing frame spliced this module (its ledger is current again): the
                // enclosing module's closure holds everything this one resolved.
                _spliceLedger.Closure?.Add(closure);
            }

            return new Expr.AlgorithmExpr(elaborated) { Span = load.Span };
        }
        catch (OperationCanceledException) when (IsCancellationRequested && !_spliceLedger.IsMaterialization)
        {
            // Abandoned source is not cached. Its aggregate reservations — its own source and
            // the splices its walk made — can be released, but the downloader invocation
            // already occurred and must stay charged. Nested modules that completed keep theirs.
            _budget.RollbackAggregate((hasAggregateReservation ? reservedSourceLength : 0) + (moduleLedger?.Charged ?? 0));

            throw;
        }
        finally
        {
            // An uncached deferred module contributes no view. Its splices still belong to
            // this attempt, so pass them up until they reach the attempt's own ledger.
            if (moduleLedger is { IsMaterialization: true })
                _spliceLedger.Charged += moduleLedger.Charged;
            _inProgress.Exit(moduleUrl);
            _budget.ExitModule();
        }
    }

    // ── Stack reserve backstop ──────────────────────────────────────────────

    // Every walk level (both walks, the load-bearing pre-scan, and the import-view rewrite)
    // probes the runtime's execution-stack reserve through the front end's ONE probe,
    // FrontEndStack.Ensure — the async twins' heavier state-machine frames sit ABOVE
    // synchronous subtree walks on the same stack, so the synchronous walk needs the probe
    // too. The structural gates bound the composition's SHAPE; they cannot bound the stack
    // a walk starts on (a deferred materialization runs on whatever stack evaluation has
    // already used) nor what a level costs, so the probe — not the calibration — is what
    // keeps every accepted composition from overflowing. It can only stop an elaboration
    // EARLIER than a physical overflow would, never change one that has host stack headroom.
    // On failure the walk unwinds via the probe's control exception (budget frames release
    // through their finally blocks), and ElaborateAsync and the deferred materialization
    // each report one structured ModuleElaborationStackExhausted diagnostic with their
    // established placeholder. A nested module's PARSE refuses through the parser's own
    // budget diagnostic instead (classified as ModuleNestingTooDeep at the load site).

    // ── Error reporting ──────────────────────────────────────────────────────

    /// <summary>
    /// Reports the downloader's failure to fetch <paramref name="moduleUrl"/> as the one
    /// <see cref="DiagnosticCode.LoadFetchFailed"/> diagnostic at <paramref name="site"/>, quoting
    /// the failure's details through <see cref="ModuleLoadTarget.EchoDownloaderFailure"/>: the
    /// host's message can carry remote-controlled text (a status reason, a response excerpt), so
    /// it is echoed bounded and with control characters escaped, and reading it runs host code
    /// (<see cref="Exception.Message"/> is virtual), so a getter that throws leaves a fixed
    /// description instead of an exception escaping the fetch boundary. Cancellation requested
    /// while that host code ran is as authoritative as cancellation the downloader raced: it is
    /// thrown here, with the established token identity, and nothing is reported. A synchronous
    /// leaf, kept out of line, so its temporaries never join <see cref="FetchAndSpliceAsync"/>'s
    /// state machine or frame on the nested-load spine.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private void ReportFetchFailure(string moduleUrl, Exception failure, SourceSpan? site)
    {
        var details = ModuleLoadTarget.EchoDownloaderFailure(failure);
        ThrowIfCancellationRequested();
        ReportError(DiagnosticCode.LoadFetchFailed, $"load: failed to fetch '{moduleUrl}': {details}", site);
    }

    private static string BuildLoadedSourceParseErrorMessage(string moduleUrl, string source)
    {
        var sourceDescription = LooksLikeHtml(source)
            ? "the URL returned HTML instead of KatLang source"
            : "the downloaded content is not valid KatLang source";

        return $"load: cannot load '{moduleUrl}': {sourceDescription}. " +
            "Check that the URL is correct and points directly to a KatLang .kat file.";
    }

    /// <summary>
    /// Summarizes one failed module parse at its import site. The first reserved declaration's
    /// module-relative position belongs in the message. A structural refusal keeps its own code.
    /// </summary>
    private void ReportLoadedSourceError(SyntaxParseResult syntax, string moduleUrl, string source, SourceSpan? site)
    {
        var declaration = syntax.FirstReservedBindingName;
        var target = declaration.HasValue ? ModuleLoadTarget.EchoWrittenText(moduleUrl) : moduleUrl;
        DiagnosticCode code;
        string message;
        if (HasStructuralBudgetDiagnostic(syntax))
        {
            code = DiagnosticCode.ModuleNestingTooDeep;
            message = BuildLoadedSourceNestingErrorMessage(target);
        }
        else if (declaration.HasValue)
        {
            code = DiagnosticCode.ReservedLoadBinding;
            message = $"load: cannot load '{target}'.";
        }
        else
        {
            code = DiagnosticCode.InvalidLoadedSource;
            message = BuildLoadedSourceParseErrorMessage(moduleUrl, source);
        }

        if (declaration is { } position)
            message += $" The module declares `load` at line {position.Line}, column {position.Column}. " +
                "The name is reserved for module imports. Rename that declaration and its uses in the module.";

        ReportError(code, message, site);
    }

    /// <summary>
    /// True when a nested module's parse failed on the parser's cumulative recursion
    /// budget (which includes this loader's live-frame stack debt) or on the raw-syntax
    /// structural depth preflight, so the failure is a position-dependent nesting
    /// rejection rather than invalid module content. Classified by the diagnostics'
    /// structured <see cref="DiagnosticCode"/> families, never by message text; the
    /// per-chain <see cref="DiagnosticCode.ExpressionChainTooDeep"/> budget carries no
    /// loader stack debt and deliberately stays invalid-content, exactly as before. Read from
    /// the codes the parse REPORTED — a module with more lexical errors than one list keeps
    /// reports its nesting failure after its bag is full, and the classification must not
    /// change with the diagnostic budget.
    /// </summary>
    private static bool HasStructuralBudgetDiagnostic(SyntaxParseResult syntaxResult)
        => syntaxResult.Diagnostics.HasReported(DiagnosticCode.NestingTooDeep)
            || syntaxResult.Diagnostics.HasReported(DiagnosticCode.AstDepthLimitExceeded);

    private static string BuildLoadedSourceNestingErrorMessage(string moduleUrl)
        => $"load: loading '{moduleUrl}' at this position would nest module source too deeply to parse safely "
            + "(cumulative structural budget across the module chain). "
            + "Move the load closer to the top level of its module, or split the module chain into smaller modules.";

    private static bool LooksLikeHtml(string source)
    {
        var trimmed = source.TrimStart();
        return trimmed.StartsWith("<!doctype", StringComparison.OrdinalIgnoreCase) ||
            trimmed.StartsWith("<html", StringComparison.OrdinalIgnoreCase) ||
            trimmed.StartsWith("<head", StringComparison.OrdinalIgnoreCase) ||
            trimmed.StartsWith("<body", StringComparison.OrdinalIgnoreCase);
    }

    private void ReportError(DiagnosticCode code, string message, SourceSpan? span)
        => _sink.Report(code, message, span);

    private void ReportSourceProcessingDiagnostic(Diagnostic diagnostic)
        => _sink.Add(diagnostic);
}
