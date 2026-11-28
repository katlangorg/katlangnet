using System.Collections.Immutable;

namespace KatLang.Semantics;

/// <summary>
/// Builds source-backed KatLang semantic information for editor tooling.
/// The model follows KatLang language rules such as ownership-first lookup,
/// public-only opens, explicit ordinary clause parameters, implicit
/// parameters, and conditional branch binders.
/// </summary>
public static class SemanticModelBuilder
{
    /// <summary>
    /// Builds a semantic model from an elaborated KatLang root algorithm — typically a
    /// host-built root, since a <see cref="ParseResult"/> is modeled through
    /// <see cref="Build(ParseResult)"/>, which also carries the host operations the parse
    /// resolved names against. An unresolved <c>load</c> directive in the root is modeled as
    /// a module the model does not have (see <see cref="Build(ParseResult)"/>), never an
    /// error. Throws <see cref="ArgumentException"/> for a structurally unsafe preconstructed
    /// root (structural AST depth beyond the front-end structural gate, or a cyclic node
    /// graph) — checked non-recursively before any recursive walk, so an unsafe host-built
    /// tree cannot overflow the CLR stack. Roots from <see cref="Parser.Parse(string)"/>
    /// always pass.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="root"/> is null.</exception>
    /// <exception cref="ArgumentException">The root is structurally unsafe.</exception>
    /// <exception cref="InvalidOperationException">Static analysis exhausted its finite resource budget.</exception>
    public static SemanticModel Build(Algorithm root)
    {
        ArgumentNullException.ThrowIfNull(root);
        return BuildElaborated(root, argumentName: nameof(root));
    }

    /// <summary>
    /// Builds a semantic model of an elaborated host root with explicit immutable resource
    /// policy. The structural-analysis ceiling in <paramref name="sourceProcessingLimits"/>
    /// governs newly admitted facts; an exact completed publication is reused without a new
    /// admission. Other source-processing limits concern parsing and module loading, which
    /// this method does not perform. No model is returned after resource refusal or cancellation.
    /// </summary>
    /// <exception cref="ArgumentNullException">The root or limits are null.</exception>
    /// <exception cref="ArgumentException">The root is structurally unsafe.</exception>
    /// <exception cref="InvalidOperationException">Static analysis exhausted its finite resource budget.</exception>
    /// <exception cref="OperationCanceledException">The cancellation token was canceled.</exception>
    public static SemanticModel Build(Algorithm root, SourceProcessingLimits sourceProcessingLimits,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(root);
        ArgumentNullException.ThrowIfNull(sourceProcessingLimits);
        return BuildElaborated(root, argumentName: nameof(root), sourceProcessingLimits: sourceProcessingLimits,
            cancellationToken: cancellationToken);
    }

    /// <summary>
    /// Observed build for the shared-AST-graph (DAG) complexity regressions: the builder
    /// records its expression and algorithm visits on <paramref name="observations"/>.
    /// </summary>
    internal static SemanticModel Build(Algorithm root, FrontEndTraversalObservations? observations)
        => BuildElaborated(root, observations);

    /// <summary>
    /// Builds a semantic model from a result of the public <see cref="Parser"/> entry points —
    /// the supported editor-tooling path — whatever the parse's configuration and outcome. A
    /// result with <see cref="ParseResult.HasErrors"/> set is modeled from its recovery tree.
    /// Semantic inspection never requires module resolution: a program whose module is
    /// MISSING — parsed WITHOUT a downloader (<see cref="RunOptions.DownloadCode"/>; source
    /// loading is async-only, through <see cref="Parser.ParseAsync(string, RunOptions)"/>), or
    /// with a load that module elaboration refused (a failed fetch, a refused target, invalid
    /// module source) — keeps each unresolved directive in its provisionally elaborated root,
    /// and the model treats every such module as one it does not have, exactly like a
    /// deferred branch module: it performs no module I/O, invents no member of the missing
    /// module, classifies a name the module could supply as
    /// <see cref="IdentifierClassification.DeferredModuleReference"/> (indeterminate, never an
    /// error), and models everything else — declarations, references, scopes, completion, and
    /// property metadata — exactly as it would with the module absent from the lookup chain.
    /// </summary>
    /// <exception cref="ArgumentNullException"><paramref name="parseResult"/> is null.</exception>
    /// <exception cref="ArgumentException">The elaborated root is structurally unsafe
    /// (see <see cref="Build(Algorithm)"/>); never the case for a parser-produced result.</exception>
    /// <exception cref="InvalidOperationException">Static analysis exhausted its finite resource budget.</exception>
    /// <remarks>A result parsed with <see cref="RunOptions.HostOperations"/> is modeled against
    /// the same host-extended prelude its elaboration resolved names against, so an operation's
    /// references classify as prelude members (and complete as visible names) exactly where
    /// parameter detection and the evaluator select them.</remarks>
    public static SemanticModel Build(ParseResult parseResult)
    {
        ArgumentNullException.ThrowIfNull(parseResult);
        return BuildElaborated(parseResult.Root, observations: null, parseResult.HostOperations, nameof(parseResult));
    }

    /// <summary>
    /// Test-only construction knobs of scope visibility storage (FE-4b). None of them may change
    /// any model content: <see cref="ForceBulk"/> pins every layer to one application path,
    /// <see cref="CollideNodeHashes"/> makes every tree-node intern key hash alike,
    /// <see cref="PriorityOverride"/> replaces the builder's private random per-name treap priority
    /// with a deterministic function of the name (<see cref="VisibilityTreeBuilder.PriorityOverride"/>),
    /// and <see cref="RescanReference"/> selects the pre-parking reference: every scope close rescans
    /// every unfinished metadata entry (<c>Builder.RegisterVisibleMetadataByRescan</c>) and every
    /// deferred-reference walk re-evaluates each level's opens instead of reading its frame's answer.
    /// </summary>
    internal sealed record VisibilityConstructionOptions(
        bool? ForceBulk = null,
        bool CollideNodeHashes = false,
        Func<string?, int>? PriorityOverride = null,
        bool RescanReference = false);

    /// <summary>
    /// Observed build of a parse result (tests): records the builder's walk and scope-visibility
    /// construction work on <paramref name="observations"/>, under optional construction knobs, and
    /// observes <paramref name="cancellationToken"/> at the walk's cancellation checkpoints exactly as
    /// the cancellable public entry does (the observer's hook can place a cancellation there).
    /// </summary>
    internal static SemanticModel Build(
        ParseResult parseResult,
        FrontEndTraversalObservations? observations,
        VisibilityConstructionOptions? visibilityOptions = null,
        CancellationToken cancellationToken = default)
        => BuildElaborated(parseResult.Root, observations, parseResult.HostOperations, nameof(parseResult), visibilityOptions: visibilityOptions,
            cancellationToken: cancellationToken);

    /// <summary>
    /// The FE-4b differential oracle (tests): builds the model and, for each of its
    /// <see cref="SemanticModel.ScopeVisibilities"/> in order, the scope's eager reference
    /// enumeration — the pre-FE-4b per-scope chain walk, independent of the persistent storage.
    /// </summary>
    internal static (SemanticModel Model, IReadOnlyList<IReadOnlyList<VisibleSymbol>> EagerReference) BuildWithEagerVisibilityReference(
        ParseResult parseResult,
        VisibilityConstructionOptions? visibilityOptions = null)
    {
        ArgumentNullException.ThrowIfNull(parseResult);
        return BuildWithEagerVisibilityReference(parseResult.Root, parseResult.HostOperations, visibilityOptions);
    }

    /// <summary>The differential oracle over an elaborated (possibly host-built) root.</summary>
    internal static (SemanticModel Model, IReadOnlyList<IReadOnlyList<VisibleSymbol>> EagerReference) BuildWithEagerVisibilityReference(
        Algorithm root,
        HostOperations? hostOperations,
        VisibilityConstructionOptions? visibilityOptions = null)
    {
        ArgumentNullException.ThrowIfNull(root);
        var eagerReference = new Dictionary<ScopeVisibility, IReadOnlyList<VisibleSymbol>>(ReferenceEqualityComparer.Instance);
        var model = BuildElaborated(root, observations: null, hostOperations, nameof(root), eagerReference, visibilityOptions);
        return (model, model.ScopeVisibilities.Select(scope => eagerReference[scope]).ToList());
    }

    private static SemanticModel BuildElaborated(
        Algorithm elaboratedRoot,
        FrontEndTraversalObservations? observations = null,
        HostOperations? hostOperations = null,
        string argumentName = "elaboratedRoot",
        Dictionary<ScopeVisibility, IReadOnlyList<VisibleSymbol>>? eagerReference = null,
        VisibilityConstructionOptions? visibilityOptions = null,
        SourceProcessingLimits? sourceProcessingLimits = null,
        CancellationToken cancellationToken = default)
    {
        cancellationToken.ThrowIfCancellationRequested();
        // Semantic modeling walks the tree recursively, and the public Build overloads
        // accept preconstructed (host-built) roots, so the same non-recursive structural
        // preflight that protects the evaluator entry points must run before any
        // recursive walk here. Roots produced by Parser.Parse are already within the hard
        // ceiling and pass unchanged.
        // The builder's own recursive walk measures in the fat-frame class (building a
        // 640-node spine overflows a 512 KiB thread; a 300-node one completes within
        // it), so semantic modeling shares the evaluation/elaboration structural
        // ceiling. Roots from Parser.Parse are already elaboration-gated to the same
        // bound — the front end judges every tree it publishes, after the passes that
        // deepen it (FrontEndPipeline.RejectOverDeepElaboration) — and pass unchanged.
        if (AstStructuralPreflight.Check(
                elaboratedRoot,
                EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.FullyRecursive) is { } rejection)
        {
            throw new ArgumentException(
                rejection.Kind == AstStructuralViolation.CycleDetected
                    ? "Semantic model building requires an acyclic AST: the supplied root reaches itself again through its own children."
                    : "Semantic model building requires a structurally safe AST: the supplied root exceeds the structural AST depth limit of "
                        + $"{EvaluationLimits.MaxSupportedAstDepth} nodes, which protects the host process from stack overflow.",
                argumentName);
        }

        // An unresolved `load` directive is an analysis state, not an invariant violation: the
        // front end publishes a provisional elaboration around each one whose module is missing
        // — unavailable or refused (FrontEndPipeline.FinalizeElaboration) — and the builder
        // models it like a deferred module region's unmaterialized load
        // (OwnsDeferredModuleOpen, IsDeferredModulePlaceholder).
        try
        {
            var context = AnalyzedStaticStructures.ForBoundAst(elaboratedRoot, hostOperations,
                sourceProcessingLimits: sourceProcessingLimits, cancellationToken: cancellationToken);
            var model = new Builder(observations, hostOperations, visibilityOptions, context.Facts, cancellationToken)
                .Build(elaboratedRoot, eagerReference);
            cancellationToken.ThrowIfCancellationRequested();
            return model;
        }
        catch (StaticQueryLimitExceededException error)
        {
            throw new InvalidOperationException("Semantic model building exhausted the static-analysis resource budget.", error);
        }
    }

    /// <summary>
    /// Builds <see cref="PreludeCatalog.Symbols"/> from the same signature-only
    /// prelude the semantic model resolves against.
    /// </summary>
    internal static IReadOnlyList<VisibleSymbol> CreatePreludeCatalogSymbols()
        => Builder.CreatePreludeCatalog();

    /// <summary>
    /// Builds <see cref="PreludeCatalog.DotIntrinsicSymbols"/> from the builder's one table of
    /// dot-only intrinsics (<c>Builder.DotIntrinsics</c>).
    /// </summary>
    internal static IReadOnlyList<VisibleSymbol> CreateDotIntrinsicCatalogSymbols()
        => Builder.CreateDotIntrinsicCatalog();

    private sealed class Builder
    {
        private static readonly Algorithm.User MathAlgorithm = BuiltinRegistry.CreateMathAlgorithm(MathAlgorithmFlavor.SignatureOnly);
        private static readonly Algorithm.User PreludeAlgorithm = BuiltinRegistry.CreateSemanticPreludeAlgorithm(MathAlgorithm);
        private static readonly ScopeFrame PreludeScope = CreatePreludeScope();

        // The editor's dot-only intrinsics, the ONE place each is declared: the miss-route classifier
        // (`DotMissIntrinsic`) selects a row by its name, and the dot-intrinsic catalog lists the rows,
        // so resolution, hover and completion share one PropertyInfo per intrinsic. Name-ordered
        // (ordinal), like every other catalog. The names are the front end's (`AstHelpers`, whose
        // `UsesDotMissIntrinsic` every static consumer reads); what an intrinsic does is the
        // evaluator's. Each is receiver-only, so its one signature surface is the dot style.
        private static readonly ImmutableArray<PropertyInfo> DotIntrinsics =
        [
            // `.Algorithm` (META-S3-1): bare, it reads the captured callee's value; with an argument
            // list, it calls the captured callee afresh with exactly those arguments.
            CreateDotIntrinsicPropertyInfo(AstHelpers.AlgorithmIntrinsicName, "reference.Algorithm(arguments)"),
            // `.Arguments` (CallReference S2) has no argument list: it reads the lazy argument view of
            // the call reference that is the receiver's value.
            CreateDotIntrinsicPropertyInfo(AstHelpers.ArgumentsIntrinsicName, "reference.Arguments"),
            // `.Invoke()` (CallReference S1) has an explicit empty argument list: it executes the call
            // reference that is the receiver's value.
            CreateDotIntrinsicPropertyInfo(AstHelpers.InvokeIntrinsicName, "reference.Invoke()"),
            // `.string` (DOT-08) has no plain-call form and no written arguments.
            CreateDotIntrinsicPropertyInfo(AstHelpers.StringIntrinsicName, "value.string"),
        ];

        private readonly List<IdentifierOccurrence> _identifierOccurrences = [];
        private readonly List<DeclarationOccurrence> _declarations = [];
        private readonly List<IdentifierResolution> _identifierResolutions = [];
        private readonly List<PropertyInfo> _propertyInfos = [];
        private readonly HashSet<PropertyInfo> _seenPropertyInfos = new(ReferenceEqualityComparer.Instance);
        // Declaration resolution carries the canonical occurrence object, and this
        // identity map links exactly that object to its property: a value-equal DTO
        // (host-built trees may share declaration nodes; a consumer may construct one)
        // is never a key.
        private readonly Dictionary<DeclarationOccurrence, PropertyInfo> _propertyInfoByDeclaration =
            new(ReferenceEqualityComparer.Instance);

        // MODULE PROVENANCE. Every algorithm node inside a load-elaborated module subtree
        // (`Algorithm.User.IsModuleElaborated`, set by ModuleLoader on the spliced module
        // root — the document root itself never counts: a host analyzing a module directly
        // makes that module's text the current document). Nothing inside such a subtree is
        // a site of the current document: no declaration occurrence, reference site,
        // classification site, or scope region may be emitted for it, and a document
        // reference that resolves to one of its properties targets a LOCATIONLESS property
        // (no declaration occurrence, no parameter or clause-head spans). The set is
        // collected structurally before the walk because property symbols are created
        // lazily by lookups — a document body declared before `M = load('url')` can reach
        // a nested module algorithm through `open M.Sub` before the walk enters the
        // module — so the walk position alone cannot classify an owner; the region
        // stack's inherited suppression (OpenScopeRegion) is this set's walk-time
        // projection and gates the sites the walk itself creates. The subtree's own nodes
        // carry no source locations at all (a spliced module is its locationless import
        // view — ModuleLoader.ToImportView), so a module node a host DAG moves under a
        // document-owned parent cannot anchor a document site either: no span filtering by
        // provenance is needed, and none by span identity is possible.
        private readonly HashSet<Algorithm> _moduleProvidedAlgorithms = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Property, SymbolDefinition> _propertySymbolCache =
            new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Algorithm, IReadOnlyList<VisibleSymbol>> _memberSymbolCache =
            new(ReferenceEqualityComparer.Instance);
        private Dictionary<Algorithm, HashSet<Algorithm>>? _deconstructionSourceAlgorithms;
        private readonly List<ScopeVisibility> _scopeVisibilities = [];
        private readonly List<ScopeRegionBuilder> _regionStack = [];

        // DAG-safety (M4): the semantic model is OCCURRENCE-oriented — an identifier site is a
        // node with a span, analyzed under the scope frame it stands in — so a node reached
        // again under the SAME frame (a shared subtree referenced twice from one body, a
        // property value shared by two properties of one body) is the same occurrence and is
        // analyzed once. The per-frame visit memos below key on node reference plus frame
        // reference (algorithms additionally on the extra-parameter table a branch supplies, so
        // a body shared by two families with their own binder declarations stays one analysis
        // PER FAMILY: its binder references resolve to different declarations). They live in
        // this builder, never on the frames — the prelude frame is process-lifetime and shared.
        private readonly Dictionary<ScopeFrame, FrameVisits> _visitsByFrame = new(ReferenceEqualityComparer.Instance);

        // FE-3: per-build editor metadata of shared implicit-signature templates.
        private readonly TemplatePropertyMetadataCache _templateMetadata = new();
        private readonly FrontEndTraversalObservations? _observations;

        // FE-4b: the per-build constructor (and intern table) of every scope visibility tree.
        private readonly VisibilityTreeBuilder _visibilityTrees;

        // The prelude this build resolves against: the process-shared one, or — for a parse
        // configured with host operations — that same prelude extended with the operations'
        // signature-only wrappers (HostOperations.ExtendSemanticPrelude), exactly the prelude
        // parameter detection resolved the program against. The builtin, Math, and alias
        // property objects are the shared ones either way, so their classification is unchanged.
        private readonly Algorithm.User _preludeAlgorithm;
        private readonly Algorithm? _mathAlgorithm = MathAlgorithm;
        private readonly ScopeFrame _preludeScope;
        private readonly IReadOnlyList<VisibleSymbol> _preludeSymbols;
        private readonly IReadOnlySet<string>? _hostOperationNames;

        private readonly StaticLookupFacts? _lookupFacts;

        // The cancellable entry's token, shared by the AST walk, metadata registration, deferred lookup
        // and scope emission. Tokenless builds use the default.
        private readonly CancellationToken _cancellationToken;

        // VisibilityConstructionOptions.RescanReference (tests only): the pre-parking registration and
        // deferred-ownership walk, the differential oracle of both.
        private readonly bool _rescanReference;

        public Builder(FrontEndTraversalObservations? observations, HostOperations? hostOperations = null,
            VisibilityConstructionOptions? visibilityOptions = null, StaticLookupFacts? completed = null,
            CancellationToken cancellationToken = default)
        {
            _observations = observations;
            _cancellationToken = cancellationToken;
            _rescanReference = visibilityOptions?.RescanReference == true;
            _openMemberIndexes = new OpenMemberIndexCache(observations);
            _visibilityTrees = new VisibilityTreeBuilder(observations, visibilityOptions?.CollideNodeHashes == true)
            {
                ForceBulk = visibilityOptions?.ForceBulk,
                PriorityOverride = visibilityOptions?.PriorityOverride,
            };
            _lookupFacts = completed;
            if (completed is not null)
            {
                _hostOperationNames = hostOperations?.Operations.Select(static operation => operation.Name).ToHashSet(StringComparer.Ordinal);
                _preludeAlgorithm = (Algorithm.User)completed.Prelude;
                _mathAlgorithm = completed.Member(completed.PreludeKey, BuiltinRegistry.MathModuleName) is { } mathKey
                    ? completed.Facts(mathKey)?.Body : null;
                _preludeScope = new ScopeFrame(null, new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal),
                    ElaboratedScopeLookup.CreateScope(_preludeAlgorithm, memberIndexes: _openMemberIndexes,
                        completedContext: completed.Context(completed.PreludeKey)));
                _preludeSymbols = CreatePreludeCatalog(_preludeAlgorithm, _hostOperationNames, _mathAlgorithm);
                return;
            }
            if (hostOperations is null || hostOperations.Operations.Count == 0)
            {
                _preludeAlgorithm = PreludeAlgorithm;
                _preludeScope = PreludeScope;
                _preludeSymbols = PreludeCatalog.Symbols;
                return;
            }

            _hostOperationNames = hostOperations.Operations
                .Select(static operation => operation.Name)
                .ToHashSet(StringComparer.Ordinal);
            _preludeAlgorithm = hostOperations.ExtendSemanticPrelude(PreludeAlgorithm);
            _preludeScope = new ScopeFrame(
                parent: null,
                parameters: new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal),
                ElaboratedScopeLookup.CreateScope(_preludeAlgorithm, memberIndexes: _openMemberIndexes));
            _preludeSymbols = CreatePreludeCatalog(_preludeAlgorithm, _hostOperationNames, _mathAlgorithm);
        }

        // This build's shared open-target member indexes: every level this build derives — from the
        // process-shared prelude level too, which never carries one — gets it explicitly, so K
        // levels opening one target build its public-member index once, and the cache dies with
        // the build (a model retains no scope level).
        private readonly OpenMemberIndexCache _openMemberIndexes;

        /// <summary>
        /// Whether ordinary lexical dot-call fallback may inject a receiver into a prelude
        /// member: every runtime prelude builtin, Math member, and alias; a host operation by
        /// its own signature (it is a runtime prelude member like any other); never a
        /// front-end-only catalog entry such as <c>load</c>.
        /// </summary>
        private static bool? PreludeDotCallSupport(string name, IReadOnlySet<string>? hostOperationNames)
        {
            if (BuiltinRegistry.IsRuntimePreludeName(name))
                return true;

            // Null lets the wrapper's own signature decide (a zero-parameter operation has no
            // receiver to inject), exactly as for an ordinary property.
            return hostOperationNames?.Contains(name) == true ? null : false;
        }

        private SharedBodyCensus? _sharedBodies;
        private RegionFreeNames? _regionNames;
        private readonly HashSet<(CompletedBodyRegion Region, object? Binders)> _analyzedRegions = [];

        private sealed class FrameVisits
        {
            public HashSet<Expr>? ValueExpressions;

            /// <summary>
            /// Call and dot-call argument bundles analyzed under this frame, per enclosing scope
            /// region: a bundle shared by several call nodes (implicit lifting's synthesized
            /// arguments, FE-2) is one analysis, exactly like a shared node. The region is part of
            /// the key because a slot visit also extends the CURRENT region, and one frame (the
            /// prelude's, for open targets) can be entered from several regions.
            /// </summary>
            public HashSet<(OutputBundle Bundle, ScopeRegionBuilder? Region)>? CallArguments;

            public HashSet<Expr>? OpenExpressions;

            public HashSet<AlgorithmVisitKey>? Algorithms;

            public Dictionary<Expr, bool>? DeferredReceivers;

            public Dictionary<Expr, bool>? RuntimeReceivers;
        }

        /// <summary>An algorithm node plus the extra-parameter table it was visited with, both by reference.</summary>
        private readonly struct AlgorithmVisitKey(Algorithm algorithm, object? extraParameters) : IEquatable<AlgorithmVisitKey>
        {
            private readonly Algorithm _algorithm = algorithm;
            private readonly object? _extraParameters = extraParameters;

            public bool Equals(AlgorithmVisitKey other)
                => ReferenceEquals(_algorithm, other._algorithm) && ReferenceEquals(_extraParameters, other._extraParameters);

            public override bool Equals(object? obj) => obj is AlgorithmVisitKey other && Equals(other);

            public override int GetHashCode()
                => HashCode.Combine(
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_algorithm),
                    _extraParameters is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_extraParameters));
        }

        private FrameVisits VisitsOf(ScopeFrame scope)
        {
            if (!_visitsByFrame.TryGetValue(scope, out var visits))
                _visitsByFrame[scope] = visits = new FrameVisits();
            return visits;
        }

        public SemanticModel Build(Algorithm root)
            => Build(root, eagerReference: null);

        public SemanticModel Build(Algorithm root, Dictionary<ScopeVisibility, IReadOnlyList<VisibleSymbol>>? eagerReference)
        {
            ModuleProvidedAlgorithmCollector.Collect(root, _moduleProvidedAlgorithms, _observations);
            _sharedBodies = SharedBodyCensus.Of(root);
            VisitAlgorithm(root, _preludeScope, extraParameters: null);
            EmitScopeVisibilities(eagerReference);

            var sortedIdentifierOccurrences = _identifierOccurrences
                .OrderBy(static occurrence => occurrence.Span, SpanComparer.Instance)
                .ToList();
            var sortedDeclarations = _declarations
                .OrderBy(static declaration => declaration.Span, SpanComparer.Instance)
                .ToList();
            var sortedIdentifierResolutions = _identifierResolutions
                .OrderBy(static resolution => resolution.Occurrence.Span, SpanComparer.Instance)
                .ToList();
            var sortedPropertyInfos = _propertyInfos
                .OrderBy(static property => property.Declaration?.Span, SpanComparer.Instance)
                .ThenBy(static property => property.Name, StringComparer.Ordinal)
                .ToList();
            var sortedScopeVisibilities = _scopeVisibilities
                .OrderBy(static scope => scope.Span is null ? 0 : 1)
                .ThenBy(static scope => scope.NestingDepth)
                .ThenBy(static scope => scope.Span, SpanComparer.Instance)
                .ToList();

            return new SemanticModel(
                root,
                sortedIdentifierOccurrences,
                sortedDeclarations,
                sortedIdentifierResolutions,
                sortedPropertyInfos,
                new Dictionary<DeclarationOccurrence, PropertyInfo>(
                    _propertyInfoByDeclaration,
                    ReferenceEqualityComparer.Instance),
                sortedScopeVisibilities)
            {
                PreludeSymbols = _preludeSymbols,
            };
        }

        private void VisitAlgorithm(
            Algorithm algorithm,
            ScopeFrame parentScope,
            IReadOnlyDictionary<string, SymbolDefinition>? extraParameters,
            SourceSpan? regionSeedSpan = null,
            Pattern? branchPattern = null)
        {
            // Same algorithm, same parent frame, same (or no) extra-parameter table: the same
            // occurrence, analyzed once. An empty binder table is no table at all, so two
            // literal-pattern families sharing a body share its analysis.
            var visits = VisitsOf(parentScope);
            visits.Algorithms ??= [];
            if (!visits.Algorithms.Add(new AlgorithmVisitKey(algorithm,
                parentScope.PropertyScope.CompletedContext is not null && branchPattern is not null ? branchPattern
                    : extraParameters is { Count: > 0 } ? extraParameters : null)))
                return;

            // A shared body under a second parent whose free names select what they selected under the first is the same
            // analysis: one host-graph body records one set of occurrences, never one per path of a shared graph. The module
            // collector and the binder table keep their own regions; a body with no completed context stays per frame.
            if (_sharedBodies?.Holds(algorithm) == true && !algorithm.IsModuleRoot && algorithm is not Algorithm.Builtin
                && CompletedStructureContext.For(algorithm, parentScope.PropertyScope, branchPattern) is { } completed
                && CompletedBodyRegion.Of(completed.Facts, completed.Key, algorithm, _regionNames ??= new(new NameSetInterner())) is { } sharedRegion
                && !_analyzedRegions.Add((sharedRegion, extraParameters is { Count: > 0 } ? extraParameters : null)))
                return;

            FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelAlgorithm, _cancellationToken);
            _observations?.RecordSemanticModelAlgorithmVisit();
            switch (algorithm)
            {
                // A hoisted deconstruction RHS keeps its written owner's lookup context.
                // The synthetic storage property creates no editor scope or structural region.
                case Algorithm.User { IsAssignmentDeconstructionSource: true } source:
                    foreach (var row in source.Output)
                    {
                        FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelRow, _cancellationToken);
                        VisitExpr(row, parentScope);
                    }
                    break;
                // A callable alias is a scope body like a user algorithm's: its own opens and
                // declarations, and its one written row — the target reference, an ordinary
                // reference site (go-to-definition from the row reaches the target).
                case Algorithm.User or Algorithm.Alias:
                    VisitScopeBody(algorithm, parentScope, extraParameters, regionSeedSpan, branchPattern);
                    break;
                case Algorithm.Conditional conditional:
                    VisitConditionalAlgorithm(conditional, parentScope, regionSeedSpan, branchPattern);
                    break;
                case Algorithm.Builtin:
                    break;
                default:
                    throw new InvalidOperationException(
                        $"Unhandled Algorithm variant in {nameof(SemanticModelBuilder)}.{nameof(VisitAlgorithm)}: {algorithm.GetType().Name}.");
            }
        }

        private void VisitScopeBody(
            Algorithm algorithm,
            ScopeFrame parentScope,
            IReadOnlyDictionary<string, SymbolDefinition>? extraParameters,
            SourceSpan? regionSeedSpan = null,
            Pattern? branchPattern = null)
        {
            // The region — and with it the module-provenance suppression state — is
            // established BEFORE the scope is created: CreateScope registers the
            // algorithm's own declaration sites, which must already be gated.
            var region = OpenScopeRegion(algorithm, regionSeedSpan);
            var scope = CreateScope(algorithm, parentScope, extraParameters, branchPattern);
            ExtendRegionWithDeclarationAnchors(algorithm, extraParameters);

            foreach (var open in algorithm.Opens)
                VisitOpenExpression(open, scope);

            foreach (var property in algorithm.Properties)
                VisitAlgorithm(property.Value, scope, extraParameters: null);

            foreach (var expr in algorithm.Output)
            {
                FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelRow, _cancellationToken);
                VisitExpr(expr, scope);
            }

            CloseScopeRegion(region, scope);
        }

        private void VisitConditionalAlgorithm(
            Algorithm.Conditional algorithm,
            ScopeFrame parentScope,
            SourceSpan? regionSeedSpan = null,
            Pattern? branchPattern = null)
        {
            var region = OpenScopeRegion(algorithm, regionSeedSpan);
            var scope = CreateScope(algorithm, parentScope, extraParameters: null, branchPattern);
            ExtendRegionWithDeclarationAnchors(algorithm, extraParameters: null);

            foreach (var open in algorithm.Opens)
                VisitOpenExpression(open, scope);

            foreach (var branch in algorithm.Branches)
                VisitConditionalBranch(branch, scope);

            CloseScopeRegion(region, scope);
        }

        private void VisitConditionalBranch(CondBranch branch, ScopeFrame parentScope)
        {
            var binderSymbols = CreateBinderSymbols(branch.Pattern);
            VisitAlgorithm(branch.Body, parentScope, binderSymbols, branchPattern: branch.Pattern);
        }

        private ScopeFrame CreateScope(
            Algorithm algorithm,
            ScopeFrame parentScope,
            IReadOnlyDictionary<string, SymbolDefinition>? extraParameters,
            Pattern? branchPattern = null)
        {
            // Every own property's symbol is built eagerly here — in declaration order,
            // before the body walk — for its SIDE EFFECTS: for a document-owned
            // algorithm CreatePropertySymbol registers the property's declaration
            // occurrences, their definition resolutions, and its PropertyInfo, which the
            // model reports even for a property nothing references; for a module-provided
            // algorithm it builds the locationless symbol the document's lookups bind to
            // and registers nothing. The symbols are served from the per-property cache;
            // the frame keeps no property table of its own because property lookup has
            // ONE owner, ElaboratedScopeLookup over PropertyScope.
            foreach (var property in algorithm.Properties)
                CreatePropertySymbol(algorithm, property);

            var propertyScope = ElaboratedScopeLookup.CreateScope(algorithm, parentScope.PropertyScope,
                memberIndexes: _openMemberIndexes, branchPattern: branchPattern);
            var ownsDeferredModuleOpen = OwnsDeferredModuleOpen(propertyScope);
            _documentOwnsDeferredModuleOpen |= ownsDeferredModuleOpen;

            // An inferred signature that is a shared implicit-signature template (FE-3) declares only
            // implicit parameters: its table is a pure function of the template names, built once
            // per template and shared by every owner frame over it (each frame is still its own
            // level — owner identity lives in the frame chain, never in the symbols). A signature
            // automatic forwarding completed (Q-04) declares only its NAME-RESOLUTION prefix here:
            // a forwarded parameter is handed on to the callee that needed it and is never what a
            // written name in this scope denotes, so it is neither offered nor resolved to.
            if (extraParameters is null
                && algorithm is Algorithm.User
                {
                    HasExplicitParameterList: false,
                    ForwardingParameterStart: null,
                    ParameterPatterns: ImplicitSignatureTemplate template,
                })
            {
                return RegisterFrame(new ScopeFrame(parentScope, ImplicitParameterTable(template), propertyScope, ownsDeferredModuleOpen));
            }

            var parameterSymbols = new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal);
            if (extraParameters is not null)
            {
                foreach (var (name, symbol) in extraParameters)
                    parameterSymbols[name] = symbol;
            }

            // A document-owned explicit binder always carries its name token's span; the
            // only spanless explicit parameter a ParseResult can hold outside a module
            // subtree is the parser's recovery placeholder for a malformed binding
            // pattern (`F(*) = …`). It is not source-backed, so it declares no symbol:
            // it must never surface in completion or classify a reference. Only a WRITTEN
            // parameter list declares explicit binders; an inferred signature declares none.
            var writtenParameters = algorithm is Algorithm.User { HasExplicitParameterList: true } written
                ? written.Parameters
                : [];
            var explicitParameters = InModuleProvidedSubtree
                ? writtenParameters
                : writtenParameters.Where(static parameter => parameter.Span is not null).ToList();

            var explicitParameterNames = new HashSet<string>(
                explicitParameters.Select(static parameter => parameter.Name),
                StringComparer.Ordinal);
            var recoveryPlaceholderNames = new HashSet<string>(
                writtenParameters
                    .Select(static parameter => parameter.Name)
                    .Where(name => !explicitParameterNames.Contains(name)),
                StringComparer.Ordinal);

            foreach (var parameter in explicitParameters)
            {
                if (parameterSymbols.TryGetValue(parameter.Name, out var existingParameter))
                {
                    if (existingParameter.Kind == SymbolKind.ExplicitParameter)
                    {
                        AddReference(
                            parameter.Name,
                            parameter.Span,
                            OccurrenceKind.ParameterReference,
                            IdentifierClassification.ExplicitParameterReference,
                            existingParameter.Declaration,
                            propertyInfo: null);
                    }
                    continue;
                }

                parameterSymbols[parameter.Name] = CreateParameterSymbol(
                    parameter.Name,
                    SymbolKind.ExplicitParameter,
                    parameter.Span,
                    OccurrenceKind.ExplicitParameterDefinition,
                    IdentifierClassification.ExplicitParameterDefinition);
            }

            // A first-occurrence name set (a name already declared is skipped below): shared host
            // pattern nodes are expanded once (SHARED-DAG RULE), which for a tree is exactly the
            // per-occurrence Params / flatten order (NameResolutionParameterPatterns is the whole
            // list unless a forwarding start cuts it).
            var nameResolutionParameters = algorithm is Algorithm.User user
                ? ParameterPattern.CapturesExpandingSharedNodesOnce(user.NameResolutionParameterPatterns)
                    .Select(static parameter => parameter.Name)
                : algorithm.Params;
            foreach (var parameterName in nameResolutionParameters)
            {
                if (parameterSymbols.ContainsKey(parameterName) || recoveryPlaceholderNames.Contains(parameterName))
                    continue;

                parameterSymbols[parameterName] = explicitParameterNames.Contains(parameterName)
                    ? CreateParameterSymbol(
                        parameterName,
                        SymbolKind.ExplicitParameter,
                        explicitParameters.First(parameter => parameter.Name == parameterName).Span,
                        OccurrenceKind.ExplicitParameterDefinition,
                        IdentifierClassification.ExplicitParameterDefinition)
                    : new SymbolDefinition(parameterName, SymbolKind.ImplicitParameter, AlgorithmValue: null, Declaration: null, IsPublic: false, PropertyInfo: null);
            }

            return RegisterFrame(new ScopeFrame(parentScope, parameterSymbols, propertyScope, ownsDeferredModuleOpen));
        }

        /// <summary>
        /// The frame this build created for each lookup level that declares opens (one per level: every
        /// CreateScope call builds a new level). Open questions are asked level by level along the LOOKUP chain —
        /// these levels and, at its root, the prelude level, which has no frame of this build — and a loaded
        /// module's level skips its holder's levels (Q-31 H-P), so that chain is a subsequence of the frame chain:
        /// it is mapped to frames here, never followed through frame parents. A level without opens owns no
        /// deferred open and provides no opened name, so it needs no entry.
        /// </summary>
        private readonly Dictionary<ElaboratedPropertyScope, ScopeFrame> _frameByLevel = new(ReferenceEqualityComparer.Instance);

        private ScopeFrame RegisterFrame(ScopeFrame frame)
        {
            if (frame.PropertyScope.Opens.Count > 0)
                _frameByLevel.Add(frame.PropertyScope, frame);
            return frame;
        }

        private IReadOnlyDictionary<string, SymbolDefinition> ImplicitParameterTable(ImplicitSignatureTemplate template)
        {
            // A composed signature: its owner-local head's symbols over the tail's shared table
            // (disjoint names; enumeration keeps the head-then-tail order the per-owner table had).
            if (template.Tail is { } tail)
            {
                var head = new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal);
                foreach (var capture in ParameterPattern.EnumerateCaptures(template.Head))
                {
                    if (!head.ContainsKey(capture.Name))
                        head[capture.Name] = new SymbolDefinition(capture.Name, SymbolKind.ImplicitParameter, AlgorithmValue: null, Declaration: null, IsPublic: false, PropertyInfo: null);
                }

                return new OverlayParameterTable(head, ImplicitParameterTable(tail));
            }

            _implicitParameterTables ??= new(ReferenceEqualityComparer.Instance);
            if (!_implicitParameterTables.TryGetValue(template, out var table))
            {
                var symbols = new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal);
                foreach (var name in template.Facts.Names)
                {
                    if (!symbols.ContainsKey(name))
                        symbols[name] = new SymbolDefinition(name, SymbolKind.ImplicitParameter, AlgorithmValue: null, Declaration: null, IsPublic: false, PropertyInfo: null);
                }

                table = symbols;
                _implicitParameterTables.Add(template, table);
                _sharedParameterTables.Add(table);
            }

            return table;
        }

        /// <summary>The per-template implicit parameter tables: one object shared by every owner frame over its template (FE-3).</summary>
        private readonly HashSet<IReadOnlyDictionary<string, SymbolDefinition>> _sharedParameterTables = new(ReferenceEqualityComparer.Instance);

        private Dictionary<ImplicitSignatureTemplate, IReadOnlyDictionary<string, SymbolDefinition>>? _implicitParameterTables;

        /// <summary>An owner-local head table over a shared tail table (disjoint names), read-only.</summary>
        private sealed class OverlayParameterTable(
            Dictionary<string, SymbolDefinition> head,
            IReadOnlyDictionary<string, SymbolDefinition> tail) : IReadOnlyDictionary<string, SymbolDefinition>
        {
            /// <summary>The owner-local head table.</summary>
            public IReadOnlyDictionary<string, SymbolDefinition> Head => head;

            /// <summary>The shared template tail's table (the same object for every owner over it).</summary>
            public IReadOnlyDictionary<string, SymbolDefinition> Tail => tail;

            public SymbolDefinition this[string key]
                => TryGetValue(key, out var value) ? value : throw new KeyNotFoundException(key);

            public IEnumerable<string> Keys => head.Keys.Concat(tail.Keys);

            public IEnumerable<SymbolDefinition> Values => head.Values.Concat(tail.Values);

            public int Count => head.Count + tail.Count;

            public bool ContainsKey(string key) => head.ContainsKey(key) || tail.ContainsKey(key);

            public bool TryGetValue(string key, [System.Diagnostics.CodeAnalysis.MaybeNullWhen(false)] out SymbolDefinition value)
                => head.TryGetValue(key, out value) || tail.TryGetValue(key, out value);

            public IEnumerator<KeyValuePair<string, SymbolDefinition>> GetEnumerator()
                => head.Concat(tail).GetEnumerator();

            System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
        }

        /// <summary>
        /// Whether one of <paramref name="propertyScope"/>'s opens is a DEFERRED module open: the
        /// raw <c>open 'url'</c> whose module the tree does not contain, or an <c>open X</c> whose
        /// target is the unmaterialized placeholder of <c>X = load('url')</c>. An unresolved load
        /// directive survives elaboration in exactly two situations — inside a deferred module
        /// region, until its branch is selected, and anywhere in a provisional elaboration, whose
        /// modules are missing (unavailable because the parse had no downloader, or refused by
        /// module elaboration) — so this is exactly the module-backed uncertainty the editor
        /// cannot resolve without module I/O it never performs.
        /// <para>Evaluated once per level of one build: <see cref="CreateScope"/> keeps the answer on the
        /// frame it creates, and lookups read it through <see cref="OwnsDeferredModuleOpenAt"/>.</para>
        /// </summary>
        private bool OwnsDeferredModuleOpen(ElaboratedPropertyScope propertyScope)
        {
            _observations?.RecordSemanticModelDeferredOpenCheck();
            foreach (var open in propertyScope.Opens)
            {
                FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelDeferredOpen, _cancellationToken);
                if (IsDeferredOpenTarget(open, propertyScope))
                    return true;
            }

            return false;
        }

        /// <summary>
        /// <see cref="OwnsDeferredModuleOpen"/> for one level of a lookup chain: false for a level without
        /// opens, otherwise read from the frame this build created for the level (the answer CreateScope
        /// computed), and computed once for a level without one. The answer is fixed for the whole build:
        /// it reads only the level's written opens, its chain's declarations and the build's completed
        /// static facts, and none of them changes while a model is built (the facts are sealed before the
        /// walk starts), so the memo — which lives and dies with this builder — is exactly the per-lookup
        /// recomputation.
        /// </summary>
        private bool OwnsDeferredModuleOpenAt(ElaboratedPropertyScope level)
        {
            if (level.Opens.Count == 0)
                return false;
            if (_frameByLevel.TryGetValue(level, out var frame))
                return frame.OwnsDeferredModuleOpen;

            _unframedDeferredOwnership ??= new(ReferenceEqualityComparer.Instance);
            if (!_unframedDeferredOwnership.TryGetValue(level, out var owns))
                _unframedDeferredOwnership.Add(level, owns = OwnsDeferredModuleOpen(level));
            return owns;
        }

        private Dictionary<ElaboratedPropertyScope, bool>? _unframedDeferredOwnership;

        private static bool IsDeferredOpenTarget(Expr expression, ElaboratedPropertyScope propertyScope)
        {
            if (expression.TryGetUnresolvedLoadArguments(out _))
                return true;

            // Loader provenance is a syntax fact, not a completed provider selection. A deferred
            // placeholder has no published namespace; inspect only the owner-selected written head.
            if (expression.OpenTargetHead(out _) is Expr.Resolve head
                && ElaboratedScopeLookup.SelectOwnedDeclaration(propertyScope, head.Name, ElaboratedScopeLookup.OwnParameterBindings.Instance)
                    .TryGetProperty(out _, out var declared)
                && IsDeferredModulePlaceholder(declared.Property.Value)) return true;

            while (true)
            {
                if (ElaboratedScopeLookup.ResolveOpenTarget(propertyScope, expression) is { } target
                    && IsDeferredModulePlaceholder(target))
                    return true;

                if (expression is not Expr.DotCall dotCall || !dotCall.IsCoreOpenForm())
                    return false;

                expression = dotCall.Target;
            }
        }

        /// <summary>
        /// The shape <c>X = load('url')</c> keeps while its module is not in the tree — inside a
        /// deferred module region, or in a provisional elaboration whose module is missing: a wrapper
        /// whose single output row is the still-unresolved load directive (module elaboration
        /// would have replaced the wrapper by the loaded module itself).
        /// </summary>
        private static bool IsDeferredModulePlaceholder(Algorithm algorithm)
            => algorithm is Algorithm.User { Params.Count: 0, Opens.Count: 0, Properties.Count: 0, Output: [var single] }
                && single.TryGetUnresolvedLoadArguments(out _);

        /// <summary>
        /// Classification of a bare name that resolved to NO lexical symbol: indeterminate when
        /// the lookup found nothing at all and a deferred module open sits in the chain (the
        /// module may supply it); otherwise — nothing found and no deferred open, or an
        /// ambiguous open provider set — genuinely unresolved, exactly as before.
        /// </summary>
        private IdentifierClassification ClassifyUnresolvedLexicalReference(ScopeFrame scope, string name)
            => IsDeferredLexicalReference(scope, name)
                ? IdentifierClassification.DeferredModuleReference
                : IdentifierClassification.Unresolved;

        /// <summary>
        /// Whether a bare name no direct declaration of the chain declares is indeterminate here: walking the
        /// lookup chain outward, the first level that supplies the name or owns a deferred module open owns one
        /// and does not supply the name twice (two providers make it ambiguous, never indeterminate). Each
        /// level's deferred ownership is read from its frame (<see cref="OwnsDeferredModuleOpenAt"/>), never
        /// re-evaluated.
        /// </summary>
        private bool IsDeferredLexicalReference(ScopeFrame scope, string name)
        {
            if (!scope.HasDeferredModuleOpen
                || ElaboratedScopeLookup.TryLookupDirectLexicalProperty(scope.PropertyScope, name) is not null)
                return false;

            for (var current = scope.PropertyScope; current is not null; current = current.Parent)
            {
                FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelDeferredLookup, _cancellationToken);
                if (current.CompletedContext is { } completed
                    && completed.Facts.Facts(completed.Key)?.AmbiguousOpenNames?.Contains(name) == true) return false;
                var matches = ElaboratedScopeLookup.SelectOpenLevel(current, name).Count;
                if (matches > 1)
                    return false;
                if (_rescanReference ? OwnsDeferredModuleOpen(current) : OwnsDeferredModuleOpenAt(current))
                    return true;
                if (matches == 1)
                    return false;
            }

            return false;
        }

        /// <summary>
        /// A dot receiver that is itself an indeterminate deferred-module name (<c>Lib.X</c>
        /// where the deferred open may supply <c>Lib</c>): its members are indeterminate too.
        /// </summary>
        private bool IsDeferredModuleReceiver(Expr receiver, ScopeFrame scope)
        {
            var memo = VisitsOf(scope).DeferredReceivers ??= new(ReferenceEqualityComparer.Instance);
            if (memo.TryGetValue(receiver, out var cached))
                return cached;

            var unwrapped = receiver.UnwrapGraceOperand();
            var deferred = unwrapped is Expr.Resolve resolve
                ? IsDeferredLexicalReference(scope, resolve.Name)
                    || (ResolveLexicalProperty(scope, resolve.Name)?.AlgorithmValue is { } algorithm
                        && IsDeferredModulePlaceholder(algorithm))
                : unwrapped is Expr.Param parameter
                    ? ClassifyParameterReference(scope, parameter.Name, out _) == IdentifierClassification.DeferredModuleReference
                    : unwrapped is Expr.DotCall dotCall
                        && ResolveDotMember(dotCall, scope).Classification == IdentifierClassification.DeferredModuleReference;
            memo[receiver] = deferred;
            return deferred;
        }

        /// <summary>
        /// Whether <paramref name="owner"/> sits inside a load-elaborated module subtree
        /// (see <see cref="_moduleProvidedAlgorithms"/>): its declarations are positioned
        /// in the module's source text and are never sites of the current document.
        /// </summary>
        private bool IsModuleProvided(Algorithm owner)
            => _moduleProvidedAlgorithms.Contains(owner);

        /// <summary>
        /// Whether the walk currently stands inside a load-elaborated module subtree —
        /// the region stack's inherited suppression state, seeded from
        /// <see cref="IsModuleProvided"/> when the enclosing algorithm's region opened.
        /// Every site the walk creates (declarations of parameters and binders, every
        /// reference and classification site) is gated on it; property declarations are
        /// gated on their owner directly because lookups create them lazily.
        /// </summary>
        private bool InModuleProvidedSubtree
            => _regionStack.Count > 0 && _regionStack[^1].Suppressed;

        private SymbolDefinition CreatePropertySymbol(Algorithm owner, Property property)
        {
            if (_propertySymbolCache.TryGetValue(property, out var cached))
                return cached;

            if (IsModuleProvided(owner))
                return CreateModuleProvidedPropertySymbol(property);

            var declarations = new List<DeclarationOccurrence>(property.DeclarationSpans.Count);
            foreach (var span in property.DeclarationSpans)
                declarations.Add(CreateDeclarationOccurrence(property.Name, span, OccurrenceKind.PropertyDefinition));

            var canonicalDeclaration = declarations.FirstOrDefault();
            var propertyInfo = CreatePropertyInfo(
                property.Name,
                SymbolKind.Property,
                property.Value,
                canonicalDeclaration,
                property.IsPublic,
                property.Exposure,
                property.DeclarationSpans,
                templateMetadata: _templateMetadata);

            foreach (var declaration in declarations)
            {
                _propertyInfoByDeclaration[declaration] = propertyInfo;
                AddResolution(declaration, IdentifierClassification.PropertyDefinition, declaration, propertyInfo);
            }

            // Synthetic properties carry no declaration spans — for example the
            // shared right-hand-side source that a deconstruction binding hoists
            // (`$deconstruct$N`). They remain available for internal lookup and
            // evaluation through the symbol cache, but must not surface as
            // user-facing semantic property metadata.
            if (declarations.Count > 0)
                TrackPropertyInfo(propertyInfo);

            var symbol = new SymbolDefinition(
                property.Name,
                SymbolKind.Property,
                property.Value,
                canonicalDeclaration,
                property.IsPublic,
                propertyInfo);
            _propertySymbolCache[property] = symbol;
            return symbol;
        }

        /// <summary>
        /// The symbol of a property declared inside a load-elaborated module: the same
        /// binding surface (value, visibility, exposure, callable signature) with NO
        /// document location — no declaration occurrence, no definition resolution, no
        /// parameter or clause-head spans (all of which would be module-relative
        /// coordinates masquerading as positions in the current document). Nothing is
        /// registered here; its <see cref="PropertyInfo"/> enters the model's property
        /// list only through a document site that resolves to it (see
        /// <see cref="AddResolution"/>).
        /// </summary>
        private SymbolDefinition CreateModuleProvidedPropertySymbol(Property property)
        {
            var propertyInfo = CreatePropertyInfo(
                property.Name,
                SymbolKind.Property,
                property.Value,
                declaration: null,
                property.IsPublic,
                property.Exposure,
                declarationSpans: null,
                moduleProvided: true,
                templateMetadata: _templateMetadata);

            var symbol = new SymbolDefinition(
                property.Name,
                SymbolKind.Property,
                property.Value,
                Declaration: null,
                property.IsPublic,
                propertyInfo);
            _propertySymbolCache[property] = symbol;
            return symbol;
        }

        private SymbolDefinition CreateLookupPropertySymbol(Algorithm owner, Property property)
        {
            if (_propertySymbolCache.TryGetValue(property, out var cached))
                return cached;

            if (!ReferenceEquals(owner, _mathAlgorithm) && !ReferenceEquals(owner, _preludeAlgorithm))
                return CreatePropertySymbol(owner, property);

            var symbol = CreateBuiltinSymbol(
                property.Name,
                property.Value,
                property.IsPublic,
                supportsLexicalDotCall: ReferenceEquals(owner, _preludeAlgorithm)
                    ? PreludeDotCallSupport(property.Name, _hostOperationNames)
                    : null);
            _propertySymbolCache[property] = symbol;
            return symbol;
        }

        private static SymbolDefinition CreateBuiltinSymbol(
            string name,
            Algorithm? algorithm,
            bool isPublic,
            bool? supportsLexicalDotCall = null)
        {
            var propertyInfo = CreatePropertyInfo(
                name,
                SymbolKind.Builtin,
                algorithm,
                declaration: null,
                isPublic,
                PropertyExposure.Exported,
                declarationSpans: null,
                supportsLexicalDotCall: supportsLexicalDotCall);

            // Builtin symbols come only from registry-constructed prelude and Math
            // surfaces, and alias spellings are registry-validated disjoint from
            // every canonical member, builtin, `Math`, and `load` name — so a
            // builtin symbol spelled like a Math prelude alias IS that alias
            // binding. Source-declared shadows never reach this path (they build
            // ordinary property symbols), so AliasTarget certifies prelude
            // resolution.
            if (BuiltinRegistry.TryGetMathMemberByPreludeAlias(name, out var aliasedMember))
            {
                propertyInfo = propertyInfo with
                {
                    AliasTarget = CreateMathAliasTarget(aliasedMember, propertyInfo),
                };
            }

            return new SymbolDefinition(
                name,
                SymbolKind.Builtin,
                algorithm,
                Declaration: null,
                isPublic,
                propertyInfo,
                propertyInfo.WithPreferredCallStyle(PropertyCallStyle.Dot));
        }

        /// <summary>
        /// The canonical-member identity carried by a prelude alias's property
        /// info. The display signature reuses the alias's own plain-signature
        /// parameter list — the shared canonical algorithm's declared names — so
        /// <c>sin</c> yields <c>Math.Sin(radians)</c> and the constant
        /// <c>pi</c> yields <c>Math.Pi</c>.
        /// </summary>
        private static PropertyAliasTargetInfo CreateMathAliasTarget(
            MathMemberDescriptor member,
            PropertyInfo aliasPropertyInfo)
        {
            // The registry descriptor owns the canonical qualified name; the
            // editor never re-joins the module and member names itself.
            var qualifiedName = member.CanonicalQualifiedName;
            var parameters = aliasPropertyInfo.FindSignature(PropertyCallStyle.Plain)?.Parameters
                ?? aliasPropertyInfo.Parameters;
            return new PropertyAliasTargetInfo(
                qualifiedName,
                CallableSignature.FormatDisplayText(
                    qualifiedName,
                    parameters.Select(static parameter => parameter.DisplayName)));
        }

        private SymbolDefinition CreateParameterSymbol(
            string name,
            SymbolKind kind,
            SourceSpan? span,
            OccurrenceKind occurrenceKind,
            IdentifierClassification definitionClassification)
        {
            // A parameter or binder declared inside a load-elaborated module has no
            // document site (and no span): the symbol still binds its references (all of
            // which lie inside the same module and register nothing either), locationlessly.
            var declaration = span is not { } written || InModuleProvidedSubtree
                ? null
                : AddDeclaration(name, written, occurrenceKind, definitionClassification);
            return new SymbolDefinition(name, kind, AlgorithmValue: null, Declaration: declaration, IsPublic: false, PropertyInfo: null);
        }

        private IReadOnlyDictionary<string, SymbolDefinition> CreateBinderSymbols(Pattern pattern)
        {
            var symbols = new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal);

            void Visit(Pattern current)
            {
                switch (current)
                {
                    case Pattern.Bind bind when bind.NameSpan is null && !InModuleProvidedSubtree:
                        // The parser's spanless recovery binder for a malformed pattern item
                        // (`F(1, ) = 0`): not source-backed, so it declares no symbol — see
                        // CreateScope for the explicit-parameter twin of this rule.
                        break;

                    case Pattern.Bind bind:
                        if (symbols.TryGetValue(bind.Name, out var existingBinder))
                        {
                            AddReference(
                                bind.Name,
                                bind.NameSpan,
                                OccurrenceKind.ParameterReference,
                                IdentifierClassification.ConditionalBinderReference,
                                existingBinder.Declaration,
                                propertyInfo: null);
                        }
                        else
                        {
                            symbols[bind.Name] = CreateParameterSymbol(
                                bind.Name,
                                SymbolKind.ConditionalBinder,
                                bind.NameSpan,
                                OccurrenceKind.ConditionalBinderDefinition,
                                IdentifierClassification.ConditionalBinderDefinition);
                        }
                        break;

                    case Pattern.SequenceValue group:
                        foreach (var item in group.Items)
                            Visit(item);
                        break;

                    case Pattern.ListValue list:
                        foreach (var item in list.Items)
                            Visit(item);
                        break;
                }
            }

            Visit(pattern);
            return symbols;
        }

        private void VisitOpenExpression(Expr expr, ScopeFrame scope)
        {
            ExtendCurrentRegion(expr.Span);

            // One analysis per (node, frame) in open position — see _visitsByFrame.
            var visits = VisitsOf(scope);
            visits.OpenExpressions ??= new(ReferenceEqualityComparer.Instance);
            if (!visits.OpenExpressions.Add(expr))
                return;

            _observations?.RecordSemanticModelExpressionVisit();
            switch (expr)
            {
                case Expr.Resolve resolve:
                {
                    var symbol = ResolveOpenHead(scope, resolve.Name);
                    var isValidOpenTarget = symbol is not null && !IsIllegalOpenTarget(symbol);
                    AddReference(
                        resolve.Name,
                        resolve.Span,
                        OccurrenceKind.OpenTargetReference,
                        isValidOpenTarget
                            ? IdentifierClassification.OpenTarget
                            : IdentifierClassification.Unresolved,
                        isValidOpenTarget ? symbol?.Declaration : null,
                        isValidOpenTarget ? symbol?.PropertyInfo : null);
                    break;
                }

                case Expr.Param parameter:
                {
                    // Static-open ownership (F2): parameter detection elaborated this head to
                    // the parameter that OWNS the name (a parameter of this algorithm or an
                    // enclosing one, or a branch binder), because the nearest binding decides
                    // an open target's head exactly like every other bare-name occurrence. A
                    // parameter is not an open target — the front end reported that — so the
                    // site is NOT an OpenTarget and provides nothing, but it is not unresolved
                    // either: it classifies and navigates as the parameter reference it is,
                    // coherent with completion, which lists the name as that parameter. It
                    // never resolves to a farther same-named property.
                    var parameterClassification = ClassifyParameterReference(scope, parameter.Name, out var symbol);
                    AddReference(
                        parameter.Name,
                        parameter.Span,
                        OccurrenceKind.OpenTargetReference,
                        parameterClassification,
                        symbol?.Declaration,
                        propertyInfo: null);
                    break;
                }

                case Expr.DotCall dotCall when dotCall.IsCoreOpenForm():
                {
                    var targetAlgorithm = VisitOpenExpressionAndResolve(dotCall.Target, scope);
                    var memberSymbol = targetAlgorithm is null ? null : TryResolvePublicProperty(targetAlgorithm, dotCall.Name);
                    var isValidOpenTarget = memberSymbol is not null && !IsIllegalOpenTarget(memberSymbol);
                    AddReference(
                        dotCall.Name,
                        dotCall.MemberSpan,
                        OccurrenceKind.OpenTargetMemberReference,
                        isValidOpenTarget
                            ? IdentifierClassification.OpenTarget
                            // `open X.Sub` on the unmaterialized placeholder of `X = load('url')`:
                            // the module may export Sub — indeterminate until its branch is selected.
                            : IsDeferredOpenTarget(dotCall.Target, scope.PropertyScope)
                                ? IdentifierClassification.DeferredModuleReference
                                : IdentifierClassification.Unresolved,
                        isValidOpenTarget ? memberSymbol?.Declaration : null,
                        isValidOpenTarget ? memberSymbol?.PropertyInfo : null);
                    break;
                }

                case Expr.SequenceSpread spread:
                    // The postfix `*` spread marker is punctuation, not an
                    // identifier: it produces no occurrence, no symbol, and no
                    // classification site. The exact marker span stays
                    // available on the AST node (SpreadMarkerSpan).
                    VisitOpenExpression(spread.Operand, scope);
                    break;

                case Expr.SequenceConstruct(var left, var right):
                    VisitOpenExpression(left, scope);
                    VisitOpenExpression(right, scope);
                    break;

                case Expr.AlgorithmExpr(var algorithm):
                    VisitAlgorithm(algorithm, _preludeScope, extraParameters: null, expr.Span);
                    break;

                default:
                    // Admission roots blocks inside a recovery expression at the prelude. Its
                    // identifier sites and positional completion use that same existing frame.
                    var region = OpenScopeRegion(_preludeAlgorithm, expr.Span);
                    VisitExpr(expr, _preludeScope);
                    CloseScopeRegion(region, _preludeScope);
                    break;
            }
        }

        private Algorithm? VisitOpenExpressionAndResolve(Expr expr, ScopeFrame scope)
        {
            VisitOpenExpression(expr, scope);
            return TryResolveOpenExpression(expr, scope);
        }

        private void VisitExpr(Expr expr, ScopeFrame scope)
        {
            // A semantically inert subtree records nothing in any frame (FE-3): it is not walked,
            // so a synthesized argument bundle shared by K owners is not re-classified per owner.
            if (IsSemanticallyInert(expr))
                return;

            ExtendCurrentRegion(expr.Span);

            // One analysis per (node, frame) in value position — see _visitsByFrame.
            var visits = VisitsOf(scope);
            visits.ValueExpressions ??= new(ReferenceEqualityComparer.Instance);
            if (!visits.ValueExpressions.Add(expr))
                return;

            _observations?.RecordSemanticModelExpressionVisit();
            switch (expr)
            {
                case Expr.Resolve resolve:
                {
                    var symbol = ResolveLexicalProperty(scope, resolve.Name);
                    AddReference(
                        resolve.Name,
                        resolve.Span,
                        OccurrenceKind.ResolveReference,
                        symbol is null
                            ? ClassifyUnresolvedLexicalReference(scope, resolve.Name)
                            : ClassifyReferenceSymbol(symbol),
                        symbol?.Declaration,
                        symbol?.PropertyInfo);
                    break;
                }

                case Expr.Param parameter:
                {
                    var parameterClassification = ClassifyParameterReference(scope, parameter.Name, out var symbol);
                    AddReference(
                        parameter.Name,
                        parameter.Span,
                        OccurrenceKind.ParameterReference,
                        parameterClassification,
                        symbol?.Declaration,
                        propertyInfo: null);
                    break;
                }

                case Expr.Unary(_, var operand):
                    VisitExpr(operand, scope);
                    break;

                case Expr.Binary(_, var left, var right):
                    VisitExpr(left, scope);
                    VisitExpr(right, scope);
                    break;

                case Expr.Comparison(var first, var links):
                    VisitExpr(first, scope);
                    foreach (var link in links)
                        VisitExpr(link.Operand, scope);
                    break;

                case Expr.Index(var target, var selectors):
                    VisitExpr(target, scope);
                    foreach (var selector in selectors)
                        VisitExpr(selector, scope);
                    break;

                case Expr.SequenceSpread spread:
                    // The postfix `*` spread marker is punctuation, not an
                    // identifier: no occurrence, symbol, or classification
                    // site is created for it (SpreadMarkerSpan carries the
                    // exact marker location on the AST node).
                    VisitExpr(spread.Operand, scope);
                    break;

                case Expr.SequenceConstruct(var left, var right):
                    VisitExpr(left, scope);
                    VisitExpr(right, scope);
                    break;

                case Expr.ListLiteral(var items):
                    foreach (var item in items)
                        VisitExpr(item, scope);
                    break;

                case Expr.DotCall dotCall:
                    VisitExpr(dotCall.Target, scope);
                    var (classification, declaration, propertyInfo) = ResolveDotMember(dotCall, scope);
                    AddReference(
                        dotCall.Name,
                        dotCall.MemberSpan,
                        OccurrenceKind.DotMemberReference,
                        classification,
                        declaration,
                        propertyInfo);
                    if (dotCall.Args is { } dotCallArgs)
                    {
                        // Argument bundles own no scope: slots classify in the
                        // enclosing scope, exactly like capture rows.
                        VisitCallArguments(dotCallArgs, scope, visits);
                    }
                    break;

                case Expr.Grace(var inner, _):
                    VisitExpr(inner, scope);
                    break;

                case Expr.AlgorithmExpr(var algorithm):
                    VisitAlgorithm(algorithm, scope, extraParameters: null, expr.Span);
                    break;

                case Expr.Capture(var captureBody):
                    // Captures are transparent: rows classify in the enclosing
                    // scope (the pre-split wrapper added only an empty frame).
                    foreach (var row in captureBody)
                        VisitExpr(row, scope);
                    break;

                case Expr.Call(var function, var args):
                    VisitExpr(function, scope);
                    VisitCallArguments(args, scope, visits);
                    break;

                case Expr.NativeCall:
                case Expr.Num:
                case Expr.StringLiteral:
                case Expr.BoolLiteral:
                case Expr.EmptySequence:
                    break;
                // Closed hierarchies do not make switch statements exhaustive. A new
                // variant must be classified here, never silently lose semantic sites.
                default:
                    throw new InvalidOperationException(
                        $"Unhandled Expr variant in {nameof(SemanticModelBuilder)}.{nameof(VisitExpr)}: {expr.GetType().Name}.");
            }
        }

        /// <summary>
        /// FE-3: whether an expression subtree is SEMANTICALLY INERT — every node in it spanless and of
        /// a kind whose visit records only through a written span (a parameter read, a literal, an
        /// operator, a spread, a capture): its analysis adds no occurrence, resolution, declaration,
        /// region extent, or scope in ANY frame, so it is skipped. Implicit lifting's synthesized
        /// argument bundles are exactly such subtrees (spanless reads of the caller's own bindings),
        /// and one bundle shared by K owners — K frames — is thereby never walked per owner. A name
        /// resolved through a lookup (a <see cref="Expr.Resolve"/>, a dot edge), a call, and a nested
        /// algorithm are never inert — except the synthetic assignment-deconstruction helper, whose
        /// spanless pattern and single spanless bound read record nothing (see the arm below).
        /// Memoized per node reference for the build.
        /// </summary>
        private bool IsSemanticallyInert(Expr expr)
        {
            if (expr.Span is not null)
                return false;
            if (!AstTraversalDagSafety.HasTraversableExprChildren(expr))
                return expr is Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.NativeCall;
            _inert ??= new(ReferenceEqualityComparer.Instance);
            if (_inert.TryGetValue(expr, out var inert))
                return inert;
            inert = expr switch
            {
                Expr.Unary unary => IsSemanticallyInert(unary.Operand),
                Expr.Binary binary => IsSemanticallyInert(binary.Left) && IsSemanticallyInert(binary.Right),
                Expr.Comparison comparison => IsSemanticallyInert(comparison.First)
                    && comparison.Links.All(link => IsSemanticallyInert(link.Operand)),
                Expr.Index index => IsSemanticallyInert(index.Target) && IsSemanticallyInert(index.Selectors),
                Expr.SequenceSpread spread => spread.SpreadMarkerSpan is null && IsSemanticallyInert(spread.Operand),
                Expr.SequenceConstruct construct => IsSemanticallyInert(construct.Left) && IsSemanticallyInert(construct.Right),
                Expr.ListLiteral list => IsSemanticallyInert(list.Items),
                Expr.Capture capture => IsSemanticallyInert(capture.Body),
                Expr.Grace grace => IsSemanticallyInert(grace.Inner),
                // A synthetic assignment-deconstruction helper (`x, *y, z = RHS`) is the one
                // nested algorithm that records nothing: its N-capture pattern is spanless by
                // construction (only the target PROPERTY names are source-backed declarations),
                // it has no opens or properties, and its output is one spanless bound read. Every
                // front-end pass treats it as an O(1) leaf for the same reason; analyzing it here
                // built an N-symbol scope frame per helper — O(N^2) time and memory across a wide
                // deconstruction's N sibling helpers for no occurrence, resolution, or scope.
                Expr.AlgorithmExpr { Algorithm: Algorithm.User { AssignmentDeconstructionTarget: not null } helper }
                    => helper.Opens.Count == 0 && helper.Properties.Count == 0 && IsSemanticallyInert(helper.Output),
                Expr.Resolve or Expr.DotCall or Expr.Call or Expr.AlgorithmExpr => false,
                Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.NativeCall => true,
            };
            _inert[expr] = inert;
            return inert;
        }

        private bool IsSemanticallyInert(OutputBundle bundle)
        {
            if (bundle.Count == 0)
                return true;
            _inert ??= new(ReferenceEqualityComparer.Instance);
            if (_inert.TryGetValue(bundle, out var inert))
                return inert;
            inert = bundle.Head.All(IsSemanticallyInert) && (bundle.Tail is not { } tail || IsSemanticallyInert(tail));
            _inert[bundle] = inert;
            return inert;
        }

        private Dictionary<object, bool>? _inert;

        // One analysis per (argument bundle, frame, region): a bundle shared by several call nodes
        // (FE-2) is classified once. Revisiting it would only re-extend the same region with spans
        // it already covers and hit every slot's own per-frame memo.
        private void VisitCallArguments(OutputBundle arguments, ScopeFrame scope, FrameVisits visits)
        {
            if (IsSemanticallyInert(arguments))
                return;

            visits.CallArguments ??= new(CallArgumentsVisitComparer.Instance);
            if (!visits.CallArguments.Add((arguments, _regionStack.Count > 0 ? _regionStack[^1] : null)))
                return;

            _observations?.RecordSemanticModelCallArgumentSlots(arguments.Count);
            foreach (var argument in arguments)
                VisitExpr(argument, scope);
        }

        /// <summary>A bundle plus the region it was analyzed in, both by reference.</summary>
        private sealed class CallArgumentsVisitComparer : IEqualityComparer<(OutputBundle Bundle, ScopeRegionBuilder? Region)>
        {
            public static readonly CallArgumentsVisitComparer Instance = new();

            public bool Equals((OutputBundle Bundle, ScopeRegionBuilder? Region) x, (OutputBundle Bundle, ScopeRegionBuilder? Region) y)
                => ReferenceEquals(x.Bundle, y.Bundle) && ReferenceEquals(x.Region, y.Region);

            public int GetHashCode((OutputBundle Bundle, ScopeRegionBuilder? Region) visit)
                => HashCode.Combine(
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(visit.Bundle),
                    visit.Region is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(visit.Region));
        }

        private (IdentifierClassification Classification, DeclarationOccurrence? Declaration, PropertyInfo? PropertyInfo) ResolveDotMember(Expr.DotCall dotCall, ScopeFrame scope)
        {
            if (IsDeferredModuleReceiver(dotCall.Target, scope))
                return (IdentifierClassification.DeferredModuleReference, null, null);

            var provider = ResolveStructuralMemberProvider(dotCall.Target, scope);
            if (provider.Kind == StaticStructuralMemberProviderKind.KnownAlgorithm)
            {
                var targetAlgorithm = provider.Algorithm!;
                // A declared member is the edge's resolution whatever its exposure — the
                // evaluator selects it by declaration and checks the site's accessibility
                // afterwards (a refused access is a diagnostic at the site, never a
                // different resolution) — and whatever its spelling: a member named
                // `string` wins over the intrinsic (Q-17 S-C).
                if (TryResolveDeclaredProperty(targetAlgorithm, dotCall.Name) is { } declaredProperty)
                    return (ClassifyReferenceSymbol(declaredProperty), declaredProperty.Declaration, declaredProperty.PropertyInfo);

                if (targetAlgorithm.DefinesConditionalBranchProperty(dotCall.Name))
                    return (IdentifierClassification.Unresolved, null, null);

                // The receiver is the unmaterialized placeholder of `X = load('url')` (a deferred
                // module region's, or a missing module's): the module may define the member, and
                // the model never loads it — indeterminate, never a hard error.
                if (IsDeferredModulePlaceholder(targetAlgorithm))
                    return (IdentifierClassification.DeferredModuleReference, null, null);

                // A structural miss: a dot intrinsic's name selects the intrinsic, every other member
                // the fallback.
                return DotMissIntrinsic(dotCall) is { } missIntrinsic
                    ? (IdentifierClassification.Builtin, null, missIntrinsic)
                    : ResolveDotMemberFallbackBinding(dotCall, scope);
            }

            // A failed structural edge never reaches a miss route. In particular, a following
            // `.string` cannot select the intrinsic after a branch-only member refused access.
            if (provider.Kind == StaticStructuralMemberProviderKind.KnownFailure)
                return (IdentifierClassification.Unresolved, null, null);

            // A value receiver, or one only the runtime knows: the one statically nameable route of an
            // edge spelled like a dot intrinsic (`.string`, say) is the intrinsic (a runtime receiver
            // that declares `string` is not knowable here, exactly as its other members are not).
            if (DotMissIntrinsic(dotCall) is { } valueIntrinsic)
                return (IdentifierClassification.Builtin, null, valueIntrinsic);

            var fallbackSelection = dotCall.GetLexicalFallbackSelection(provider);
            return fallbackSelection switch
            {
                // The receiver itself may be supplied by a deferred module open: its members
                // are indeterminate with it.
                LexicalFallbackSelection.Conditional
                    when provider.Kind == StaticStructuralMemberProviderKind.LexicalReference
                        && IsDeferredModuleReceiver(dotCall.Target, scope) =>
                    (IdentifierClassification.DeferredModuleReference, null, null),

                // The editor surfaces a MAY-selected stored fallback for a
                // runtime receiver — a parameter, or a resolved name or member
                // whose structure only the runtime knows — as the possible
                // callable binding, exactly like implicit signature inference.
                // Exposure analysis remains the separate MUST-selected consumer.
                // Without a resolvable fallback the runtime receiver's own member
                // is the selection: runtime-dependent, never a definite miss.
                LexicalFallbackSelection.Conditional
                    when provider.Kind == StaticStructuralMemberProviderKind.RuntimeParameter
                        || IsValidRuntimeReceiver(dotCall.Target, scope) =>
                    ResolveRuntimeDotMemberFallbackBinding(dotCall, scope),
                LexicalFallbackSelection.Always =>
                    ResolveDotMemberFallbackBinding(dotCall, scope),

                // A remaining Conditional provider is an unresolved or
                // ambiguous lexical receiver. Runtime receiver resolution can
                // fail before either dot arm is selected, so the tolerant
                // editor leaves the member unresolved. Never reaches here for
                // a conditional-branch structural member (a runtime error, not
                // fallback); ordinary declared members and `.string` returned
                // above with their richer symbol information.
                LexicalFallbackSelection.Conditional
                    or LexicalFallbackSelection.Never =>
                    (IdentifierClassification.Unresolved, null, null),
                _ => throw new InvalidOperationException(
                    $"Unhandled lexical-fallback selection: {fallbackSelection}"),
            };
        }

        /// <summary>
        /// Dot-member lexical-fallback classification, CONSUMING the dot
        /// edge's stored fallback identity: a <see cref="Expr.Param"/>
        /// fallback navigates to the parameter declaration through the
        /// ordinary parameter frames, and a <see cref="Expr.Resolve"/>
        /// fallback keeps ordinary lexical/property/open/prelude resolution
        /// under ITS OWN identifier. The front-end decided Param-vs-Resolve
        /// once; no shadow-precedence algorithm is re-run here, and
        /// <c>DotCall.Name</c> is never used for lexical resolution.
        /// </summary>
        private (IdentifierClassification Classification, DeclarationOccurrence? Declaration, PropertyInfo? PropertyInfo) ResolveDotMemberFallbackBinding(Expr.DotCall dotCall, ScopeFrame scope)
        {
            switch (dotCall.EffectiveLexicalFallback)
            {
                case Expr.Param(var parameterName):
                {
                    var classification = ClassifyParameterReference(scope, parameterName, out var parameterSymbol);
                    return (classification, parameterSymbol?.Declaration, null);
                }

                case Expr.Resolve(var fallbackName)
                    when ResolveLexicalProperty(scope, fallbackName) is { } lexical:
                    return (ClassifyReferenceSymbol(lexical), lexical.Declaration, GetLexicalDotFallbackPropertyInfo(lexical));

                case Expr.Resolve(var fallbackName):
                    // The fallback callable may itself be supplied by a deferred module open in
                    // the chain (`Local.Absent` dispatching to a module's `Absent`).
                    return (ClassifyUnresolvedLexicalReference(scope, fallbackName), null, null);

                default:
                    return (IdentifierClassification.Unresolved, null, null);
            }
        }

        /// <summary>
        /// The MAY-selected fallback of a dot edge over a valid runtime receiver: a resolvable
        /// fallback keeps its ordinary classification and navigation, and an unresolvable one
        /// leaves the receiver's own member as the selection — known only once the runtime
        /// supplies the receiver, so <see cref="IdentifierClassification.RuntimeMemberReference"/>
        /// with no declaration target, never a declaration manufactured from the member spelling.
        /// </summary>
        private (IdentifierClassification Classification, DeclarationOccurrence? Declaration, PropertyInfo? PropertyInfo) ResolveRuntimeDotMemberFallbackBinding(Expr.DotCall dotCall, ScopeFrame scope)
        {
            var fallback = ResolveDotMemberFallbackBinding(dotCall, scope);
            return fallback.Classification == IdentifierClassification.Unresolved
                ? (IdentifierClassification.RuntimeMemberReference, null, null)
                : fallback;
        }

        /// <summary>
        /// Whether a receiver whose structure the completed facts leave undecided
        /// (<see cref="StaticStructuralMemberProviderKind.LexicalReference"/>) is nevertheless a
        /// VALID runtime receiver: a property with a completed Runtime fact whose captured owners
        /// are available here, or a member edge over another valid runtime receiver. An
        /// unresolved or ambiguous head stays invalid — its own site carries the error, and the
        /// member keeps its unresolved classification. Memoized per frame like
        /// <see cref="IsDeferredModuleReceiver"/>.
        /// </summary>
        private bool IsValidRuntimeReceiver(Expr receiver, ScopeFrame scope)
        {
            var memo = VisitsOf(scope).RuntimeReceivers ??= new(ReferenceEqualityComparer.Instance);
            if (memo.TryGetValue(receiver, out var cached))
                return cached;

            var valid = receiver.UnwrapGraceOperand() switch
            {
                Expr.Param parameter => ResolveParameter(scope, parameter.Name) is not null,
                Expr.Resolve resolve => IsRuntimeLexicalReceiver(resolve.Name, scope),
                Expr.DotCall dotCall => IsRuntimeDotReceiver(dotCall, scope),
                _ => false,
            };
            memo[receiver] = valid;
            return valid;
        }

        private bool IsRuntimeLexicalReceiver(string name, ScopeFrame scope)
        {
            var selected = ElaboratedScopeLookup.SelectOwnedDeclaration(
                scope.PropertyScope, name, ElaboratedScopeLookup.OwnParameterBindings.Instance);
            if (selected.TryGetProperty(out var owner, out var hit))
            {
                var completed = owner.BoundLookupContext();
                return IsRuntimePropertyReceiver(hit.Property, completed.BodyKey(hit.Property.Value), completed.Facts, scope);
            }
            if (ElaboratedScopeLookup.LookupSingleOpenMember(scope.PropertyScope, name) is { } opened)
            {
                var completed = opened.MemberLevel.BoundLookupContext();
                return IsRuntimePropertyReceiver(opened.Hit.Property,
                    completed.BodyKey(opened.Hit.Property.Value), completed.Facts, scope);
            }
            return false;
        }

        private bool IsRuntimeDotReceiver(Expr.DotCall edge, ScopeFrame scope)
        {
            var provider = ResolveStructuralMemberProvider(edge.Target, scope);
            if (provider.Kind == StaticStructuralMemberProviderKind.KnownAlgorithm)
            {
                if (provider.Scope is not { BodyKey: { } owner, CompletedFacts: { } facts }
                    || ElaboratedScopeLookup.TryLookupProperty(provider.Algorithm!, edge.Name) is not { } hit)
                    return false;
                return IsRuntimePropertyReceiver(hit.Property, facts.Member(owner, edge.Name), facts, scope);
            }
            return provider.Kind is StaticStructuralMemberProviderKind.RuntimeParameter
                or StaticStructuralMemberProviderKind.LexicalReference
                && IsValidRuntimeReceiver(edge.Target, scope)
                && ResolveDotMember(edge, scope).Classification != IdentifierClassification.Unresolved;
        }

        // A completed Runtime selection is different from unavailable or failed structure. For a
        // captured property, an absent required owner proves that the receiver cannot be reached
        // from this site. This is only a static prerequisite: runtime activation checks remain the
        // evaluator's job. Compare contextual owners, never a same-named parameter at another owner.
        private bool IsRuntimePropertyReceiver(Property property, StaticScopeKey? key, StaticLookupFacts facts, ScopeFrame scope)
        {
            if (key is null || facts.Facts(key)?.Receiver.Kind != StaticFactKind.Runtime)
                return false;
            if (property.Exposure == PropertyExposure.Exported)
                return true;
            if (property.Exposure != PropertyExposure.LocalOnlyCapturedAncestorParameters
                || property.CaptureRequirements is not { } requirements)
                return false;

            foreach (var requirement in requirements)
            {
                // A capture position counts RUNTIME scope levels. The completed key chain holds no level for a hoisted
                // deconstruction source, so a body written in such a right-hand side stands two levels below its
                // declaring key; a position that lands between two keys names no owner.
                var owner = key.Parent;
                var remaining = requirement.OwnerDepth;
                while (remaining > 0 && owner is not null)
                {
                    remaining -= owner.Parent is { } declaring && facts.Facts(owner)?.Body is { } body
                        && facts.Facts(declaring)?.Body is { } declaringBody
                        && IsDeconstructionSourceAlgorithm(declaringBody, body) ? 2 : 1;
                    owner = owner.Parent;
                }
                if (remaining != 0 || owner is null
                    || facts.Facts(owner)?.Parameters.Contains(requirement.Name) != true)
                    return false;
                var available = false;
                for (var frame = scope; frame is not null; frame = frame.Parent)
                    if (frame.PropertyScope.CompletedContext is { } context
                        && ReferenceEquals(context.Facts, facts) && ReferenceEquals(context.Key, owner))
                    {
                        available = true;
                        break;
                    }
                if (!available)
                    return false;
            }
            return true;
        }

        private bool IsDeconstructionSourceAlgorithm(Algorithm owner, Algorithm body)
        {
            var index = _deconstructionSourceAlgorithms ??= new(ReferenceEqualityComparer.Instance);
            if (!index.TryGetValue(owner, out var algorithms))
                index.Add(owner, algorithms = AstHelpers.DeconstructionSourceRowAlgorithms(owner, _observations));
            return algorithms.Contains(body);
        }

        private static PropertyInfo? GetLexicalDotFallbackPropertyInfo(SymbolDefinition symbol)
            => symbol.PropertyInfo?.SupportsLexicalDotCall == true
                ? symbol.DotPropertyInfo
                    ?? symbol.PropertyInfo.WithPreferredCallStyle(PropertyCallStyle.Dot)
                : symbol.PropertyInfo;

        private SymbolDefinition? ResolveLexicalProperty(ScopeFrame scope, string name)
        {
            if (IsDeferredLexicalReference(scope, name))
                return null;

            var hits = ElaboratedScopeLookup.LookupLexicalPropertyMatches(scope.PropertyScope, name);
            return hits.Count == 1
                ? CreateLookupPropertySymbol(hits[0].Owner, hits[0].Property)
                : null;
        }

        private static SymbolDefinition? ResolveParameter(ScopeFrame scope, string name)
            => ResolveParameter(scope, name, out _);

        private static SymbolDefinition? ResolveParameter(ScopeFrame scope, string name, out ScopeFrame? declaringFrame)
        {
            for (var current = scope; current is not null; current = current.Parent)
            {
                if (current.Parameters.TryGetValue(name, out var parameter))
                {
                    declaringFrame = current;
                    return parameter;
                }
            }

            declaringFrame = null;
            return null;
        }

        /// <summary>
        /// Classification of a parameter reference. An IMPLICIT parameter inferred by a body
        /// that sits under a deferred module open was inferred PROVISIONALLY (parameter
        /// detection ran without the module's members — before a deferred branch's modules
        /// materialize, or because the module is missing): once the module is there,
        /// the same name may resolve to a module member instead, so the reference is
        /// indeterminate. Explicit parameters, conditional binders, and implicit parameters
        /// declared outside any deferred module open's reach keep their ordinary
        /// classification — nothing a module supplies can rebind them.
        /// </summary>
        private static IdentifierClassification ClassifyParameterReference(ScopeFrame scope, string name, out SymbolDefinition? symbol)
        {
            symbol = ResolveParameter(scope, name, out var declaringFrame);
            return symbol?.Kind == SymbolKind.ImplicitParameter && declaringFrame!.HasDeferredModuleOpen
                ? IdentifierClassification.DeferredModuleReference
                : ClassifyParameterSymbol(symbol);
        }

        private SymbolDefinition? ResolveOpenHead(ScopeFrame scope, string name)
        {
            var hit = ElaboratedScopeLookup.TryLookupDirectLexicalProperty(scope.PropertyScope, name);
            return hit is null ? null : CreateLookupPropertySymbol(hit.Value.Owner, hit.Value.Property);
        }

        private Algorithm? TryResolveOpenExpression(Expr expr, ScopeFrame scope)
            => ElaboratedScopeLookup.ResolveOpenTarget(scope.PropertyScope, expr) is { } algorithm
                && algorithm is not Algorithm.Builtin
                    ? algorithm
                    : null;

        /// <summary>
        /// The editor's receiver classification: the shared compositional
        /// classification (<see cref="AstHelpers.ResolveStaticStructuralMemberProvider"/>,
        /// which navigates a chained receiver such as <c>Lib.Sub</c> structurally
        /// exactly like the evaluator) with this model's lexical lookup as the
        /// resolution power for every bare name it meets.
        /// </summary>
        private StaticStructuralMemberProvider ResolveStructuralMemberProvider(Expr expr, ScopeFrame scope)
            => ElaboratedScopeLookup.CompletedReceiver(expr, scope.PropertyScope);

        private SymbolDefinition? TryResolveDeclaredProperty(Algorithm algorithm, string name)
        {
            var hit = ElaboratedScopeLookup.TryLookupProperty(algorithm, name);
            return hit is null ? null : CreateLookupPropertySymbol(hit.Value.Owner, hit.Value.Property);
        }

        private SymbolDefinition? TryResolvePublicProperty(Algorithm algorithm, string name)
        {
            var hit = ElaboratedScopeLookup.TryLookupPublicProperty(algorithm, name);
            return hit is null ? null : CreateLookupPropertySymbol(hit.Value.Owner, hit.Value.Property);
        }

        private static bool IsIllegalOpenTarget(SymbolDefinition symbol)
            => symbol.AlgorithmValue is Algorithm.Builtin;

        private static IdentifierClassification ClassifyReferenceSymbol(SymbolDefinition? symbol)
            => symbol?.Kind switch
            {
                SymbolKind.Property => IdentifierClassification.PropertyReference,
                SymbolKind.Builtin => IdentifierClassification.Builtin,
                SymbolKind.ExplicitParameter => IdentifierClassification.ExplicitParameterReference,
                SymbolKind.ImplicitParameter => IdentifierClassification.ImplicitParameterReference,
                SymbolKind.ConditionalBinder => IdentifierClassification.ConditionalBinderReference,
                _ => IdentifierClassification.Unresolved,
            };

        private static IdentifierClassification ClassifyParameterSymbol(SymbolDefinition? symbol)
            => symbol?.Kind switch
            {
                SymbolKind.ExplicitParameter => IdentifierClassification.ExplicitParameterReference,
                SymbolKind.ImplicitParameter => IdentifierClassification.ImplicitParameterReference,
                SymbolKind.ConditionalBinder => IdentifierClassification.ConditionalBinderReference,
                _ => IdentifierClassification.Unresolved,
            };

        private static PropertyInfo CreatePropertyInfo(
            string name,
            SymbolKind kind,
            Algorithm? algorithm,
            DeclarationOccurrence? declaration,
            bool isPublic,
            PropertyExposure exposure,
            IReadOnlyList<SourceSpan>? declarationSpans,
            PropertyCallStyle preferredCallStyle = PropertyCallStyle.Plain,
            bool? supportsLexicalDotCall = null,
            bool moduleProvided = false,
            TemplatePropertyMetadataCache? templateMetadata = null)
        {
            // An imported property has no local metadata spans (its declarations carry
            // none). A document-owned property reusing imported callable metadata in a host
            // DAG reads that metadata's absent spans as absent, so only its own
            // document-owned declaration/clause heads remain.
            var documentLocalSpans = !moduleProvided;
            var supportsDotFallback = supportsLexicalDotCall
                ?? SupportsLexicalDotCall(algorithm);

            if (kind == SymbolKind.Builtin || algorithm is Algorithm.Builtin)
            {
                var signatures = CreateBuiltinSignatures(name, algorithm, supportsDotFallback);
                var preferredSignature = signatures.FirstOrDefault(signature => signature.CallStyle == preferredCallStyle)
                    ?? signatures.FirstOrDefault(signature => signature.CallStyle == PropertyCallStyle.Plain);

                return new PropertyInfo(
                    name,
                    declaration,
                    PropertyShape.Builtin,
                    isPublic,
                    exposure,
                    preferredSignature?.Parameters ?? [],
                    [])
                {
                    PreferredCallStyle = preferredSignature?.CallStyle ?? PropertyCallStyle.Plain,
                    Signatures = signatures,
                    SupportsLexicalDotCall = supportsDotFallback,
                };
            }

            var info = algorithm switch
            {
                Algorithm.User user => CreateOrdinaryPropertyInfo(name, user, declaration, isPublic, exposure, documentLocalSpans, templateMetadata),
                Algorithm.Conditional conditional => CreateConditionalPropertyInfo(
                    name,
                    conditional,
                    declaration,
                    isPublic,
                    exposure,
                    documentLocalSpans ? declarationSpans : null,
                    documentLocalSpans),
                Algorithm.Alias alias => CreateAliasPropertyInfo(name, alias, declaration, isPublic, exposure, templateMetadata),
                // A symbol carrying no algorithm keeps the ordinary shape; a Builtin never
                // reaches this switch (handled above) but the closed hierarchy is named in full.
                null or Algorithm.Builtin => new PropertyInfo(name, declaration, PropertyShape.Ordinary, isPublic, exposure, [], []),
            };
            return SpreadsOutput(algorithm) ? info with { SpreadsOutput = true } : info;
        }

        /// <summary>
        /// Whether calls to a declaration with this body have their output spread (declaration-level output
        /// spreading): a body written with the marker — a carrier's own included — or a TRANSPARENT reference whose
        /// static structure (the declaration it denotes, <see cref="Algorithm.Alias.ResolvedStructure"/>) is marked,
        /// as the front end decides for the calls it spreads. A runtime-target alias has no static target.
        /// </summary>
        private static bool SpreadsOutput(Algorithm? algorithm)
            => algorithm switch
            {
                Algorithm.Alias { HasRuntimeTarget: true } => false,
                Algorithm.Alias { IsReference: true } reference => reference.ResolvedStructure?.OutputSpread is not null,
                _ => algorithm?.OutputSpread is not null,
            };

        /// <summary>
        /// A CALLABLE ALIAS (FWD-02, binding indirection) shows its TARGET's callable surface under
        /// its own name — the target's parameters (spanless: they are declared by the target, not
        /// by the alias), its call styles and its dot-call support — and names the target through
        /// <see cref="PropertyInfo.AliasTarget"/> (<c>C(collection)</c>, alias of
        /// <c>count(collection)</c>). The binding itself stays the alias's: its declaration,
        /// visibility and exposure. An alias with no recorded target (a host-built tree) shows no
        /// parameters. The target's surface is built once per target and shared by every alias of
        /// it (K aliases of one W-wide target hold O(K + W) metadata, like FE-3's templates); only
        /// the alias-named display texts are per alias, composed on first read.
        /// </summary>
        private static PropertyInfo CreateAliasPropertyInfo(
            string name,
            Algorithm.Alias alias,
            DeclarationOccurrence? declaration,
            bool isPublic,
            PropertyExposure exposure,
            TemplatePropertyMetadataCache? templateMetadata)
        {
            // A runtime-target alias (META-S3-2) has no static target: its signature is unknown, never
            // fabricated, and it may take a lexical dot receiver as its runtime identity may.
            if (alias.ResolvedTarget is not { } target)
                return new PropertyInfo(name, declaration, PropertyShape.Ordinary, isPublic, exposure, [], [])
                {
                    SupportsLexicalDotCall = alias.HasRuntimeTarget,
                    HasUnknownRuntimeSignature = alias.HasRuntimeTarget,
                };

            var surface = templateMetadata?.AliasSurfaceFor(target, BuildAliasSurface) ?? BuildAliasSurface(target);
            var signatures = new List<PropertySignatureInfo>(surface.Signatures.Count);
            foreach (var (callStyle, parameters) in surface.Signatures)
            {
                // A target's WRITTEN EMPTY parameter list (Q-46) is shown under the alias's name, as every
                // target surface is: `Shown = Rate` over `Rate() = 21` displays `Shown()`.
                signatures.Add(new PropertySignatureInfo(
                    callStyle,
                    () => callStyle == PropertyCallStyle.Dot
                        ? FormatReceiverInjectedSignature(name, surface.ReceiverName, parameters)
                        : surface.HasWrittenEmptyList && parameters.Count == 0
                            ? CallableSignature.FormatWrittenEmptyListDisplayText(name)
                            : CallableSignature.FormatDisplayText(name, parameters.Select(static parameter => parameter.DisplayName)),
                    parameters));
            }

            return new PropertyInfo(name, declaration, PropertyShape.Ordinary, isPublic, exposure, surface.Parameters, [])
            {
                Signatures = signatures,
                PreferredCallStyle = surface.PreferredCallStyle,
                SupportsLexicalDotCall = surface.SupportsLexicalDotCall,
                AliasTarget = surface.AliasTarget,
            };
        }

        /// <summary>The callable surface of an alias target, shared by every alias of it.</summary>
        internal sealed record AliasSurface(
            SharedPropertyParameterList Parameters,
            IReadOnlyList<(PropertyCallStyle CallStyle, SharedPropertyParameterList Parameters)> Signatures,
            PropertyCallStyle PreferredCallStyle,
            bool SupportsLexicalDotCall,
            string ReceiverName,
            PropertyAliasTargetInfo AliasTarget,
            bool HasWrittenEmptyList);

        private static AliasSurface BuildAliasSurface(ImplicitArgumentResolver.AliasTarget target)
        {
            var kind = target.Algorithm is Algorithm.Builtin ? SymbolKind.Builtin : SymbolKind.Property;
            var targetSurface = CreatePropertyInfo(
                target.DisplayName, kind, target.Algorithm, declaration: null, isPublic: true, PropertyExposure.Exported, declarationSpans: null, moduleProvided: true);
            var targetDisplay = target.Signature.Unnameable is not null
                ? $"{target.DisplayName} (clause family without nameable positions)"
                : targetSurface.DisplaySignature;
            var plain = targetSurface.FindSignature(PropertyCallStyle.Plain)?.Parameters ?? targetSurface.Parameters;
            return new AliasSurface(
                Share(targetSurface.Parameters),
                [.. targetSurface.Signatures.Select(static signature => (signature.CallStyle, Share(signature.Parameters)))],
                targetSurface.PreferredCallStyle,
                targetSurface.SupportsLexicalDotCall,
                plain.Count > 0 ? plain[0].Name : string.Empty,
                new PropertyAliasTargetInfo(target.DisplayName, targetDisplay),
                HasWrittenEmptyList: target.Algorithm is Algorithm.User { HasExplicitParameterList: true, ParameterPatterns.Count: 0 });

            static SharedPropertyParameterList Share(IReadOnlyList<PropertyParameterInfo> parameters)
                => parameters as SharedPropertyParameterList ?? new SharedPropertyParameterList([.. parameters]);
        }

        private static bool SupportsLexicalDotCall(Algorithm? algorithm)
            => algorithm switch
            {
                Algorithm.User user => user.ParameterPatterns.Count > 0,
                // An alias is called as its target, so it takes a dot receiver exactly when the target does.
                // A runtime-target alias's identity is known only at run time and may take one.
                Algorithm.Alias alias => alias.ResolvedTarget is { } aliasTarget
                    ? SupportsLexicalDotCall(aliasTarget.Algorithm)
                    : alias.HasRuntimeTarget,
                Algorithm.Conditional conditional =>
                    ConditionalSignatureHead(conditional)?.TopLevelArity() > 0,
                Algorithm.Builtin(var builtin) =>
                    BuiltinRegistry.GetBuiltin(builtin).PlainSignature.TopLevelParameterCount > 0,
                _ => false,
            };

        private static PropertyInfo CreateOrdinaryPropertyInfo(
            string name,
            Algorithm.User algorithm,
            DeclarationOccurrence? declaration,
            bool isPublic,
            PropertyExposure exposure,
            bool documentLocalSpans,
            TemplatePropertyMetadataCache? templateMetadata = null)
        {
            // FE-3: a property whose callable holds a shared implicit-signature template reads the
            // template's metadata, built once per template and shared by every owner over it; only
            // the owner-specific display texts remain, composed on first read.
            if (templateMetadata is not null
                && algorithm.ParameterPatterns is ImplicitSignatureTemplate template
                && !template.Facts.HasRecoveryPlaceholder)
            {
                return CreateTemplatePropertyInfo(name, algorithm, template, declaration, isPublic, exposure, documentLocalSpans, templateMetadata);
            }

            // Recovery binders have no written name. Their parser provenance keeps
            // them distinct from locationless imported parameters, including when
            // a host copies an imported body under a document-owned declaration.
            // An existence question: every reachable capture leaf is met by the expand-once walk
            // (SHARED-DAG RULE), so a host-built signature sharing groups is not expanded per path here.
            if (ParameterPattern.CapturesExpandingSharedNodesOnce(algorithm.ParameterPatterns)
                .Any(static parameter => parameter.IsRecoveryPlaceholder))
            {
                algorithm = algorithm with
                {
                    ParameterPatterns = algorithm.ParameterPatterns.Select(RecoveryDisplayParameter).ToArray(),
                };
            }
            var signature = CallableSignature.FromAlgorithm(name, algorithm);
            var parameters = CreateOrdinaryParameters(signature, documentLocalSpans);
            return new PropertyInfo(
                name,
                declaration,
                PropertyShape.Ordinary,
                isPublic,
                exposure,
                parameters,
                [])
            {
                Signatures = CreateOrdinarySignatures(signature, parameters, documentLocalSpans),
                SupportsLexicalDotCall = signature.TopLevelParameterCount > 0,
            };
        }

        private static ParameterPattern RecoveryDisplayParameter(ParameterPattern pattern)
            => pattern switch
            {
                CaptureParameterPattern capture when capture.Parameter.IsRecoveryPlaceholder =>
                    new CaptureParameterPattern(capture.Parameter with { Name = "?" }),
                CaptureParameterPattern => pattern,
                SequenceValueParameterPattern group => group with {
                    Items = group.Items.Select(RecoveryDisplayParameter).ToArray() },
                ListValueParameterPattern list => list with {
                    Items = list.Items.Select(RecoveryDisplayParameter).ToArray() },
                UnpackingParameterPattern unpacking => new UnpackingParameterPattern(
                    unpacking.Items.Select(RecoveryDisplayParameter).ToArray()),
            };

        private static IReadOnlyList<PropertyParameterInfo> CreateOrdinaryParameters(
            CallableSignature signature,
            bool documentLocalSpans)
        {
            var parameters = new List<PropertyParameterInfo>(signature.Parameters.Count);

            foreach (var parameter in signature.Parameters)
            {
                parameters.Add(new PropertyParameterInfo(
                    parameter.Name,
                    ToPropertyParameterKind(parameter.Source),
                    documentLocalSpans ? GetSourceSpan(parameter) : null)
                {
                    IsCollecting = parameter.Kind == ParameterKind.Collecting,
                    IsMeta = parameter.Kind == ParameterKind.Meta,
                    // Unlike a declaration span, an origin needs no document-local gate: module content has no spans, so a span
                    // here always belongs to this document, and a local alias's surface keeps its target's origins.
                    OriginSpans = InferredOriginSpans(parameter),
                    HasSharedCycleOrigin = HasSharedCycleOrigin(parameter),
                });
            }

            return parameters;
        }

        /// <summary>
        /// One signature slot of a pattern-display layout. A structural slot IS a group, so it reads as a capture's flat
        /// entry does: a declared group is located where it is written, and an inferred one names its written group as an
        /// origin instead, because that group is not this signature's declaration of the slot. A filtered group is no
        /// written pattern, so it never has a location, and a capture slot stays as it is here (its flat entry locates it).
        /// </summary>
        private static PropertyParameterInfo CreatePatternDisplayParameter(
            ParameterPattern pattern,
            PropertyParameterKind kind,
            bool documentLocalSpans)
        {
            var source = ParameterPattern.GroupSource(pattern);
            var written = documentLocalSpans && kind == PropertyParameterKind.Explicit ? source?.WrittenSpan : null;
            return new PropertyParameterInfo(pattern.DisplayName, kind, written)
            {
                DisplayNameOverride = pattern.DisplayName,
                IsMeta = pattern is CaptureParameterPattern { Kind: ParameterKind.Meta },
                OriginSpans = kind == PropertyParameterKind.Implicit && source is { } origin
                    ? new OriginSpanList([origin.OriginSpan])
                    : [],
            };
        }

        private static IReadOnlyList<PropertySignatureInfo> CreateOrdinarySignatures(
            CallableSignature signature,
            IReadOnlyList<PropertyParameterInfo> flatParameters,
            bool documentLocalSpans)
        {
            if (signature.ParameterPatterns.Count == 0)
            {
                // A WRITTEN EMPTY parameter list (Q-46: `F() = body`) is signature information of its own:
                // one plain signature with no parameter, shown with its written parentheses. A property
                // with no written list has no signature to show, and nothing takes a dot receiver.
                return signature.HasExplicitParameterList
                    ? SafeReadOnlyCollection.Over(new PropertySignatureInfo[]
                    {
                        new(PropertyCallStyle.Plain, CallableSignature.FormatWrittenEmptyListDisplayText(signature.Name), []),
                    })
                    : [];
            }

            var bindingPlan = CallableBindingPlan.FromSignature(signature);
            var useFlatParameters = bindingPlan.TryGetFlatFixedLayout(out _)
                || bindingPlan.TryGetFlatCollectingLayout(out _, out _, out _);

            var patternParameterKind = signature.HasExplicitParameterList
                ? PropertyParameterKind.Explicit
                : ToPropertyParameterKind(signature.Parameters.FirstOrDefault()?.Source ?? CallableParameterSource.Implicit);

            var displayParameters = signature.ParameterPatterns
                .Select(pattern => CreatePatternDisplayParameter(pattern, patternParameterKind, documentLocalSpans))
                .ToList();

            var signatureParameters = useFlatParameters ? flatParameters : displayParameters;

            var signatures = new List<PropertySignatureInfo>
            {
                new(
                    PropertyCallStyle.Plain,
                    signature.DisplayText,
                    signatureParameters),
            };

            if (signatureParameters.Count > 0)
                signatures.Add(CreateReceiverInjectedSignature(signature.Name, signatureParameters));

            return SafeReadOnlyCollection.Over(signatures.ToArray());
        }

        /// <summary>
        /// FE-3: the owner-independent editor metadata of one shared implicit-signature template
        /// (per parameter source and span locality): the flat parameter list, the signature
        /// parameters (flat or pattern-display, by the binding plan's layout), and the
        /// receiver-injected tail. Built once per build and handed to every owner property over the
        /// template as library-owned immutable lists, so K owners never hold K copies of L entries.
        /// </summary>
        internal sealed class TemplatePropertyMetadataCache
        {
            private readonly Dictionary<(ImplicitSignatureTemplate Template, CallableParameterSource Source, bool DocumentLocalSpans), TemplatePropertyMetadata> _metadata
                = new(new MetadataKeyComparer());

            // One callable surface per alias TARGET (exact algorithm reference and display name), shared
            // by every alias of it.
            private readonly Dictionary<(Algorithm Target, string DisplayName), AliasSurface> _aliasSurfaces
                = new(new AliasSurfaceKeyComparer());

            public AliasSurface AliasSurfaceFor(
                ImplicitArgumentResolver.AliasTarget target,
                Func<ImplicitArgumentResolver.AliasTarget, AliasSurface> build)
            {
                var key = (target.Algorithm, target.DisplayName);
                if (!_aliasSurfaces.TryGetValue(key, out var surface))
                {
                    surface = build(target);
                    _aliasSurfaces.Add(key, surface);
                }

                return surface;
            }

            private sealed class AliasSurfaceKeyComparer : IEqualityComparer<(Algorithm Target, string DisplayName)>
            {
                public bool Equals((Algorithm Target, string DisplayName) x, (Algorithm Target, string DisplayName) y)
                    => ReferenceEquals(x.Target, y.Target) && string.Equals(x.DisplayName, y.DisplayName, StringComparison.Ordinal);

                public int GetHashCode((Algorithm Target, string DisplayName) key)
                    => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Target), StringComparer.Ordinal.GetHashCode(key.DisplayName));
            }

            /// <summary>
            /// The metadata of <paramref name="template"/>: shared for a flat template; for a composed
            /// signature, the owner-local head's parameters over the tail's shared metadata.
            /// Grouped and collecting heads also compose; both flat and pattern-display tail
            /// views are cached so changing layout never expands the tail per owner.
            /// </summary>
            public TemplatePropertyMetadata? For(
                ImplicitSignatureTemplate template,
                Algorithm.User owner,
                bool documentLocalSpans,
                Func<CallableSignature, bool, TemplatePropertyMetadata> build)
            {
                var source = owner.HasExplicitParameterList ? CallableParameterSource.Explicit : CallableParameterSource.Implicit;
                if (template.Tail is not { } tail)
                    return Shared(template, source, documentLocalSpans, owner, build);

                var shared = Shared(tail, source, documentLocalSpans, owner: null, build);
                var head = build(CallableSignature.FromAlgorithm(string.Empty,
                    owner with { ParameterPatterns = template.Head }), documentLocalSpans);
                var useFlat = head.UsesFlatParameters && shared.UsesFlatParameters
                    && template.Facts.TopLevelCollectingCount <= 1;
                var flat = SharedPropertyParameterList.Concat([.. head.FlatParameters], shared.FlatParameters);
                var patterns = SharedPropertyParameterList.Concat([.. head.PatternParameters], shared.PatternParameters);
                var signatureParameters = useFlat ? flat : patterns;
                var headSignature = useFlat ? head.FlatParameters : head.PatternParameters;
                var tailSignature = useFlat ? shared.FlatParameters : shared.PatternParameters;
                var dot = headSignature.Count == 0
                    ? shared.DotParameters
                    : SharedPropertyParameterList.Concat(
                        [.. headSignature.Skip(1)], tailSignature);
                return new TemplatePropertyMetadata(
                    flat,
                    patterns,
                    signatureParameters,
                    dot,
                    signatureParameters.Count > 0 ? signatureParameters[0].Name : string.Empty,
                    useFlat);
            }

            private TemplatePropertyMetadata Shared(
                ImplicitSignatureTemplate template,
                CallableParameterSource source,
                bool documentLocalSpans,
                Algorithm.User? owner,
                Func<CallableSignature, bool, TemplatePropertyMetadata> build)
            {
                var key = (template, source, documentLocalSpans);
                if (!_metadata.TryGetValue(key, out var metadata))
                {
                    var signatureOwner = owner ?? new Algorithm.User(null, template, [], [], []) { HasExplicitParameterList = source == CallableParameterSource.Explicit };
                    metadata = build(CallableSignature.FromAlgorithm(string.Empty, signatureOwner), documentLocalSpans);
                    _metadata.Add(key, metadata);
                }

                return metadata;
            }

            private sealed class MetadataKeyComparer : IEqualityComparer<(ImplicitSignatureTemplate Template, CallableParameterSource Source, bool DocumentLocalSpans)>
            {
                public bool Equals(
                    (ImplicitSignatureTemplate Template, CallableParameterSource Source, bool DocumentLocalSpans) x,
                    (ImplicitSignatureTemplate Template, CallableParameterSource Source, bool DocumentLocalSpans) y)
                    => ReferenceEquals(x.Template, y.Template) && x.Source == y.Source && x.DocumentLocalSpans == y.DocumentLocalSpans;

                public int GetHashCode((ImplicitSignatureTemplate Template, CallableParameterSource Source, bool DocumentLocalSpans) key)
                    => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Template), key.Source, key.DocumentLocalSpans);
            }
        }

        internal sealed record TemplatePropertyMetadata(
            SharedPropertyParameterList FlatParameters,
            SharedPropertyParameterList PatternParameters,
            SharedPropertyParameterList SignatureParameters,
            SharedPropertyParameterList DotParameters,
            string ReceiverName,
            bool UsesFlatParameters);

        private static TemplatePropertyMetadata BuildTemplatePropertyMetadata(CallableSignature signature, bool documentLocalSpans)
        {
            var flat = new SharedPropertyParameterList([.. CreateOrdinaryParameters(signature, documentLocalSpans)]);
            var bindingPlan = CallableBindingPlan.FromSignature(signature);
            var useFlatParameters = bindingPlan.TryGetFlatFixedLayout(out _)
                || bindingPlan.TryGetFlatCollectingLayout(out _, out _, out _);
            var patternParameterKind = signature.HasExplicitParameterList
                ? PropertyParameterKind.Explicit
                : ToPropertyParameterKind(signature.Parameters.FirstOrDefault()?.Source ?? CallableParameterSource.Implicit);
            var patternParameters = new SharedPropertyParameterList([.. signature.ParameterPatterns
                    .Select(pattern => CreatePatternDisplayParameter(pattern, patternParameterKind, documentLocalSpans))]);
            var signatureParameters = useFlatParameters ? flat : patternParameters;
            var dot = new SharedPropertyParameterList([.. signatureParameters.Skip(1)]);
            var receiverName = signatureParameters.Count > 0 ? signatureParameters[0].Name : string.Empty;
            return new TemplatePropertyMetadata(flat, patternParameters, signatureParameters, dot, receiverName, useFlatParameters);
        }

        private static PropertyInfo CreateTemplatePropertyInfo(
            string name,
            Algorithm.User algorithm,
            ImplicitSignatureTemplate template,
            DeclarationOccurrence? declaration,
            bool isPublic,
            PropertyExposure exposure,
            bool documentLocalSpans,
            TemplatePropertyMetadataCache templateMetadata)
        {
            var metadata = templateMetadata.For(template, algorithm, documentLocalSpans, BuildTemplatePropertyMetadata);
            if (metadata is null)
                return CreateOrdinaryPropertyInfo(name, algorithm, declaration, isPublic, exposure, documentLocalSpans, templateMetadata: null);
            // The same texts CreateOrdinarySignatures formats eagerly, composed on first read.
            var signatures = new List<PropertySignatureInfo>(2)
            {
                new(
                    PropertyCallStyle.Plain,
                    () => CallableSignature.FormatDisplayText(name, template.Select(static pattern => pattern.DisplayName)),
                    metadata.SignatureParameters),
            };
            if (metadata.SignatureParameters.Count > 0)
            {
                signatures.Add(new(
                    PropertyCallStyle.Dot,
                    () => FormatReceiverInjectedSignature(name, metadata.ReceiverName, metadata.DotParameters),
                    metadata.DotParameters));
            }

            return new PropertyInfo(
                name,
                declaration,
                PropertyShape.Ordinary,
                isPublic,
                exposure,
                metadata.FlatParameters,
                [])
            {
                Signatures = signatures,
                SupportsLexicalDotCall = template.Count > 0,
            };
        }

        private static PropertyInfo CreateConditionalPropertyInfo(
            string name,
            Algorithm.Conditional algorithm,
            DeclarationOccurrence? declaration,
            bool isPublic,
            PropertyExposure exposure,
            IReadOnlyList<SourceSpan>? declarationSpans,
            bool documentLocalSpans)
        {
            var head = ConditionalSignatureHead(algorithm);
            var arity = head?.TopLevelArity() ?? 0;
            var parameters = CreateConditionalSignatureParameters(head, arity, documentLocalSpans);
            var signatures = new List<PropertySignatureInfo>();

            if (arity > 0)
            {
                signatures.Add(new PropertySignatureInfo(
                    PropertyCallStyle.Plain,
                    CallableSignature.FormatDisplayText(
                        name,
                        parameters.Select(static parameter => parameter.DisplayName)),
                    parameters));
                signatures.Add(CreateReceiverInjectedSignature(name, parameters));
            }

            return new PropertyInfo(
                name,
                declaration,
                PropertyShape.Conditional,
                isPublic,
                exposure,
                Parameters: [],
                CreateConditionalBranches(name, algorithm, declarationSpans))
            {
                Signatures = SafeReadOnlyCollection.Over(signatures.ToArray()),
                SupportsLexicalDotCall = arity > 0,
            };
        }

        private static Pattern? ConditionalSignatureHead(Algorithm.Conditional algorithm)
            => algorithm.Branches.FirstOrDefault(static branch => !branch.HasRecoveredHead)?.Pattern;

        private static IReadOnlyList<PropertyParameterInfo> CreateConditionalSignatureParameters(
            Pattern? firstPattern,
            int arity,
            bool documentLocalSpans)
        {
            if (firstPattern is null || arity == 0)
                return [];

            IReadOnlyList<Pattern> topLevelPatterns = firstPattern is Pattern.SequenceValue(var items)
                ? items
                : [firstPattern];
            var parameters = new PropertyParameterInfo[arity];

            for (var i = 0; i < arity; i++)
            {
                var pattern = topLevelPatterns[i];
                var name = pattern is Pattern.Bind bind && Lexer.IsValidIdentifier(bind.Name)
                    ? bind.Name
                    : arity == 1
                        ? "value"
                        : $"argument{i + 1}";
                parameters[i] = new PropertyParameterInfo(
                    name,
                    PropertyParameterKind.ConditionalBinder,
                    documentLocalSpans ? pattern switch
                    {
                        Pattern.Bind binder => binder.NameSpan,
                        Pattern.SequenceValue group => group.Span,
                        Pattern.ListValue list => list.Span,
                        _ => null,
                    } : null)
                {
                    IsCollecting = pattern is Pattern.Bind { ParameterKind: ParameterKind.Collecting },
                };
            }

            return SafeReadOnlyCollection.Over(parameters);
        }

        private static IReadOnlyList<PropertySignatureInfo> CreateBuiltinSignatures(
            string name,
            Algorithm? algorithm,
            bool supportsLexicalDotCall)
        {
            var plainSignature = CreateBuiltinCallableSignature(name, algorithm, PropertyCallStyle.Plain);
            var plainParameters = CreatePropertyParameters(plainSignature, PropertyParameterKind.Explicit);
            if (plainParameters.Count == 0)
                return [];

            var signatures = new List<PropertySignatureInfo>
            {
                new(
                    PropertyCallStyle.Plain,
                    plainSignature.DisplayText,
                    plainParameters),
            };

            if (supportsLexicalDotCall)
            {
                var dotSignature = CreateBuiltinCallableSignature(name, algorithm, PropertyCallStyle.Dot);
                var dotParameters = CreatePropertyParameters(dotSignature, PropertyParameterKind.Explicit);
                signatures.Add(new PropertySignatureInfo(
                    PropertyCallStyle.Dot,
                    FormatReceiverInjectedSignature(name, plainParameters[0].Name, dotParameters),
                    dotParameters));
            }

            return SafeReadOnlyCollection.Over(signatures.ToArray());
        }

        private static CallableSignature CreateBuiltinCallableSignature(
            string name,
            Algorithm? algorithm,
            PropertyCallStyle callStyle)
        {
            if (algorithm is Algorithm.User user)
            {
                var parameters = callStyle == PropertyCallStyle.Dot
                    ? user.Parameters.Skip(1)
                    : user.Parameters;
                return CallableSignature.FromParameterDeclarations(
                    name,
                    [.. parameters],
                    CallableParameterSource.Builtin);
            }

            if (algorithm is not Algorithm.Builtin(var builtin))
                return new CallableSignature(name, []);

            return BuiltinRegistry.GetBuiltin(builtin).GetSignature(
                callStyle == PropertyCallStyle.Dot ? BuiltinCallStyle.Dot : BuiltinCallStyle.Plain);
        }

        private static IReadOnlyList<PropertyParameterInfo> CreatePropertyParameters(
            CallableSignature signature,
            PropertyParameterKind parameterKind)
        {
            return signature.Parameters
                .Select(parameter => new PropertyParameterInfo(
                    parameter.Name,
                    parameterKind,
                    GetSourceSpan(parameter))
                {
                    IsCollecting = parameter.Kind == ParameterKind.Collecting,
                    IsMeta = parameter.Kind == ParameterKind.Meta,
                    OriginSpans = InferredOriginSpans(parameter),
                    HasSharedCycleOrigin = HasSharedCycleOrigin(parameter),
                })
                .ToList();
        }

        private static PropertySignatureInfo CreateReceiverInjectedSignature(
            string name,
            IReadOnlyList<PropertyParameterInfo> plainParameters)
        {
            var dotParameters = SafeReadOnlyCollection.Over(plainParameters.Skip(1).ToArray());
            return new PropertySignatureInfo(
                PropertyCallStyle.Dot,
                FormatReceiverInjectedSignature(name, plainParameters[0].Name, dotParameters),
                dotParameters);
        }

        private static string FormatReceiverInjectedSignature(
            string name,
            string receiverName,
            IReadOnlyList<PropertyParameterInfo> parameters)
        {
            var receiverDisplay = Lexer.IsValidIdentifier(receiverName) ? receiverName : "value";
            var parameterList = string.Join(", ", parameters.Select(static parameter => parameter.DisplayName));
            return parameters.Count == 0
                ? $"{receiverDisplay}.{name}"
                : $"{receiverDisplay}.{name}({parameterList})";
        }

        private static PropertyParameterKind ToPropertyParameterKind(CallableParameterSource source)
            => source switch
            {
                CallableParameterSource.Implicit => PropertyParameterKind.Implicit,
                _ => PropertyParameterKind.Explicit,
            };

        private static SourceSpan? GetSourceSpan(CallableParameter parameter)
            => parameter.Source == CallableParameterSource.Explicit
                && parameter.DeclaringPattern is CaptureParameterPattern capture
                    ? capture.Span
                    : null;

        private static ParameterDeclaration? InferredDeclaration(CallableParameter parameter)
            => parameter.Source == CallableParameterSource.Implicit && parameter.DeclaringPattern is CaptureParameterPattern capture
                ? capture.Parameter
                : null;

        private static bool HasSharedCycleOrigin(CallableParameter parameter)
            => InferredDeclaration(parameter)?.InferredProvenance?.CycleOrigin is not null;

        /// <summary>The source spans of an inferred parameter (R1): one origin, or the set a recursive group shares.</summary>
        private static IReadOnlyList<SourceSpan> InferredOriginSpans(CallableParameter parameter)
        {
            if (InferredDeclaration(parameter) is not { } declaration)
                return [];
            if (declaration.InferredProvenance?.CycleOrigin is { } cycle)
            {
                return new OriginSpanList([.. cycle.Roots.Select(static root => root.Span)
                    .Where(static span => span.HasValue).Select(static span => span!.Value).Distinct()]);
            }

            return declaration.OriginSpan is { } span ? new OriginSpanList([span]) : [];
        }

        /// <summary>An immutable span list with VALUE equality: two models of one document compare equal.</summary>
        private sealed class OriginSpanList(SourceSpan[] spans) : IReadOnlyList<SourceSpan>
        {
            public int Count => spans.Length;

            public SourceSpan this[int index] => spans[index];

            public IEnumerator<SourceSpan> GetEnumerator() => ((IEnumerable<SourceSpan>)spans).GetEnumerator();

            System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => spans.GetEnumerator();

            public override bool Equals(object? obj) => obj is OriginSpanList other && spans.SequenceEqual(other);

            public override int GetHashCode()
            {
                var hash = new HashCode();
                foreach (var span in spans)
                    hash.Add(span);
                return hash.ToHashCode();
            }
        }

        private static IReadOnlyList<ConditionalBranchInfo> CreateConditionalBranches(
            string name,
            Algorithm.Conditional algorithm,
            IReadOnlyList<SourceSpan>? declarationSpans)
        {
            var branches = new List<ConditionalBranchInfo>(algorithm.Branches.Count);

            for (var i = 0; i < algorithm.Branches.Count; i++)
            {
                var branch = algorithm.Branches[i];
                SourceSpan? headSpan = declarationSpans is not null && i < declarationSpans.Count
                    ? declarationSpans[i]
                    : null;
                var binderNames = new List<string>();
                var displayPattern = DescribeBinders(branch.Pattern);
                branches.Add(new ConditionalBranchInfo(
                    ConditionalBranchHeadFormatter.Format(name, displayPattern),
                    headSpan,
                    binderNames));

                Pattern DescribeBinders(Pattern pattern)
                {
                    switch (pattern)
                    {
                        case Pattern.Bind { IsRecoveryPlaceholder: true } binder:
                            return binder with { Name = "?" };
                        case Pattern.Bind binder:
                            binderNames.Add(binder.Name);
                            return binder;
                        case Pattern.SequenceValue group:
                            return group with { Items = group.Items.Select(DescribeBinders).ToArray() };
                        case Pattern.ListValue list:
                            return list with { Items = list.Items.Select(DescribeBinders).ToArray() };
                        case Pattern.LitInt or Pattern.LitString or Pattern.LitBool:
                            return pattern;
                        default:
                            throw new InvalidOperationException($"Unhandled pattern: {pattern.GetType().Name}");
                    }
                }
            }

            return branches;
        }

        private void TrackPropertyInfo(PropertyInfo? propertyInfo)
        {
            if (propertyInfo is null || !_seenPropertyInfos.Add(propertyInfo))
                return;

            _propertyInfos.Add(propertyInfo);
        }

        private DeclarationOccurrence CreateDeclarationOccurrence(string name, SourceSpan span, OccurrenceKind kind)
        {
            var declaration = new DeclarationOccurrence(name, span, kind);
            _declarations.Add(declaration);
            return declaration;
        }

        private void AddResolution(
            IdentifierOccurrence occurrence,
            IdentifierClassification classification,
            DeclarationOccurrence? declaration,
            PropertyInfo? propertyInfo)
        {
            TrackPropertyInfo(propertyInfo);
            _identifierResolutions.Add(new IdentifierResolution(occurrence, classification, declaration, propertyInfo));
        }

        private void AddReference(
            string name,
            SourceSpan? span,
            OccurrenceKind kind,
            IdentifierClassification classification,
            DeclarationOccurrence? declaration,
            PropertyInfo? propertyInfo)
        {
            // SemanticModel is source-backed: if there is no real identifier token
            // in source, there is no identifier occurrence to record. A token inside a
            // load-elaborated module is positioned in the MODULE's text: it is not a
            // site of the current document, so it records nothing either.
            if (span is not { } written || InModuleProvidedSubtree)
                return;

            var occurrence = new IdentifierOccurrence(name, written, kind);
            _identifierOccurrences.Add(occurrence);
            AddResolution(occurrence, classification, declaration, propertyInfo);
        }

        private DeclarationOccurrence AddDeclaration(
            string name,
            SourceSpan span,
            OccurrenceKind kind,
            IdentifierClassification classification,
            PropertyInfo? propertyInfo = null)
        {
            var declaration = CreateDeclarationOccurrence(name, span, kind);
            if (propertyInfo is not null)
                _propertyInfoByDeclaration[declaration] = propertyInfo;
            AddResolution(declaration, classification, declaration, propertyInfo);
            return declaration;
        }

        // ── Scope visibility (editor completion) ────────────────────────────

        private ScopeRegionBuilder OpenScopeRegion(Algorithm algorithm, SourceSpan? seedSpan)
        {
            var isRoot = _regionStack.Count == 0;

            // A loaded module's spans are positioned in the MODULE's source text,
            // so no span inside its subtree may become a current-document scope
            // region, extend an enclosing document hull, or register a document
            // site (see InModuleProvidedSubtree). The state is seeded from the
            // structural provenance set and inherited by every nested region, open
            // target, and frameless open-list row walked inside. The document root
            // is never suppressed: a host analyzing a module directly makes that
            // module's text the current document.
            var suppressed = !isRoot
                && (IsModuleProvided(algorithm) || _regionStack[^1].Suppressed);

            var region = new ScopeRegionBuilder(isRoot, suppressed, _regionStack.Count);
            region.Extend(seedSpan);
            _regionStack.Add(region);
            return region;
        }

        private void CloseScopeRegion(ScopeRegionBuilder region, ScopeFrame scope)
        {
            _regionStack.RemoveAt(_regionStack.Count - 1);

            if (!region.Suppressed)
            {
                // A nested scope's content is part of the enclosing scope's source
                // extent, so the hull folds outward before the region is emitted.
                if (_regionStack.Count > 0)
                    _regionStack[^1].Extend(region.Hull);

                // The root region is addressable without a span. A nested scope with
                // no source anchor at all (possible only in host-built trees) has no
                // position a cursor could reach, so it is not emitted. Its visible set is
                // derived after the walk (see EmitScopeVisibilities), in this emission order.
                if (region.IsRoot || region.Hull is not null)
                    RegisterVisibleMetadata(scope);
                if (region.IsRoot)
                    _pendingScopes.Add(new PendingScope(Span: null, region.NestingDepth, scope));
                else if (region.Hull is { } hull)
                    _pendingScopes.Add(new PendingScope(hull, region.NestingDepth, scope));
            }

            ReleaseFrameMetadata(scope);
        }

        private void ExtendCurrentRegion(SourceSpan? span)
        {
            if (_regionStack.Count > 0 && !_regionStack[^1].Suppressed)
                _regionStack[^1].Extend(span);
        }

        private void ExtendRegionWithDeclarationAnchors(
            Algorithm algorithm,
            IReadOnlyDictionary<string, SymbolDefinition>? extraParameters)
        {
            foreach (var property in algorithm.Properties)
            {
                foreach (var span in property.DeclarationSpans)
                    ExtendCurrentRegion(span);
            }

            // Written parameter declarations anchor the scope region; an inferred signature
            // has no declaration written in THIS owner. Lifted captures may retain a
            // callee's span, so the owner-level explicit-list bit is authoritative.
            if (algorithm is Algorithm.User { HasExplicitParameterList: true } written)
            {
                foreach (var parameter in written.Parameters)
                    ExtendCurrentRegion(parameter.Span);
            }

            if (extraParameters is null)
                return;

            foreach (var symbol in extraParameters.Values)
                ExtendCurrentRegion(symbol.Declaration?.Span);
        }

        // ── FE-4b: persistent scope visibility ──────────────────────────────

        // The old visibility enumeration also registered one-level member declarations.
        // Preserve those side effects at the same walk boundary: tied source spans expose
        // registration order through Declarations and FindResolutionAt. The worklists hold only
        // unfinished metadata, never a scope's visible-name snapshot: per lookup level, the level's
        // own members (direct), and per level and open target, the members the level opens (open).
        //
        // SHADOWED ENTRIES ARE PARKED, NOT RESCANNED. A scope closing over a level examines each of
        // the level's entries once, and the entry then leaves the worklist: FINISHED — registered now
        // or before, or decided for good (no later scope over the level can register it) — or
        // PARKED on the frame that shadows it at this scope. A frame is a parent only inside its own
        // region, so every scope that closes over the level before that frame's region closes lies
        // inside the region with the frame in its chain (a scope closing there without it is rooted
        // at the prelude and holds no level from outside the region): the shadow holds for it too,
        // and the entry would register nothing. ReleaseFrameMetadata returns parked entries when the
        // region closes, and a worklist is always examined in declaration order. What is registered,
        // and in which order, is therefore exactly what rescanning every unfinished entry at every
        // close registers (RegisterVisibleMetadataByRescan, the retained differential oracle); the
        // shadowed entries are no longer examined again at every close inside the shadowing region.
        private readonly Dictionary<ElaboratedPropertyScope, MetadataWorklist> _directMetadata = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<ElaboratedPropertyScope, Dictionary<Algorithm, MetadataWorklist>> _openMetadata = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Algorithm, List<PendingMetadata>> _openMetadataCandidates = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<ScopeFrame, List<ParkedMetadata>> _parkedMetadata = new(ReferenceEqualityComparer.Instance);
        private readonly MetadataWorklist _emptyWorklist = new();

        private readonly HashSet<Algorithm> _registeredMemberSurfaces = new(ReferenceEqualityComparer.Instance);

        /// <summary>One unfinished registration: a property and its index in the list it was taken from.</summary>
        private readonly record struct PendingMetadata(int Index, Property Property);

        /// <summary>An entry parked on a shadowing frame, and the worklist it returns to.</summary>
        private readonly record struct ParkedMetadata(MetadataWorklist Worklist, PendingMetadata Entry);

        /// <summary>
        /// The unfinished metadata of one lookup level (its own members) or of one level and one open
        /// target (the members the level opens). A closing scope examines every entry, and each one
        /// finishes, is parked, or — only where no frame of this build can hold it — stays for the next
        /// close; parked entries come back appended (<see cref="ReleaseFrameMetadata"/>).
        /// </summary>
        private sealed class MetadataWorklist
        {
            public List<PendingMetadata> Entries { get; } = [];

            private bool _ordered = true;

            public void Return(PendingMetadata entry)
            {
                if (Entries.Count > 0 && Entries[^1].Index > entry.Index)
                    _ordered = false;
                Entries.Add(entry);
            }

            /// <summary>The entries in declaration order.</summary>
            public List<PendingMetadata> InOrder()
            {
                if (!_ordered)
                {
                    Entries.Sort(static (left, right) => left.Index.CompareTo(right.Index));
                    _ordered = true;
                }

                return Entries;
            }
        }

        private void ObserveMetadataEntry()
        {
            FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelMetadata, _cancellationToken);
            _observations?.RecordScopeVisibilityMetadataEntry();
        }

        private bool MembersRegistered(Algorithm algorithm)
        {
            if (MemberSurface(algorithm) is not { } user || _registeredMemberSurfaces.Contains(user) || _memberSymbolCache.ContainsKey(user))
                return true;
            foreach (var property in user.Properties)
            {
                ObserveMetadataEntry();
                if (!IsSyntheticProperty(property) && !_propertySymbolCache.ContainsKey(property))
                    return false;
            }
            _registeredMemberSurfaces.Add(user);
            return true;
        }

        /// <summary>
        /// The frame of <paramref name="scope"/>'s chain that decides <paramref name="name"/> directly — the
        /// nearest one binding it as a parameter or declaring it as a real (non-synthetic) property — and the
        /// property it selects (null for a parameter); null when no frame decides it.
        /// </summary>
        private static ScopeFrame? DirectVisibilityDecider(ScopeFrame scope, string name, out Property? selected)
        {
            selected = null;
            for (var current = scope; current is not null; current = current.Parent)
            {
                if (current.Parameters.ContainsKey(name))
                    return current;
                var hit = current.PropertyScope.TryLookupOwnProperty(name);
                if (hit is null)
                    continue;
                // Synthetic entries never decide completion; a later real declaration of
                // the same spelling is still eligible in a host-built/recovery tree.
                if (IsSyntheticProperty(hit.Value.Property))
                    hit = current.PropertyScope.Properties
                        .Where(h => h.Property.Name == name && !IsSyntheticProperty(h.Property))
                        .Select(static h => (PropertyLookupHit?)h).FirstOrDefault();
                if (hit is null)
                    continue;
                selected = hit.Value.Property;
                return current;
            }
            return null;
        }

        private void RegisterVisibleMetadata(ScopeFrame scope)
        {
            if (_rescanReference)
            {
                RegisterVisibleMetadataByRescan(scope);
                return;
            }

            for (var frame = scope; frame is not null && !ReferenceEquals(frame, _preludeScope); frame = frame.Parent)
            {
                var level = frame.PropertyScope;
                if (!_directMetadata.TryGetValue(level, out var worklist))
                {
                    var hits = level.Properties;
                    for (var index = 0; index < hits.Count; index++)
                    {
                        var property = hits[index].Property;
                        ObserveMetadataEntry();
                        if (!IsSyntheticProperty(property) && !MembersRegistered(property.Value))
                            (worklist ??= new MetadataWorklist()).Entries.Add(new PendingMetadata(index, property));
                    }

                    // Nothing parks from an empty worklist, so one empty instance serves every such level.
                    _directMetadata.Add(level, worklist ??= _emptyWorklist);
                }

                if (worklist.Entries.Count == 0)
                    continue;

                var entries = worklist.InOrder();
                var kept = 0;
                for (var i = 0; i < entries.Count; i++)
                {
                    var entry = entries[i];
                    var property = entry.Property;
                    ObserveMetadataEntry();
                    if (MembersRegistered(property.Value))
                        continue;

                    var decider = DirectVisibilityDecider(scope, property.Name, out var selected);
                    if (ReferenceEquals(selected, property))
                    {
                        _ = CreateMemberSymbols(property.Value);
                        if (!MembersRegistered(property.Value))
                            entries[kept++] = entry;
                    }
                    else if (decider is not null && decider.Depth > frame.Depth)
                    {
                        // A nearer frame decides the name; it decides it for every scope inside its region.
                        ParkMetadata(decider, worklist, entry);
                    }
                    else if (!ReferenceEquals(decider, frame))
                    {
                        entries[kept++] = entry;
                    }

                    // Otherwise the level itself selects another declaration of the name, or binds it as a
                    // parameter, for every scope over it: this entry's members are never registered from here.
                }

                entries.RemoveRange(kept, entries.Count - kept);
            }

            for (var level = scope.PropertyScope; level is not null; level = level.Parent)
            {
                var providers = level.GetResolvedOpenProviders();
                if (providers.Count == 0)
                    continue;

                // Opened entries are kept per opening level: an entry's answer depends on the chain, and
                // only scopes whose chain holds this level examine its worklists. A target with nothing
                // unfinished needs none (its candidates never grow).
                _frameByLevel.TryGetValue(level, out var opener);
                _openMetadata.TryGetValue(level, out var opened);
                List<Algorithm>? memberSurfaces = null;
                foreach (var provider in providers)
                {
                    FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelMetadata, _cancellationToken);
                    var target = provider.Target;
                    if (opened is null || !opened.TryGetValue(target, out var worklist))
                    {
                        var candidates = OpenMetadataCandidates(target);
                        if (candidates.Count == 0)
                            continue;
                        worklist = new MetadataWorklist();
                        worklist.Entries.AddRange(candidates);
                        if (opened is null)
                            _openMetadata.Add(level, opened = new(ReferenceEqualityComparer.Instance));
                        opened.Add(target, worklist);
                    }

                    if (worklist.Entries.Count == 0)
                        continue;

                    var entries = worklist.InOrder();
                    var kept = 0;
                    for (var i = 0; i < entries.Count; i++)
                    {
                        var entry = entries[i];
                        var property = entry.Property;
                        ObserveMetadataEntry();
                        if (OpenMetadataFinished(property))
                            continue;

                        if (DirectVisibilityDecider(scope, property.Name, out _) is { } decider)
                        {
                            // A direct declaration beats every open. One at or outside the opening level decides
                            // the name for every scope over the level; a nearer one, for every scope inside its region.
                            if (opener is null)
                                entries[kept++] = entry;
                            else if (decider.Depth > opener.Depth)
                                ParkMetadata(decider, worklist, entry);
                            continue;
                        }

                        var selection = ElaboratedScopeLookup.SelectFirstOpenLevel(scope.PropertyScope, property.Name);
                        // The eager pass registered the first provider even when a later
                        // provider made the name ambiguous; only a unique name got members.
                        if (selection.Count > 0 && ReferenceEquals(selection[0].Hit.Property, property))
                        {
                            _ = CreateLookupPropertySymbol(target, property);
                            if (selection.Count == 1)
                                (memberSurfaces ??= []).Add(property.Value);
                        }

                        if (opener is null || selection.Level is not { } answering)
                        {
                            entries[kept++] = entry;
                        }
                        else if (!ReferenceEquals(answering, level))
                        {
                            // A nearer open level answers the name (its providers are fixed) for every scope
                            // inside its region; whatever it answers is registered through its own worklists.
                            if (_frameByLevel.TryGetValue(answering, out var nearer) && nearer.Depth > opener.Depth)
                                ParkMetadata(nearer, worklist, entry);
                            else
                                entries[kept++] = entry;
                        }

                        // Otherwise this level answers the name, the same way for every scope over it: the entry was
                        // registered just now (a unique member gets its members below), or it never is from here.
                    }

                    entries.RemoveRange(kept, entries.Count - kept);
                }

                // The eager open pass registered all first-provider symbols before
                // constructing the unique symbols' member surfaces, in that order.
                if (memberSurfaces is not null)
                    foreach (var algorithm in memberSurfaces)
                        _ = CreateMemberSymbols(algorithm);
            }
        }

        /// <summary>
        /// The open-metadata candidates of one target, scanned once per build: its first public member of each
        /// name (the member an open of the target provides) that is not finished yet. A later call drops the
        /// candidates finished since — registration only grows — so the levels opening one target share one
        /// scan of it, and each opening level copies only what is still unfinished.
        /// </summary>
        private List<PendingMetadata> OpenMetadataCandidates(Algorithm target)
        {
            if (!_openMetadataCandidates.TryGetValue(target, out var candidates))
            {
                candidates = [];
                var seen = new HashSet<string>(StringComparer.Ordinal);
                var properties = target.Properties;
                for (var index = 0; index < properties.Count; index++)
                {
                    var property = properties[index];
                    ObserveMetadataEntry();
                    if (property.IsPublic && seen.Add(property.Name) && !OpenMetadataFinished(property))
                        candidates.Add(new PendingMetadata(index, property));
                }

                _openMetadataCandidates.Add(target, candidates);
                return candidates;
            }

            var kept = 0;
            for (var i = 0; i < candidates.Count; i++)
            {
                ObserveMetadataEntry();
                if (!OpenMetadataFinished(candidates[i].Property))
                    candidates[kept++] = candidates[i];
            }

            candidates.RemoveRange(kept, candidates.Count - kept);
            return candidates;
        }

        private bool OpenMetadataFinished(Property property)
            => _propertySymbolCache.ContainsKey(property) && MembersRegistered(property.Value);

        private void ParkMetadata(ScopeFrame shadowing, MetadataWorklist worklist, PendingMetadata entry)
        {
            if (!_parkedMetadata.TryGetValue(shadowing, out var parked))
                _parkedMetadata.Add(shadowing, parked = []);
            parked.Add(new ParkedMetadata(worklist, entry));
            _observations?.RecordScopeVisibilityMetadataPark();
        }

        /// <summary>
        /// The end of <paramref name="frame"/>'s region. No scope closes over the frame's level again (a frame is
        /// a parent only inside its own region), so the level's worklists are dropped; every entry parked on the
        /// frame returns to its worklist, whose level encloses the frame and is still open.
        /// </summary>
        private void ReleaseFrameMetadata(ScopeFrame frame)
        {
            if (ReferenceEquals(frame, _preludeScope))
                return;

            if (_parkedMetadata.Remove(frame, out var parked))
            {
                foreach (var (worklist, entry) in parked)
                {
                    FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelMetadata, _cancellationToken);
                    worklist.Return(entry);
                }
            }

            _directMetadata.Remove(frame.PropertyScope);
            _openMetadata.Remove(frame.PropertyScope);
        }

        // THE RESCANNING REFERENCE (the registration before parking, kept verbatim as the differential
        // oracle of RegisterVisibleMetadata; production never runs it — only builds with
        // VisibilityConstructionOptions.RescanReference do): every scope close rescans every unfinished
        // entry, the direct ones per level and the opened ones per target.
        private readonly Dictionary<ElaboratedPropertyScope, List<PropertyLookupHit>> _rescanDirectMetadata = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Algorithm, List<Property>> _rescanOpenMetadata = new(ReferenceEqualityComparer.Instance);

        private static bool DirectVisibilityDecision(ScopeFrame scope, string name, out Property? selected)
            => DirectVisibilityDecider(scope, name, out selected) is not null;

        private void RegisterVisibleMetadataByRescan(ScopeFrame scope)
        {
            for (var frame = scope; frame is not null && !ReferenceEquals(frame, _preludeScope); frame = frame.Parent)
            {
                var level = frame.PropertyScope;
                if (!_rescanDirectMetadata.TryGetValue(level, out var pending))
                {
                    pending = [];
                    foreach (var hit in level.Properties)
                    {
                        _observations?.RecordScopeVisibilityMetadataEntry();
                        if (!IsSyntheticProperty(hit.Property) && !MembersRegistered(hit.Property.Value))
                            pending.Add(hit);
                    }
                    _rescanDirectMetadata.Add(level, pending);
                }
                var kept = 0;
                for (var i = 0; i < pending.Count; i++)
                {
                    var hit = pending[i];
                    _observations?.RecordScopeVisibilityMetadataEntry();
                    if (!MembersRegistered(hit.Property.Value)
                        && DirectVisibilityDecision(scope, hit.Property.Name, out var selected)
                        && ReferenceEquals(selected, hit.Property))
                        _ = CreateMemberSymbols(hit.Property.Value);
                    if (!MembersRegistered(hit.Property.Value))
                        pending[kept++] = hit;
                }
                pending.RemoveRange(kept, pending.Count - kept);
            }

            for (var level = scope.PropertyScope; level is not null; level = level.Parent)
            {
                List<Algorithm>? memberSurfaces = null;
                foreach (var provider in level.GetResolvedOpenProviders())
                {
                    var target = provider.Target;
                    if (!_rescanOpenMetadata.TryGetValue(target, out var pending))
                    {
                        pending = [];
                        var seen = new HashSet<string>(StringComparer.Ordinal);
                        foreach (var property in target.Properties)
                        {
                            _observations?.RecordScopeVisibilityMetadataEntry();
                            if (property.IsPublic && seen.Add(property.Name)
                                && (!_propertySymbolCache.ContainsKey(property) || !MembersRegistered(property.Value)))
                                pending.Add(property);
                        }
                        _rescanOpenMetadata.Add(target, pending);
                    }
                    var kept = 0;
                    for (var i = 0; i < pending.Count; i++)
                    {
                        var property = pending[i];
                        _observations?.RecordScopeVisibilityMetadataEntry();
                        if (!DirectVisibilityDecision(scope, property.Name, out _))
                        {
                            var hits = ElaboratedScopeLookup.LookupOpenPropertyMatches(scope.PropertyScope, property.Name);
                            // The eager pass registered the first provider even when a later
                            // provider made the name ambiguous; only a unique name got members.
                            if (hits.Count > 0 && ReferenceEquals(hits[0].Property, property))
                            {
                                _ = CreateLookupPropertySymbol(target, property);
                                if (hits.Count == 1)
                                    (memberSurfaces ??= []).Add(property.Value);
                            }
                        }
                        if (!_propertySymbolCache.ContainsKey(property) || !MembersRegistered(property.Value))
                            pending[kept++] = property;
                    }
                    pending.RemoveRange(kept, pending.Count - kept);
                }
                // The eager open pass registered all first-provider symbols before
                // constructing the unique symbols' member surfaces, in that order.
                if (memberSurfaces is not null)
                    foreach (var algorithm in memberSurfaces)
                        _ = CreateMemberSymbols(algorithm);
            }
        }
        //
        // A scope's visible set is a VIEW over an immutable, canonical, name-ordered tree
        // (ScopeVisibilityStorage.cs). Each frame's tree is its parent frame's tree plus the
        // frame's own layers, applied in the order that reproduces the eager enumeration
        // exactly (ComputeEagerReferenceSymbols, retained as the differential oracle):
        //
        //   1. the level's OPEN decisions — for every public member name no DIRECT entry of the
        //      parent chain and no prelude name decides: its one provider's member, or removal
        //      when two providers supply it (ambiguity suppresses the name and masks outer opens);
        //   2. the level's PARAMETERS, which decide their names before its properties;
        //   3. the level's own non-synthetic PROPERTIES, first occurrence per name.
        //
        // An inner level's direct names override everything outer; its open decisions override
        // outer open decisions but never a direct name — so every entry records whether it is
        // direct, exactly the distinction the eager `decided` set drew. A deferred module open
        // reclassifies open-provided property entries from its level outward WITHOUT rewriting
        // them: an entry records the deferred-owning levels outside its deciding level, and the
        // reading scope compares its own count (ScopeSymbolView.Resolve), shielded by synthetic
        // property names of the chain as TryLookupDirectLexicalProperty would be.
        //
        // Every tree is derived after the walk, when every document property symbol already
        // exists, so deriving visibility registers nothing (order-independent). A layer shared
        // by several frames — the same open providers or the same FE-3 template table over the
        // same parent tree — is applied once per (parent tree, layer), and a nested owner re-applying
        // an FE-3 template table its container already applied (and nothing since overrode) costs
        // nothing. Storage is proportional to distinct entries plus the changed paths of each
        // derivation, never to scopes × names.

        private readonly record struct PendingScope(SourceSpan? Span, int NestingDepth, ScopeFrame Frame);

        /// <summary>A shared FE-3 template table applied under one deferred context.</summary>
        private readonly record struct AppliedTable(IReadOnlyDictionary<string, SymbolDefinition> Table, bool Deferred);

        /// <summary>
        /// A frame's derived visibility: its tree, its deferred-owning level count, its chain's synthetic
        /// property names, and the shared template tables whose every entry the tree still holds
        /// exactly (so re-applying one is a no-op: opens never touch direct entries, and a direct
        /// layer that overrides one of a table's names drops the table).
        /// </summary>
        private sealed record FrameVisibility(
            VisibilityNode? Root,
            int DeferredLevels,
            ImmutableHashSet<string> SyntheticNames,
            AppliedTable[] AppliedTables)
        {
            public static FrameVisibility Empty { get; } = new(null, 0, ImmutableHashSet.Create<string>(StringComparer.Ordinal), []);
        }

        /// <summary>An open layer's identity: the parent tree, the level's resolved provider targets in order, and its deferred context.</summary>
        private readonly struct OpenLayerKey(VisibilityNode? root, IReadOnlyList<ResolvedOpenProvider> providers, int outerDeferredLevels)
            : IEquatable<OpenLayerKey>
        {
            private readonly VisibilityNode? _root = root;
            private readonly IReadOnlyList<ResolvedOpenProvider> _providers = providers;
            private readonly int _outerDeferredLevels = outerDeferredLevels;

            public bool Equals(OpenLayerKey other)
            {
                if (!ReferenceEquals(_root, other._root)
                    || _outerDeferredLevels != other._outerDeferredLevels
                    || _providers.Count != other._providers.Count)
                    return false;

                for (var i = 0; i < _providers.Count; i++)
                {
                    if (!ReferenceEquals(_providers[i].Target, other._providers[i].Target))
                        return false;
                }

                return true;
            }

            public override bool Equals(object? obj) => obj is OpenLayerKey other && Equals(other);

            public override int GetHashCode()
            {
                var hash = new HashCode();
                hash.Add(_root is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_root));
                hash.Add(_outerDeferredLevels);
                foreach (var provider in _providers)
                    hash.Add(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(provider.Target));
                return hash.ToHashCode();
            }
        }

        private readonly List<PendingScope> _pendingScopes = [];
        private readonly Dictionary<ScopeFrame, FrameVisibility> _frameVisibility = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<OpenLayerKey, VisibilityNode?> _openLayerMemo = new();
        private readonly Dictionary<(VisibilityNode? Root, object Table, bool Deferred), (VisibilityNode? Result, List<VisibilityDelta> Changes)> _parameterLayerMemo = new();
        private readonly Dictionary<(VisibilityNode? Root, int DeferredLevels, ImmutableHashSet<string>? SyntheticNames), ScopeSymbolView> _views = new();
        private readonly Dictionary<SymbolDefinition, VisibleSymbol> _propertyVisibleSymbols = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<SymbolDefinition, VisibleSymbol> _parameterVisibleSymbols = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<SymbolDefinition, VisibleSymbol> _deferredParameterVisibleSymbols = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<string, VisibleSymbol> _deferredTwins = new(StringComparer.Ordinal);
        private HashSet<string>? _preludeNames;
        private bool _documentOwnsDeferredModuleOpen;

        /// <summary>
        /// Derives every pending scope's visibility and emits its <see cref="ScopeVisibility"/>, in
        /// emission order. <paramref name="eagerReference"/> (tests only) receives each emitted
        /// scope's eager reference enumeration beside it.
        /// </summary>
        private void EmitScopeVisibilities(Dictionary<ScopeVisibility, IReadOnlyList<VisibleSymbol>>? eagerReference)
        {
            foreach (var pending in _pendingScopes)
            {
                FrontEndTraversalObservations.ObserveCancellation(_observations, FrontEndCancellationCheckpoint.SemanticModelScope, _cancellationToken);
                var visibility = VisibilityOf(pending.Frame);
                var scope = new ScopeVisibility(pending.Span, ViewOf(visibility), pending.NestingDepth);
                _scopeVisibilities.Add(scope);
                eagerReference?.Add(scope, ComputeEagerReferenceSymbols(pending.Frame));
            }
        }

        private ScopeSymbolView ViewOf(FrameVisibility visibility)
        {
            // The deferred reading context matters only when some level of the chain owns a
            // deferred open; otherwise one view per distinct tree serves every scope over it.
            var key = visibility.DeferredLevels == 0
                ? (visibility.Root, 0, (ImmutableHashSet<string>?)null)
                : (visibility.Root, visibility.DeferredLevels, visibility.SyntheticNames);
            if (!_views.TryGetValue(key, out var view))
            {
                view = new ScopeSymbolView(key.Item1, key.Item2, key.Item3);
                _views.Add(key, view);
                _observations?.RecordScopeVisibilityView();
            }

            return view;
        }

        /// <summary>The visibility of <paramref name="frame"/>, deriving each not-yet-derived ancestor first (iteratively, outermost first).</summary>
        private FrameVisibility VisibilityOf(ScopeFrame frame)
        {
            if (_frameVisibility.TryGetValue(frame, out var known))
                return known;

            var chain = new Stack<ScopeFrame>();
            for (var current = frame; current is not null && !_frameVisibility.ContainsKey(current); current = current.Parent)
                chain.Push(current);

            while (chain.TryPop(out var next))
            {
                var parent = next.Parent is { } parentFrame ? _frameVisibility[parentFrame] : FrameVisibility.Empty;
                _frameVisibility.Add(next, DeriveFrameVisibility(next, parent));
            }

            return _frameVisibility[frame];
        }

        private FrameVisibility DeriveFrameVisibility(ScopeFrame frame, FrameVisibility parent)
        {
            _observations?.RecordScopeVisibilityStateDerived();
            var root = ApplyOpenLayer(frame.PropertyScope, parent.Root, parent.DeferredLevels);
            var applied = parent.AppliedTables;
            root = ApplyParameterLayer(frame.Parameters, root, frame.HasDeferredModuleOpen, ref applied);

            // The prelude level's properties are never offered (the catalog is merged at query
            // time); they only keep opens from providing their names (PreludeNames).
            var syntheticNames = parent.SyntheticNames;
            if (!ReferenceEquals(frame, _preludeScope))
                root = ApplyPropertyLayer(frame, root, ref syntheticNames, ref applied);

            return root == parent.Root
                && frame.DeferredModuleLevels == parent.DeferredLevels
                && syntheticNames == parent.SyntheticNames
                && applied == parent.AppliedTables
                    ? parent
                    : new FrameVisibility(root, frame.DeferredModuleLevels, syntheticNames, applied);
        }

        /// <summary>
        /// Drops every tracked template table one of whose names a direct layer just set to a
        /// different symbol (the table's entries are then no longer all present).
        /// </summary>
        private AppliedTable[] InvalidateAppliedTables(AppliedTable[] applied, List<VisibilityDelta> directChanges)
        {
            if (applied.Length == 0 || directChanges.Count == 0)
                return applied;

            List<AppliedTable>? kept = null;
            for (var index = 0; index < applied.Length; index++)
            {
                var tracked = applied[index];
                var intact = true;
                foreach (var change in directChanges)
                {
                    if (change.Name is { } name
                        && tracked.Table.TryGetValue(name, out var symbol)
                        && !ReferenceEquals(ParameterVisibleSymbol(name, symbol, tracked.Deferred), change.Entry.Symbol))
                    {
                        intact = false;
                        break;
                    }
                }

                if (!intact && kept is null)
                {
                    kept = new List<AppliedTable>(applied.Length);
                    for (var previous = 0; previous < index; previous++)
                        kept.Add(applied[previous]);
                }
                else if (intact)
                {
                    kept?.Add(tracked);
                }
            }

            return kept is null ? applied : kept.ToArray();
        }

        /// <summary>Every name the prelude level declares: a direct prelude name is never open-provided (direct-anywhere beats open-anywhere).</summary>
        private HashSet<string> PreludeNames
        {
            get
            {
                if (_preludeNames is null)
                {
                    _preludeNames = new HashSet<string>(StringComparer.Ordinal);
                    foreach (var hit in _preludeScope.PropertyScope.Properties)
                        _preludeNames.Add(hit.Property.Name);
                }

                return _preludeNames;
            }
        }

        /// <summary>
        /// One level's open decisions (see <see cref="ComputeEagerReferenceSymbols"/>'s open pass):
        /// written named targets dedup first-occurrence-wins, only public members are provided, a
        /// name any direct entry of the parent chain or the prelude decides is never provided, one
        /// provider's name becomes an open entry, and a name two providers supply is removed.
        /// </summary>
        private VisibilityNode? ApplyOpenLayer(ElaboratedPropertyScope level, VisibilityNode? root, int outerDeferredLevels)
        {
            var facts = level.CompletedContext is { } context ? context.Facts.Facts(context.Key) : null;
            if (level.CompletedContext is { } known
                && known.Facts.Facts(known.Key)?.AmbiguousOpenNames is { Count: > 0 } ambiguous)
                root = _visibilityTrees.Apply(root, ambiguous.Where(name => !IsDirectlyDecided(root, name))
                    .Select(VisibilityDelta.Remove).ToList());
            if (level.CompletedContext is { } completed
                && completed.Facts.Facts(completed.Key)?.UnavailableOpenNames is { Count: > 0 } names)
            {
                var meta = VisibilityEntry.OpenMeta(outerDeferredLevels);
                var changes = new List<VisibilityDelta>();
                foreach (var name in names)
                    if (!IsDirectlyDecided(root, name))
                        changes.Add(VisibilityDelta.Set(_visibilityTrees.Entry(DeferredTwin(name), meta, null)));
                root = _visibilityTrees.Apply(root, changes);
            }
            var providers = level.GetResolvedOpenProviders();
            if (providers.Count == 0)
                return root;

            var key = new OpenLayerKey(root, providers, outerDeferredLevels);
            if (_openLayerMemo.TryGetValue(key, out var memo))
            {
                _observations?.RecordScopeVisibilityLayerMemoHit();
                return memo;
            }

            Dictionary<string, SymbolDefinition?>? levelProviders = null;
            foreach (var provider in providers)
            {
                var targetAlgorithm = provider.Target;
                var providedNames = new HashSet<string>(StringComparer.Ordinal);
                foreach (var property in targetAlgorithm.Properties)
                {
                    if (!property.IsPublic)
                        continue;

                    // Name presence in an unpublished frame does not supply a completed
                    // declaration. Its deferred/ambiguous entry above must survive even
                    // when a subset of the frame's providers is already available.
                    if (facts?.UnavailableOpenNames?.Contains(property.Name) == true
                        || facts?.AmbiguousOpenNames?.Contains(property.Name) == true
                        || IsDirectlyDecided(root, property.Name) || !providedNames.Add(property.Name))
                        continue;

                    levelProviders ??= new(StringComparer.Ordinal);
                    levelProviders[property.Name] = levelProviders.TryGetValue(property.Name, out _)
                        ? null // second distinct provider at this level: ambiguous
                        : CreateLookupPropertySymbol(targetAlgorithm, property);
                }
            }

            var result = root;
            if (levelProviders is not null)
            {
                var meta = VisibilityEntry.OpenMeta(outerDeferredLevels);
                var changes = new List<VisibilityDelta>(levelProviders.Count);
                foreach (var (name, symbol) in levelProviders)
                {
                    changes.Add(symbol is null
                        ? VisibilityDelta.Remove(name)
                        : VisibilityDelta.Set(OpenProvidedEntry(symbol, meta)));
                }

                result = _visibilityTrees.Apply(root, changes);
            }

            _openLayerMemo.Add(key, result);
            return result;
        }

        private bool IsDirectlyDecided(VisibilityNode? root, string name)
            => PreludeNames.Contains(name) || VisibilityTree.Find(root, name) is { IsOpenProvided: false };

        private VisibilityEntry OpenProvidedEntry(SymbolDefinition symbol, int meta)
        {
            var visible = PropertyVisibleSymbol(symbol);
            var twin = _documentOwnsDeferredModuleOpen && visible.Classification == IdentifierClassification.PropertyReference
                ? DeferredTwin(visible.Name)
                : null;
            return _visibilityTrees.Entry(visible, meta, twin);
        }

        /// <summary>The indeterminate symbol a deferred module open makes of an open-provided property name (one per name).</summary>
        private VisibleSymbol DeferredTwin(string name)
        {
            if (!_deferredTwins.TryGetValue(name, out var twin))
            {
                twin = new VisibleSymbol(name, IdentifierClassification.DeferredModuleReference, Declaration: null, Property: null);
                _deferredTwins.Add(name, twin);
            }

            return twin;
        }

        /// <summary>
        /// One level's parameter decisions. A composed FE-3 signature applies its shared tail table
        /// and its owner-local head as two layers (disjoint names). A shared template table is applied
        /// once per parent tree, and not at all when the tree already holds all of its entries (a
        /// nested owner lifting the same callee as its container).
        /// </summary>
        private VisibilityNode? ApplyParameterLayer(
            IReadOnlyDictionary<string, SymbolDefinition> table,
            VisibilityNode? root,
            bool deferred,
            ref AppliedTable[] applied)
        {
            if (table.Count == 0)
                return root;

            if (table is OverlayParameterTable overlay)
            {
                root = ApplyParameterLayer(overlay.Tail, root, deferred, ref applied);
                return ApplyParameterLayer(overlay.Head, root, deferred, ref applied);
            }

            var shared = _sharedParameterTables.Contains(table);
            if (shared && Array.IndexOf(applied, new AppliedTable(table, deferred)) >= 0)
            {
                _observations?.RecordScopeVisibilityLayerMemoHit();
                return root;
            }

            var key = (root, (object)table, deferred);
            if (!shared || !_parameterLayerMemo.TryGetValue(key, out var layer))
            {
                var changes = new List<VisibilityDelta>(table.Count);
                foreach (var (name, symbol) in table)
                {
                    changes.Add(VisibilityDelta.Set(_visibilityTrees.Entry(
                        ParameterVisibleSymbol(name, symbol, deferred),
                        VisibilityEntry.DirectMeta,
                        deferredTwin: null)));
                }

                layer = (_visibilityTrees.Apply(root, changes), changes);
                if (shared)
                    _parameterLayerMemo.Add(key, layer);
            }
            else
            {
                _observations?.RecordScopeVisibilityLayerMemoHit();
            }

            applied = InvalidateAppliedTables(applied, layer.Changes);
            if (shared)
                applied = [.. applied, new AppliedTable(table, deferred)];
            return layer.Result;
        }

        /// <summary>
        /// One level's own properties: first occurrence per name, a same-level parameter wins, and a
        /// synthetic property (deconstruction's hoisted source) decides nothing — its name only
        /// shields open-provided names from deferred reclassification, as a direct lexical hit does.
        /// </summary>
        private VisibilityNode? ApplyPropertyLayer(
            ScopeFrame frame,
            VisibilityNode? root,
            ref ImmutableHashSet<string> syntheticNames,
            ref AppliedTable[] applied)
        {
            var hits = frame.PropertyScope.Properties;
            if (hits.Count == 0)
                return root;

            List<VisibilityDelta>? changes = null;
            HashSet<string>? seen = null;
            foreach (var hit in hits)
            {
                var property = hit.Property;
                var name = property.Name;
                if (IsSyntheticProperty(property))
                {
                    if (name is not null)
                        syntheticNames = syntheticNames.Add(name);
                    continue;
                }

                if (name is not null && frame.Parameters.ContainsKey(name))
                    continue;

                seen ??= new HashSet<string>(StringComparer.Ordinal);
                if (!seen.Add(name!))
                    continue;

                var symbol = CreateLookupPropertySymbol(hit.Owner, property);
                (changes ??= new List<VisibilityDelta>(hits.Count)).Add(VisibilityDelta.Set(_visibilityTrees.Entry(
                    PropertyVisibleSymbol(symbol),
                    VisibilityEntry.DirectMeta,
                    deferredTwin: null)));
            }

            if (changes is null)
                return root;

            root = _visibilityTrees.Apply(root, changes);
            applied = InvalidateAppliedTables(applied, changes);
            return root;
        }

        /// <summary>The one visible symbol of a property symbol (direct or open-provided), shared by every scope that offers it.</summary>
        private VisibleSymbol PropertyVisibleSymbol(SymbolDefinition symbol)
        {
            if (!_propertyVisibleSymbols.TryGetValue(symbol, out var visible))
            {
                visible = CreateVisibleSymbol(symbol.Name, symbol);
                _propertyVisibleSymbols.Add(symbol, visible);
            }

            return visible;
        }

        /// <summary>
        /// The one visible symbol of a parameter symbol under its declaring level's deferred context
        /// (an implicit parameter under a deferred module open is indeterminate), shared by every
        /// scope that sees it — including every owner frame over one FE-3 template table.
        /// </summary>
        private VisibleSymbol ParameterVisibleSymbol(string name, SymbolDefinition symbol, bool deferred)
        {
            var classification = symbol.Kind == SymbolKind.ImplicitParameter && deferred
                ? IdentifierClassification.DeferredModuleReference
                : ClassifyParameterSymbol(symbol);
            var cache = classification == IdentifierClassification.DeferredModuleReference
                ? _deferredParameterVisibleSymbols
                : _parameterVisibleSymbols;
            if (!cache.TryGetValue(symbol, out var visible) || visible.Name != name)
            {
                visible = new VisibleSymbol(name, classification, symbol.Declaration, Property: null);
                cache[symbol] = visible;
            }

            return visible;
        }

        /// <summary>
        /// THE EAGER REFERENCE ENUMERATION (the pre-FE-4b algorithm, kept verbatim as the
        /// differential oracle of the persistent representation; production never calls it —
        /// only the internal <c>BuildWithEagerVisibilityReference</c> entry points do). Computes the resolved
        /// visible-name set for one scope by walking its whole chain: the ownership-first
        /// direct chain (each level's parameters and own properties, an inner level
        /// deciding a name before any outer level), then open-provided public
        /// members (exposure takes no part in selection) level by level with the
        /// evaluator's first-occurrence open dedup and same-level ambiguity
        /// suppression — mirroring
        /// <see cref="ElaboratedScopeLookup.LookupLexicalPropertyMatches"/> so every
        /// emitted symbol agrees with what identifier resolution selects for that
        /// name in this scope. Prelude names participate in shadowing but are
        /// emitted once through <see cref="PreludeCatalog.Symbols"/>, not per scope.
        ///
        /// <para>The per-level loop below IS the ENUMERATION form of the shared owner
        /// walk (<see cref="ElaboratedScopeLookup.SelectOwnedDeclaration"/>, the
        /// per-name form the front end's parameter and receiver classification use):
        /// same aligned level chain — <see cref="ScopeFrame.PropertyScope"/> is the
        /// level of the frame's own algorithm — parameters asked before that level's
        /// own properties, and the first deciding level winning. Keep the two in step —
        /// and keep the persistent layers above in step with this — it must never become
        /// a third precedence rule. Frames whose parameter
        /// tables carry names no level of the chain would answer for cannot arise:
        /// each frame's table holds exactly that algorithm's own parameters.</para>
        /// </summary>
        private List<VisibleSymbol> ComputeEagerReferenceSymbols(ScopeFrame scope)
        {
            // Properties matching same-owner or enclosing parameters are front-end declaration errors.
            // Keep parameter-first recovery lookup deterministic; the conflicting property's
            // declaration still has its own PropertyInfo and source site for editor repair.
            var decided = new HashSet<string>(StringComparer.Ordinal);
            var symbols = new List<VisibleSymbol>();

            for (var frame = scope; frame is not null; frame = frame.Parent)
            {
                var isPrelude = ReferenceEquals(frame, _preludeScope);

                foreach (var (name, symbol) in frame.Parameters)
                {
                    if (!decided.Add(name))
                        continue;

                    symbols.Add(new VisibleSymbol(
                        name,
                        ClassifyParameterReference(scope, name, out _),
                        symbol.Declaration,
                        Property: null));
                }

                // Own properties come from the same per-level hit list lexical
                // lookup scans, first occurrence winning like the lookup does.
                foreach (var hit in frame.PropertyScope.Properties)
                {
                    var name = hit.Property.Name;
                    if (isPrelude)
                    {
                        // Prelude names still decide shadowing: a direct prelude
                        // name keeps opens from providing it (direct-anywhere
                        // beats open-anywhere), and the catalog emits it instead.
                        decided.Add(name);
                        continue;
                    }

                    var symbol = CreateLookupPropertySymbol(hit.Owner, hit.Property);

                    // A synthetic property (deconstruction's hoisted shared RHS) is never a
                    // visible name. The test is structural: a real property declared in an
                    // imported module has no declaration span either (its view is
                    // locationless) and stays visible, with a locationless target.
                    if (IsSyntheticProperty(hit.Property))
                        continue;

                    if (!decided.Add(name))
                        continue;

                    symbols.Add(CreateVisibleSymbol(name, symbol));
                }
            }

            for (var propertyScope = scope.PropertyScope; propertyScope is not null; propertyScope = propertyScope.Parent)
                CollectOpenProvidedSymbols(propertyScope, decided, symbols);

            if (scope.HasDeferredModuleOpen)
            {
                for (var index = 0; index < symbols.Count; index++)
                {
                    var symbol = symbols[index];
                    if (symbol.Classification == IdentifierClassification.PropertyReference
                        && IsDeferredLexicalReference(scope, symbol.Name))
                        symbols[index] = new VisibleSymbol(
                            symbol.Name, IdentifierClassification.DeferredModuleReference, Declaration: null, Property: null);
                }
            }

            symbols.Sort(static (left, right) => string.CompareOrdinal(left.Name, right.Name));
            return symbols;
        }

        /// <summary>
        /// Adds one scope level's open-provided names, mirroring
        /// <see cref="ElaboratedScopeLookup.LookupOpenPropertyMatches"/>: written
        /// named targets dedup first-occurrence-wins by open spelling, inline
        /// blocks never dedup, only public members are provided, and a
        /// name supplied by two distinct providers at the same level is ambiguous —
        /// it resolves to nothing there, so it is suppressed rather than offered.
        /// </summary>
        private void CollectOpenProvidedSymbols(
            ElaboratedPropertyScope propertyScope,
            HashSet<string> decided,
            List<VisibleSymbol> symbols)
        {
            if (propertyScope.CompletedContext is { } known
                && known.Facts.Facts(known.Key)?.AmbiguousOpenNames is { } ambiguous)
                decided.UnionWith(ambiguous);
            if (propertyScope.CompletedContext is { } completed
                && completed.Facts.Facts(completed.Key)?.UnavailableOpenNames is { } names)
                foreach (var name in names)
                    if (decided.Add(name)) symbols.Add(DeferredTwin(name));
            // The level's resolved providers come from the scope's own cache
            // (declaration order, first-occurrence open dedup, unresolved
            // targets omitted) — the same providers per-name lookup consults.
            // Provided-member enumeration stays over each target's ORDERED
            // property list; the provider's member index is lookup-only.
            var providers = propertyScope.GetResolvedOpenProviders();
            if (providers.Count == 0)
                return;

            Dictionary<string, SymbolDefinition?>? levelProviders = null;

            foreach (var provider in providers)
            {
                var targetAlgorithm = provider.Target;
                var providedNames = new HashSet<string>(StringComparer.Ordinal);
                foreach (var property in targetAlgorithm.Properties)
                {
                    if (!property.IsPublic)
                        continue;

                    // One provider supplies each of its names once (a duplicate
                    // within one provider is the first-declaration lookup rule),
                    // and a name already decided directly is never open-provided.
                    if (decided.Contains(property.Name) || !providedNames.Add(property.Name))
                        continue;

                    levelProviders ??= new(StringComparer.Ordinal);
                    levelProviders[property.Name] = levelProviders.TryGetValue(property.Name, out _)
                        ? null // second distinct provider at this level: ambiguous
                        : CreateLookupPropertySymbol(targetAlgorithm, property);
                }
            }

            if (levelProviders is null)
                return;

            foreach (var (name, symbol) in levelProviders)
            {
                decided.Add(name);
                if (symbol is not null)
                    symbols.Add(CreateVisibleSymbol(name, symbol));
            }
        }

        private VisibleSymbol CreateVisibleSymbol(string name, SymbolDefinition symbol)
            => VisibleSymbol.FromModelMembers(
                name,
                ClassifyReferenceSymbol(symbol),
                symbol.Declaration,
                symbol.PropertyInfo,
                CreateMemberSymbols(symbol.AlgorithmValue));

        /// <summary>
        /// One-level structural dot-member surface of an algorithm-valued symbol,
        /// selected exactly like <see cref="ResolveDotMember"/>: every DECLARED
        /// member (selection never depends on exposure, K1-08 — a local-only member
        /// is listed and refused only at an inaccessible access), public-vs-private
        /// deliberately ignored because structural dot access reaches private members. Conditional-valued
        /// members stay listed (a clause family is an ordinary dot target);
        /// properties declared inside clause bodies are not dot-reachable and are
        /// never listed. Member symbols carry no members of their own.
        /// </summary>
        /// <summary>
        /// A parser-synthesized property that names no identifier a user can write — the
        /// hoisted right-hand side of an assignment deconstruction — decided by structure,
        /// never by the absence of declaration spans (an imported declaration has none).
        /// </summary>
        private static bool IsSyntheticProperty(Property property)
            => property.Value is Algorithm.User { IsAssignmentDeconstructionSource: true };

        /// <summary>
        /// The algorithm whose DECLARED members are a symbol's dot surface (M4★): a transparent reference's
        /// recorded structure (its target's members), a structural carrier's own declarations, a user
        /// algorithm's own; nothing for any other value or a structure with no members.
        /// </summary>
        private Algorithm? MemberSurface(Algorithm? algorithmValue)
            => algorithmValue is not null && _lookupFacts?.AgreedReceiver(algorithmValue) is { } structure
                && structure is Algorithm.User or Algorithm.Alias
                && structure.Properties.Count > 0
                ? structure
                : null;

        private IReadOnlyList<VisibleSymbol> CreateMemberSymbols(Algorithm? algorithmValue)
        {
            if (MemberSurface(algorithmValue) is not { } user)
                return [];

            if (_memberSymbolCache.TryGetValue(user, out var cached))
                return cached;

            List<VisibleSymbol>? members = null;
            var seen = new HashSet<string>(StringComparer.Ordinal);

            foreach (var property in user.Properties)
            {
                if (IsSyntheticProperty(property) || !seen.Add(property.Name))
                    continue;

                var symbol = CreateLookupPropertySymbol(user, property);

                members ??= [];
                members.Add(new VisibleSymbol(
                    property.Name,
                    ClassifyReferenceSymbol(symbol),
                    symbol.Declaration,
                    symbol.PropertyInfo));
            }

            if (members is null)
            {
                _memberSymbolCache[user] = [];
                return [];
            }

            members.Sort(static (left, right) => string.CompareOrdinal(left.Name, right.Name));
            var result = SafeReadOnlyCollection.Over(members.ToArray());
            _memberSymbolCache[user] = result;
            return result;
        }

        public static IReadOnlyList<VisibleSymbol> CreatePreludeCatalog()
            => CreatePreludeCatalog(PreludeAlgorithm, hostOperationNames: null, MathAlgorithm);

        private static IReadOnlyList<VisibleSymbol> CreatePreludeCatalog(
            Algorithm.User prelude,
            IReadOnlySet<string>? hostOperationNames,
            Algorithm? mathAlgorithm)
        {
            var symbols = new List<VisibleSymbol>(prelude.Properties.Count);
            foreach (var property in prelude.Properties)
            {
                var symbol = CreateBuiltinSymbol(
                    property.Name,
                    property.Value,
                    property.IsPublic,
                    PreludeDotCallSupport(property.Name, hostOperationNames));
                symbols.Add(new VisibleSymbol(
                    property.Name,
                    IdentifierClassification.Builtin,
                    Declaration: null,
                    symbol.PropertyInfo,
                    CreateMathMemberCatalog(property.Value, mathAlgorithm)));
            }

            symbols.Sort(static (left, right) => string.CompareOrdinal(left.Name, right.Name));
            return SafeReadOnlyCollection.Over(symbols.ToArray());
        }

        private static IReadOnlyList<VisibleSymbol> CreateMathMemberCatalog(Algorithm? algorithmValue, Algorithm? mathAlgorithm)
        {
            if (mathAlgorithm is null || !ReferenceEquals(algorithmValue, mathAlgorithm))
                return [];

            var members = new List<VisibleSymbol>(mathAlgorithm.Properties.Count);
            foreach (var property in mathAlgorithm.Properties)
            {
                var symbol = CreateBuiltinSymbol(property.Name, property.Value, property.IsPublic);
                members.Add(new VisibleSymbol(
                    property.Name,
                    IdentifierClassification.Builtin,
                    Declaration: null,
                    symbol.PropertyInfo));
            }

            members.Sort(static (left, right) => string.CompareOrdinal(left.Name, right.Name));
            return SafeReadOnlyCollection.Over(members.ToArray());
        }

        public static IReadOnlyList<VisibleSymbol> CreateDotIntrinsicCatalog()
            // The table's rows in its (name) order, each entry sharing its row's PropertyInfo with
            // resolution.
            => SafeReadOnlyCollection.Over<VisibleSymbol>([.. ImmutableArray.CreateRange(DotIntrinsics, static intrinsic => new VisibleSymbol(
                intrinsic.Name,
                IdentifierClassification.Builtin,
                Declaration: null,
                intrinsic))]);

        /// <summary>
        /// The miss-route classifier: the <see cref="DotIntrinsics"/> row an edge's MISS ROUTE selects,
        /// or <see langword="null"/> when that route is the extension call. It reads the spelling
        /// only; the caller decides that the miss route applies (after a known receiver's own
        /// members, which win over an intrinsic of the same name, DOT-01).
        /// </summary>
        private static PropertyInfo? DotMissIntrinsic(Expr.DotCall dotCall)
        {
            foreach (var intrinsic in DotIntrinsics)
            {
                if (string.Equals(intrinsic.Name, dotCall.Name, StringComparison.Ordinal))
                    return intrinsic;
            }

            return null;
        }

        private static PropertyInfo CreateDotIntrinsicPropertyInfo(string name, string signature)
            => new(
                name,
                Declaration: null,
                PropertyShape.Builtin,
                IsPublic: true,
                PropertyExposure.Exported,
                Parameters: [],
                ConditionalBranches: [])
            {
                PreferredCallStyle = PropertyCallStyle.Dot,
                Signatures = [new PropertySignatureInfo(PropertyCallStyle.Dot, signature, [])],
                SupportsLexicalDotCall = false,
            };

        private static ScopeFrame CreatePreludeScope()
        {
            // This prelude property scope is the one PROCESS-LIFETIME shared
            // scope level (every build's chain roots at it, possibly from
            // concurrent builds). Prewarming its lookup caches here keeps the
            // shared instance immutable after static initialization; all other
            // scope chains are per-build and stay lazily cached. Prelude symbols
            // are built per build on demand (CreateLookupPropertySymbol), never
            // stored on the frame.
            var propertyScope = ElaboratedScopeLookup.CreateScope(PreludeAlgorithm);
            propertyScope.PrewarmSharedLookupCaches();

            return new ScopeFrame(
                parent: null,
                parameters: new Dictionary<string, SymbolDefinition>(StringComparer.Ordinal),
                propertyScope);
        }
    }

    private enum SymbolKind
    {
        Property,
        ExplicitParameter,
        ImplicitParameter,
        ConditionalBinder,
        Builtin,
    }

    private sealed record SymbolDefinition(
        string Name,
        SymbolKind Kind,
        Algorithm? AlgorithmValue,
        DeclarationOccurrence? Declaration,
        bool IsPublic,
        PropertyInfo? PropertyInfo,
        PropertyInfo? DotPropertyInfo = null);

    /// <summary>
    /// One lexical level of the builder's walk: the parameter symbols this level
    /// binds (explicit, implicit, conditional binders) and the authoritative
    /// property scope level. Property names are deliberately NOT tabulated
    /// here — every property question goes through
    /// <see cref="ElaboratedScopeLookup"/> over <see cref="PropertyScope"/>.
    /// </summary>
    private sealed class ScopeFrame
    {
        public ScopeFrame(
            ScopeFrame? parent,
            IReadOnlyDictionary<string, SymbolDefinition> parameters,
            ElaboratedPropertyScope propertyScope,
            bool ownsDeferredModuleOpen = false)
        {
            Parent = parent;
            Parameters = parameters;
            PropertyScope = propertyScope;
            OwnsDeferredModuleOpen = ownsDeferredModuleOpen;
            DeferredModuleLevels = (parent?.DeferredModuleLevels ?? 0) + (ownsDeferredModuleOpen ? 1 : 0);
            HasDeferredModuleOpen = DeferredModuleLevels > 0;
            Depth = parent is null ? 0 : parent.Depth + 1;
        }

        public ScopeFrame? Parent { get; }

        /// <summary>
        /// The number of frames above this one (the prelude frame is 0): of two frames on one frame chain,
        /// the deeper one is the nearer to the chain's start.
        /// </summary>
        public int Depth { get; }

        /// <summary>This level's own open list holds a DEFERRED module open.</summary>
        public bool OwnsDeferredModuleOpen { get; }

        /// <summary>
        /// How many levels of this chain (this one included) own a deferred module open. An
        /// open-provided visible name decided at level L is indeterminate here exactly when a level
        /// between here and L owns one — when this count exceeds the count outside L — which is what
        /// lets a scope's visibility read inherited entries without rewriting them (FE-4b).
        /// </summary>
        public int DeferredModuleLevels { get; }

        public IReadOnlyDictionary<string, SymbolDefinition> Parameters { get; }

        public ElaboratedPropertyScope PropertyScope { get; }

        /// <summary>
        /// True when this level or an enclosing level opens a DEFERRED module (a module-backed
        /// <c>open</c> whose module is loaded only when its conditional branch is selected,
        /// B2c): a name that resolves nowhere in this chain may be supplied by that module, so
        /// it is <see cref="IdentifierClassification.DeferredModuleReference"/> rather than
        /// <see cref="IdentifierClassification.Unresolved"/>. Computed once per frame from its
        /// own open list and the parent flag, so each lookup pays one flag read — the
        /// uncertainty adds no per-path work to the builder's walk.
        /// </summary>
        public bool HasDeferredModuleOpen { get; }
    }

    /// <summary>
    /// Accumulates the source hull of one scope's content while the builder walks
    /// it: the union of every span observed inside the scope, seeded with the
    /// wrapping algorithm expression's span when the scope came from one (brace
    /// blocks in expression position keep their exact <c>{ ... }</c> extent;
    /// unwrapped property bodies get the hull of their declaration anchors and
    /// content spans).
    /// </summary>
    private sealed class ScopeRegionBuilder
    {
        public ScopeRegionBuilder(bool isRoot, bool suppressed, int nestingDepth)
        {
            IsRoot = isRoot;
            Suppressed = suppressed;
            NestingDepth = nestingDepth;
        }

        public bool IsRoot { get; }

        public int NestingDepth { get; }

        /// <summary>
        /// True inside a load-elaborated module subtree: spans there belong to the
        /// module's source text, so the region neither emits nor folds outward, and
        /// no site created while it is the innermost region is a document site.
        /// </summary>
        public bool Suppressed { get; }

        public SourceSpan? Hull { get; private set; }

        public void Extend(SourceSpan? span)
        {
            if (span is null || Suppressed)
                return;

            // The region is the hull of every extent it sees (half-open like every span).
            Hull = Hull is { } hull ? hull.Union(span.Value) : span;
        }
    }

    /// <summary>
    /// Collects the module-provenance set of one build (see the builder's
    /// <c>_moduleProvidedAlgorithms</c>): every algorithm node reachable inside a
    /// load-elaborated module subtree — the spliced module root
    /// (<see cref="Algorithm.User.IsModuleElaborated"/>) and everything nested in
    /// it at any depth, including ordinary nested algorithms, clause families and
    /// their branch bodies, inline open-target blocks, and the roots of modules a
    /// module opens in turn. The document root's own mark is deliberately ignored.
    /// Provenance is structural: a node inside a module subtree is module-provided
    /// however a lookup or the walk later reaches it. Its nodes carry no source
    /// locations (the spliced module is its locationless import view), so host-built DAGs
    /// may share properties, expressions, and parameter metadata across the boundary
    /// without any span ever needing provenance of its own.
    /// Reference-identity memos per provenance context expand shared nodes at most
    /// once outside and once inside a module.
    /// </summary>
    private sealed class ModuleProvidedAlgorithmCollector : AstWalker
    {
        private readonly Algorithm _root;
        private readonly HashSet<Algorithm> _moduleProvided;
        private readonly HashSet<object> _visitedOutside = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<object> _visitedInside = new(ReferenceEqualityComparer.Instance);
        private int _moduleDepth;

        private ModuleProvidedAlgorithmCollector(Algorithm root, HashSet<Algorithm> moduleProvided)
        {
            _root = root;
            _moduleProvided = moduleProvided;
        }

        public static void Collect(Algorithm root, HashSet<Algorithm> moduleProvided, FrontEndTraversalObservations? observations)
            => new ModuleProvidedAlgorithmCollector(root, moduleProvided) { TraversalObservations = observations }.VisitAlgorithm(root);

        // Parameter metadata carries no provenance of its own (declarations inside a module
        // have no spans), so the per-declaration loop is skipped.
        protected override bool VisitsExplicitParameterDeclarations => false;

        public override void VisitAlgorithm(Algorithm algorithm)
        {
            var entersModule = !ReferenceEquals(algorithm, _root)
                && algorithm is Algorithm.User { IsModuleElaborated: true };
            var inside = _moduleDepth > 0 || entersModule;
            if (!(inside ? _visitedInside : _visitedOutside).Add(algorithm))
                return;

            if (inside)
                _moduleProvided.Add(algorithm);

            if (entersModule)
                _moduleDepth++;
            base.VisitAlgorithm(algorithm);
            if (entersModule)
                _moduleDepth--;
        }

        public override void VisitExpr(Expr expr)
        {
            if (!(_moduleDepth > 0 ? _visitedInside : _visitedOutside).Add(expr))
                return;

            base.VisitExpr(expr);
        }

        // A call argument bundle shared by several call nodes (FE-2) is expanded once per
        // provenance context, like a shared node.
        private protected override void VisitCallArguments(OutputBundle arguments)
        {
            if ((_moduleDepth > 0 ? _visitedInside : _visitedOutside).Add(arguments))
                base.VisitCallArguments(arguments);
        }

        protected override void VisitProperty(Property property)
        {
            if (!(_moduleDepth > 0 ? _visitedInside : _visitedOutside).Add(property))
                return;
            VisitAlgorithm(property.Value);
        }

        public override void VisitPattern(Pattern pattern) { }
    }

    /// <summary>
    /// Source order for the model's listings: by start position, then by end position
    /// (a containing span sorts after the spans it starts with and outlasts), with
    /// locationless entries last. This is an ORDERING over spans, distinct from their
    /// value equality; it never treats two spans at equal coordinates as one entry.
    /// </summary>
    private sealed class SpanComparer : IComparer<SourceSpan?>
    {
        public static SpanComparer Instance { get; } = new();

        public int Compare(SourceSpan? x, SourceSpan? y)
        {
            if (x is not { } left)
                return y is null ? 0 : 1;
            if (y is not { } right)
                return -1;

            var byStart = left.Start.CompareTo(right.Start);
            return byStart != 0 ? byStart : left.End.CompareTo(right.End);
        }
    }
}
