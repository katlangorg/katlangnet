namespace KatLang;

internal enum StaticFactKind : byte
{
    Unknown, Missing, Bound, Parameter, Declaration, Ambiguous, Structure, Runtime, Absent, Failure,
    Members, Providers, Inputs, Yes, No, Refused, Never, May, Always, ExpansionPending, ExpansionFinal, OpenMatch, NamespaceCoverage,
}

/// <summary>Operation-local immutable facts. Scope and property fields always retain written identity.</summary>
internal sealed record StaticFact(
    StaticFactKind Kind, StaticScopeKey? Scope = null, Property? Property = null, object? Data = null)
{
    internal static readonly StaticFact Unknown = new(StaticFactKind.Unknown);
    internal static readonly StaticFact Missing = new(StaticFactKind.Missing);
    internal static readonly StaticFact Bound = new(StaticFactKind.Bound);
    internal static readonly StaticFact Ambiguous = new(StaticFactKind.Ambiguous);
    internal static readonly StaticFact Yes = new(StaticFactKind.Yes);
    internal static readonly StaticFact No = new(StaticFactKind.No);
    internal static readonly StaticFact Refused = new(StaticFactKind.Refused);
    internal bool IsUnknown => Kind == StaticFactKind.Unknown;
    internal bool HasUnknownSelection => Kind is StaticFactKind.Unknown or StaticFactKind.Bound or StaticFactKind.NamespaceCoverage;
}

internal sealed record StaticOpenMatch(StaticScopeKey? Provider, bool Pending);
internal sealed record StaticProviderTree(StaticProviderTree? Left = null, StaticProviderTree? Right = null, StaticScopeKey[]? Leaves = null);

/// <summary>Q4's one immutable syntax index; public and branch-only surfaces remain distinct.</summary>
internal sealed class StaticMembers
{
    // One index exists per admitted body, and most bodies (every constant row) declare nothing: each table is created by
    // its first entry, so an absent table is an empty one. Written only by the constructor.
    private readonly Dictionary<string, Property>? _declared;
    private readonly Dictionary<string, Property>? _redeclared;
    private readonly Dictionary<string, Property>? _public;
    private readonly HashSet<string>? _branchOnly;
    private Property? _nullDeclared;
    private Property? _nullPublic;

    internal StaticMembers(Algorithm algorithm, CancellationToken cancellationToken = default)
    {
        foreach (var property in algorithm.Properties)
        {
            cancellationToken.ThrowIfCancellationRequested();
            // Malformed host payloads retain the ordered lookup relation, including a null name.
            // Null is not a source-language name and is kept outside the named namespace index.
            if (property.Name is null)
            {
                _nullDeclared ??= property;
                if (property.IsPublic) _nullPublic ??= property;
            }
            else
            {
                if (!(_declared ??= new(StringComparer.Ordinal)).TryAdd(property.Name, property))
                    (_redeclared ??= new(StringComparer.Ordinal))[property.Name] = property;
                if (property.IsPublic) (_public ??= new(StringComparer.Ordinal)).TryAdd(property.Name, property);
            }
        }
        if (algorithm is Algorithm.Conditional conditional)
            foreach (var branch in conditional.Branches)
                foreach (var property in branch.Body.Properties)
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    (_branchOnly ??= new(StringComparer.Ordinal)).Add(property.Name);
                }
    }

    internal Property? Declared(string name) => name is null ? _nullDeclared : _declared?.GetValueOrDefault(name);

    /// <summary>
    /// The LAST declaration of a name the body declares more than once, which only a program the parser has refused holds
    /// (<see cref="DiagnosticCode.DuplicateProperty"/>); null for every other name. No query selects it: Q1 binds
    /// <see cref="Declared"/>, the first one. Implicit-argument resolution's names keep the last one, so a static claim
    /// about what its rewrite reads must hold for both.
    /// </summary>
    internal Property? Redeclared(string name) => _redeclared?.GetValueOrDefault(name);

    internal Property? Public(string name) => name is null ? _nullPublic : _public?.GetValueOrDefault(name);
    internal bool IsBranchOnly(string name) => _branchOnly?.Contains(name) == true;
    internal bool HasMembers => _declared is not null || _nullDeclared is not null || _branchOnly is not null;
    internal bool HasPublicMembers => _public is not null || _nullPublic is not null;
    internal IEnumerable<Property> PublicProperties => _public?.Values ?? Enumerable.Empty<Property>();
}

/// <summary>
/// B3-2★ production Q1–Q7 authority. All structural conclusions and implementation projections
/// use this one engine. Phase-aware admission keeps immutable definitions separate from processed
/// views; RawSource permits inference/formation, NameResolved formation only, Resolved neither.
/// StaticStructureOperation publishes completed facts and forks deferred bodies under fresh regions.
/// A changed definition must never be registered under an already completed key.
/// </summary>
internal sealed partial class StaticStructureQueries : IStaticQueryDefinition<StaticQueryKey, StaticFact>
{
    internal sealed class BodySyntax(Algorithm body, CancellationToken cancellationToken)
    {
        internal Algorithm Body { get; } = body;
        internal StaticMembers Members { get; } = new(body, cancellationToken);
        internal IReadOnlySet<string> Parameters { get; } = WrittenParameterNames(body);
        private StaticInputGraph? _graph;
        internal long InputGraphBuilds { get; private set; }
        internal long InputGraphNodeVisits { get; private set; }
        internal long RetainedStorageUnits => 4 + 3L * Body.Properties.Count + 2L * Parameters.Count + (_graph?.RetainedStorageUnits ?? 0);
        internal StaticInputGraph Graph(StaticQueryResourceBudget? budget, CancellationToken token)
        {
            if (_graph is not null) return _graph;
            lock (this)
            {
                if (_graph is not null) return _graph;
                _graph = new(Body is Algorithm.User user ? AstHelpers.WrittenRows(user) : [], budget, token);
                InputGraphBuilds++;
                InputGraphNodeVisits += _graph.Nodes.Count;
                return _graph;
            }
        }

        // Every body without a written parameter shares this set; it is never mutated.
        private static readonly HashSet<string> NoParameters = new(StringComparer.Ordinal);

        private static IReadOnlySet<string> WrittenParameterNames(Algorithm body)
        {
            IEnumerable<string> written;
            if (body is Algorithm.User user)
            {
                var patterns = user.NameResolutionParameterPatterns;
                if (patterns.Count == 0) return NoParameters;
                written = ParameterPattern.CapturesExpandingSharedNodesOnce(patterns).Select(p => p.Name);
            }
            else
            {
                var parameters = body.Params;
                if (parameters.Count == 0) return NoParameters;
                written = parameters;
            }
            var names = new HashSet<string>(written, StringComparer.Ordinal);
            return names.Count == 0 ? NoParameters : names;
        }
    }

    internal sealed class BodyContext(StaticScopeKey key, BodySyntax syntax, StaticScopeKey? parent, IReadOnlySet<string>? branchBinders = null, StaticQueryResourceBudget? resourceBudget = null, CancellationToken cancellationToken = default)
    {
        internal StaticScopeKey Key { get; } = key;
        internal Algorithm Body => syntax.Body;
        internal StaticScopeKey? Parent { get; } = parent;
        internal StaticMembers Members => syntax.Members;
        internal IReadOnlySet<string> WrittenParameters { get; } = branchBinders ?? syntax.Parameters;
        internal bool AllowsInference { get; init; } = true;
        internal bool AllowsReferenceFormation { get; init; } = true;
        internal bool Infers => AllowsInference && branchBinders is null && Body is Algorithm.User { HasExplicitParameterList: false };
        internal StaticInputGraph Syntax => syntax.Graph(resourceBudget, cancellationToken);
        internal BodyContext Retokenize(StaticQueryResourceBudget? budget, CancellationToken token) => new(Key, syntax, Parent, branchBinders, budget, token)
        {
            HasOpens = HasOpens, AllowsInference = AllowsInference, AllowsReferenceFormation = AllowsReferenceFormation,
            IsProvisional = IsProvisional,
        };
        internal bool HasOpens { get; init; }
        /// <summary>The body is a loading clause that is not selected yet, or is written inside one.</summary>
        internal bool IsProvisional { get; init; }
        /// <summary>The answer of <see cref="StaticStructureQueries.ReadsPastMarker"/>; null until it is asked.</summary>
        internal bool? ReadsPastMarker;
    }

    private readonly Dictionary<StaticScopeKey, BodyContext> _contexts = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Algorithm, BodySyntax> _syntaxSources = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Pattern, IReadOnlySet<string>> _branchNames = new(ReferenceEqualityComparer.Instance);
    private readonly StaticQueryEngine<StaticQueryKey, StaticFact> _engine;
    private readonly CancellationToken _cancellationToken;
    private readonly Snapshot? _snapshot;
    private readonly StaticAstPhase _phase;

    internal StaticStructureQueries(Algorithm root, StaticQueryLimits limits, Algorithm? prelude = null, StaticAstPhase phase = StaticAstPhase.RawSource,
        CancellationToken cancellationToken = default)
    {
        cancellationToken.ThrowIfCancellationRequested();
        _cancellationToken = cancellationToken;
        _phase = phase;
        Keys = new StaticKeyTable();
        var preludeBody = prelude ?? BuiltinRegistry.SharedSemanticPreludeAlgorithm;
        _engine = new(this, limits: limits, cancellationToken: cancellationToken);
        Resources.Metadata(8, cancellationToken: cancellationToken);
        _contexts.Add(Keys.Root, new(Keys.Root, SyntaxOf(preludeBody), null, resourceBudget: Resources, cancellationToken: cancellationToken) { HasOpens = preludeBody.Opens.Count != 0 });
        Root = BodyIn(Keys.Root, root);
    }

    internal StaticKeyTable Keys { get; }
    internal StaticScopeKey Root { get; }
    internal StaticQueryStatistics Statistics => _engine.Statistics;
    internal FrontEndTraversalObservations? Observations { get; set; }
    internal long SyntaxIndexBuilds { get; private set; }
    internal long SyntaxPropertyEntries { get; private set; }
    internal long InputGraphBuilds => _syntaxSources.Values.Sum(syntax => syntax.InputGraphBuilds);
    internal long InputGraphNodeVisits => _syntaxSources.Values.Sum(syntax => syntax.InputGraphNodeVisits);
    internal int LocalContextCount => _contexts.Count;
    internal StaticQueryResourceBudget Resources => _engine.Resources;
    internal CancellationToken OperationToken => _cancellationToken;
    internal IReadOnlySet<string> WrittenParametersOf(StaticScopeKey scope) => ContextOf(scope).WrittenParameters;
    internal IReadOnlyList<string> CandidateNames(StaticScopeKey scope) => ContextOf(scope).Infers ? ContextOf(scope).Syntax.Names : [];
    internal Algorithm BodyOf(StaticScopeKey scope) => ContextOf(scope).Body;
    internal bool IsSourceDefinition(Algorithm body)
        => _syntaxSources.ContainsKey(body) || _snapshot?.Syntax.ContainsKey(body) == true;
    internal void RequireInputPhase(StaticScopeKey scope, StaticAstPhase phase)
    {
        var context = ContextOf(scope);
        if (context.AllowsInference != (phase == StaticAstPhase.RawSource)
            || context.AllowsReferenceFormation != (phase != StaticAstPhase.Resolved))
            throw new ArgumentException("A coherent source admission cannot reinterpret an existing definition in another phase.", nameof(phase));
    }
    internal StaticFact Get(StaticQueryKey key)
    {
        var fact = _engine.Get(key);
        Observations?.RecordStaticQueryRead(key, fact);
        return fact;
    }
    internal void EnsureUsable()
    {
        try { _cancellationToken.ThrowIfCancellationRequested(); }
        catch { Resources.Fail(); throw; }
        _engine.EnsureUsable();
    }

    private bool TryContext(StaticScopeKey key, out BodyContext? context)
    {
        if (_contexts.TryGetValue(key, out context)) return true;
        if (_snapshot is null || !_snapshot.Contexts.TryGetValue(key, out var external)) return false;
        _cancellationToken.ThrowIfCancellationRequested();
        Resources.Metadata(2, cancellationToken: _cancellationToken);
        _contexts.Add(key, context = external.Retokenize(Resources, _cancellationToken));
        return true;
    }

    private BodyContext ContextOf(StaticScopeKey key)
        => TryContext(key, out var context) ? context! : throw new KeyNotFoundException("The static scope was not admitted to this unit.");

    /// <summary><see cref="StaticMembers.Redeclared"/> of an admitted level: a fact of its syntax index, never a query.</summary>
    internal Property? Redeclared(StaticScopeKey level, string name) => ContextOf(level).Members.Redeclared(name);

    private BodySyntax SyntaxOf(Algorithm body)
    {
        if (!_syntaxSources.TryGetValue(body, out var syntax))
        {
            if (_snapshot is not null && _snapshot.Syntax.TryGetValue(body, out var shared))
            {
                Resources.Metadata(1, cancellationToken: _cancellationToken);
                syntax = shared;
            }
            else
            {
                // The capture count of the name set Parameters reads (shared host pattern nodes expanded
                // once, SHARED-DAG RULE): for a tree exactly the capture count.
                var parameters = body is Algorithm.User user
                    ? ParameterPattern.CountCapturesExpandingSharedNodesOnce(user.NameResolutionParameterPatterns) : body.Params.Count;
                Resources.Metadata(4 + 3L * body.Properties.Count + 2L * parameters,
                    1L + body.Properties.Count + parameters, _cancellationToken);
                syntax = new(body, _cancellationToken);
                SyntaxIndexBuilds++;
                SyntaxPropertyEntries += body.Properties.Count;
                Observations?.RecordStaticSyntaxIndexBuild(body.Properties.Count);
            }
            _syntaxSources.Add(body, syntax);
        }
        return syntax;
    }

    internal StaticScopeKey BodyIn(StaticScopeKey declaring, Algorithm body, object? ownerIdentity = null)
    {
        _cancellationToken.ThrowIfCancellationRequested();
        var key = Keys.DefinitionIn(declaring, body, null, Resources, ownerIdentity, _cancellationToken);
        if (!TryContext(key, out var existing))
        {
            var parent = body.IsModuleRoot ? Keys.Root : declaring;
            Resources.Metadata(8, cancellationToken: _cancellationToken);
            _contexts.Add(key, NewContext(key, body, ContextOf(parent), branchBinders: null));
        }
        else if (!ReferenceEquals(existing!.Body, body))
            throw new InvalidOperationException("A static query context cannot change its source definition.");
        return key;
    }

    internal StaticScopeKey BranchBodyIn(StaticScopeKey declaring, Algorithm body, Pattern pattern, object? ownerIdentity = null)
    {
        if (body.IsModuleRoot) return BodyIn(declaring, body);
        _cancellationToken.ThrowIfCancellationRequested();
        var key = Keys.DefinitionIn(declaring, body, pattern, Resources, ownerIdentity, _cancellationToken);
        if (!TryContext(key, out var existing))
        {
            if (!_branchNames.TryGetValue(pattern, out var names))
            {
                var set = new HashSet<string>(StringComparer.Ordinal);
                // A name set: a shared host head group is expanded once (SHARED-DAG RULE), so the
                // per-name charge is that of a linear walk; for a parsed head exactly BoundNames.
                foreach (var name in pattern.BoundNamesExpandingSharedNodesOnce()) { Resources.Metadata(1, cancellationToken: _cancellationToken); set.Add(name); }
                _branchNames.Add(pattern, names = set);
            }
            Resources.Metadata(8, cancellationToken: _cancellationToken);
            _contexts.Add(key, NewContext(key, body, ContextOf(declaring), names));
        }
        else if (!ReferenceEquals(existing!.Body, body))
            throw new InvalidOperationException("A branch query context cannot change its source definition.");
        return key;
    }

    private BodyContext NewContext(StaticScopeKey key, Algorithm body, BodyContext parent, IReadOnlySet<string>? branchBinders)
        => new(key, SyntaxOf(body), parent.Key, branchBinders, Resources, _cancellationToken)
        {
            HasOpens = body.Opens.Count != 0 || parent.HasOpens,
            AllowsInference = _phase == StaticAstPhase.RawSource,
            AllowsReferenceFormation = _phase != StaticAstPhase.Resolved,
            IsProvisional = body.DeferredRegion is not null || parent.IsProvisional
                || ReferenceEquals(parent.Key, Keys.Root) && !body.IsModuleRoot && Root is { } program
                    && !ReferenceEquals(key, program) && IsProvisionalOpenBlock(body),
        };

    public bool IsClosureObserver(StaticQueryKey key) => key.Projection is StaticQueryProjection.OpenMemberAbsence
        or StaticQueryProjection.EmptyOpenNamespace or StaticQueryProjection.FallbackParticipation or StaticQueryProjection.PreservedOpenPresence
        or StaticQueryProjection.NonRuntimeReceiver
        or StaticQueryProjection.ReceiverExpansionVerdict or StaticQueryProjection.OpenReceiverExpansionVerdict
        or StaticQueryProjection.DeferredOpenPresence;

    // A receiver-expansion verdict decides structure; the namespace certificates over-approximate undecided structure.
    // A deferred open presence decides a name's opened binding (from the settled index, or else its witnesses), so it
    // too runs before the certificates its witnesses would otherwise queue ahead of it.
    public bool IsDecisionObserver(StaticQueryKey key) => key.Projection is StaticQueryProjection.ReceiverExpansionVerdict
        or StaticQueryProjection.OpenReceiverExpansionVerdict or StaticQueryProjection.DeferredOpenPresence;

    // A deferred open presence yields to the pending verdicts: a verdict can settle an open target, and so the level's
    // closed index the presence answers from, while a presence decided first built its witnesses over that still
    // unsettled target (a target `T = C1` over a ring of member-path bodies, `Ci = Ai.M.abs`, made every name of the
    // level build its 2K − 1 ranges). It still runs before the certificates.
    public bool IsLateDecisionObserver(StaticQueryKey key)
        => key.Projection == StaticQueryProjection.DeferredOpenPresence && LateDeferredPresenceForTesting;

    public StaticFact Initial(StaticQueryKey key) => StaticFact.Unknown;
    public StaticFact PathCycleValue => StaticFact.Refused;
    public bool IsRefinement(StaticFact before, StaticFact after) => before.IsUnknown || ValueEquals(before, after)
        || before.Kind == StaticFactKind.NamespaceCoverage && after.Kind == StaticFactKind.Yes
        || before.Kind == StaticFactKind.Bound && after.Kind is StaticFactKind.Parameter or StaticFactKind.Declaration or StaticFactKind.Ambiguous
        || before.Kind == StaticFactKind.OpenMatch && before.Data is StaticOpenMatch { Pending: true } old
            && (after.Kind == StaticFactKind.Ambiguous || after.Data is StaticOpenMatch next && SameProvider(old.Provider, next.Provider));
    public bool ValueEquals(StaticFact left, StaticFact right)
        => left.Kind == right.Kind && ReferenceEquals(left.Scope, right.Scope) && ReferenceEquals(left.Property, right.Property)
            && (ReferenceEquals(left.Data, right.Data) || (left.Data, right.Data) switch
            {
                (StaticScopeKey[] a, StaticScopeKey[] b) => a.AsSpan().SequenceEqual(b),
                (string[] a, string[] b) => a.AsSpan().SequenceEqual(b),
                (StaticOpenMatch a, StaticOpenMatch b) => a.Pending == b.Pending
                    && (a.Pending ? SameProvider(a.Provider, b.Provider) : ReferenceEquals(a.Provider, b.Provider)),
                (OpenMemberIndex a, OpenMemberIndex b) => a.Same(b),
                (StaticProviderTree a, StaticProviderTree b) => ReferenceEquals(a.Left, b.Left) && ReferenceEquals(a.Right, b.Right) && ReferenceEquals(a.Leaves, b.Leaves),
                _ => false,
            });

    private static StaticQueryKey Project(StaticQueryKind family, StaticScopeKey scope, StaticQueryProjection projection,
        string? name = null, StaticCycleCheck stratum = StaticCycleCheck.Formation, Expr? node = null)
        => StaticQueryKey.Project(family, scope, projection, name, stratum, node);

    public StaticQueryStep<StaticFact> Compute(StaticQueryKey key, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        _cancellationToken.ThrowIfCancellationRequested();
        if (_snapshot is not null && _snapshot.Facts.TryGetValue(key, out var imported))
        {
            Observations?.RecordStaticImportedFactRead();
            return StaticQueryStep.Complete(imported);
        }
        Observations?.RecordStaticQueryEvaluation(key);
        var context = ContextOf(key.Scope);
        if (key.Projection is StaticQueryProjection.OpenMemberAbsence or StaticQueryProjection.EmptyOpenNamespace or StaticQueryProjection.FallbackParticipation or StaticQueryProjection.PreservedOpenPresence
            or StaticQueryProjection.NonRuntimeReceiver
            && reader.Read(key).Kind == StaticFactKind.Yes)
            return StaticQueryStep.Complete(StaticFact.Yes);
        if (key.Kind == StaticQueryKind.TargetWalk && key.Projection == StaticQueryProjection.TargetCycle)
            return Cycle(context, key.Stratum, reader);
        if (key.Kind == StaticQueryKind.TargetWalk && key.Projection is StaticQueryProjection.ReceiverExpansionCycle or StaticQueryProjection.OpenReceiverExpansionCycle)
            return ReceiverExpansionCycle(context, key.Stratum, reader, direct: key.Projection == StaticQueryProjection.OpenReceiverExpansionCycle);
        if (key.Kind == StaticQueryKind.TargetWalk && key.Projection is StaticQueryProjection.ReceiverExpansionEnd or StaticQueryProjection.OpenReceiverExpansionEnd)
            return ReceiverExpansionEnd(context, key.Stratum, reader, direct: key.Projection == StaticQueryProjection.OpenReceiverExpansionEnd);
        if (key.Kind == StaticQueryKind.TargetWalk && key.Projection == StaticQueryProjection.Default)
            return Structure(context, key.Stratum, reader);
        if (key.Kind == StaticQueryKind.TargetWalk && key.Projection == StaticQueryProjection.OpenStructure)
            return Structure(context, key.Stratum, reader, open: true);
        var fact = key.Kind switch
        {
            StaticQueryKind.OpenProviders when key.Projection is StaticQueryProjection.OpenMemberAbsence or StaticQueryProjection.EmptyOpenNamespace =>
                new NamespaceCertificate(this, reader).OpenAbsence(key.Scope, key.Node!, key.Name, key.Stratum),
            StaticQueryKind.MissSelection when key.Projection == StaticQueryProjection.FallbackParticipation =>
                new NamespaceCertificate(this, reader).FallbackParticipation(key.Scope, (Expr.DotCall)key.Node!),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.NonRuntimeReceiver =>
                new NamespaceCertificate(this, reader).NonRuntimeReceiver(key.Scope, key.Node!),
            StaticQueryKind.Members => new StaticFact(StaticFactKind.Members, key.Scope, Data: context.Members),
            StaticQueryKind.Binding when key.Projection == StaticQueryProjection.OpenMatches => OpenMatches(context, key, reader),
            StaticQueryKind.Binding when key.Projection == StaticQueryProjection.DeferredOpenPresence => DeferredOpenPresence(context, key, reader),
            StaticQueryKind.Binding when key.Projection == StaticQueryProjection.OpenPresenceWitnesses => OpenPresenceWitnesses(context, key, reader),
            StaticQueryKind.Binding => Binding(context, key.Name!, key.Stratum, key.Projection, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.MemberSelection => MemberSelection(key.Scope, (Expr.DotCall)key.Node!, key.Stratum, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.RowTarget => RowTarget(context, key.Stratum, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.OpenRowTarget => RowTarget(context, key.Stratum, reader, open: true),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.InvocationTarget => InvocationTarget(context, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.ReceiverExpansionStep => ReceiverExpansionStep(context, key.Stratum, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.OpenReceiverExpansionStep => ReceiverExpansionStep(context, key.Stratum, reader, direct: true),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.ReceiverExpansionNav => ReceiverExpansionNav(context, key.Stratum, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.OpenReceiverExpansionNav => ReceiverExpansionNav(context, key.Stratum, reader, direct: true),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.ReceiverExpansionVerdict => ReceiverExpansionVerdict(context, key.Stratum, reader),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.OpenReceiverExpansionVerdict => ReceiverExpansionVerdict(context, key.Stratum, reader, direct: true),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.Receiver => Receiver(key.Scope, key.Node!, key.Stratum, reader),
            StaticQueryKind.OpenProviders when key.Projection == StaticQueryProjection.ProviderRange => ProviderRange(context, key, reader),
            StaticQueryKind.OpenProviders when key.Projection == StaticQueryProjection.OpenMemberIndex => ClosedOpenMemberIndex(context, key.Stratum, reader),
            StaticQueryKind.OpenProviders when key.Projection == StaticQueryProjection.PreservedOpenPresence =>
                new NamespaceCertificate(this, reader).PreservedOpenPresence(key.Scope, key.Offset, key.Name!, key.Stratum),
            StaticQueryKind.OpenProviders => OpenProviders(context, key.Stratum, key.Node, reader),
            StaticQueryKind.MissSelection => MissSelection(key.Scope, (Expr.DotCall)key.Node!, reader),
            StaticQueryKind.IsInput when key.Projection == StaticQueryProjection.InputUse => Activation(context, key.Node!, reader),
            StaticQueryKind.IsInput when key.Projection == StaticQueryProjection.ActivationRange => ActivationRange(context, key, reader),
            StaticQueryKind.IsInput when key.Projection == StaticQueryProjection.InputRange => InputRange(context, key, reader),
            StaticQueryKind.IsInput when key.Projection == StaticQueryProjection.InputUses => InputUses(context, key, reader),
            StaticQueryKind.IsInput when key.Projection == StaticQueryProjection.RuntimeMemberReference => RuntimeMemberReference(context, reader),
            StaticQueryKind.IsInput => IsInput(context, key.Name!, reader),
            StaticQueryKind.Inputs => Inputs(context, reader),
            _ => throw new InvalidOperationException($"Unsupported static query projection: {key}"),
        };
        return StaticQueryStep.Complete(fact);
    }

    private StaticFact Binding(BodyContext context, string name, StaticCycleCheck stratum, StaticQueryProjection projection,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (projection is StaticQueryProjection.OwnedBinding or StaticQueryProjection.OpenHeadBinding or StaticQueryProjection.OpenReferenceHeadBinding)
        {
            // Only a WRITTEN open head passes over the never-called root's inferred names (MOD-03). The head of a
            // transparent reference's own row is owned as that row elaborates, so a root input owns it as any enclosing
            // parameter does: `R = p` is a runtime reference, a namespace of its own (OD-C), and opening it reads no `p`.
            var phantomRoot = projection == StaticQueryProjection.OpenHeadBinding && ReferenceEquals(context.Key, Root);
            if (!phantomRoot && context.WrittenParameters.Contains(name)) return new(StaticFactKind.Parameter, context.Key);
            // An open head resolves as at run time: a signature-only prelude placeholder is no provider.
            var property = projection != StaticQueryProjection.OwnedBinding && ReferenceEquals(context.Key, Keys.Root) && BuiltinRegistry.IsSemanticPreludeOnlyName(name)
                ? null : context.Members.Declared(name);
            if (property is not null) return new(StaticFactKind.Declaration, context.Key, property);
            var input = !phantomRoot && context.Infers && context.Syntax.Uses.ContainsKey(name)
                ? reader.Read(StaticQueryKey.IsInput(context.Key, name)) : StaticFact.No;
            if (input.Kind == StaticFactKind.Yes) return new(StaticFactKind.Parameter, context.Key);
            var outer = context.Parent is { } parent
                ? reader.Read(Project(StaticQueryKind.Binding, parent, projection, name, stratum)) : StaticFact.Missing;
            return input.IsUnknown ? outer.Kind is StaticFactKind.Missing or StaticFactKind.Unknown ? StaticFact.Unknown : StaticFact.Bound : outer;
        }
        if (projection == StaticQueryProjection.OpenedBinding)
        {
            if (!context.HasOpens) return StaticFact.Missing;
            var empty = context.Body.Opens.Count == 0 ? StaticFact.Yes
                : reader.Read(Project(StaticQueryKind.OpenProviders, context.Key, StaticQueryProjection.EmptyOpenNamespace, stratum: stratum));
            var matches = empty.Kind == StaticFactKind.Yes ? EmptyMatches : empty.IsUnknown ? StaticFact.Unknown
                : reader.Read(StaticQueryKey.Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OpenMatches,
                    name, stratum, length: context.Body.Opens.Count));
            if (matches.Kind == StaticFactKind.Ambiguous) return matches;
            if (matches.IsUnknown)
            {
                var outer = context.Parent is { } unknownParent
                    ? reader.Read(Project(StaticQueryKind.Binding, unknownParent, projection, name, stratum)) : StaticFact.Missing;
                return outer.Kind is StaticFactKind.Missing or StaticFactKind.Unknown ? StaticFact.Unknown : StaticFact.Bound;
            }
            var match = (StaticOpenMatch)matches.Data!;
            if (match.Pending) return StaticFact.Bound;
            if (match.Provider is { } provider)
                return new(StaticFactKind.Declaration, provider, ContextOf(provider).Members.Public(name));
            return context.Parent is { } parent
                ? reader.Read(Project(StaticQueryKind.Binding, parent, projection, name, stratum)) : StaticFact.Missing;
        }
        // This immutable local owner is already conclusive. Subscribing to its still-bottom
        // OwnedBinding key first would unnecessarily demand opens during the initial iteration.
        if (projection == StaticQueryProjection.Default)
        {
            if (context.WrittenParameters.Contains(name)) return new(StaticFactKind.Parameter, context.Key);
            if (context.Members.Declared(name) is { } local) return new(StaticFactKind.Declaration, context.Key, local);
        }
        StaticFact owned;
        if (projection == StaticQueryProjection.InferenceBinding)
        {
            // Availability for this candidate excludes its own inferred binding, not ancestor ownership.
            if (context.WrittenParameters.Contains(name)) return new(StaticFactKind.Parameter, context.Key);
            if (context.Members.Declared(name) is { } property) return new(StaticFactKind.Declaration, context.Key, property);
            owned = context.Parent is { } parent
                ? reader.Read(Project(StaticQueryKind.Binding, parent, StaticQueryProjection.OwnedBinding, name, stratum))
                : StaticFact.Missing;
        }
        else
            owned = reader.Read(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OwnedBinding, name, stratum));
        if (owned.Kind != StaticFactKind.Missing && !owned.IsUnknown) return owned;
        if (!context.HasOpens) return owned;
        var opened = reader.Read(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OpenedBinding, name, stratum));
        return owned.IsUnknown ? opened.Kind is StaticFactKind.Missing or StaticFactKind.Unknown ? StaticFact.Unknown : StaticFact.Bound : opened;
    }

    private StaticFact OpenProviders(BodyContext context, StaticCycleCheck stratum, Expr? target,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (target is not null)
        {
            var direct = DirectPath(context.Key, target, stratum, reader);
            if (direct.Kind != StaticFactKind.Structure) return direct.IsUnknown ? direct : new(StaticFactKind.Providers, Data: Array.Empty<StaticScopeKey>());
            var structure = reader.Read(Project(StaticQueryKind.TargetWalk, direct.Scope!, StaticQueryProjection.OpenStructure, stratum: stratum));
            if (structure.IsUnknown) return structure;
            var provider = structure.Kind == StaticFactKind.Refused ? direct.Scope
                : structure.Kind == StaticFactKind.Structure ? structure.Scope : null;
            // A miss keeps the terminal whose own row no direct lookup resolves; completion decides it.
            if (provider is null)
                return new(StaticFactKind.Providers, structure.Kind == StaticFactKind.Missing ? structure.Scope : null, Data: Array.Empty<StaticScopeKey>());
            // Eligibility diagnostics remain with open validation, as in the existing front end.
            return new(StaticFactKind.Providers, Data: new[] { provider });
        }
        var tree = reader.Read(StaticQueryKey.Project(StaticQueryKind.OpenProviders, context.Key, StaticQueryProjection.ProviderRange,
            stratum: stratum, length: context.Body.Opens.Count));
        if (tree.IsUnknown) return tree;
        using var storage = Resources.Temporary();
        var all = new List<StaticScopeKey>();
        var seen = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<StaticProviderTree>();
        pending.Push((StaticProviderTree)tree.Data!);
        while (pending.TryPop(out var part))
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            if (part.Leaves is { } leaves)
                foreach (var provider in leaves)
                {
                    Resources.Metadata(0, cancellationToken: _cancellationToken);
                    var identity = Keys.ProviderScope(provider, Resources, _cancellationToken);
                    if (seen.Contains(identity)) continue;
                    storage.Add(3, _cancellationToken);
                    seen.Add(identity); all.Add(provider);
                }
            if (part.Right is { } right) pending.Push(right);
            if (part.Left is { } left) pending.Push(left);
        }
        Resources.Metadata(all.Count, cancellationToken: _cancellationToken);
        return new(StaticFactKind.Providers, Data: all.ToArray());
    }

    private StaticFact DirectPath(StaticScopeKey scope, Expr expression, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool runtimeParameter = false, bool blockHeadUnderScope = false)
    {
        // Only an open's head bypasses opens; its public member steps use the selected structure. A written target holds no
        // Grace marker; a reference's own row can hold one on its head, which is no part of the path (IsStaticPathRow).
        var steps = new Stack<string>();
        while (expression is Expr.DotCall { Args: null } edge) { steps.Push(edge.Name); expression = runtimeParameter ? StepReceiver(edge) : edge.Target; }
        StaticFact current;
        // A block written as an open TARGET is rooted at the prelude. The block head of a transparent reference's row
        // read in open mode (blockHeadUnderScope) is wired under the reference instead (Evaluator.OpenStructure:
        // ChildOfInContext(reference, block, ctx)), so it is keyed under the reference's scope, where the value reading
        // of the same row keys it: `L = { … }.Sub` then opens like its named twin (owner decision Q3, 2026-11-14).
        if (expression is Expr.AlgorithmExpr(var block))
            current = new(StaticFactKind.Structure, BodyIn(blockHeadUnderScope ? scope : Keys.Root, block));
        else if (expression is Expr.Resolve(var name))
        {
            var binding = reader.Read(Project(StaticQueryKind.Binding, scope,
                runtimeParameter ? StaticQueryProjection.OpenReferenceHeadBinding : StaticQueryProjection.OpenHeadBinding, name, stratum));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (runtimeParameter && binding.Kind == StaticFactKind.Parameter) return new(StaticFactKind.Runtime);
            if (binding.Kind != StaticFactKind.Declaration) return StaticFact.Missing;
            current = new(StaticFactKind.Structure, BodyIn(binding.Scope!, binding.Property!.Value));
        }
        else return StaticFact.Missing;
        while (steps.TryPop(out var memberName))
        {
            _cancellationToken.ThrowIfCancellationRequested();
            var structure = reader.Read(Project(StaticQueryKind.TargetWalk, current.Scope!, StaticQueryProjection.OpenStructure, stratum: stratum));
            if (structure.IsUnknown) return structure;
            var receiver = structure.Kind == StaticFactKind.Refused ? current.Scope
                : structure.Kind == StaticFactKind.Structure ? structure.Scope : null;
            if (receiver is null) return StaticFact.Missing;
            var members = reader.Read(StaticQueryKey.Members(receiver));
            if (members.IsUnknown) return members;
            var index = (StaticMembers)members.Data!;
            // Written open steps select public members; a transparent reference's own
            // target path selects declared members (Lean openNavigateWith, OD-C).
            if ((runtimeParameter ? index.Declared(memberName) : index.Public(memberName)) is not { } member)
                return runtimeParameter ? StaticFact.No : StaticFact.Missing;
            current = new(StaticFactKind.Structure, BodyIn(receiver, member.Value));
        }
        return current;
    }

    private StaticFact RowTarget(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool open = false)
    {
        if (context.Body is Algorithm.Alias { ResolvedTargetCell.IsPending: true } or Algorithm.Alias { ResolvedStructureCell.IsPending: true }) return StaticFact.Unknown;
        if (WrittenReferenceRow(context) is null) return open ? StaticFact.No : StaticFact.Missing;
        var inputs = NoInputs(context, reader);
        if (inputs.IsUnknown) return inputs;
        if (inputs.Kind == StaticFactKind.No) return open ? StaticFact.No : StaticFact.Missing;
        return WrittenRowTarget(context, stratum, reader, open);
    }

    private StaticFact WrittenRowTarget(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool open = false)
    {
        if (WrittenReferenceRow(context) is not { } expression) return open ? StaticFact.No : StaticFact.Missing;
        if (HasPendingReceiverReturn(context, stratum, reader, direct: open))
            return IsAlgorithmLink(expression) ? new(StaticFactKind.Runtime, context.Key) : open ? StaticFact.No : StaticFact.Missing;
        if (expression is Expr.Param) return new(StaticFactKind.Runtime, context.Key);
        if (open)
        {
            // Evaluator.OpenStructure / Lean openStructure: a row that is no static path, or whose member
            // step misses, is no reference: its own namespace, exactly what the pending arm answers.
            var own = IsAlgorithmLink(expression) ? new StaticFact(StaticFactKind.Runtime, context.Key) : StaticFact.No;
            if (!IsStaticPathRow(context, expression)) return own;
            var path = DirectPath(context.Key, expression, stratum, reader, runtimeParameter: true, blockHeadUnderScope: true);
            return path.Kind == StaticFactKind.No ? own : path;
        }
        if (expression is Expr.Resolve(var name))
        {
            var binding = reader.Read(StaticQueryKey.Binding(context.Key, name, stratum));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (binding.Kind == StaticFactKind.Parameter) return new(StaticFactKind.Runtime, context.Key);
            return binding.Kind == StaticFactKind.Declaration
                ? new(StaticFactKind.Structure, BodyIn(binding.Scope!, binding.Property!.Value)) : StaticFact.Missing;
        }
        if (expression is not Expr.DotCall edge) return StaticFact.Missing;
        var selected = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.MemberSelection,
            stratum: stratum, node: edge));
        if (selected.IsUnknown || selected.Kind == StaticFactKind.Structure) return selected;
        if (edge.UsesDotAlgorithmIntrinsic()) return new(StaticFactKind.Runtime, context.Key);
        if (selected.Kind != StaticFactKind.Runtime) return StaticFact.Missing;
        // OD-B exempts a written path whose receiver is known only at run time: rooted at a parameter, or reaching
        // a runtime-target alias through a declared head (owner decision C2-1, 2026-12-10: `A = R.Inc` with
        // `R = y` is `A = y.Inc`, whatever the member's name). A receiver that is only an unbound name is none.
        var head = MemberPathHead(edge);
        if (head is Expr.Param) return new(StaticFactKind.Runtime, context.Key);
        var root = head is Expr.Resolve resolve
            ? reader.Read(StaticQueryKey.Binding(context.Key, resolve.Name, stratum)) : StaticFact.Missing;
        if (root.HasUnknownSelection) return StaticFact.Unknown;
        if (root.Kind == StaticFactKind.Parameter) return new(StaticFactKind.Runtime, context.Key);
        if (root.Kind != StaticFactKind.Declaration && head is not Expr.AlgorithmExpr) return StaticFact.Missing;
        // A declared head reaches run time only through a runtime-target alias. A receiver return the checks above have
        // not decided yet would make this path a miss instead (the pending arm), so stay undecided until they have.
        return ReceiverReturnDecided(context, stratum, reader) ? new(StaticFactKind.Runtime, context.Key) : StaticFact.Unknown;
    }

    private Expr? WrittenReferenceRow(BodyContext context)
        => context.Body is Algorithm.Alias alias ? alias.Target
            : context.AllowsReferenceFormation && context.Body is Algorithm.User { HasExplicitParameterList: false, ParameterPatterns.Count: 0 } body
                && AstHelpers.WrittenRows(body) is { Count: 1 } rows
                && ReferenceRow(context, rows[0]) is (Expr.Resolve or Expr.Param or Expr.DotCall { Args: null }) and var row
                    ? row : null;

    private StaticFact MemberSelection(StaticScopeKey scope, Expr.DotCall edge, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var receiver = reader.Read(Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.Receiver, stratum: stratum, node: edge.Target));
        if (receiver.IsUnknown) return receiver;
        if (receiver.Kind != StaticFactKind.Structure)
            return new(receiver.Kind == StaticFactKind.Runtime ? StaticFactKind.Runtime : StaticFactKind.Missing);
        var members = reader.Read(StaticQueryKey.Members(receiver.Scope!));
        if (members.IsUnknown) return members;
        return ((StaticMembers)members.Data!).Declared(edge.Name) is { } member
            ? new(StaticFactKind.Structure, BodyIn(receiver.Scope!, member.Value)) : StaticFact.Missing;
    }

    private StaticQueryStep<StaticFact> Cycle(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (HasPendingReceiverReturn(context, stratum, reader)) return StaticQueryStep.Complete(StaticFact.No);
        var target = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.RowTarget, stratum: stratum));
        if (target.IsUnknown)
        {
            // Inferred inputs can prevent alias formation, but cannot create a target cycle. If the written
            // target is already acyclic, both eligibility refinements agree on No. This is an ordinary read:
            // an Unknown guard must never commit a Follow edge (IR-04).
            var possibleTarget = WrittenRowTarget(context, stratum, reader);
            if (possibleTarget.Kind is StaticFactKind.Missing or StaticFactKind.Runtime
                || possibleTarget.Kind == StaticFactKind.Structure
                    && reader.Read(Project(StaticQueryKind.TargetWalk, possibleTarget.Scope!,
                        StaticQueryProjection.TargetCycle, stratum: stratum)).Kind == StaticFactKind.No)
                return StaticQueryStep.Complete(StaticFact.No);
            return StaticQueryStep.Complete(target);
        }
        return target.Kind == StaticFactKind.Structure
            ? reader.Follow(Project(StaticQueryKind.TargetWalk, target.Scope!, StaticQueryProjection.TargetCycle, stratum: stratum))
            : StaticQueryStep.Complete(StaticFact.No);
    }

    /// <summary>
    /// The cycle of first transparent expansions. Each declared edge is the entire successor for this Boolean
    /// question. A pending member and a completed reference step remain distinct in the recipe: only the former
    /// proves a miss after a return. Bare prefixes still transport that calculation's identity.
    /// </summary>
    private StaticQueryStep<StaticFact> ReceiverExpansionCycle(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        var step = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, direct ? StaticQueryProjection.OpenReceiverExpansionStep : StaticQueryProjection.ReceiverExpansionStep, stratum: stratum));
        if (step.IsUnknown) return StaticQueryStep.Complete(step);
        return step.Kind is StaticFactKind.ExpansionPending or StaticFactKind.ExpansionFinal
            ? reader.Follow(Project(StaticQueryKind.TargetWalk, step.Scope!, direct ? StaticQueryProjection.OpenReceiverExpansionCycle : StaticQueryProjection.ReceiverExpansionCycle, stratum: stratum))
            : StaticQueryStep.Complete(StaticFact.No);
    }

    private bool IsExpandable(BodyContext context)
        => context.Body is Algorithm.Alias { IsReference: true } || context.AllowsReferenceFormation && !context.Body.IsModuleRoot && context.Body is Algorithm.User
            { IsWrittenBlock: false, HasExplicitParameterList: false, ParameterPatterns.Count: 0, Output.Count: 1, Properties.Count: 0, Opens.Count: 0 } body
            && ReferenceRow(context, body.Output[0]) is Expr.Resolve or Expr.Param or Expr.DotCall { Args: null };

    private static bool IsAlgorithmLink(Expr expression)
        => expression is Expr.DotCall { Args: null } edge && edge.UsesDotAlgorithmIntrinsic();

    /// <summary>
    /// What a member step of a written reference path reads its member from, past any Grace marker. A marker orders
    /// inferred names and never changes what a path denotes (<see cref="AstHelpers.UnwrapGraceOperand"/>), so a marked path
    /// expands exactly as the unmarked one, also where detection refuses the marker: a walk that stopped at the marker
    /// would miss a pending-member return that <see cref="Receiver"/>, which looks through it, then waits for.
    /// </summary>
    private static Expr StepReceiver(Expr.DotCall step) => step.Target.UnwrapGraceOperand();

    // In the open stratum (direct) the expansions follow direct bindings only, like the open target itself (OD-C).
    private bool HasPendingReceiverReturn(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        // A bare open row has no member to leave pending. A member-bearing predecessor still follows the
        // expansion-cycle equation through this body with its own pending members.
        if (direct && WrittenReferenceRow(context) is Expr.Resolve) return false;
        var cycle = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, direct ? StaticQueryProjection.OpenReceiverExpansionCycle : StaticQueryProjection.ReceiverExpansionCycle, stratum: stratum));
        if (cycle.Kind == StaticFactKind.Refused && reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            direct ? StaticQueryProjection.OpenReceiverExpansionStep : StaticQueryProjection.ReceiverExpansionStep, stratum: stratum)).Kind == StaticFactKind.ExpansionPending)
            return true;
        // S-10 N1: the first-expansion recipe above commits its edge at the first transparent body with members pending,
        // so it misses a return through a later one. The body's own summary decides every walk that ends; only a walk
        // whose summary stays undecided needs the deferred exact walk. A row without members has nothing pending.
        // While the recipe itself is undecided this answer stays the recipe's own (false), as before: a return the recipe
        // proves never creates the summaries, so a ring of first expansions keeps its linear Follow-chain cost.
        if (cycle.IsUnknown || !IsExpandable(context) || WrittenReferenceRow(context) is not Expr.DotCall { Args: null }) return false;
        var own = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            direct ? StaticQueryProjection.OpenReceiverExpansionNav : StaticQueryProjection.ReceiverExpansionNav, stratum: stratum));
        if (own.Kind == StaticFactKind.Refused) return true;
        if (!own.IsUnknown) return false;
        return reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            direct ? StaticQueryProjection.OpenReceiverExpansionVerdict : StaticQueryProjection.ReceiverExpansionVerdict, stratum: stratum)).Kind == StaticFactKind.Yes;
    }

    /// <summary>
    /// Whether <see cref="HasPendingReceiverReturn"/> (not direct) answered from decided facts: its recipe and, where the
    /// recipe leaves the question to them, the body's own summary and exact walk. Its false is otherwise provisional.
    /// </summary>
    private bool ReceiverReturnDecided(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var cycle = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.ReceiverExpansionCycle, stratum: stratum));
        if (cycle.IsUnknown) return false;
        if (cycle.Kind == StaticFactKind.Refused)
        {
            var step = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.ReceiverExpansionStep, stratum: stratum));
            if (step.IsUnknown) return false;
            if (step.Kind == StaticFactKind.ExpansionPending) return true;
        }
        if (!IsExpandable(context) || WrittenReferenceRow(context) is not Expr.DotCall { Args: null }) return true;
        var own = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.ReceiverExpansionNav, stratum: stratum));
        if (!own.IsUnknown) return true;
        return !reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.ReceiverExpansionVerdict, stratum: stratum)).IsUnknown;
    }

    /// <summary>
    /// S-10 N1: where a transparent body's own row leads once its members are consumed, starting from its expansion with
    /// members pending below it: a Structure fact naming the body reached, No (own inputs, a miss, or a head that names no
    /// declaration) or Refused (an expansion inside it never reaches a carrier). Reads bindings, inputs, members and End
    /// facts only, never a receiver-expansion verdict, so it is shared by every walk that crosses the body.
    /// </summary>
    private StaticFact ReceiverExpansionNav(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        if (!IsExpandable(context)) return StaticFact.No;
        var inputs = NoInputs(context, reader);
        if (inputs.IsUnknown) return inputs;
        if (inputs.Kind == StaticFactKind.No) return StaticFact.No;
        // The member path is written source: one charged step and one temporary slot per member, released on every exit.
        using var storage = Resources.Temporary();
        var head = WrittenReferenceRow(context)!;
        var members = new Stack<string>();
        while (head is Expr.DotCall { Args: null } edge)
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            storage.Add(1, _cancellationToken);
            members.Push(edge.Name);
            head = StepReceiver(edge);
        }
        StaticScopeKey target;
        var writtenIdentity = false;
        if (head is Expr.AlgorithmExpr(var block)) { target = BodyIn(context.Key, block); writtenIdentity = true; }
        else if (head is Expr.Resolve(var name))
        {
            var binding = reader.Read(direct ? Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OpenReferenceHeadBinding, name, stratum)
                : StaticQueryKey.Binding(context.Key, name, stratum));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (binding.Kind != StaticFactKind.Declaration) return StaticFact.No;
            target = BodyIn(binding.Scope!, binding.Property!.Value);
        }
        else return StaticFact.No;
        while (members.TryPop(out var memberName))
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            if (!writtenIdentity && IsExpandable(ContextOf(target)))
            {
                var end = reader.Read(Project(StaticQueryKind.TargetWalk, target,
                    direct ? StaticQueryProjection.OpenReceiverExpansionEnd : StaticQueryProjection.ReceiverExpansionEnd, stratum: stratum));
                if (end.Kind != StaticFactKind.Structure) return end;
                target = end.Scope!;
            }
            var fact = reader.Read(StaticQueryKey.Members(target));
            if (fact.IsUnknown) return fact;
            if (((StaticMembers)fact.Data!).Declared(memberName) is not { } member) return StaticFact.No;
            target = BodyIn(target, member.Value);
            writtenIdentity = false;
        }
        return new StaticFact(StaticFactKind.Structure, target);
    }

    /// <summary>
    /// S-10 N1: the carrier reached by expanding a transparent body while members are pending below it: its Nav, then the
    /// Nav of every transparent body it lands on. A path cycle (Refused) is an expansion that never reaches a carrier.
    /// </summary>
    private StaticQueryStep<StaticFact> ReceiverExpansionEnd(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        if (!IsExpandable(context)) return StaticQueryStep.Complete(new StaticFact(StaticFactKind.Structure, context.Key));
        var nav = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            direct ? StaticQueryProjection.OpenReceiverExpansionNav : StaticQueryProjection.ReceiverExpansionNav, stratum: stratum));
        if (nav.Kind != StaticFactKind.Structure) return StaticQueryStep.Complete(nav);
        return IsExpandable(ContextOf(nav.Scope!))
            ? reader.Follow(Project(StaticQueryKind.TargetWalk, nav.Scope!,
                direct ? StaticQueryProjection.OpenReceiverExpansionEnd : StaticQueryProjection.ReceiverExpansionEnd, stratum: stratum))
            : StaticQueryStep.Complete(new StaticFact(StaticFactKind.Structure, nav.Scope!));
    }

    /// <summary>
    /// S-10 N1: the exact receiver expansion of a body whose own summary is undecided, a closure observer (run when
    /// ordinary work is quiescent). It walks the body's row keeping every pending member, crossing decided End facts and
    /// expanding undecided bodies in place. Each in-place expansion is recorded with the number of members pending below
    /// it and stays valid while those members are untouched; reaching a body with a valid record is a pending-member
    /// return, since the walk would repeat forever. A body reached again after members below its expansion were consumed
    /// is no return: `B.M.M.N` with `M = B` is B.N.
    /// <para>Sharing. A Yes proves that no valid record's expansion ever returns below its depth: the walk repeats (or an
    /// End is a path cycle) without consuming a member pending below any of them. Each of those bodies' expansions
    /// therefore never reaches a carrier, a fact of the source and the decided facts read, independent of the walk's
    /// origin. It is remembered per stratum and binding mode, and a later walk that expands such a body in place with
    /// members pending stops there with Yes instead of retraversing the loop (a ring of N member-path bodies is linear,
    /// not N walks of length N). A blocked walk shares its undecided input/binding/member query for every valid record;
    /// every reuse re-reads that query, so it subscribes to refinement and returns Unknown only while it still blocks.
    /// Neither End's Unknown nor a verdict's No is remembered as a conclusive fact.</para>
    /// <para>Accounting. Every member push, record, invalidation and member step is one adapter work unit through the
    /// operation ledger, which also observes cancellation; members and records hold temporary slots released on every
    /// exit; a remembered divergence is one persistent slot and a blocked recipe three per body/mode.</para>
    /// </summary>
    private StaticFact ReceiverExpansionVerdict(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        if (!IsExpandable(context)) return StaticFact.No;
        var own = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            direct ? StaticQueryProjection.OpenReceiverExpansionNav : StaticQueryProjection.ReceiverExpansionNav, stratum: stratum));
        if (own.Kind == StaticFactKind.Refused) return StaticFact.Yes;
        if (!own.IsUnknown) return StaticFact.No;
        // The remembered fact is an expansion's divergence, not this verdict: a row whose last step completes a reference
        // to a divergent body is no pending return (No), so the origin itself is never answered from it.
        var mode = DivergenceMode(stratum, direct);
        if (TryBlockedExpansion(context.Key, mode, reader, out _)) return StaticFact.Unknown;
        using var storage = Resources.Temporary();
        storage.Add(2, _cancellationToken);
        var records = new List<(StaticScopeKey Body, int Depth)> { (context.Key, 0) };
        var recorded = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance) { context.Key };
        var members = new Stack<string>();
        var current = context;
        while (true)
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            var inputKey = NoInputsKey(current);
            var inputs = reader.Read(inputKey);
            if (inputs.IsUnknown) return BlockedOn(records, mode, inputKey);
            if (inputs.Kind == StaticFactKind.No) return StaticFact.No;
            var head = WrittenReferenceRow(current)!;
            while (head is Expr.DotCall { Args: null } edge)
            {
                Resources.Metadata(0, cancellationToken: _cancellationToken);
                storage.Add(1, _cancellationToken);
                members.Push(edge.Name);
                head = StepReceiver(edge);
            }
            StaticScopeKey target;
            var writtenIdentity = false;
            if (head is Expr.AlgorithmExpr(var block)) { target = BodyIn(current.Key, block); writtenIdentity = true; }
            else if (head is Expr.Resolve(var name))
            {
                var bindingKey = direct ? Project(StaticQueryKind.Binding, current.Key, StaticQueryProjection.OpenReferenceHeadBinding, name, stratum)
                    : StaticQueryKey.Binding(current.Key, name, stratum);
                var binding = reader.Read(bindingKey);
                if (binding.HasUnknownSelection) return BlockedOn(records, mode, bindingKey);
                if (binding.Kind != StaticFactKind.Declaration) return StaticFact.No;
                target = BodyIn(binding.Scope!, binding.Property!.Value);
            }
            else return StaticFact.No;
            while (true)
            {
                ReceiverExpansionWalkStepForTesting?.Invoke();
                Resources.Metadata(0, cancellationToken: _cancellationToken);
                if (!writtenIdentity && IsExpandable(ContextOf(target)))
                {
                    // A completed reference step is no pending return.
                    if (members.Count == 0) return StaticFact.No;
                    var end = reader.Read(Project(StaticQueryKind.TargetWalk, target,
                        direct ? StaticQueryProjection.OpenReceiverExpansionEnd : StaticQueryProjection.ReceiverExpansionEnd, stratum: stratum));
                    if (end.Kind == StaticFactKind.Structure) { target = end.Scope!; writtenIdentity = false; continue; }
                    if (end.Kind == StaticFactKind.Refused || end.IsUnknown && (IsKnownDivergent(target, mode) || recorded.Contains(target)))
                        return Diverged(records, mode);
                    if (!end.IsUnknown) return StaticFact.No;
                    if (TryBlockedExpansion(target, mode, reader, out var blocker)) return BlockedOn(records, mode, blocker);
                    storage.Add(2, _cancellationToken);
                    recorded.Add(target);
                    records.Add((target, members.Count));
                    current = ContextOf(target);
                    break;
                }
                if (!members.TryPop(out var memberName)) return StaticFact.No;
                // Valid records are ordered by depth: those whose pending members this pop touched no longer witness a return.
                while (records[^1].Depth > members.Count)
                {
                    Resources.Metadata(0, cancellationToken: _cancellationToken);
                    recorded.Remove(records[^1].Body);
                    records.RemoveAt(records.Count - 1);
                }
                var memberKey = StaticQueryKey.Members(target);
                var fact = reader.Read(memberKey);
                if (fact.IsUnknown) return BlockedOn(records, mode, memberKey);
                if (((StaticMembers)fact.Data!).Declared(memberName) is not { } member) return StaticFact.No;
                target = BodyIn(target, member.Value);
                writtenIdentity = false;
            }
        }
    }

    /// <summary>Test-only: runs before each step of a receiver-expansion verdict walk, so a test can cancel inside it.</summary>
    internal Action? ReceiverExpansionWalkStepForTesting { get; set; }

    // Proved receiver-expansion divergences, one bit per stratum and binding mode: see ReceiverExpansionVerdict.
    private readonly Dictionary<StaticScopeKey, byte> _divergentExpansions = new(ReferenceEqualityComparer.Instance);

    // A blocked expansion is a recipe, never a conclusive fact: decided local guards lead to this still-undecided
    // input/binding/member query before any member below the record is consumed. Re-read it through the reader on
    // every use, subscribing this verdict to its refinement. End's Unknown alone is never memoized as a blocker.
    private readonly Dictionary<(StaticScopeKey Body, byte Mode), StaticQueryKey> _blockedExpansions = [];

    private bool TryBlockedExpansion(StaticScopeKey body, byte mode, StaticQueryReader<StaticQueryKey, StaticFact> reader,
        out StaticQueryKey blocker)
        => _blockedExpansions.TryGetValue((body, mode), out blocker) && reader.Read(blocker).HasUnknownSelection;

    private StaticFact BlockedOn(List<(StaticScopeKey Body, int Depth)> records, byte mode, StaticQueryKey blocker)
    {
        foreach (var (body, _) in records)
        {
            var key = (body, mode);
            Resources.Metadata(_blockedExpansions.ContainsKey(key) ? 0 : 3, cancellationToken: _cancellationToken);
            _blockedExpansions[key] = blocker;
        }
        return StaticFact.Unknown;
    }

    private static byte DivergenceMode(StaticCycleCheck stratum, bool direct) => (byte)(1 << ((int)stratum * 2 + (direct ? 1 : 0)));

    private bool IsKnownDivergent(StaticScopeKey body, byte mode)
        => _divergentExpansions.TryGetValue(body, out var known) && (known & mode) != 0;

    private StaticFact Diverged(List<(StaticScopeKey Body, int Depth)> records, byte mode)
    {
        foreach (var (body, _) in records)
        {
            var known = _divergentExpansions.GetValueOrDefault(body);
            Resources.Metadata(known == 0 ? 1 : 0, cancellationToken: _cancellationToken);
            if ((known & mode) != 0) continue;
            _divergentExpansions[body] = (byte)(known | mode);
        }
        return StaticFact.Yes;
    }

    private StaticFact ReceiverExpansionStep(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool direct = false)
    {
        if (!IsExpandable(context)) return StaticFact.No;
        var noInputs = NoInputs(context, reader);
        if (noInputs.IsUnknown) return noInputs;
        if (noInputs.Kind == StaticFactKind.No) return StaticFact.No;
        var head = WrittenReferenceRow(context)!;
        var members = new Stack<string>();
        while (head is Expr.DotCall { Args: null } edge) { members.Push(edge.Name); head = StepReceiver(edge); }
        StaticScopeKey? target = null;
        var writtenIdentity = false;
        if (head is Expr.AlgorithmExpr(var block)) { target = BodyIn(context.Key, block); writtenIdentity = true; }
        else if (head is Expr.Resolve(var name))
        {
            var binding = reader.Read(direct ? Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.OpenReferenceHeadBinding, name, stratum)
                : StaticQueryKey.Binding(context.Key, name, stratum));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (binding.Kind == StaticFactKind.Declaration) target = BodyIn(binding.Scope!, binding.Property!.Value);
        }
        while (target is not null)
        {
            _cancellationToken.ThrowIfCancellationRequested();
            if (!writtenIdentity && IsExpandable(ContextOf(target)))
                return new(members.Count != 0 ? StaticFactKind.ExpansionPending : StaticFactKind.ExpansionFinal, target);
            if (!members.TryPop(out var memberName)) return StaticFact.No;
            var fact = reader.Read(StaticQueryKey.Members(target));
            if (fact.IsUnknown) return fact;
            if (((StaticMembers)fact.Data!).Declared(memberName) is not { } member) return StaticFact.No;
            target = BodyIn(target, member.Value);
            writtenIdentity = false;
        }
        return StaticFact.No;
    }

    private StaticQueryStep<StaticFact> Structure(BodyContext context, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader, bool open = false)
    {
        // Written braces/declarations/opens are structural boundaries irrespective of the transported callable.
        if (context.Body is Algorithm.Alias { ResolvedTargetCell.IsPending: true } or Algorithm.Alias { ResolvedStructureCell.IsPending: true })
            return StaticQueryStep.Complete(StaticFact.Unknown);
        if (!IsExpandable(context))
            return StaticQueryStep.Complete(new StaticFact(StaticFactKind.Structure, context.Key));
        if (HasPendingReceiverReturn(context, stratum, reader, direct: open))
            return StaticQueryStep.Complete(!open && IsAlgorithmLink(WrittenReferenceRow(context)!)
                ? new StaticFact(StaticFactKind.Runtime, context.Key) : new StaticFact(StaticFactKind.Structure, context.Key));
        if (stratum != StaticCycleCheck.None)
        {
            var lower = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.TargetCycle, stratum: StaticCycleCheck.None));
            var final = stratum == StaticCycleCheck.Formation
                ? reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.TargetCycle, stratum: StaticCycleCheck.Lower)) : StaticFact.No;
            if (lower.Kind == StaticFactKind.Refused || final.Kind == StaticFactKind.Refused)
                return StaticQueryStep.Complete(new StaticFact(StaticFactKind.Structure, context.Key));
            if (lower.IsUnknown || final.IsUnknown) return StaticQueryStep.Complete(StaticFact.Unknown);
        }
        // For a bare open row the immediate target depends only on its own input gate and its direct head's
        // owner walk. Both equations read the same Q6 inputs at every stratum. Share that one row fact;
        // the structure's cycle gates above and its successor below still use the requesting stratum.
        var rowStratum = open && WrittenReferenceRow(context) is Expr.Resolve ? StaticCycleCheck.Formation : stratum;
        var target = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key,
            open ? StaticQueryProjection.OpenRowTarget : StaticQueryProjection.RowTarget, stratum: rowStratum));
        if (target.IsUnknown) return StaticQueryStep.Complete(target);
        if (target.Kind == StaticFactKind.Structure)
            return reader.Follow(open ? Project(StaticQueryKind.TargetWalk, target.Scope!, StaticQueryProjection.OpenStructure, stratum: stratum)
                : StaticQueryKey.TargetWalk(target.Scope!, stratum));
        return StaticQueryStep.Complete(open && target.Kind == StaticFactKind.Missing ? new StaticFact(StaticFactKind.Missing, context.Key)
            : !open && target.Kind == StaticFactKind.Runtime ? target : new StaticFact(StaticFactKind.Structure, context.Key));
    }

    private StaticFact Receiver(StaticScopeKey scope, Expr expression, StaticCycleCheck stratum,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        expression = expression.UnwrapGraceOperand();
        if (expression is Expr.AlgorithmExpr(var block)) return new(StaticFactKind.Structure, BodyIn(scope, block));
        if (expression is Expr.Param) return new(StaticFactKind.Runtime);
        if (expression is Expr.Resolve(var name))
        {
            var binding = reader.Read(StaticQueryKey.Binding(scope, name, stratum));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (binding.Kind is StaticFactKind.Parameter or StaticFactKind.Missing) return new(StaticFactKind.Runtime);
            if (binding.Kind != StaticFactKind.Declaration) return new(StaticFactKind.Failure);
            var body = BodyIn(binding.Scope!, binding.Property!.Value);
            var structure = reader.Read(StaticQueryKey.TargetWalk(body, stratum));
            return structure.Kind == StaticFactKind.Refused ? new(StaticFactKind.Structure, body) : structure;
        }
        if (expression is not Expr.DotCall { Args: null } edge) return new(StaticFactKind.Absent);
        var receiver = reader.Read(Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.Receiver, stratum: stratum, node: edge.Target));
        if (receiver.IsUnknown) return receiver;
        if (receiver.Kind == StaticFactKind.Failure) return receiver;
        if (receiver.Kind != StaticFactKind.Structure) return new(receiver.Kind == StaticFactKind.Runtime ? StaticFactKind.Runtime : StaticFactKind.Absent);
        var members = reader.Read(StaticQueryKey.Members(receiver.Scope!));
        if (members.IsUnknown) return members;
        var index = (StaticMembers)members.Data!;
        if (index.Declared(edge.Name) is not { } member)
            return new(index.IsBranchOnly(edge.Name) ? StaticFactKind.Failure : StaticFactKind.Absent);
        var target = BodyIn(receiver.Scope!, member.Value);
        var reached = reader.Read(StaticQueryKey.TargetWalk(target, stratum));
        return reached.Kind == StaticFactKind.Refused ? new(StaticFactKind.Structure, target) : reached;
    }

    private StaticFact MissSelection(StaticScopeKey scope, Expr.DotCall edge,
        StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var receiver = reader.Read(Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.Receiver, node: edge.Target));
        if (receiver.IsUnknown) return receiver;
        if (receiver.Kind == StaticFactKind.Structure)
        {
            var members = reader.Read(StaticQueryKey.Members(receiver.Scope!));
            if (members.IsUnknown) return members;
            var index = (StaticMembers)members.Data!;
            return new(index.Declared(edge.Name) is not null || index.IsBranchOnly(edge.Name) ? StaticFactKind.Never : StaticFactKind.Always);
        }
        return new(receiver.Kind switch
        {
            StaticFactKind.Failure => StaticFactKind.Never,
            StaticFactKind.Runtime => StaticFactKind.May,
            _ => StaticFactKind.Always,
        });
    }
}
