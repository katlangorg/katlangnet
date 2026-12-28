using System.Collections.Immutable;

namespace KatLang;

internal enum StaticPublicationStage : byte { Detected, Resolved }

/// <summary>
/// The hand-off between the default compiler passes. Query
/// definitions always read admitted raw syntax; detected/resolved views are publications, never new definitions.
/// This facade does not cache a second structural conclusion.
/// </summary>
internal sealed partial class StaticStructureOperation
{
    private sealed class Publication(Algorithm source)
    {
        internal Algorithm Source { get; } = source;
        internal Algorithm? Detected;
        internal Algorithm? Resolved;
    }

    internal sealed record FrozenPublication(Algorithm Source, Algorithm Detected, Algorithm Resolved, AliasStructureCell? StructureCell);

    private readonly Dictionary<StaticScopeKey, Publication> _publications = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Algorithm, Algorithm> _sources = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<StaticScopeKey, AliasStructureCell> _structureCells = new(ReferenceEqualityComparer.Instance);
    private readonly ImmutableDictionary<StaticScopeKey, FrozenPublication> _frozenPublications
        = ImmutableDictionary.Create<StaticScopeKey, FrozenPublication>(ReferenceEqualityComparer.Instance);
    private readonly ImmutableDictionary<Algorithm, Algorithm> _frozenViews
        = ImmutableDictionary.Create<Algorithm, Algorithm>(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Algorithm, Algorithm> _resolvedSources = new(ReferenceEqualityComparer.Instance);
    private readonly ImmutableDictionary<Algorithm, Algorithm> _frozenResolvedSources
        = ImmutableDictionary.Create<Algorithm, Algorithm>(ReferenceEqualityComparer.Instance);
    private readonly Pattern? _unitPattern;
    private HashSet<object>? _suppliedSourceNodes;

    // REGION ALIASES (B3-5★): a context whose body the resolver served from the region another context processed holds the
    // very object that context's processing produced, so its descendants' resolved views are that context's — read through
    // the alias, never published once per PATH of a shared graph (exponential in its depth).
    private Dictionary<StaticScopeKey, StaticScopeKey>? _regionAliases;
    private readonly ImmutableDictionary<StaticScopeKey, StaticScopeKey> _frozenRegionAliases
        = ImmutableDictionary.Create<StaticScopeKey, StaticScopeKey>(ReferenceEqualityComparer.Instance);

    // DETECTED REGION ALIASES: the same law one pass earlier. A context detection served from a processed region (or a supplied
    // name-resolved body already registered in another context) holds that context's detected view, and so does every context
    // below it, read through the alias and never published once per path. Resolution may still process such a context on its
    // own (its region key is not detection's): what it publishes there is its own, over the counterpart's detected view.
    private Dictionary<StaticScopeKey, StaticScopeKey>? _detectedAliases;
    private readonly ImmutableDictionary<StaticScopeKey, StaticScopeKey> _frozenDetectedAliases
        = ImmutableDictionary.Create<StaticScopeKey, StaticScopeKey>(ReferenceEqualityComparer.Instance);
    private Dictionary<StaticScopeKey, StaticScopeKey>? _detectedProcessing;
    private int _detectedProcessingCharged;

    // PROVISIONAL REACHES. Detection processes a branch body that several clauses of one level hold once there, and serves every
    // later clause from its region memo: that clause's context publishes the same detected view, and nothing below it is
    // published. For a completed body resolution aliases such a context itself (_regionAliases). A PROVISIONAL FRAME, a body
    // below a deferred branch's placeholder, keeps nothing of resolution (RetractProvisionalResolutions), so the reach is kept
    // here with the context detection processed, for the completed facts alone: they make every context below it a projection of
    // its counterpart (CompleteLookups), so such a body is no more without facts, or worked out once per path, than it is
    // when its branch materializes.
    private Dictionary<StaticScopeKey, StaticScopeKey>? _provisionalReaches;

    // PROVISIONAL RESOLUTIONS (B2c; owner decision 2026-11-16). Implicit-argument resolution resolves a deferred branch's
    // provisional body in this operation, so that the tree holds its forwardings and the enclosing declarations are
    // classified from them (ImplicitArgumentResolver.ResolveProvisionalBranch). The resolved views that resolution
    // publishes, and the region aliases it adds, exist for the resolution itself — its reach check, its alias targets
    // and its structure cells read them — and for nothing after it: PROVISIONAL FACTS ARE NOT COMPLETED FACTS (B3-2★:
    // a unit that has not materialized publishes no completion). When the run that made them ends
    // (RetractProvisionalResolutions) the operation takes back the two things through which a later reader could be
    // HANDED a provisional view:
    //   - the resolved PUBLICATIONS first made inside a provisional resolution (_provisionalPublications): each such
    //     context keeps its detected view and loses its resolved one, and the source-to-resolved-view entry that
    //     recorded it (_resolvedSources) goes with it;
    //   - the REGION ALIASES recorded inside one (_provisionalRegionAliases), through which a context with no
    //     publication of its own reads another's.
    // It leaves three things, none of which a reader after the run can observe a provisional view through:
    //   - the VIEW-TO-SOURCE entries of the provisional bodies (_sources). That map is keyed BY the view: it tells a
    //     caller that already holds a body which admitted definition it is a view of (the placeholder bodies the tree
    //     holds are such views) and hands a view to no one. Freeze exports the detected and resolved views of the
    //     contexts that still hold a resolved view, and no other entry;
    //   - STRUCTURE CELLS created or completed from a provisional view (_structureCells). A cell is keyed by its
    //     terminal context. Publish, StructureCell and CompletePendingStructureCells read cells only while a run
    //     rewrites, before the retraction; after it Freeze alone reads them, for the contexts that still hold a
    //     resolved view. A retracted context's cell stays reachable only from the aliases of the provisional body
    //     itself, in the tree;
    //   - STATIC-LEDGER CHARGES, cumulative by policy: a limit observes the work that was done.
    // So CompleteLookups finds no resolved view for those contexts and builds a placeholder's facts from its DETECTED
    // view through its provisional channel, and the frozen continuation holds no provisional publication, view, alias
    // or cell: a materialization cannot observe one. This rests on every such context being inside its placeholder —
    // unreachable from outside it — or a block written as an open target inside it, which is keyed at the root level
    // in the placeholder and in the materialized body alike and is why a fresh region key alone would not be enough.
    // The region memo keys the provisional mode, so no reach outside a provisional resolution is ever aliased to a
    // context processed inside one. A block shared across that boundary gets its placeholder source
    // view before admission (ModuleLoader.PlaceholderOpenBlocks), including when the placeholder comes first.
    private List<StaticScopeKey>? _provisionalPublications;
    private List<StaticScopeKey>? _provisionalRegionAliases;
    private int _provisionalResolutions;

    /// <summary>
    /// Opens a PROVISIONAL RESOLUTION: until the returned scope is disposed, every resolved view this operation publishes
    /// and every region alias it records is provisional, and is taken back by <see cref="RetractProvisionalResolutions"/>.
    /// Scopes nest (a provisional body holds no placeholder of its own, but the count costs nothing).
    /// </summary>
    internal ProvisionalResolutionScope EnterProvisionalResolution()
    {
        Queries.EnsureUsable();
        if (_provisionalResolutions++ == 0) MetUndecidedFact = false;
        return new(this);
    }

    internal readonly struct ProvisionalResolutionScope(StaticStructureOperation operation) : IDisposable
    {
        public void Dispose() => operation._provisionalResolutions--;
    }

    /// <summary>
    /// Whether an UNDECIDED static fact, which the caller has just read, is an answer now, rather than a defect: only while a
    /// provisional resolution runs, which then notes it (<see cref="MetUndecidedFact"/>).
    /// <para>WHAT A1 GUARANTEES. A structural fact (a target, an invocation endpoint, a member, an input order) stays
    /// undecided exactly where its derivation passes a body whose own inputs are undecided, because its
    /// implicit-parameter inference is statically self-dependent. A1 refuses every such body, so in an ADMITTED unit every
    /// fact is conclusive, and a consumer that meets an undecided one fails loudly.</para>
    /// <para>WHAT IT DOES NOT COVER. The provisional body of a deferred branch is resolved without being admitted: A1's
    /// refusal of it is withheld with every other verdict of the branch (MOD-10), because the branch may never be selected
    /// and the module it loads may supply the very name that decides the inference. There an undecided fact is the answer an
    /// unresolved name gives: nothing static is known, so the reference stays as detection left it and nothing is lifted,
    /// forwarded or recorded for it (a callee whose selection never settled has no static identity, R1). The branch's
    /// materialization reads the fact again, in an operation of its own, once A1 has judged the loaded body.</para>
    /// </summary>
    private bool UndecidedIsAnAnswer()
    {
        if (_provisionalResolutions == 0) return false;
        MetUndecidedFact = true;
        return true;
    }

    /// <summary>
    /// Whether the provisional resolution in progress met an undecided fact, and so left a reference as written that its
    /// branch's module may decide. Read by <c>ImplicitArgumentResolver.ResolveProvisionalBranch</c>, which records the
    /// undecided bodies on the branch's region.
    /// </summary>
    internal bool MetUndecidedFact { get; private set; }

    /// <summary>
    /// Takes back what the provisional resolutions of the run that is ending published (see the field comment): each
    /// such context keeps its detected view and loses its resolved one (and the source-to-resolved-view entry that
    /// recorded it), and each such region alias is forgotten. Nothing else is taken back: the view-to-source entries,
    /// the structure cells and the ledger charges of those resolutions stay, unobservable for the reasons given there.
    /// Called once the run has completed its own reads of them (pending targets, structure cells, the reach check) and
    /// before the completed lookup facts are built; a run that resolved no deferred branch pays nothing.
    /// </summary>
    internal void RetractProvisionalResolutions()
    {
        Queries.EnsureUsable();
        if (_provisionalResolutions != 0)
            throw new InvalidOperationException("A provisional resolution cannot be retracted while it is in progress.");
        if (_provisionalPublications is { } publications)
        {
            foreach (var scope in publications)
            {
                var publication = _publications[scope];
                if (publication.Resolved is not { } view) continue;
                publication.Resolved = null;
                if (_resolvedSources.TryGetValue(publication.Source, out var recorded) && ReferenceEquals(recorded, view))
                    _resolvedSources.Remove(publication.Source);
            }

            _provisionalPublications = null;
        }

        if (_provisionalRegionAliases is { } aliases)
        {
            foreach (var reach in aliases)
                _regionAliases!.Remove(reach);
            _provisionalRegionAliases = null;
        }
    }

    /// <summary>The bodies of this admission more than one path reaches; null when none is, and for a deferred unit.</summary>
    internal SharedBodyCensus? SharedBodies { get; init; }

    /// <summary>
    /// Admission met two distinct standalone algorithms of one declaration (a host <c>with</c> copy). False for a deferred
    /// unit, whose operation is not admitted this way.
    /// </summary>
    internal bool RepeatsDeclarations { get; init; }

    /// <summary>
    /// Admission met, in the program's own graph, a body that more than one path reaches and that a pass can publish
    /// twice: an ordinary body, which a pass elaborates once per binding region (SHARED-GRAPH-1), or, where the program
    /// holds a host-supplied scope (an algorithm's parent, whose declarations no pass elaborates and the compiled
    /// program keeps as written), any body at all. The prelude's own sharing, which every program meets and no pass
    /// elaborates, does not count, and neither does a loaded module's root that several load sites share: each pass
    /// elaborates a module ONCE, rooted at the prelude, whatever reaches it (Q-31, Q-32). False for a deferred unit.
    /// </summary>
    internal bool SharesProgramBodies
    {
        get => Queries.AdmittedWithSharedBodies;
        init => Queries.AdmittedWithSharedBodies = value;
    }

    /// <summary>
    /// Admission met a deferred placeholder (<see cref="Algorithm.DeferredRegion"/>) that carries the declaration of
    /// another placeholder or of another algorithm of the tree: one raw body a host deferred at two branches, or a raw
    /// body beside a copy of it. Each placeholder's region is materialized by an operation of its own, so two
    /// materializations, or a materialization and that algorithm, can hold the declaration twice
    /// (<see cref="MaterializedElaborations"/>). False for a deferred unit.
    /// </summary>
    internal bool RepeatsDeferredDeclarations { get; init; }

    /// <summary>Admission met a deferred placeholder (<see cref="Algorithm.DeferredRegion"/>). False for a deferred unit.</summary>
    internal bool HoldsDeferredRegions
    {
        get => Queries.AdmittedWithDeferredRegions;
        init => Queries.AdmittedWithDeferredRegions = value;
    }

    /// <summary>The root admission walked; null for an operation that was not admitted by <see cref="StaticStructureAdmission.Create"/>.</summary>
    internal Algorithm? AdmittedRoot { get; init; }

    /// <summary>
    /// Whether what a pass over this operation's tree publishes can hold one declaration more than once, so that the
    /// passes give elaborations their declaration identities (<see cref="FrontEndElaborations"/>): two algorithms of
    /// one declaration (<see cref="RepeatsDeclarations"/>) are elaborated once each; a body of the program that more
    /// than one path reaches (<see cref="SharesProgramBodies"/>) is elaborated once per binding region, or is kept as
    /// written by a host-supplied scope beside its elaboration; a declaration that deferred placeholders carry twice
    /// (<see cref="RepeatsDeferredDeclarations"/>) is elaborated once per region that materializes. Otherwise the
    /// program is a tree of distinct declarations, as a parsed program is, with or without a module loaded twice, and
    /// each has exactly one elaboration per pass, except in the body of a deferred branch, which is elaborated
    /// provisionally and again when it materializes: the passes then identify what they elaborate there and nothing else
    /// (<see cref="ProgramElaborations"/>).
    /// </summary>
    internal bool MayHoldOneDeclarationTwice => RepeatsDeclarations || SharesProgramBodies || RepeatsDeferredDeclarations;

    private bool _conflictingDeclarationsRead;
    private HashSet<DeclarationIdentity>? _conflictingDeclarations;

    /// <summary>
    /// The declarations the admitted tree ALREADY holds in two written forms
    /// (<see cref="WrittenDeclarations.ConflictingDeclarations"/>): the host's own change of a written declaration, which
    /// the passes leave under its one identity, so that admission refuses the compiled program as it refuses the input
    /// wherever the change survives the passes (a member's exposure classification does not:
    /// <see cref="FrontEndElaborations"/>). A deferred placeholder is no occurrence and the raw body it defers is not
    /// read here: no branch is compared before a run selects it, and a change that a branch's body holds is refused by
    /// the run that selects the branch, which compares the body as the host wrote it
    /// (<see cref="WrittenDeclarations.WrittenForms"/>, <see cref="WrittenDeclarations.JoiningBodies"/>).
    /// Null when there is none, which is every tree that does not repeat a declaration. Read once, when a pass first
    /// asks; no other reader of an operation pays for it.
    /// </summary>
    internal IReadOnlySet<DeclarationIdentity>? ConflictingDeclarations
    {
        get
        {
            if (!_conflictingDeclarationsRead)
            {
                if (RepeatsDeclarations && AdmittedRoot is { } root)
                    _conflictingDeclarations = WrittenDeclarations.ConflictingDeclarations(root, Queries.OperationToken);
                _conflictingDeclarationsRead = true;
            }

            return _conflictingDeclarations;
        }
    }

    private MaterializedElaborations? _programElaborations;

    /// <summary>
    /// The elaborations this program's passes and its deferred materializations give an identity of their own
    /// (<see cref="MaterializedElaborations"/>): created when the admitted tree holds a deferred region
    /// (<see cref="HoldsDeferredRegions"/>), whose body every program elaborates more than once, and null otherwise. When
    /// the tree can hold one declaration twice elsewhere (<see cref="MayHoldOneDeclarationTwice"/>) every elaboration is
    /// identified, otherwise those of the deferred branches' bodies only. The passes record into it
    /// (<see cref="NewElaborations"/>), and the program's evaluable elaboration publishes it for the materializations.
    /// </summary>
    internal MaterializedElaborations? ProgramElaborations
        => HoldsDeferredRegions
            ? _programElaborations ??= new(ConflictingDeclarations, deferredBranchesOnly: !MayHoldOneDeclarationTwice)
            : null;

    /// <summary>
    /// The declaration identities of the elaborations of <paramref name="pass"/> (<see cref="FrontEndElaborations"/>);
    /// null when the pass needs none: the tree can hold no declaration twice (<see cref="MayHoldOneDeclarationTwice"/>)
    /// and holds no deferred region. In a program with deferred regions the table also records each identity it gives for
    /// the program's materializations (<see cref="ProgramElaborations"/>).
    /// </summary>
    internal FrontEndElaborations? NewElaborations(ModuleUnitPass pass)
        => ProgramElaborations is { } program ? program.BeginProgramPass(pass, Queries.OperationToken)
            : MayHoldOneDeclarationTwice ? new(ConflictingDeclarations, cancellationToken: Queries.OperationToken)
            : null;

    /// <summary>Admission walked every reachable node of this operation's tree, its prelude included, and met no open list.</summary>
    internal bool AdmittedWithoutOpens { get; init; }

    /// <summary>
    /// Admission walked every reachable node of this operation's tree — source ancestors, loaded modules and the
    /// prelude included — and met a declaration carrying the output-spreading marker
    /// (<see cref="Algorithm.OutputSpread"/>). Only then does implicit-argument resolution ask whether a call is
    /// spread, so a program without markers elaborates exactly as before, read for read. The queries hold the fact
    /// (Q7 orders a marked extension edge's names by it, D1).
    /// </summary>
    internal bool AdmittedWithOutputSpreadMarkers
    {
        get => Queries.AdmittedWithOutputSpreadMarkers;
        init => Queries.AdmittedWithOutputSpreadMarkers = value;
    }

    /// <summary>
    /// D1, the consumer boundary of <see cref="StaticStructureQueries.LoweredReceiver"/>: the marker of the declaration the
    /// receiver call of the written extension edge <paramref name="edge"/> invokes, when the edge is the call
    /// <c>F(R*, args)</c>; null for every other edge. Every fact is final here, and a callee whose selection never
    /// settled has no static identity (R1), so it is not marked.
    /// </summary>
    internal OutputSpreadMarker? LoweredReceiverMarker(StaticScopeKey scope, Expr.DotCall edge)
        => Queries.AdmittedWithOutputSpreadMarkers ? Queries.LoweredReceiver(scope, edge).Marker : null;

    internal StaticStructureOperation(Algorithm root, StaticQueryLimits limits, Algorithm? prelude = null, StaticAstPhase phase = StaticAstPhase.RawSource,
        CancellationToken cancellationToken = default)
    {
        Queries = new(root, limits, prelude, phase, cancellationToken);
        Root = Queries.Root;
        Queries.Resources.Metadata(2, cancellationToken: cancellationToken);
        _publications.Add(Root, new(root));
    }

    private StaticStructureOperation(StaticStructureQueries.Snapshot snapshot, ImmutableDictionary<StaticScopeKey, FrozenPublication> publications,
        ImmutableDictionary<Algorithm, Algorithm> views, ImmutableDictionary<Algorithm, Algorithm> resolvedSources,
        ImmutableDictionary<StaticScopeKey, StaticScopeKey> regionAliases, ImmutableDictionary<StaticScopeKey, StaticScopeKey> detectedAliases,
        StaticScopeKey declaring, Algorithm loadedBody, Pattern pattern, StaticQueryLimits limits, CompletedStaticStructures? completed, long retainedStorageUnits, CancellationToken cancellationToken)
    {
        Queries = new(snapshot, limits, cancellationToken);
        Queries.Resources.Metadata(retainedStorageUnits - snapshot.RetainedStorageUnits, work: 0, cancellationToken: cancellationToken);
        _unitPattern = pattern;
        _frozenPublications = publications;
        _frozenViews = views;
        _frozenResolvedSources = resolvedSources;
        _frozenRegionAliases = regionAliases;
        _frozenDetectedAliases = detectedAliases;
        _completedBase = completed;
        Root = Queries.MaterializedBranchIn(declaring, loadedBody, pattern);
        Queries.Resources.Metadata(2, cancellationToken: cancellationToken);
        _publications.Add(Root, new(loadedBody));
    }

    /// <summary>One standalone scope extension over immutable source facts; this never imports completion eligibility.</summary>
    internal StaticStructureOperation(StaticStructureQueries.Snapshot snapshot, StaticQueryLimits limits,
        StaticScopeKey declaring, Algorithm body, Pattern? pattern, StaticAstPhase phase, object? ownerIdentity,
        CancellationToken cancellationToken = default)
    {
        Queries = new(snapshot, limits, phase, cancellationToken);
        Root = pattern is null ? Queries.BodyIn(declaring, body, ownerIdentity)
            : Queries.BranchBodyIn(declaring, body, pattern, ownerIdentity);
        Queries.RequireInputPhase(Root, phase);
        Queries.Resources.Metadata(2, cancellationToken: cancellationToken);
        _publications.Add(Root, new(body));
    }

    internal StaticStructureQueries Queries { get; }
    internal Algorithm RawBody(Algorithm view) => _sources.GetValueOrDefault(view) ?? _frozenViews.GetValueOrDefault(view) ?? view;
    internal Algorithm? ResolvedSource(Algorithm written)
    {
        var source = RawBody(written);
        return _resolvedSources.GetValueOrDefault(source) ?? _frozenResolvedSources.GetValueOrDefault(source);
    }
    /// <summary>This unit's entry body; Queries.Root remains the original never-called program root.</summary>
    internal StaticScopeKey Root { get; }

    internal StaticStructureContext Context(StaticScopeKey scope) => new(this, scope);

    internal ElaboratedPropertyScope CreatePreludeScope(FrontEndTraversalObservations? observations = null)
    {
        Queries.Observations ??= observations;
        return ElaboratedScopeLookup.CreateScope(Queries.BodyOf(Queries.Keys.Root), observations: observations,
            memberIndexes: new OpenMemberIndexCache(observations), staticContext: Context(Queries.Keys.Root));
    }

    internal StaticScopeKey ContextOf(StaticScopeKey declaring, Algorithm body, Pattern? branchPattern = null)
    {
        Queries.EnsureUsable();
        var source = _sources.GetValueOrDefault(body) ?? _frozenViews.GetValueOrDefault(body) ?? body;
        if (_unitPattern is not null && ReferenceEquals(declaring, Root.Parent) && ReferenceEquals(branchPattern, _unitPattern)
            && ReferenceEquals(source, SourceOf(Root))) return Root;
        if (Queries.Keys.FirstDefinitionIn(declaring, source, branchPattern) is { } original
            && !ReferenceEquals(original, source) && !IsRegisteredDefinition(declaring, source, branchPattern)
            && !IsSuppliedSourceNode(source))
            throw new InvalidOperationException("A changed definition requires a new source admission or an explicitly registered pass view.");
        var key = branchPattern is null ? Queries.BodyIn(declaring, source) : Queries.BranchBodyIn(declaring, source, branchPattern);
        if (_publications.TryGetValue(key, out var publication))
        {
            if (!ReferenceEquals(source, publication.Source))
                throw new InvalidOperationException("A static context cannot replace its admitted source definition.");
        }
        else if (_frozenPublications.TryGetValue(key, out var frozen))
        {
            if (!ReferenceEquals(source, frozen.Source)) throw new InvalidOperationException("A frozen external definition cannot change.");
        }
        else { Queries.Resources.Metadata(2); _publications.Add(key, new(source)); }
        return key;
    }

    private bool IsRegisteredDefinition(StaticScopeKey declaring, Algorithm source, Pattern? pattern)
        => Queries.Keys.KnownDefinitionIn(declaring, source, pattern) is { } key
            && (ReferenceEquals(_publications.GetValueOrDefault(key)?.Source, source)
                || ReferenceEquals(_frozenPublications.GetValueOrDefault(key)?.Source, source));

    private bool IsSuppliedSourceNode(Algorithm body)
    {
        if (_suppliedSourceNodes is null)
        {
            // Membership in the supplied immutable AST is admission provenance, not a structural
            // selection. Only a declaration collision needs this bounded, once-per-unit census.
            _suppliedSourceNodes = new(ReferenceEqualityComparer.Instance);
            var pending = new Stack<object>();
            pending.Push(SourceOf(Root));
            pending.Push(SourceOf(Queries.Keys.Root));
            while (pending.TryPop(out var node))
            {
                Queries.EnsureUsable();
                Queries.Resources.Metadata(0);
                if (!_suppliedSourceNodes.Add(node)) continue;
                Queries.Resources.Metadata(2);
                for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                {
                    Queries.Resources.Metadata(0);
                    pending.Push(child);
                }
            }
        }
        return _suppliedSourceNodes.Contains(body);
    }

    internal Algorithm SourceOf(StaticScopeKey scope)
    {
        Queries.EnsureUsable();
        return Queries.BodyOf(scope);
    }
    internal void RequireDetectedRoot(Algorithm root)
    {
        Queries.EnsureUsable();
        if (!ReferenceEquals(Published(Root, StaticPublicationStage.Detected), root)
            || Published(Root, StaticPublicationStage.Resolved) is not null)
            throw new ArgumentException("Resolution requires this operation's exact, unresolved detected root.", nameof(root));
    }

    internal StaticFact Read(StaticQueryKey key) => Queries.Get(key);

    /// <summary>An intermediate pass copy is a view of an admitted definition, not a new query definition.</summary>
    internal void RegisterView(StaticScopeKey scope, Algorithm body)
    {
        Queries.EnsureUsable();
        var source = SourceOf(scope);
        if (!ReferenceEquals(source, body) && Queries.IsSourceDefinition(body))
            throw new InvalidOperationException("An admitted source definition cannot become another definition's pass view.");
        if (!ReferenceEquals(OpenProviderIdentity.DeclarationOf(source), OpenProviderIdentity.DeclarationOf(body)))
            throw new InvalidOperationException("A static source view must preserve declaration identity.");
        var existing = _sources.GetValueOrDefault(body) ?? _frozenViews.GetValueOrDefault(body);
        if (existing is not null && !ReferenceEquals(existing, source))
            throw new InvalidOperationException("A source view cannot represent two different raw definitions.");
        if (!_sources.ContainsKey(body)) Queries.Resources.Metadata(2);
        _sources[body] = source;
    }

    internal void Publish(StaticScopeKey scope, StaticPublicationStage stage, Algorithm body)
    {
        Queries.EnsureUsable();
        if (_frozenPublications.TryGetValue(scope, out var frozen))
        {
            var published = stage == StaticPublicationStage.Detected ? frozen.Detected : frozen.Resolved;
            if (!ReferenceEquals(body, published)) throw new InvalidOperationException("A completed external publication cannot change.");
            return;
        }
        if (!_publications.TryGetValue(scope, out var publication))
        {
            Queries.Resources.Metadata(2);
            _publications.Add(scope, publication = new(Queries.BodyOf(scope)));
        }
        if (!ReferenceEquals(OpenProviderIdentity.DeclarationOf(publication.Source), OpenProviderIdentity.DeclarationOf(body)))
            throw new InvalidOperationException("A published view must preserve its source declaration identity.");
        if (!ReferenceEquals(publication.Source, body) && Queries.IsSourceDefinition(body))
            throw new InvalidOperationException("An admitted source definition cannot become another definition's publication.");
        ref var slot = ref (stage == StaticPublicationStage.Detected ? ref publication.Detected : ref publication.Resolved);
        if (slot is not null && !ReferenceEquals(slot, body))
            throw new InvalidOperationException("A static context can publish each pass's body only once.");
        if (stage == StaticPublicationStage.Resolved && DetectedView(scope) is null)
            throw new InvalidOperationException("Resolution publication requires the detected view.");
        var existing = _sources.GetValueOrDefault(body) ?? _frozenViews.GetValueOrDefault(body);
        if (existing is not null && !ReferenceEquals(existing, publication.Source))
            throw new InvalidOperationException("A published body cannot represent two different raw sources.");
        if (stage == StaticPublicationStage.Resolved && _provisionalResolutions > 0 && slot is null)
            (_provisionalPublications ??= []).Add(scope);
        slot = body;
        if (!_sources.ContainsKey(body)) Queries.Resources.Metadata(2);
        _sources[body] = publication.Source;
        if (stage == StaticPublicationStage.Resolved && !_resolvedSources.ContainsKey(publication.Source))
        {
            Queries.Resources.Metadata(2);
            _resolvedSources.Add(publication.Source, body);
        }
        if (stage == StaticPublicationStage.Resolved && _structureCells.TryGetValue(scope, out var cell)) cell.Complete(body);
    }

    /// <summary>The view <paramref name="stage"/> published for exactly <paramref name="scope"/> (see <see cref="ResolvedView"/>).</summary>
    internal Algorithm? Published(StaticScopeKey scope, StaticPublicationStage stage)
    {
        Queries.EnsureUsable();
        if (_publications.TryGetValue(scope, out var publication))
            return stage == StaticPublicationStage.Detected ? publication.Detected : publication.Resolved;
        return _frozenPublications.TryGetValue(scope, out var frozen)
            ? stage == StaticPublicationStage.Detected ? frozen.Detected : frozen.Resolved : null;
    }

    /// <summary>
    /// The detected view <paramref name="scope"/> holds: its own publication, else, below a region detection served from
    /// another context (<see cref="AliasDetectedRegion"/>), its counterpart's.
    /// </summary>
    internal Algorithm? DetectedView(StaticScopeKey scope)
    {
        if (Published(scope, StaticPublicationStage.Detected) is { } published) return published;
        var processing = DetectedProcessingContext(scope);
        return ReferenceEquals(processing, scope) ? null : Published(processing, StaticPublicationStage.Detected);
    }

    /// <summary>
    /// Records that <paramref name="reach"/> holds the detected view <paramref name="processed"/> holds: everything below the
    /// reach is read through the alias.
    /// </summary>
    internal void AliasDetectedRegion(StaticScopeKey reach, StaticScopeKey processed)
    {
        Queries.EnsureUsable();
        if (ReferenceEquals(reach, processed) || _frozenDetectedAliases.ContainsKey(reach)) return;
        _detectedAliases ??= new(ReferenceEqualityComparer.Instance);
        if (_detectedAliases.TryAdd(reach, processed)) Queries.Resources.Metadata(2);
        _detectedProcessing?.Clear();
    }

    /// <summary>
    /// Records that a provisional walk served the body at <paramref name="reach"/> from its processing in
    /// <paramref name="processed"/>, another clause of the same level (see the field comment).
    /// </summary>
    internal void RecordProvisionalReach(StaticScopeKey reach, StaticScopeKey processed)
    {
        Queries.EnsureUsable();
        if (ReferenceEquals(reach, processed)) return;
        _provisionalReaches ??= new(ReferenceEqualityComparer.Instance);
        if (_provisionalReaches.TryAdd(reach, processed)) Queries.Resources.Metadata(2);
    }

    /// <summary>
    /// The context whose processing produced what <paramref name="scope"/> holds: the same path below the alias of its nearest
    /// aliased ancestor (or itself), followed to a context no alias applies to. <paramref name="scope"/> itself when none does.
    /// </summary>
    internal StaticScopeKey DetectedProcessingContext(StaticScopeKey scope)
    {
        Queries.EnsureUsable();
        if (_detectedAliases is null && _frozenDetectedAliases.IsEmpty) return scope;
        // One step per level, memoized by context: a context's answer is its parent's answer's child, so a read costs what
        // it has not read yet, never the chain again. An alias is followed to its end: the target of one is a context
        // detection processed or another reach.
        var memo = _detectedProcessing ??= new(ReferenceEqualityComparer.Instance);
        var path = new Stack<StaticScopeKey>();
        for (StaticScopeKey? at = scope; at is not null && !memo.ContainsKey(at); at = at.Parent) path.Push(at);
        while (path.TryPop(out var key))
        {
            // Retained once: a memo refilled after a new alias replaces entries, it does not add storage.
            Queries.Resources.Metadata(memo.Count < _detectedProcessingCharged ? 0 : 2);
            _detectedProcessingCharged = Math.Max(_detectedProcessingCharged, memo.Count + 1);
            var processing = key;
            if (key.Parent is { } parent && !ReferenceEquals(memo[parent], parent)
                && Queries.Keys.KnownDefinitionIn(memo[parent], SourceOf(key), key.BindingRegion) is { } counterpart)
                processing = counterpart;
            while (TryGetDetectedAlias(processing, out var further)) processing = further;
            memo[key] = processing;
        }

        return memo[scope];
    }

    private bool TryGetDetectedAlias(StaticScopeKey reach, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out StaticScopeKey? processed)
        => _detectedAliases is not null && _detectedAliases.TryGetValue(reach, out processed)
            || _frozenDetectedAliases.TryGetValue(reach, out processed);

    /// <summary>
    /// The resolved view a read of <paramref name="scope"/> observes: its own publication, else — below a region the
    /// resolver served from another context's processing (<see cref="AliasResolvedRegion"/>) — that context's
    /// counterpart's (<see cref="RegionCounterpart"/>). A check of what the resolver processed IN a context reads
    /// <see cref="Published"/>.
    /// </summary>
    internal Algorithm? ResolvedView(StaticScopeKey scope)
        => OwnResolvedView(scope)
            ?? (RegionCounterpart(scope) is { } counterpart ? Published(counterpart, StaticPublicationStage.Resolved) : null);

    /// <summary>
    /// What resolution holds for exactly <paramref name="scope"/>: its publication, or a supplied callable alias below a
    /// detected alias, which name-resolved registration resolved once (an alias is its own resolved form).
    /// </summary>
    internal Algorithm? OwnResolvedView(StaticScopeKey scope)
    {
        if (Published(scope, StaticPublicationStage.Resolved) is { } published) return published;
        if (SourceOf(scope) is not Algorithm.Alias) return null;
        var processing = DetectedProcessingContext(scope);
        return ReferenceEquals(processing, scope) ? null : Published(processing, StaticPublicationStage.Resolved);
    }

    /// <summary>
    /// A kept branch may hold an inline open block that an earlier unit already completed at the prelude.
    /// Detection receives its detected view. At the resolver's output the entire block can be installed in
    /// its final form: the inherited open/member facts already name those classified bodies by reference.
    /// Loaded modules use their own pass-by-pass registry.
    /// </summary>
    internal Algorithm? InheritedOpenBlock(Algorithm block, StaticPublicationStage stage)
    {
        Queries.EnsureUsable();
        if (_frozenPublications.IsEmpty || block.IsModuleRoot
            || Queries.Keys.KnownDefinitionIn(Queries.Keys.Root, RawBody(block), null) is not { } key
            || !_frozenPublications.TryGetValue(key, out var publication)) return null;
        if (stage == StaticPublicationStage.Detected) return publication.Detected;
        if (!ReferenceEquals(block, publication.Detected)) return null;
        return _completedBase?.Facts(key)?.Body
            ?? throw new InvalidOperationException("An inherited open block requires its completed lookup facts.");
    }

    /// <summary>
    /// The resolved view an EARLIER operation completed for <paramref name="scope"/> (the frozen continuation a deferred
    /// unit materializes from) — never one this operation published — read like <see cref="ResolvedView"/>.
    /// </summary>
    internal Algorithm? EarlierResolvedView(StaticScopeKey scope)
    {
        Queries.EnsureUsable();
        if (_frozenPublications.TryGetValue(scope, out var frozen))
            return frozen.Resolved;
        // A view THIS operation published is never earlier; a context it merely registered (`ContextOf` keeps an empty
        // slot for every new key) may still lie below a frozen served region, whose counterpart's view is.
        if (_publications.TryGetValue(scope, out var local) && (local.Detected is not null || local.Resolved is not null)
            || _frozenRegionAliases.IsEmpty)
            return null;
        return RegionCounterpart(scope) is { } counterpart && _frozenPublications.TryGetValue(counterpart, out var mapped)
            ? mapped.Resolved : null;
    }

    /// <summary>
    /// Records that the resolver served the region of <paramref name="reach"/> from its processing in
    /// <paramref name="processed"/> (the same processed object, B3-5★): every context below the reach has its counterpart
    /// below the processing context, whose resolved views it observes — never published once per PATH of a shared graph,
    /// which is exponential in its depth.
    /// </summary>
    internal void AliasResolvedRegion(StaticScopeKey reach, StaticScopeKey processed)
    {
        Queries.EnsureUsable();
        if (ReferenceEquals(reach, processed) || _frozenRegionAliases.ContainsKey(reach))
            return;
        _regionAliases ??= new(ReferenceEqualityComparer.Instance);
        if (_regionAliases.TryAdd(reach, processed))
        {
            Queries.Resources.Metadata(2);
            if (_provisionalResolutions > 0)
                (_provisionalRegionAliases ??= []).Add(reach);
        }
    }

    /// <summary>
    /// The directly published context whose resolved views a context without its own observes (<see cref="ResolvedView"/>):
    /// the same path below the processing context of its nearest region-aliased ancestor, followed while that context is
    /// itself unpublished; null when no region alias applies.
    /// </summary>
    internal StaticScopeKey? RegionCounterpart(StaticScopeKey scope)
    {
        Queries.EnsureUsable();
        // Every step consumes a distinct alias of an acyclic map, so the count bounds the chase.
        var remaining = (_regionAliases?.Count ?? 0) + _frozenRegionAliases.Count;
        for (var current = scope; remaining-- > 0 && RegionAliasStep(current) is { } mapped; current = mapped)
        {
            if (Published(mapped, StaticPublicationStage.Resolved) is not null)
                return mapped;
        }

        return null;
    }

    private bool TryGetRegionAlias(StaticScopeKey reach, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out StaticScopeKey? processed)
        => _regionAliases is not null && _regionAliases.TryGetValue(reach, out processed)
            || _frozenRegionAliases.TryGetValue(reach, out processed);

    /// <summary>The same path below the nearest region alias of <paramref name="key"/> or its ancestors; null when none applies.</summary>
    private StaticScopeKey? RegionAliasStep(StaticScopeKey key) => AliasStep(key, TryGetRegionAlias);

    private delegate bool TryGetAlias(StaticScopeKey reach, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out StaticScopeKey? processed);

    private StaticScopeKey? AliasStep(StaticScopeKey key, TryGetAlias tryGetAlias)
    {
        StaticScopeKey? reach = null;
        for (StaticScopeKey? at = key; at is not null; at = at.Parent)
        {
            Queries.Resources.Work();
            if (tryGetAlias(at, out _))
            {
                reach = at;
                break;
            }
        }

        if (reach is null || !tryGetAlias(reach, out var mapped))
            return null;
        if (ReferenceEquals(reach, key))
            return mapped;
        var path = new Stack<StaticScopeKey>();
        for (var at = key; !ReferenceEquals(at, reach); at = at.Parent!)
            path.Push(at);
        while (path.TryPop(out var child))
        {
            Queries.Resources.Work();
            var source = SourceOf(child);
            StaticScopeKey? next;
            // A served context has no definitions of its own below it: they are its counterpart's.
            while ((next = Queries.Keys.KnownDefinitionIn(mapped, source, child.BindingRegion)) is null)
            {
                Queries.Resources.Work();
                if (!tryGetAlias(mapped, out var further)) return null;
                mapped = further;
            }
            mapped = next;
        }

        return mapped;
    }

    /// <summary>
    /// Completes every structure cell still pending once resolution has ended, from the resolved view its context observes
    /// (<see cref="ResolvedView"/>).
    /// </summary>
    internal void CompletePendingStructureCells()
    {
        Queries.EnsureUsable();
        foreach (var (scope, cell) in _structureCells)
        {
            if (cell.IsPending && ResolvedView(scope) is { } body)
                cell.Complete(body);
        }
    }

    /// <summary>
    /// One publication cell per selected terminal context, shared by transparent references. A carrier keeps its own
    /// cell. The raw body in a pending cell is a recipe only; readers must check IsPending before treating it as final.
    /// Null for a scope with no static structure, an undecided one included where that is an answer
    /// (<see cref="UndecidedIsAnAnswer"/>). A reference whose callable target is decided can still have an undecided
    /// structure: where its name is declared twice, the resolver's names keep the last declaration and the structural
    /// members the first.
    /// </summary>
    internal AliasStructureCell? StructureCell(StaticScopeKey scope)
    {
        var structure = Read(StaticQueryKey.TargetWalk(scope, StaticCycleCheck.Formation));
        if (structure.IsUnknown && UndecidedIsAnAnswer()) return null;
        if (structure.IsUnknown) throw new InvalidOperationException("An unresolved structural selection cannot publish a cell.");
        if (structure.Kind != StaticFactKind.Structure) return null;
        if (structure.Scope is not { } terminal) return null;
        if (_frozenPublications.TryGetValue(terminal, out var frozen)) return frozen.StructureCell;
        if (!_structureCells.TryGetValue(terminal, out var cell))
        {
            var resolved = ResolvedView(terminal);
            Queries.Resources.Metadata(2);
            _structureCells.Add(terminal, cell = resolved is null
                ? AliasStructureCell.PendingOn(SourceOf(terminal)) : AliasStructureCell.Of(resolved));
        }
        return cell;
    }

    /// <summary>
    /// Freeze only at an error-free unit boundary. The returned continuation has no eager engine or token. A later
    /// materialization creates an independent engine, preserving finalized external facts and giving changed syntax
    /// a fresh contextual region. Failed units never get a continuation.
    /// </summary>
    internal Continuation Freeze(CancellationToken cancellationToken = default)
    {
        if (Published(Root, StaticPublicationStage.Resolved) is null)
            throw new InvalidOperationException("A deferred continuation requires the unit's completed resolution publication.");
        var snapshot = Queries.Freeze(cancellationToken);
        var publications = _frozenPublications.ToBuilder();
        var views = _frozenViews.ToBuilder();
        var resolvedSources = _frozenResolvedSources.ToBuilder();
        var regionAliases = _frozenRegionAliases.ToBuilder();
        var detectedAliases = _frozenDetectedAliases.ToBuilder();
        if (_detectedAliases is not null)
        {
            foreach (var (reach, processed) in _detectedAliases)
            {
                cancellationToken.ThrowIfCancellationRequested();
                detectedAliases[reach] = processed;
            }
        }

        if (_regionAliases is not null)
        {
            foreach (var (reach, processed) in _regionAliases)
            {
                cancellationToken.ThrowIfCancellationRequested();
                regionAliases[reach] = processed;
            }
        }

        foreach (var (key, publication) in _publications)
        {
            cancellationToken.ThrowIfCancellationRequested();
            Queries.EnsureUsable();
            if (publication is { Resolved: { } resolved } && (publication.Detected ?? DetectedView(key)) is { } detected)
            {
                if (!_structureCells.TryGetValue(key, out var cell)) { Queries.Resources.Metadata(2); _structureCells.Add(key, cell = AliasStructureCell.Of(resolved)); }
                if (cell?.IsPending == true) throw new InvalidOperationException("A completed body retained an unfinished structure publication.");
                Queries.Resources.Metadata(16);
                publications.Add(key, new(publication.Source, detected, resolved, cell));
                views[detected] = publication.Source;
                views[resolved] = publication.Source;
                if (!resolvedSources.ContainsKey(publication.Source)) resolvedSources.Add(publication.Source, resolved);
            }
        }
        cancellationToken.ThrowIfCancellationRequested();
        Queries.EnsureUsable();
        // Sealing completes the producer's immutable facts. An independently cancelled copy can
        // discard its export, but cannot poison that source publication while it is being sealed.
        _completed?.Seal(Queries.OperationToken);
        cancellationToken.ThrowIfCancellationRequested();
        Queries.EnsureUsable();
        return new(snapshot, publications.ToImmutable(), views.ToImmutable(), resolvedSources.ToImmutable(), regionAliases.ToImmutable(), detectedAliases.ToImmutable(), _completed,
            snapshot.RetainedStorageUnits + 16L * publications.Count + 2L * (regionAliases.Count + detectedAliases.Count) + (_completed?.RetainedStorageUnits ?? 0))
        {
            // A deferred unit's calls resolve into the eager tree too, so its operation inherits this admission's fact.
            AdmittedWithOutputSpreadMarkers = AdmittedWithOutputSpreadMarkers,
        };
    }

    internal sealed class Continuation
    {
        private readonly StaticStructureQueries.Snapshot _snapshot;
        private readonly ImmutableDictionary<StaticScopeKey, FrozenPublication> _publications;
        private readonly ImmutableDictionary<Algorithm, Algorithm> _views;
        private readonly ImmutableDictionary<Algorithm, Algorithm> _resolvedSources;
        private readonly ImmutableDictionary<StaticScopeKey, StaticScopeKey> _regionAliases;
        private readonly ImmutableDictionary<StaticScopeKey, StaticScopeKey> _detectedAliases;
        private readonly CompletedStaticStructures? _completed;
        private readonly long _retainedStorageUnits;
        internal Continuation(StaticStructureQueries.Snapshot snapshot, ImmutableDictionary<StaticScopeKey, FrozenPublication> publications,
            ImmutableDictionary<Algorithm, Algorithm> views, ImmutableDictionary<Algorithm, Algorithm> resolvedSources,
            ImmutableDictionary<StaticScopeKey, StaticScopeKey> regionAliases, ImmutableDictionary<StaticScopeKey, StaticScopeKey> detectedAliases,
            CompletedStaticStructures? completed, long retainedStorageUnits)
            => (_snapshot, _publications, _views, _resolvedSources, _regionAliases, _detectedAliases, _completed, _retainedStorageUnits)
                = (snapshot, publications, views, resolvedSources, regionAliases, detectedAliases, completed, retainedStorageUnits);

        /// <summary>An exact classified inline block from the prelude of this successful compilation.</summary>
        internal bool HasClassifiedOpenBlock(Algorithm block)
            => _completed?.Child(_completed.PreludeKey, block) is { } key
                && ReferenceEquals(_completed.Facts(key)?.Body, block);

        internal Algorithm Prelude => _snapshot.Contexts[_snapshot.Keys.Root].Body;

        /// <summary>
        /// Whether the eager admission this continuation froze met a declaration-level output-spreading marker
        /// (<see cref="StaticStructureOperation.AdmittedWithOutputSpreadMarkers"/>).
        /// </summary>
        internal bool AdmittedWithOutputSpreadMarkers { get; init; }

        /// <summary>The deferred unit's operation over a loaded unit that holds no output-spreading marker of its own.</summary>
        internal StaticStructureOperation Materialize(StaticScopeKey declaring, Algorithm loadedBody, Pattern pattern,
            StaticQueryLimits limits, CancellationToken cancellationToken = default)
            => Materialize(declaring, loadedBody, pattern, limits, loadedUnitHasOutputSpreadMarkers: false, cancellationToken);

        /// <summary>
        /// The deferred unit's operation. It examines calls for output spreading when the eager admission met a marker or
        /// the loaded unit itself holds one (<paramref name="loadedUnitHasOutputSpreadMarkers"/>, from its measurement): a
        /// deferred call may resolve to either.
        /// </summary>
        internal StaticStructureOperation Materialize(StaticScopeKey declaring, Algorithm loadedBody, Pattern pattern,
            StaticQueryLimits limits, bool loadedUnitHasOutputSpreadMarkers, CancellationToken cancellationToken = default)
            => new(_snapshot, _publications, _views, _resolvedSources, _regionAliases, _detectedAliases, declaring, loadedBody, pattern, limits, _completed, _retainedStorageUnits, cancellationToken)
            {
                AdmittedWithOutputSpreadMarkers = AdmittedWithOutputSpreadMarkers || loadedUnitHasOutputSpreadMarkers,
            };
    }
}
