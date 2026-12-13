using System.Collections.Frozen;
using System.Collections.Immutable;

namespace KatLang;

internal sealed partial class StaticStructureOperation
{
    private CompletedStaticStructures? _completed;
    private CompletedStaticStructures? _completedBase;

    /// <summary>The identity a selection of <paramref name="key"/> carries: its declaration in its declaring owners.</summary>
    private OpenProviderIdentity DeclaredIdentityOf(StaticScopeKey key)
        => OpenProviderIdentity.DeclaredIn(SourceOf(key), OwnersOf(key.Parent ?? Queries.Keys.Root));

    /// <summary>Projects completed local views, including erroneous resolved trees, without freezing a successful unit.</summary>
    internal void CompleteLookups(Algorithm root)
    {
        Queries.EnsureUsable();
        if (_completed is not null) return;
        var graph = new CompletedStaticStructures(Queries.Keys.Root, _completedBase, Queries.Resources);
        var pending = new Queue<StaticScopeKey>();
        var seen = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance);
        var prelude = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance) { Queries.Keys.Root };
        // A UNIT COMPLETES THE FACTS OF EVERY CONTEXT IT PUBLISHED ITSELF. A materialized unit's table starts from the
        // publication it inherits (_completedBase), and an inherited entry stands for a context this operation did not
        // publish. One key can name a context in BOTH: the module loader keeps a load-free branch of a clause family by
        // reference (ModuleLoader.DeferOrKeepBranches), so below such a branch a loaded body is the very object graph the
        // inherited operation admitted below the unit's placeholder; a static key is per source object under its parent,
        // and a block written as an open target is keyed at the prelude wherever it is written, so that block and
        // every context below it have ONE key in the inherited publication and in the unit. The inherited entry there
        // is the placeholder's, with no body (its provisional resolution was retracted, RetractProvisionalResolutions);
        // the unit resolved the context itself. So facts are built for a key the table has none for, as before, and
        // also for a key whose inherited entry has NO BODY and for which THIS operation published a resolved view. An
        // inherited entry that has a body is never rebuilt, and neither is a context this operation did not resolve;
        // an operation that inherits nothing (every eager program) decides exactly as before; an entry this
        // compilation built itself is in `seen` and is never built twice; and the question is asked only of the keys
        // this operation names, never of the inherited table. The unit's entry overrides the inherited one in the
        // unit's own layer (CompletedStaticStructures.Add); the inherited publication keeps saying what it knows.
        bool NeedsFacts(StaticScopeKey at)
            => graph.Facts(at) is not { } known
                || known.Body is null && _completedBase is not null
                    && _publications.TryGetValue(at, out var own) && own.Resolved is not null;
        void Include(StaticScopeKey key)
        {
            var chain = new Stack<StaticScopeKey>();
            for (var at = key; NeedsFacts(at) && seen.Add(at); at = at.Parent!)
            {
                chain.Push(at);
                if (at.Parent is null) break;
            }
            while (chain.TryPop(out var next)) pending.Enqueue(next);
        }
        Include(Queries.Keys.Root);
        // B3-5★ REGION REACHES: every context this resolution served from another context's processing of the same region,
        // with both declaring identities. A reach's own facts are built like any published context's; every context below
        // it is a PROJECTION of its counterpart (CompletedStaticStructures), adopted once every published context's facts
        // exist — never built, nor its members walked, once per path of a shared graph. A context below a reach that has no
        // counterpart definition (the processing context's region never named it) stays unavailable.
        graph.SuspendProjection();
        if (_regionAliases is not null)
            foreach (var (reach, processed) in _regionAliases) AddReach(reach, processed);
        // Include registers query contexts, not publications; do not copy the whole key set.
        foreach (var key in _publications.Keys) { Queries.EnsureUsable(); Queries.Resources.Metadata(0); Include(key); }
        var built = new List<StaticScopeKey>();
        // This compilation's own keys below reaches, each paired with its counterpart DEFINITION by DEFINITION (as
        // RegionAliasStep maps them): definitions sharing one declaration stay apart.
        var belowReaches = new List<(StaticScopeKey Key, StaticScopeKey Counterpart)>();
        var belowReach = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance);
        var counterparts = new Dictionary<StaticScopeKey, StaticScopeKey>(ReferenceEqualityComparer.Instance);
        // Every view below carries the same immutable publication of this graph (no entry), not one copy per body.
        var publication = new CompletedStructurePublication(graph);
        while (pending.TryDequeue(out var key))
        {
            Queries.EnsureUsable();
            var source = SourceOf(key);
            var view = OwnResolvedView(key) ?? (prelude.Contains(key) || source is Algorithm.Builtin ? source : null);
            if (view is null && key.Parent is { } owner && (belowReach.Contains(owner) || graph.IsReach(owner)))
            {
                Queries.Resources.Metadata(2);
                belowReach.Add(key);
                if ((counterparts.TryGetValue(owner, out var counterpartOwner) || TryGetRegionAlias(owner, out counterpartOwner)
                        || _provisionalReaches is not null && _provisionalReaches.TryGetValue(owner, out counterpartOwner))
                    && Queries.Keys.KnownDefinitionIn(counterpartOwner, source, key.BindingRegion) is { } counterpart)
                {
                    counterparts.Add(key, counterpart);
                    belowReaches.Add((key, counterpart));
                    Include(counterpart);
                }
                continue;
            }
            var detected = DetectedView(key);
            var provisional = view is null && detected is Algorithm.User or Algorithm.Conditional
                && (source.DeferredRegion is not null || key.Parent is { } parent && graph.Facts(parent)?.IsProvisional == true);
            // Include queues parents before their children. Register a provisional reach here, before any child can
            // ask about its parent, using the same classification as the facts themselves. This avoids walking the
            // enclosing chain again for each reach and excludes blocks rooted at the prelude by an inline open.
            if (provisional && _provisionalReaches is not null && _provisionalReaches.TryGetValue(key, out var processed))
                AddReach(key, processed);
            var lexicalView = view ?? (provisional ? detected : null);
            // Prelude/host registry objects can outlive a compilation. Never give them a back-reference to its tree.
            if (view is not null && !prelude.Contains(key) && view is not Algorithm.Builtin)
                CompletedStaticStructures.Attach(view, publication);
            var ready = view is not null && view is not Algorithm.Alias { ResolvedTargetCell.IsPending: true }
                && view is not Algorithm.Alias { ResolvedStructureCell.IsPending: true };
            Queries.Resources.Metadata(8);
            var members = new Dictionary<string, StaticScopeKey>(StringComparer.Ordinal);
            var writtenParameters = Queries.WrittenParametersOf(key);
            Queries.Resources.Metadata(4L * writtenParameters.Count, 1L + writtenParameters.Count);
            var parameters = new HashSet<string>(writtenParameters, StringComparer.Ordinal);
            if (lexicalView is Algorithm.User user)
            {
                // A name set: shared host pattern nodes are expanded once (SHARED-DAG RULE); for a tree
                // the captures, their count and the per-capture checkpoints are exactly the flatten's.
                // Charged before the list is built, as before.
                Queries.Resources.Metadata(4L * ParameterPattern.CountCapturesExpandingSharedNodesOnce(user.NameResolutionParameterPatterns));
                foreach (var parameter in ParameterPattern.CapturesExpandingSharedNodesOnce(user.NameResolutionParameterPatterns))
                { Queries.EnsureUsable(); Queries.Resources.Metadata(0); parameters.Add(parameter.Name); }
            }
            var receiver = CompletedStaticStructures.Selection.Unavailable;
            var open = CompletedStaticStructures.Selection.Unavailable;
            CompletedStaticStructures.Selection? requirementReceiver = null, requirementOpen = null;
            var providers = new List<CompletedStaticStructures.Selection>();
            if (ready || provisional)
            {
                var q4 = (StaticMembers)Read(StaticQueryKey.Members(key)).Data!;
                foreach (var property in lexicalView!.Properties)
                {
                    Queries.EnsureUsable();
                    Queries.Resources.Metadata(2);
                    var written = q4.Declared(property.Name!);
                    if (written is null) continue;
                    var child = ContextOf(key, property.Value);
                    if (property.Name is not null) members.TryAdd(property.Name, child);
                    if (prelude.Contains(key)) prelude.Add(child);
                    Include(child);
                }
            }
            if (ready)
            {
                receiver = open = Select(new(StaticFactKind.Structure, key));
                if (view is Algorithm.Alias { IsReference: true })
                {
                    receiver = Select(SelectedLinkClass(Read(StaticQueryKey.TargetWalk(key, StaticCycleCheck.Formation))));
                    open = Select(CompletedMiss(SelectedLinkClass(Read(StaticQueryKey.Project(StaticQueryKind.TargetWalk, key,
                        StaticQueryProjection.OpenStructure, stratum: StaticCycleCheck.Formation)))));
                }
            }
            if (provisional)
            {
                // The source equations can know a namespace without a successful body publication.
                // Keep these answers exclusively for Q8's provisional capture projection.
                Queries.Resources.Metadata(2);
                requirementReceiver = Select(Read(StaticQueryKey.TargetWalk(key, StaticCycleCheck.Formation)));
                requirementOpen = Select(Read(StaticQueryKey.Project(StaticQueryKind.TargetWalk, key,
                    StaticQueryProjection.OpenStructure, stratum: StaticCycleCheck.Formation)));
            }
            if (ready || provisional)
                foreach (var written in SourceOf(key).Opens)
                {
                    Queries.EnsureUsable();
                    Queries.Resources.Metadata(2);
                    var offered = Read(StaticQueryKey.Project(StaticQueryKind.OpenProviders, key,
                        StaticQueryProjection.OpenTarget, stratum: StaticCycleCheck.Formation, node: written));
                    var completedMiss = CompletedMiss(offered);
                    providers.Add(offered.Data is StaticScopeKey[] { Length: 1 } keys
                        ? Select(new(StaticFactKind.Structure, keys[0]))
                        : offered.IsUnknown ? CompletedStaticStructures.Selection.Unavailable
                        : completedMiss.Kind == StaticFactKind.Structure ? Select(completedMiss) : new(StaticFactKind.Missing));
                }
            graph.Add(key, new(ready ? view : null, receiver, open, CompletedStaticStructures.BodyFacts.FreezeMembers(members),
                CompletedStaticStructures.BodyFacts.FreezeParameters(parameters), providers.ToImmutableArray(), IsProvisional: provisional,
                RequirementReceiver: requirementReceiver, RequirementOpen: requirementOpen));
            built.Add(key);
        }
        // Every published context's facts exist: the contexts below reaches (parents first) become their projections.
        graph.AdoptBelowReaches(belowReaches);
        // An exact terminal may have no completed view (for example a Q8 depth-limited body). Preserve unavailable
        // knowledge, rather than exporting its written body or treating it as a successful publication.
        foreach (var key in built)
        {
            Queries.EnsureUsable();
            Queries.Resources.Metadata(2);
            var facts = graph.Facts(key)!;
            // A provisional deferred region has no resolved view. Preserve Q2's conclusive name
            // presence separately; it is neither a provider publication nor a member identity.
            ImmutableHashSet<string>? unavailableNames = null;
            ImmutableHashSet<string>? ambiguousNames = null;
            if (facts.Body is null && SourceOf(key).Opens.Count > 0)
            {
                var names = new HashSet<string>(StringComparer.Ordinal);
                var providersSeen = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance);
                foreach (var expression in SourceOf(key).Opens)
                {
                    var offered = Read(StaticQueryKey.Project(StaticQueryKind.OpenProviders, key,
                        StaticQueryProjection.OpenTarget, stratum: StaticCycleCheck.Formation, node: expression));
                    if (offered.Data is not StaticScopeKey[] targets) continue;
                    foreach (var target in targets)
                        if (providersSeen.Add(target))
                            foreach (var property in ((StaticMembers)Read(StaticQueryKey.Members(target)).Data!).PublicProperties)
                            {
                                Queries.Resources.Metadata(0);
                                if (names.Add(property.Name)) Queries.Resources.Metadata(2);
                            }
                }
                foreach (var name in names)
                {
                    var presence = Read(StaticQueryKey.Project(StaticQueryKind.Binding, key,
                        StaticQueryProjection.OpenMatches, name, StaticCycleCheck.Formation,
                        offset: 0, length: SourceOf(key).Opens.Count));
                    if (presence is { Kind: StaticFactKind.OpenMatch, Data: StaticOpenMatch { Provider: not null } })
                        unavailableNames = (unavailableNames ?? ImmutableHashSet.Create<string>(StringComparer.Ordinal)).Add(name);
                    else if (presence.Kind == StaticFactKind.Ambiguous)
                        ambiguousNames = (ambiguousNames ?? ImmutableHashSet.Create<string>(StringComparer.Ordinal)).Add(name);
                }
            }
            var receiverEligible = Eligible(facts.Receiver);
            var openEligible = Eligible(facts.Open);
            var providersEligible = facts.Providers.IsEmpty ? facts.Providers : facts.Providers.Select(Eligible).ToImmutableArray();
            // The common context stays exactly as built; the provider list above is the one structure a copy would rewrite.
            if (unavailableNames is null && ambiguousNames is null && receiverEligible == facts.Receiver && openEligible == facts.Open
                && (facts.Providers.IsEmpty || facts.Providers.SequenceEqual(providersEligible)))
                continue;
            graph.Add(key, facts with { Receiver = receiverEligible, Open = openEligible, Providers = providersEligible,
                UnavailableOpenNames = unavailableNames, AmbiguousOpenNames = ambiguousNames });
        }
        // Registry-owned builtin objects never retain a per-program graph; their exposure is already final.
        if (root is Algorithm.Builtin)
        {
            graph.Seal();
            _completed = graph;
            return;
        }
        CompletedStaticStructures.Attach(root, new(graph, Root));
        if (graph.Facts(Root)?.Body is not null) graph.Retarget(Root, root);
        _completed = graph;

        void AddReach(StaticScopeKey reach, StaticScopeKey processed)
        {
            Queries.EnsureUsable();
            // Both declaring chains are built here and retained with the reach: charged by their length first (a key's
            // chain holds its declaration and one per enclosing level).
            var chain = 2L + reach.Depth + processed.Depth;
            Queries.Resources.Metadata((chain + 7) / 8, chain);
            graph.AddReach(reach, processed, DeclaredIdentityOf(reach), DeclaredIdentityOf(processed));
        }

        // The Q8 COMPLETION of a Q3 source answer (B3-5★): Q3 reads an `.Algorithm` link as the runtime recipe it is before
        // Q8 decides its class, and keeps reading it so (its definitions are never overwritten); a link the selection made
        // a CALCULATION — its resolved body declares a parameter — is its own structure, so what reaches it completes there.
        StaticFact SelectedLinkClass(StaticFact fact)
            => fact is { Kind: StaticFactKind.Runtime, Scope: { } link }
                && ResolvedView(link) is Algorithm.User { ParameterPatterns.Count: > 0 }
                    ? new StaticFact(StaticFactKind.Structure, link) : fact;

        // THE COMPLETION OF A Q2 MISS (S-10 F3): before selection Q2 cannot tell whether a row whose static head
        // no direct lookup provides is a reference; once its body is resolved, a body that is no reference is its
        // own namespace (Evaluator.OpenStructure, Lean openStructure: every non-alias is itself).
        StaticFact CompletedMiss(StaticFact fact)
            => fact is { Kind: StaticFactKind.Missing or StaticFactKind.Providers, Scope: { } terminal }
                && ResolvedView(terminal) is { } and not Algorithm.Alias { IsReference: true }
                    ? new StaticFact(StaticFactKind.Structure, terminal) : fact;
        CompletedStaticStructures.Selection Select(StaticFact fact)
        {
            if (fact.Scope is { } selected) Include(selected);
            return new(fact.Kind, fact.Scope, fact.Scope is { } selectedScope ? DeclaredIdentityOf(selectedScope) : null);
        }
        CompletedStaticStructures.Selection Eligible(CompletedStaticStructures.Selection selection)
            => selection is { Kind: StaticFactKind.Structure, Target: { } target }
                && graph.Facts(target) is not { Body: not null } and not { IsProvisional: true }
                ? CompletedStaticStructures.Selection.Unavailable : selection;
    }
}
