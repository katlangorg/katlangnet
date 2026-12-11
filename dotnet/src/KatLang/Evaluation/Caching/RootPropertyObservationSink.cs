namespace KatLang.Evaluation.Caching;

/// <summary>
/// The run-owned recorder behind <see cref="RunOptions.ObservePropertyValues"/> (IV-1/IV-2): it
/// receives every entry the run's <see cref="ZeroArgPropertyPublications"/> law PUBLISHES and keeps,
/// in publication order, those that belong to a source-declared root property of the run's final
/// elaborated root. It never evaluates, charges, renders, or observes cancellation, and it cannot
/// change a publication decision — it is told about one only after the law made it.
/// <para><b>Root membership.</b> A publication is kept when the key's owner is the root itself — the root's
/// declaration token (<see cref="StructuralOwnerIdentity.IsPropertyOwner"/>), so a binding reused under another
/// owner is not mistaken for the root's — and its binding is one of the root's own properties that is
/// <see cref="PropertyExposure.Exported"/> and has a real declaration anchor: a record of that written member
/// (<see cref="PropertyBindingIdentity"/>, THE ONE DECLARATION RULE), looked up by its name, which the root declares
/// once (THE DUPLICATE NAME RULE). The record kept is the root's own. Spanless properties — the hoisted
/// <c>$deconstruct$N</c> source of an assignment deconstruction, host-built nodes — are never
/// kept, and neither is anything nested, imported, or local-only.</para>
/// <para><b>Lifetime.</b> One sink per engine run, created only when observation is requested, and
/// sequential like the cache that calls it. While the run executes it retains only the binding and
/// the published <see cref="ZeroArgPropertyResult"/> — no key, context, budget, or environment.
/// <see cref="Complete"/> turns the records into the public snapshot and releases them.</para>
/// </summary>
internal sealed class RootPropertyObservationSink
{
    // By name: the root's eligible property, and whether it already has a kept publication (duplicate detection).
    private readonly Dictionary<string, (Property Binding, bool Seen)> _eligible = new(StringComparer.Ordinal);
    private readonly DeclarationIdentity? _rootDeclaration;
    private readonly List<(Property Binding, ZeroArgPropertyResult Published)> _records = [];

    internal RootPropertyObservationSink(Algorithm root)
    {
        _rootDeclaration = root.Declaration;
        foreach (var property in root.Properties)
        {
            if (property.Exposure == PropertyExposure.Exported
                && property.FirstDeclarationSpan is { Start.Line: >= 1 }
                && property.Name is { } name)
            {
                _eligible.TryAdd(name, (property, false));
            }
        }
    }

    /// <summary>
    /// Kept publications of a binding that had already been kept once. The root-publication
    /// contract expects zero (an exported root binding has one root-owner key per run); a
    /// nonzero count is an invariant violation that tests surface — the extra record is kept
    /// rather than merged or dropped, so nothing is concealed from the snapshot either.
    /// </summary>
    internal int DuplicateBindingPublications { get; private set; }

    /// <summary>Called by <see cref="ZeroArgPropertyPublications"/> right after it published <paramref name="key"/>.</summary>
    internal void Published(in ZeroArgPropertyCacheKey key, ZeroArgPropertyResult published)
    {
        if (key.BindingIdentity is not Property { Name: { } name } binding
            || !_eligible.TryGetValue(name, out var eligible)
            || !PropertyBindingIdentity.Equal(binding, eligible.Binding)
            || key.OwnerIdentity is not StructuralOwnerIdentity owner
            || !owner.IsPropertyOwner(_rootDeclaration))
        {
            return;
        }

        if (eligible.Seen)
            DuplicateBindingPublications++;
        else
            _eligible[name] = (eligible.Binding, true);

        _records.Add((eligible.Binding, published));
    }

    /// <summary>
    /// Builds the immutable public snapshot of the completed run and releases the raw records.
    /// Called once, after the engine's ordinary outcome projection and its cancellation checks.
    /// <see cref="Evaluator.TrySnapshotValue"/> reads only what the run has completed: a list's
    /// whole or one-level form, or — for a list whose cardinality the run settled — the memoized
    /// successful values of positions it read one by one. If some list was read too little or the
    /// completed data leads around a cycle, the observation is <see cref="PropertyValueStatus.Withheld"/>.
    /// The run-result boundary also withholds any concrete snapshot that contains a call reference.
    /// The snapshot walk and <see cref="Evaluator.ContainsCallReference(Result, Dictionary{Result, bool})"/>
    /// each share one memo across observations. Classification charges nothing and observes no token.
    /// </summary>
    internal PropertyObservations Complete()
    {
        if (_records.Count == 0)
            return PropertyObservations.Empty;

        // One memo each for the whole snapshot: roots sharing a large graph walk and scan it once,
        // not once each, and share its snapshot.
        var completed = new Dictionary<Result, bool>(ReferenceEqualityComparer.Instance);
        Dictionary<Result, Result?>? snapshots = null;
        var observations = new PropertyValueObservation[_records.Count];
        for (var i = 0; i < observations.Length; i++)
        {
            var (binding, published) = _records[i];
            var available = Evaluator.TrySnapshotValue(published.Value, ref snapshots, out var snapshot)
                && !Evaluator.ContainsCallReference(snapshot, completed);
            observations[i] = new PropertyValueObservation(
                binding.Name,
                binding.FirstDeclarationSpan!.Value,
                available ? PropertyValueStatus.Available : PropertyValueStatus.Withheld,
                available ? snapshot : null,
                published.EmittedCount);
        }

        _records.Clear();
        _records.TrimExcess();
        return new PropertyObservations(observations);
    }
}
