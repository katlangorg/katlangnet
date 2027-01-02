using System.Runtime.CompilerServices;

namespace KatLang;

internal readonly record struct OwnerQualifiedParameter(string Name, Algorithm? Owner)
{
    private sealed record Identity(long Value);
    private static long _nextIdentity;
    private static readonly ConditionalWeakTable<Algorithm, Identity> Identities = new();
    internal static long OwnerKey(Algorithm owner) => Identities.GetValue(owner, static _ => new(Interlocked.Increment(ref _nextIdentity))).Value;
    internal string ContentKey => $"{(Owner is null ? 0 : OwnerKey(Owner))}:{Name.Length}:{Name}";

    /// <summary>
    /// <see cref="ContentKey"/> with the process-wide owner id written as the one character <c>#</c>. Observation
    /// only (<see cref="FrontEndTraversalObservations.SummaryKeyCharacters"/>): it is no identity, since owners share it.
    /// </summary>
    internal string IdFreeContentKey => $"{(Owner is null ? "0" : "#")}:{Name.Length}:{Name}";

    public bool Equals(OwnerQualifiedParameter other) => Name == other.Name && ReferenceEquals(Owner, other.Owner);
    public override int GetHashCode() => HashCode.Combine(Name, Owner is null ? 0 : RuntimeHelpers.GetHashCode(Owner));
}

internal sealed record PropertyDependencySummaryNode(
    int PropertyIndex,
    IReadOnlyList<int> SummarySiblingDependencyIndices,
    IReadOnlyList<string> SummaryVisiblePropertyDependencyNames,
    IReadOnlyList<string> RequiredAncestorOwnedParameterNames,
    IReadOnlyList<(string Key, PendingReference Reference)> ReferenceInputs,
    IReadOnlyList<OwnerQualifiedParameter> OwnerQualifiedParameters)
{
    public IEnumerable<PendingReference> PendingReferences => ReferenceInputs.Select(static input => input.Reference);
}

/// <summary>
/// A member path in a summary seed. A raw path contains only its spelling and can be shared by argument
/// bundles across owner contexts. A <see cref="PendingReference"/> has already been anchored by its writer.
/// Equality compares the length-prefixed resolution key and the exact bound owners for the member fixed point.
/// </summary>
internal class SummaryReference : IEquatable<SummaryReference>
{
    internal SummaryReference(string head, IReadOnlyList<string> members, IReadOnlyList<Algorithm>? boundOwners = null)
        : this(head, members, boundOwners, string.Empty) { }

    private protected SummaryReference(string head, IReadOnlyList<string> members, IReadOnlyList<Algorithm>? boundOwners,
        string originKey)
    {
        Head = head;
        Members = members;
        BoundOwners = boundOwners ?? [];
        ResolutionKey = KeyParts([originKey, head, KeyParts(members)]);
        var boundKey = string.Join(",", BoundOwners.Select(OwnerQualifiedParameter.OwnerKey).Order());
        ContentKey = KeyParts([ResolutionKey, boundKey]);
    }

    public string Head { get; }
    public IReadOnlyList<string> Members { get; }
    public IReadOnlyList<Algorithm> BoundOwners { get; }
    internal string ContentKey { get; }
    internal string ResolutionKey { get; }

    // The level visited inputs in ordinal order of the decimal length prefix, including its colon.
    // That length included two characters for the former field. Preserve the traversal at digit
    // boundaries (e.g. 98 used to sort as "100:") without putting that field in any key.
    internal string LevelOrderPrefix => $"{ResolutionKey.Length + 2}:";

    internal PendingReference At(CompletedStructureContext origin)
        => this as PendingReference ?? new PendingReference(Head, Members, origin, BoundOwners);

    // The observation counts key characters with each process-wide id replaced by one character.
    private protected virtual string IdFreeOriginKey => string.Empty;
    internal string IdFreeContentKey => KeyParts([
        KeyParts([IdFreeOriginKey, Head, KeyParts(Members)]),
        string.Join(",", BoundOwners.Select(static _ => "#"))]);

    /// <summary>
    /// The decimal width of the widest PROCESS-WIDE id a key can hold (<see cref="long.MaxValue"/> has 19 digits): an
    /// owner's <see cref="OwnerQualifiedParameter.OwnerKey"/> and a completed origin's requirement identity are positive
    /// <see cref="long"/> counters, which grow with every id the process has issued, whatever the program.
    /// </summary>
    internal const int StableIdWidth = 19;

    /// <summary>
    /// The length <see cref="ContentKey"/> has with every process-wide id in it written at <see cref="StableIdWidth"/>
    /// digits, from the reference's structure alone: the same in every process, however many ids were issued before,
    /// and never shorter than the key itself (the settlement share's admission weight,
    /// <c>PropertyExposureResolver.SettlementShare.Key</c>). Builds no text.
    /// </summary>
    internal long StableContentKeyLength
    {
        get
        {
            long members = 0;
            foreach (var member in Members)
                members += PartLength(member.Length);
            var resolution = PartLength(StableOriginKeyLength) + PartLength(Head.Length) + PartLength(members);
            return PartLength(resolution) + PartLength(StableBoundOwnersKeyLength(BoundOwners.Count));
        }
    }

    /// <summary>The length of the comma-separated ids of <paramref name="owners"/> owners, each at <see cref="StableIdWidth"/> digits.</summary>
    internal static long StableBoundOwnersKeyLength(int owners) => owners == 0 ? 0 : (long)owners * (StableIdWidth + 1) - 1;

    // The origin part's length with its id at StableIdWidth digits (none here).
    private protected virtual int StableOriginKeyLength => 0;

    // The length KeyParts gives one part of `length` characters: its decimal length, a colon, the part.
    private static long PartLength(long length)
    {
        var digits = 1;
        for (var rest = length; rest >= 10; rest /= 10)
            digits++;
        return digits + 1 + length;
    }

    internal static string KeyParts(IEnumerable<string> parts)
        => string.Concat(parts.Select(static part => $"{part.Length}:{part}"));

    internal virtual SummaryReference WithBoundOwners(IReadOnlyList<Algorithm> owners) => new(Head, Members, owners);

    public SummaryReference BoundBy(Algorithm owner)
        => BoundOwners.Any(a => ReferenceEquals(a, owner)) ? this : WithBoundOwners([.. BoundOwners, owner]);

    public bool Equals(SummaryReference? other) => other is not null && ContentKey == other.ContentKey;
    public override bool Equals(object? obj) => Equals(obj as SummaryReference);
    public override int GetHashCode() => ContentKey.GetHashCode(StringComparison.Ordinal);
}

/// <summary>
/// A requirement of the completed context that wrote it. Settlement resolves its head by the owning level's
/// lexical lookup and open-provider rules and charges the selected members. Every graph input and every
/// reference in an expanded seed has this form.
/// </summary>
internal sealed class PendingReference(string head, IReadOnlyList<string> members, CompletedStructureContext origin,
    IReadOnlyList<Algorithm>? boundOwners = null, bool openPath = false, PendingSelection selection = PendingSelection.Lexical)
    : SummaryReference(head, members, boundOwners, OriginKey(origin.Identity.ToString(), openPath, selection))
{
    internal CompletedStructureContext Origin { get; } = origin;
    internal bool OpenPath { get; } = openPath;
    internal PendingSelection Selection { get; } = selection;
    internal bool IsBareLexicalName => !OpenPath && Selection == PendingSelection.Lexical && Members.Count == 0;

    private static string OriginKey(string identity, bool openPath, PendingSelection selection)
        => selection == PendingSelection.Lexical ? $"completed:{identity}:{openPath}" : $"completed:{identity}:{openPath}:{selection}";

    private protected override string IdFreeOriginKey => OriginKey("#", OpenPath, Selection);

    // OriginKey's length with the identity at StableIdWidth digits, per open-path flag and selection (values 0, 1, …):
    // rendered once, by OriginKey itself, so it follows the key's own layout.
    private static readonly int Selections = Enum.GetValues<PendingSelection>().Length;
    private static readonly int[] StableOriginKeyLengths =
        [.. from openPath in new[] { false, true }
            from selection in Enum.GetValues<PendingSelection>()
            select OriginKey(new string('0', StableIdWidth), openPath, selection).Length];

    private protected override int StableOriginKeyLength => StableOriginKeyLengths[(OpenPath ? Selections : 0) + (int)Selection];

    internal override SummaryReference WithBoundOwners(IReadOnlyList<Algorithm> owners)
        => new PendingReference(Head, Members, Origin, owners, OpenPath, Selection);
}

/// <summary>
/// What a <see cref="PendingReference"/>'s head denotes. Each kind is one evaluator selection route the exposure
/// pass charges exactly (owner decision 2026-11-13: a reader is charged the access checks and value reads the
/// evaluator performs on static selections, and nothing else).
/// </summary>
internal enum PendingSelection
{
    /// <summary>A name looked up from the origin: the owner walk, then the opens of the levels it consults.</summary>
    Lexical,

    /// <summary>
    /// The head is the first member SELECTED from the origin's own body, an inline block written as a path head
    /// (<c>{ … }.Sub.Q</c>): the evaluator access-checks every member of the path and never reads the block's VALUE
    /// unless the first step selects nothing (the fallback or intrinsic reads it).
    /// </summary>
    BlockHead,

    /// <summary>
    /// The walks of every open target of the level the origin is: a lookup that reaches that level resolves all of
    /// its opens (<c>resolveAllOpens</c>) before it looks for the name, so each target's selections are checked.
    /// </summary>
    OpenWalks,
}

/// <summary>
/// Union of pending requirements, kept in a form that only GROWS as the requirements it is built
/// from grow. Repeated references with the same resolution context discharge an owner only when
/// EVERY occurrence binds it. Intersecting those bound sets implements (requirements - bound1)
/// union (requirements - bound2), without enumerating the exponentially many call paths of a
/// shared algorithm DAG.
///
/// <para>EXPOSURE-OPEN-1: the set holds ONE entry per reference
/// (<see cref="SummaryReference.ResolutionKey"/>), and a reference's own content never changes: it
/// carries no provider and nothing a provider charges, so nothing in it is derived from summaries
/// that grow during a fixed point. An entry changes only by losing bound owners, a summary
/// therefore only grows with the summaries it reads, and the member fixed point terminates around
/// a cycle of mutually opening libraries.</para>
/// </summary>
internal sealed class PendingReferenceSet : IReadOnlyCollection<SummaryReference>
{
    private readonly Dictionary<string, SummaryReference> _references = new(StringComparer.Ordinal);
    // Part eligibility is queried at each requesting site. Maintain it as entries are inserted or
    // narrowed so the check takes constant work even for a wide predecessor.
    private int _boundReferences;
    private bool _mayChangeAtExpansion;

    public PendingReferenceSet() { }
    public PendingReferenceSet(IEnumerable<SummaryReference> references) => UnionWith(references);
    public int Count => _references.Count;
    public void Clear()
    {
        _references.Clear();
        _boundReferences = 0;
        _mayChangeAtExpansion = false;
    }

    public void Add(SummaryReference reference)
    {
        if (!_references.TryGetValue(reference.ResolutionKey, out var existing))
        {
            _references.Add(reference.ResolutionKey, reference);
            if (reference.BoundOwners.Count != 0)
                _boundReferences++;
            if (reference is not PendingReference { IsBareLexicalName: false })
                _mayChangeAtExpansion = true;
            return;
        }

        Narrow(existing, reference);
    }

    // Kept out of Add: the lambda's closure over the added reference was allocated on entry to Add, for every reference
    // of every copied set, although only a second write of one key reads it.
    private void Narrow(SummaryReference existing, SummaryReference reference)
    {
        var common = existing.BoundOwners.Where(owner => reference.BoundOwners.Any(other => ReferenceEquals(owner, other))).ToArray();
        if (common.Length == existing.BoundOwners.Count)
            return;
        // The narrowed entry takes the place of the one it replaces: the set's order is the order of first writes.
        _references[existing.ResolutionKey] = existing.WithBoundOwners(common);
        if (common.Length == 0)
            _boundReferences--;
    }

    public void UnionWith(IEnumerable<SummaryReference> references)
    {
        // A copy into an empty set is sized once (entry order is write order either way).
        if (_references.Count == 0 && references is PendingReferenceSet { Count: > 0 } incoming)
            _references.EnsureCapacity(incoming.Count);
        foreach (var reference in references) Add(reference);
    }
    public bool SetEquals(PendingReferenceSet other)
        => Count == other.Count && _references.All(pair => other._references.TryGetValue(pair.Key, out var value) && pair.Value.Equals(value));

    /// <summary>Whether the set holds an entry equal to <paramref name="reference"/>, bound owners included.</summary>
    internal bool ContainsEqual(SummaryReference reference)
        => _references.TryGetValue(reference.ResolutionKey, out var existing) && existing.Equals(reference);

    /// <summary>
    /// Whether no reference of the set binds an owner of its own (<see cref="SummaryReference.BoundOwners"/>): then a
    /// second write of a key never narrows it (<see cref="Add"/>), so any union of such sets holds the references written
    /// with exactly the bound owners they were written with.
    /// </summary>
    internal bool BindsNoOwners => _boundReferences == 0;

    /// <summary>
    /// Whether every reference of the set is anchored (a <see cref="PendingReference"/>, which
    /// <see cref="SummaryReference.At"/> keeps as it is) and is one that
    /// <c>SummaryMemo.SelectsLocalMember</c> never selects at any level — a member path, an open path, a non-lexical
    /// selection. Even a bound bare lexical name can become selectable when the fold intersects the owners
    /// of equal references from different parts (<see cref="Narrow"/>).
    /// </summary>
    internal bool StaysAtEveryExpansion => !_mayChangeAtExpansion;
    public IEnumerator<SummaryReference> GetEnumerator() => _references.Values.GetEnumerator();
    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}

/// <summary>
/// Recursive summary channel result: per-property recursive ancestor-capture facts — direct
/// required ancestor-owned parameter names plus summary edges to visible names and sibling
/// properties, consumed by the exposure resolver. (Implicit-argument resolution has no sibling
/// order to consume since B3-5★: it processes a level's properties in declaration order over
/// signatures selected beforehand.)
/// </summary>
internal sealed class PropertyDependencySummaryGraph
{
    private readonly Dictionary<string, int> propertyNameToIndex;
    private readonly PropertyDependencySummaryNode[] nodes;

    public PropertyDependencySummaryGraph(
        IReadOnlyList<Property> properties,
        Dictionary<string, int> propertyNameToIndex,
        PropertyDependencySummaryNode[] nodes)
    {
        Properties = properties;
        this.propertyNameToIndex = propertyNameToIndex;
        this.nodes = nodes;
    }

    public IReadOnlyList<Property> Properties { get; }

    public int Count => nodes.Length;

    public PropertyDependencySummaryNode this[int propertyIndex] => nodes[propertyIndex];

    public bool TryGetPropertyIndex(string propertyName, out int propertyIndex)
        => propertyNameToIndex.TryGetValue(propertyName, out propertyIndex);
}

/// <summary>
/// FE-4a: the order in which a level's fixed-point equations are FIRST evaluated — every equation
/// after the equations it statically reads (the postorder of a depth-first walk over those read edges,
/// cycles broken where the walk closes them). It is an evaluation order only: any fair iteration of
/// the level's monotone equations reaches the same least fixed point, but a dependency-first order lets
/// one pass carry a chain or a cycle whole instead of advancing one step per round, however the
/// properties are declared. The walk is iterative (a long chain costs no host stack).
/// </summary>
internal static class DependencyFirstOrder
{
    /// <param name="count">The number of equations.</param>
    /// <param name="isEquation">Whether an index is an equation to order (a name's representative).</param>
    /// <param name="reads">The equation indices an equation statically reads.</param>
    public static List<int> Of(int count, Func<int, bool> isEquation, Func<int, IEnumerable<int>> reads)
    {
        var order = new List<int>(count);
        var visited = new bool[count];
        var stack = new Stack<(int Index, IEnumerator<int> Reads)>();
        for (var root = 0; root < count; root++)
        {
            if (visited[root] || !isEquation(root))
                continue;

            visited[root] = true;
            stack.Push((root, reads(root).GetEnumerator()));
            while (stack.TryPeek(out var frame))
            {
                if (frame.Reads.MoveNext())
                {
                    var next = frame.Reads.Current;
                    if (!visited[next] && isEquation(next))
                    {
                        visited[next] = true;
                        stack.Push((next, reads(next).GetEnumerator()));
                    }

                    continue;
                }

                frame.Reads.Dispose();
                stack.Pop();
                order.Add(frame.Index);
            }
        }

        return order;
    }

    /// <summary>
    /// The strongly connected components of the equations over the static read edges, dependency
    /// first (Tarjan's order: a component is emitted after every component it reads), each listing its
    /// members in the order the walk discovered them. Iterative.
    /// </summary>
    /// <param name="count">The number of equations.</param>
    /// <param name="isEquation">Whether an index is an equation to order (a name's representative).</param>
    /// <param name="reads">The equation indices an equation statically reads.</param>
    /// <param name="finished">Each equation's position in the walk's postorder, the order <see cref="Of"/> returns: within
    /// one component, ascending positions put every member after the members it reads, the cycles broken where the walk
    /// closed them (an index that is not an equation keeps 0).</param>
    public static List<List<int>> Components(int count, Func<int, bool> isEquation, Func<int, IEnumerable<int>> reads,
        out int[] finished)
    {
        var components = new List<List<int>>();
        var index = new int[count];
        var lowLink = new int[count];
        var onStack = new bool[count];
        finished = new int[count];
        Array.Fill(index, -1);
        var nextIndex = 0;
        var nextFinished = 0;
        var stack = new Stack<int>();
        var frames = new Stack<(int Node, IEnumerator<int> Reads)>();
        for (var root = 0; root < count; root++)
        {
            if (index[root] >= 0 || !isEquation(root))
                continue;

            Enter(root);
            while (frames.TryPeek(out var frame))
            {
                if (frame.Reads.MoveNext())
                {
                    var next = frame.Reads.Current;
                    if (!isEquation(next))
                        continue;
                    if (index[next] < 0)
                        Enter(next);
                    else if (onStack[next])
                        lowLink[frame.Node] = Math.Min(lowLink[frame.Node], index[next]);
                    continue;
                }

                frame.Reads.Dispose();
                frames.Pop();
                finished[frame.Node] = nextFinished++;
                if (frames.TryPeek(out var caller))
                    lowLink[caller.Node] = Math.Min(lowLink[caller.Node], lowLink[frame.Node]);
                if (lowLink[frame.Node] != index[frame.Node])
                    continue;

                var component = new List<int>();
                int member;
                do
                {
                    member = stack.Pop();
                    onStack[member] = false;
                    component.Add(member);
                }
                while (member != frame.Node);
                component.Reverse();
                components.Add(component);
            }
        }

        return components;

        void Enter(int node)
        {
            index[node] = lowLink[node] = nextIndex++;
            stack.Push(node);
            onStack[node] = true;
            frames.Push((node, reads(node).GetEnumerator()));
        }
    }
}

internal static class PropertyDependencyGraphBuilder
{
    /// <summary>
    /// Mutable name-set accumulator AND value of the summary channel. Callers mutate returned
    /// seeds in place (<see cref="UnionWith"/>) while accumulating an enclosing expression's
    /// contribution, so a completed summary admitted to a memo is stored as a PRISTINE CLONE
    /// and every reach — first or later — receives its own mutable copy; returning a stored
    /// instance directly would let one reader's accumulation corrupt every later reader. For
    /// the same reason there is deliberately NO shared <c>Empty</c> singleton: every empty
    /// seed is a fresh mutable instance.
    ///
    /// <para>SHARED ARGUMENT BUNDLES (FE-2): implicit lifting gives every lifted reference to one
    /// callable in a region the SAME synthesized argument bundle, so K call edges contribute one
    /// bundle's seed — L names. A call edge therefore takes a large completed bundle seed BY
    /// REFERENCE (<see cref="AbsorbCompleted"/>) instead of copying its names, clones and unions
    /// carry such references along, and the seed folds every distinct absorbed seed in exactly
    /// once — transitively, in absorption order — the first time any of its sets is read. The
    /// content of every set is the union it always was; only when the copying happens moved.
    /// A small completed seed is still copied (at most <see cref="CopiedCompletedEntries"/>
    /// entries per edge), so written calls keep their exact eager behavior.</para>
    /// </summary>
    internal sealed class SummarySeed
    {
        /// <summary>
        /// The largest completed seed an edge copies rather than references: copying it costs a
        /// constant per edge, and it keeps small written argument bundles out of the absorbed
        /// lists (a long operator chain of distinct small calls would otherwise carry one
        /// reference per call at every node of the chain).
        /// </summary>
        internal const int CopiedCompletedEntries = 8;

        // The four sets are created on first WRITE (SEC-S1): most seeds — a literal's, a resolved
        // name's, every completed seed's pristine clone — stay empty, and four eagerly allocated
        // empty collections per seed were the exposure pass's largest live cost on dense source.
        // Null means empty: every internal read treats it so, and each public accessor
        // materializes the real, mutable set callers may change in place, once.
        private HashSet<string>? _requiredAncestorOwnedParameterNames;
        private HashSet<string>? _visiblePropertyDependencyNames;
        private PendingReferenceSet? _pendingReferences;
        private HashSet<OwnerQualifiedParameter>? _ownerQualifiedParameters;

        // Completed seeds absorbed by reference, in absorption order, deduplicated by reference;
        // null once folded (or when nothing was absorbed). An absorbed seed is never mutated.
        private List<SummarySeed>? _absorbed;
        private HashSet<SummarySeed>? _absorbedSet;
        // A full member expansion is logically flat at publication. Other seeds can hold such a member
        // under the existing completed-seed sharing rule, whose edges settlement charges individually.
        private bool _deferredMember;
        private bool _hasDeferredMember;
        // ORDERED HOLDING (SolveMemberSeeds): an expansion of a mixed-cycle member that holds reference-bearing member seeds
        // by reference where the copied expansion would be FLAT. It is never published: its member solve folds it in place
        // before any decision that depends on its shape, and at the latest when its component has converged.
        private bool _orderedHolder;
        // SEED STORAGE (SeedStorage): the entries of this seed's own sets the member solve that made it has reserved.
        private int _storedEntries;

        public SummarySeed(
            IEnumerable<string>? requiredAncestorOwnedParameterNames = null,
            IEnumerable<string>? visiblePropertyDependencyNames = null,
            IEnumerable<SummaryReference>? pendingReferences = null,
            IEnumerable<OwnerQualifiedParameter>? ownerQualifiedParameters = null)
        {
            _requiredAncestorOwnedParameterNames = IsKnownEmpty(requiredAncestorOwnedParameterNames) ? null : NonEmptyOrNull(CreateNameSet(requiredAncestorOwnedParameterNames));
            _visiblePropertyDependencyNames = IsKnownEmpty(visiblePropertyDependencyNames) ? null : NonEmptyOrNull(CreateNameSet(visiblePropertyDependencyNames));
            _pendingReferences = IsKnownEmpty(pendingReferences) ? null : new PendingReferenceSet(pendingReferences!) is { Count: > 0 } references ? references : null;
            _ownerQualifiedParameters = IsKnownEmpty(ownerQualifiedParameters) ? null : NonEmptyOrNull(new HashSet<OwnerQualifiedParameter>(ownerQualifiedParameters!));
        }

        private static bool IsKnownEmpty<T>(IEnumerable<T>? items)
            => items is null || (items is IReadOnlyCollection<T> collection && collection.Count == 0);

        private static HashSet<T>? NonEmptyOrNull<T>(HashSet<T> set) => set.Count == 0 ? null : set;

        public HashSet<string> RequiredAncestorOwnedParameterNames
        {
            get { Fold(); return _requiredAncestorOwnedParameterNames ??= CreateNameSet(); }
        }

        public HashSet<OwnerQualifiedParameter> OwnerQualifiedParameters
        {
            get { Fold(); return _ownerQualifiedParameters ??= []; }
        }

        /// <summary>
        /// Bare names of a RAW walk that no level expansion has met yet. An expansion resolves a name its level declares
        /// and anchors every other one as a pending reference at the level's context, so an expanded seed carries none.
        /// </summary>
        public HashSet<string> VisiblePropertyDependencyNames
        {
            get { Fold(); return _visiblePropertyDependencyNames ??= CreateNameSet(); }
        }

        /// <summary>Member paths and open-shadowed names (see <see cref="PendingReference"/>).</summary>
        public PendingReferenceSet PendingReferences
        {
            get { Fold(); return _pendingReferences ??= new(); }
        }

        // Entries a copy of this seed would transfer, without folding it.
        private int EntryCount => OwnEntryCount + (_absorbed?.Count ?? 0);

        /// <summary>The entries of this seed's OWN sets, not those of the parts it holds by reference.</summary>
        internal int OwnEntryCount
            => (_requiredAncestorOwnedParameterNames?.Count ?? 0) + (_visiblePropertyDependencyNames?.Count ?? 0)
                + (_pendingReferences?.Count ?? 0) + (_ownerQualifiedParameters?.Count ?? 0);

        public SummarySeed Clone()
        {
            var clone = new SummarySeed(
                _requiredAncestorOwnedParameterNames, _visiblePropertyDependencyNames, _pendingReferences, _ownerQualifiedParameters);
            clone.AbsorbAll(_absorbed);
            return clone;
        }

        public void UnionWith(SummarySeed other)
        {
            FrontEndStack.Ensure();
            UnionOwnSets(other);
            AbsorbAll(other._absorbed);
        }

        // Adds another seed's OWN sets (not its absorbed parts) to this seed's, creating a set
        // only when the other one contributes an entry. A fold of an ordered holder needs only UnionOwnRequirements.
        private void UnionOwnSets(SummarySeed other)
        {
            UnionOwnRequirements(other);
            if (other._visiblePropertyDependencyNames is { Count: > 0 } visible)
                UniteOwnSet(_visiblePropertyDependencyNames ??= CreateNameSet(), visible);
            // A PendingReferenceSet adds its references one by one into a dictionary that only Clear empties.
            if (other._pendingReferences is { Count: > 0 } pending)
                (_pendingReferences ??= new()).UnionWith(pending);
        }

        private void UnionOwnRequirements(SummarySeed other)
        {
            if (other._requiredAncestorOwnedParameterNames is { Count: > 0 } required)
                UniteOwnSet(_requiredAncestorOwnedParameterNames ??= CreateNameSet(), required);
            if (other._ownerQualifiedParameters is { Count: > 0 } qualified)
                UniteOwnSet(_ownerQualifiedParameters ??= [], qualified);
        }

        /// <summary>
        /// .NET 11.0.0's empty-set union can throw when removals left a free list and the source is sparse
        /// (dotnet/runtime #137834). Clear resets the empty destination in place so the runtime can copy the source.
        /// Callers keep their set, its comparer and the ordinary union order for nonempty destinations.
        /// <para>RESERVED UNIONS (November 29 2026; implementation only): a nonempty destination with fewer entries than the
        /// source reserves the union's width (<see cref="UnionWidth"/>) when growth is possible. The runtime's union then adds into
        /// storage of that width instead of doubling the destination's storage several times over (a self-reading member's
        /// fold of a wide share into its one-entry delta allocated nearly twice the storage it kept). Storage that grows
        /// keeps every entry at its position, so the content and the enumeration order are the ordinary union's. The
        /// reservation never exceeds the union's width, so a source that overlaps the destination reserves only what the
        /// union fills. A destination at least as wide as the source grows as the runtime grows it, at most one doubling,
        /// since the union adds at most the source's entries.</para>
        /// </summary>
        private static void UniteOwnSet<T>(HashSet<T> destination, HashSet<T> source)
        {
            if (destination.Count == 0)
                destination.Clear();
            // Even disjoint inputs fit when the source fits in the remaining capacity. Avoid enumerating the destination:
            // a strip can leave very few entries at the end of a large, mostly vacant set.
            else if (destination.Count < source.Count && source.Count > destination.Capacity - destination.Count)
                destination.EnsureCapacity(UnionWidth(destination, source));
            destination.UnionWith(source);
        }

        /// <summary>
        /// RESERVED UNIONS: the entries of the union of the two sets — the source's entries and the destination's entries the
        /// source lacks, one lookup per destination entry (the smaller side).
        /// </summary>
        private static int UnionWidth<T>(HashSet<T> destination, HashSet<T> source)
        {
            var width = source.Count;
            foreach (var entry in destination)
            {
                if (!source.Contains(entry))
                    width++;
            }

            return width;
        }

        /// <summary><see cref="UnionWith"/> returning this seed, for expression-shaped folds.</summary>
        public SummarySeed Absorb(SummarySeed other)
        {
            UnionWith(other);
            return this;
        }

        /// <summary>
        /// MEMBERS BY REFERENCE (<see cref="ExpandAtLevel"/>): adds a member seed of the expanding level that carries no
        /// visible name and no pending reference, here or in any part it holds. A member seed that holds parts, or more
        /// than <see cref="CopiedCompletedEntries"/> entries, is held by reference; a smaller flat one is copied (an empty
        /// one adds nothing, so a held part is never empty). Unlike <see cref="AbsorbCompleted"/>, a small member that
        /// holds parts is not copied: its own entries would pile up in the holder's own sets beside its parts, and a chain
        /// of members, each holding its predecessor's predecessors, would carry up to that many entries of delta per link
        /// instead of its own.
        /// </summary>
        internal void HoldMember(SummarySeed member, FrontEndTraversalObservations? observations)
        {
            if (member._absorbed is not null || member.EntryCount > CopiedCompletedEntries)
            {
                AbsorbReference(member);
                return;
            }

            observations?.RecordMemberEntriesCopied(member.OwnEntryCount);
            UnionWith(member);
        }

        /// <summary>
        /// ORDERED HOLDING (<see cref="ExpandAtLevel"/>): adds a member seed of the expanding level whose own pending
        /// references are every reference of its content (<see cref="IsReferenceComplete"/>; a flat seed's are), where
        /// <see cref="HoldMember"/> takes reference-free ones. Its references are added to this seed's own references now,
        /// in their order, exactly as the union adds them; its requirements are held by reference. A flat seed of at most
        /// <see cref="CopiedCompletedEntries"/> entries is copied whole, as <see cref="HoldMember"/> copies one. Every
        /// reference of the held seed is then already in this seed's own set with at most the owners it binds there, so a
        /// later fold of the part adds none and narrows none: the references keep the union's order and owners.
        /// </summary>
        internal void HoldOrdered(SummarySeed member, FrontEndTraversalObservations? observations)
        {
            if (member._absorbed is null && member.EntryCount <= CopiedCompletedEntries)
            {
                observations?.RecordMemberEntriesCopied(member.OwnEntryCount);
                UnionWith(member);
                return;
            }

            if (member._pendingReferences is { Count: > 0 } references)
            {
                observations?.RecordSummaryMemberOrderedReferencesCopied(references.Count);
                (_pendingReferences ??= new()).UnionWith(references);
            }
            AbsorbReference(member);
        }

        /// <summary>
        /// Whether this seed's own pending references are every reference of its content: a flat seed, a full expansion
        /// that holds reference-free member seeds (MEMBERS BY REFERENCE, <see cref="MarkDeferredMember"/>) or an ordered
        /// holder (<see cref="MarkOrderedHolder"/>).
        /// </summary>
        internal bool IsReferenceComplete => _absorbed is null || _deferredMember || _orderedHolder;

        /// <summary>
        /// ORDERED HOLDING (<see cref="SolveMemberSeeds"/>): whether this is an expansion that holds reference-bearing member
        /// seeds by reference where the copied expansion is a flat seed of the same content and reference order. Every
        /// decision that depends on its shape is taken as for that flat seed, or after folding it in place.
        /// </summary>
        internal bool IsOrderedHolder => _orderedHolder;

        /// <summary>
        /// Marks an expansion whose own references already cover its held parts. Its fold needs only their requirements.
        /// If kept, it stands for a flat seed and needs no navigation view.
        /// </summary>
        internal void MarkOrderedHolder()
        {
            _orderedHolder = true;
            _hasDeferredMember = false;
        }

        /// <summary>
        /// Folds every part this seed holds into its own sets now, exactly as a read would, with the solve's scratch
        /// collections (MEMBERS BY REFERENCE: an expansion whose fold budget is spent,
        /// <see cref="HeldMemberSeeds.MustFold"/>); its content is unchanged.
        /// </summary>
        internal void FoldHeldParts(HashSet<SummarySeed> folded, Stack<SummarySeed> pending,
            FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
        {
            folded.Clear();
            pending.Clear();
            FoldParts(folded, pending, observations, cancellationToken);
        }

        /// <summary>
        /// Adds <paramref name="reference"/> to this seed's pending references: exactly <c>PendingReferences.Add</c>,
        /// which folds every part the seed holds first, unless <paramref name="keepHeldParts"/>. Then the parts stay held
        /// and the reference goes into the seed's own set. Held parts carry no pending reference or have already
        /// contributed all of their references in order, so the reference takes the position a fold would give it.
        /// </summary>
        internal void AddPendingReference(SummaryReference reference, bool keepHeldParts)
        {
            if (!keepHeldParts)
                Fold();
            (_pendingReferences ??= new()).Add(reference);
        }

        /// <summary>
        /// Adds a COMPLETED seed — one a memo stores and nothing mutates afterwards: a large one
        /// by reference (a shared argument bundle's seed, FE-2), a small one by copying.
        /// </summary>
        public SummarySeed AbsorbCompleted(SummarySeed completed)
        {
            // An ordered holder stands for a flat seed of more than CopiedCompletedEntries entries
            // (SolveMemberSeeds keeps none narrower), which this rule holds by reference too.
            if (!completed._deferredMember && !completed._orderedHolder && completed.EntryCount <= CopiedCompletedEntries)
                UnionWith(completed);
            else
                AbsorbReference(completed);
            return this;
        }

        private void AbsorbAll(List<SummarySeed>? parts)
        {
            if (parts is null)
                return;
            foreach (var part in parts)
                AbsorbReference(part);
        }

        // A short absorbed list deduplicates by scanning it; the reference set exists only once
        // the list outgrows this (SEC-S1: K seeds each absorbing ONE shared bundle seed kept K
        // one-element hash sets alive). Membership is the same reference-identity test either way.
        private const int AbsorbedScanLimit = 8;

        // Every held part is NONEMPTY: an empty seed adds nothing, so it is never held. A seed that holds a part is
        // therefore nonempty, which is what IsEmptyWithoutFolding reads (by induction: a part was nonempty when it was
        // held, and nothing empties a held seed — folding only moves what it holds into its own sets).
        internal void AbsorbReference(SummarySeed part)
        {
            if (part.IsEmptyWithoutFolding())
                return;
            _hasDeferredMember |= part._deferredMember || part._hasDeferredMember;
            if (_absorbedSet is { } set)
            {
                if (set.Add(part))
                    _absorbed!.Add(part);
                return;
            }

            var absorbed = _absorbed ??= [];
            if (AbsorbedListContains(absorbed, part))
                return;
            absorbed.Add(part);
            if (absorbed.Count > AbsorbedScanLimit)
                _absorbedSet = new(absorbed, ReferenceEqualityComparer.Instance);
        }

        internal bool HasAbsorbed(SummarySeed part)
            => _absorbedSet?.Contains(part) ?? (_absorbed is { } absorbed && AbsorbedListContains(absorbed, part));

        private static bool AbsorbedListContains(List<SummarySeed> absorbed, SummarySeed part)
        {
            foreach (var existing in absorbed)
            {
                if (ReferenceEquals(existing, part))
                    return true;
            }

            return false;
        }

        /// <summary>
        /// FE-3: removes, WITHOUT folding it, every absorbed completed part whose whole content is
        /// required ancestor-owned names that <paramref name="owned"/> covers. Called only where
        /// the caller next qualifies and strips exactly the owned names at the owning level (an
        /// algorithm summary's output seed), where such a part contributes nothing to the result —
        /// so the result is the one folding would produce, while K owners that each absorbed one
        /// shared L-name argument-bundle seed no longer each copy, qualify, and strip its L names.
        /// The verdict per (part, owned set) is memoized on <paramref name="memo"/>.
        ///
        /// <para>A part of required names that <paramref name="owned"/> covers only IN PART — an
        /// owner whose names meet the shared bundle's, such as a forwarding owner that reuses an
        /// enclosing binding of one of them (Q-04) — contributes exactly the names outside the set to
        /// the result, so it is replaced by those names (its RESIDUAL, read once per (part, owned set),
        /// <see cref="SummaryMemo.PartlyOwnedResidual"/>): the owner's summary then carries its real
        /// collisions as names, qualified at the levels that own them like any name, instead of
        /// folding, qualifying and stripping the bundle's whole width once per owner.</para>
        /// </summary>
        internal void DropOwnedAbsorbedParts(IReadOnlySet<string> owned, SummaryMemo memo)
        {
            if (_absorbed is not { } absorbed || owned.Count == 0)
                return;

            List<SummarySeed>? kept = null;
            for (var i = 0; i < absorbed.Count; i++)
            {
                var part = absorbed[i];
                if (memo.IsOwnedPureRequirement(part, owned))
                {
                    kept ??= absorbed.GetRange(0, i);
                    continue;
                }

                if (memo.PartlyOwnedResidual(part, owned) is { } residual)
                {
                    kept ??= absorbed.GetRange(0, i);
                    var required = _requiredAncestorOwnedParameterNames ??= CreateNameSet();
                    foreach (var name in residual)
                        required.Add(name);
                    continue;
                }

                kept?.Add(part);
            }

            if (kept is null)
                return;
            _absorbed = kept.Count == 0 ? null : kept;
            _absorbedSet = kept.Count > AbsorbedScanLimit ? new HashSet<SummarySeed>(kept, ReferenceEqualityComparer.Instance) : null;
        }

        /// <summary>
        /// Whether this COMPLETED seed and every part it absorbed carry only required names, all in
        /// <paramref name="owned"/>. Reads the stored sets directly: a completed seed is never folded
        /// or mutated.
        /// </summary>
        internal bool IsPureRequirementWithin(IReadOnlySet<string> owned, FrontEndTraversalObservations? observations = null)
            => RequiredNamesOutside(owned, observations: observations) is { Length: 0 };

        /// <summary>
        /// When this COMPLETED seed and every part it absorbed carry only required names: those names
        /// that <paramref name="covered"/> does not contain (distinct, in walk order); otherwise null.
        /// Reads the stored sets directly: a completed seed is never folded or mutated.
        /// </summary>
        internal string[]? RequiredNamesOutside(IReadOnlySet<string> covered,
            Func<SummarySeed, IReadOnlySet<string>, string[]?>? residualOf = null,
            FrontEndTraversalObservations? observations = null)
        {
            List<string>? outside = null;
            HashSet<string>? seenOutside = null;
            var visited = new HashSet<SummarySeed>(ReferenceEqualityComparer.Instance);
            var pending = new Stack<SummarySeed>();
            pending.Push(this);
            while (pending.TryPop(out var part))
            {
                if (!visited.Add(part))
                    continue;
                if (part._visiblePropertyDependencyNames is { Count: > 0 }
                    || part._pendingReferences is { Count: > 0 }
                    || part._ownerQualifiedParameters is { Count: > 0 })
                {
                    return null;
                }

                foreach (var name in part._requiredAncestorOwnedParameterNames ?? [])
                {
                    observations?.RecordSummaryResidualNameProbe();
                    if (!covered.Contains(name) && (seenOutside ??= new(StringComparer.Ordinal)).Add(name))
                        (outside ??= []).Add(name);
                }

                if (part._absorbed is { } nested)
                {
                    foreach (var absorbedPart in nested)
                    {
                        if (residualOf is null)
                            pending.Push(absorbedPart);
                        else
                        {
                            var residual = residualOf(absorbedPart, covered);
                            if (residual is null)
                                return null;
                            foreach (var name in residual)
                                if ((seenOutside ??= new(StringComparer.Ordinal)).Add(name))
                                    (outside ??= []).Add(name);
                        }
                    }
                }
            }

            return outside is null ? [] : [.. outside];
        }

        /// <summary>
        /// Re-anchor a completed seed, preserving its absorbed parts, order and sharing. An unchanged seed is its
        /// own copy. During staging, discover the anchors bottom-up. On adoption, skip unchanged subgraphs through
        /// the index built when the entry was staged.
        /// </summary>
        internal SummarySeed Reanchored(Func<PendingReference, PendingReference> reanchor,
            Dictionary<SummarySeed, SummarySeed> copies, IReadOnlySet<SummarySeed>? anchoredSeeds,
            CancellationToken cancellationToken)
        {
            cancellationToken.ThrowIfCancellationRequested();
            if (anchoredSeeds is not null && !anchoredSeeds.Contains(this))
                return this;
            if (copies.TryGetValue(this, out var cached))
                return cached;

            var pending = new Stack<(SummarySeed Seed, bool PartsDone)>();
            pending.Push((this, false));
            while (pending.TryPop(out var frame))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (seed, partsDone) = frame;
                if (copies.ContainsKey(seed) || anchoredSeeds is not null && !anchoredSeeds.Contains(seed))
                    continue;

                if (!partsDone && seed._absorbed is { Count: > 0 } parts)
                {
                    pending.Push((seed, true));
                    for (var i = parts.Count - 1; i >= 0; i--)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        pending.Push((parts[i], false));
                    }
                    continue;
                }

                // Complete each child before visiting the next sibling. Looking up a shared child then costs one
                // dictionary read even when its parents are themselves shared.
                if (anchoredSeeds is null && !NeedsCopy(seed))
                {
                    copies.Add(seed, seed);
                    continue;
                }

                var copy = new SummarySeed(seed._requiredAncestorOwnedParameterNames, seed._visiblePropertyDependencyNames,
                    ownerQualifiedParameters: seed._ownerQualifiedParameters);
                copy._deferredMember = seed._deferredMember;
                if (seed._pendingReferences is { Count: > 0 } references)
                {
                    var anchored = copy._pendingReferences = new PendingReferenceSet();
                    foreach (var reference in references)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        anchored.Add(reference is PendingReference item ? reanchor(item) : reference);
                    }
                }
                if (seed._absorbed is { } children)
                {
                    foreach (var child in children)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        copy.AbsorbReference(copies.GetValueOrDefault(child, child));
                    }
                }
                copies.Add(seed, copy);
            }
            return copies[this];

            bool NeedsCopy(SummarySeed seed)
            {
                if (seed._pendingReferences is { } references)
                    foreach (var reference in references)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        if (reference is PendingReference) return true;
                    }
                if (seed._absorbed is { } children)
                    foreach (var child in children)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        if (!ReferenceEquals(copies[child], child)) return true;
                    }
                return false;
            }
        }

        // Folds every distinct absorbed seed into this seed's own sets — each once, depth-first in
        // absorption order, so the resulting content and insertion order are deterministic.
        private void Fold()
        {
            if (_absorbed is not null)
                FoldParts(new HashSet<SummarySeed>(ReferenceEqualityComparer.Instance), new Stack<SummarySeed>());
        }

        // Fold's walk over empty scratch collections the caller supplies.
        private void FoldParts(HashSet<SummarySeed> folded, Stack<SummarySeed> pending,
            FrontEndTraversalObservations? budgetFold = null, CancellationToken cancellationToken = default)
        {
            if (_absorbed is not { } absorbed)
                return;

            // HoldOrdered already inserted these parts' references and intersected their bound owners in union order.
            // Every held part is free of visible names. Replaying its references can double a path-dominated fold.
            var requirementsOnly = _orderedHolder;
            _absorbed = null;
            _absorbedSet = null;
            _deferredMember = false;
            _hasDeferredMember = false;
            _orderedHolder = false;
            for (var i = absorbed.Count - 1; i >= 0; i--)
                pending.Push(absorbed[i]);
            while (pending.TryPop(out var part))
            {
                if (!folded.Add(part))
                    continue;

                if ((folded.Count & 255) == 0)
                    cancellationToken.ThrowIfCancellationRequested();
                if (requirementsOnly)
                {
                    budgetFold?.RecordMemberFoldEntries(part.OwnRequirementCount);
                    UnionOwnRequirements(part);
                }
                else
                {
                    budgetFold?.RecordMemberFoldEntries(part.OwnEntryCount);
                    UnionOwnSets(part);
                }
                if (part._absorbed is { } nested)
                {
                    for (var i = nested.Count - 1; i >= 0; i--)
                        pending.Push(nested[i]);
                }
            }
        }

        internal void MarkDeferredMember() => _deferredMember = true;

        /// <summary>
        /// Folds every part this seed holds into its own sets, exactly as the first read of a set folds it (the change test's
        /// <see cref="SetEquals"/> does, ORDERED HOLDING's change test where it stands in for that one).
        /// </summary>
        internal void FoldInPlace() => Fold();

        /// <summary>
        /// CHORDED CYCLES (the change test of a kept holder): adds the required names and owner-qualified parameters of this
        /// seed's whole content to <paramref name="required"/> and <paramref name="qualified"/> — what <see cref="Fold"/>
        /// unites into the seed's own sets, the seed unchanged — with the caller's empty scratch collections. False, with the
        /// collections partly filled, when the content carries a visible name or, unless <paramref name="referencesInOwnSet"/>
        /// (an ordered holder, whose own references are all of its references, which this walk skips), a pending reference.
        /// </summary>
        internal bool CollectRequirements(HashSet<string> required, HashSet<OwnerQualifiedParameter> qualified,
            HashSet<SummarySeed> visited, Stack<SummarySeed> pending, bool referencesInOwnSet, out long entries,
            CancellationToken cancellationToken)
        {
            entries = 0;
            pending.Push(this);
            while (pending.TryPop(out var part))
            {
                if (!visited.Add(part))
                    continue;
                if ((visited.Count & 255) == 0)
                    cancellationToken.ThrowIfCancellationRequested();
                if (part._visiblePropertyDependencyNames is { Count: > 0 } || part._pendingReferences is { Count: > 0 } && !referencesInOwnSet)
                {
                    pending.Clear();
                    return false;
                }

                // Added one by one: a union into an empty set copies the source's storage, which a reused scratch set would
                // allocate again on every comparison.
                if (part._requiredAncestorOwnedParameterNames is { Count: > 0 } names)
                {
                    foreach (var name in names)
                    {
                        if ((entries++ & 255) == 0)
                            cancellationToken.ThrowIfCancellationRequested();
                        required.Add(name);
                    }
                }

                if (part._ownerQualifiedParameters is { Count: > 0 } parameters)
                {
                    foreach (var parameter in parameters)
                    {
                        if ((entries++ & 255) == 0)
                            cancellationToken.ThrowIfCancellationRequested();
                        qualified.Add(parameter);
                    }
                }

                if (part._absorbed is { } nested)
                {
                    for (var i = nested.Count - 1; i >= 0; i--)
                        pending.Push(nested[i]);
                }
            }

            return true;
        }

        /// <summary>
        /// CHORDED CYCLES (a re-evaluation's dominating read): whether this flat seed holds every requirement of
        /// <paramref name="baseSeed"/>'s own sets as an expansion at the level of <paramref name="owner"/> qualifies it —
        /// a required name <paramref name="ownerParameterNames"/> binds as the owner-qualified parameter, any other as the
        /// name, an owner-qualified parameter as it is (<see cref="QualifyParameters"/>).
        /// </summary>
        internal bool HoldsQualifiedRequirementsOf(SummarySeed baseSeed, Algorithm owner, IReadOnlySet<string> ownerParameterNames,
            CancellationToken cancellationToken)
        {
            var checkedEntries = 0;
            if (baseSeed._requiredAncestorOwnedParameterNames is { Count: > 0 } names)
            {
                foreach (var name in names)
                {
                    if ((checkedEntries++ & 255) == 0)
                        cancellationToken.ThrowIfCancellationRequested();
                    if (ownerParameterNames.Contains(name)
                            ? _ownerQualifiedParameters?.Contains(new(name, owner)) != true
                            : _requiredAncestorOwnedParameterNames?.Contains(name) != true)
                    {
                        return false;
                    }
                }
            }

            if (baseSeed._ownerQualifiedParameters is { Count: > 0 } parameters)
            {
                foreach (var parameter in parameters)
                {
                    if ((checkedEntries++ & 255) == 0)
                        cancellationToken.ThrowIfCancellationRequested();
                    if (_ownerQualifiedParameters?.Contains(parameter) != true)
                        return false;
                }
            }

            return true;
        }

        /// <summary>
        /// CHORDED CYCLES (the change test of a kept holder): whether this flat seed's required names and owner-qualified
        /// parameters are exactly <paramref name="required"/> and <paramref name="qualified"/>.
        /// </summary>
        internal bool HasRequirements(HashSet<string> required, HashSet<OwnerQualifiedParameter> qualified)
        {
            return _absorbed is null && Same(_requiredAncestorOwnedParameterNames, required) && Same(_ownerQualifiedParameters, qualified);

            static bool Same<T>(HashSet<T>? own, HashSet<T> other)
                => (own?.Count ?? 0) == other.Count && (other.Count == 0 || own!.SetEquals(other));
        }

        /// <summary>
        /// CHORDED CYCLES (the change test of a kept holder): makes this seed, which holds parts, the flat seed a fold makes
        /// of it, given <paramref name="equal"/>, a flat seed whose required names and owner-qualified parameters are this
        /// seed's content's: this seed takes <paramref name="equal"/>'s requirement sets (both flat, neither changes again,
        /// as <see cref="WithSharedOwnSets"/>) and keeps its own references, which are all of its references. Only the
        /// iteration order of the requirement sets can differ from the fold's; every consumer reads them as sets.
        /// </summary>
        internal void FoldAsRequirementsOf(SummarySeed equal)
        {
            if (equal._absorbed is not null || _absorbed is null || (_visiblePropertyDependencyNames?.Count ?? 0) != 0)
                throw new InvalidOperationException("Only a holder without visible names takes a flat seed's requirements.");
            _requiredAncestorOwnedParameterNames = equal._requiredAncestorOwnedParameterNames;
            _ownerQualifiedParameters = equal._ownerQualifiedParameters;
            _absorbed = null;
            _absorbedSet = null;
            _deferredMember = false;
            _hasDeferredMember = false;
            _orderedHolder = false;
            _storedEntries = OwnEntryCount;
        }

        /// <summary>
        /// SEED STORAGE (<see cref="SeedStorage"/>): the entries this seed's own sets hold beyond those already taken: all of a
        /// new seed's, what a fold in place wrote afterwards, and none of sets another seed wrote
        /// (<see cref="WithSharedOwnSets"/>, <see cref="FoldAsRequirementsOf"/>).
        /// </summary>
        internal int TakeUnstoredEntries()
        {
            var unstored = OwnEntryCount - _storedEntries;
            if (unstored <= 0)
                return 0;
            _storedEntries += unstored;
            return unstored;
        }

        // Navigation observes the same flat expansion and the same completed-seed edges as the eager solve.
        // Materialize only the requested member, once per resolution, and preserve sharing between its readers.
        // Published module seeds can be shared by separate resolutions, so reconstruct on operation-local copies.
        internal bool NeedsNavigationView => _deferredMember || _hasDeferredMember;

        // EXPOSURE STORAGE: the views live as long as the resolution's memo, and its storage holds the entries of each.
        internal sealed class NavigationViews(FrontEndTraversalObservations? observations, StaticQueryResourceBudget.Lease? storage,
            CancellationToken cancellationToken)
        {
            private readonly Dictionary<SummarySeed, SummarySeed> _views = new(ReferenceEqualityComparer.Instance);
            private readonly Stack<(SummarySeed Seed, bool Ready)> _pending = new();
            private readonly Stack<SummarySeed> _parts = new();
            private readonly HashSet<SummarySeed> _visited = new(ReferenceEqualityComparer.Instance);
            private readonly HashSet<string> _names = CreateNameSet();
            private readonly HashSet<OwnerQualifiedParameter> _qualified = [];

            internal SummarySeed Get(SummarySeed root)
            {
                if (_views.TryGetValue(root, out var result))
                    return result;
                _pending.Push((root, false));
                while (_pending.TryPop(out var item))
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    var (seed, ready) = item;
                    if (_views.ContainsKey(seed))
                        continue;
                    if (seed._deferredMember)
                    {
                        Add(seed, Flat(seed));
                        continue;
                    }

                    if (!ready && seed._absorbed is { } parts)
                    {
                        _pending.Push((seed, true));
                        foreach (var part in parts)
                            if (part.NeedsNavigationView)
                                _pending.Push((part, false));
                        continue;
                    }

                    var copy = new SummarySeed(seed._requiredAncestorOwnedParameterNames, seed._visiblePropertyDependencyNames,
                        seed._pendingReferences, seed._ownerQualifiedParameters);
                    foreach (var part in seed._absorbed ?? [])
                        copy.AbsorbReference(_views.GetValueOrDefault(part, part));
                    Add(seed, copy);
                }

                return _views[root];
            }

            private void Add(SummarySeed seed, SummarySeed view)
            {
                storage?.Add(view.OwnEntryCount, cancellationToken);
                _views.Add(seed, view);
            }

            // Only the member itself can carry a name or reference. Combine its requirements in reusable
            // sets and allocate the stored flat sets at their final width. A previously navigated part
            // already has a flat view; a sibling directly included by the other part contributes nothing.
            private SummarySeed Flat(SummarySeed member)
            {
                _visited.Clear();
                _names.Clear();
                _qualified.Clear();
                _parts.Push(member);
                long entries = 0;
                while (_parts.TryPop(out var part))
                {
                    if (!_visited.Add(part))
                        continue;
                    if ((_visited.Count & 255) == 0)
                        cancellationToken.ThrowIfCancellationRequested();
                    if (_views.TryGetValue(part, out var view) && view._absorbed is null)
                        part = view;
                    if (part._requiredAncestorOwnedParameterNames is { } names)
                        AddEntries(_names, names);
                    if (part._ownerQualifiedParameters is { } qualified)
                        AddEntries(_qualified, qualified);
                    entries += part.OwnRequirementCount;
                    if (part._absorbed is { } children)
                        for (var i = children.Count - 1; i >= 0; i--)
                            if (children.Count != 2 || !children[1 - i].HasAbsorbed(children[i]))
                                _parts.Push(children[i]);
                }

                observations?.RecordMemberNavigationFold(entries);
                var result = new SummarySeed(visiblePropertyDependencyNames: member._visiblePropertyDependencyNames,
                    pendingReferences: member._pendingReferences);
                if (_names.Count != 0)
                {
                    result._requiredAncestorOwnedParameterNames = new(_names.Count, StringComparer.Ordinal);
                    AddEntries(result._requiredAncestorOwnedParameterNames, _names);
                }
                if (_qualified.Count != 0)
                {
                    result._ownerQualifiedParameters = new(_qualified.Count);
                    AddEntries(result._ownerQualifiedParameters, _qualified);
                }
                return result;
            }

            // HashSet.UnionWith allocates temporary storage for this workload on the baseline runtime.
            private void AddEntries<T>(HashSet<T> destination, HashSet<T> source)
            {
                var index = 0;
                foreach (var entry in source)
                {
                    if ((index++ & 255) == 0)
                        cancellationToken.ThrowIfCancellationRequested();
                    destination.Add(entry);
                }
            }
        }

        /// <summary>
        /// Moves every requirement <paramref name="owner"/> binds into an owner-qualified one.
        /// Only the intersection with the owner's parameter names matters, so the SMALLER side
        /// is scanned (FE-1): a narrow seed under a wide owner costs its own size, never the
        /// owner's width, and <paramref name="ownerParameterNames"/> is the owner's set built
        /// once per resolution (<see cref="SummaryMemo.ParameterNamesOf"/>), never a live
        /// projection per property. Pending references carry no requirement of their own and
        /// are left as they are.
        /// </summary>
        public void QualifyParameters(
            Algorithm owner,
            IReadOnlySet<string> ownerParameterNames,
            FrontEndTraversalObservations? observations)
        {
            // Reads the folded sets directly, so a seed with nothing to qualify materializes none.
            Fold();
            QualifyOwnRequirements(owner, ownerParameterNames, observations);
        }

        // Members held by an expansion of this level are already qualified here. Only its own requirements need moving.
        internal void QualifyOwnRequirements(Algorithm owner, IReadOnlySet<string> ownerParameterNames,
            FrontEndTraversalObservations? observations)
        {
            if (_requiredAncestorOwnedParameterNames is not { Count: > 0 } required)
                return;

            MoveQualifiedNames(SharedNames(required, ownerParameterNames, observations), owner, default);
        }

        /// <summary>
        /// FIRST VISITS (<see cref="SolveMemberSeeds"/>): the expansion at the level of <paramref name="owner"/> of
        /// <paramref name="baseSeed"/>, a base with no reference and only member reads, when the first nonempty member seed it
        /// reads, the flat <paramref name="dominating"/>, contains every other one in content and bound owners. It writes what
        /// <see cref="ExpandAtLevel"/> writes, in its order — the base's requirements, <paramref name="dominating"/>'s own
        /// sets, then the qualification — and leaves out the other reads' unions and the folds of their parts, which write
        /// nothing new. Before the qualification adds the names the level binds to the owner-qualified set (a copy of
        /// <paramref name="dominating"/>'s storage, which a full copy would double), that set reserves exactly the entries it
        /// will hold: storage grows keeping every entry at its position, so content and enumeration order are the union's.
        /// </summary>
        internal static SummarySeed ExpansionOver(SummarySeed baseSeed, SummarySeed dominating, Algorithm owner,
            IReadOnlySet<string> ownerParameterNames, FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
        {
            if (dominating._absorbed is not null)
                throw new InvalidOperationException("Only a flat member seed stands for a first visit's union.");
            var expanded = new SummarySeed(
                requiredAncestorOwnedParameterNames: baseSeed.RequiredAncestorOwnedParameterNames,
                ownerQualifiedParameters: baseSeed.OwnerQualifiedParameters);
            expanded.UnionWith(dominating);
            if (expanded._requiredAncestorOwnedParameterNames is { Count: > 0 } required)
            {
                var names = SharedNames(required, ownerParameterNames, observations, cancellationToken);
                if (names.Count != 0)
                {
                    var qualified = expanded._ownerQualifiedParameters ??= new(names.Count);
                    var width = qualified.Count;
                    for (var i = 0; i < names.Count; i++)
                    {
                        if ((i & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                        if (!qualified.Contains(new(names[i], owner)))
                            width++;
                    }

                    qualified.EnsureCapacity(width);
                    expanded.MoveQualifiedNames(names, owner, cancellationToken);
                }
            }

            return expanded;
        }

        /// <summary>
        /// <see cref="QualifyParameters"/> for a seed that holds no part yet and will hold some (PATH SHARES,
        /// <see cref="TryPathShareMemberSeed"/>): a name set the qualification empties is released, so a later fold unites
        /// the parts' names into a fresh set rather than into one that <see cref="HashSet{T}.Remove"/> emptied.
        /// </summary>
        internal void QualifyOwnParameters(Algorithm owner, IReadOnlySet<string> ownerParameterNames,
            FrontEndTraversalObservations? observations)
        {
            if (_absorbed is not null)
                throw new InvalidOperationException("Only a seed that holds no part qualifies its own sets alone.");
            QualifyParameters(owner, ownerParameterNames, observations);
            if (_requiredAncestorOwnedParameterNames is { Count: 0 })
                _requiredAncestorOwnedParameterNames = null;
        }

        private void MoveQualifiedNames(List<string> names, Algorithm owner, CancellationToken cancellationToken)
        {
            for (var i = 0; i < names.Count; i++)
            {
                if ((i & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                var name = names[i];
                _requiredAncestorOwnedParameterNames!.Remove(name);
                (_ownerQualifiedParameters ??= []).Add(new(name, owner));
            }
        }

        /// <summary>
        /// Strips the names a level itself binds from every requirement the seed carries, and
        /// records that level as a bound owner of every pending reference riding along (what a
        /// reference requires of this owner is supplied here). <paramref name="ownerHasParameters"/>
        /// is whether <paramref name="owner"/> declares any parameter, decided once by the
        /// caller. Every intersection scans its smaller side (FE-1).
        /// </summary>
        public void RemoveRequiredAncestorOwnedParameterNames(
            IReadOnlySet<string> names,
            Algorithm owner,
            bool ownerHasParameters,
            FrontEndTraversalObservations? observations)
        {
            // Reads the folded sets directly, so a seed with nothing to strip materializes none.
            Fold();
            if (_requiredAncestorOwnedParameterNames is { Count: > 0 } required)
            {
                foreach (var name in SharedNames(required, names, observations))
                    required.Remove(name);
            }

            _ownerQualifiedParameters?.RemoveWhere(r => ReferenceEquals(r.Owner, owner) && names.Contains(r.Name));
            if (!ownerHasParameters || _pendingReferences is not { Count: > 0 } pendingReferences)
                return;

            var bound = new List<SummaryReference>(pendingReferences.Count);
            foreach (var pending in pendingReferences)
                bound.Add(pending.BoundBy(owner));
            pendingReferences.Clear();
            pendingReferences.UnionWith(bound);
        }

        // The names in both sets, found by scanning the SMALLER one (each examined name is one
        // qualification probe): the one intersection every requirement strip and qualification uses.
        private static List<string> SharedNames(
            HashSet<string> requirements,
            IReadOnlySet<string> names,
            FrontEndTraversalObservations? observations,
            CancellationToken cancellationToken = default)
        {
            var shared = new List<string>();
            if (requirements.Count == 0 || names.Count == 0)
                return shared;

            var index = 0;
            if (requirements.Count <= names.Count)
            {
                foreach (var name in requirements)
                {
                    if ((index++ & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    observations?.RecordSummaryQualificationProbe();
                    if (names.Contains(name))
                        shared.Add(name);
                }
            }
            else
            {
                foreach (var name in names)
                {
                    if ((index++ & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    observations?.RecordSummaryQualificationProbe();
                    if (requirements.Contains(name))
                        shared.Add(name);
                }
            }

            return shared;
        }

        public bool SetEquals(SummarySeed other)
            => RequiredAncestorOwnedParameterNames.SetEquals(other.RequiredAncestorOwnedParameterNames)
                && VisiblePropertyDependencyNames.SetEquals(other.VisiblePropertyDependencyNames)
                && PendingReferences.SetEquals(other.PendingReferences)
                && OwnerQualifiedParameters.SetEquals(other.OwnerQualifiedParameters);

        // ── Reads WITHOUT folding (settlement and anchoring of completed seeds) ──────────────────────
        // A seed held by reference is completed and never changes its content (folding moves content, never changes it),
        // and the parts form no cycle (a seed only ever holds seeds built before it). These reads take the parts as they
        // are, so a reader that only needs the union of the parts' required names never copies the parts' width.

        /// <summary>The seed's OWN required ancestor-owned names (null: none), not those of the parts it holds by reference.</summary>
        internal IReadOnlyCollection<string>? OwnRequiredNamesWithoutFolding => _requiredAncestorOwnedParameterNames;

        /// <summary>The seed's OWN owner-qualified parameters (null: none).</summary>
        internal IReadOnlyCollection<OwnerQualifiedParameter>? OwnQualifiedParametersWithoutFolding => _ownerQualifiedParameters;

        /// <summary>The seed's OWN pending references (null: none).</summary>
        internal PendingReferenceSet? OwnPendingReferencesWithoutFolding => _pendingReferences;

        /// <summary>The completed seeds this seed holds by reference, in absorption order (null: none, or folded).</summary>
        internal IReadOnlyList<SummarySeed>? AbsorbedPartsWithoutFolding => _absorbed;

        /// <summary>
        /// Whether this seed's OWN sets hold required ancestor-owned names only (no visible name, pending reference or
        /// owner-qualified parameter): one test per seed, the parts it holds by reference not included.
        /// </summary>
        internal bool OwnSetsHoldOnlyRequiredNames
            => (_visiblePropertyDependencyNames?.Count ?? 0) == 0
                && (_pendingReferences?.Count ?? 0) == 0
                && (_ownerQualifiedParameters?.Count ?? 0) == 0;

        /// <summary>Whether this seed's OWN sets hold no visible name and no pending reference.</summary>
        internal bool OwnSetsHoldNoNamesOrReferences
            => (_visiblePropertyDependencyNames?.Count ?? 0) == 0 && (_pendingReferences?.Count ?? 0) == 0;

        /// <summary>Whether this seed's OWN sets hold no pending reference.</summary>
        internal bool OwnSetsHoldNoReferences => (_pendingReferences?.Count ?? 0) == 0;

        /// <summary>
        /// PATH PARTS (exposure settlement, implementation only): whether no pending reference of this seed's OWN sets binds
        /// an owner of its own, so folding never narrows one (<see cref="PendingReferenceSet.BindsNoOwners"/>).
        /// </summary>
        internal bool OwnReferencesBindNoOwners => _pendingReferences?.BindsNoOwners ?? true;

        /// <summary>
        /// PATH PARTS (exposure anchoring, implementation only): whether this seed's OWN sets hold no visible name and only
        /// pending references every level expansion keeps as they are (<see cref="PendingReferenceSet.StaysAtEveryExpansion"/>),
        /// so the expansion at a level only copies them and qualifies the required names the level binds.
        /// </summary>
        internal bool OwnSetsStayAtEveryExpansion
            => (_visiblePropertyDependencyNames?.Count ?? 0) == 0 && (_pendingReferences?.StaysAtEveryExpansion ?? true);

        /// <summary>The visible names of this seed's OWN set (an expanded seed has none).</summary>
        internal int OwnVisibleNameCount => _visiblePropertyDependencyNames?.Count ?? 0;

        /// <summary>
        /// MIXED-CYCLE COMPLETE SEEDS (<see cref="SolveMemberSeeds"/>): a NEW flat seed over this flat seed's own sets — the
        /// same set objects, so the same content in the same order, written once for both, at the cost of one seed object.
        /// It is a seed of its own wherever seeds are told apart by identity (settlement keys, one-seed tests). Neither seed
        /// changes afterwards: both are member seeds, which nothing mutates, and a flat seed folds nothing.
        /// </summary>
        internal SummarySeed WithSharedOwnSets()
        {
            if (_absorbed is not null)
                throw new InvalidOperationException("Only a flat seed shares its own sets.");
            return new SummarySeed
            {
                _requiredAncestorOwnedParameterNames = _requiredAncestorOwnedParameterNames,
                _visiblePropertyDependencyNames = _visiblePropertyDependencyNames,
                _pendingReferences = _pendingReferences,
                _ownerQualifiedParameters = _ownerQualifiedParameters,
                _deferredMember = _deferredMember,
                _storedEntries = OwnEntryCount,
            };
        }

        /// <summary>
        /// Whether each own set of this seed is <paramref name="other"/>'s own set object, or both are empty (a getter may
        /// have materialized an empty set on one of them, <see cref="WithSharedOwnSets"/>).
        /// </summary>
        internal bool SharesOwnSetsWith(SummarySeed other)
            => SameSet(_requiredAncestorOwnedParameterNames, other._requiredAncestorOwnedParameterNames)
                && SameSet(_visiblePropertyDependencyNames, other._visiblePropertyDependencyNames)
                && (ReferenceEquals(_pendingReferences, other._pendingReferences)
                    || (_pendingReferences?.Count ?? 0) == 0 && (other._pendingReferences?.Count ?? 0) == 0)
                && SameSet(_ownerQualifiedParameters, other._ownerQualifiedParameters);

        private static bool SameSet<T>(HashSet<T>? left, HashSet<T>? right)
            => ReferenceEquals(left, right) || (left?.Count ?? 0) == 0 && (right?.Count ?? 0) == 0;

        /// <summary>This seed's own set objects with their entry counts (absent sets omitted), for storage accounting.</summary>
        internal IEnumerable<(object Set, int Count)> OwnSetObjects()
        {
            if (_requiredAncestorOwnedParameterNames is { } required) yield return (required, required.Count);
            if (_visiblePropertyDependencyNames is { } visible) yield return (visible, visible.Count);
            if (_pendingReferences is { } references) yield return (references, references.Count);
            if (_ownerQualifiedParameters is { } qualified) yield return (qualified, qualified.Count);
        }

        /// <summary>The entries of this seed's OWN sets (its required names and owner-qualified parameters, here).</summary>
        internal int OwnRequirementCount
            => (_requiredAncestorOwnedParameterNames?.Count ?? 0) + (_ownerQualifiedParameters?.Count ?? 0);

        /// <summary>
        /// The intersection the ordinary qualification uses, restricted to this seed's own names.
        /// </summary>
        internal List<string>? SharedOwnNames(IReadOnlySet<string> names, FrontEndTraversalObservations? observations,
            CancellationToken cancellationToken)
            => _requiredAncestorOwnedParameterNames is { Count: > 0 } required
                ? SharedNames(required, names, observations, cancellationToken) : null;

        /// <summary>
        /// QUALIFIED SEED PARTS (exposure anchoring, implementation only): what <see cref="ExpandAtLevel"/> makes of this
        /// seed at a level whose algorithm <paramref name="owner"/> binds <paramref name="sharedNames"/>, WITHOUT
        /// folding, for a seed that holds no visible name here or in any part, and no pending reference the expansion would
        /// replace (PATH PARTS: the caller checks that each one stays as it is). The caller has already found the names this
        /// level binds and will attach the qualified children.
        /// </summary>
        internal SummarySeed QualifiedOwnSets(Algorithm owner, List<string>? sharedNames, CancellationToken cancellationToken)
        {
            if ((_visiblePropertyDependencyNames?.Count ?? 0) != 0)
                throw new InvalidOperationException("Only a seed without visible names is qualified part by part.");
            var qualified = new SummarySeed();
            var index = 0;
            // PATH PARTS: pending references the expansion keeps as they are (the caller has checked that it would) are
            // copied in their order, so the copy folds to the same references in the same order.
            if (_pendingReferences is { Count: > 0 } references)
            {
                qualified._pendingReferences = new PendingReferenceSet();
                foreach (var reference in references)
                {
                    if ((index++ & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    qualified._pendingReferences.Add(reference);
                }
            }
            if (_requiredAncestorOwnedParameterNames is { Count: > 0 } required)
            {
                qualified._requiredAncestorOwnedParameterNames = new(required.Count, StringComparer.Ordinal);
                foreach (var name in required)
                {
                    if ((index++ & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    qualified._requiredAncestorOwnedParameterNames.Add(name);
                }
            }
            if (_ownerQualifiedParameters is { Count: > 0 } parameters)
            {
                qualified._ownerQualifiedParameters = new(parameters.Count);
                foreach (var parameter in parameters)
                {
                    if ((index++ & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    qualified._ownerQualifiedParameters.Add(parameter);
                }
            }
            if (sharedNames is { Count: > 0 })
                qualified.MoveQualifiedNames(sharedNames, owner, cancellationToken);
            return qualified;
        }

        /// <summary>
        /// FE-4a: whether the seed's content is empty, decided WITHOUT folding: its own sets are empty and it holds
        /// no part. A held part is never empty (<see cref="AbsorbReference"/>), so a seed that holds one is not empty
        /// either; the test reads no part. (It walked every part it held until November 26 2026, once per call: a
        /// chain of members, each holding its predecessors and adding nothing of its own, cost a walk of the chain per
        /// member read.)
        /// </summary>
        internal bool IsEmptyWithoutFolding()
            => (_requiredAncestorOwnedParameterNames?.Count ?? 0) == 0
                && (_visiblePropertyDependencyNames?.Count ?? 0) == 0
                && (_pendingReferences?.Count ?? 0) == 0
                && (_ownerQualifiedParameters?.Count ?? 0) == 0
                && _absorbed is null;

        /// <summary>
        /// FE-4a: a SUFFICIENT test of equal content that never folds: equal own sets and the same
        /// seeds held by reference. False means "not decided here" (compare <see cref="SetEquals"/>).
        /// </summary>
        internal bool StructurallyEquals(SummarySeed other)
        {
            // The absorbed lists are deduplicated by reference, so equal counts plus containment
            // is set equality.
            if ((_absorbed?.Count ?? 0) != (other._absorbed?.Count ?? 0))
                return false;
            if (_absorbed is { } parts)
            {
                foreach (var part in parts)
                {
                    if (!other.HasAbsorbed(part))
                        return false;
                }
            }

            return SameNames(_requiredAncestorOwnedParameterNames, other._requiredAncestorOwnedParameterNames)
                && SameNames(_visiblePropertyDependencyNames, other._visiblePropertyDependencyNames)
                && ((_pendingReferences?.Count ?? 0) == 0
                    ? (other._pendingReferences?.Count ?? 0) == 0
                    : other._pendingReferences is { } otherPending && _pendingReferences!.SetEquals(otherPending))
                && SameNames(_ownerQualifiedParameters, other._ownerQualifiedParameters);

            // Set equality with a missing set read as the empty set.
            static bool SameNames<T>(HashSet<T>? left, HashSet<T>? right)
                => (left?.Count ?? 0) == 0
                    ? (right?.Count ?? 0) == 0
                    : right is not null && left!.SetEquals(right);
        }

        public bool IsEmpty
        {
            get
            {
                Fold();
                return (_requiredAncestorOwnedParameterNames?.Count ?? 0) == 0
                    && (_visiblePropertyDependencyNames?.Count ?? 0) == 0
                    && (_pendingReferences?.Count ?? 0) == 0
                    && (_ownerQualifiedParameters?.Count ?? 0) == 0;
            }
        }

        /// <summary>
        /// The content as canonical text (sorted, length-prefixed): equal exactly when <see cref="ContentEquals"/> is.
        /// Only a test oracle and the shape of what <see cref="RecordKeyCharacters"/> measures: the member solver
        /// compares contents directly (<see cref="ContentHash"/>, <see cref="ContentEquals"/>) and builds no text.
        /// </summary>
        internal string ContentKey
            // Reads the folded sets directly: most seeds are empty, and a key must not materialize what it describes.
            => IsEmpty ? EmptyContentKey : SummaryReference.KeyParts([
                _requiredAncestorOwnedParameterNames is { } required ? FrontEndRegionKeys.NameSet(required) : string.Empty,
                _visiblePropertyDependencyNames is { } visible ? FrontEndRegionKeys.NameSet(visible) : string.Empty,
                _pendingReferences is { } pending ? FrontEndRegionKeys.NameSet(pending.Select(static reference => reference.ContentKey)) : string.Empty,
                _ownerQualifiedParameters is { } qualified ? FrontEndRegionKeys.NameSet(qualified.Select(static r => r.ContentKey)) : string.Empty]);

        /// <summary>
        /// <see cref="ContentKey"/> with every process-wide id written as <c>#</c>
        /// (<see cref="SummaryReference.IdFreeContentKey"/>, <see cref="OwnerQualifiedParameter.IdFreeContentKey"/>):
        /// the text <see cref="FrontEndTraversalObservations.SummaryKeyCharacters"/> counts. Built only for an observer.
        /// </summary>
        private string IdFreeContentKey()
            => SummaryReference.KeyParts([
                _requiredAncestorOwnedParameterNames is { } required ? FrontEndRegionKeys.NameSet(required) : string.Empty,
                _visiblePropertyDependencyNames is { } visible ? FrontEndRegionKeys.NameSet(visible) : string.Empty,
                _pendingReferences is { } pending ? FrontEndRegionKeys.NameSet(pending.Select(static reference => reference.IdFreeContentKey)) : string.Empty,
                _ownerQualifiedParameters is { } qualified ? FrontEndRegionKeys.NameSet(qualified.Select(static r => r.IdFreeContentKey)) : string.Empty]);

        private static readonly string EmptyContentKey = SummaryReference.KeyParts([string.Empty, string.Empty, string.Empty, string.Empty]);

        /// <summary>
        /// Records, for an observer, the id-free length of this seed's content text — the size of the content the member
        /// solver compares (<see cref="FrontEndTraversalObservations.SummaryKeyCharacters"/>); builds nothing without one.
        /// </summary>
        internal void RecordKeyCharacters(FrontEndTraversalObservations? observations)
        {
            if (observations is null)
                return;
            observations.RecordSummaryKeyCharacters((IsEmpty ? EmptyContentKey : IdFreeContentKey()).Length);
        }

        /// <summary>
        /// An order-independent hash of the folded content: equal content (<see cref="ContentEquals"/>), equal hash. Each
        /// set contributes its count and the sum and the mixed XOR of its elements' hashes under the set's own equality
        /// (a reference by its content key, a qualified parameter by name and owner); it builds no text.
        /// </summary>
        internal int ContentHash()
        {
            Fold();
            return HashCode.Combine(SetHash(_requiredAncestorOwnedParameterNames), SetHash(_visiblePropertyDependencyNames),
                PendingHash(_pendingReferences), SetHash(_ownerQualifiedParameters));

            static int SetHash<T>(HashSet<T>? set)
            {
                if (set is null || set.Count == 0)
                    return 0;
                var (sum, xor) = (0, 0);
                foreach (var item in set)
                {
                    var hash = set.Comparer.GetHashCode(item!);
                    sum = unchecked(sum + hash);
                    xor ^= unchecked(hash * -1640531535);
                }
                return HashCode.Combine(set.Count, sum, xor);
            }

            static int PendingHash(PendingReferenceSet? set)
            {
                if (set is null || set.Count == 0)
                    return 0;
                var (sum, xor) = (0, 0);
                foreach (var reference in set)
                {
                    var hash = reference.GetHashCode();
                    sum = unchecked(sum + hash);
                    xor ^= unchecked(hash * -1640531535);
                }
                return HashCode.Combine(set.Count, sum, xor);
            }
        }

        /// <summary>
        /// Equal folded content: the same four sets (<see cref="StructurallyEquals"/> once nothing is absorbed) — required
        /// names, visible names, pending references by content key, owner-qualified parameters by name and owner. Two seeds
        /// are content-equal exactly when their <see cref="ContentKey"/>s are equal.
        /// </summary>
        internal bool ContentEquals(SummarySeed other)
        {
            Fold();
            other.Fold();
            return StructurallyEquals(other);
        }
    }

    /// <summary>
    /// The completed summary of one algorithm node under the empty locally-owned context: the
    /// requirements of its OUTPUT (what evaluating the algorithm's value needs) and, per
    /// declared property, that member's requirements expanded through the algorithm's own
    /// sibling fixed point (relative to the algorithm's declaring level). The member seeds are
    /// what structural navigation (<c>Inner.X</c>) and <c>open</c>-provided names charge.
    /// Both are stored pristine; readers clone before accumulating.
    /// </summary>
    internal sealed class AlgorithmSummary
    {
        private SummarySeed? _outputSeed;
        private Func<SummarySeed>? _outputSeedSource;

        public AlgorithmSummary(SummarySeed outputSeed, IReadOnlyDictionary<string, SummarySeed> memberSeeds)
        {
            _outputSeed = outputSeed;
            MemberSeeds = memberSeeds;
        }

        /// <summary>
        /// A summary ADOPTED from <see cref="CompletedProviderSummaries"/>: its output seed is produced when first read
        /// and its member seeds one by one (<see cref="ReanchoredMemberSeeds"/>), so adopting a W-member provider to
        /// read one member costs that member's seed, never the provider's width.
        /// </summary>
        internal AlgorithmSummary(Func<SummarySeed> outputSeed, IReadOnlyDictionary<string, SummarySeed> memberSeeds)
        {
            _outputSeedSource = outputSeed;
            MemberSeeds = memberSeeds;
        }

        public SummarySeed OutputSeed
        {
            get
            {
                if (_outputSeed is { } seed)
                    return seed;
                seed = _outputSeedSource!();
                _outputSeed = seed;
                _outputSeedSource = null;
                return seed;
            }
        }

        public IReadOnlyDictionary<string, SummarySeed> MemberSeeds { get; }

        public static readonly IReadOnlyDictionary<string, SummarySeed> NoMembers =
            new Dictionary<string, SummarySeed>(StringComparer.Ordinal);
    }

    /// <summary>
    /// The member seeds of an adopted summary (<see cref="CompletedProviderSummaries"/>): each stored seed re-anchored at
    /// the adopting resolution's contexts when it is first read (<see cref="SummarySeed.Reanchored"/>), and never
    /// before. Names, count and enumeration order are the stored map's.
    /// </summary>
    private sealed class ReanchoredMemberSeeds(IReadOnlyDictionary<string, SummarySeed> stored,
        Func<SummarySeed, SummarySeed> reanchored) : IReadOnlyDictionary<string, SummarySeed>
    {
        public int Count => stored.Count;
        public IEnumerable<string> Keys => stored.Keys;
        public IEnumerable<SummarySeed> Values => stored.Values.Select(reanchored);
        public SummarySeed this[string key] => reanchored(stored[key]);
        public bool ContainsKey(string key) => stored.ContainsKey(key);

        public bool TryGetValue(string key, [System.Diagnostics.CodeAnalysis.MaybeNullWhen(false)] out SummarySeed value)
        {
            if (stored.TryGetValue(key, out var seed))
            {
                value = reanchored(seed);
                return true;
            }

            value = null;
            return false;
        }

        public IEnumerator<KeyValuePair<string, SummarySeed>> GetEnumerator()
        {
            foreach (var (name, seed) in stored)
                yield return new(name, reanchored(seed));
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// Completed-summary memo for the summary channel. EVERY summary is computed in a completed
    /// structural context (<see cref="SummaryWalkMemos.CompletedContext"/>): there is ONE summary
    /// mode, and an entry is the finished summary of one occurrence, keyed by its facts and scope key
    /// (<see cref="ContextualAlgorithmSummaries"/>; reference identity, like every other front-end
    /// memo: two structurally equal but distinct nodes summarize independently, while host-DAG
    /// sharing is by reference). A summary whose computation used no context is kept by ALGORITHM
    /// node REFERENCE instead and serves every occurrence of that node
    /// (<see cref="IndependentAlgorithmSummaries"/>): the summary walk never queries what ancestors
    /// own — a free parameter reference is reported as a required ancestor-owned name regardless of
    /// the ancestor context — so such a summary carries no caller state. Conditional BRANCH bodies
    /// summarize under their per-branch binder names (a genuinely context-sensitive input) and have
    /// their own tables. Entries are admitted only AFTER a summary is fully computed (local fixed
    /// point converged, self-owned parameters stripped); the structural preflight guarantees
    /// acyclic inputs, so a node can never be reached again while its own summary is still
    /// in flight. Lifetime is the caller's: <see cref="PropertyExposureResolver"/> creates
    /// ONE memo per resolution (never static, never cross-run) so each context-independent
    /// summary is computed once per resolution instead of once per ancestor level, and a
    /// standalone <see cref="BuildSummaries"/> call creates its own. Stored seeds follow the
    /// clone discipline documented on <see cref="SummarySeed"/>.
    /// </summary>
    internal sealed class SummaryMemo(FrontEndTraversalObservations? observations = null)
    {
        private SummarySeed.NavigationViews? _navigationViews;
        internal SummarySeed ForNavigation(SummarySeed member) => member.NeedsNavigationView
            ? (_navigationViews ??= new(observations, Storage, CancellationToken)).Get(member) : member;

        /// <summary>
        /// The ledger of the operation this memo's resolution completes, for storage a single level's solve holds
        /// (<see cref="SeedStorage"/>); null for a standalone analysis, which has no operation.
        /// </summary>
        internal StaticQueryResourceBudget? Ledger { get; init; }

        /// <summary>
        /// EXPOSURE STORAGE (<c>PropertyExposureResolver.ExposureRun.Storage</c>): the slots of <see cref="Ledger"/> held for
        /// what this memo keeps as long as its resolution; null without a ledger.
        /// </summary>
        internal StaticQueryResourceBudget.Lease? Storage { get; init; }

        /// <summary>
        /// The source-processing token of the exposure resolution this memo spans (none for a standalone
        /// <see cref="BuildSummaries"/> call), observed when a level expansion starts and before each name it carries
        /// outward (<see cref="ExpandAtLevel"/>).
        /// </summary>
        internal CancellationToken CancellationToken { get; init; }

        internal void ObserveCancellation()
            => FrontEndTraversalObservations.ObserveCancellation(
                observations, FrontEndCancellationCheckpoint.SummaryChannel, CancellationToken);

        // ── Completed provider summaries (CompletedProviderSummaries) ──

        /// <summary>
        /// The materialization attempt's view of its loader's completed provider summaries; null in every resolution
        /// that is not a deferred branch's materialization (the eager parse, a standalone analysis, the semantic model),
        /// which then computes every summary itself, exactly as before the share existed.
        /// </summary>
        internal CompletedProviderSummaries.Attempt? CompletedProviders { get; init; }

        /// <summary>Earlier successful exposure inputs of this loader, indexed by the exact resolved view.</summary>
        internal ModuleUnitRegistry? PublishedModules { get; init; }

        internal bool HasEmptyCompletedModuleOutput(Algorithm body)
            => _providerWindow is null && CompletedProviders is not null
                && body is Algorithm.User { IsModuleElaborated: true, Opens.Count: 0, Output.Count: 0 }
                && PublishedModules?.HasCompleted(body) == true;

        /// <summary>The unsealed unit this resolution completes (a materialization's own facts); null without one.</summary>
        internal CompletedStaticStructures? CompletingUnit { get; init; }

        /// <summary>The facts a context's lookups read: the table itself, or the one a requirement view projects.</summary>
        internal static StaticLookupFacts SourceOf(StaticLookupFacts facts)
            => facts is RequirementLookupFacts projected ? projected.Source : facts;

        /// <summary>
        /// TEST SEAM (<see cref="CompletedProviderSummaries.ModeForTesting"/>): every adopted summary is also computed by
        /// this resolution and compared with what it adopted. Never set by production code.
        /// </summary>
        internal bool VerifiesAdoptedProviders { get; init; }

        // The exact-context computation in progress that may be kept (its facts and key), how many of the share's
        // conditions it has broken so far, the contextual results computed since it began, and the contextual results of
        // every earlier window of this resolution that kept all of them (each was computed under the share's conditions,
        // so a later window may read it).
        private (CompletedStaticStructures Source, StaticScopeKey Key)? _providerWindow;
        private long _providerWindowTaints;
        private HashSet<object>? _providerWindowResults;
        private HashSet<object>? _keptWindowResults;

        /// <summary>
        /// The share key of an exact-context request for <paramref name="algorithm"/> at <paramref name="context"/>, or
        /// null when its summary cannot be kept or adopted: no share (not a materialization), facts that are neither a
        /// sealed table nor this resolution's own unit, or a context that is not completed inherited content
        /// (<see cref="CompletedStaticStructures.HoldsInheritedCompletedBody"/>).
        /// </summary>
        internal CompletedProviderSummaries.Key? CompletedProviderKey(CompletedStructureContext context, Algorithm algorithm)
        {
            if (CompletedProviders is null || CompletingUnit is not { } unit
                || SourceOf(context.Facts) is not CompletedStaticStructures source)
                return null;
            var own = ReferenceEquals(source, unit);
            if (!own && !source.IsSealed || !source.HoldsInheritedCompletedBody(context.Key, algorithm))
                return null;
            return new(own ? null : source, context.Key);
        }

        /// <summary>
        /// The summary an earlier operation kept for <paramref name="provider"/>, re-anchored at this resolution's
        /// contexts seed by seed, as each one is read (see <see cref="CompletedProviderSummaries"/>).
        /// </summary>
        internal bool TryAdoptCompletedProvider(CompletedProviderSummaries.Key provider,
            [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out AlgorithmSummary? adopted, out bool independent)
        {
            adopted = null;
            independent = false;
            if (CompletedProviders is not { } share || !share.TryGet(provider, out var entry))
                return false;

            observations?.RecordCompletedProviderSummaryAdoption();
            independent = entry.Independent;
            var copies = new Dictionary<SummarySeed, SummarySeed>(ReferenceEqualityComparer.Instance);
            Func<PendingReference, PendingReference> reanchor = pending =>
            {
                observations?.RecordCompletedProviderReferenceReanchor();
                var source = SourceOf(pending.Origin.Facts);
                // The computing unit's own table stands for "the asking unit": this resolution's. Every other origin
                // names a sealed table, which is the same object for every operation that inherits it.
                if (ReferenceEquals(source, entry.ComputedBy))
                    source = CompletingUnit!;
                return new PendingReference(pending.Head, pending.Members,
                    RequirementContext(source.Context(pending.Origin.Key))!, pending.BoundOwners, pending.OpenPath, pending.Selection);
            };
            Func<SummarySeed, SummarySeed> reanchored = seed => seed.Reanchored(reanchor, copies, entry.AnchoredSeeds, CancellationToken);
            var stored = entry.Summary;
            adopted = new AlgorithmSummary(() => reanchored(stored.OutputSeed),
                stored.MemberSeeds.Count == 0 ? AlgorithmSummary.NoMembers : new ReanchoredMemberSeeds(stored.MemberSeeds, reanchored));
            return true;
        }

        /// <summary>
        /// Opens the window of an exact-context computation that may be kept; <see cref="CloseProviderWindow"/> ends it.
        /// Exact-context requests come from the exposure resolver's charging calls, never from inside a summary walk, so
        /// a window never nests.
        /// </summary>
        internal void OpenProviderWindow(CompletedProviderSummaries.Key provider)
        {
            if (_providerWindow is not null)
                throw new InvalidOperationException("Internal error: an exact-context summary request was made inside another one.");
            _providerWindow = (provider.Sealed ?? CompletingUnit!, provider.Scope);
            _providerWindowTaints = 0;
            _providerWindowResults?.Clear();
        }

        /// <summary>Ends the window; true when the computation kept every condition of the share.</summary>
        internal bool CloseProviderWindow()
        {
            _providerWindow = null;
            var kept = _providerWindowTaints == 0;
            if (kept && _providerWindowResults is { Count: > 0 } results)
                (_keptWindowResults ??= new(ReferenceEqualityComparer.Instance)).UnionWith(results);
            _providerWindowResults?.Clear();
            return kept;
        }

        // A contextual result computed inside the window: a later hit of it, in this window or after a window that kept
        // every condition, was computed under the share's conditions.
        internal void NoteProviderWindowResult(object result)
        {
            if (_providerWindow is not null)
                (_providerWindowResults ??= new(ReferenceEqualityComparer.Instance)).Add(result);
        }

        // A summary this resolution adopted or kept: it is a summary of completed content computed under the share's
        // conditions, so a later window that reads it from the memo stays within them.
        internal void NoteKeptProviderResult(object result)
            => (_keptWindowResults ??= new(ReferenceEqualityComparer.Instance)).Add(result);

        // A contextual memo hit inside the window: an entry computed outside every such window was computed under
        // conditions nobody recorded, so the window's summary is not kept.
        internal void NoteProviderWindowReuse(object result)
        {
            if (_providerWindow is not null && _providerWindowResults?.Contains(result) != true
                && _keptWindowResults?.Contains(result) != true)
                _providerWindowTaints++;
        }

        /// <summary>
        /// TEST SEAM (<see cref="VerifiesAdoptedProviders"/>): whether <paramref name="adopted"/> is, seed by seed, the
        /// summary this resolution computed itself: the same member names; in every seed the same required names,
        /// visible names and owner-qualified parameters; and the same references in the same order, each anchored one at
        /// the same facts object and key with the same path, bound owners and selection. Returns the first difference.
        /// </summary>
        internal static string? AdoptedSummaryDifference(AlgorithmSummary adopted, AlgorithmSummary computed)
        {
            if (SeedDifference(adopted.OutputSeed, computed.OutputSeed) is { } output)
                return "output seed: " + output;
            if (adopted.MemberSeeds.Count != computed.MemberSeeds.Count)
                return $"member count {adopted.MemberSeeds.Count} / {computed.MemberSeeds.Count}";
            foreach (var (name, seed) in computed.MemberSeeds)
            {
                if (!adopted.MemberSeeds.TryGetValue(name, out var other))
                    return $"member '{name}' missing";
                if (SeedDifference(other, seed) is { } member)
                    return $"member '{name}': {member}";
            }

            return null;

            static string? SeedDifference(SummarySeed left, SummarySeed right)
            {
                // Clones fold their own copies: the compared seeds are never mutated.
                left = left.Clone();
                right = right.Clone();
                if (!left.RequiredAncestorOwnedParameterNames.SetEquals(right.RequiredAncestorOwnedParameterNames))
                    return "required names";
                if (!left.VisiblePropertyDependencyNames.SetEquals(right.VisiblePropertyDependencyNames))
                    return "visible names";
                if (!left.OwnerQualifiedParameters.SetEquals(right.OwnerQualifiedParameters))
                    return "owner-qualified parameters";
                var (leftReferences, rightReferences) = (left.PendingReferences.ToArray(), right.PendingReferences.ToArray());
                if (leftReferences.Length != rightReferences.Length)
                    return $"reference count {leftReferences.Length} / {rightReferences.Length}";
                for (var i = 0; i < leftReferences.Length; i++)
                {
                    var (a, b) = (leftReferences[i], rightReferences[i]);
                    if (a.ContentKey != b.ContentKey)
                        return $"reference {i} content";
                    var (anchoredLeft, anchoredRight) = (a as PendingReference, b as PendingReference);
                    if (anchoredLeft is null != anchoredRight is null)
                        return $"reference {i} anchoring";
                    if (anchoredLeft is not null && anchoredRight is not null
                        && (!ReferenceEquals(anchoredLeft.Origin.Facts, anchoredRight.Origin.Facts)
                            || !ReferenceEquals(anchoredLeft.Origin.Key, anchoredRight.Origin.Key)
                            || anchoredLeft.OpenPath != anchoredRight.OpenPath || anchoredLeft.Selection != anchoredRight.Selection))
                        return $"reference {i} origin";
                }

                return null;
            }
        }

        // The walk enters `body` at `context` inside the window: its facts must be sealed (or the window's own
        // context), hold exactly this body and not be provisional.
        private void NoteProviderWindowBody(CompletedStructureContext context, Algorithm body)
        {
            if (_providerWindow is not { } window)
                return;
            // A synthetic deconstruction helper has no published context of its own, and its summary is the constant
            // empty one, returned before anything is read (CollectScopeBodySummary).
            if (body is Algorithm.User { AssignmentDeconstructionTarget: not null })
                return;
            if (SourceOf(context.Facts) is not CompletedStaticStructures source
                || !source.IsSealed && !(ReferenceEquals(source, window.Source) && ReferenceEquals(context.Key, window.Key))
                || source.Facts(context.Key) is not { Body: { } view, IsProvisional: false }
                || !ReferenceEquals(view, body))
                _providerWindowTaints++;
        }

        /// <summary>
        /// The form in which <paramref name="summary"/> is kept for later operations: every anchored reference at the
        /// TABLE its origin reads (a sealed one, or <paramref name="unit"/>, the computing unit's own, which seals when
        /// its attempt publishes, the only time the summary becomes visible), never at this resolution's requirement
        /// view of it. A view is the memo's own object, with the provisional bodies its walks registered: kept seeds
        /// would retain it, and with it this attempt's context. Seeds that carry no anchored reference are kept as they
        /// are. Null when an origin reads facts that are neither a sealed table nor the unit: the summary is not kept.
        /// </summary>
        internal CompletedProviderSummaries.Entry? StoredForm(AlgorithmSummary summary, bool independent, CompletedStaticStructures unit)
        {
            var completed = true;
            var copies = new Dictionary<SummarySeed, SummarySeed>(ReferenceEqualityComparer.Instance);
            Func<PendingReference, PendingReference> atTable = reference =>
            {
                var facts = reference.Origin.Facts;
                if (SourceOf(facts) is not CompletedStaticStructures table || !table.IsSealed && !ReferenceEquals(table, unit))
                {
                    completed = false;
                    return reference;
                }

                return ReferenceEquals(table, facts) ? reference
                    : new PendingReference(reference.Head, reference.Members, table.Context(reference.Origin.Key),
                        reference.BoundOwners, reference.OpenPath, reference.Selection);
            };
            var output = summary.OutputSeed.Reanchored(atTable, copies, null, CancellationToken);
            var members = AlgorithmSummary.NoMembers;
            if (summary.MemberSeeds.Count != 0)
            {
                var stored = new Dictionary<string, SummarySeed>(summary.MemberSeeds.Count, StringComparer.Ordinal);
                foreach (var (name, seed) in summary.MemberSeeds)
                    stored.Add(name, seed.Reanchored(atTable, copies, null, CancellationToken));
                members = stored;
            }

            if (!completed) return null;
            var anchored = new HashSet<SummarySeed>(ReferenceEqualityComparer.Instance);
            foreach (var (original, stored) in copies)
            {
                CancellationToken.ThrowIfCancellationRequested();
                if (!ReferenceEquals(original, stored)) anchored.Add(stored);
            }
            return new(new AlgorithmSummary(output, members), independent, unit, anchored);
        }

        /// <summary>The bodies of the exposure input reached through several paths; null outside exposure, or when none is.</summary>
        internal SharedBodyCensus? SharedBodies;
        private RegionFreeNames? _regionNames;
        private Dictionary<CompletedBodyRegion, CompletedStructureContext>? _sharedRegions;

        /// <summary>
        /// The context whose summary stands for <paramref name="context"/>: the first one of the same shared body whose free
        /// names select the same declarations (<see cref="CompletedBodyRegion"/>). A summary's anchored origins lie in that
        /// representative, whose chain answers every escaping name exactly as this context's does, and every context below
        /// a representative is summarized once. Only the summary memo uses it: actual keys and publications stay distinct.
        /// </summary>
        internal CompletedStructureContext SharedRegionContext(CompletedStructureContext context, Algorithm body)
        {
            if (body.IsModuleRoot || SharedBodies?.Holds(body) != true) return context;
            // The representative depends on which contexts this resolution's input reached first: never kept.
            if (_providerWindow is not null) _providerWindowTaints++;
            _regionNames ??= new(new NameSetInterner());
            if (CompletedBodyRegion.Of(context.Facts, context.Key, body, _regionNames) is not { } region) return context;
            _sharedRegions ??= new();
            return _sharedRegions.TryAdd(region, context) ? context : _sharedRegions[region];
        }

        internal readonly BranchContextInterner BranchContexts = new();
        // Completed requirements carry an exact origin until exposure settlement. Their summaries
        // are occurrence-contextual: one entry per completed context.
        internal Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), AlgorithmSummary>? ContextualAlgorithmSummaries;

        // Q8 work sharing. A summary whose computation neither observed nor captured a contextual
        // selection is a function of the immutable body, not of the path by which it was reached,
        // so it is kept by body reference and serves every occurrence of that body.
        // ContextUses is a transitive effect: anchoring an escaping reference, observing a
        // selection, or reading a context-dependent cached result prevents independent reuse.
        // Such a summary is still computed in its occurrence's context: no walk runs without one.
        internal Dictionary<Algorithm, AlgorithmSummary>? IndependentAlgorithmSummaries;
        internal Dictionary<BranchBodySummaryKey, SummarySeed>? IndependentBranchSummaries;

        /// <summary>
        /// Completed call and dot-call argument-bundle seeds whose transparent walk used no context, by
        /// bundle reference (FE-2), kept for the memo lifetime: K owners sharing one synthesized argument
        /// bundle summarize it once, never once per owner region (FE-3). A bundle whose walk used a context
        /// stays in its region (<see cref="SummaryWalkMemos.ArgumentBundleSeeds"/>).
        /// </summary>
        internal Dictionary<OutputBundle, SummarySeed>? IndependentArgumentBundles;
        // In open-target recovery a block contributes no requirements. Even a context-independent
        // bundle computed there can differ from that bundle's seed in an ordinary row.
        internal Dictionary<OutputBundle, SummarySeed>? OpenTargetArgumentBundles;
        internal long ContextUses;
        internal void UseContext() => ContextUses++;

        internal bool BranchParametersAgree(Algorithm body, IReadOnlySet<string> binders,
            CompletedStructureContext context)
        {
            var parameters = context.Facts.Facts(context.Key)?.Parameters;
            if (parameters is null) return false;
            var own = ParameterNamesOf(body, observations);
            return parameters.Count == own.Count + binders.Count - binders.Count(own.Contains)
                && own.All(parameters.Contains) && binders.All(parameters.Contains);
        }

        private readonly Dictionary<object, bool> _bindingFree = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<(StaticLookupFacts Facts, StaticScopeKey Parent, Algorithm Body),
            List<CompletedStructureContext>> _bindingFreeRegions = new();

        // A binder-free branch introduces no binding identity to rename. The same immutable
        // binding-free subtree under the exact same parent is therefore the same Q8 equation
        // environment, even when literal patterns give it distinct structural graph keys.
        // This is only a summary representative: the actual keys/publications and runtime
        // branch scopes remain distinct. Unknown stays Unknown; availability must agree.
        internal CompletedStructureContext SummaryRegion(CompletedStructureContext context, Algorithm body)
        {
            context = RequirementContext(context, body);
            if (context is not { Key.BindingRegion: not null, Key.Parent: { } parent } at
                || at.Facts.Facts(at.Key) is not { Body: { } view, Parameters.Count: 0 } facts
                || !ReferenceEquals(view, body) || !BindingFree(body)) return context;
            var key = (at.Facts, parent, body);
            if (!_bindingFreeRegions.TryGetValue(key, out var regions))
                _bindingFreeRegions.Add(key, regions = []);
            foreach (var previous in regions)
            {
                // Another context of the same body under the same parent (a body several branches share): which of them
                // stands for the region depends on the order this resolution met them, so the window's summary is not kept.
                if (_providerWindow is not null && !ReferenceEquals(previous.Key, at.Key)) _providerWindowTaints++;
                var before = previous.Facts.Facts(previous.Key)!;
                if (ReferenceEquals(before.Body, body) && before.Parameters.Count == 0
                    && before.IsProvisional == facts.IsProvisional
                    && SameSelection(before.Receiver, previous.Key, facts.Receiver, at.Key)
                    && SameSelection(before.Open, previous.Key, facts.Open, at.Key)
                    && before.Providers.SequenceEqual(facts.Providers)
                    && SameNames(before.UnavailableOpenNames, facts.UnavailableOpenNames)
                    && SameNames(before.AmbiguousOpenNames, facts.AmbiguousOpenNames)) return previous;
            }
            regions.Add(at);
            return at;
        }

        private static bool SameNames(IReadOnlySet<string>? left, IReadOnlySet<string>? right)
            => ReferenceEquals(left, right) || left is not null && right is not null && left.SetEquals(right);

        private static bool SameSelection(CompletedStaticStructures.Selection left, StaticScopeKey leftScope,
            CompletedStaticStructures.Selection right, StaticScopeKey rightScope)
            => left.Kind == right.Kind && Equals(left.Identity, right.Identity)
                && (ReferenceEquals(left.Target, right.Target)
                    || ReferenceEquals(left.Target, leftScope) && ReferenceEquals(right.Target, rightScope));

        private bool BindingFree(Algorithm body)
        {
            if (_bindingFree.TryGetValue(body, out var known)) return known;
            var pending = new Stack<object>();
            var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
            pending.Push(body);
            while (pending.TryPop(out var node))
            {
                if (!seen.Add(node)) continue;
                if (_bindingFree.TryGetValue(node, out known))
                {
                    if (known) continue;
                    return _bindingFree[body] = false;
                }
                if (node is Algorithm.User { ParameterPatterns.Count: > 0 }
                    || node is Algorithm.Conditional family && family.Branches.Any(branch => branch.Pattern.BoundNames().Any()))
                    return _bindingFree[body] = false;
                for (var i = 0; AstStructuralPreflight.TryGetChild(node, i, out var child); i++) pending.Push(child);
            }
            foreach (var node in seen) _bindingFree[node] = true;
            return true;
        }

        private readonly Dictionary<StaticLookupFacts, ElaboratedPropertyScope> _lookupRoots = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), Algorithm> _requirementViews = new();
        private readonly Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), ElaboratedPropertyScope> _requirementLevels = new();
        private readonly Dictionary<StaticLookupFacts, RequirementLookupFacts> _requirementFacts = new(ReferenceEqualityComparer.Instance);

        [return: System.Diagnostics.CodeAnalysis.NotNullIfNotNull(nameof(context))]
        internal CompletedStructureContext? RequirementContext(CompletedStructureContext? context, Algorithm? body = null)
        {
            if (context is not { } at) return null;
            if (body is not null) NoteProviderWindowBody(at, body);
            var source = at.Facts is RequirementLookupFacts existing ? existing.Source : at.Facts;
            if (source is not CompletedStaticStructures { HasProvisional: true }) return at;
            if (!_requirementFacts.TryGetValue(source, out var projection))
                _requirementFacts.Add(source, projection = new(source, _requirementViews));
            if (body is not null && source.Facts(at.Key)?.IsProvisional == true)
            {
                if (!ReferenceEquals(OpenProviderIdentity.DeclarationOf(body), at.Key.Declaration))
                    throw new InvalidOperationException("A provisional requirement frame must preserve its admitted declaration.");
                if (_requirementViews.TryAdd((source, at.Key), body)) projection.Revision++;
            }
            return projection.Context(at.Key);
        }

        // A Q8-only view of genuine Q1-Q7 answers plus the provisional tree the summary walk
        // received. It creates no answer, changes no completion eligibility and never escapes
        // the summary memo into a program, continuation or runtime activation.
        private sealed class RequirementLookupFacts(StaticLookupFacts source,
            Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), Algorithm> views) : StaticLookupFacts
        {
            internal StaticLookupFacts Source => source;
            internal int Revision;
            private int _cachedVersion = -1;
            private readonly Dictionary<StaticScopeKey, CompletedStaticStructures.BodyFacts> _projected = new(ReferenceEqualityComparer.Instance);
            internal override StaticScopeKey PreludeKey => source.PreludeKey;
            internal override IEnumerable<StaticScopeKey> Scopes => source.Scopes;
            internal override int ViewVersion => unchecked(source.ViewVersion + Revision);
            internal override void EnsureUsable() => source.EnsureUsable();
            internal override StaticScopeKey? Child(StaticScopeKey parent, Algorithm body, Pattern? pattern = null) => source.Child(parent, body, pattern);
            internal override CompletedStaticStructures.BodyFacts? Facts(StaticScopeKey key)
            {
                if (_cachedVersion != source.ViewVersion) { _projected.Clear(); _cachedVersion = source.ViewVersion; }
                if (_projected.TryGetValue(key, out var known)) return known;
                var facts = source.Facts(key);
                if (facts is not { IsProvisional: true } || !views.TryGetValue((source, key), out var body)) return facts;
                return _projected[key] = facts with { Body = body,
                    Receiver = facts.RequirementReceiver ?? CompletedStaticStructures.Selection.Unavailable,
                    Open = facts.RequirementOpen ?? CompletedStaticStructures.Selection.Unavailable };
            }
        }

        private ElaboratedPropertyScope LookupScope(CompletedStructureContext origin)
            => RequirementLevel(origin);

        internal ElaboratedPropertyScope RequirementLevel(CompletedStructureContext origin)
        {
            origin = RequirementContext(origin)!;
            if (!_lookupRoots.TryGetValue(origin.Facts, out var root))
            {
                root = ElaboratedScopeLookup.CreateScope(origin.Facts.Prelude,
                    completedContext: origin.Facts.Context(origin.Facts.PreludeKey),
                    memberIndexes: new OpenMemberIndexCache(observations), observations: observations);
                _lookupRoots.Add(origin.Facts, root);
                _requirementLevels.Add((origin.Facts, origin.Facts.PreludeKey), root);
            }
            // A level built before: the walk below would stop at once and return it. Answered without its stack, since
            // every settlement frame and summary input reads its origin's level here.
            if (_requirementLevels.TryGetValue((origin.Facts, origin.Key), out var built))
                return built;
            var pending = new Stack<StaticScopeKey>();
            var key = origin.Key;
            while (!_requirementLevels.ContainsKey((origin.Facts, key)))
            {
                pending.Push(key);
                key = key.Parent ?? throw new InvalidOperationException("A requirement frame must reach its admitted prelude.");
            }
            var level = _requirementLevels[(origin.Facts, key)];
            while (pending.TryPop(out key))
            {
                var facts = origin.Facts.Facts(key);
                var body = facts?.Body
                    ?? throw new InvalidOperationException("An unavailable requirement frame has no admitted provisional view.");
                level = ElaboratedScopeLookup.CreateScope(body, level, observations: observations,
                    memberIndexes: root.MemberIndexes, completedContext: origin.Facts.Context(key));
                _requirementLevels.Add((origin.Facts, key), level);
            }
            return level;
        }

        /// <summary>
        /// The references that settle <paramref name="reference"/>: the reference rebound to the declaration Q1 selects
        /// for its head and, when that head is a bare name an open provides, the open-target walks of every level the
        /// lookup consulted, up to and including the deciding one (<see cref="PendingSelection.OpenWalks"/>). The
        /// evaluator resolves all of a consulted level's opens before it looks for the name, so their selections are
        /// checked whether or not they provide it; rebinding to the provider alone would drop them.
        /// </summary>
        internal IEnumerable<SummaryReference> SelectedReferences(SummaryReference reference)
        {
            if (reference is not PendingReference pending) return [reference];
            UseContext();
            var origin = pending.Origin;
            if (pending.OpenPath || pending.Selection != PendingSelection.Lexical
                || origin.Facts.Facts(origin.Key)?.Body is null) return [reference];
            var scope = LookupScope(origin);
            var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(scope, reference.Head, ElaboratedScopeLookup.OwnParameterBindings.Instance);
            CompletedStructureContext? selected = null;
            ElaboratedPropertyScope? deciding = null;
            if (owned.TryGetProperty(out var declaring, out _)) selected = declaring.CompletedContext;
            else if (owned.Kind == OwnedDeclarationKind.None && reference.Members.Count == 0)
            {
                // Navigating an opened head checks that member's accessibility before its
                // children. Keep its opening origin so settlement charges the head as well
                // as the remaining path. A lexical head at the provider would skip it.
                // A partial provider list cannot select an identity. Name presence alone never
                // licenses this bridge, even when one currently published provider offers it.
                for (var at = scope; at is not null; at = at.Parent)
                    if (at.CompletedContext is not { } context || context.Facts.Facts(context.Key) is not { Body: not null } facts
                        || facts.Providers.Any(provider => provider.Kind == StaticFactKind.Unknown)) return [reference];
                selected = ElaboratedScopeLookup.LookupSingleOpenMember(scope, reference.Head)?.MemberLevel.CompletedContext;
                if (selected is not null) deciding = ElaboratedScopeLookup.SelectFirstOpenLevel(scope, reference.Head).Level;
            }
            if (selected is null || ReferenceEquals(selected.Key, origin.Key)) return [reference];
            PendingReference rebound = new(reference.Head, reference.Members, selected, reference.BoundOwners);
            if (deciding is null) return [rebound];
            var references = new List<PendingReference> { rebound };
            for (var at = scope; at is not null; at = at.Parent)
            {
                if (OpenWalksMayCharge(at))
                    references.Add(OpenWalksOf(at.CompletedContext!, reference.BoundOwners));
                if (ReferenceEquals(at, deciding)) break;
            }
            return references;
        }

        /// <summary>The open-target walks of the level <paramref name="opening"/> is (<see cref="PendingSelection.OpenWalks"/>).</summary>
        internal static PendingReference OpenWalksOf(CompletedStructureContext opening, IReadOnlyList<Algorithm>? boundOwners = null)
            => new(string.Empty, [], opening, boundOwners, openPath: true, PendingSelection.OpenWalks);

        // Project a completed Q1 owner selection onto THIS live Q8 equation map. Context-bearing
        // paths, open choices and bound-owner exclusions keep their full symbolic representation.
        internal bool SelectsLocalMember(SummaryReference reference, CompletedStructureContext level)
        {
            if (reference is not PendingReference pending) return false;
            UseContext();
            var origin = pending.Origin;
            if (!pending.IsBareLexicalName || pending.BoundOwners.Count != 0
                || !ReferenceEquals(origin.Facts, level.Facts) || origin.Facts.Facts(origin.Key)?.Body is null)
                return false;
            var scope = LookupScope(origin);
            var selected = ElaboratedScopeLookup.SelectOwnedDeclaration(scope, reference.Head, ElaboratedScopeLookup.OwnParameterBindings.Instance);
            return selected.TryGetProperty(out var declaring, out var hit)
                && ReferenceEquals(declaring.CompletedContext?.Key, level.Key)
                && ReferenceEquals(level.Facts.Member(level.Key, reference.Head), declaring.CompletedContext!.Facts.Member(level.Key, hit.Property.Name));
        }

        internal FrontEndTraversalObservations? Observations => observations;

        private Dictionary<(StaticLookupFacts Facts, int Version, StaticScopeKey Key, bool Opened), (StaticScopeKey Key, string Name, StaticScopeKey Declaring)?>? _referenceTerminals;
        private Dictionary<(StaticLookupFacts Facts, int Version, StaticScopeKey Key), bool>? _openWalkCharges;

        /// <summary>
        /// The reference whose VALUE requirement is what crossing the declaration <paramref name="key"/> (its name
        /// <paramref name="name"/>, declared at <paramref name="declaring"/>) as a receiver or open head charges, or null
        /// when the crossing selects nothing. A transparent reference's target walk selects in the reference's own scope
        /// (<c>aliasStepNavigateWith</c>, <c>openNavigateWith</c>), access-checking each member it selects: a target
        /// that selects a member, or whose head the owner walk does not find (an open provides it), selects exactly
        /// what the reference's VALUE requires, its head's value never being read. A member-less target naming a
        /// lexically found declaration selects nothing itself, so the walk follows it while it is a reference; a
        /// declaration that is not a transparent reference ends it with nothing charged. When the crossing OPENS the
        /// reference (<paramref name="opened"/>: an <c>open</c> head), a reference whose target is no static path — a
        /// runtime reference: a parameter row, a parameter-rooted path, an <c>.Algorithm</c> link, or a static chain
        /// that names one — also ends it with nothing charged: <c>openStructure</c> opens such a reference's OWN
        /// namespace, never establishing its target or reading its row (OD-C; owner decision 3, 2026-11-13). A
        /// receiver crossing keeps it as its terminal, since the evaluator reads that receiver at run time. Completed
        /// facts only; static chains end (OD-D) and a revisited key ends the walk. Every key a walk passes records the
        /// terminal, per completed view, version and mode, so a chain of N links costs O(N) over all of its crossings.
        /// </summary>
        internal (StaticScopeKey Key, string Name, StaticScopeKey Declaring)? ReferenceTerminal(StaticLookupFacts facts,
            StaticScopeKey key, string name, StaticScopeKey declaring, bool opened)
        {
            var terminals = _referenceTerminals ??= new();
            var version = facts.ViewVersion;
            HashSet<StaticScopeKey>? walked = null;
            (StaticScopeKey Key, string Name, StaticScopeKey Declaring)? terminal = null;
            while (true)
            {
                ObserveCancellation();
                if (terminals.TryGetValue((facts, version, key, opened), out var known)) { terminal = known; break; }
                (walked ??= new(ReferenceEqualityComparer.Instance)).Add(key);
                if (facts.Facts(key)?.Body is not Algorithm.Alias { IsReference: true } reference) break;
                // The evaluator's own test (OpenStructure): only a static-path target is followed when opened.
                if (opened && !StaticAliasTargets.IsStaticPath(reference.Target)) break;
                if (reference.Target.UnwrapGraceOperand() is Expr.Resolve(var head)
                    && ElaboratedScopeLookup.SelectOwnedDeclaration(RequirementLevel(facts.Context(key)), head,
                        ElaboratedScopeLookup.OwnParameterBindings.Instance).TryGetProperty(out var level, out var hit)
                    && level.CompletedContext?.Key is { } next && facts.Member(next, hit.Property.Name) is { } nextKey)
                {
                    if (walked.Contains(nextKey)) break;
                    (key, name, declaring) = (nextKey, hit.Property.Name, next);
                    continue;
                }
                terminal = (key, name, declaring);
                break;
            }
            foreach (var passed in walked ?? []) terminals[(facts, version, passed, opened)] = terminal;
            return terminal;
        }

        /// <summary>
        /// Whether the open target <paramref name="target"/> of the level <paramref name="opening"/> can charge its walk:
        /// a dotted target selects members; a member-less one charges only when its head is a transparent reference
        /// whose target walk selects (<see cref="ReferenceTerminal"/>, opened: a runtime reference selects nothing). A
        /// block head is rooted at the prelude, so nothing of the reader's chain is visible inside it.
        /// </summary>
        internal bool OpenTargetMayCharge(ElaboratedPropertyScope opening, Expr target)
        {
            if (target.OpenTargetHead(out var steps) is not Expr.Resolve(var head)) return false;
            if (steps.Count > 0) return true;
            return opening.CompletedContext is { Facts: var facts }
                && ElaboratedScopeLookup.ResolveOpenProviderHead(opening, new Expr.Resolve(head), out var declaring) is not null
                && declaring.CompletedContext?.Key is { } declaringKey && facts.Member(declaringKey, head) is { } headKey
                && ReferenceTerminal(facts, headKey, head, declaringKey, opened: true) is not null;
        }

        /// <summary>Whether any open target of <paramref name="opening"/> can charge its walk, once per level and view.</summary>
        internal bool OpenWalksMayCharge(ElaboratedPropertyScope opening)
        {
            if (opening.Opens.Count == 0 || opening.CompletedContext is not { } context) return false;
            var charges = _openWalkCharges ??= new();
            var key = (context.Facts, context.Facts.ViewVersion, context.Key);
            if (!charges.TryGetValue(key, out var known))
            {
                known = false;
                foreach (var target in opening.Opens)
                    if (OpenTargetMayCharge(opening, target)) { known = true; break; }
                charges.Add(key, known);
            }
            return known;
        }

        // Pure anchoring of an immutable completed seed. The exact source version and the entire
        // intervening owner path (declaring -> ancestor) decide it; no live requirement set is cached.
        internal Dictionary<(StaticLookupFacts Facts, int Version, SummarySeed Seed, StaticScopeKey? Declaring,
            StaticScopeKey Ancestor), SummarySeed>? AnchoredRequirements;

        /// <summary>
        /// Completed contextual branch computations retain their exact binding-region key.
        /// A computation certified free of contextual effects goes instead into
        /// <see cref="IndependentBranchSummaries"/>, by body reference and binder-name set,
        /// after agreement with the authoritative parameter facts. Ordinary property summaries
        /// use a separate cache. All stored seeds follow the same pristine-clone discipline.
        /// </summary>
        internal Dictionary<BranchBodySummaryKey, SummarySeed>? CompletedBranchBodySummaries;

        /// <summary>
        /// FE-3: whether a COMPLETED seed carries nothing but required names that an owner's name
        /// set covers, by (seed, set) reference pair — see <see cref="SummarySeed.DropOwnedAbsorbedParts"/>.
        /// </summary>
        internal Dictionary<(SummarySeed Part, IReadOnlySet<string> Owned), bool>? OwnedPureParts;

        internal bool IsOwnedPureRequirement(SummarySeed part, IReadOnlySet<string> owned)
        {
            // A composed owner signature's names are its owner-local head over a SHARED tail: the part
            // is decided against the tail once (per part and tail), and only the names the tail does not
            // cover are tested against this owner's own set — never the part's full width per owner.
            if (owned is ImplicitSignatureTemplate.NameSetView { Tail: { } tail })
            {
                if (ResidualOf(part, tail) is not { } residual)
                    return false;
                foreach (var name in residual)
                {
                    observations?.RecordSummaryResidualNameProbe();
                    if (!owned.Contains(name))
                        return false;
                }

                return true;
            }

            OwnedPureParts ??= new(OwnedPartKeyComparer.Instance);
            if (!OwnedPureParts.TryGetValue((part, owned), out var pure))
            {
                pure = part.IsPureRequirementWithin(owned, observations);
                OwnedPureParts.Add((part, owned), pure);
            }

            return pure;
        }

        /// <summary>
        /// FE-3: when a COMPLETED part carries only required names and an owner's TEMPLATE name set covers it only in part,
        /// the names the set leaves uncovered — the owner's real collisions with the part, which survive the owner's strip —
        /// in walk order; null otherwise (anything but required names, every name covered, or a name set that is not a shared
        /// signature template's). A flat template's answer is read once per (part, template set) for every owner of the
        /// template; a composed one's is its shared tail's residual, tested against the owner's head, like
        /// <see cref="IsOwnedPureRequirement"/>. An owner whose set is its own keeps folding the part, so nothing per owner
        /// is retained here.
        /// </summary>
        internal string[]? PartlyOwnedResidual(SummarySeed part, IReadOnlySet<string> owned)
        {
            if (owned is not ImplicitSignatureTemplate.NameSetView template)
                return null;
            if (template.Tail is not { } tail)
                return ResidualOf(part, owned) is { Length: > 0 } residual ? residual : null;
            if (ResidualOf(part, tail) is not { } tailResidual)
                return null;
            List<string>? outside = null;
            foreach (var name in tailResidual)
            {
                observations?.RecordSummaryResidualNameProbe();
                if (!owned.Contains(name))
                    (outside ??= []).Add(name);
            }

            return outside is null ? null : [.. outside];
        }

        private Dictionary<(SummarySeed Part, IReadOnlySet<string> Owned), string[]?>? _residuals;

        // The required names of a pure-requirement part that a tail name set does not cover (null
        // when the part carries anything but required names), once per (part, tail).
        private string[]? ResidualOf(SummarySeed part, IReadOnlySet<string> tail)
        {
            FrontEndStack.Ensure();
            _residuals ??= new(OwnedPartKeyComparer.Instance);
            if (!_residuals.TryGetValue((part, tail), out var residual))
            {
                residual = part.RequiredNamesOutside(tail, ResidualOf, observations);
                _residuals.Add((part, tail), residual);
            }

            return residual;
        }

        private sealed class OwnedPartKeyComparer : IEqualityComparer<(SummarySeed Part, IReadOnlySet<string> Owned)>
        {
            public static readonly OwnedPartKeyComparer Instance = new();

            public bool Equals((SummarySeed Part, IReadOnlySet<string> Owned) x, (SummarySeed Part, IReadOnlySet<string> Owned) y)
                => ReferenceEquals(x.Part, y.Part) && ReferenceEquals(x.Owned, y.Owned);

            public int GetHashCode((SummarySeed Part, IReadOnlySet<string> Owned) key)
                => HashCode.Combine(
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Part),
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Owned));
        }

        private Dictionary<Algorithm, IReadOnlySet<string>>? _ownerParameterNames;

        private static readonly IReadOnlySet<string> NoParameterNames = new HashSet<string>(StringComparer.Ordinal);

        /// <summary>
        /// <paramref name="owner"/>'s parameter NAMES, materialized once per memo lifetime (FE-1):
        /// every property summary, fixed-point iteration, and requirement strip at that owner
        /// shares this one set instead of re-reading the owner's live <c>Params</c> projection —
        /// W names allocated and scanned per property made an owner of W parameters and K
        /// properties cost K × W. Keyed by node reference: the pass never rewrites a node's
        /// parameter list while summarizing it, and a host AST is not mutated during analysis.
        /// </summary>
        internal IReadOnlySet<string> ParameterNamesOf(Algorithm owner, FrontEndTraversalObservations? observations)
        {
            if (owner is not Algorithm.User { ParameterPatterns.Count: > 0 } user)
                return NoParameterNames;

            // A shared implicit-signature template (FE-3) already holds its name set: every owner of
            // the template reads that one set instead of materializing its own.
            if (user.ParameterPatterns is ImplicitSignatureTemplate template)
                return template.Facts.NameSet;

            _ownerParameterNames ??= new(ReferenceEqualityComparer.Instance);
            if (!_ownerParameterNames.TryGetValue(owner, out var names))
            {
                IReadOnlyList<string> parameters = ParameterPattern.CapturesExpandingSharedNodesOnce(user.ParameterPatterns).Select(static capture => capture.Name).ToArray();
                observations?.RecordOwnerParameterNamesMaterialized(parameters.Count);
                names = new HashSet<string>(parameters, StringComparer.Ordinal);
                _ownerParameterNames.Add(owner, names);
            }

            return names;
        }
    }

    /// <summary>Key of <see cref="SummaryMemo.CompletedBranchBodySummaries"/>: body by reference, binders by content.</summary>
    internal sealed record BranchBodySummaryKey(Algorithm Body, int BinderNames, StaticScopeKey? Scope = null,
        StaticLookupFacts? Facts = null)
    {
        public bool Equals(BranchBodySummaryKey? other)
            => other is not null && ReferenceEquals(Body, other.Body) && BinderNames == other.BinderNames
                && ReferenceEquals(Scope, other.Scope) && ReferenceEquals(Facts, other.Facts);

        public override int GetHashCode()
            => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Body), BinderNames, Scope, Facts);
    }

    /// <summary>
    /// Reference-identity memo state for ONE summary-collection region (one algorithm-level
    /// analysis, or one <see cref="BuildSummaries"/> call's top property loop): the walk's
    /// two context flavors get separate expression maps — the region's PRIMARY (its local
    /// summaries and owned-here names) and the TRANSPARENT bundle context (empty summaries,
    /// empty owned-here — call/dot-call argument bundles and capture rows, identical however
    /// deeply they nest). Stored seeds follow a CLONE discipline: callers mutate returned
    /// seeds as accumulators, so a memo keeps a pristine clone and every reach (first or
    /// later) receives its own mutable copy — semantically identical to re-walking the
    /// equivalent duplicated tree, because seed contributions are name SETS. Whole
    /// nested-algorithm summaries (property values and <see cref="Expr.AlgorithmExpr"/>
    /// contents alike, all summarized under the empty locally-owned context) live on the
    /// region-spanning <see cref="SharedMemo"/> instead, so they are computed once per memo
    /// lifetime rather than once per region; conditional BRANCH bodies stay exempt (their
    /// binder-name context varies per branch). A region ALWAYS has its completed structural
    /// context (<see cref="CompletedContext"/>): what escapes it is anchored there, and no walk,
    /// expansion or settlement runs without one.
    /// </summary>
    internal sealed class SummaryWalkMemos(SummaryMemo sharedMemo, FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext, bool openTargetRegion = false)
    {
        public readonly CompletedStructureContext CompletedContext = completedContext;

        /// <summary>
        /// This region walks the open targets of its level that are neither name paths nor inline-headed
        /// (<see cref="CollectOpenTargetSeeds"/>). An algorithm written in such a target is declared at the prelude, not in
        /// <see cref="CompletedContext"/>, so the walk neither summarizes it nor navigates a path from it: it charges
        /// nothing.
        /// </summary>
        public readonly bool OpenTargetRegion = openTargetRegion;
        public Dictionary<Expr, SummarySeed>? TransparentSeeds;
        public Dictionary<OutputBundle, SummarySeed>? ArgumentBundleSeeds;
        public Dictionary<Expr, SummarySeed>? PrimarySeeds;

        public readonly SummaryMemo SharedMemo = sharedMemo;

        public readonly FrontEndTraversalObservations? Observations = observations;
    }

    /// <summary>
    /// The context ONE level offers to the seeds escaping from inside it: the level's
    /// algorithm (whose parameters qualify the requirements it binds) and
    /// its current local property summaries. Used by the builder for every nested level and
    /// by the exposure resolver when it expands a navigated member's seed through the
    /// algorithms of a member path.
    /// </summary>
    internal sealed class LevelContext(
        Algorithm algorithm,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        SummaryWalkMemos memos)
    {
        public Algorithm Algorithm { get; } = algorithm;

        public IReadOnlyDictionary<string, SummarySeed> LocalPropertySummaries { get; } = localPropertySummaries;

        public SummaryWalkMemos Memos { get; } = memos;

        public bool HasOpens => Algorithm.Opens.Count > 0;

        /// <summary>The level algorithm's parameter names, shared through the resolution's memo.</summary>
        public IReadOnlySet<string> ParameterNames => Memos.CompletedContext is { Key.BindingRegion: not null } context
            ? context.Facts.Facts(context.Key)?.Parameters ?? Memos.SharedMemo.ParameterNamesOf(Algorithm, Memos.Observations)
            : Memos.SharedMemo.ParameterNamesOf(Algorithm, Memos.Observations);
    }

    /// <summary>
    /// Recursive summary channel: per-property recursive ancestor-capture facts for the
    /// exposure resolver. A
    /// caller-supplied <paramref name="memo"/> extends completed-summary reuse across every
    /// <see cref="BuildSummaries"/> call of one logical analysis (the exposure resolver
    /// passes one memo per resolution, so a nested algorithm's summary is computed once
    /// rather than once per ancestor level); with no memo the call is standalone and
    /// creates its own. <paramref name="completedContext"/> is the completed structural context
    /// of <paramref name="algorithm"/> and is REQUIRED: summaries are computed in one mode only,
    /// in which every escaping name and path is anchored at the context it was written in. (The
    /// former contextless mode, whose escaping paths needed an origin from settlement,
    /// was deleted in November 2026; a standalone caller supplies
    /// <see cref="AnalyzedStaticStructures.ForBoundAst"/> of the tree it summarizes.)
    /// </summary>
    public static PropertyDependencySummaryGraph BuildSummaries(
        Algorithm algorithm,
        CompletedStructureContext completedContext,
        SummaryMemo? memo = null,
        FrontEndTraversalObservations? observations = null)
    {
        memo ??= new SummaryMemo(observations);
        var propertyNameToIndex = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var i = 0; i < algorithm.Properties.Count; i++)
            propertyNameToIndex[algorithm.Properties[i].Name] = i;

        // One memo bundle spans the whole BuildSummaries call: every property value below is
        // summarized under the same empty locally-owned context, so two properties sharing
        // ONE value algorithm summarize it once — and the caller's shared memo carries the
        // same completed summaries across nesting levels.
        var buildMemos = new SummaryWalkMemos(memo, observations, completedContext);
        var nodes = new PropertyDependencySummaryNode[algorithm.Properties.Count];
        for (var i = 0; i < algorithm.Properties.Count; i++)
        {
            buildMemos.SharedMemo.ObserveCancellation();
            nodes[i] = SummaryNode(i, CollectSharedAlgorithmSummarySeed(algorithm.Properties[i].Value, buildMemos),
                propertyNameToIndex, buildMemos, completedContext);
        }

        return new PropertyDependencySummaryGraph(algorithm.Properties, propertyNameToIndex, nodes);
    }

    /// <summary>
    /// The equation node of ONE seed of a level: a property's (<paramref name="index"/> is its index, and a read of its
    /// own name stays a visible name) or an output row's (<see cref="BuildRowSummaries"/>, index -1: every declared name
    /// it reads is a sibling).
    /// </summary>
    private static PropertyDependencySummaryNode SummaryNode(int index, SummarySeed summarySeed,
        Dictionary<string, int> propertyNameToIndex, SummaryWalkMemos buildMemos, CompletedStructureContext completedContext)
    {
        if (summarySeed.IsEmpty)
            return new PropertyDependencySummaryNode(index, [], [], [], [], []);

        var summarySiblingDependencyIndices = new HashSet<int>();
        var summaryVisiblePropertyDependencyNames = CreateNameSet();
        foreach (var dependencyName in summarySeed.VisiblePropertyDependencyNames)
        {
            if (propertyNameToIndex.TryGetValue(dependencyName, out var dependencyIndex)
                && dependencyIndex != index)
                summarySiblingDependencyIndices.Add(dependencyIndex);
            else
                summaryVisiblePropertyDependencyNames.Add(dependencyName);
        }

        return new PropertyDependencySummaryNode(
            index,
            summarySiblingDependencyIndices.OrderBy(static idx => idx).ToArray(),
            summaryVisiblePropertyDependencyNames.OrderBy(static name => name, StringComparer.Ordinal).ToArray(),
            summarySeed.RequiredAncestorOwnedParameterNames.OrderBy(static name => name, StringComparer.Ordinal).ToArray(),
            // A raw hoisted path and a nested reference rebound to this level can resolve identically.
            // The equation still visits each distinct input, in input-key order, before the settlement
            // share sees their common anchored key. This preserves the level's cancellation checkpoints.
            summarySeed.PendingReferences.SelectMany(buildMemos.SharedMemo.SelectedReferences)
                .Distinct().OrderBy(static input => input.LevelOrderPrefix, StringComparer.Ordinal)
                .ThenBy(static input => input.ContentKey, StringComparer.Ordinal)
                .Select(input => (input.ContentKey, input.At(completedContext))).ToArray(),
            summarySeed.OwnerQualifiedParameters.ToArray());
    }

    /// <summary>
    /// ROW SUMMARIES (Q-42, November 2026): the equation node of each OUTPUT ROW of <paramref name="algorithm"/>, in
    /// written order, over the level's own declarations. A row is the level's own written row, so it is walked exactly
    /// as the rows of a hoisted deconstruction right-hand side are (<see cref="CollectSharedAlgorithmSummarySeed"/>):
    /// RAW, with the level's memos and no locally owned name. A parameter it reads is therefore the level's or an
    /// ancestor's by the owner qualification every property summary uses, a call that formula lifting synthesized
    /// contributes its argument reads, a block written in the row contributes what it captures, and a declaration the
    /// row names contributes its settled summary. Built for the program root only
    /// (<c>PropertyExposureResolver.RootRowInputsOf</c>); nothing else reads a row's summary.
    /// </summary>
    internal static PropertyDependencySummaryNode[] BuildRowSummaries(
        Algorithm.User algorithm,
        CompletedStructureContext completedContext,
        SummaryMemo memo,
        FrontEndTraversalObservations? observations)
    {
        var propertyNameToIndex = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var i = 0; i < algorithm.Properties.Count; i++)
            propertyNameToIndex[algorithm.Properties[i].Name] = i;

        var rowMemos = new SummaryWalkMemos(memo, observations, completedContext);
        var noLocalSummaries = new Dictionary<string, SummarySeed>(StringComparer.Ordinal);
        var nodes = new PropertyDependencySummaryNode[algorithm.Output.Count];
        for (var row = 0; row < nodes.Length; row++)
        {
            rowMemos.SharedMemo.ObserveCancellation();
            nodes[row] = SummaryNode(-1,
                CollectSummarySeed(algorithm.Output[row], noLocalSummaries, CreateNameSet(), rowMemos, inTransparentContext: false),
                propertyNameToIndex, rowMemos, completedContext);
        }

        return nodes;
    }

    private static CompletedStructureContext ChildContext(CompletedStructureContext parent, Algorithm body,
        Pattern? pattern = null, bool transparentFamily = false)
    {
        var facts = parent.Facts is AnalyzedStaticStructures ? parent.Facts : body.CompletedStructure?.Facts ?? parent.Facts;
        if (parent.Facts is not AnalyzedStaticStructures && body.CompletedStructure is { Entry: { } entry } publication)
            return publication.Facts.Context(entry);
        var declaring = transparentFamily ? parent.Key.Parent ?? facts.PreludeKey : parent.Key;
        var key = pattern is null && ReferenceEquals(facts.Facts(declaring)?.Body, body)
            ? declaring : facts.Child(declaring, body, pattern);
        return facts.Context(key ?? new StaticScopeKey(body.IsModuleRoot ? facts.PreludeKey : declaring,
            OpenProviderIdentity.DeclarationOf(body), pattern));
    }

    /// <summary>
    /// Admits to <paramref name="memo"/> every body written in <paramref name="body"/>, a loading clause's PROVISIONAL body
    /// whose frame is <paramref name="context"/>. The program's facts name those frames and hold no body for them, and a
    /// summary walk admits one only where it reads its value (<see cref="SummaryMemo.RequirementContext"/>). The
    /// classification of the whole body settles through any of them, as it does through the bodies published for a
    /// completed one. An inline block written as an <c>open</c> target is no frame of it: it is declared at the prelude.
    /// </summary>
    internal static void AdmitProvisionalFrames(Algorithm body, CompletedStructureContext context, SummaryMemo memo)
        => new ProvisionalFrames(memo, context).Admit(body, context);

    private sealed class ProvisionalFrames(SummaryMemo memo, CompletedStructureContext region) : AstWalker
    {
        private readonly HashSet<StaticScopeKey> _admitted = new(ReferenceEqualityComparer.Instance);
        private CompletedStructureContext _context = region;
        // The expressions visited in the current frame: a shared node is walked once there.
        private HashSet<object> _visited = new(ReferenceEqualityComparer.Instance);

        protected override bool VisitsExplicitParameterDeclarations => false;

        // SHARED-DAG RULE (AstWalker audit): a clause head writes no body, so the per-path head walk is skipped.
        public override void VisitPattern(Pattern pattern) { }

        internal void Admit(Algorithm body, CompletedStructureContext context)
        {
            FrontEndStack.Ensure();
            memo.ObserveCancellation();
            // A loaded module's frames are published.
            if (body.IsModuleRoot || !_admitted.Add(context.Key)) return;
            var (enclosing, visited) = (_context, _visited);
            (_context, _visited) = (memo.RequirementContext(context, body), new(ReferenceEqualityComparer.Instance));
            try { base.VisitAlgorithm(body); }
            finally { (_context, _visited) = (enclosing, visited); }
        }

        public override void VisitAlgorithm(Algorithm algorithm) => Admit(algorithm, ChildContext(_context, algorithm));

        protected override void VisitConditionalAlgorithm(Algorithm.Conditional algorithm)
        {
            foreach (var branch in algorithm.Branches)
                Admit(branch.Body, ChildContext(_context, branch.Body, branch.Pattern, algorithm.Opens.Count == 0));
        }

        protected override void VisitProperty(Property property)
        {
            if (property.Value is not Algorithm.User { IsAssignmentDeconstructionSource: true } source)
            {
                VisitAlgorithm(property.Value);
                return;
            }

            // What a hoisted right-hand side writes is declared at the level that writes the deconstruction.
            memo.RequirementContext(ChildContext(_context, source), source);
            foreach (var row in source.Output) VisitExpr(row);
        }

        protected override void VisitOpenExpression(Expr expression) { }

        private protected override void VisitCallArguments(OutputBundle arguments)
        {
            if (_visited.Add(arguments)) base.VisitCallArguments(arguments);
        }

        public override void VisitExpr(Expr expr)
        {
            FrontEndStack.Ensure();
            if (_visited.Add(expr)) base.VisitExpr(expr);
        }
    }

    /// <summary>
    /// A fresh walk-memo bundle over a shared memo at <paramref name="completedContext"/>, for the exposure resolver's
    /// own charging calls.
    /// </summary>
    internal static SummaryWalkMemos CreateWalkMemos(SummaryMemo memo, FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext)
        => new(memo, observations, completedContext);

    /// <summary>
    /// Memo-shared nested-algorithm summary for the constant empty locally-owned context —
    /// see <see cref="SummaryMemo"/> for when that summary is shared by node reference and
    /// <see cref="SummarySeed"/> for the clone discipline. The observation counter records
    /// completed COMPUTATIONS (memo misses) only, so an observed analysis is pinned to at most
    /// one computation per distinct algorithm node and context per memo lifetime. A hoisted
    /// deconstruction source's rows are the declaring level's own written rows: they are walked
    /// RAW with that level's memos, so the paths they write are anchored where the level expands
    /// them (a nested level's member fixed point) or where its summary graph is built
    /// (<see cref="BuildSummaries"/>), and the bare names they write stay names: the level solver
    /// settles one on the chain first and otherwise as a reference anchored at the level.
    /// </summary>
    private static SummarySeed CollectSharedAlgorithmSummarySeed(
        Algorithm algorithm,
        SummaryWalkMemos memos)
    {
        // CollectScopeBodySummary derives the output seed from the opens and output rows. With neither,
        // no member can contribute a name, owner or reference to it. The member path is charged separately
        // through the exact published provider. Leave every computation inside a provider keep window intact.
        if (memos.SharedMemo.HasEmptyCompletedModuleOutput(algorithm))
        {
            memos.SharedMemo.ObserveCancellation();
            // Skipping the members also skips their context reads. The enclosing walk must not infer
            // context independence from their absence and reuse its own result under a different owner.
            memos.SharedMemo.UseContext();
            return new SummarySeed();
        }

        return algorithm is Algorithm.User { IsAssignmentDeconstructionSource: true } source
            ? CollectSummarySeed(source.Output, new Dictionary<string, SummarySeed>(StringComparer.Ordinal),
                CreateNameSet(), memos, inTransparentContext: false)
            : GetAlgorithmSummary(algorithm, memos).OutputSeed.Clone();
    }

    /// <summary>
    /// The completed summary of a node (output seed and per-member seeds), computed at most
    /// once per memo lifetime and context. Conditional families and builtins have no members.
    /// The node's context is <paramref name="exactContext"/> when the caller holds it, and
    /// otherwise the node's occurrence below the walk's own context.
    /// </summary>
    internal static AlgorithmSummary GetAlgorithmSummary(Algorithm algorithm, SummaryWalkMemos memos,
        CompletedStructureContext? exactContext = null)
    {
        var context = exactContext ?? ChildContext(memos.CompletedContext, algorithm);
        context = memos.SharedMemo.RequirementContext(context, algorithm);
        context = memos.SharedMemo.SharedRegionContext(context, algorithm);
        var independent = memos.SharedMemo.IndependentAlgorithmSummaries ??= new(ReferenceEqualityComparer.Instance);
        var canShare = context.Key.BindingRegion is null;
        if (canShare && independent.TryGetValue(algorithm, out var shared)) return shared;
        var cache = memos.SharedMemo.ContextualAlgorithmSummaries ??= new();
        var key = (context.Facts, context.Key);
        if (cache.TryGetValue(key, out var result))
        {
            memos.SharedMemo.UseContext();
            memos.SharedMemo.NoteProviderWindowReuse(result);
            return result;
        }

        // COMPLETED PROVIDER SUMMARIES: an exact-context request of a deferred materialization for completed inherited
        // content takes the summary an earlier operation of the program kept, and keeps the one it computes itself
        // (CompletedProviderSummaries). Every other request, and every other resolution, is unchanged.
        var provider = exactContext is null ? null : memos.SharedMemo.CompletedProviderKey(context, algorithm);
        if (provider is { } kept && memos.SharedMemo.TryAdoptCompletedProvider(kept, out var adopted, out var adoptedIndependent))
        {
            if (memos.SharedMemo.VerifiesAdoptedProviders)
            {
                // TEST SEAM: this resolution's own computation, exactly as without the share, beside what it adopted. It
                // runs in a window like a first computation, so what it leaves in the memo is what one would leave.
                var before = memos.SharedMemo.ContextUses;
                AlgorithmSummary own;
                memos.SharedMemo.OpenProviderWindow(kept);
                try
                {
                    own = CollectAlgorithmSummary(algorithm, CreateNameSet(), memos.SharedMemo, memos.Observations, context);
                }
                finally
                {
                    memos.SharedMemo.CloseProviderWindow();
                }
                if ((canShare && before == memos.SharedMemo.ContextUses) != adoptedIndependent)
                    throw new InvalidOperationException("An adopted completed provider summary differs from the computed one: context use.");
                if (SummaryMemo.AdoptedSummaryDifference(adopted, own) is { } difference)
                    throw new InvalidOperationException($"An adopted completed provider summary differs from the computed one: {difference}.");
            }

            // The memo holds the adopted summary where its own computation would have put it.
            if (adoptedIndependent && canShare) independent.Add(algorithm, adopted);
            else
            {
                memos.SharedMemo.UseContext();
                cache[key] = adopted;
            }
            memos.SharedMemo.NoteKeptProviderResult(adopted);
            return adopted;
        }

        var uses = memos.SharedMemo.ContextUses;
        if (!canShare) memos.SharedMemo.UseContext();
        memos.Observations?.RecordDependencyAlgorithmSummaryComputation();
        if (provider is not { } computed)
        {
            result = CollectAlgorithmSummary(algorithm, CreateNameSet(), memos.SharedMemo, memos.Observations, context);
            if (uses == memos.SharedMemo.ContextUses) independent.Add(algorithm, result);
            else cache[key] = result;
            memos.SharedMemo.NoteProviderWindowResult(result);
            return result;
        }

        memos.SharedMemo.OpenProviderWindow(computed);
        bool keeps;
        try
        {
            result = CollectAlgorithmSummary(algorithm, CreateNameSet(), memos.SharedMemo, memos.Observations, context);
        }
        finally
        {
            keeps = memos.SharedMemo.CloseProviderWindow();
        }

        var isIndependent = uses == memos.SharedMemo.ContextUses;
        if (isIndependent) independent.Add(algorithm, result);
        else cache[key] = result;
        var unit = memos.SharedMemo.CompletingUnit!;
        if (keeps && memos.SharedMemo.StoredForm(result, isIndependent, unit) is { } stored)
        {
            memos.SharedMemo.CompletedProviders!.Stage(computed, stored);
            memos.SharedMemo.NoteKeptProviderResult(result);
            memos.Observations?.RecordCompletedProviderSummaryKept();
        }

        return result;
    }

    private static SummarySeed CollectSummarySeed(
        Algorithm algorithm,
        IReadOnlySet<string> locallyOwnedNames,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext)
        => CollectAlgorithmSummary(algorithm, locallyOwnedNames, sharedMemo, observations, completedContext).OutputSeed;

    private static AlgorithmSummary CollectAlgorithmSummary(
        Algorithm algorithm,
        IReadOnlySet<string> locallyOwnedNames,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext)
    {
        FrontEndStack.Ensure();
        sharedMemo.ObserveCancellation();
        // Only the Q8 walk supplies this already detected provisional view. It is a lexical
        // requirement frame, never a successful structural body or a raw-reference fallback.
        completedContext = sharedMemo.RequirementContext(completedContext, algorithm);
        return algorithm switch
        {
            // A callable alias is summarized exactly like a body with no parameters whose one row
            // is its target reference: what the alias requires is what reading its target requires
            // (its exposure follows that read), and its own declarations are its only members.
            Algorithm.User or Algorithm.Alias => CollectScopeBodySummary(algorithm, locallyOwnedNames, sharedMemo, observations, completedContext),
            Algorithm.Conditional conditional => new AlgorithmSummary(
                CollectSummarySeed(conditional, locallyOwnedNames, sharedMemo, observations, completedContext),
                AlgorithmSummary.NoMembers),
            Algorithm.Builtin => new AlgorithmSummary(new SummarySeed(), AlgorithmSummary.NoMembers),
        };
    }

    /// <summary>
    /// The summary of a SCOPE BODY — a user algorithm, or a callable alias (whose output is its one
    /// target row and which declares no parameters) — read through the total accessors.
    /// </summary>
    private static AlgorithmSummary CollectScopeBodySummary(
        Algorithm algorithm,
        IReadOnlySet<string> locallyOwnedNames,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext)
    {
        // A synthetic assignment-deconstruction helper (`x, *y, z = RHS`) is self-contained: it
        // binds its own N-capture pattern and outputs one of those bound params, capturing no
        // ancestor-owned parameter and referencing no visible or sibling property (the shared
        // `$deconstruct$` source is referenced by the helper's ARGS, not the helper itself). Its
        // summary is therefore empty. Walking it costs O(N) per helper in its capture count
        // (the ownedHere union below and the fixed-point setup), so a wide deconstruction is
        // O(N^2) across its N sibling helpers without this leaf guard.
        if (algorithm is Algorithm.User { AssignmentDeconstructionTarget: not null })
            return new AlgorithmSummary(new SummarySeed(), AlgorithmSummary.NoMembers);

        var ownerParameterNames = sharedMemo.ParameterNamesOf(algorithm, observations);
        // The owned-here set is read only: with no locally owned names it IS the owner's parameter
        // set (a template owner's shared set), never a per-owner copy of it (FE-3).
        IReadOnlySet<string> ownedHere;
        if (locallyOwnedNames.Count == 0)
        {
            ownedHere = ownerParameterNames;
        }
        else
        {
            var union = CreateNameSet(locallyOwnedNames);
            union.UnionWith(ownerParameterNames);
            ownedHere = union;
        }

        // Ownership attribution follows the same transparency model as
        // ParameterDetector: transparent OutputBundle content (call/dot-call
        // argument bundles, surviving parenthesized groups) owns no names, so
        // its walk uses the enclosing algorithm's owned-name set. A parameter
        // reference inside such a layer therefore seeds the same
        // ancestor-capture requirement as the identical reference written
        // directly in the enclosing owner; the final
        // RemoveRequiredAncestorOwnedParameterNames strip below keeps each
        // algorithm's self-owned parameters out of the summary it returns. What
        // ancestors own is deliberately NOT an input: a parameter reference not
        // owned within this walk is reported as a required ancestor-owned name
        // regardless, which is what lets an empty-locals summary that used no
        // context be shared by node (see SummaryMemo).

        // One expression-memo bundle per algorithm-level analysis region: the property base
        // seeds and the opens/output walks below all run against this region's local-summary
        // and owned-here context (property values and nested AlgorithmExpr contents go
        // through the shared completed-summary memo instead).
        var memos = new SummaryWalkMemos(sharedMemo, observations, completedContext);
        var currentPropertySummaries = new Dictionary<string, SummarySeed>(StringComparer.Ordinal);
        var propertyBaseSeeds = new SummarySeed[algorithm.Properties.Count];
        for (var i = 0; i < algorithm.Properties.Count; i++)
        {
            var property = algorithm.Properties[i];
            currentPropertySummaries[property.Name] = new SummarySeed();
            propertyBaseSeeds[i] = CollectSharedAlgorithmSummarySeed(property.Value, memos);
        }

        if (propertyBaseSeeds.Length > 0)
            SolveMemberSeeds(algorithm, propertyBaseSeeds, currentPropertySummaries, memos);

        var seed = CollectOpenTargetSeeds(algorithm.Opens, currentPropertySummaries, ownedHere, memos);
        seed.UnionWith(CollectSummarySeed(
            algorithm.Output,
            currentPropertySummaries,
            ownedHere,
            memos,
            inTransparentContext: false));

        // A name the opens/output walk reported unresolved from a transparent layer (a capture
        // row, a call or dot-call argument bundle — walked with empty local maps, see the arms
        // below) or from a nested block (whose completed summary knows nothing of this level)
        // is a reference written in THIS algorithm's lexical context, so ownership-first
        // resolution consults this algorithm's own properties before the name may escape to
        // the enclosing level — exactly as each property base seed is expanded against the
        // same local fixed point. Without this step `G = { Q = p + 1  (Q) }` reported the bare
        // name `Q` upward: an enclosing level with no `Q` dropped it (a local-only `G` leaked
        // through `open`), and an enclosing sibling `Q` was wrongly consulted (a self-contained
        // `G` was hidden). The same expansion turns each name this level's own `open`
        // declarations may provide into a reference anchored here for provider selection during settlement.
        var finalLevel = new LevelContext(algorithm, currentPropertySummaries, memos);
        // Absorbed completed parts that only require names this level owns are exactly what the
        // expansion below would qualify and the strip after it remove: they are dropped by
        // reference, never folded (FE-3 — K owners that each absorbed one shared L-name argument
        // bundle seed would otherwise each copy, qualify, and strip its L names).
        seed.DropOwnedAbsorbedParts(ownedHere, sharedMemo);
        seed = ExpandAtLevel(seed, finalLevel);
        seed.RemoveRequiredAncestorOwnedParameterNames(ownedHere, algorithm,
            ownerHasParameters: ownerParameterNames.Count > 0 || locallyOwnedNames.Count > 0, observations);

        // A loaded module (Q-31 H-P) is wired to the prelude wherever it is held, exactly like an
        // inline open block: what still escapes its own levels is a
        // lookup only the prelude answers, so nothing of the holder's chain can be required.
        if (algorithm.IsModuleRoot)
            seed = SettledAtPrelude(seed);

        // Navigating a member does not call its owner. Retain the exact declaration
        // that binds each parameter instead of reinterpreting its name at the consumer:
        // every member seed is already qualified with this algorithm's parameter names, because
        // each one is its own expansion at this level (ExpandAtLevel qualifies with the same
        // names, and a shared seed is such an expansion too). Qualifying again would be a no-op
        // that folds, and so copies, every seed a member holds by reference (FE-4a).

        // The member seeds a consumer navigates into (`Inner.X`, an opened `X`) are the
        // level's final local summaries, which are relative to this level's PARENT: they keep
        // this level's own parameters as requirements (an `X = p` inside `Lib(p)` requires
        // `p` — that is exactly what makes it local-only), so only the output seed strips them.
        // A level that declares no property has no member to navigate into: it shares the one empty
        // member map instead of retaining its own empty dictionary in the completed-summary memo.
        return new AlgorithmSummary(seed, currentPropertySummaries.Count == 0 ? AlgorithmSummary.NoMembers : currentPropertySummaries);
    }

    /// <summary>
    /// The level expansion — THE ownership-first step of the summary channel at one level:
    /// a bare name that is one of the level's own properties resolves here to that property's
    /// summary, and so does a pending reference the completed structure proves to select one
    /// (<see cref="SummaryMemo.SelectsLocalMember"/>); anything else escapes to the enclosing
    /// level, anchored at this level's completed context and still UNSETTLED
    /// (<see cref="AddEscaping"/>). No member path is navigated and no <c>open</c> provider is
    /// selected here: the owning level's settlement does both, from the completed structure
    /// (<see cref="PropertyExposureResolver"/>). The requirements this level's own parameters
    /// bind are owner-qualified on the way out.
    /// <para>Each call reads the member map as it stands and keeps nothing: anchoring an escaping name requires no
    /// further expansion, so the expansion never nests, and every result is complete. (Until November 2026 every
    /// expansion first looked its seed up, by the seed's serialized key, in a cache that lived for one call; once the
    /// expansion stopped nesting, that cache answered none of 3.3 million lookups, and it was deleted.) A nonempty
    /// expansion observes <see cref="SummaryMemo.CancellationToken"/> on entry and before anchoring each escaping bare
    /// name, the checkpoints of the former frame driver.</para>
    /// <para>MEMBERS BY REFERENCE (November 26 2026; implementation only): the member solver
    /// (<see cref="SolveMemberSeeds"/>) passes <paramref name="held"/>, and the expansion then HOLDS every member seed it
    /// reads that carries no visible name and no pending reference, here or in any part it holds
    /// (<see cref="HeldMemberSeeds.MayHold"/>, <see cref="SummarySeed.HoldMember"/>), instead of copying its own sets
    /// and then folding everything it holds. The base seed's own requirements are qualified first: every member seed is
    /// already its own expansion at this level, so qualifying the united seed qualifies nothing of theirs (the
    /// qualification distributes over the union), and the expansion folds nothing. A held seed carries no pending
    /// reference, so holding it moves none: every reference keeps the position the union and its folds gave it, and the
    /// references the owning level settles are settled in the same order. The required names and owner-qualified
    /// parameters may come out in another order; every consumer reads them as sets (sorted names, canonical
    /// requirement sets). The first member seed that carries a name or a reference ends the holding: from there the
    /// expansion copies and folds exactly as without <paramref name="held"/>, and so does every other caller. An
    /// expansion folds when its depth budget is exhausted or the entries and edges a reader could visit exceed
    /// four times a lower bound on its width (<see cref="HeldMemberSeeds.MustFold"/>).</para>
    /// <para>ORDERED HOLDING (November 28 2026; implementation only): with an <paramref name="ordering"/> other than
    /// <see cref="OrderedHolding.None"/> (the first evaluation of a mixed-cycle member, <see cref="SolveMemberSeeds"/>), a
    /// member seed that carries pending references, all of them in its own set (<see cref="HeldMemberSeeds.MayHoldOrdered"/>:
    /// a flat seed, a MEMBERS BY REFERENCE expansion or another ordered holder), is held as well: its references are added to
    /// the expansion's own set at once, in the order and with the owners the union adds them, and its requirements are held
    /// by reference (<see cref="SummarySeed.HoldOrdered"/>). A directly read flat seed with more than eight pending references
    /// and at least as many references as requirements takes the ordinary union. Where holding replaces the ordinary union,
    /// qualification follows the reads so a fallback can copy into an empty qualified set. The union writes a read seed's own sets in place and folds what
    /// it holds at the next escaping name, path or the end; for such a seed those parts add no reference and narrow none,
    /// so every reference, escaping name and path keeps the union's position. Where the copied expansion is a union (any
    /// held reference-bearing seed, or <see cref="OrderedHolding.InPlaceOfUnion"/>), a result that keeps its parts is an
    /// ORDERED HOLDER (<see cref="SummarySeed.MarkOrderedHolder"/>): it stands for that flat seed, and it is kept only when
    /// a held seed or its own entries prove the flat seed wider than <see cref="SummarySeed.CopiedCompletedEntries"/> and
    /// the fold budget is not spent (<see cref="HeldMemberSeeds.MustFoldOrdered"/>); otherwise it folds here.</para>
    /// <para>CONTAINED READS (December 1 2026; implementation only): with <paramref name="records"/> (a member solve's
    /// expansion records, <see cref="SolveMemberSeeds"/>), a flat member seed read where the expansion unites is left out
    /// when the widest flat member seed the expansion has already united provably contains it: the expansion that produced
    /// that seed read it (<see cref="ExpansionRecords.Contains"/>). Its read is recorded as before. Every entry it holds is
    /// then already in this seed's own sets, and every reference with at most the bound owners it carries, so its union
    /// would add nothing, narrow nothing and resize nothing, and it holds no part to absorb.</para>
    /// </summary>
    internal static SummarySeed ExpandAtLevel(SummarySeed baseSeed, LevelContext level, HeldMemberSeeds? held = null,
        OrderedHolding ordering = OrderedHolding.None, in ExpansionRecords records = default)
    {
        // A seed with no requirement, name or reference has nothing to resolve, escape or qualify at any level: its
        // expansion is the empty seed, whatever the level.
        if (baseSeed.IsEmpty)
            return new SummarySeed();

        var memo = level.Memos.SharedMemo;
        memo.ObserveCancellation();
        var expanded = new SummarySeed(
            requiredAncestorOwnedParameterNames: baseSeed.RequiredAncestorOwnedParameterNames,
            ownerQualifiedParameters: baseSeed.OwnerQualifiedParameters);
        // Nothing is held yet, so this qualification folds nothing.
        var holdsMembers = held is not null;
        if (holdsMembers && ordering != OrderedHolding.InPlaceOfUnion)
            expanded.QualifyParameters(level.Algorithm, level.ParameterNames, level.Memos.Observations);
        // ORDERED HOLDING: whether reference-bearing member seeds may be held, and whether the copied expansion of this
        // member is a flat seed (a union) that a result holding parts stands for.
        var holdsOrdered = holdsMembers && ordering != OrderedHolding.None;
        var standsForFlat = holdsOrdered && ordering == OrderedHolding.InPlaceOfUnion;
        // CONTAINED READS: the widest flat member seed this expansion has united, and its member's name.
        SummarySeed? container = null;
        string? containerName = null;

        foreach (var dependencyName in baseSeed.VisiblePropertyDependencyNames)
        {
            if (level.LocalPropertySummaries.TryGetValue(dependencyName, out var localSummary))
            {
                if (holdsMembers && held!.MayHold(localSummary))
                    expanded.HoldMember(localSummary, level.Memos.Observations);
                else if (holdsOrdered && held!.MayHoldOrdered(localSummary))
                {
                    expanded.HoldOrdered(localSummary, level.Memos.Observations);
                    standsForFlat = true;
                }
                else
                {
                    holdsMembers = holdsOrdered = false;
                    if (records.Available && localSummary.AbsorbedPartsWithoutFolding is null && localSummary.OwnEntryCount != 0)
                    {
                        // A flat seed cannot contain more distinct entries than it has in its own sets.
                        if (container is null || localSummary.OwnEntryCount > container.OwnEntryCount)
                        {
                            container = localSummary;
                            containerName = dependencyName;
                        }
                        else if (records.Contains(containerName!, container, localSummary, level.Memos.Observations, memo.CancellationToken))
                        {
                            continue;
                        }
                    }

                    expanded.UnionWith(localSummary);
                }

                continue;
            }

            memo.ObserveCancellation();
            AddEscaping(expanded, dependencyName, level, holdsMembers);
        }

        var context = level.Memos.CompletedContext;
        foreach (var pending in baseSeed.PendingReferences)
        {
            memo.UseContext();
            // The same Q1-proved local equation bridge used by SolveMemberSeeds applies
            // when anchoring an external seed through this owner. Read the live map so the
            // member solver's read recording and invalidation see this read.
            if (memo.SelectsLocalMember(pending, context)
                && level.LocalPropertySummaries.TryGetValue(pending.Head, out var local))
            {
                if (holdsMembers && held!.MayHold(local))
                    expanded.HoldMember(local, level.Memos.Observations);
                else if (holdsOrdered && held!.MayHoldOrdered(local))
                {
                    expanded.HoldOrdered(local, level.Memos.Observations);
                    standsForFlat = true;
                }
                else
                {
                    holdsMembers = holdsOrdered = false;
                    expanded.AbsorbCompleted(local);
                }

                continue;
            }
            expanded.AddPendingReference(pending.At(context), keepHeldParts: holdsMembers);
        }

        // Keep the copied union's allocation behavior when a path-heavy member ends holding. Qualifying first would
        // put the base's parameter in a new tiny set before copying a wide already-qualified predecessor into it.
        if (holdsMembers && ordering == OrderedHolding.InPlaceOfUnion)
            expanded.QualifyOwnRequirements(level.Algorithm, level.ParameterNames, level.Memos.Observations);
        if (!holdsMembers)
            expanded.QualifyParameters(level.Algorithm, level.ParameterNames, level.Memos.Observations);
        else if (expanded.AbsorbedPartsWithoutFolding is { } heldParts)
        {
            if (!standsForFlat)
            {
                if (held!.MustFold(expanded, heldParts))
                    held.FoldHeldParts(expanded);
                else
                    expanded.MarkDeferredMember();
            }
            // An expansion that cannot stand for its flat seed makes the union's own fold (no budget is spent); one whose
            // budget is spent folds as MEMBERS BY REFERENCE's expansions do.
            else
            {
                expanded.MarkOrderedHolder();
                if (!StandsForWideFlatSeed(expanded, heldParts))
                    held!.Materialize(expanded);
                else if (held!.MustFoldOrdered(expanded, heldParts))
                    held.FoldHeldParts(expanded);
            }
        }
        return expanded;
    }

    /// <summary>
    /// ORDERED HOLDING (<see cref="ExpandAtLevel"/>): whether an expansion that holds <paramref name="parts"/> carries a
    /// reference and provably stands for a flat seed wider than <see cref="SummarySeed.CopiedCompletedEntries"/> — its own
    /// entries, or a held flat seed or ordered holder of that width, which the flat seed contains. Such a flat seed is
    /// absorbed by reference wherever an ordered holder is (<see cref="SummarySeed.AbsorbCompleted"/>), and it carries a
    /// reference as every ordered holder does, so the change test and the reference-free tests tell it from a held seed.
    /// </summary>
    private static bool StandsForWideFlatSeed(SummarySeed expanded, IReadOnlyList<SummarySeed> parts)
    {
        if (expanded.OwnSetsHoldNoReferences)
            return false;
        if (expanded.OwnEntryCount > SummarySeed.CopiedCompletedEntries)
            return true;
        foreach (var part in parts)
        {
            if (part.IsOrderedHolder || part.AbsorbedPartsWithoutFolding is null && part.OwnEntryCount > SummarySeed.CopiedCompletedEntries)
                return true;
        }

        return false;
    }

    /// <summary>
    /// ORDERED HOLDING (<see cref="ExpandAtLevel"/>): what an expansion of a mixed-cycle member may hold beyond the
    /// reference-free member seeds of MEMBERS BY REFERENCE.
    /// </summary>
    internal enum OrderedHolding
    {
        /// <summary>Only what MEMBERS BY REFERENCE holds.</summary>
        None,

        /// <summary>
        /// Reference-bearing member seeds too, where the copied expansion holds the reference-free ones (the first evaluation
        /// of a member with the share shape): holding a reference-bearing one makes an ordered holder.
        /// </summary>
        AfterReferenceFree,

        /// <summary>
        /// Reference-bearing member seeds too, where the copied expansion holds nothing (the first evaluation of a member
        /// without the share shape): every result that keeps a part is an ordered holder.
        /// </summary>
        InPlaceOfUnion,
    }

    /// <summary>
    /// Carries a requirement's context without settling a raw path or provider: the escaping reference is anchored
    /// at the level's completed context, so no expansion leaves a bare name or an origin-less path behind.
    /// </summary>
    private static void AddEscaping(SummarySeed expanded, string name, LevelContext level, bool keepHeldParts)
    {
        level.Memos.SharedMemo.UseContext();
        expanded.AddPendingReference(new PendingReference(name, [], level.Memos.CompletedContext), keepHeldParts);
    }

    /// <summary>Stops lexical requirement escape at the prelude without evaluating a provider.</summary>
    internal static SummarySeed SettledAtPrelude(SummarySeed seed)
        => new(seed.RequiredAncestorOwnedParameterNames, ownerQualifiedParameters: seed.OwnerQualifiedParameters);

    /// <summary>
    /// The static member path of a dot chain — a lexical head followed by argumentless dot
    /// steps, the shape the evaluator navigates structurally (<c>ResolveDotReceiver</c>) — with
    /// the final edge's member included whether or not it carries arguments. A step spelled
    /// <c>string</c> is navigated like any step (Q-17 S-C): navigation charges a declared
    /// member <c>string</c>, and a receiver the navigation stops at (the member is absent: the
    /// edge is the intrinsic, which reads that receiver's VALUE) charges its output exactly as
    /// the bare target seed would. False for every other receiver shape (a parameter, a block,
    /// a capture, a call). <paramref name="intermediates"/> are the argumentless edges strictly
    /// between the head and the final edge (<see cref="MemberPathSpine"/>).
    /// </summary>
    private static bool TryGetStaticMemberPath(Expr.DotCall dotCall, out string head, out IReadOnlyList<string> members,
        out IReadOnlyList<Expr.DotCall> intermediates)
    {
        if (MemberPathSpine(dotCall, out var reversed, out intermediates) is Expr.Resolve(var name))
        {
            reversed.Reverse();
            head = name;
            members = reversed;
            return true;
        }

        head = string.Empty;
        members = [];
        intermediates = [];
        return false;
    }

    /// <summary>
    /// The spine both path recognizers share: the head expression of a dot chain, the step names from the final
    /// edge back to the first (<paramref name="reversed"/>), and the INTERMEDIATE edges, the argumentless edges
    /// strictly between the head and the final edge, outermost first. Each intermediate edge is a selection of
    /// its own: where its receiver's structural lookup misses, the evaluator calls that edge's lexical fallback
    /// (<c>ResolveDotReceiver</c> hands the edge to <c>ResolveAlg</c>) before the path continues by value, so a
    /// path seed charges every intermediate fallback that may be selected, exactly like the final edge's
    /// (<see cref="CollectDotCallSummarySeed"/>).
    /// </summary>
    private static Expr MemberPathSpine(Expr.DotCall dotCall, out List<string> reversed,
        out IReadOnlyList<Expr.DotCall> intermediates)
    {
        reversed = [dotCall.Name];
        List<Expr.DotCall>? edges = null;
        var current = dotCall.Target.UnwrapGraceOperand();
        while (current is Expr.DotCall { Args: null } edge)
        {
            reversed.Add(edge.Name);
            (edges ??= []).Add(edge);
            current = edge.Target.UnwrapGraceOperand();
        }

        intermediates = edges is null ? [] : edges;
        return current;
    }

    /// <summary>
    /// The static member path of a dot chain whose head is an INLINE BLOCK (<c>{ … }.Sub.Q</c>, the same spine as
    /// <see cref="TryGetStaticMemberPath"/>), with the block's completed context. The evaluator selects the path's
    /// members from the block wired under the reading scope, checking each one's accessibility, and reads the block's
    /// VALUE only when the first step selects nothing, so the path is charged like a name-headed one
    /// (<see cref="PendingSelection.BlockHead"/>). A recognized block must have published body facts in this context;
    /// their absence is an invariant failure, never permission to charge the block's output instead. False for a
    /// loaded module's root. In an open-target recovery walk a block path contributes an empty seed:
    /// its block is declared at the prelude and has no requirements on the opener. Its intermediate edges
    /// still participate in the recovery walk's usual fallback accounting. The path's
    /// <paramref name="intermediates"/> are those of <see cref="MemberPathSpine"/>, as for a name-headed path.
    /// <para>A block written in a hoisted deconstruction right-hand side is found here too: the source's rows are
    /// walked with the memos of the level that declares the deconstruction, and that level's completed context is
    /// the one the static facts declare the block in (the source's own context holds no written expression).</para>
    /// </summary>
    private static bool TryGetBlockMemberPathSeed(Expr.DotCall dotCall, SummaryWalkMemos memos,
        out SummarySeed seed, out IReadOnlyList<Expr.DotCall> intermediates)
    {
        seed = null!;
        intermediates = [];
        if (MemberPathSpine(dotCall, out var reversed, out var edges) is not Expr.AlgorithmExpr(var body)
            || body.IsModuleRoot || body is not (Algorithm.User or Algorithm.Alias))
            return false;
        intermediates = edges;
        if (memos.OpenTargetRegion)
        {
            seed = new SummarySeed();
            return true;
        }
        var context = memos.SharedMemo.RequirementContext(ChildContext(memos.CompletedContext, body), body);
        if (context.Facts.Facts(context.Key) is not { Body: not null })
            throw new InvalidOperationException("A completed block-head requirement body is unavailable.");
        memos.SharedMemo.UseContext();
        var firstMember = reversed[^1];
        reversed.RemoveAt(reversed.Count - 1);
        reversed.Reverse();
        seed = new SummarySeed(pendingReferences: [new PendingReference(firstMember, reversed,
            origin: context, selection: PendingSelection.BlockHead)]);
        return true;
    }

    /// <summary>
    /// The opens walk of a level: a named target charges the navigated provider path
    /// (<c>open A</c> needs only A's identity; <c>open A.B</c> charges the
    /// requirements of the navigated member <c>B</c>), an inline-headed target charges
    /// nothing (its block is wired to the prelude), and
    /// other shapes retain ordinary expression accounting for the names, parameters and fallbacks they contain.
    /// <para>That ordinary walk runs in an OPEN-TARGET REGION (<see cref="SummaryWalkMemos.OpenTargetRegion"/>): what it
    /// charges for the names and parameters such a shape writes is unchanged, but an ALGORITHM written in it charges
    /// nothing and is never resolved structurally. Every algorithm written in an open target is declared at the
    /// prelude — static admission keys it there, and parameter detection, implicit-argument resolution, open-provider
    /// validation and the exposure rewrite elaborate it there — so, as for the inline head above, nothing reached from
    /// it can require the opener's chain; and none of these shapes is ever evaluated as a value. Walked as an expression
    /// of this level, a block-headed path inside such a shape (<c>open [{ … }.X]</c>, <c>open F({ … }.X)</c>,
    /// <c>open load({ … }.X)</c>) looked for its block under the opener, where no key exists, and failed
    /// <see cref="TryGetBlockMemberPathSeed"/>'s completed-body invariant, which keeps holding for every block an admitted
    /// row reads.</para>
    /// </summary>
    private static SummarySeed CollectOpenTargetSeeds(
        IReadOnlyList<Expr> opens,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        IReadOnlySet<string> ownedHere,
        SummaryWalkMemos memos)
    {
        var seed = new SummarySeed();
        SummaryWalkMemos? openTargetRegion = null;
        foreach (var target in opens)
        {
            switch (target.OpenTargetHead(out var steps))
            {
                case Expr.Resolve(var head):
                    if (steps.Count > 0)
                        seed.UnionWith(new SummarySeed(pendingReferences: [new PendingReference(head, steps, origin: memos.CompletedContext, openPath: true)]));
                    break;

                // An inline provider is also an identity, never an evaluated output, and so is
                // a dotted path navigated from one: the block is wired to the prelude, so neither
                // it nor any member reached from it can require anything of the opener's chain.
                // Provider signature/form validity is checked independently.
                case Expr.AlgorithmExpr:
                    break;

                // A parameter-owned head, a load directive no module replaced, or a shape the parser rejects.
                default:
                    openTargetRegion ??= new SummaryWalkMemos(memos.SharedMemo, memos.Observations, memos.CompletedContext,
                        openTargetRegion: true);
                    seed.UnionWith(CollectSummarySeed(target, localPropertySummaries, ownedHere, openTargetRegion, inTransparentContext: false));
                    break;
            }
        }

        return seed;
    }

    private static SummarySeed CollectSummarySeed(
        Algorithm.Conditional algorithm,
        IReadOnlySet<string> locallyOwnedNames,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext completedContext)
    {
        var ownedHere = CreateNameSet(locallyOwnedNames);
        var localSummaries = new Dictionary<string, SummarySeed>(StringComparer.Ordinal);
        var memos = new SummaryWalkMemos(sharedMemo, observations, completedContext);
        var seed = CollectOpenTargetSeeds(
            algorithm.Opens,
            localSummaries,
            ownedHere,
            memos);

        var contributed = new HashSet<BranchBodySummaryKey>();
        foreach (var branch in algorithm.Branches)
        {
            // The pattern supplies the branch's binders. The representative supplies the context in which
            // its summary's escaping references are anchored.
            var context = sharedMemo.BranchContexts.NamesOf(branch.Pattern);
            var binderNames = context.Names;
            var branchContext = ChildContext(completedContext, branch.Body, branch.Pattern, algorithm.Opens.Count == 0);
            var representative = BranchSummaryRepresentative(branch.Body, sharedMemo, branchContext);
            var key = new BranchBodySummaryKey(branch.Body, context.Id, representative.Key, representative.Facts);
            // Every branch with this key receives the same seed. Skip its clone and union on later visits in this family.
            if (!contributed.Add(key))
                continue;
            var contribution = CollectBranchBodySummarySeed(branch.Body, binderNames, key, sharedMemo, observations, representative);
            observations?.RecordBranchSummaryContribution(contribution.RequiredAncestorOwnedParameterNames.Count
                + contribution.VisiblePropertyDependencyNames.Count + contribution.PendingReferences.Count
                + contribution.OwnerQualifiedParameters.Count);
            seed.UnionWith(contribution);
        }

        // Host-built families can own opens. They are a static lookup level above
        // the branch bodies, just as at runtime: never charge a provider's output,
        // and anchor the branch references that escape this level at it.
        return algorithm.Opens.Count == 0 ? seed
            : ExpandAtLevel(seed, new LevelContext(algorithm, localSummaries, memos));
    }

    /// <summary>
    /// The context whose summary stands for a branch body's in <paramref name="branchContext"/>: the body's binding-free
    /// summary region (<see cref="SummaryMemo.SummaryRegion"/>), then that region's shared-body representative
    /// (<see cref="SummaryMemo.SharedRegionContext"/>). Branches of one body and binder-name set with one representative
    /// receive one summary, whose anchored origins lie in the representative.
    /// </summary>
    private static CompletedStructureContext BranchSummaryRepresentative(Algorithm body, SummaryMemo sharedMemo,
        CompletedStructureContext branchContext)
        => sharedMemo.SharedRegionContext(sharedMemo.SummaryRegion(branchContext, body), body);

    /// <summary>
    /// Memo-shared branch-body summary for one (body, binder-name set) at its summary representative
    /// <paramref name="representative"/> (<see cref="BranchSummaryRepresentative"/>), which <paramref name="key"/> names —
    /// see <see cref="SummaryMemo.CompletedBranchBodySummaries"/>. Records completed computations (memo misses) only,
    /// like <see cref="CollectSharedAlgorithmSummarySeed"/>.
    /// </summary>
    private static SummarySeed CollectBranchBodySummarySeed(
        Algorithm body,
        IReadOnlySet<string> binderNames,
        BranchBodySummaryKey key,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext representative)
    {
        var independentKey = key with { Scope = null, Facts = null };
        var independent = sharedMemo.IndependentBranchSummaries ??= new();
        var canShare = sharedMemo.BranchParametersAgree(body, binderNames, representative);
        if (canShare && independent.TryGetValue(independentKey, out var shared)) return shared.Clone();
        var completedSummaries = sharedMemo.CompletedBranchBodySummaries ??= new();
        if (completedSummaries.TryGetValue(key, out var stored))
        {
            sharedMemo.UseContext();
            sharedMemo.NoteProviderWindowReuse(stored);
            return stored.Clone();
        }

        var uses = sharedMemo.ContextUses;
        if (!canShare) sharedMemo.UseContext();
        observations?.RecordDependencyBranchBodySummaryComputation();
        var seed = CollectSummarySeed(body, CreateNameSet(binderNames), sharedMemo, observations, representative);
        if (canShare && uses == sharedMemo.ContextUses) independent.Add(independentKey, seed.Clone());
        else
        {
            var kept = seed.Clone();
            completedSummaries[key] = kept;
            sharedMemo.NoteProviderWindowResult(kept);
        }
        return seed;
    }

    /// <summary>
    /// ONE branch body's contribution to its family's summary, exactly as the family's own walk computes it
    /// (<see cref="CollectSummarySeed(Algorithm.Conditional, IReadOnlySet{string}, SummaryMemo, FrontEndTraversalObservations?, CompletedStructureContext)"/>):
    /// the body summarized under the binder names of <paramref name="pattern"/> in its completed context
    /// <paramref name="branchContext"/>, through the same branch-body memo, so a body the memo already holds is not
    /// walked again. The binders are stripped; what the seed still carries is what the body requires from OUTSIDE its
    /// family. The caller owns the returned seed.
    /// <para>The one caller outside the family walk is a deferred module region's materialization (B2c, owner decision
    /// 2026-11-15 "refuse at load"): the family's walk summarized the branch's PROVISIONAL body before its module
    /// existed, and the materialized body's contribution is compared with what the family charged then
    /// (<see cref="PropertyExposureResolver.DeferredBranchContext"/>).</para>
    /// </summary>
    internal static SummarySeed BranchBodyContribution(
        Algorithm body,
        Pattern pattern,
        SummaryMemo sharedMemo,
        FrontEndTraversalObservations? observations,
        CompletedStructureContext branchContext)
    {
        var binders = sharedMemo.BranchContexts.NamesOf(pattern);
        var representative = BranchSummaryRepresentative(body, sharedMemo, branchContext);
        return CollectBranchBodySummarySeed(body, binders.Names,
            new BranchBodySummaryKey(body, binders.Id, representative.Key, representative.Facts), sharedMemo, observations, representative);
    }

    /// <summary>
    /// THE SUBSET PREDICATE over settled contributions: the requirements of <paramref name="contribution"/> that
    /// <paramref name="charged"/> does not hold; the empty set exactly when the contribution is a subset. Elements are
    /// compared by OWNER-QUALIFIED identity, the identity every FE-4a requirement set is built from
    /// (<see cref="PropertyExposureResolver.Requirement"/>: the name AND the owning scope by reference), never by
    /// spelling: a parameter <c>y</c> of an inner owner is not charged by a same-named <c>y</c> of an outer one.
    /// Either operand may belong to another run's interner (a deferred materialization compares its own run's
    /// contribution with the eager run's); <paramref name="sets"/> adopts it by its elements, whose owner scopes are
    /// unchanged, so nothing is copied beyond the interner's one adoption per foreign set.
    /// </summary>
    internal static RequirementSet UnchargedRequirements(RequirementSet contribution, RequirementSet charged, RequirementSetInterner sets)
        => contribution.IsEmpty ? default : sets.Except(contribution, charged);

    private static SummarySeed CollectSummarySeed(
        IReadOnlyList<Expr> expressions,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        IReadOnlySet<string> ownedHere,
        SummaryWalkMemos memos,
        bool inTransparentContext)
    {
        var seed = new SummarySeed();
        foreach (var expression in expressions)
            seed.UnionWith(CollectSummarySeed(expression, localPropertySummaries, ownedHere, memos, inTransparentContext));

        return seed;
    }

    private static SummarySeed CollectSummarySeed(
        Expr expr,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        IReadOnlySet<string> ownedHere,
        SummaryWalkMemos memos,
        bool inTransparentContext)
    {
        // DAG-safety: a shared node reference is summarized once per (region, context
        // flavor); every reach receives its own mutable CLONE of the pristine stored seed
        // (see SummaryWalkMemos), which is exactly what re-walking the duplicated tree
        // would contribute. The inTransparentContext flag travels in lock-step with the
        // empty summaries/owned-here maps the transparent arms pass. Childless leaves
        // build their seed in place.
        if (!AstTraversalDagSafety.HasTraversableExprChildren(expr))
            return CollectSummarySeedCore(expr, localPropertySummaries, ownedHere, memos, inTransparentContext);

        var seedMap = inTransparentContext
            ? memos.TransparentSeeds ??= new(ReferenceEqualityComparer.Instance)
            : memos.PrimarySeeds ??= new(ReferenceEqualityComparer.Instance);
        if (seedMap.TryGetValue(expr, out var stored))
            return stored.Clone();

        memos.Observations?.RecordDependencySeedExpansion();
        var seed = CollectSummarySeedCore(expr, localPropertySummaries, ownedHere, memos, inTransparentContext);
        seedMap[expr] = seed.Clone();
        return seed;
    }

    private static SummarySeed CollectSummarySeedCore(
        Expr expr,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        IReadOnlySet<string> ownedHere,
        SummaryWalkMemos memos,
        bool inTransparentContext)
    {
        FrontEndStack.Ensure();
        SummarySeed Seed(Expr child)
            => CollectSummarySeed(child, localPropertySummaries, ownedHere, memos, inTransparentContext);

        return expr switch
        {
            Expr.Param(var name) => ownedHere.Contains(name)
                ? new SummarySeed()
                : new SummarySeed(requiredAncestorOwnedParameterNames: [name]),

            Expr.Resolve(var name) => localPropertySummaries.TryGetValue(name, out var localPropertySummary)
                ? localPropertySummary.Clone()
                : new SummarySeed(visiblePropertyDependencyNames: [name]),

            Expr.Grace(var inner, _) => Seed(inner),
            Expr.Binary(_, var left, var right) => Seed(left).Absorb(Seed(right)),
            Expr.Comparison(var first, var links) => links.Aggregate(Seed(first), (seed, link) => seed.Absorb(Seed(link.Operand))),
            Expr.Unary(_, var operand) => Seed(operand),
            // Selector slots are written in the ENCLOSING context, like list elements.
            Expr.Index(var target, var selectors) => Seed(target).Absorb(CollectSummarySeed(
                selectors, localPropertySummaries, ownedHere, memos, inTransparentContext)),
            Expr.SequenceSpread(var operand) => Seed(operand),
            Expr.ListLiteral(var listItems) => CollectSummarySeed(
                listItems, localPropertySummaries, ownedHere, memos, inTransparentContext),

            Expr.AlgorithmExpr(var algorithm) => memos.OpenTargetRegion
                ? new SummarySeed()
                : CollectSharedAlgorithmSummarySeed(algorithm, memos),

            // A capture owns no names: its rows walk with an empty
            // owned-here set and an empty local-summary map — exactly what
            // the pre-split transparent wrapper algorithm's output walk did
            // (the same attribution as call-argument bundles). The names it
            // reports unresolved are resolved against the enclosing
            // algorithm's own property summaries at the algorithm level
            // (CollectSummarySeed(Algorithm.User)), never left to escape.
            Expr.Capture(var captureBody) => CollectTransparentBundleSummarySeed(captureBody, memos),

            // An argument bundle owns no names: slots walk with an empty
            // owned-here set and an empty local-summary map — the same
            // attribution as capture rows (and as the pre-Track-B empty
            // transparent args wrapper). Its seed is a pure function of the
            // bundle, completed once per region and absorbed by reference when
            // large: a synthesized bundle shared by K call edges (FE-2) is
            // summarized once, not once per edge.
            Expr.Call(var function, var args) => Seed(function).AbsorbCompleted(CompletedArgumentBundleSeed(args, memos)),

            Expr.DotCall dotCall => CollectDotCallSummarySeed(
                dotCall, localPropertySummaries, ownedHere, memos, inTransparentContext),

            // Intentional leaves with no name occurrences: literals, the empty
            // sequence, and native-call bodies (whose argument names are
            // parameter references by construction).
            Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.NativeCall => new SummarySeed(),
        };
    }

    /// <summary>
    /// Seed of a scope-less bundle (capture rows, argument slots): the rows walk with an
    /// empty owned-here set and an empty local-summary map in the transparent context.
    /// </summary>
    private static SummarySeed CollectTransparentBundleSummarySeed(OutputBundle bundle, SummaryWalkMemos memos)
    {
        var seed = CollectSummarySeed(
            bundle.Head,
            new Dictionary<string, SummarySeed>(StringComparer.Ordinal),
            CreateNameSet(),
            memos,
            inTransparentContext: true);
        if (bundle.Tail is { } tail)
            seed.AbsorbCompleted(CompletedArgumentBundleSeed(tail, memos));
        return seed;
    }

    /// <summary>
    /// The COMPLETED seed of a call or dot-call argument bundle, computed once per bundle per
    /// region (the transparent walk's context is constant, so the seed is a pure function of the
    /// bundle) and never mutated afterwards — callers take it with
    /// <see cref="SummarySeed.AbsorbCompleted"/>. Implicit lifting shares one synthesized bundle
    /// between every lifted reference to a callee in a resolver region (FE-2).
    /// </summary>
    private static SummarySeed CompletedArgumentBundleSeed(OutputBundle bundle, SummaryWalkMemos memos)
    {
        FrontEndStack.Ensure();
        var independent = memos.OpenTargetRegion
            ? memos.SharedMemo.OpenTargetArgumentBundles ??= new(ReferenceEqualityComparer.Instance)
            : memos.SharedMemo.IndependentArgumentBundles ??= new(ReferenceEqualityComparer.Instance);
        if (independent.TryGetValue(bundle, out var shared)) return shared;
        var bundleSeeds = memos.ArgumentBundleSeeds ??= new(ReferenceEqualityComparer.Instance);
        if (!bundleSeeds.TryGetValue(bundle, out var seed))
        {
            var uses = memos.SharedMemo.ContextUses;
            memos.Observations?.RecordDependencyArgumentBundleSummary();
            seed = CollectTransparentBundleSummarySeed(bundle, memos);
            if (uses == memos.SharedMemo.ContextUses)
                independent.Add(bundle, seed);
            else bundleSeeds.Add(bundle, seed);
        }
        else memos.SharedMemo.UseContext();

        return seed;
    }

    /// <summary>
    /// The DotCall arm of <see cref="CollectSummarySeedCore"/>. A static member path
    /// (<c>Inner.X</c>, <c>Lib.Sub.Q</c>, <c>Lib.F(1)</c>) is charged by NAVIGATION at the
    /// level that resolves its head: every member the evaluator would navigate to charges
    /// its own requirements — so a container reading a captured member through
    /// <c>Inner.X</c> is itself local-only — and a receiver the walk stops at (the member
    /// is absent: the edge falls back) charges its output exactly as the bare target seed
    /// did. An inline-block head is navigated the same way, from the block itself
    /// (<see cref="TryGetBlockMemberPathSeed"/>). A receiver of any other shape (a parameter, a
    /// capture, a call, the <c>string</c> intrinsic) is a value and keeps charging its own seed.
    /// <para>EVERY edge of a recognized path is charged its lexical fallback, not only the
    /// final one: the path is one pending reference over all its steps, and navigation
    /// settles the members it selects, so each intermediate edge (<c>Box.S.T</c> inside
    /// <c>Box.S.T.U</c>) contributes its own fallback seed here whenever that fallback MAY be
    /// selected. The evaluator calls the fallback <c>T(Box.S)</c> where <c>S</c> lacks
    /// <c>T</c> and continues by value, so <c>T</c>'s requirements are the path's; a path that
    /// dropped them left its reader exported and cached run-wide across activations. A
    /// declared structural hit is stamped NEVER, so an ordinary path (<c>Lib.Sub.Q</c>) charges
    /// no fallback at all. The cost is one leaf walk per intermediate edge.</para>
    /// <para>The stored lexical-fallback identity is an ordinary elaborated name expression
    /// (Resolve/Param) and participates in dependency analysis EXACTLY like a written
    /// callee name — through this same walk with the enclosing attribution — whenever the
    /// fallback MAY be selected at runtime (<see cref="AstHelpers.LexicalFallbackMayBeSelected"/>:
    /// the detector's stamped scope-aware verdict, or the raw shape classification on an
    /// unstamped edge). A receiver that declares the member never selects the fallback, so
    /// a Param fallback hidden behind a structural winner charges nothing and the property
    /// keeps its exported structural/open access; a receiver known to lack it — a sibling
    /// property whose value is a list, a call result, a literal — always does, so
    /// <c>Big = Data.f</c> with <c>f</c> an enclosing parameter is local-only exactly like
    /// the direct call <c>f(Data)</c>. Charging only CERTAIN selections left such a
    /// property exported although its value depends on the parameter: structural
    /// navigation could then read a dynamic binding through it, and the run-wide
    /// zero-argument property cache of an exported binding would have served one
    /// activation's value to another (finding F3).</para>
    /// </summary>
    private static SummarySeed CollectDotCallSummarySeed(
        Expr.DotCall dotCall,
        IReadOnlyDictionary<string, SummarySeed> localPropertySummaries,
        IReadOnlySet<string> ownedHere,
        SummaryWalkMemos memos,
        bool inTransparentContext)
    {
        SummarySeed seed;
        IReadOnlyList<Expr.DotCall> intermediates;
        if (TryGetStaticMemberPath(dotCall, out var pathHead, out var pathMembers, out intermediates))
            seed = new SummarySeed(pendingReferences: [new SummaryReference(pathHead, pathMembers)]);
        else if (!TryGetBlockMemberPathSeed(dotCall, memos, out seed, out intermediates))
            // Not a path: the target is walked as an expression, so every inner edge is charged by its own visit.
            seed = CollectSummarySeed(dotCall.Target, localPropertySummaries, ownedHere, memos, inTransparentContext);

        // The final edge, then each intermediate edge of a recognized path (none otherwise).
        ChargeFallback(dotCall);
        foreach (var edge in intermediates)
            ChargeFallback(edge);

        void ChargeFallback(Expr.DotCall edge)
        {
            if (edge.LexicalFallbackMayBeSelected())
                seed.UnionWith(CollectSummarySeed(
                    edge.EffectiveLexicalFallback,
                    localPropertySummaries,
                    ownedHere,
                    memos,
                    inTransparentContext));
        }

        if (dotCall.Args is { } argsOpt)
            seed.AbsorbCompleted(CompletedArgumentBundleSeed(argsOpt, memos));

        return seed;
    }

    /// <summary>
    /// FE-4a: the LEAST FIXED POINT of one algorithm's member-seed equations — member <c>i</c>'s seed is
    /// its base seed expanded at the level (<see cref="ExpandAtLevel"/>) against the current member
    /// seeds. Every expansion is monotone in those seeds (it unites them; which references escape and
    /// which providers settle them is structural), so any fair iteration from the empty seeds reaches
    /// the least fixed point the former round-by-round iteration reached. This one is dependency-driven:
    /// every equation is evaluated once and later only when a member seed it read has changed, so a
    /// chain of K members costs O(K) evaluations instead of K rounds of all K. The map is keyed by
    /// NAME and a name's equation is its LAST declaration's, exactly as the former last-write-wins map.
    ///
    /// <para>Evaluations SHARE seeds instead of copying them. A base seed that carries no path and only
    /// names local members (besides its own requirements) expands to exactly its own requirements,
    /// qualified here, united with those members' seeds — already expanded and qualified at this level.
    /// Content-empty member seeds contribute nothing; when the rest are ONE seed, the member IS that
    /// seed (no own requirements: K members aliasing one W-wide member hold one seed) or holds it BY
    /// REFERENCE beneath its own qualified delta (a member adding a few inputs to a shared W-wide member
    /// costs its delta), and folds it once the fold budget is spent (SHARE FOLDS,
    /// <see cref="TryShareMemberSeed"/>). Base seeds of equal content expand to equal content while the member seeds
    /// they read stand, so any other expansion is reused, validated by those reads, for every member
    /// whose base seed has that content (K members reading one opened or navigated member expand it
    /// once). Equal content is decided on the seeds themselves — a hash computed once per member, then
    /// set equality (<see cref="SeedContent"/>) — never on serialized text: measured on November 20 2026,
    /// computing and storing the former text keys cost more allocation than the expansions their hits avoided
    /// in both measured corpora. Every other expansion HOLDS the member seeds it reads that carry no visible
    /// name and no pending reference (MEMBERS BY REFERENCE, <see cref="ExpandAtLevel"/>): a member reading
    /// several predecessors that each hold their own predecessors (<c>P(i) = P(i-1) + P(i-2) + p(i)</c>) costs
    /// its qualified delta and its references, where the union copied both predecessors' widths and folded
    /// them — K² entries over a chain of K, half of them already present. A member seed is never mutated in
    /// content after it enters the map (every one is its own expansion at this level, so it is already
    /// qualified; a fold only moves what it holds into its own sets), and every consumer clones a member seed
    /// before accumulating, so sharing is unobservable. Change detection compares structure first (own sets
    /// and the seeds held by reference) and folds only when that cannot decide.</para>
    ///
    /// <para>SCHEDULE (MIXED-CYCLE SCHEDULE, November 27 2026; implementation only). Every evaluation unit is ranked in its
    /// first-evaluation order — components dependency first, and the members of a component solved member by member (a
    /// MIXED component, whose members do not all have the share shape) in the postorder of the same walk, so that each
    /// member follows the members it reads except across the edges that close a cycle — and the worklist always evaluates
    /// the queued unit of least rank (<see cref="MemberWorklist"/>). A change therefore travels a component in rank order,
    /// and a component converges before any unit that reads it is first evaluated: a chain closed into a cycle converges
    /// in two passes. The walk's discovery order, used before, put such a chain's members before the members they read,
    /// so each pass moved a change about two members: K² / 2 evaluations of full width over a cycle of K. The fixed point's
    /// content does not depend on the schedule; the order of the pending references in the seeds of a mixed component, and
    /// whether a later expansion holds a seed or copies it, do, and with them the settlement frames and part charges of
    /// some programs (evaluator-and-hosting.md, MIXED-CYCLE SCHEDULE).</para>
    ///
    /// <para>MIXED-CYCLE COMPLETE SEEDS (November 28 2026; implementation only). Every seed a member of a mixed component of
    /// several members reads lies within the component's BOUND (<see cref="ComponentBound"/>), so a flat seed whose counts
    /// and references equal the bound's holds it all. Once such a COMPLETE seed exists, a member whose copied expansion
    /// reads it and writes no reference out of its order would be a new flat seed equal to it in content and reference
    /// order; it takes a new seed over the complete seed's own sets instead (<see cref="SummarySeed.WithSharedOwnSets"/>),
    /// with the expansion's checkpoints, context uses and reads, and so does a share where the copied change test folds the
    /// share. Each such seed is a seed of its own, as the copied one was, so every test of seed identity — one-seed tests,
    /// settlement keys, the share's exact keys — decides as before. A member with the share shape holds its reference-free
    /// predecessors on its first evaluation (MEMBERS BY REFERENCE), and the change test tells a seed that carries a reference
    /// from a reference-free held one without folding. Content, reference order, shape, schedule, checkpoints and
    /// settlement are those of the copied seeds (the seam <see cref="MixedCycleSeedsCopiedForTesting"/>); only the copying
    /// and the storage change.</para>
    ///
    /// <para>ORDERED HOLDING (November 28 2026; implementation only). The first evaluation of a mixed-cycle member, with or
    /// without the share shape, also holds reference-bearing member seeds whose references all stand in their own sets, its
    /// own set taking their references in the union's order (<see cref="ExpandAtLevel"/>, <see cref="OrderedHolding"/>).
    /// Such an ORDERED HOLDER stands for the copied flat seed: completeness, the complete seed's order check, the complete
    /// share's one-part exception and the change test decide as for that seed, from its own references and an upper bound of
    /// its requirement counts or after folding it in place (<see cref="OrderedHolders"/>), and once a unit ranked after a
    /// component's members is taken the component has converged and folds every ordered holder its seeds reach. The change
    /// test also leaves a replaced reference-bearing holder unfolded where no other member's seed is that holder and its bound
    /// proves the change, and the converged component folds it where a seed that stays still holds it. Content, reference
    /// order, published part structure, schedule, checkpoints and settlement are those of the copied seeds (the seam
    /// <see cref="ReferenceBearingSeedsCopiedForTesting"/>).</para>
    ///
    /// <para>CHORDED CYCLES (November 28 2026; implementation only). A chord makes the ranked schedule evaluate first-pass
    /// members again. The change test tells a replaced holder that carries no reference from its successor by its bound or
    /// by its content's requirements collected into scratch sets, without folding it, and every fold budget that later
    /// reads such a holder folds it first (<see cref="HeldMemberSeeds.FoldOnRead"/>); a kept holder takes its equal
    /// successor's requirement sets (<see cref="OrderedHolders.Decide"/>, <see cref="OrderedHolders.Same"/>); a kept seed
    /// records what the evaluation equal to it read, for the bounds of the seeds that hold it
    /// (<see cref="OrderedHolders.NoteKept"/>); and a later evaluation whose copied union equals one flat seed it reads takes a
    /// new seed over that seed's sets (<c>TryDominatingRead</c>). Content, reference order, published part structure,
    /// schedule, checkpoints, settlement and the fold-budget decisions of reference-free expansions are those of the solve
    /// as before (the seam <see cref="KeptAndReplacedHoldersFoldedForTesting"/>).</para>
    ///
    /// <para>SELF-READING MEMBERS (November 28 2026; implementation only). A member that reads itself and forms a component of
    /// its own is evaluated again over the seed its first evaluation made. Where its base reads only members of the level and
    /// carries no reference of its own, and its current seed holds the base's qualified requirements and provably contains
    /// every other nonempty seed read — the one its share took, a read of the expansion that produced it, or its first part —
    /// in an order that writes the same references, the copied union equals that seed folded. The evaluation then folds the
    /// seed in place where the copied change test folded it and takes a new seed over its sets, with the expansion's one
    /// checkpoint and its reads (<c>TrySelfDominatingRead</c>). Content, reference order, published part structure, schedule,
    /// checkpoints, settlement and every other route's decisions are those of the solve as before, under either schedule
    /// (the seam <see cref="SelfReadingMembersCopiedForTesting"/>).</para>
    ///
    /// <para>FIRST VISITS (November 30 2026; implementation only). The first evaluation of such a member, its own seed still
    /// empty, whose base reads only members of the level and carries no reference of its own, copied every seed it read. When
    /// the first nonempty one, D, is flat and every other nonempty one is a seed D's content was united from (D's expansion
    /// record, also where a later evaluation that took D's own seed recorded a seed over D's sets, or ORDERED HOLDING's
    /// records), the copied union is D's own sets, in D's reference order, with the base's requirements qualified. The
    /// evaluation writes exactly those (<see cref="SummarySeed.ExpansionOver"/>), reserving the owner-qualified set's final
    /// width, with the expansion's one checkpoint and its reads (<c>TryFirstVisitDominatingRead</c>). The seed is flat, as the
    /// copied one, with its content, reference order and the order of its requirement entries; only its storage differs.
    /// SELF-READS AFTER REFERENCES (November 30 2026; implementation only): a later evaluation also takes its flat own seed
    /// after reads whose own sets carry references, where those references, each at its first write, are the own seed's first
    /// in its order (<c>WritesOwnOrder</c>). Both keep every observation of the solve as before under either schedule (the
    /// seams <see cref="SelfReadingFirstVisitsCopiedForTesting"/> and <see cref="SelfReadsAfterReferencesCopiedForTesting"/>).</para>
    ///
    /// <para>CONTAINED READS (December 1 2026; implementation only). A full expansion that unites the member seeds it reads —
    /// MEMBERS BY REFERENCE holds none once a read carries a reference, and a cycle member's copied expansion holds nothing —
    /// united each one's own sets, also those of a read that a seed it had already united contains: the acyclic path chain
    /// <c>P(i) = P(i-1) + P(i-2) + p(i)</c> looked up every entry of P(i-2) after copying P(i-1). Such an expansion now leaves
    /// out a flat read that the widest flat seed it has already united provably contains — the expansion that produced that
    /// seed read it (<see cref="ExpansionRecords.Contains"/>) — and records the read as before (<see cref="ExpandAtLevel"/>).
    /// The union would add, narrow and resize nothing, so content, reference order, the order and storage of every own set,
    /// part structure, schedule, checkpoints, charges and settlement are those of the solve as before under either schedule
    /// (the seam <see cref="ContainedReadsUnitedForTesting"/>).</para>
    /// </summary>
    private static void SolveMemberSeeds(
        Algorithm algorithm,
        SummarySeed[] baseSeeds,
        Dictionary<string, SummarySeed> seeds,
        SummaryWalkMemos memos)
    {
        var properties = algorithm.Properties;
        var recorded = new RecordingMemberSeeds(seeds);
        var level = new LevelContext(algorithm, recorded, memos);
        var equationOf = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var i = 0; i < properties.Count; i++)
            equationOf[properties[i].Name] = i;

        // Equivalent completed consumers can have distinct origin keys but select the same local
        // declaration. Bridge only that proven selection to the existing live dependency equation;
        // never substitute a completed summary snapshot for a fixed-point read.
        var completed = memos.CompletedContext;
        for (var i = 0; i < baseSeeds.Length; i++)
        {
            var seed = baseSeeds[i];
            if (seed.PendingReferences.Count > 0)
            {
                var references = seed.PendingReferences.SelectMany(memos.SharedMemo.SelectedReferences).ToArray();
                if (!references.SequenceEqual(seed.PendingReferences))
                {
                    seed = seed.Clone();
                    seed.PendingReferences.Clear();
                    seed.PendingReferences.UnionWith(references);
                    baseSeeds[i] = seed;
                }
            }
            SummarySeed? bridged = null;
            HashSet<SummaryReference>? selected = null;
            foreach (var reference in seed.PendingReferences)
            {
                if (!equationOf.ContainsKey(reference.Head) || !memos.SharedMemo.SelectsLocalMember(reference, completed)) continue;
                bridged ??= seed.Clone();
                (selected ??= []).Add(reference);
                bridged.VisiblePropertyDependencyNames.Add(reference.Head);
            }
            if (bridged is not null)
            {
                bridged.PendingReferences.Clear();
                bridged.PendingReferences.UnionWith(seed.PendingReferences.Where(reference => !selected!.Contains(reference)));
                baseSeeds[i] = bridged;
            }
        }

        // Statically read members: the local names a base seed reads directly or heads a path with.
        bool[]? inCycle = null;
        int NoteEdge(int index, int read)
        {
            if (read == index)
                (inCycle ??= new bool[properties.Count])[index] = true;
            return read;
        }

        IEnumerable<int> StaticReads(int index)
        {
            var baseSeed = baseSeeds[index];
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
                if (equationOf.TryGetValue(name, out var read))
                    yield return NoteEdge(index, read);
            foreach (var pending in baseSeed.PendingReferences)
                if (equationOf.TryGetValue(pending.Head, out var read))
                    yield return NoteEdge(index, read);
        }

        // Evaluation units, dependency first. A strongly connected component whose every member has the
        // SHARE shape (TryShareMemberSeed) is a system of pure unions over exactly its static edges, so
        // its least fixed point gives every member the SAME seed: the members' own requirements,
        // qualified here, united with the seeds the component reads from outside. It is solved as ONE
        // unit (its first member stands for it) instead of propagating each member's requirements
        // around the cycle member by member.
        var components = DependencyFirstOrder.Components(properties.Count, i => equationOf[properties[i].Name] == i, StaticReads,
            out var finished);
        var componentOf = new int[properties.Count];
        Array.Fill(componentOf, -1);
        var discoveryOrder = MemberSolveInDiscoveryOrderForTesting.Value;
        var worklist = new MemberWorklist(properties.Count, firstInFirstOut: discoveryOrder);
        // MIXED-CYCLE COMPLETE SEEDS: the mixed component of each member evaluated one by one in a cycle of several members.
        // A component's bound reads the seeds of the members outside it, which the ranked schedule has settled before any
        // member of the component is evaluated; the discovery order's first-in, first-out schedule has not.
        var completeSeeds = !discoveryOrder && !MixedCycleSeedsCopiedForTesting.Value;
        // ORDERED HOLDING: the first evaluation of a mixed-cycle member holds reference-bearing member seeds too; it relies on
        // the ranked schedule's convergence of a component before any later unit reads it, as complete seeds do.
        var orderedHolding = completeSeeds && !MemberSeedsCopiedForTesting.Value && !ReferenceBearingSeedsCopiedForTesting.Value;
        int[]? mixedOf = null;
        ComponentBound?[]? bounds = null;
        // ORDERED HOLDING: the last rank of each mixed component's members.
        int[]? lastRankOf = null;
        // SELF-READING MEMBERS: the members that form a component of their own by reading themselves, whose later
        // evaluations may take a seed over their own folded seed (TrySelfDominatingRead). The rule is exact under every
        // schedule and representation, so only its own seam turns it off: the older seams' oracles take it too.
        var selfReadsReuse = !SelfReadingMembersCopiedForTesting.Value;
        // FIRST VISITS: the first evaluation of such a member may take the first nonempty seed it reads, united with its own
        // requirements, where that seed provably contains every other (TryFirstVisitDominatingRead). SELF-READS AFTER
        // REFERENCES: a later evaluation may take its flat own seed after reads that carry references, where the references
        // they write are that seed's first ones in its order (TrySelfDominatingRead). Both are exact under every schedule and
        // representation, like the rule they extend, so only their own seams and that rule's turn them off.
        var firstVisits = !SelfReadingFirstVisitsCopiedForTesting.Value;
        var referencesBeforeOwn = !SelfReadsAfterReferencesCopiedForTesting.Value;
        // CONTAINED READS: a full expansion that unites leaves out a flat read that a flat seed it has already united provably
        // contains (ExpandAtLevel, ExpansionRecords.Contains). Exact under every schedule and representation; its own seam
        // turns it off.
        var containedReads = !ContainedReadsUnitedForTesting.Value;
        HashSet<string>? writtenBeforeOwn = null;
        bool[]? selfReading = null;
        // SELF-READING MEMBERS: by member index, the share its evaluation made last and the one nonempty seed that share took
        // (only self-reading members that share have one).
        Dictionary<int, (SummarySeed Share, SummarySeed Read)>? shareSources = null;
        // The members evaluated one by one in a cycle (several members, or one that reads itself): they are evaluated
        // again while the cycle converges, and each change detection compares their seeds whole, so a full expansion of
        // one copies and folds (MEMBERS BY REFERENCE holds members for the others), except where a member of a mixed
        // component of several members takes a complete seed or has the share shape (MIXED-CYCLE COMPLETE SEEDS), where a
        // later evaluation of a member that reads itself alone takes its own seed (SELF-READING MEMBERS), and where its first
        // evaluation takes the one predecessor that contains the others (FIRST VISITS). A MIXED component's members are ranked
        // dependency first too, in the walk's postorder (see the summary).
        for (var c = 0; c < components.Count; c++)
        {
            var component = components[c];
            if (component.Count > 1 && component.TrueForAll(member => HasShareShape(baseSeeds[member], equationOf)))
            {
                foreach (var member in component)
                    componentOf[member] = c;
                worklist.Add(component[0]);
                continue;
            }

            if (component.Count > 1 && !discoveryOrder)
                component.Sort((left, right) => finished[left].CompareTo(finished[right]));
            foreach (var member in component)
            {
                if (component.Count > 1)
                {
                    (inCycle ??= new bool[properties.Count])[member] = true;
                    if (completeSeeds)
                    {
                        if (mixedOf is null)
                        {
                            mixedOf = new int[properties.Count];
                            Array.Fill(mixedOf, -1);
                            bounds = new ComponentBound?[components.Count];
                        }
                        mixedOf[member] = c;
                    }
                }
                else if (selfReadsReuse && inCycle?[member] == true)
                    (selfReading ??= new bool[properties.Count])[member] = true;
                worklist.Add(member);
            }

            if (component.Count > 1 && orderedHolding)
                (lastRankOf ??= new int[components.Count])[c] = worklist.Ranked - 1;
        }

        // SEED STORAGE: every entry an evaluation or a fold below writes into a seed's own sets is reserved for the solve, and
        // in the end what the level's final seeds reach for the resolution.
        using var storage = memos.SharedMemo.Ledger is null ? null : new SeedStorage(memos.SharedMemo);
        var readers = new Dictionary<string, HashSet<int>>(StringComparer.Ordinal);
        var contents = new SeedContent?[properties.Count];
        Dictionary<SeedContent, (SummarySeed Result, (string Name, SummarySeed Read)[] Reads)>? expansions = null;
        // MEMBERS BY REFERENCE (ExpandAtLevel): the member seeds an expansion may hold, made by the first expansion that
        // reads a name or a reference outside a cycle.
        var holdsMembers = !MemberSeedsCopiedForTesting.Value;
        HeldMemberSeeds? held = null;
        // SHARE FOLDS (TryShareMemberSeed): a share outside a cycle folds what it holds once the fold budget is spent.
        var sharesFold = holdsMembers && !MemberSharesUnfoldedForTesting.Value;
        // PATH SHARES (TryPathShareMemberSeed): the fold budget of each path share this solve made.
        var pathShares = holdsMembers && !MemberPathSharesCopiedForTesting.Value;
        Dictionary<SummarySeed, int>? pathShareBudgets = null;
        // MIXED-CYCLE COMPLETE SEEDS: the member being evaluated — its component and current seed, for the share's test.
        var evaluatedComponent = -1;
        SummarySeed? evaluatedPrevious = null;
        Func<SummarySeed, bool>? takesComplete = null;
        // ORDERED HOLDING: the mixed components whose evaluations made ordered holders, in rank order, the number already
        // folded after converging, and the solve's ordered holders.
        List<int>? orderedComponents = null;
        var foldedComponents = 0;
        OrderedHolders? orderedHolders = null;
        if (orderedHolding && mixedOf is not null)
        {
            held ??= new(memos.Observations, memos.SharedMemo.CancellationToken);
            held.Storage = storage;
            orderedHolders = new(held, memos.Observations, memos.SharedMemo.CancellationToken);
        }

        // Both using a dominating read and recording a kept seed's reads rely on mixed-member containment.
        var reuseMixedMemberReads = orderedHolders is not null && !KeptAndReplacedHoldersFoldedForTesting.Value;

        while (worklist.TryDequeue(out var index))
        {
            // ORDERED HOLDING: the worklist takes the least queued rank, and nothing outside a component writes a seed its
            // members read, so once a unit ranked after a component's members is taken the component has converged. Its
            // ordered holders are folded in place before any later unit reads them.
            while (orderedComponents is not null && foldedComponents < orderedComponents.Count
                && lastRankOf![orderedComponents[foldedComponents]] < worklist.RankOf(index))
            {
                FoldConverged(orderedComponents[foldedComponents++]);
            }

            memos.Observations?.RecordSummaryMemberEvaluation();
            recorded.Reads.Clear();
            var component = componentOf[index];
            var next = component < 0 ? EvaluateMemberSeed(index) : EvaluateComponent(components[component], component);
            foreach (var readName in recorded.Reads)
            {
                if (!readers.TryGetValue(readName, out var nameReaders))
                    readers.Add(readName, nameReaders = []);
                nameReaders.Add(index);
            }

            // The reads of a mixed member's first evaluation that made a flat seed, for the bounds of the ordered holders that
            // hold it beside a seed it read (a holder's own parts are told by the holder itself).
            if (orderedHolders is not null && component < 0 && mixedOf![index] >= 0 && recorded.Reads.Count != 0
                && next.AbsorbedPartsWithoutFolding is null && seeds[properties[index].Name].IsEmptyWithoutFolding())
            {
                var read = new SummarySeed[recorded.Reads.Count];
                var at = 0;
                foreach (var readName in recorded.Reads)
                    read[at++] = seeds[readName];
                orderedHolders.NoteReads(next, read);
            }

            // The members of one unit share their previous seed after the unit's first evaluation,
            // so one comparison decides them all.
            SummarySeed? comparedPrevious = null;
            var comparedSame = false;
            foreach (var member in component < 0 ? [index] : components[component])
            {
                var name = properties[member].Name;
                var previous = seeds[name];
                if (!ReferenceEquals(previous, comparedPrevious))
                {
                    comparedPrevious = previous;
                    comparedSame = mixedOf?[member] >= 0
                        ? SameContent(next, previous, held ??= new(memos.Observations, memos.SharedMemo.CancellationToken), orderedHolders)
                        : SameContent(next, previous);
                    // What the evaluation wrote, and what the change test folded in place on either side.
                    storage?.Hold(next);
                    storage?.Hold(previous);
                    // A fold the change test left out is the component's to make at its convergence, where reached.
                    if (orderedHolders?.TakeSkippedFold() == true && (orderedComponents is null || orderedComponents[^1] != mixedOf![member]))
                        (orderedComponents ??= []).Add(mixedOf![member]);
                    // CHORDED CYCLES: a seed that stays contains what the evaluation equal to it read. A flat seed of at most
                    // CopiedCompletedEntries entries is copied wherever it is read, so no bound counts it as a part. The
                    // reads are the expansion record's where the evaluation made one.
                    if (comparedSame && reuseMixedMemberReads && component < 0 && mixedOf![member] >= 0 && recorded.Reads.Count != 0
                        && !ReferenceEquals(next, previous)
                        && (previous.AbsorbedPartsWithoutFolding is not null || previous.OwnEntryCount > SummarySeed.CopiedCompletedEntries))
                    {
                        if (expansions is null || contents[member] is not { } key || !expansions.TryGetValue(key, out var record)
                            || !ReferenceEquals(record.Result, next))
                        {
                            var reads = new (string Name, SummarySeed Read)[recorded.Reads.Count];
                            var at = 0;
                            foreach (var readName in recorded.Reads)
                                reads[at++] = (readName, seeds[readName]);
                            record = (next, reads);
                        }

                        orderedHolders!.NoteKept(previous, record.Reads);
                    }
                }

                if (comparedSame)
                    continue;

                seeds[name] = next;
                if (!readers.TryGetValue(name, out var dependents))
                    continue;
                foreach (var dependent in dependents)
                {
                    memos.Observations?.RecordSummaryMemberReaderNotification();
                    worklist.Enqueue(dependent);
                }
            }
        }

        while (orderedComponents is not null && foldedComponents < orderedComponents.Count)
            FoldConverged(orderedComponents[foldedComponents++]);
        storage?.Keep(seeds);

        // ORDERED HOLDING: folds every ordered holder a converged component's members reach.
        void FoldConverged(int component)
            => orderedHolders!.FoldReachable(components[component].Select(member => seeds[properties[member].Name]));

        // ORDERED HOLDING: folds an ordered holder in place, where a decision needs the flat seed it stands for.
        void Materialize(SummarySeed seed) => orderedHolders!.Materialize(seed);

        // ORDERED HOLDING: an upper bound of an ordered holder's requirement counts.
        (int Required, int Qualified) UpperBound(SummarySeed seed) => orderedHolders!.UpperBound(seed);

        // One share-shaped component's seed: its members' own requirements qualified here, united with
        // the non-empty seeds it reads from outside itself (held by reference when large).
        SummarySeed EvaluateComponent(List<int> members, int component)
        {
            var value = new SummarySeed(
                members.SelectMany(member => baseSeeds[member].RequiredAncestorOwnedParameterNames),
                ownerQualifiedParameters: members.SelectMany(member => baseSeeds[member].OwnerQualifiedParameters));
            value.QualifyParameters(level.Algorithm, level.ParameterNames, memos.Observations);
            foreach (var member in members)
            {
                foreach (var name in baseSeeds[member].VisiblePropertyDependencyNames)
                {
                    if (componentOf[equationOf[name]] == component)
                        continue;
                    recorded.Reads.Add(name);
                    if (!seeds[name].IsEmptyWithoutFolding())
                        value.AbsorbCompleted(seeds[name]);
                }
            }

            return value;
        }

        SummarySeed EvaluateMemberSeed(int index)
        {
            var baseSeed = baseSeeds[index];
            var mixed = mixedOf?[index] ?? -1;
            if (mixed >= 0)
            {
                evaluatedComponent = mixed;
                evaluatedPrevious = seeds[properties[index].Name];
            }

            if (TryShareMemberSeed(baseSeed, recorded, level, sharesFold && inCycle?[index] != true, ref held,
                    out var sharedRead, mixed >= 0 ? takesComplete ??= TakesCompleteShare : null) is { } shared)
            {
                // A share that is the one seed it read gives that seed object a second member.
                if (orderedHolders is not null)
                {
                    foreach (var name in baseSeed.VisiblePropertyDependencyNames)
                    {
                        if (seeds.TryGetValue(name, out var read) && ReferenceEquals(read, shared))
                        {
                            orderedHolders.NoteAlias(shared);
                            break;
                        }
                    }
                }

                // SELF-READING MEMBERS: the one nonempty seed a self-reading member's share took, for its later evaluations. A
                // share of the member's own seed is never asked: while that seed is the one nonempty read, the share decides.
                if (sharedRead is not null && selfReading?[index] == true && !ReferenceEquals(sharedRead, seeds[properties[index].Name]))
                    (shareSources ??= [])[index] = (shared, sharedRead);
                return shared;
            }
            if (pathShares && inCycle?[index] != true
                && TryPathShareMemberSeed(baseSeed, recorded, level, pathShareBudgets ??= new(ReferenceEqualityComparer.Instance), storage) is { } pathShared)
                return pathShared;

            var key = contents[index] ??= SeedContent.Of(baseSeed, memos.Observations);
            expansions ??= new(SeedContent.Comparer);
            if (expansions.TryGetValue(key, out var expansion) && ReadsStand(expansion.Reads))
            {
                foreach (var (readName, _) in expansion.Reads)
                    recorded.Reads.Add(readName);
                orderedHolders?.NoteAlias(expansion.Result);
                return expansion.Result;
            }

            SummarySeed expanded;
            if (mixed >= 0 && TryCompleteSeed(baseSeed, mixed) is { } complete)
            {
                memos.Observations?.RecordSummaryMemberCompleteSeed();
                expanded = complete.WithSharedOwnSets();
            }
            else if (mixed >= 0 && reuseMixedMemberReads && !evaluatedPrevious!.IsEmptyWithoutFolding()
                && TryDominatingRead(baseSeed) is { } dominating)
            {
                expanded = dominating.WithSharedOwnSets();
            }
            else if (selfReading?[index] == true && TrySelfDominatingRead(baseSeed, index, expansion) is { } own)
            {
                expanded = own.WithSharedOwnSets();
            }
            else if (firstVisits && selfReading?[index] == true && TryFirstVisitDominatingRead(baseSeed, index) is { } firstVisit)
            {
                expanded = firstVisit;
            }
            else
            {
                memos.Observations?.RecordSummaryMemberExpansion();
                if (selfReading?[index] == true && !seeds[properties[index].Name].IsEmptyWithoutFolding())
                    memos.Observations?.RecordSummaryMemberSelfReadCopy();
                // MIXED-CYCLE COMPLETE SEEDS: a member of a mixed cycle with the share shape holds, while its seed is still
                // empty (its first evaluation), what MEMBERS BY REFERENCE holds outside a cycle: that seed is compared only with
                // later seeds, which differ from it by carrying a reference or are folded once to compare. ORDERED HOLDING: on
                // that first evaluation, with or without the share shape, the member also holds reference-bearing member seeds
                // whose references are all in their own sets, and a result that keeps such a part is an ordered holder, which
                // stands for the copied flat seed. Every other cycle expansion copies and folds as before.
                var firstOfMixed = mixed >= 0 && evaluatedPrevious!.IsEmptyWithoutFolding();
                var shareShaped = firstOfMixed && HasShareShape(baseSeed, equationOf);
                var ordering = !orderedHolding || !firstOfMixed ? OrderedHolding.None
                    : shareShaped ? OrderedHolding.AfterReferenceFree : OrderedHolding.InPlaceOfUnion;
                var holding = holdsMembers
                    && (inCycle?[index] != true || shareShaped || ordering != OrderedHolding.None)
                    && (baseSeed.VisiblePropertyDependencyNames.Count != 0 || baseSeed.PendingReferences.Count != 0);
                // CONTAINED READS: where the expansion unites, it leaves out a flat read a flat seed it united contains.
                expanded = ExpandAtLevel(baseSeed, level, holding ? held ??= new(memos.Observations, memos.SharedMemo.CancellationToken) : null,
                    holding ? ordering : OrderedHolding.None,
                    containedReads ? new ExpansionRecords(equationOf, contents, expansions) : default);
                memos.Observations?.RecordSummaryMemberExpansionStorage(expanded.OwnEntryCount, expanded.AbsorbedPartsWithoutFolding?.Count ?? 0);
                if (expanded.IsOrderedHolder)
                {
                    memos.Observations?.RecordSummaryMemberOrderedHolder(expanded.AbsorbedPartsWithoutFolding!.Count);
                    if (orderedComponents is null || orderedComponents[^1] != mixed)
                        (orderedComponents ??= []).Add(mixed);
                }
            }
            var reads = new (string Name, SummarySeed Read)[recorded.Reads.Count];
            var at = 0;
            foreach (var readName in recorded.Reads)
                reads[at++] = (readName, seeds[readName]);
            expansions[key] = (expanded, reads);
            return expanded;
        }

        // MIXED-CYCLE COMPLETE SEEDS: a share of a complete flat member is a flat seed equal to that member wherever the
        // copied seeds' change test folds the share: unless the member's seed is empty (the share is kept as it is) or holds
        // that member as its one part (the share can equal it in structure and is kept as it is too).
        // An ordered holder previous is the copied flat seed, which holds no part.
        bool TakesCompleteShare(SummarySeed shared)
            => evaluatedPrevious is { } previous && !previous.IsEmptyWithoutFolding()
                && !(!previous.IsOrderedHolder && previous.AbsorbedPartsWithoutFolding is [var only] && ReferenceEquals(only, shared))
                && IsComplete(shared, evaluatedComponent);

        // Whether every member seed an expansion read is still the one it read.
        bool ReadsStand((string Name, SummarySeed Read)[] reads)
        {
            foreach (var (name, read) in reads)
                if (!ReferenceEquals(seeds[name], read))
                    return false;
            return true;
        }

        // MIXED-CYCLE COMPLETE SEEDS: whether a flat seed holds its whole component's bound (ComponentBound). Every seed a
        // member of the component reads lies within the bound, so equal counts and equal references are equal content.
        bool IsComplete(SummarySeed seed, int component)
        {
            var bound = bounds![component] ??= ComponentBound.Of(components[component], component, mixedOf!, baseSeeds,
                seeds, equationOf, level);
            if (bound.Complete is { } known && (ReferenceEquals(seed, known) || seed.AbsorbedPartsWithoutFolding is null && seed.SharesOwnSetsWith(known)))
                return true;
            // ORDERED HOLDING: an ordered holder is complete exactly when the copied flat seed it stands for is. Its own
            // references are all of its references, and its requirement counts have an upper bound; when neither decides,
            // it is folded in place and the copied seed's test decides.
            if (seed.IsOrderedHolder)
            {
                if ((seed.OwnPendingReferencesWithoutFolding?.Count ?? 0) != bound.References.Count)
                    return false;
                var (required, qualified) = UpperBound(seed);
                if (required < bound.Required || qualified < bound.Qualified)
                    return false;
                var visited = 0;
                foreach (var reference in bound.References)
                {
                    if ((visited++ & 255) == 0) memos.SharedMemo.CancellationToken.ThrowIfCancellationRequested();
                    if (!seed.OwnPendingReferencesWithoutFolding!.ContainsEqual(reference))
                        return false;
                }

                Materialize(seed);
            }

            if (seed.AbsorbedPartsWithoutFolding is not null
                || (seed.OwnRequiredNamesWithoutFolding?.Count ?? 0) != bound.Required
                || seed.OwnVisibleNameCount != bound.Visible
                || (seed.OwnQualifiedParametersWithoutFolding?.Count ?? 0) != bound.Qualified
                || (seed.OwnPendingReferencesWithoutFolding?.Count ?? 0) != bound.References.Count)
            {
                return false;
            }

            var token = memos.SharedMemo.CancellationToken;
            var checkedReferences = 0;
            foreach (var reference in bound.References)
            {
                if ((checkedReferences++ & 255) == 0) token.ThrowIfCancellationRequested();
                if (!seed.OwnPendingReferencesWithoutFolding!.ContainsEqual(reference))
                    return false;
            }

            bound.Complete = seed;
            return true;
        }

        // MIXED-CYCLE COMPLETE SEEDS: the seed a full expansion of a mixed-cycle member would equal in content, reference
        // order and representation — a complete flat seed the base reads — or null. It decides without a side effect, then
        // takes the expansion's checkpoints, context uses and read records in the expansion's order.
        SummarySeed? TryCompleteSeed(SummarySeed baseSeed, int component)
        {
            if (baseSeed.IsEmpty)
                return null;
            var members = recorded.Seeds;
            var context = memos.CompletedContext;
            SummarySeed? complete = null;
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            {
                if (members.TryGetValue(name, out var read) && !read.IsEmptyWithoutFolding() && IsComplete(read, component))
                {
                    complete = read;
                    break;
                }
            }

            if (complete is null)
                return null;

            // The copied expansion of a cycle member unites the members it reads in the base's order: each one's OWN sets
            // (the parts it holds wait for the next fold, which comes after the last member) and an escaping name as a
            // reference anchored here, after folding what the members before it hold. Everything it writes lies within the
            // complete seed, whose own sets it writes in full, so its references stand in the complete seed's order exactly
            // when the distinct references written before them are that order's prefix. An escaping name after a member that
            // holds parts would write those parts' references first: such a base decides nothing here.
            List<string>? before = null;
            HashSet<string>? written = null;
            var partsWait = false;
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            {
                if (!members.TryGetValue(name, out var read))
                {
                    if (partsWait)
                        return null;
                    Write(new PendingReference(name, [], context).ResolutionKey);
                    continue;
                }

                if (ReferenceEquals(read, complete))
                    break;
                foreach (var reference in read.OwnPendingReferencesWithoutFolding ?? [])
                    Write(reference.ResolutionKey);
                // An ordered holder's own references are all of its references, as the copied flat seed's are.
                partsWait |= read.AbsorbedPartsWithoutFolding is not null && !read.IsOrderedHolder;
            }

            if (before is not null)
            {
                var at = 0;
                foreach (var reference in complete.OwnPendingReferencesWithoutFolding!)
                {
                    if (at == before.Count || !string.Equals(reference.ResolutionKey, before[at], StringComparison.Ordinal))
                        break;
                    at++;
                }

                if (at != before.Count)
                    return null;
            }

            // The expansion's side effects (ExpandAtLevel): its checkpoints, the context its references use and its reads.
            var memo = memos.SharedMemo;
            memo.ObserveCancellation();
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            {
                if (recorded.TryGetValue(name, out _))
                    continue;
                memo.ObserveCancellation();
                memo.UseContext();
            }

            foreach (var pending in baseSeed.PendingReferences)
            {
                memo.UseContext();
                if (memo.SelectsLocalMember(pending, context) && recorded.TryGetValue(pending.Head, out _))
                    throw new InvalidOperationException("A member's base seed still holds a reference that selects a local member.");
            }

            return complete;

            void Write(string key)
            {
                if ((written ??= new(StringComparer.Ordinal)).Add(key))
                    (before ??= []).Add(key);
            }
        }

        // CHORDED CYCLES: the flat member seed that a later evaluation of a mixed member reads and that its copied expansion
        // would equal in content and reference order, or null. The expansion of a base that reads only members of the level
        // and carries no reference of its own unites those members' seeds and its own qualified requirements. When one seed
        // it reads, D, is flat, provably contains every other seed it reads, and holds those requirements, the union's content
        // is D's. Its references are D's in D's order as well when no seed read before D carries a reference: the union
        // writes D's references first, and every reference a later read writes is already there with at most its bound owners
        // (D was united from that read, so a second write narrows nothing). D is the first read that carries a reference, or,
        // where none does, the first flat read that contains the others. The member then takes a new seed over D's own sets,
        // with the expansion's one checkpoint and its reads. A read is contained where D holds it, where the evaluation that
        // produced D read it (its expansion record, or a first evaluation's reads), or where D is a kept seed whose equal
        // evaluation read it (OrderedHolders.ProvablyContains).
        SummarySeed? TryDominatingRead(SummarySeed baseSeed)
        {
            if (baseSeed.PendingReferences.Count != 0 || baseSeed.VisiblePropertyDependencyNames.Count == 0)
                return null;
            var members = recorded.Seeds;
            SummarySeed? dominating = null;
            string? dominatingName = null;
            var cancellationToken = memos.SharedMemo.CancellationToken;
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            {
                cancellationToken.ThrowIfCancellationRequested();
                if (!members.TryGetValue(name, out var read))
                    return null;
                if (dominating is null && !read.IsEmptyWithoutFolding() && orderedHolders!.CarriesReferenceSomewhere(read))
                {
                    dominating = read;
                    dominatingName = name;
                }
            }

            if (dominating is not null)
                return Dominates(dominatingName!, dominating) ? Read(dominating) : null;
            foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            {
                cancellationToken.ThrowIfCancellationRequested();
                var read = members[name];
                if (read.AbsorbedPartsWithoutFolding is null && !read.IsEmptyWithoutFolding() && Dominates(name, read))
                    return Read(read);
            }

            return null;

            bool Dominates(string name, SummarySeed candidate)
            {
                if (candidate.AbsorbedPartsWithoutFolding is not null || candidate.OwnVisibleNameCount != 0
                    || !candidate.HoldsQualifiedRequirementsOf(baseSeed, level.Algorithm, level.ParameterNames, cancellationToken))
                {
                    return false;
                }

                foreach (var other in baseSeed.VisiblePropertyDependencyNames)
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    var read = members[other];
                    if (!ReferenceEquals(read, candidate) && !read.IsEmptyWithoutFolding() && !ReadWhenProduced(name, candidate, read))
                        return false;
                }

                return true;
            }

            // The expansion's side effects (ExpandAtLevel): its one checkpoint and its reads.
            SummarySeed Read(SummarySeed found)
            {
                memos.Observations?.RecordSummaryMemberDominatingRead();
                memos.SharedMemo.ObserveCancellation();
                foreach (var name in baseSeed.VisiblePropertyDependencyNames)
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    recorded.Reads.Add(name);
                }
                return found;
            }
        }

        // Whether `producer`, the seed of member `name`, provably contains `part`.
        bool ReadWhenProduced(string name, SummarySeed producer, SummarySeed part)
        {
            if (orderedHolders!.ProvablyContains(producer, part))
                return true;
            if (ProducingReads(name, producer, allowSharedResult: false) is not { } reads)
                return false;

            foreach (var (_, read) in reads)
            {
                memos.SharedMemo.CancellationToken.ThrowIfCancellationRequested();
                if (ReferenceEquals(read, part))
                    return true;
            }

            return false;
        }

        (string Name, SummarySeed Read)[]? ProducingReads(string name, SummarySeed producer, bool allowSharedResult)
            => expansions is null ? null : new ExpansionRecords(equationOf, contents, expansions).ProducingReads(name, producer, allowSharedResult);

        // SELF-READING MEMBERS: the current seed S of member `index` — a member that forms a component of its own by reading
        // itself — when a later evaluation of it would copy a union equal to S folded, or null. The base reads only members
        // of the level and carries no reference of its own, so the copied expansion writes the own sets of the member seeds
        // it reads in the base's order, holds their parts, unites its own requirements, qualified here, and folds what it
        // holds at the end, depth first in absorption order (ExpandAtLevel). When S holds those requirements and provably
        // contains every other nonempty seed read, the union's content is S's, and its references are those of S folded, in
        // that order and with those bound owners (every reference it writes is one S's content was united from):
        // - the read S's share took (TryShareMemberSeed: its delta, which carries no reference, then that seed copied when
        //   small or held as S's one part): before or after S, the union writes that seed's own references, then folds what
        //   S holds, which is that seed's parts or the seed itself, in the order S's own fold writes them;
        // - a read the expansion that produced a flat S read (its expansion record): the union writes, before S, the
        //   references the reads before S carry in their own sets (the parts they hold are folded at the end), each key at
        //   its first write. When those keys, in that order, are the first of S's references (SELF-READS AFTER REFERENCES,
        //   WritesOwnOrder; trivially when no read before S carries one), S then writes the rest in its order, and every
        //   write narrows nothing beyond S's bound owners;
        // - the first part of an S that holds parts: the union writes its own sets before or after S's (S's carry no
        //   reference when it comes first) and folds it depth first where S's own fold does.
        // The copied change test folds an S that holds parts in place and finds it equal to the flat union (SetEquals), so
        // this evaluation folds S in place, after the expansion's one checkpoint and its reads, and the member takes a new
        // seed over S's sets (WithSharedOwnSets): a seed object of its own, as the copied expansion was, with that one's
        // content, reference order and flat shape. Evaluations that reach this test with an empty self-read or without the
        // containment proof take the copied expansion as before (the seams SelfReadingMembersCopiedForTesting and, for the
        // order test, SelfReadsAfterReferencesCopiedForTesting).
        SummarySeed? TrySelfDominatingRead(SummarySeed baseSeed, int index,
            (SummarySeed Result, (string Name, SummarySeed Read)[] Reads) expansion)
        {
            if (baseSeed.PendingReferences.Count != 0 || baseSeed.VisiblePropertyDependencyNames.Count == 0)
                return null;
            var name = properties[index].Name;
            var members = recorded.Seeds;
            if (!members.TryGetValue(name, out var own) || own.IsEmptyWithoutFolding() || own.IsOrderedHolder
                || own.OwnVisibleNameCount != 0)
            {
                return null;
            }

            var cancellationToken = memos.SharedMemo.CancellationToken;
            var taken = shareSources is not null && shareSources.TryGetValue(index, out var source) && ReferenceEquals(source.Share, own)
                ? source.Read : null;
            var first = own.AbsorbedPartsWithoutFolding is { } parts ? parts[0] : null;
            var producingReads = ReferenceEquals(expansion.Result, own) ? expansion.Reads : null;
            HashSet<SummarySeed>? producingSeeds = null;
            // SELF-READS AFTER REFERENCES: the reads before a flat S that carry references in their own sets, in the base's order.
            List<SummarySeed>? writeBefore = null;
            var position = -1;
            var beforeOwn = true;
            foreach (var readName in baseSeed.VisiblePropertyDependencyNames)
            {
                position++;
                cancellationToken.ThrowIfCancellationRequested();
                if (!members.TryGetValue(readName, out var read))
                    return null;
                if (ReferenceEquals(read, own))
                {
                    beforeOwn = false;
                    continue;
                }

                if (read.IsEmptyWithoutFolding() || ReferenceEquals(read, taken))
                    continue;
                if (first is not null)
                {
                    if (!ReferenceEquals(read, first) || beforeOwn && !own.OwnSetsHoldNoReferences)
                        return null;
                    continue;
                }
                if (producingReads is null)
                    return null;
                if (beforeOwn && !read.OwnSetsHoldNoReferences)
                {
                    if (!referencesBeforeOwn)
                        return null;
                    (writeBefore ??= []).Add(read);
                }

                // A flat seed's producing expansion normally read the same dependencies in the same order.
                // Equal base seeds can share an expansion across different read orders, and two names can
                // alias a seed. Index the record once on a positional miss, so those cases are linear too.
                memos.Observations?.RecordSummaryMemberSelfReadProofEntries(1);
                if (position < producingReads.Length && ReferenceEquals(producingReads[position].Read, read))
                    continue;
                if (producingSeeds is null)
                {
                    producingSeeds = new(ReferenceEqualityComparer.Instance);
                    foreach (var (_, producedRead) in producingReads)
                    {
                        cancellationToken.ThrowIfCancellationRequested();
                        producingSeeds.Add(producedRead);
                    }
                    memos.Observations?.RecordSummaryMemberSelfReadProofEntries(producingReads.Length);
                }
                if (!producingSeeds.Contains(read))
                    return null;
            }

            if (beforeOwn || !own.HoldsQualifiedRequirementsOf(baseSeed, level.Algorithm, level.ParameterNames, cancellationToken)
                || writeBefore is not null && !WritesOwnOrder(writeBefore, own))
            {
                return null;
            }

            // The expansion's side effects (ExpandAtLevel): its one checkpoint and its reads; then the copied change test's fold.
            memos.Observations?.RecordSummaryMemberSelfDominatingRead();
            memos.SharedMemo.ObserveCancellation();
            foreach (var readName in baseSeed.VisiblePropertyDependencyNames)
            {
                cancellationToken.ThrowIfCancellationRequested();
                recorded.Reads.Add(readName);
            }

            if (first is not null)
            {
                own.FoldInPlace();
                memos.Observations?.RecordSummaryMemberSelfReadFold(own.OwnEntryCount);
            }

            return own;
        }

        // SELF-READS AFTER REFERENCES: whether the references the reads written before the flat own seed S carry in their own
        // sets (`writeBefore`, in the base's order) are, each key at its first write, the first of S's references in S's
        // order. The copied union writes exactly those keys before S's, and S contains each read (its producing expansion
        // read it), so S's write then adds the rest of its references in its order.
        bool WritesOwnOrder(List<SummarySeed> writeBefore, SummarySeed own)
        {
            if (own.OwnPendingReferencesWithoutFolding is not { } ownReferences)
                return false;
            var written = writtenBeforeOwn ??= new(StringComparer.Ordinal);
            var clearedSlots = written.Capacity;
            written.Clear();
            var cancellationToken = memos.SharedMemo.CancellationToken;
            using var order = ownReferences.GetEnumerator();
            var compared = 0;
            try
            {
                foreach (var read in writeBefore)
                {
                    foreach (var reference in read.OwnPendingReferencesWithoutFolding!)
                    {
                        if ((compared++ & 255) == 0)
                            cancellationToken.ThrowIfCancellationRequested();
                        if (!written.Add(reference.ResolutionKey))
                            continue;
                        if (!order.MoveNext() || !string.Equals(order.Current.ResolutionKey, reference.ResolutionKey, StringComparison.Ordinal))
                            return false;
                    }
                }

                return true;
            }
            finally
            {
                // Clear visits every bucket. After a wide prefix followed by a short one, release the sparse
                // table so the next short prefix doesn't repeatedly clear storage sized for the wide one.
                if (written.Capacity > 4L * written.Count)
                    writtenBeforeOwn = null;
                memos.Observations?.RecordSummaryMemberSelfReadOrderEntries(compared, clearedSlots);
            }
        }

        // FIRST VISITS: the seed of the first evaluation of member `index` — a member that forms a component of its own by
        // reading itself, whose own seed is still empty — when its copied expansion is the first nonempty member seed it
        // reads, D, united with the base's own requirements qualified here, or null. The base reads only members of the level
        // and carries no reference of its own, so the copied expansion starts from the base's requirements, writes the own
        // sets of the member seeds it reads in the base's order and holds their parts, then folds what it holds and qualifies
        // (ExpandAtLevel). Every read before D is empty and writes nothing, and D is flat, so D's own sets are all of its
        // content and its references are written first, in D's order. Every other nonempty read is one D's content was united
        // from (its producing reads): its entries are already written, and each reference it writes carries at least D's bound
        // owners, so a second write narrows nothing. The union is therefore D's content, in D's reference order, with the
        // base's requirements qualified, and this evaluation builds exactly that (SummarySeed.ExpansionOver): it leaves out
        // the other reads' unions and the folds of what they hold, which add nothing, and reserves the owner-qualified set's
        // final width before the qualification adds to a copy of D's storage. It records the choice, observes the expansion's
        // one checkpoint and records its reads first. A base with a path or an escaping name, a first nonempty read that holds
        // parts, and a read not provably contained take the copied expansion (the seam SelfReadingFirstVisitsCopiedForTesting).
        SummarySeed? TryFirstVisitDominatingRead(SummarySeed baseSeed, int index)
        {
            if (baseSeed.PendingReferences.Count != 0 || baseSeed.VisiblePropertyDependencyNames.Count == 0)
                return null;
            var members = recorded.Seeds;
            if (!members.TryGetValue(properties[index].Name, out var own) || !own.IsEmptyWithoutFolding())
                return null;

            var cancellationToken = memos.SharedMemo.CancellationToken;
            SummarySeed? dominating = null;
            (string Name, SummarySeed Read)[]? producingReads = null;
            long remainingProbes = baseSeed.VisiblePropertyDependencyNames.Count;
            foreach (var readName in baseSeed.VisiblePropertyDependencyNames)
            {
                cancellationToken.ThrowIfCancellationRequested();
                if (!members.TryGetValue(readName, out var read))
                    return null;
                if (read.IsEmptyWithoutFolding() || ReferenceEquals(read, dominating))
                    continue;
                if (dominating is null)
                {
                    if (read.AbsorbedPartsWithoutFolding is not null || read.OwnVisibleNameCount != 0)
                        return null;
                    dominating = read;
                    producingReads = ProducingReads(readName, read, allowSharedResult: true);
                    remainingProbes += read.OwnEntryCount;
                    continue;
                }

                if (!ProducedFrom(dominating, producingReads, read, ref remainingProbes))
                    return null;
            }

            if (dominating is null)
                return null;

            // The expansion's side effects (ExpandAtLevel): its one checkpoint and its reads.
            memos.Observations?.RecordSummaryMemberFirstVisitDominatingRead(dominating.OwnEntryCount);
            memos.SharedMemo.ObserveCancellation();
            foreach (var readName in baseSeed.VisiblePropertyDependencyNames)
            {
                cancellationToken.ThrowIfCancellationRequested();
                recorded.Reads.Add(readName);
            }

            return SummarySeed.ExpansionOver(baseSeed, dominating, level.Algorithm, level.ParameterNames, memos.Observations, cancellationToken);
        }

        // A first visit can copy many one-entry reads in linear work. Limit all record scans together to the number of
        // read names plus the entries the copied union would visit in the dominating seed alone.
        bool ProducedFrom(SummarySeed producer, (string Name, SummarySeed Read)[]? producingReads, SummarySeed part, ref long remainingProbes)
        {
            if (orderedHolders is not null && orderedHolders.FlatContainsWithin(producer, part, ref remainingProbes))
                return true;
            if (producingReads is null)
                return false;

            foreach (var (_, read) in producingReads)
            {
                if (remainingProbes == 0)
                    return false;
                remainingProbes--;
                memos.SharedMemo.CancellationToken.ThrowIfCancellationRequested();
                if (ReferenceEquals(read, part))
                    return true;
            }

            return false;
        }
    }

    /// <summary>
    /// MIXED-CYCLE COMPLETE SEEDS (<see cref="SolveMemberSeeds"/>): the BOUND of a mixed component — the union of what its
    /// members' expansions can write: each member's own requirements qualified at the level, its escaping names and paths
    /// anchored there, and the seeds of the members outside the component it reads. An expansion writes nothing else, so
    /// every member seed of the component lies within the bound (a reference with at least the bound's owners), and so
    /// does every seed outside the component that a member reads. Only the counts and the references are kept.
    /// </summary>
    private sealed class ComponentBound
    {
        public required int Required { get; init; }
        public required int Visible { get; init; }
        public required int Qualified { get; init; }
        public required PendingReferenceSet References { get; init; }

        /// <summary>The last seed found to hold the whole bound.</summary>
        public SummarySeed? Complete { get; set; }

        public static ComponentBound Of(List<int> members, int component, int[] mixedOf, SummarySeed[] baseSeeds,
            Dictionary<string, SummarySeed> seeds, Dictionary<string, int> equationOf, LevelContext level)
        {
            var memos = level.Memos;
            var context = memos.CompletedContext;
            var token = memos.SharedMemo.CancellationToken;
            var bound = new SummarySeed();
            foreach (var member in members)
            {
                token.ThrowIfCancellationRequested();
                var baseSeed = baseSeeds[member];
                var own = new SummarySeed(baseSeed.RequiredAncestorOwnedParameterNames,
                    ownerQualifiedParameters: baseSeed.OwnerQualifiedParameters);
                own.QualifyOwnParameters(level.Algorithm, level.ParameterNames, observations: null);
                bound.UnionWith(own);
                foreach (var name in baseSeed.VisiblePropertyDependencyNames)
                {
                    if (!seeds.TryGetValue(name, out var read))
                        bound.AddPendingReference(new PendingReference(name, [], context), keepHeldParts: true);
                    else if (mixedOf[equationOf[name]] != component)
                        bound.UnionWith(read);
                }

                foreach (var pending in baseSeed.PendingReferences)
                    bound.AddPendingReference(pending.At(context), keepHeldParts: true);
            }

            var result = new ComponentBound
            {
                Required = bound.RequiredAncestorOwnedParameterNames.Count,
                Visible = bound.VisiblePropertyDependencyNames.Count,
                Qualified = bound.OwnerQualifiedParameters.Count,
                References = bound.PendingReferences,
            };
            memos.Observations?.RecordSummaryMemberComponentBound(bound.OwnEntryCount);
            return result;
        }
    }

    /// <summary>
    /// ORDERED HOLDING (<see cref="SolveMemberSeeds"/>): the ordered holders of one level solve (<see cref="SummarySeed.IsOrderedHolder"/>),
    /// each of which stands for the flat seed the copied expansion makes. The solve asks for upper bounds of their requirement
    /// counts, folds one in place where a decision needs that flat seed, takes the change test that meets one as the copied
    /// seeds take it, and folds every ordered holder a converged component's members reach before a later unit reads them.
    /// </summary>
    private sealed class OrderedHolders(HeldMemberSeeds held, FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        private readonly Dictionary<SummarySeed, (int Required, int Qualified)> _upperBounds = new(ReferenceEqualityComparer.Instance);
        private readonly Stack<(SummarySeed Seed, bool PartsDone)> _pending = new();
        // The member seeds the evaluation that first produced a seed read: an evaluation unites every member seed it reads
        // (a complete seed holds them all), so a seed's content contains each one's.
        private readonly Dictionary<SummarySeed, SummarySeed[]> _readsOf = new(ReferenceEqualityComparer.Instance);
        // CHORDED CYCLES: the seeds a kept seed is known to contain because an evaluation equal to it read them (NoteKept).
        private Dictionary<SummarySeed, (string Name, SummarySeed Read)[]>? _keptReads;
        // Only a second equal evaluation needs a union of read identities. Keep one copy of each across re-evaluations.
        private Dictionary<SummarySeed, HashSet<SummarySeed>>? _repeatedKeptReads;
        // The seeds that became a second member's seed (a share that is a seed it read, a reused expansion), and which
        // holders carry a pending reference somewhere.
        private HashSet<SummarySeed>? _aliased;
        private readonly Dictionary<SummarySeed, bool> _carriesReference = new(ReferenceEqualityComparer.Instance);
        // The replaced seeds whose fold the change test left out (Decide), and whether one was left out since the solve last
        // asked (TakeSkippedFold).
        private HashSet<SummarySeed>? _foldSkipped;
        private bool _skippedSinceAsked;
        private HashSet<SummarySeed>? _clean;
        private Stack<SummarySeed>? _walk;
        // CHORDED CYCLES: the scratch collections of the change test's exact comparisons of holders, kept for the solve.
        private HashSet<string>? _scratchRequired;
        private HashSet<OwnerQualifiedParameter>? _scratchQualified;
        private HashSet<SummarySeed>? _scratchVisited;
        private Stack<SummarySeed>? _scratchPending;

        /// <summary>Whether the change test left out a fold since the last call: the component's convergence folds it if reached.</summary>
        public bool TakeSkippedFold()
        {
            var skipped = _skippedSinceAsked;
            _skippedSinceAsked = false;
            return skipped;
        }

        /// <summary>
        /// Records that <paramref name="seed"/>, a seed some member already has, became another member's seed: a share that
        /// is the one seed it read, or a reused expansion. No other evaluation hands one seed object to two members.
        /// </summary>
        public void NoteAlias(SummarySeed seed)
        {
            (_aliased ??= new(ReferenceEqualityComparer.Instance)).Add(seed);
            // A replaced seed is never a member's seed again: a member's seed changes only to one of larger content. Should
            // a reused expansion hand one back, it takes the shape the copied change test gave it.
            if (_foldSkipped?.Remove(seed) == true && seed.AbsorbedPartsWithoutFolding is not null)
            {
                seed.FoldInPlace();
                held.Storage?.Hold(seed);
                observations?.RecordSummaryMemberDeferredChangeTestFold(seed.OwnEntryCount);
            }
        }

        /// <summary>
        /// CHANGE TEST of a member's current seed <paramref name="previous"/>, which holds parts and is no ordered holder,
        /// and its successor <paramref name="next"/>, past the structural test (<see cref="SameContent"/>): true or false
        /// when decided here without folding <paramref name="previous"/>, null when the copied change test decides. That test
        /// folds both seeds, <paramref name="next"/> first; the fold of <paramref name="next"/> is made here too.
        /// <list type="bullet">
        /// <item>A requirement bound of <paramref name="previous"/> below <paramref name="next"/>'s counts proves a change
        /// (the reversed single-predecessor cycle).</item>
        /// <item>CHORDED CYCLES: otherwise, when neither carries a reference or a visible name, the requirements of
        /// <paramref name="previous"/>'s content, collected into the solve's scratch sets, are compared with
        /// <paramref name="next"/>'s. Equal: <paramref name="previous"/> stays, and becomes the flat seed the copied fold makes
        /// of it by taking <paramref name="next"/>'s requirement sets (<see cref="SummarySeed.FoldAsRequirementsOf"/>).
        /// Different: a change.</item>
        /// </list>
        /// A changed <paramref name="previous"/> is left as it is only when no other member's seed is it. It is replaced:
        /// only seeds that hold it as a part still reach it, and a fold reads its content in the same order whether or not it
        /// was folded first. A fold budget reads a part's shape; one that carries a reference is held by no fold budget, and
        /// any budget that reads a reference-free one folds it first (<see cref="HeldMemberSeeds.FoldOnRead"/>). A seed that
        /// stays after a second pass stopped early can hold it (through the copy of a small share's own sets); the converged
        /// component folds it then (<see cref="FoldReachable"/>), as the copied change test folded it.
        /// </summary>
        public bool? Decide(SummarySeed next, SummarySeed previous)
        {
            if (previous.AbsorbedPartsWithoutFolding is null || previous.IsOrderedHolder || next.IsOrderedHolder
                || _aliased?.Contains(previous) == true)
            {
                return null;
            }

            // The seam keeps the copied change test's folds of reference-free holders.
            var referenceFree = held.KnownReferenceFree(previous) || !CarriesReference(previous);
            if (referenceFree && FoldsAsBefore)
                return null;

            next.FoldInPlace();
            var (required, qualified) = UpperBound(previous);
            if (required < (next.OwnRequiredNamesWithoutFolding?.Count ?? 0)
                || qualified < (next.OwnQualifiedParametersWithoutFolding?.Count ?? 0))
            {
                Replaced(previous, referenceFree);
                return false;
            }

            if (!referenceFree || next.OwnVisibleNameCount != 0 || !next.OwnSetsHoldNoReferences
                || CollectedRequirements(previous, referencesInOwnSet: false) is not { } collected)
            {
                return null;
            }

            if (next.HasRequirements(collected.Required, collected.Qualified))
            {
                previous.FoldAsRequirementsOf(next);
                observations?.RecordSummaryMemberKeptHolderWithoutFold();
                return true;
            }

            Replaced(previous, referenceFree);
            return false;
        }

        // Whether the solve runs the change test as before CHORDED CYCLES (the test seam).
        private static bool FoldsAsBefore => KeptAndReplacedHoldersFoldedForTesting.Value;

        // A changed seed whose fold the change test left out.
        private void Replaced(SummarySeed previous, bool referenceFree)
        {
            (_foldSkipped ??= new(ReferenceEqualityComparer.Instance)).Add(previous);
            if (referenceFree)
                held.FoldOnRead(previous);
            _skippedSinceAsked = true;
            observations?.RecordSummaryMemberChangeTestWithoutFold();
        }

        // CHORDED CYCLES: the requirements of a holder's whole content in the solve's scratch sets, or null where the content
        // carries a visible name or (unless referencesInOwnSet) a pending reference.
        private (HashSet<string> Required, HashSet<OwnerQualifiedParameter> Qualified)? CollectedRequirements(SummarySeed holder,
            bool referencesInOwnSet)
        {
            var required = _scratchRequired ??= new(StringComparer.Ordinal);
            var qualified = _scratchQualified ??= [];
            var visited = _scratchVisited ??= new(ReferenceEqualityComparer.Instance);
            var pending = _scratchPending ??= new();
            required.Clear();
            qualified.Clear();
            visited.Clear();
            pending.Clear();
            var collected = holder.CollectRequirements(required, qualified, visited, pending, referencesInOwnSet, out var entries, cancellationToken);
            observations?.RecordSummaryMemberHolderComparisonEntries(entries);
            return collected ? (required, qualified) : null;
        }

        /// <summary>
        /// CHORDED CYCLES: records that <paramref name="kept"/>, a member's seed the change test found equal in content to a
        /// later evaluation of that member, contains each seed that evaluation read (<paramref name="reads"/>), for the
        /// upper bounds of the seeds that hold it beside one of them (<see cref="UpperBound"/>). Unlike the reads of a first
        /// evaluation, these can be seeds built after <paramref name="kept"/>.
        /// </summary>
        public void NoteKept(SummarySeed kept, (string Name, SummarySeed Read)[] reads)
        {
            var keptReads = _keptReads ??= new(ReferenceEqualityComparer.Instance);
            if (!keptReads.TryGetValue(kept, out var known))
            {
                keptReads.Add(kept, reads);
                return;
            }

            if (ReferenceEquals(known, reads))
                return;
            var repeated = _repeatedKeptReads ??= new(ReferenceEqualityComparer.Instance);
            if (!repeated.TryGetValue(kept, out var all))
            {
                all = new(ReferenceEqualityComparer.Instance);
                AddReads(known);
                repeated.Add(kept, all);
            }
            AddReads(reads);

            void AddReads((string Name, SummarySeed Read)[] batch)
            {
                foreach (var (_, read) in batch)
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    all.Add(read);
                }
            }
        }

        /// <summary>
        /// CHORDED CYCLES: whether <paramref name="seed"/>'s content provably contains <paramref name="part"/>'s: it holds it
        /// directly, the first evaluation that produced it read it, or it is a kept seed whose equal evaluation read it.
        /// </summary>
        public bool ProvablyContains(SummarySeed seed, SummarySeed part) => Contains(seed, part) || KeptContains(seed, part);

        // A flat seed has no parts. Its first reads and its kept reads are the only possible scans in ProvablyContains.
        public bool FlatContainsWithin(SummarySeed seed, SummarySeed part, ref long remainingProbes)
        {
            long probes = _readsOf.TryGetValue(seed, out var first) ? first.Length : 0;
            if (_repeatedKeptReads?.ContainsKey(seed) != true && _keptReads?.TryGetValue(seed, out var kept) == true)
                probes += kept.Length;
            if (probes > remainingProbes)
                return false;
            remainingProbes -= probes;
            return ProvablyContains(seed, part);
        }

        /// <summary>CHORDED CYCLES: whether <paramref name="seed"/> carries a pending reference in its own sets or a part it holds.</summary>
        public bool CarriesReferenceSomewhere(SummarySeed seed) => CarriesReference(seed);

        // Whether `kept` is recorded to contain `part` by NoteKept.
        private bool KeptContains(SummarySeed kept, SummarySeed part)
        {
            if (_repeatedKeptReads is { } repeated && repeated.TryGetValue(kept, out var all))
                return all.Contains(part);
            if (_keptReads is not { } keptReads || !keptReads.TryGetValue(kept, out var reads))
                return false;
            foreach (var (_, read) in reads)
            {
                cancellationToken.ThrowIfCancellationRequested();
                if (ReferenceEquals(read, part))
                    return true;
            }

            return false;
        }

        // Whether a seed carries a pending reference in its own sets or in any part it holds. Post-order on the heap, each
        // holder decided once per solve; a fold changes no content.
        private bool CarriesReference(SummarySeed seed)
        {
            if (!seed.OwnSetsHoldNoReferences)
                return true;
            if (seed.AbsorbedPartsWithoutFolding is null)
                return false;
            if (_carriesReference.TryGetValue(seed, out var known))
                return known;
            _pending.Clear();
            _pending.Push((seed, false));
            while (_pending.TryPop(out var entry))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (current, partsDone) = entry;
                if (current.AbsorbedPartsWithoutFolding is not { } parts || _carriesReference.ContainsKey(current))
                    continue;
                if (!current.OwnSetsHoldNoReferences)
                {
                    _carriesReference.Add(current, true);
                    continue;
                }

                if (!partsDone)
                {
                    _pending.Push((current, true));
                    for (var i = parts.Count - 1; i >= 0; i--)
                    {
                        if (parts[i].AbsorbedPartsWithoutFolding is not null && !_carriesReference.ContainsKey(parts[i]))
                            _pending.Push((parts[i], false));
                    }

                    continue;
                }

                var carries = false;
                foreach (var part in parts)
                {
                    if (!part.OwnSetsHoldNoReferences || part.AbsorbedPartsWithoutFolding is not null && _carriesReference[part])
                    {
                        carries = true;
                        break;
                    }
                }

                _carriesReference.Add(current, carries);
            }

            return _carriesReference[seed];
        }

        /// <summary>Records the member seeds the evaluation that produced <paramref name="result"/> read (the first producer's only).</summary>
        public void NoteReads(SummarySeed result, SummarySeed[] reads) => _readsOf.TryAdd(result, reads);

        // Whether the content of `seed` provably contains `part`'s: `seed` holds it directly, or read it.
        private bool Contains(SummarySeed seed, SummarySeed part)
        {
            if (seed.HasAbsorbed(part))
                return true;
            if (_readsOf.TryGetValue(seed, out var reads))
            {
                foreach (var read in reads)
                {
                    cancellationToken.ThrowIfCancellationRequested();
                    if (ReferenceEquals(read, part))
                        return true;
                }
            }

            return false;
        }

        /// <summary>
        /// An upper bound of the required names and owner-qualified parameters of <paramref name="seed"/>'s content: its own
        /// counts for a flat seed; otherwise its own counts plus those of the parts it holds, a part whose content another
        /// part provably contains (held directly or read by the evaluation that produced it) counted once. Post-order on the
        /// heap, each seed bounded once per solve; a fold changes no content, so a bound stays valid.
        /// </summary>
        public (int Required, int Qualified) UpperBound(SummarySeed seed)
        {
            if (seed.AbsorbedPartsWithoutFolding is null)
                return Own(seed);
            if (_upperBounds.TryGetValue(seed, out var known))
                return known;
            Span<bool> within = stackalloc bool[SummarySeed.CopiedCompletedEntries];
            _pending.Clear();
            _pending.Push((seed, false));
            while (_pending.TryPop(out var entry))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (current, partsDone) = entry;
                if (current.AbsorbedPartsWithoutFolding is not { } parts || _upperBounds.ContainsKey(current))
                    continue;
                if (!partsDone)
                {
                    _pending.Push((current, true));
                    for (var i = parts.Count - 1; i >= 0; i--)
                    {
                        if (parts[i].AbsorbedPartsWithoutFolding is not null && !_upperBounds.ContainsKey(parts[i]))
                            _pending.Push((parts[i], false));
                    }

                    continue;
                }

                var (required, qualified) = Own(current);
                long requiredSum = required, qualifiedSum = qualified;
                // A part another part of a short list provably contains is counted once.
                var scanned = parts.Count <= SummarySeed.CopiedCompletedEntries;
                if (scanned)
                    WithinSiblings(parts, within);
                for (var i = 0; i < parts.Count; i++)
                {
                    if (scanned && within[i])
                        continue;
                    var (r, q) = parts[i].AbsorbedPartsWithoutFolding is null ? Own(parts[i]) : _upperBounds[parts[i]];
                    requiredSum += r;
                    qualifiedSum += q;
                }

                _upperBounds.Add(current, ((int)Math.Min(requiredSum, int.MaxValue), (int)Math.Min(qualifiedSum, int.MaxValue)));
            }

            return _upperBounds[seed];

            static (int, int) Own(SummarySeed seed)
                => (seed.OwnRequiredNamesWithoutFolding?.Count ?? 0, seed.OwnQualifiedParametersWithoutFolding?.Count ?? 0);
        }

        // Marks the parts of a short part list that another part provably contains, which the bound counts once (the test
        // scans the list per part). Held parts and first-evaluation reads were built before the seed that holds or read them,
        // so of two parts at most one contains the other that way, and every part skipped that way lies within a counted one.
        // CHORDED CYCLES: a kept seed can contain seeds built after it (NoteKept), so such containment can go both ways or
        // round a cycle; a part is skipped by it only when its container is still counted, and a skipped part never counts
        // as a container again, so every skipped part still lies within a counted one.
        private void WithinSiblings(IReadOnlyList<SummarySeed> parts, Span<bool> within)
        {
            var any = false;
            for (var at = 0; at < parts.Count; at++)
            {
                within[at] = false;
                for (var j = 0; j < parts.Count; j++)
                {
                    if (j != at && Contains(parts[j], parts[at]))
                    {
                        within[at] = true;
                        break;
                    }
                }

                any |= !within[at];
            }

            if (_keptReads is null || !any)
                return;
            for (var at = 0; at < parts.Count; at++)
            {
                if (within[at])
                    continue;
                for (var j = 0; j < parts.Count; j++)
                {
                    if (j != at && !within[j] && KeptContains(parts[j], parts[at]))
                    {
                        within[at] = true;
                        break;
                    }
                }
            }
        }

        /// <summary>Folds an ordered holder in place: it becomes the flat seed it stands for, in content and reference order.</summary>
        public void Materialize(SummarySeed seed)
        {
            held.Materialize(seed);
            held.Storage?.Hold(seed);
            observations?.RecordSummaryMemberOrderedFold(seed.OwnEntryCount);
        }

        /// <summary>
        /// The change test of two nonempty seeds, one an ordered holder, past the reference-free tests
        /// (<see cref="SameContent"/>), decided as the copied seeds decide it with the flat seed in its place. There a seed that
        /// holds parts never equals a flat seed in structure, so their <see cref="SummarySeed.SetEquals"/> folds it in place;
        /// it is folded here too. Then each side is flat or an ordered holder, whose own references are all of its references:
        /// different references, or an ordered holder's requirement bound below a flat seed's counts, decide a change without
        /// folding the ordered holder; otherwise it is folded and the flat seeds compare.
        /// </summary>
        public bool Same(SummarySeed next, SummarySeed previous)
        {
            if (next.AbsorbedPartsWithoutFolding is not null && !next.IsOrderedHolder)
                next.FoldInPlace();
            if (previous.AbsorbedPartsWithoutFolding is not null && !previous.IsOrderedHolder)
                previous.FoldInPlace();
            var nextReferences = next.OwnPendingReferencesWithoutFolding;
            var previousReferences = previous.OwnPendingReferencesWithoutFolding;
            if ((nextReferences?.Count ?? 0) != (previousReferences?.Count ?? 0)
                || nextReferences is { Count: > 0 } && !nextReferences.SetEquals(previousReferences!))
            {
                return false;
            }

            if (next.IsOrderedHolder != previous.IsOrderedHolder)
            {
                var (holder, flat) = next.IsOrderedHolder ? (next, previous) : (previous, next);
                var (required, qualified) = UpperBound(holder);
                if (required < (flat.OwnRequiredNamesWithoutFolding?.Count ?? 0)
                    || qualified < (flat.OwnQualifiedParametersWithoutFolding?.Count ?? 0))
                {
                    return false;
                }

                // CHORDED CYCLES: a kept ordered holder and its flat successor with the same references compare by the
                // requirements of the holder's content, collected without folding it; an equal holder becomes the flat seed
                // it stands for by taking the successor's requirement sets beside its own references, a different one is
                // replaced as it is.
                if (previous.IsOrderedHolder && !FoldsAsBefore && _aliased?.Contains(previous) != true
                    && next.OwnVisibleNameCount == 0
                    && CollectedRequirements(previous, referencesInOwnSet: true) is { } collected)
                {
                    if (!next.HasRequirements(collected.Required, collected.Qualified))
                        return false;
                    previous.FoldAsRequirementsOf(next);
                    observations?.RecordSummaryMemberKeptHolderWithoutFold();
                    return true;
                }
            }

            if (next.IsOrderedHolder)
                Materialize(next);
            if (previous.IsOrderedHolder)
                Materialize(previous);
            return next.StructurallyEquals(previous);
        }

        /// <summary>
        /// Folds every ordered holder <paramref name="roots"/> reach — through the parts of other holders, not into an ordered
        /// holder's own (folding it drops them) — so that a converged component publishes the copied seeds' shapes. Each
        /// seed is walked once per solve: nothing gains a part after it is built.
        /// </summary>
        public void FoldReachable(IEnumerable<SummarySeed> roots)
        {
            var clean = _clean ??= new(ReferenceEqualityComparer.Instance);
            var walk = _walk ??= new();
            foreach (var root in roots)
                walk.Push(root);
            while (walk.TryPop(out var seed))
            {
                if (seed.AbsorbedPartsWithoutFolding is not { } parts || !clean.Add(seed))
                    continue;
                if ((clean.Count & 255) == 0)
                    cancellationToken.ThrowIfCancellationRequested();
                if (seed.IsOrderedHolder)
                {
                    Materialize(seed);
                    continue;
                }

                // A replaced seed whose change-test fold was left out, still held by a seed that stays: the copied change test
                // folded it, so it is folded now, before a later unit reads the seed that holds it.
                if (_foldSkipped?.Contains(seed) == true)
                {
                    seed.FoldInPlace();
                    held.Storage?.Hold(seed);
                    observations?.RecordSummaryMemberDeferredChangeTestFold(seed.OwnEntryCount);
                    continue;
                }

                foreach (var part in parts)
                    walk.Push(part);
            }
        }
    }

    /// <summary>
    /// TEST SEAM (<c>SharedPredecessorExpansionTests</c>): while set on the calling flow, the member solver holds no member
    /// seed (<see cref="HeldMemberSeeds"/>): every full expansion copies the member seeds it reads and folds them, the union
    /// the held representation must equal in content and reference order. Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> MemberSeedsCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>MixedCycleMemberScheduleTests</c>): while set on the calling flow, the member solver keeps the schedule
    /// it had before November 27 2026 — a mixed component's members queued in the order the walk discovered them, and the
    /// worklist taken first in, first out — the oracle the ranked schedule must equal in every member's content. Never set
    /// by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> MemberSolveInDiscoveryOrderForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>ExposurePathPartTests</c>): while set on the calling flow, the member solver makes no PATH SHARE
    /// (<see cref="TryPathShareMemberSeed"/>): a member that reads one predecessor and carries pending references takes the
    /// full expansion, which copies the predecessor and folds it, the union every path share must equal in content and
    /// reference order. Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> MemberPathSharesCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>ShareFoldBudgetTests</c>): while set on the calling flow, a single-predecessor share
    /// (<see cref="TryShareMemberSeed"/>) never folds what it holds, whatever its fold budget — the share chains the solver
    /// built before November 27 2026, which the folded shares must equal in content. Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> MemberSharesUnfoldedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>MixedCycleCompleteSeedTests</c>): while set on the calling flow, the member solver takes no complete seed
    /// in a mixed cycle (MIXED-CYCLE COMPLETE SEEDS): every cycle member copies and folds the member seeds it reads, compares
    /// its seeds by folding them, and holds nothing — the seeds the complete ones must equal in content, reference order and
    /// shape. The discovery order (<see cref="MemberSolveInDiscoveryOrderForTesting"/>) takes none either. Never set by
    /// production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> MixedCycleSeedsCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>MixedCycleOrderedHoldingTests</c>): while set on the calling flow, the member solver makes no ordered
    /// holder (ORDERED HOLDING): the first evaluation of a mixed-cycle member copies every reference-bearing member seed it
    /// reads into a flat seed, as before November 28 2026 — the seeds the ordered holders must equal in content, reference
    /// order and published shape. Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> ReferenceBearingSeedsCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>MixedCycleChordTests</c>): while set on the calling flow, the member solver's change test folds every
    /// kept holder and every replaced holder that carries no reference as the copied change test does, and a seed the change
    /// test keeps records nothing of what the evaluation equal to it read — the member solve as it was before CHORDED CYCLES
    /// (November 28 2026). Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> KeptAndReplacedHoldersFoldedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>SelfReadingMemberTests</c>): while set on the calling flow, every later evaluation of a member that forms
    /// a component of its own by reading itself takes the copied expansion, and its change test folds the seed it replaces
    /// or keeps — the member solve as it was before SELF-READING MEMBERS (November 28 2026). Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> SelfReadingMembersCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>SelfReadingMemberTests</c>): while set on the calling flow, the first evaluation of a member that forms a
    /// component of its own by reading itself takes the copied expansion even where the first nonempty seed it reads contains
    /// every other — the member solve as it was before FIRST VISITS (November 30 2026). Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> SelfReadingFirstVisitsCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>SelfReadingMemberTests</c>): while set on the calling flow, a later evaluation of a member that reads itself
    /// takes the copied expansion whenever a seed it reads before its flat own seed carries a reference in its own sets — the
    /// member solve as it was before SELF-READS AFTER REFERENCES (November 30 2026). Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> SelfReadsAfterReferencesCopiedForTesting = new();

    /// <summary>
    /// TEST SEAM (<c>ContainedMemberReadTests</c>): while set on the calling flow, a full member expansion unites every member
    /// seed it reads, even one that a flat seed it has already united provably contains — the member solve as it was before
    /// CONTAINED READS (December 1 2026). Never set by production code.
    /// </summary>
    internal static readonly AsyncLocal<bool> ContainedReadsUnitedForTesting = new();

    /// <summary>
    /// The member solver's worklist (<see cref="SolveMemberSeeds"/>). Each evaluation unit is RANKED by its position in the
    /// first-evaluation order and is queued at most once at a time; the solver always takes the queued unit of least rank.
    /// A unit re-queued because a member seed it read changed is therefore evaluated before every unit ranked after it: a
    /// component converges before any unit that reads it is first evaluated, and a change reaches a component's later
    /// members before they are evaluated again. With nothing re-queued (an acyclic level) the order is the first-evaluation
    /// order itself. The test seam's schedule takes the units first in, first out instead.
    /// </summary>
    private sealed class MemberWorklist
    {
        private readonly int[] _units;
        private readonly int[] _ranks;
        private readonly bool[] _queued;
        private readonly Queue<int>? _arrivals;
        private int _ranked;
        private int _least;

        public MemberWorklist(int capacity, bool firstInFirstOut)
        {
            _units = new int[capacity];
            _ranks = new int[capacity];
            _queued = new bool[capacity];
            _arrivals = firstInFirstOut ? new Queue<int>() : null;
        }

        /// <summary>Ranks <paramref name="unit"/> after every unit added before it, and queues it.</summary>
        public void Add(int unit)
        {
            _ranks[unit] = _ranked;
            _units[_ranked++] = unit;
            Enqueue(unit);
        }

        /// <summary>The rank of an added unit.</summary>
        public int RankOf(int unit) => _ranks[unit];

        /// <summary>The number of units ranked so far: the rank the next added unit takes.</summary>
        public int Ranked => _ranked;

        /// <summary>Queues a ranked unit unless it is queued already.</summary>
        public void Enqueue(int unit)
        {
            var rank = _ranks[unit];
            if (_queued[rank])
                return;
            _queued[rank] = true;
            if (_arrivals is not null)
                _arrivals.Enqueue(unit);
            else if (rank < _least)
                _least = rank;
        }

        public bool TryDequeue(out int unit)
        {
            if (_arrivals is not null)
            {
                if (!_arrivals.TryDequeue(out unit))
                    return false;
                _queued[_ranks[unit]] = false;
                return true;
            }

            while (_least < _ranked && !_queued[_least])
                _least++;
            if (_least == _ranked)
            {
                unit = -1;
                return false;
            }

            _queued[_least] = false;
            unit = _units[_least++];
            return true;
        }
    }

    /// <summary>
    /// MEMBERS BY REFERENCE (<see cref="ExpandAtLevel"/>): the member seeds of ONE level solve that an expansion may hold
    /// — a seed that, with every seed it holds by reference, carries no visible name and no pending reference, so
    /// holding it moves no reference — and the fold budget of each. Each seed is decided once per solve. A
    /// single-predecessor share outside a cycle takes the same budget (SHARE FOLDS, <see cref="FoldShareWhenSpent"/>).
    /// </summary>
    internal sealed class HeldMemberSeeds(FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        private readonly record struct FoldCost(int Budget, int WidthLowerBound, long Work);
        private static readonly FoldCost NotHeld = new(int.MinValue, 0, 0);
        private Dictionary<SummarySeed, FoldCost>? _known;
        private Stack<(SummarySeed Seed, bool PartsDone)>? _pending;
        // ORDERED HOLDING: the costs of the seeds MayHoldOrdered decided, and its walk's stack.
        private Dictionary<SummarySeed, FoldCost>? _orderedKnown;
        private Stack<(SummarySeed Seed, bool PartsDone)>? _orderedPending;
        // The scratch collections of the folds an exhausted budget makes, kept for the solve.
        private HashSet<SummarySeed>? _folded;
        private Stack<SummarySeed>? _foldPending;
        // CHORDED CYCLES: replaced reference-free holders whose change-test fold was left out (OrderedHolders.Decide).
        private HashSet<SummarySeed>? _foldsOnRead;

        /// <summary>
        /// SEED STORAGE: where a fold of a seed that is neither side of a change test is reserved, here
        /// (<see cref="FoldWhereLeftOut"/>) or in <see cref="OrderedHolders"/>. Only a solve with ordered holders makes one and
        /// sets this; null without a ledger. Every other fold here is of a seed the solve is still making.
        /// </summary>
        internal SeedStorage? Storage { get; set; }

        /// <summary>
        /// CHORDED CYCLES (<see cref="OrderedHolders.Decide"/>): records that the change test left out the fold of
        /// <paramref name="replaced"/>, a replaced holder that carries no visible name or pending reference. The copied
        /// change test folded it in place, and a fold budget reads a part's shape: until the solve folds it, every budget
        /// that reads it folds it first (<see cref="FoldWhereLeftOut"/>), so each budget reads the shape the copied seeds
        /// give it.
        /// </summary>
        public void FoldOnRead(SummarySeed replaced) => (_foldsOnRead ??= new(ReferenceEqualityComparer.Instance)).Add(replaced);

        // Folds a seed whose change-test fold was left out before a budget reads its shape (FoldOnRead).
        private void FoldWhereLeftOut(SummarySeed seed)
        {
            if (_foldsOnRead is not { Count: > 0 } leftOut || !leftOut.Remove(seed) || seed.AbsorbedPartsWithoutFolding is null)
                return;
            seed.FoldInPlace();
            Storage?.Hold(seed);
            observations?.RecordSummaryMemberDeferredFoldOnBudgetRead(seed.OwnEntryCount);
        }

        /// <summary>Folds the parts an expansion holds once its <see cref="Budget"/> is spent.</summary>
        public void FoldHeldParts(SummarySeed expanded)
            => expanded.FoldHeldParts(_folded ??= new(ReferenceEqualityComparer.Instance), _foldPending ??= new(), observations, cancellationToken);

        /// <summary>ORDERED HOLDING: folds an ordered holder in place with the solve's scratch collections and token.</summary>
        public void Materialize(SummarySeed orderedHolder)
            => orderedHolder.FoldHeldParts(_folded ??= new(ReferenceEqualityComparer.Instance), _foldPending ??= new(), null, cancellationToken);

        /// <summary>Whether <paramref name="member"/>, and every seed it holds, carries no visible name and no pending reference.</summary>
        public bool MayHold(SummarySeed member) => Budget(member) != NotHeld;

        /// <summary>
        /// Whether <see cref="MayHold"/> has already decided that <paramref name="member"/>, a seed that holds parts, carries no
        /// visible name and no pending reference — decided without computing anything (or caching anything) new.
        /// </summary>
        public bool KnownReferenceFree(SummarySeed member)
            => _known is { } known && known.TryGetValue(member, out var cost) && cost != NotHeld;

        /// <summary>
        /// SHARE FOLDS (<see cref="TryShareMemberSeed"/>): folds the parts a share just built holds, exactly as
        /// <see cref="ExpandAtLevel"/> folds an expansion's, when <see cref="MustFold"/> says its budget is spent. A share that
        /// carries a visible name or a pending reference, here or in a part, keeps its parts (a path-bearing chain is
        /// PATH PARTS' to settle). Its content is unchanged either way. The share's cost is not recorded: a reader that
        /// later asks <see cref="MayHold"/> measures the share as it stands, folded or not.
        /// </summary>
        public void FoldShareWhenSpent(SummarySeed share)
        {
            if (share.AbsorbedPartsWithoutFolding is not { } parts || !share.OwnSetsHoldNoNamesOrReferences)
                return;
            for (var i = 0; i < parts.Count; i++)
            {
                if (!MayHold(parts[i]))
                    return;
            }

            if (!MustFold(share, parts))
                return;
            FoldHeldParts(share);
            observations?.RecordSummaryMemberShareFold(share.OwnEntryCount);
        }

        internal bool MustFold(SummarySeed seed, IReadOnlyList<SummarySeed> parts)
        {
            var cost = Combined(seed, parts, ordered: false);
            return cost.Budget < 0 || cost.Work > 4L * cost.WidthLowerBound;
        }

        /// <summary>
        /// ORDERED HOLDING (<see cref="ExpandAtLevel"/>): whether <paramref name="member"/> may be held with its references
        /// added to the holder's own set — a seed with no visible name whose own pending references are every reference of
        /// its content (<see cref="SummarySeed.IsReferenceComplete"/>), every part it holds held under the same rule, or a
        /// seed <see cref="MayHold"/> accepts. Each seed is decided once per solve.
        /// </summary>
        public bool MayHoldOrdered(SummarySeed member) => OrderedBudget(member) != NotHeld;

        /// <summary>
        /// <see cref="MustFold"/> for an expansion holding reference-bearing parts (<see cref="MayHoldOrdered"/>): the same
        /// depth budget and work bound, a flat part's budget and width being its own requirements and its work its own
        /// entries, references included (for a reference-free seed, exactly <see cref="MustFold"/>'s costs).
        /// </summary>
        internal bool MustFoldOrdered(SummarySeed seed, IReadOnlyList<SummarySeed> parts)
        {
            var cost = Combined(seed, parts, ordered: true);
            return cost.Budget < 0 || cost.Work > 4L * cost.WidthLowerBound;
        }

        // A fold visits each distinct seed once. Sum the edges and own entries of every subtree,
        // counting a sibling already held by the other predecessor only once. A sibling with a short
        // part list contained in the other's (as when a share copies its small predecessor's own
        // entries and holds its parts, SHARE FOLDS) adds only its own entries and
        // edges, its subtree lying inside the other's; when each holds every part of the other, the
        // second is the one reduced. All other overlap overestimates work. Every own requirement set
        // is contained in the eventual folded answer.
        private FoldCost Combined(SummarySeed seed, IReadOnlyList<SummarySeed> parts, bool ordered)
        {
            if (_foldsOnRead is { Count: > 0 })
            {
                for (var i = 0; i < parts.Count; i++)
                    FoldWhereLeftOut(parts[i]);
            }

            var least = int.MaxValue;
            var width = seed.OwnRequirementCount;
            long work = (long)seed.OwnEntryCount + parts.Count;
            for (var i = 0; i < parts.Count; i++)
            {
                var part = parts[i];
                var cost = ordered ? OrderedCostOf(part)
                    : part.AbsorbedPartsWithoutFolding is null ? FlatCost(part) : _known![part];
                if (cost == NotHeld)
                    return NotHeld;
                least = Math.Min(least, cost.Budget);
                width = Math.Max(width, cost.WidthLowerBound);
                if (parts.Count != 2)
                    work = Math.Min(4L * int.MaxValue + 1, work + cost.Work);
                else if (!parts[1 - i].HasAbsorbed(part))
                {
                    var other = parts[1 - i];
                    var inside = HoldsCopiedParts(other, part, reduceEqualSets: i == 1);
                    work = Math.Min(4L * int.MaxValue + 1,
                        work + (inside ? (long)part.OwnEntryCount + part.AbsorbedPartsWithoutFolding!.Count : cost.Work));
                }
            }

            return new((int)Math.Max(int.MinValue + 1L, (long)least - parts.Count), width, work);
        }

        // A share can copy at most CopiedCompletedEntries edges. Checking longer lists for overlap
        // would rescan a wide predecessor for each of its readers. Held lists contain distinct parts,
        // so equal counts and containment imply equal sets in either order.
        private static bool HoldsCopiedParts(SummarySeed holder, SummarySeed seed, bool reduceEqualSets)
        {
            if (seed.AbsorbedPartsWithoutFolding is not { } parts || holder.AbsorbedPartsWithoutFolding is not { } held
                || parts.Count > SummarySeed.CopiedCompletedEntries || held.Count < parts.Count
                || (held.Count == parts.Count && !reduceEqualSets))
            {
                return false;
            }

            for (var i = 0; i < parts.Count; i++)
            {
                if (!holder.HasAbsorbed(parts[i]))
                    return false;
            }

            return true;
        }

        private static FoldCost FlatCost(SummarySeed seed)
            => seed.OwnSetsHoldNoNamesOrReferences
                ? new(seed.OwnRequirementCount, seed.OwnRequirementCount, seed.OwnRequirementCount)
                : NotHeld;

        /// <summary>
        /// THE FOLD BUDGET of a seed <see cref="MayHold"/> accepts: a seed that holds no part has its own entries (all of
        /// its width); a seed that holds parts has the smallest budget among them, less the number of parts it holds. A
        /// fold walks every part a seed holds, so an expansion whose result's budget would fall below zero folds its
        /// held parts instead of holding them (<see cref="ExpandAtLevel"/>; a share too, <see cref="FoldShareWhenSpent"/>):
        /// along every chain of held parts, the parts a fold walks never outnumber the entries of the folded seed the
        /// chain ends at, whose content the reader's seed contains. Over a chain of members that each hold their two
        /// predecessors, a chain whose width keeps
        /// growing folds pairs of members at widths that grow geometrically (20 folds over K = 1,000 members, about
        /// nine folded entries per member), and a chain of bounded width W folds two members every W / 2 + 2.
        /// </summary>
        private FoldCost Budget(SummarySeed member)
        {
            FoldWhereLeftOut(member);
            if (!member.OwnSetsHoldNoNamesOrReferences)
                return NotHeld;
            if (member.AbsorbedPartsWithoutFolding is null)
                return FlatCost(member);
            var known = _known ??= new(ReferenceEqualityComparer.Instance);
            if (known.TryGetValue(member, out var budget))
                return budget;
            // Post-order on the heap: a member seed can hold seeds as deep as a member chain.
            var pending = _pending ??= new();
            pending.Clear();
            pending.Push((member, false));
            while (pending.TryPop(out var entry))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (seed, partsDone) = entry;
                if (!partsDone)
                    FoldWhereLeftOut(seed);
                if (known.ContainsKey(seed))
                    continue;
                if (!seed.OwnSetsHoldNoNamesOrReferences)
                {
                    known.Add(seed, NotHeld);
                    continue;
                }

                if (seed.AbsorbedPartsWithoutFolding is not { } parts)
                {
                    known.Add(seed, FlatCost(seed));
                    continue;
                }

                if (!partsDone)
                {
                    pending.Push((seed, true));
                    for (var i = parts.Count - 1; i >= 0; i--)
                    {
                        if (!known.ContainsKey(parts[i]))
                            pending.Push((parts[i], false));
                    }

                    continue;
                }

                known.Add(seed, Combined(seed, parts, ordered: false));
            }

            return known[member];
        }

        // ORDERED HOLDING: a flat seed's cost when it may carry references — its own requirements as budget and width,
        // its own entries as work (FlatCost's for a reference-free seed).
        private static FoldCost OrderedFlatCost(SummarySeed seed)
            => seed.OwnVisibleNameCount == 0
                ? new(seed.OwnRequirementCount, seed.OwnRequirementCount, seed.OwnEntryCount)
                : NotHeld;

        // ORDERED HOLDING: the cost Combined reads for a part of an ordered expansion, computed before it was held.
        private FoldCost OrderedCostOf(SummarySeed part)
        {
            if (part.AbsorbedPartsWithoutFolding is null)
                return OrderedFlatCost(part);
            if (_known is { } known && known.TryGetValue(part, out var plain) && plain != NotHeld)
                return plain;
            return _orderedKnown![part];
        }

        /// <summary>
        /// ORDERED HOLDING: the fold cost of a seed <see cref="MayHoldOrdered"/> accepts, or <see cref="NotHeld"/>: a seed
        /// <see cref="MayHold"/> accepts has that cost; a direct flat input with more than eight references and at least
        /// as many references as requirements uses the ordinary union. Other flat inputs have <see cref="OrderedFlatCost"/>;
        /// a reference-complete holder combines the costs of its parts (each under the same rule) as <see cref="Budget"/>
        /// does. Post-order on the heap, each seed decided once per solve.
        /// </summary>
        private FoldCost OrderedBudget(SummarySeed member)
        {
            if (Budget(member) is var plain && plain != NotHeld)
                return plain;
            if (member.AbsorbedPartsWithoutFolding is null)
            {
                // A path-dominated flat input would copy at least as many references immediately as requirements it
                // could defer. Growing distinct paths exhaust the fold budget on every member. Use the ordinary union.
                var references = member.OwnPendingReferencesWithoutFolding?.Count ?? 0;
                if (references > SummarySeed.CopiedCompletedEntries && references >= member.OwnRequirementCount)
                    return NotHeld;
                return OrderedFlatCost(member);
            }
            if (member.OwnVisibleNameCount != 0 || !member.IsReferenceComplete)
                return NotHeld;
            var known = _orderedKnown ??= new(ReferenceEqualityComparer.Instance);
            if (known.TryGetValue(member, out var cost))
                return cost;
            var pending = _orderedPending ??= new();
            pending.Clear();
            pending.Push((member, false));
            while (pending.TryPop(out var entry))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (seed, partsDone) = entry;
                if (!partsDone)
                    FoldWhereLeftOut(seed);
                if (known.ContainsKey(seed))
                    continue;
                if (seed.AbsorbedPartsWithoutFolding is not { } parts)
                    continue;
                if (!partsDone)
                {
                    if (seed.OwnVisibleNameCount != 0 || !seed.IsReferenceComplete)
                    {
                        known.Add(seed, NotHeld);
                        continue;
                    }

                    if (Budget(seed) is var referenceFree && referenceFree != NotHeld)
                    {
                        known.Add(seed, referenceFree);
                        continue;
                    }

                    pending.Push((seed, true));
                    for (var i = parts.Count - 1; i >= 0; i--)
                    {
                        if (parts[i].AbsorbedPartsWithoutFolding is not null && !known.ContainsKey(parts[i]))
                            pending.Push((parts[i], false));
                    }

                    continue;
                }

                // Combined is NotHeld as soon as one part is.
                known.Add(seed, Combined(seed, parts, ordered: true));
            }

            return known[member];
        }
    }

    /// <summary>
    /// SEED STORAGE (January 1 2027; RUN-03, implementation only): the entries one level's member solve
    /// (<see cref="SolveMemberSeeds"/>) writes into the own sets of its seeds, one slot of the operation's ledger each,
    /// reserved at the end of the step that wrote them: an evaluation with its change test, or a fold. A step writes at most
    /// three times the names and references the level can require, so a solve passes the storage bound by no more than that
    /// before it stops. The solve's records keep replaced seeds reachable, so everything written stays reserved while it
    /// runs. The final seeds live in the resolution's memo: what they reach stays reserved for the resolution
    /// (<see cref="Keep"/>) and the rest is released, as all of it is when the solve fails. A seed that takes another seed's
    /// sets writes nothing. No representation rule of the solve bounds what it writes: K members that each read both
    /// neighbours and an input of their own write about 2K³/3 entries.
    /// </summary>
    internal sealed class SeedStorage(SummaryMemo memo) : IDisposable
    {
        private readonly StaticQueryResourceBudget.Lease _solve = memo.Ledger!.Temporary();
        private long _written;

        /// <summary>Reserves what was written into the own sets of <paramref name="seed"/> since it was last held.</summary>
        public void Hold(SummarySeed seed)
        {
            var written = seed.TakeUnstoredEntries();
            if (written == 0)
                return;
            _written += written;
            _solve.Add(written, memo.CancellationToken);
        }

        /// <summary>
        /// Ends the solve: what <paramref name="seeds"/>, the level's final seeds, reach stays reserved with the resolution's
        /// storage, each set once. A solve that wrote a few entries per member keeps them all without the walk.
        /// </summary>
        public void Keep(Dictionary<string, SummarySeed> seeds)
        {
            var kept = _written;
            if (kept > (long)SummarySeed.CopiedCompletedEntries * seeds.Count)
            {
                kept = 0;
                var reached = new HashSet<object>(ReferenceEqualityComparer.Instance);
                var pending = new Stack<SummarySeed>(seeds.Values);
                while (pending.TryPop(out var seed))
                {
                    if (!reached.Add(seed))
                        continue;
                    memo.CancellationToken.ThrowIfCancellationRequested();
                    foreach (var (set, count) in seed.OwnSetObjects())
                    {
                        if (reached.Add(set))
                            kept += count;
                    }

                    foreach (var part in seed.AbsorbedPartsWithoutFolding ?? [])
                        pending.Push(part);
                }
            }

            _solve.Dispose();
            memo.Storage?.Add(Math.Min(kept, _written), memo.CancellationToken);
        }

        public void Dispose() => _solve.Dispose();
    }

    /// <summary>
    /// A member solve's EXPANSION RECORDS (<see cref="SolveMemberSeeds"/>): for each base-seed content, the last seed a full
    /// evaluation of it made and the member seeds that evaluation read, by name. The seed an evaluation makes contains every
    /// member seed it reads — an expansion holds or copies each one, or leaves out one that a seed it copied contains
    /// (CONTAINED READS), and the routes that take a seed prove that seed contains the others — and member seeds are never
    /// changed in content, so a record's result contains each seed it read, every reference with at most the bound owners
    /// that seed carries. A view over the solve's own collections, made on the stack where an expansion reads it; the
    /// default view holds none.
    /// </summary>
    internal readonly struct ExpansionRecords(
        Dictionary<string, int> equationOf,
        SeedContent?[] contents,
        Dictionary<SeedContent, (SummarySeed Result, (string Name, SummarySeed Read)[] Reads)>? expansions)
    {
        private readonly Dictionary<string, int> _equationOf = equationOf;
        private readonly SeedContent?[] _contents = contents;
        private readonly Dictionary<SeedContent, (SummarySeed Result, (string Name, SummarySeed Read)[] Reads)>? _expansions = expansions;

        /// <summary>Whether this view holds the records of a solve.</summary>
        public bool Available => _expansions is not null;

        /// <summary>
        /// The member seeds read by the evaluation that produced <paramref name="producer"/>, the seed of member
        /// <paramref name="name"/>: its record's reads where the record's result is that seed or, with
        /// <paramref name="allowSharedResult"/>, a flat seed over its own sets (a later evaluation of a member that reads
        /// itself records such a seed). Null otherwise.
        /// </summary>
        public (string Name, SummarySeed Read)[]? ProducingReads(string name, SummarySeed producer, bool allowSharedResult)
        {
            if (_expansions is null || _contents[_equationOf[name]] is not { } key || !_expansions.TryGetValue(key, out var expansion))
                return null;
            if (ReferenceEquals(expansion.Result, producer)
                || allowSharedResult && expansion.Result.AbsorbedPartsWithoutFolding is null && expansion.Result.SharesOwnSetsWith(producer))
                return expansion.Reads;
            return null;
        }

        /// <summary>
        /// CONTAINED READS (<see cref="ExpandAtLevel"/>): whether the flat member seed <paramref name="read"/> lies within
        /// <paramref name="container"/>, the flat seed of member <paramref name="containerName"/>, in content and bound
        /// owners: it is that seed, or the evaluation that produced that seed read it (<see cref="ProducingReads"/>). The scan
        /// visits at most as many record entries as <paramref name="read"/> has own entries, the entries uniting it visits.
        /// A proof is counted with the entries it saves (<see cref="FrontEndTraversalObservations.SummaryMemberContainedReads"/>),
        /// every scan with its probes.
        /// </summary>
        public bool Contains(string containerName, SummarySeed container, SummarySeed read,
            FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
        {
            if (!ReferenceEquals(container, read))
            {
                observations?.RecordSummaryMemberContainedReadLookup();
                if (ProducingReads(containerName, container, allowSharedResult: true) is not { } reads)
                    return false;
                var allowance = read.OwnEntryCount;
                var probes = 0;
                var found = false;
                foreach (var (_, produced) in reads)
                {
                    if (probes == allowance)
                        break;
                    if ((probes++ & 255) == 0)
                        cancellationToken.ThrowIfCancellationRequested();
                    if (ReferenceEquals(produced, read))
                    {
                        found = true;
                        break;
                    }
                }

                observations?.RecordSummaryMemberContainedReadProbes(probes);
                if (!found)
                    return false;
            }

            observations?.RecordSummaryMemberContainedRead(read.OwnEntryCount);
            return true;
        }
    }

    // A base seed's CONTENT as the expansion cache's key (SolveMemberSeeds): its order-independent hash, computed once per
    // member, and content equality (SummarySeed.ContentEquals) — the four sets themselves, never serialized text. Base seeds
    // are not mutated while their level is solved, so a key stays valid for the whole solve.
    internal readonly record struct SeedContent(SummarySeed Seed, int Hash)
    {
        public static SeedContent Of(SummarySeed seed, FrontEndTraversalObservations? observations)
        {
            seed.RecordKeyCharacters(observations);
            return new(seed, seed.ContentHash());
        }

        public static readonly IEqualityComparer<SeedContent> Comparer = new ContentComparer();

        private sealed class ContentComparer : IEqualityComparer<SeedContent>
        {
            public bool Equals(SeedContent x, SeedContent y)
                => x.Hash == y.Hash && (ReferenceEquals(x.Seed, y.Seed) || x.Seed.ContentEquals(y.Seed));

            public int GetHashCode(SeedContent content) => content.Hash;
        }
    }

    // The SHARE shape: a base seed with no path whose visible names are all members of the level. Its
    // expansion is exactly its own requirements, qualified at the level, united with those members' seeds.
    private static bool HasShareShape(SummarySeed baseSeed, Dictionary<string, int> members)
        => baseSeed.PendingReferences.Count == 0
            && baseSeed.VisiblePropertyDependencyNames.Count != 0
            && baseSeed.VisiblePropertyDependencyNames.All(members.ContainsKey);

    /// <summary>
    /// The expansion of a share-shaped base seed, built by SHARING the members' seeds it reads (see
    /// <see cref="SolveMemberSeeds"/>): content-empty member seeds contribute nothing, and the rest must be ONE seed.
    /// Null when the base seed does not have that shape or reads several distinct non-empty seeds.
    /// <para>SHARE FOLDS (November 27 2026; implementation only, no requirement, classification, diagnostic or Lean rule).
    /// A share starts with its own qualified requirements and adds the member through <see cref="SummarySeed.AbsorbCompleted"/>.
    /// A small non-deferred member can contribute both own entries and direct parts within the copy threshold. Over a
    /// narrow chain <c>P(i) = P(i-1) + p(i)</c> the shares hold one another, one level deeper every eight members, and
    /// they never folded: every chain member's fold budget fell by one per level until no reader could hold it, so each
    /// reader's expansion (a path-bearing reader's included, <see cref="TryPathShareMemberSeed"/>) copied its member's
    /// whole width, K² / 2 entries over K readers. When <paramref name="foldsHeldParts"/> (a member outside a cycle), a
    /// share that carries no visible name or pending reference, here or in what it holds, now takes MEMBERS BY
    /// REFERENCE's budget (<see cref="HeldMemberSeeds.FoldShareWhenSpent"/>): it folds what it holds as soon as its depth
    /// budget would fall below zero or the entries and edges a reader could visit exceed four times a lower bound on its
    /// width. A fold writes the share's own sets, then the member's content depth first, the order a reader's fold
    /// writes them. Published requirements, capture order and pending-reference order stay the same. The chain folds at widths that grow
    /// geometrically, and its readers hold it. A cycle member keeps the shares as they were: its seed is evaluated again
    /// while the cycle converges, and in a mixed cycle's first pass a chain is still reference-free before the member
    /// that closes the cycle is evaluated, so a fold there would be work the next pass discards. A path-bearing chain
    /// keeps its shares too (PATH PARTS settles its parts).</para>
    /// <para><paramref name="sharedRead"/> is the one nonempty member seed a new share took, copied when small or held, and
    /// null for every other result (SELF-READING MEMBERS reads it on the member's later evaluations).</para>
    /// </summary>
    private static SummarySeed? TryShareMemberSeed(SummarySeed baseSeed, RecordingMemberSeeds seeds, LevelContext level,
        bool foldsHeldParts, ref HeldMemberSeeds? held, out SummarySeed? sharedRead, Func<SummarySeed, bool>? takesComplete = null)
    {
        sharedRead = null;
        if (baseSeed.PendingReferences.Count != 0 || baseSeed.VisiblePropertyDependencyNames.Count == 0)
            return null;

        SummarySeed? shared = null;
        SummarySeed? empty = null;
        foreach (var name in baseSeed.VisiblePropertyDependencyNames)
        {
            if (!seeds.Seeds.TryGetValue(name, out var member))
                return null;
            if (member.IsEmptyWithoutFolding())
            {
                empty ??= member;
                continue;
            }

            if (shared is not null && !ReferenceEquals(shared, member))
                return null;
            shared = member;
        }

        foreach (var name in baseSeed.VisiblePropertyDependencyNames)
            seeds.Reads.Add(name);
        if (baseSeed.RequiredAncestorOwnedParameterNames.Count == 0 && baseSeed.OwnerQualifiedParameters.Count == 0)
            return shared ?? empty;

        // MIXED-CYCLE COMPLETE SEEDS: where the copied seeds' change test folds this share into a new flat seed
        // (takesComplete), that seed is a new seed over the complete member's own sets: they already hold the share's own
        // requirements, and the share writes its references in the member's order.
        if (shared is not null && takesComplete?.Invoke(shared) == true)
        {
            level.Memos.Observations?.RecordSummaryMemberCompleteSeed();
            return shared.WithSharedOwnSets();
        }

        // Own requirements, qualified here exactly as a full expansion qualifies them (the shared
        // member is already qualified at this level, and qualification distributes over union). A name
        // set the qualification empties is released, so neither a copy of the member nor a share fold
        // unites into a set that HashSet.Remove emptied.
        var delta = new SummarySeed(
            baseSeed.RequiredAncestorOwnedParameterNames,
            ownerQualifiedParameters: baseSeed.OwnerQualifiedParameters);
        delta.QualifyOwnParameters(level.Algorithm, level.ParameterNames, level.Memos.Observations);
        if (shared is null)
            return delta;
        delta.AbsorbCompleted(shared);
        sharedRead = shared;
        if (foldsHeldParts && delta.AbsorbedPartsWithoutFolding is not null)
            (held ??= new(level.Memos.Observations, level.Memos.SharedMemo.CancellationToken)).FoldShareWhenSpent(delta);
        return delta;
    }

    /// <summary>
    /// PATH SHARES (November 2026; implementation only, no requirement, classification, diagnostic or Lean rule): the
    /// expansion of a member outside a cycle whose base seed carries pending references and reads ONE distinct nonempty
    /// member seed of the level (every visible name a member, the others empty), built by HOLDING that seed instead of
    /// copying it. The full expansion (<see cref="ExpandAtLevel"/>, union mode) writes the base seed's requirements, then
    /// the member's content, then each base reference anchored at the level, and qualifies the names the level binds; the
    /// member is already its own expansion at the level, so the qualification distributes over the union and qualifies
    /// nothing of the member's. A path share holds the base requirements, qualified, in its own sets, then the member and
    /// then a DELTA seed with the anchored references, as parts: a fold writes its own sets, then each part depth first in
    /// order, so the same entries are written in the same order, and the references keep the union's order and the narrowing
    /// of a key written twice (MEMBERS BY REFERENCE: ORDER). A base reference that selects a member of the level (which the
    /// expansion would replace by that member's seed) leaves the member to the full expansion, and so does a predecessor
    /// the full expansion would copy anyway (a flat seed of at most <see cref="SummarySeed.CopiedCompletedEntries"/>
    /// entries) or one whose fold budget is spent.
    /// <para>THE FOLD BUDGET. A reader that folds a path share walks its chain of held predecessors. A flat predecessor's
    /// budget is its entry count, and a path share's is its predecessor's less its two parts; a member whose budget would
    /// fall below zero takes the full expansion, which folds the chain into a flat seed of at least that width. Along the
    /// chain a fold therefore walks fewer parts than the flat seed it ends at holds entries, and a chain whose width keeps
    /// growing folds at widths that grow geometrically.</para>
    /// </summary>
    private static SummarySeed? TryPathShareMemberSeed(SummarySeed baseSeed, RecordingMemberSeeds seeds, LevelContext level,
        Dictionary<SummarySeed, int> budgets, SeedStorage? storage)
    {
        if (baseSeed.PendingReferences.Count == 0 || baseSeed.VisiblePropertyDependencyNames.Count == 0)
            return null;

        SummarySeed? held = null;
        var memo = level.Memos.SharedMemo;
        var visited = 0;
        foreach (var name in baseSeed.VisiblePropertyDependencyNames)
        {
            if ((visited++ & 255) == 0) memo.CancellationToken.ThrowIfCancellationRequested();
            if (!seeds.Seeds.TryGetValue(name, out var member))
                return null;
            if (member.IsEmptyWithoutFolding())
                continue;
            if (held is not null && !ReferenceEquals(held, member))
                return null;
            held = member;
        }

        if (held is null || held.AbsorbedPartsWithoutFolding is null && held.OwnEntryCount <= SummarySeed.CopiedCompletedEntries)
            return null;
        var budget = PathShareBudget(held, budgets, memo.CancellationToken) - 2L;
        if (budget < 0)
            return null;

        var context = level.Memos.CompletedContext;
        foreach (var pending in baseSeed.PendingReferences)
        {
            if ((visited++ & 255) == 0) memo.CancellationToken.ThrowIfCancellationRequested();
            if (memo.SelectsLocalMember(pending, context) && seeds.Seeds.ContainsKey(pending.Head))
                return null;
        }

        // The full expansion's cancellation checkpoint (ExpandAtLevel observes one on entry).
        memo.ObserveCancellation();
        foreach (var name in baseSeed.VisiblePropertyDependencyNames)
        {
            if ((visited++ & 255) == 0) memo.CancellationToken.ThrowIfCancellationRequested();
            seeds.Reads.Add(name);
        }
        var value = new SummarySeed(baseSeed.RequiredAncestorOwnedParameterNames,
            ownerQualifiedParameters: baseSeed.OwnerQualifiedParameters);
        value.QualifyOwnParameters(level.Algorithm, level.ParameterNames, level.Memos.Observations);
        var delta = new SummarySeed();
        foreach (var pending in baseSeed.PendingReferences)
        {
            if ((visited++ & 255) == 0) memo.CancellationToken.ThrowIfCancellationRequested();
            memo.UseContext();
            delta.AddPendingReference(pending.At(context), keepHeldParts: false);
        }

        value.AbsorbReference(held);
        value.AbsorbReference(delta);
        // SEED STORAGE: the one evaluation that writes a second seed. The solve reserves the one it returns.
        storage?.Hold(delta);
        budgets[value] = (int)budget;
        // A delta is a leaf of the share's own entries: it limits no chain (its references are entries of every fold).
        budgets[delta] = int.MaxValue;
        level.Memos.Observations?.RecordSummaryMemberPathShare();
        return value;
    }

    // PATH SHARES: the fold budget of a member seed — its entry count when it holds no part, the one recorded for a path share
    // or a delta, otherwise the least budget among its parts less its part count (MEMBERS BY REFERENCE's budget, which a
    // seed a share or a copy made holding parts has too). Each seed is decided once per solve, in post-order on the heap.
    private static long PathShareBudget(SummarySeed root, Dictionary<SummarySeed, int> budgets, CancellationToken cancellationToken)
    {
        if (root.AbsorbedPartsWithoutFolding is null)
            return root.OwnEntryCount;
        if (budgets.TryGetValue(root, out var known))
            return known;
        var pending = new Stack<(SummarySeed Seed, bool PartsDone)>();
        pending.Push((root, false));
        while (pending.TryPop(out var entry))
        {
            cancellationToken.ThrowIfCancellationRequested();
            var (seed, partsDone) = entry;
            if (seed.AbsorbedPartsWithoutFolding is not { } parts || budgets.ContainsKey(seed))
                continue;
            if (!partsDone)
            {
                pending.Push((seed, true));
                for (var i = parts.Count - 1; i >= 0; i--)
                {
                    if ((i & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                    if (parts[i].AbsorbedPartsWithoutFolding is not null && !budgets.ContainsKey(parts[i]))
                        pending.Push((parts[i], false));
                }
                continue;
            }

            long least = int.MaxValue;
            for (var i = 0; i < parts.Count; i++)
            {
                if ((i & 255) == 0) cancellationToken.ThrowIfCancellationRequested();
                var part = parts[i];
                least = Math.Min(least, budgets.TryGetValue(part, out var partBudget) ? partBudget : part.OwnEntryCount);
            }
            budgets.Add(seed, (int)Math.Max(int.MinValue + 1L, least - parts.Count));
        }

        return budgets[root];
    }

    // Exact content equality of a member's new and previous seed, without folding when structure decides. With
    // referenceFree (a mixed-cycle member, MIXED-CYCLE COMPLETE SEEDS), a seed that carries a reference differs from one
    // that holds parts and carries none anywhere (HeldMemberSeeds.MayHold), decided without folding either.
    // ORDERED HOLDING: an ordered holder on either side is taken as the flat seed it stands for (OrderedHolders.Same); it
    // carries a reference in its own set and is no reference-free held seed, so the tests above answer for it as for that one.
    private static bool SameContent(SummarySeed next, SummarySeed previous, HeldMemberSeeds? referenceFree = null,
        OrderedHolders? orderedHolders = null)
    {
        if (ReferenceEquals(next, previous))
            return true;
        if (previous.IsEmptyWithoutFolding())
            return next.IsEmptyWithoutFolding();
        if (referenceFree is not null
            && (CarriesReferenceAgainstReferenceFree(next, previous, referenceFree)
                || CarriesReferenceAgainstReferenceFree(previous, next, referenceFree)))
        {
            return false;
        }

        if (orderedHolders is not null && (next.IsOrderedHolder || previous.IsOrderedHolder))
            return orderedHolders.Same(next, previous);
        if (next.StructurallyEquals(previous))
            return true;
        // A holder the change test decides without folding it (OrderedHolders.Decide): a replaced one is left unfolded, a
        // kept one takes its successor's requirement sets.
        return orderedHolders?.Decide(next, previous) ?? next.SetEquals(previous);

        static bool CarriesReferenceAgainstReferenceFree(SummarySeed carrier, SummarySeed other, HeldMemberSeeds referenceFree)
            => !carrier.OwnSetsHoldNoReferences && other.AbsorbedPartsWithoutFolding is not null && referenceFree.MayHold(other);
    }

    /// <summary>
    /// The member-seed map of a level whose fixed point is being solved, recording which members'
    /// seeds an expansion READ (a <see cref="TryGetValue"/> hit): the solver re-evaluates a member
    /// exactly when a seed it read has changed. Presence tests (<see cref="ContainsKey"/>) are
    /// structural — which members a level declares never changes — and record nothing.
    /// </summary>
    private sealed class RecordingMemberSeeds(Dictionary<string, SummarySeed> seeds) : IReadOnlyDictionary<string, SummarySeed>
    {
        public Dictionary<string, SummarySeed> Seeds { get; } = seeds;

        public HashSet<string> Reads { get; } = new(StringComparer.Ordinal);

        public bool TryGetValue(string key, [System.Diagnostics.CodeAnalysis.MaybeNullWhen(false)] out SummarySeed value)
        {
            if (!Seeds.TryGetValue(key, out value))
                return false;
            Reads.Add(key);
            return true;
        }

        public SummarySeed this[string key]
        {
            get
            {
                var value = Seeds[key];
                Reads.Add(key);
                return value;
            }
        }

        public bool ContainsKey(string key) => Seeds.ContainsKey(key);

        public IEnumerable<string> Keys => Seeds.Keys;

        public IEnumerable<SummarySeed> Values => throw new NotSupportedException("A member-seed view is read by name.");

        public int Count => Seeds.Count;

        public IEnumerator<KeyValuePair<string, SummarySeed>> GetEnumerator()
            => throw new NotSupportedException("A member-seed view is read by name.");

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    private static HashSet<string> CreateNameSet(IEnumerable<string>? names = null)
        => names is null
            ? new HashSet<string>(StringComparer.Ordinal)
            : new HashSet<string>(names, StringComparer.Ordinal);
}
