using System.Diagnostics.CodeAnalysis;

namespace KatLang;

/// <summary>
/// FE-3: the immutable parameter-pattern list implicit lifting stores as an owner's
/// <see cref="Algorithm.User.ParameterPatterns"/> — the SHARED SIGNATURE TEMPLATE of every owner
/// whose lifted signature has the same content, instead of one freshly copied list per owner.
///
/// <para><b>Shape, not declaration.</b> A template holds only immutable signature shape: the
/// ordered pattern records (nested mutable memberships are snapshotted once; immutable capture leaves are shared with the callee that
/// declared them) and facts derived from them. It holds no owner, activation, value, cache entry,
/// host result, random state, or cancellation state. The SEMANTIC parameter identity stays
/// owner-relative — <c>(owner declaration, slot)</c> — exactly as before FE-3, when K owners already
/// held the same lifted capture records in K separate lists: two owners sharing one template are
/// still two declarations (<see cref="Algorithm.Declaration"/>), bind in their own activations, and
/// are never collapsed. Sharing the LIST is sound because a list's identity carries nothing an
/// owner-specific consumer may key on; every memo keyed by a pattern-list instance derives only
/// content facts from it.</para>
///
/// <para><b>Two forms, depth at most one.</b> A FLAT template stores every pattern. A COMPOSED
/// owner signature is an owner-local head (the owner's own patterns, a small delta) followed by
/// one FLAT shared tail template (the lifted signature many owners share): its storage and every
/// fact derived from it cost the head, never the tail. A tail is never itself composed, so
/// extending a composed signature copies its local head: a chain of N distinct-name lifting links
/// is Θ(N²) physical, and <see cref="ImplicitSignatureTemplateInterner.Compose"/> charges each copy to
/// the operation's static ledger.</para>
///
/// <para><b>No mutation route.</b> Only <see cref="IReadOnlyList{T}"/> is implemented, so a
/// template shared by many owners cannot be changed through any of them (the baseline's per-owner
/// <c>List</c> could be down-cast and mutated). Facts are computed on first use and published
/// atomically; they are pure functions of the immutable content, so concurrent readers of a
/// retained parse result observe the same values.</para>
///
/// <para><b>Lifetime.</b> Templates are created by one resolution run
/// (<see cref="ImplicitSignatureTemplateInterner"/>) and live exactly as long as the elaborated
/// tree that references them; there is no static registry.</para>
/// </summary>
internal sealed class ImplicitSignatureTemplate : IReadOnlyList<ParameterPattern>
{
    private readonly ParameterPattern[] _items;
    private readonly ImplicitSignatureTemplate? _tail;
    private TemplateFacts? _facts;

    private ImplicitSignatureTemplate(ParameterPattern[] items, ImplicitSignatureTemplate? tail)
    {
        System.Diagnostics.Debug.Assert(tail is null || tail._tail is null, "A tail template is always flat.");
        _items = items;
        _tail = tail;
        Count = items.Length + (tail?.Count ?? 0);
        HasStructuralParameterPattern = tail?.HasStructuralParameterPattern == true || CallableSignature.ContainsStructuralParameter(items);
    }

    /// <summary>A flat template over a freshly built array whose ownership transfers here.</summary>
    internal static ImplicitSignatureTemplate Flat(ParameterPattern[] items) => new(items, tail: null);

    /// <summary>
    /// An owner signature: <paramref name="head"/> (the owner's own patterns, copied) followed by the
    /// flat shared <paramref name="tail"/>. The caller guarantees the head's capture names are
    /// disjoint from the tail's, so first-occurrence facts compose without a scan of the tail.
    /// </summary>
    internal static ImplicitSignatureTemplate Compose(IReadOnlyList<ParameterPattern> head, ImplicitSignatureTemplate tail)
    {
        if (head.Count == 0)
            return tail;
        // Extending a composed signature copies only its local delta, never its flat tail.
        return tail._tail is { } shared
            ? new([.. head, .. tail._items], shared)
            : new([.. head], tail);
    }

    public int Count { get; }

    /// <summary>Computed over the local head. All owners of the tail reuse its answer.</summary>
    internal bool HasStructuralParameterPattern { get; }

    /// <summary>The owner-local head of a composed signature (the whole template when flat).</summary>
    internal IReadOnlyList<ParameterPattern> Head => _items;

    /// <summary>The flat shared tail of a composed signature, or null for a flat template.</summary>
    internal ImplicitSignatureTemplate? Tail => _tail;

    /// <summary>True for a composed owner signature (an owner-local head over a shared tail).</summary>
    internal bool IsComposed => _tail is not null;

    public ParameterPattern this[int index]
        => (uint)index < (uint)_items.Length
            ? _items[index]
            : _tail is { } tail
                ? tail[index - _items.Length]
                : throw new ArgumentOutOfRangeException(nameof(index));

    public IEnumerator<ParameterPattern> GetEnumerator()
    {
        foreach (var item in _items)
            yield return item;
        if (_tail is { } tail)
        {
            foreach (var item in tail._items)
                yield return item;
        }
    }

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();

    /// <summary>The template's content facts, computed once (shared by every owner of the template).</summary>
    internal TemplateFacts Facts
    {
        get
        {
            var facts = Volatile.Read(ref _facts);
            if (facts is not null)
                return facts;
            facts = new TemplateFacts(this);
            return Interlocked.CompareExchange(ref _facts, facts, null) ?? facts;
        }
    }

    // X-02 needs only pattern validity, including one collector count across a composed head and tail.
    // Keep this fact separate from the occurrence projection: a cold template can be checked in
    // bounded blocks, and an interrupted computation publishes no partial verdict.
    internal ParameterSignatureViolation? GetSignatureViolation(ValidationWork? work) => GetValidity(work).Violation;

    private SignatureValidity? _validity;

    private SignatureValidity GetValidity(ValidationWork? work)
    {
        if (Volatile.Read(ref _validity) is { } known)
            return known;

        var tail = _tail?.GetValidity(work);
        var topCollectors = ComputedFacts?.TopLevelCollectingCount;
        if (topCollectors is null)
        {
            topCollectors = tail?.TopCollectors ?? 0;
            foreach (var pattern in _items)
            {
                work?.Step();
                if (pattern is CaptureParameterPattern { Kind: ParameterKind.Collecting })
                    topCollectors++;
            }
        }

        var validity = new SignatureValidity(topCollectors.Value,
            tail?.Singleton == true || ParameterPattern.FindSingletonSequenceGroup(_items, work) is not null,
            topCollectors > 1 || tail?.MultipleCollectors == true || ParameterPattern.MultipleCollectingAtAnyLevel(_items, work),
            tail?.RepeatedCollector == true || ParameterPattern.RepeatedCaptureIncludingCollecting(_items, work));
        return Interlocked.CompareExchange(ref _validity, validity, null) ?? validity;
    }

    private sealed record SignatureValidity(int TopCollectors, bool Singleton, bool MultipleCollectors, bool RepeatedCollector)
    {
        internal ParameterSignatureViolation? Violation { get; } =
            ParameterPattern.SignatureViolationOf(Singleton, MultipleCollectors, RepeatedCollector);
    }

    /// <summary>Already computed occurrence facts, without starting their per-path capture projection.</summary>
    internal TemplateFacts? ComputedFacts => Volatile.Read(ref _facts);

    /// <summary>
    /// Content facts of one template: the flattened captures and names in order, the name SET,
    /// first-occurrence lookup by name, and the top-level collecting shape. A flat template's
    /// facts cost its width once; a composed signature's facts cost its head and reuse the tail's.
    /// </summary>
    internal sealed class TemplateFacts
    {
        private readonly ImplicitSignatureTemplate _template;
        private readonly ParameterPattern[] _headPatterns;
        private readonly ParameterDeclaration[] _headCaptures;
        private readonly Dictionary<string, ParameterDeclaration> _headFirstCapture;
        private readonly TemplateFacts? _tail;

        internal TemplateFacts(ImplicitSignatureTemplate template)
        {
            _template = template;
            _headPatterns = template._items;
            _tail = template._tail?.Facts;
            _headCaptures = [.. ParameterPattern.SelectCapturesSkippingBarrenNodes(template._items)];
            _headFirstCapture = new Dictionary<string, ParameterDeclaration>(_headCaptures.Length, StringComparer.Ordinal);
            foreach (var capture in _headCaptures)
                _headFirstCapture.TryAdd(capture.Name, capture);
            CaptureCount = _headCaptures.Length + (_tail?.CaptureCount ?? 0);
            var headCollecting = 0;
            var headTopLevel = 0;
            foreach (var pattern in template._items)
            {
                if (pattern is not CaptureParameterPattern capture)
                    continue;
                headTopLevel++;
                if (capture.Kind == ParameterKind.Collecting)
                    headCollecting++;
            }

            NestedHeadCaptureCount = _headCaptures.Length - headTopLevel;
            TopLevelCollectingCount = headCollecting + (_tail?.TopLevelCollectingCount ?? 0);
            HasEmptyGroup = Array.Exists(_headPatterns, ContainsEmptyGroup) || (_tail?.HasEmptyGroup ?? false);
            HasRecoveryPlaceholder = Array.Exists(_headCaptures, static capture => capture.IsRecoveryPlaceholder)
                || (_tail?.HasRecoveryPlaceholder ?? false);
            Captures = _tail is null ? _headCaptures : new ConcatReadOnlyList<ParameterDeclaration>(_headCaptures, _tail.Captures);
            var headNames = new string[_headCaptures.Length];
            for (var i = 0; i < headNames.Length; i++)
                headNames[i] = _headCaptures[i].Name;
            Names = _tail is null ? headNames : new ConcatReadOnlyList<string>(headNames, _tail.Names);
            NameSet = _tail is null
                ? new NameSetView(_headFirstCapture, tail: null)
                : new NameSetView(_headFirstCapture, _tail.NameSet);
        }

        /// <summary>The number of captures (Lean: <c>(patterns.flatMap captures).length</c>).</summary>
        public int CaptureCount { get; }

        /// <summary>The captures of the template's own patterns (a composed signature's head) that stand inside a structural group.</summary>
        public int NestedHeadCaptureCount { get; }

        /// <summary>Top-level collecting captures (the binder's movable collector count).</summary>
        public int TopLevelCollectingCount { get; }

        /// <summary>Whether lifting must remove an empty structural group, at any nesting level.</summary>
        public bool HasEmptyGroup { get; }

        private static bool ContainsEmptyGroup(ParameterPattern pattern)
            => ParameterPattern.StructuralItems(pattern) is { } items
                && (items.Count == 0 || items.Any(ContainsEmptyGroup));

        /// <summary>Whether a capture is a parser recovery placeholder (editor metadata displays it as <c>?</c>).</summary>
        public bool HasRecoveryPlaceholder { get; }

        /// <summary>The flattened capture declarations, left to right, duplicates included.</summary>
        public IReadOnlyList<ParameterDeclaration> Captures { get; }

        /// <summary>The flattened capture names, left to right, duplicates included.</summary>
        public IReadOnlyList<string> Names { get; }

        /// <summary>The capture names as a set (read-only; shared by every owner of the template).</summary>
        public IReadOnlySet<string> NameSet { get; }

        /// <summary>The FIRST capture declaring <paramref name="name"/> (first occurrence wins).</summary>
        public bool TryGetFirstCapture(string name, [NotNullWhen(true)] out ParameterDeclaration? capture)
        {
            if (_headFirstCapture.TryGetValue(name, out capture))
                return true;
            if (_tail is not null)
                return _tail.TryGetFirstCapture(name, out capture);
            capture = null;
            return false;
        }

        /// <summary>
        /// X-02: the structural validity of the signature (<see cref="ParameterPattern.FindSignatureViolation"/>),
        /// computed on first read and composed like every other fact — a composed signature's head facts
        /// plus its shared tail's, the top-level collector count spanning both. A repeated name never
        /// spans them: the head's capture names are disjoint from the tail's (<see cref="ImplicitSignatureTemplate.Compose"/>).
        /// </summary>
        public ParameterSignatureViolation? SignatureViolation => _template.GetSignatureViolation(null);

        /// <summary>
        /// The first-occurrence binding kind of each name — the forwarding SOURCE kinds of an owner
        /// whose signature this is (the resolver's <c>BuildSourceBindingKinds</c>), as a read-only view.
        /// </summary>
        public IReadOnlyDictionary<string, ParameterKind> BindingKinds
        {
            get
            {
                var view = Volatile.Read(ref _bindingKinds);
                if (view is not null)
                    return view;
                view = new BindingKindView(this);
                return Interlocked.CompareExchange(ref _bindingKinds, view, null) ?? view;
            }
        }

        private BindingKindView? _bindingKinds;

        /// <summary>
        /// The flat <see cref="CallableParameter"/> list of a signature over this template with the
        /// given parameter source (the signature's <c>Parameters</c>), built once per source and shared
        /// by every owner's signature; a composed signature builds only its head's parameters.
        /// </summary>
        public IReadOnlyList<CallableParameter> CallableParameters(CallableParameterSource source)
        {
            var slots = Volatile.Read(ref _callableParameters);
            if (slots is null)
            {
                slots = new IReadOnlyList<CallableParameter>?[Enum.GetValues<CallableParameterSource>().Length];
                slots = Interlocked.CompareExchange(ref _callableParameters, slots, null) ?? slots;
            }

            var index = (int)source;
            var computed = Volatile.Read(ref slots[index]);
            if (computed is not null)
                return computed;
            var head = CallableSignature.CreateParameters(_headPatterns, source).ToArray();
            computed = _tail is null ? head : new ConcatReadOnlyList<CallableParameter>(head, _tail.CallableParameters(source));
            return Interlocked.CompareExchange(ref slots[index], computed, null) ?? computed;
        }

        private IReadOnlyList<CallableParameter>?[]? _callableParameters;
    }

    /// <summary>
    /// A read-only name set over a head map and an optional (disjoint) tail set. A composed
    /// signature's set exposes its shared <see cref="Tail"/> so a consumer can decide a question
    /// about the tail once for every owner of the template and test only the owner's head.
    /// </summary>
    internal sealed class NameSetView(Dictionary<string, ParameterDeclaration> head, IReadOnlySet<string>? tail) : IReadOnlySet<string>
    {
        /// <summary>The shared tail template's name set of a composed signature, or null for a flat one.</summary>
        public IReadOnlySet<string>? Tail => tail;

        public int Count => head.Count + (tail?.Count ?? 0);

        public bool Contains(string item) => head.ContainsKey(item) || (tail?.Contains(item) ?? false);

        public IEnumerator<string> GetEnumerator()
        {
            foreach (var name in head.Keys)
                yield return name;
            if (tail is not null)
            {
                foreach (var name in tail)
                    yield return name;
            }
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();

        public bool IsProperSubsetOf(IEnumerable<string> other) => ToSet().IsProperSubsetOf(other);
        public bool IsProperSupersetOf(IEnumerable<string> other) => ToSet().IsProperSupersetOf(other);
        public bool IsSubsetOf(IEnumerable<string> other) => ToSet().IsSubsetOf(other);
        public bool IsSupersetOf(IEnumerable<string> other) => ToSet().IsSupersetOf(other);
        public bool Overlaps(IEnumerable<string> other) => other.Any(Contains);
        public bool SetEquals(IEnumerable<string> other) => ToSet().SetEquals(other);

        private HashSet<string> ToSet() => new(this, StringComparer.Ordinal);
    }

    /// <summary>First-occurrence binding kinds of a template, read through its facts.</summary>
    private sealed class BindingKindView(TemplateFacts facts) : IReadOnlyDictionary<string, ParameterKind>
    {
        public ParameterKind this[string key]
            => facts.TryGetFirstCapture(key, out var capture) ? capture.Kind : throw new KeyNotFoundException(key);

        public IEnumerable<string> Keys => facts.NameSet;

        public IEnumerable<ParameterKind> Values => Keys.Select(key => this[key]);

        public int Count => facts.NameSet.Count;

        public bool ContainsKey(string key) => facts.NameSet.Contains(key);

        public bool TryGetValue(string key, out ParameterKind value)
        {
            if (facts.TryGetFirstCapture(key, out var capture))
            {
                value = capture.Kind;
                return true;
            }

            value = default;
            return false;
        }

        public IEnumerator<KeyValuePair<string, ParameterKind>> GetEnumerator()
        {
            foreach (var key in Keys)
                yield return new(key, this[key]);
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }
}

/// <summary>An O(1)-indexed read-only view of <c>head ++ tail</c> (both immutable).</summary>
internal sealed class ConcatReadOnlyList<T>(IReadOnlyList<T> head, IReadOnlyList<T> tail) : IReadOnlyList<T>
{
    public int Count { get; } = head.Count + tail.Count;

    public T this[int index]
        => index < head.Count ? head[index] : tail[index - head.Count];

    public IEnumerator<T> GetEnumerator()
    {
        foreach (var item in head)
            yield return item;
        foreach (var item in tail)
            yield return item;
    }

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}

/// <summary>
/// FE-3: the run-local source of shared signature templates for ONE resolution run (created with
/// the run, garbage with it — never static). Flat templates are interned by EXACT content: the
/// ordered sequence of pattern RECORD references, so two derivations of the same lifted signature
/// share one template while two signatures with equal spellings but different declarations (other
/// capture records, other order, other grouping) never do.
///
/// <para><b>Charged where it allocates (B3-5★).</b> Every pattern array the interner builds — a flat
/// template on an intern MISS, an owner head a composition copies — is charged to the admitting
/// operation's ledger (<paramref name="resources"/>) BEFORE it is built, at
/// <see cref="SignatureStorageUnits"/> slots per copied pattern, so storage that grows faster than
/// the source (a chain of distinct-name lifts copies each callee's local head) is refused as
/// <see cref="DiagnosticCode.StaticStructureLimitExceeded"/> instead of exhausting the host. A
/// template READ is never charged: K owners sharing one L-wide template stay O(K + L) (FE-3).
/// <paramref name="resources"/> is null only for a template built outside any resolution (unit
/// tests of the template shape); every resolution passes its operation's ledger.</para>
///
/// <para><b>What stands inside a group.</b> One pattern can be a whole structural group, so a count
/// of patterns says nothing about its width. Two things grow with it and are charged as well: a
/// COPIED group — frozen for the first signature that lists it, filtered of a colliding name, or
/// given a cycle's origins — by <see cref="GroupStorageUnits"/>, and the facts of every template and owner
/// head, which list each capture inside its groups again even where the group itself is shared, by
/// <see cref="NestedCaptureStorageUnits"/>. Reading a group to merge it stores nothing and is charged
/// as work (<see cref="ReadGroup"/>).</para>
/// </summary>
internal sealed class ImplicitSignatureTemplateInterner(
    FrontEndTraversalObservations? observations,
    StaticQueryResourceBudget? resources,
    CancellationToken cancellationToken)
{
    /// <summary>
    /// Ledger slots (64 B each) charged per signature pattern the interner copies. Measured on the
    /// distinct-name lifting chain <c>F(i) = F(i-1) + x(i)</c> at N = 3,200 (2026-11-14 audit): about
    /// 335 B of elaboration memory per LOGICAL lifted item (1.72 GB over N²/2 items), about 5–6
    /// slots. The signature side — the copied head, its template facts (captures, names, first-capture
    /// map) and its <c>CallableParameter</c>s — takes 4; the synthesized argument bundle the rewrite
    /// builds for the same item takes the rest (<see cref="ImplicitArgumentResolver.BundleStorageUnits"/>).
    /// </summary>
    internal const long SignatureStorageUnits = 4;

    /// <summary>
    /// Ledger slots charged per capture inside a structural group of a template or owner head, along every path that
    /// reaches it: its places in the facts' capture and name arrays and its first-capture entry (about 48 B), and the
    /// <c>CallableParameter</c> the signature's flat parameter list holds for it (about 66 B). A capture that is itself
    /// one of the patterns is covered by <see cref="SignatureStorageUnits"/>.
    /// </summary>
    internal const long NestedCaptureStorageUnits = 2;

    /// <summary>
    /// Ledger slots charged for one copied structural group of <paramref name="items"/> items: 4 for its record, its
    /// read-only view, its array's header and its entries here (at most 240 B), and one for every eight items, whose
    /// references fill it. The items themselves are shared, or are copied groups charged on their own.
    /// </summary>
    internal static long GroupStorageUnits(int items) => 4 + (items + 7L) / 8;

    /// <summary>A structural group over immutable storage, and how many captures it lists along every path below it.</summary>
    private readonly record struct FrozenGroup(ParameterPattern Pattern, long Captures);

    // A host can share one group along exponentially many paths: the count stops at a number no ledger has room for.
    private const long MaxCaptures = long.MaxValue / 4;

    private readonly Dictionary<ContentKey, ImplicitSignatureTemplate> _flat = new();
    private readonly Dictionary<ContentKey, ImplicitSignatureTemplate?> _liftedTails = new();
    private readonly Dictionary<ParameterPattern, FrozenGroup> _groups = new(ReferenceEqualityComparer.Instance);
    // The shared flat parts with an owner's real collisions excluded (ComposeExcluding), by the part's REFERENCE and the
    // canonical set of the excluded names: the only owner input the exclusion reads.
    private readonly Dictionary<(ImplicitSignatureTemplate Part, int Excluded), ImplicitSignatureTemplate?> _excluding = new();

    // What a completion round, or sealing, charged for the nested nodes of the signatures the running composition reads (Prepay).
    private long _prepaidStorage;
    private long _prepaidWork;

    // Public host patterns retain caller-owned lists. Freeze nested membership once per
    // resolution before a shared template can cache facts about it; the structural kind is
    // preserved (a list group stays a list group).
    internal ParameterPattern Freeze(ParameterPattern pattern)
        => ParameterPattern.StructuralItems(pattern) is { } items ? FreezeGroup(pattern, items).Pattern : pattern;

    private FrozenGroup FreezeGroup(ParameterPattern group, IReadOnlyList<ParameterPattern> items)
    {
        if (_groups.TryGetValue(group, out var frozen))
            return frozen;
        FrontEndStack.Ensure();
        var copied = NewGroupItems(items.Count);
        for (var index = 0; index < copied.Length; index++)
            copied[index] = items[index];
        frozen = AddGroup(group, copied, filtered: false);
        _groups.Add(group, frozen);
        return frozen;
    }

    /// <summary>The array of a group that is about to be copied, charged with the group before it is allocated.</summary>
    public ParameterPattern[] NewGroupItems(int count)
    {
        Charge(units: 0, nested: GroupStorageUnits(count), work: 0);
        observations?.RecordSignatureGroupCopied(count);
        return new ParameterPattern[count];
    }

    /// <summary>
    /// A merge can hold a list at each changed level at once, even if the group eventually disappears.
    /// Reserve one slot for the list and array header plus one per eight references of capacity. The
    /// final group's own array, if any, coexists with this list and is charged by <see cref="NewGroupItems"/>.
    /// </summary>
    public StaticQueryResourceBudget.Lease? ReserveFilter(int capacity)
    {
        var lease = resources?.Temporary();
        lease?.Add(1 + (capacity + 7L) / 8, cancellationToken);
        return lease;
    }

    /// <summary>
    /// A copy of <paramref name="group"/>, of its kind, over <paramref name="items"/> — an array <see cref="NewGroupItems"/>
    /// gave, which is the copy's own from here on. Its items are frozen in place and the copy is its own frozen form, so a
    /// signature that holds it never copies it again. <paramref name="filtered"/> marks a copy that dropped part of the
    /// group (<see cref="ParameterPattern.WithFilteredStructuralItems"/>).
    /// </summary>
    public ParameterPattern NewGroup(ParameterPattern group, ParameterPattern[] items, bool filtered)
        => AddGroup(group, items, filtered).Pattern;

    private FrozenGroup AddGroup(ParameterPattern group, ParameterPattern[] items, bool filtered)
    {
        var captures = 0L;
        for (var index = 0; index < items.Length; index++)
        {
            var nested = 1L;
            if (ParameterPattern.StructuralItems(items[index]) is { } nestedItems)
                (items[index], nested) = FreezeGroup(items[index], nestedItems);
            captures = Math.Min(MaxCaptures, captures + nested);
        }

        var view = SafeReadOnlyCollection.Over(items);
        var copy = new FrozenGroup(
            filtered ? ParameterPattern.WithFilteredStructuralItems(group, view) : ParameterPattern.WithStructuralItems(group, view),
            captures);
        _groups.Add(copy.Pattern, copy);
        return copy;
    }

    /// <summary>The captures inside the structural groups of <paramref name="patterns"/>, frozen patterns of this interner.</summary>
    private long NestedCaptures(ParameterPattern[] patterns)
    {
        var captures = 0L;
        foreach (var pattern in patterns)
        {
            if (ParameterPattern.StructuralItems(pattern) is { } items)
                captures = Math.Min(MaxCaptures, captures + FreezeGroup(pattern, items).Captures);
        }

        return captures;
    }

    /// <summary>The flat template with exactly <paramref name="patterns"/>' content (interned).</summary>
    public ImplicitSignatureTemplate InternFlat(IReadOnlyList<ParameterPattern> patterns)
    {
        if (patterns is ImplicitSignatureTemplate { IsComposed: false } flat)
            return flat;
        var items = patterns.Select(Freeze).ToArray();
        var key = new ContentKey(items);
        if (!_flat.TryGetValue(key, out var template))
        {
            // A miss retains the array and builds the template's facts over it; a hit retains nothing new.
            ChargePatterns(items.Length, NestedCaptures(items), work: items.Length);
            template = ImplicitSignatureTemplate.Flat(items);
            _flat.Add(key, template);
            observations?.RecordSignatureTemplateBuilt(items.Length);
        }

        return template;
    }

    /// <summary>
    /// <see cref="ImplicitSignatureTemplate.Compose"/>, charged before it allocates: exactly the head
    /// array the composition builds — <paramref name="head"/> plus a composed
    /// <paramref name="tail"/>'s local head, which extending copies — and the captures inside its
    /// groups, which its facts list again; nothing for an empty head, whose signature is the tail itself.
    ///
    /// <para>The copy is charged as STORAGE, with one unit of work for the composition: its per-pattern
    /// work is bounded by that storage charge, and a cyclic completion already charges each round's
    /// composition work node by node (<c>SignatureSelector.ChargeComposition</c>). Charging the copy's
    /// patterns to the operation-scaled work bound as well would count that work twice and refuse a
    /// small recursive ring the envelope admits (<c>RecursiveInferenceLifecycleTests</c>' 64-member
    /// growing ring).</para>
    /// </summary>
    public ImplicitSignatureTemplate Compose(ParameterPattern[] head, ImplicitSignatureTemplate tail)
    {
        if (head.Length != 0)
        {
            long patterns = head.Length;
            var nested = NestedCaptures(head);
            if (tail.IsComposed)
            {
                patterns += tail.Head.Count;
                // An earlier resolution's groups can stand there, so their captures are read from the tail's own facts.
                if (tail.HasStructuralParameterPattern)
                    nested = Math.Min(MaxCaptures, nested + tail.Facts.NestedHeadCaptureCount);
            }

            ChargePatterns(patterns, nested, work: 1);
        }

        return ImplicitSignatureTemplate.Compose(head, tail);
    }

    /// <summary>
    /// FE-3 for an owner whose names MEET the lifted ones: <paramref name="head"/> (the owner's own patterns, frozen) followed
    /// by <paramref name="tail"/> without the names in <paramref name="sharedExcluded"/> and
    /// <paramref name="localExcluded"/>, the collisions in its shared part and its local head respectively:
    /// tail names the owner already binds — its own captures, whose order stays its own, and the enclosing parameter
    /// bindings its forwarding reuses (Q-04). The result is the order the owner's own merge gives (its patterns, then each
    /// lifted capture no earlier binding binds): the tail already holds the first occurrence of every lifted name, so
    /// removing the names the owner binds leaves exactly the captures that merge keeps, in the same structural shapes
    /// (<paramref name="exclude"/> is the merge's own filter; it copies the groups that lose a name here).
    ///
    /// <para><b>Only the collisions are per owner.</b> The tail's shared flat part (the tail itself when flat) loses its
    /// excluded captures ONCE per (part, excluded names) and is interned, so every owner with the same collisions over one
    /// L-wide tail shares one part, and K such owners cost O(K + L) like owners whose names miss the tail. A composed tail's
    /// local head is filtered into the owner's head, which every extension copies anyway (<see cref="Compose"/>). The key holds
    /// the collisions and the part, never the owner, so different collisions keep different parts and each owner's head keeps
    /// its own capture records.</para>
    ///
    /// <para>Null when nothing is left to lift. <paramref name="perOwner"/> is true when the whole shared part was excluded,
    /// so the result is a flat list of the owner's own patterns and the composed tail's remaining local head.</para>
    /// </summary>
    public ImplicitSignatureTemplate? ComposeExcluding(
        ParameterPattern[] head,
        ImplicitSignatureTemplate tail,
        CanonicalNameSet sharedExcluded,
        CanonicalNameSet localExcluded,
        Func<IReadOnlyList<ParameterPattern>, IEnumerable<string>, ImplicitSignatureTemplateInterner, IReadOnlyList<ParameterPattern>> exclude,
        out bool perOwner)
    {
        var shared = tail.Tail ?? tail;
        IReadOnlyList<ParameterPattern> local = !tail.IsComposed ? []
            : localExcluded.Count == 0 ? tail.Head
            : exclude(tail.Head, localExcluded.Names, this);
        var remaining = sharedExcluded.Count == 0 ? shared : ExcludedPart(shared, sharedExcluded, exclude);
        perOwner = remaining is null;
        if (remaining is null)
            return local.Count == 0 ? null : InternFlat([.. head, .. local]);
        return Compose(local.Count == 0 ? head : [.. head, .. local.Select(Freeze)], remaining);
    }

    /// <summary>The flat <paramref name="part"/> without the captures <paramref name="names"/> names, interned per (part, names); null when none is left.</summary>
    private ImplicitSignatureTemplate? ExcludedPart(
        ImplicitSignatureTemplate part,
        CanonicalNameSet names,
        Func<IReadOnlyList<ParameterPattern>, IEnumerable<string>, ImplicitSignatureTemplateInterner, IReadOnlyList<ParameterPattern>> exclude)
    {
        var key = (part, names.Id);
        if (!_excluding.TryGetValue(key, out var remaining))
        {
            var kept = exclude(part, names.Names, this);
            remaining = kept.Count == 0 ? null : InternFlat(kept);
            _excluding.Add(key, remaining);
            observations?.RecordSignatureCollisionPartBuilt(names.Count);
        }

        return remaining;
    }

    private void ChargePatterns(long patterns, long nestedCaptures, long work)
    {
        Charge(SignatureStorageUnits * patterns, NestedCaptureStorageUnits * nestedCaptures, work);
        if (nestedCaptures != 0)
            observations?.RecordSignatureNestedCapturesIndexed(nestedCaptures);
    }

    /// <summary>
    /// Charges one allocation: <paramref name="units"/> for its patterns, and <paramref name="nested"/> for what stands
    /// inside their groups, less what the completion round or the sealing that composes already charged for that (<see cref="Prepay"/>).
    /// </summary>
    private void Charge(long units, long nested, long work)
    {
        if (resources is null)
            return;
        var prepaid = Math.Min(_prepaidStorage, nested);
        units += nested - prepaid;
        resources.Metadata(units, work, cancellationToken);
        _prepaidStorage -= prepaid;
        observations?.RecordLiftingStorageCharged(units, prepaid);
    }

    /// <summary>
    /// Charges the read of a structural group's <paramref name="items"/> items by a merge, one step each, before they are
    /// read. A merge can read every group of every callee and store nothing (its result is a template that exists), so no
    /// storage charge bounds it.
    /// </summary>
    public void ReadGroup(int items)
    {
        var prepaid = 0L;
        if (resources is not null)
        {
            prepaid = Math.Min(_prepaidWork, items);
            resources.Work(items - prepaid, cancellationToken);
            _prepaidWork -= prepaid;
        }

        observations?.RecordLiftedGroupItemsRead(items, prepaid);
    }

    /// <summary>
    /// Credits one composition with what its completion round, or sealing, has charged for it: one slot and one step for
    /// every node of the callees it reads, <paramref name="nestedNodes"/> of them inside structural groups. What the
    /// composition copies, lists and reads inside groups draws on that charge first, so a nested node is never paid for
    /// twice, and only what exceeds it is charged again. Whoever gave the credit ends it with 0 once the composition is
    /// made, so it covers nothing that is built later.
    /// </summary>
    public void Prepay(long nestedNodes) => _prepaidStorage = _prepaidWork = nestedNodes;

    /// <summary>
    /// The lifted tail of an ordered dependency list, memoized by the dependencies' pattern-list
    /// REFERENCES (the caller's per-owner inputs are applied afterwards): <paramref name="merge"/>
    /// runs once per distinct dependency sequence, however many owners lift it.
    /// </summary>
    public ImplicitSignatureTemplate? LiftedTail(
        IReadOnlyList<IReadOnlyList<ParameterPattern>> dependencies,
        Func<IReadOnlyList<IReadOnlyList<ParameterPattern>>, ImplicitSignatureTemplateInterner, IReadOnlyList<ParameterPattern>> merge)
    {
        // A template with unique captures and no empty groups is already the exact
        // first-occurrence merge. Host-built empty groups are removed by that merge.
        // Keep its composed head/tail when another owner forwards that signature.
        if (dependencies.Count == 1 && dependencies[0] is ImplicitSignatureTemplate template
            && template.Facts.CaptureCount == template.Facts.NameSet.Count
            && !template.Facts.HasEmptyGroup)
            return template;
        var key = new ContentKey([.. dependencies]);
        if (!_liftedTails.TryGetValue(key, out var tail))
        {
            var merged = merge(dependencies, this);
            tail = merged.Count == 0 ? null : InternFlat(merged);
            _liftedTails.Add(key, tail);
        }

        return tail;
    }

    /// <summary>Exact content key: an ordered sequence of references, compared by reference.</summary>
    private readonly struct ContentKey : IEquatable<ContentKey>
    {
        private readonly object[] _items;
        private readonly int _hash;

        public ContentKey(object[] items)
        {
            _items = items;
            var hash = new HashCode();
            foreach (var item in items)
                hash.Add(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(item));
            _hash = hash.ToHashCode();
        }

        public bool Equals(ContentKey other)
        {
            if (_hash != other._hash || _items.Length != other._items.Length)
                return false;
            for (var i = 0; i < _items.Length; i++)
            {
                if (!ReferenceEquals(_items[i], other._items[i]))
                    return false;
            }

            return true;
        }

        public override bool Equals(object? obj) => obj is ContentKey other && Equals(other);

        public override int GetHashCode() => _hash;
    }
}
