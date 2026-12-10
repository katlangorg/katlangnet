using System.Buffers;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace KatLang;

/// <summary>
/// The work of the duplicate name check (<see cref="DuplicateNameScan"/>) between two readings of a run's
/// cancellation token. A scan announces each block of names before it reads them, and the token is read before a
/// block that would bring the reads since its last reading above
/// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/>. One countdown serves every list one admission
/// pass asks, so the bound holds across many short lists as it holds inside one long list.
/// <para>The admission walk counts its edges on the SAME countdown (<see cref="AfterEdge"/>), so the bound covers
/// the walk and the check together: at most <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/>
/// property reads, edges and names, between two readings. The names never move the walk's OBSERVED checkpoints: one
/// is due after every <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> edges, whatever names were
/// read between them, and a reading the names bring forward is a plain one.</para>
/// <para>A cancellation is the run's ordinary one: <see cref="OperationCanceledException"/> carrying the token. The
/// default value observes a token that is never cancelled. Host-only policy: Lean has no cancellation.</para>
/// </summary>
internal struct DuplicateScanWork(CancellationToken cancellationToken)
{
    /// <summary>The most names a scan reads after one <see cref="BeforeReading"/>.</summary>
    internal const int ReadBlock = 256;

    // The reads left before the token is read again. It can be negative between a block of names and the next edge.
    private int _remaining = AstStructuralPreflight.CancellationCheckpointEdges;

    // The names taken from _remaining since the walk's edges were last counted alone: _remaining + _names is the
    // number of edges left before the walk's next observed checkpoint.
    private int _names;

    /// <summary>Announces that the scan reads <paramref name="names"/> more names, at most <see cref="ReadBlock"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void BeforeReading(int names)
    {
        _names += names;
        if ((_remaining -= names) < 0)
            ReadTokenBeforeNames(names);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReadTokenBeforeNames(int names)
    {
        cancellationToken.ThrowIfCancellationRequested();
        // Only the announced block has been taken since this reading.
        var edges = _remaining + _names;
        _names = names;
        _remaining = edges - names;
    }

    /// <summary>
    /// Counts one edge of the walk. <c>true</c> when the walk's observed checkpoint is due — the caller observes
    /// the token there; <c>false</c> otherwise, after a plain reading of the token when the names read since the
    /// last reading brought one forward.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool AfterEdge() => --_remaining <= 0 && ReadTokenAfterEdge();

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ReadTokenAfterEdge()
    {
        if (_names != 0)
        {
            // Give the names back: what is left is the edges before the observed checkpoint.
            _remaining += _names;
            _names = 0;
            if (_remaining > 0)
            {
                cancellationToken.ThrowIfCancellationRequested();
                return false;
            }
        }

        _remaining = AstStructuralPreflight.CancellationCheckpointEdges;
        return true;
    }
}

/// <summary>
/// THE decision whether one declaration list repeats a name: the first property, in declaration order, whose name an
/// EARLIER property of the list already has (ordinal comparison), or <c>null</c> when every name is unique. Lean:
/// <c>Algorithm.findDuplicatePropName</c>, whose answer is this property's name. Every asker goes through it: the
/// accessor <see cref="AlgorithmAccessors.FirstDuplicateProperty"/> and a run's per-list verdict
/// (<see cref="Evaluation.PropertyBindingIndexCache.FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/>), which THE DUPLICATE NAME RULE
/// (<see cref="DuplicatePropertyNames"/>) asks of every level of a submitted program.
/// <para>A host-built list can hold a property whose name is null (no front end builds one). The check compares that
/// name like any other: a second nameless property is a duplicate of the first, and the verdict is that property — its
/// null name is no answer of its own, since null also means "no duplicate". The empty name is an ordinary name,
/// distinct from null.</para>
/// <para><b>Work.</b> Linear in the names, without a heap allocation for a list that repeats none, and without one
/// for any list of at most <see cref="PairwiseFallbackNames"/> names:
/// <list type="bullet">
/// <item>at most <see cref="PairwiseNames"/> names are read once each and compared pairwise, which is cheaper than
/// any table for so few;</item>
/// <item>a longer list is decided over a table of name KEYS (<see cref="NameKey"/>) with at least two slots per name.
/// A name is placed at the first free slot from its key's home, and each occupied slot met on the way holds an earlier
/// name's key. Equal names have equal keys and walk the same slots, so a list in which no name meets its own key
/// repeats no name. The table lives on the stack up to <see cref="StackTableNames"/> names and is borrowed from the
/// shared array pool above.</item>
/// </list>
/// A name that meets its own key — a repeated name, or two names of one key — proves nothing by itself, and neither
/// does a list whose keys crowd the table (<see cref="ProbeAllowance"/>): the list is then decided in declaration
/// order, pairwise from the stack up to <see cref="PairwiseFallbackNames"/> names and by the ordered set scan
/// (<see cref="FirstDuplicateBySet"/>), which builds one name set, above. The verdict therefore never depends on the
/// key function, only the work does, and that work stays linear for every input.</para>
/// <para><b>Cancellation.</b> Each scan announces its reads to the asker's <see cref="DuplicateScanWork"/> in blocks of
/// at most <see cref="DuplicateScanWork.ReadBlock"/> names.</para>
/// </summary>
internal static class DuplicateNameScan
{
    /// <summary>
    /// The longest list whose names are compared pairwise: six comparisons at most. From five names on the key
    /// table is the cheaper scan, whatever the names look like.
    /// </summary>
    internal const int PairwiseNames = 4;

    /// <summary>
    /// The longest list decided in order WITHOUT a name set when its key table proved nothing: its names are
    /// compared pairwise from the stack, 120 comparisons at most, so a list this short never allocates, whether
    /// or not it repeats a name.
    /// </summary>
    internal const int PairwiseFallbackNames = 16;

    /// <summary>The longest list whose key table is taken from the stack (two four-byte slots a name).</summary>
    internal const int StackTableNames = 256;

    /// <summary>The longest list decided over a key table; a longer one builds the name set at once.</summary>
    internal const int MaxKeyTableNames = 1 << 24;

    /// <inheritdoc cref="DuplicateNameScan"/>
    internal static Property? FirstDuplicate(IReadOnlyList<Property> properties, ref DuplicateScanWork work)
        => FirstDuplicate<NameKey>(properties, ref work);

    /// <summary>
    /// <see cref="FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/> over the key function
    /// <typeparamref name="TKey"/>. The verdict is the same for every key function; tests pass degenerate ones to
    /// reach the set scan.
    /// </summary>
    internal static Property? FirstDuplicate<TKey>(IReadOnlyList<Property> properties, ref DuplicateScanWork work)
        where TKey : struct, INameKey
    {
        var count = properties.Count;
        if (count <= 1)
            return null;

        // The lists the front end and most hosts build are read without interface dispatch.
        return properties switch
        {
            Property[] array => FirstDuplicate<ArrayItems, TKey>(new(array), properties, count, ref work),
            List<Property> list => FirstDuplicate<ListItems, TKey>(new(list), properties, count, ref work),
            _ => FirstDuplicate<ViewItems, TKey>(new(properties), properties, count, ref work),
        };
    }

    private static Property? FirstDuplicate<TItems, TKey>(
        TItems items, IReadOnlyList<Property> properties, int count, ref DuplicateScanWork work)
        where TItems : struct, IPropertyItems
        where TKey : struct, INameKey
    {
        if (count <= PairwiseNames)
            return FirstDuplicateOfFew(items, count, ref work);
        if (count > MaxKeyTableNames)
            return FirstDuplicateBySet(properties, count, ref work);

        // At least two slots a name: a power of two, so a key's home is its low bits.
        var slots = (int)BitOperations.RoundUpToPowerOf2((uint)count * 2);
        if (count <= StackTableNames)
        {
            Span<uint> onStack = stackalloc uint[slots];
            onStack.Clear();
            if (HasNoRepeatedKey<TItems, TKey>(items, count, onStack, ref work))
                return null;
            return count <= PairwiseFallbackNames
                ? FirstDuplicateOfShort(items, count, ref work)
                : FirstDuplicateBySet(properties, count, ref work);
        }

        var rented = ArrayPool<uint>.Shared.Rent(slots);
        bool distinct;
        try
        {
            var table = rented.AsSpan(0, slots);
            table.Clear();
            distinct = HasNoRepeatedKey<TItems, TKey>(items, count, table, ref work);
        }
        finally
        {
            ArrayPool<uint>.Shared.Return(rented);
        }
        return distinct ? null : FirstDuplicateBySet(properties, count, ref work);
    }

    [InlineArray(PairwiseNames)]
    private struct FewNames
    {
        private string? _first;
    }

    [InlineArray(PairwiseFallbackNames)]
    private struct ShortNames
    {
        private string? _first;
    }

    private static Property? FirstDuplicateOfFew<TItems>(TItems items, int count, ref DuplicateScanWork work)
        where TItems : struct, IPropertyItems
    {
        var names = new FewNames();
        return FirstDuplicatePairwise(items, count, names, ref work);
    }

    // Out of line: only a short list whose key table proved nothing pays for this frame.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Property? FirstDuplicateOfShort<TItems>(TItems items, int count, ref DuplicateScanWork work)
        where TItems : struct, IPropertyItems
    {
        var names = new ShortNames();
        return FirstDuplicatePairwise(items, count, names, ref work);
    }

    // The ordered scan of a short list. Each property is read once; the names already read are compared from
    // the caller's stack.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Property? FirstDuplicatePairwise<TItems>(
        TItems items, int count, Span<string?> names, ref DuplicateScanWork work)
        where TItems : struct, IPropertyItems
    {
        work.BeforeReading(count);
        for (var index = 0; index < count; index++)
        {
            var property = items[index];
            var name = property.Name;
            for (var earlier = 0; earlier < index; earlier++)
            {
                if (string.Equals(names[earlier], name))
                    return property;
            }
            names[index] = name;
        }

        return null;
    }

    /// <summary>
    /// The occupied slots a scan of <paramref name="count"/> names may step over before its list counts as
    /// crowding the table. Keys that spread over a table of two slots a name step over about one slot for every
    /// two names; eight for every name is reached only by keys that share their homes.
    /// </summary>
    internal static int ProbeAllowance(int count) => 8 * count;

    /// <summary>
    /// Whether no name of the list met its own key in <paramref name="table"/> (zeroed, a power of two of at least
    /// two slots a name): <c>true</c> PROVES the list repeats no name. <c>false</c> proves nothing: a name met its
    /// own key, a second nameless property was read, or the keys crowded the table.
    /// </summary>
    private static bool HasNoRepeatedKey<TItems, TKey>(TItems items, int count, Span<uint> table, ref DuplicateScanWork work)
        where TItems : struct, IPropertyItems
        where TKey : struct, INameKey
    {
        var mask = table.Length - 1;
        var allowance = ProbeAllowance(count);
        var seenNameless = false;
        var index = 0;
        while (index < count)
        {
            var block = Math.Min(count - index, DuplicateScanWork.ReadBlock);
            work.BeforeReading(block);
            for (var end = index + block; index < end; index++)
            {
                var name = items[index].Name;
                if (name is null)
                {
                    // A host-built nameless property: the first is remembered apart, a second is a repeat.
                    if (seenNameless)
                        return false;
                    seenNameless = true;
                    continue;
                }

                var key = TKey.Of(name);
                // A slot holds the key's high half, never zero: zero marks a free slot.
                var held = (uint)(key >> 32) | 1u;
                var slot = (int)key & mask;
                while (true)
                {
                    var occupant = table[slot];
                    if (occupant == 0)
                    {
                        table[slot] = held;
                        break;
                    }

                    if (occupant == held || --allowance < 0)
                        return false;
                    slot = (slot + 1) & mask;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// The ordered set scan: the verdict by one name set, built in declaration order. It decides every list of more
    /// than <see cref="PairwiseFallbackNames"/> names that the key table could not prove free of repeats, so it is
    /// reached by a list that repeats a name — a refused program — and otherwise only by two names of one key.
    /// </summary>
    private static Property? FirstDuplicateBySet(IReadOnlyList<Property> properties, int count, ref DuplicateScanWork work)
    {
        // A set admits one null element, so a second nameless property is found like any repeated name.
        var seen = new HashSet<string>(count, StringComparer.Ordinal);
        var index = 0;
        while (index < count)
        {
            var block = Math.Min(count - index, DuplicateScanWork.ReadBlock);
            work.BeforeReading(block);
            for (var end = index + block; index < end; index++)
            {
                var property = properties[index];
                if (!seen.Add(property.Name))
                    return property;
            }
        }

        return null;
    }

    /// <summary>A function of a name's characters: equal names have equal keys, which is all the scan relies on.</summary>
    internal interface INameKey
    {
        static abstract ulong Of(string name);
    }

    /// <summary>
    /// The key of a name: its length and its characters, four at a time, mixed into 64 bits. The low bits choose
    /// the home slot and the high half is what the slot holds, so two different names meet as one key about once
    /// in four thousand million slots stepped over, and two different names of at most three characters never do.
    /// Deterministic: a list is decided by the same route on every run. No verdict depends on it
    /// (<see cref="DuplicateNameScan"/>).
    /// </summary>
    internal readonly struct NameKey : INameKey
    {
        public static ulong Of(string name)
        {
            var characters = name.AsSpan();
            // The length sits above the three characters a short name leaves for the last step, and that step is
            // one-to-one: names of at most three characters keep different keys.
            var key = 0x243F6A8885A308D3UL ^ ((ulong)(uint)characters.Length << 48);
            var words = MemoryMarshal.Cast<char, ulong>(characters);
            foreach (var word in words)
            {
                key = (key ^ word) * 0x9E3779B97F4A7C15UL;
                key ^= key >> 32;
            }

            ulong rest = 0;
            for (var index = words.Length * 4; index < characters.Length; index++)
                rest = (rest << 16) | characters[index];
            key = (key ^ rest) * 0xD6E8FEB86659FD93UL;
            return key ^ (key >> 32);
        }
    }

    private interface IPropertyItems
    {
        Property this[int index] { get; }
    }

    private readonly struct ArrayItems(Property[] items) : IPropertyItems
    {
        public Property this[int index] => items[index];
    }

    private readonly struct ListItems(List<Property> items) : IPropertyItems
    {
        public Property this[int index] => items[index];
    }

    private readonly struct ViewItems(IReadOnlyList<Property> items) : IPropertyItems
    {
        public Property this[int index] => items[index];
    }
}
