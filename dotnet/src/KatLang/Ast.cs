using System.Numerics;
using System.Text;

namespace KatLang;

// ── Operators (Lean: BinaryOp, ComparisonOp, UnaryOp) ───────────────────────

/// <summary>
/// Binary operators. Arithmetic (<c>Add</c>…<c>Pow</c>) takes numeric scalar operands
/// and yields a number. <c>And</c>/<c>Or</c>/<c>Xor</c> take Boolean operands only and
/// yield a Boolean — there is no numeric truthiness. The six comparison operators are
/// NOT binary operators: they form the one chainable comparison tier
/// (<see cref="ComparisonOp"/>, <see cref="Expr.Comparison"/>).
/// </summary>
public enum BinaryOp { Add, Sub, Mul, Div, IDiv, Mod, Pow, And, Or, Xor }

/// <summary>
/// The six comparison operators of the ONE comparison precedence tier. The ordering
/// comparisons (<c>Lt</c>…<c>Ge</c>) take numeric scalar operands; <c>Eq</c>/<c>Ne</c>
/// are total structural equality over every value kind. Every comparison yields a
/// <see cref="Result.Bool"/>. Unparenthesized comparisons at one syntactic level form
/// one <see cref="Expr.Comparison"/> chain. Lean: <c>ComparisonOp</c>.
/// </summary>
public enum ComparisonOp { Lt, Gt, Le, Ge, Eq, Ne }

/// <summary><c>Minus</c> negates a number; <c>Not</c> negates a Boolean value.</summary>
public enum UnaryOp { Minus, Not }

/// <summary>
/// One link of a comparison chain: the operator that compares the PREVIOUS operand of
/// the chain with <paramref name="Operand"/>. Lean: <c>ComparisonLink</c>.
/// </summary>
public sealed record ComparisonLink(ComparisonOp Op, Expr Operand);

// ── Built-in identifiers (Lean: Builtin) ────────────────────────────────────

/// <summary>
/// <c>if</c> uses the fixed 3-argument form <c>if(cond, then, else)</c>.
/// Collection builtins are ordinary fixed-arity callables: exactly one fixed
/// <c>collection</c> argument followed by fixed control arguments such as
/// <c>predicate</c>, <c>mapper</c>, or <c>count</c>, bound after argument
/// evaluation and explicit spread with nothing opened before binding. The
/// post-binding builtin collection view then opens exactly one outer boundary
/// of the bound sequence or exact-list value (any other value is a
/// one-element collection); nested grouped values stay intact. Dot-call
/// receivers fill the <c>collection</c> argument.
/// <c>range(start, stop)</c> materializes the inclusive integer span as one
/// list value.
/// <c>atoms(value)</c> recursively collects numeric atoms depth-first, left to
/// right, through both sequence and exact-list boundaries (strings and other
/// non-numeric leaves contribute no atoms) and materializes them as one
/// list value; it does not use the post-binding collection view, and Boolean
/// values are not atoms either.
/// <c>filter(collection, predicate)</c> keeps the original top-level sequence
/// items whose predicate returns the Boolean value <c>true</c> (a number,
/// string, sequence, or list predicate result is a value-kind error); each
/// callback item is a SELECTED value that crosses the same ordinary value
/// boundary as <c>S[i]</c> (one value, never opened), and the kept items are
/// materialized as one exact list value.
/// <c>map(collection, mapper)</c> maps top-level sequence items left to right;
/// each callback item is a selected value under the same value-boundary rule
/// as <c>S[i]</c>, and each mapped element is the ordinary call result of
/// <c>mapper(element)</c> — ONE value whatever rows produced it, <c>()</c> and
/// <c>[]</c> included (HO-03) — preserved whole as an exact element of one
/// list result.
/// <c>count(collection)</c> counts the top-level sequence items exposed by direct
/// sequence consumption; sequence-value top-level elements still count as one element.
/// <c>contains(collection, item)</c> returns <c>true</c> when any top-level sequence
/// item equals <c>item</c> under ordinary KatLang value equality, otherwise
/// <c>false</c>; sequence values compare as sequence values and are not searched
/// recursively.
/// <c>order(collection)</c> sorts top-level numeric sequence items in ascending
/// order into one exact list value; duplicates are preserved, sequence/list
/// values are not flattened, strings are invalid, and empty input yields <c>[]</c>.
/// <c>orderDesc(collection)</c> sorts top-level numeric sequence items in
/// descending order into one exact list value; duplicates are preserved,
/// sequence/list values are not flattened, strings are invalid, and empty
/// input yields <c>[]</c>.
/// <c>first(collection)</c> returns the first preserved top-level sequence item
/// unchanged; atoms, strings, and sequence values each count as one element,
/// and sequence values stay intact.
/// <c>last(collection)</c> returns the last preserved top-level sequence item
/// unchanged; atoms, strings, and sequence values each count as one element,
/// and sequence values stay intact.
/// <c>distinct(collection)</c> removes later duplicate top-level sequence items
/// while preserving the original order of first occurrence and returns one
/// exact list value; nested values stay intact and duplicate detection follows
/// ordinary KatLang value semantics.
/// <c>take(collection, count)</c> returns the first <c>count</c> extracted
/// top-level sequence items unchanged as one exact list value; non-positive
/// counts return <c>[]</c>, oversized counts return a list of all items, and
/// nested values stay intact.
/// <c>skip(collection, count)</c> returns the extracted top-level sequence items
/// after the first <c>count</c> as one exact list value; non-positive counts
/// keep all items, oversized counts return <c>[]</c>, and nested values stay
/// intact.
/// <c>min(collection)</c> compares top-level numeric sequence items left to
/// right; the sequence must be non-empty, each item must be exactly one
/// atomic numeric value, and sequence values are not flattened.
/// <c>max(collection)</c> compares top-level numeric sequence items left to
/// right; the sequence must be non-empty, each item must be exactly one
/// atomic numeric value, and sequence values are not flattened.
/// <c>sum(collection)</c> adds preserved top-level numeric sequence items left to
/// right; each item must be exactly one atomic numeric value, and sequence
/// values are not flattened.
/// <c>avg(collection)</c> averages top-level numeric sequence items left to
/// right and returns the decimal arithmetic mean (total / count); each item
/// must be exactly one atomic numeric value, and sequence values are not
/// flattened. (Lean's Int-only core approximates the mean with truncation
/// toward zero.)
/// <c>reduce(collection, reducer, initial)</c> folds top-level sequence items left
/// to right; the current callback item is a selected value under the same
/// value-boundary rule as <c>S[i]</c>, <c>reducer(element, accumulator)</c> must return exactly
/// one next accumulator value, and sequence-value accumulators are preserved whole.
/// <c>tick()</c> is the zero-argument diagnostic counter: every actual execution
/// increments the run's own counter (zero when the run starts) and returns the new
/// value — 1, 2, 3, … — as one number; a bare <c>tick</c> is its callable reference,
/// and demanding it as a value requires the explicit invocation <c>tick()</c>.
/// </summary>
public enum BuiltinId { @if, @while, @repeat, @atoms, @range, @filter, @map, @order, @orderDesc, @count, @contains, @first, @last, @distinct, @take, @skip, @min, @max, @sum, @avg, @reduce, @tick }

// ── Source span: SourceSpan.cs (SourcePosition, SourceSpan) ──────────────────

// ── OutputBundle (Lean: OutputBundle) ───────────────────────────────────────

/// <summary>
/// An ordered sequence of original written <see cref="Expr"/> slots with no
/// lexical ownership of its own: no parent scope, no parameters, no
/// properties, no <c>open</c>, and no declaration namespace. It is intensional
/// syntax — how the slots contribute values or items is determined entirely by
/// the RECEIVER that consumes the bundle:
/// <list type="bullet">
///   <item>Algorithm output evaluation preserves per-row emitted-count
///     semantics (<see cref="Algorithm.User.Output"/>).</item>
///   <item><see cref="Expr.Capture"/> performs canonical sequence capture
///     (singleton/empty normalization) over the bundle.</item>
///   <item><see cref="Expr.ListLiteral"/> collects the slots as one exact
///     immutable list value.</item>
///   <item><see cref="Expr.Index"/> forms the slots into a selector supply exactly as a
///     call forms its arguments, and selects one receiver position per supplied item.</item>
/// </list>
/// It deliberately does NOT encode a fixed runtime consumption policy and is
/// NOT a list of evaluated results.
/// <para>OWNERSHIP: a bundle snapshots its ordered expression membership at
/// construction (the contained <see cref="Expr"/> records are shared, not
/// deep-cloned) and never exposes mutable backing storage, so
/// <c>Count</c>, indexing, and enumeration order are stable for the bundle's
/// lifetime — mirroring Lean's persistent <c>List Expr</c>. Bundle equality
/// is reference identity, like every other AST collection.</para>
/// Lean: <c>OutputBundle := List Expr</c>.
/// </summary>
[System.Runtime.CompilerServices.CollectionBuilder(typeof(OutputBundle), nameof(Create))]
public sealed class OutputBundle : IReadOnlyList<Expr>
{
    /// <summary>The shared empty bundle (membership-stable like every bundle).</summary>
    public static OutputBundle Empty { get; } = new([], ownedStorage: true);

    // Exclusively bundle-owned storage: no caller-supplied collection is ever
    // aliased, and no public member hands this array out, so the bundle's
    // ordered membership cannot change after construction.
    private readonly Expr[] _items;
    private readonly OutputBundle? _tail;

    // Library-created synthesized bundles may keep a small head over one shared flat
    // tail. Public construction still snapshots arbitrary caller-owned membership.
    internal IReadOnlyList<Expr> Head => _items;
    internal OutputBundle? Tail => _tail;
    internal static OutputBundle Prepend(IReadOnlyList<Expr> head, OutputBundle tail)
        => head.Count == 0 ? tail : tail._tail is { } shared
            ? new([.. head, .. tail._items], shared)
            : new([.. head], tail);

    private OutputBundle(Expr[] head, OutputBundle tail)
    {
        _items = head;
        _tail = tail;
    }

    /// <summary>
    /// Snapshots the ordered slot membership of <paramref name="items"/> at
    /// construction. Mutating the source collection afterwards never changes
    /// this bundle; the <see cref="Expr"/> instances themselves are shared,
    /// not deep-cloned (nested AST collections may be caller-owned). An existing
    /// <see cref="OutputBundle"/> input shares its already-stable storage
    /// without copying. Membership is materialized eagerly, so a virtual
    /// collection is fully enumerated here, once.
    /// </summary>
    public OutputBundle(IReadOnlyList<Expr> items)
    {
        ArgumentNullException.ThrowIfNull(items);
        _items = items is OutputBundle bundle ? bundle._items : ValidateItems([.. items]);
        _tail = (items as OutputBundle)?._tail;
    }

    private static Expr[] ValidateItems(Expr[] items)
    {
        if (Array.Exists(items, static item => item is null))
            throw new ArgumentException("An output bundle cannot contain a null slot.", nameof(items));
        return items;
    }

    private OutputBundle(Expr[] items, bool ownedStorage)
    {
        System.Diagnostics.Debug.Assert(ownedStorage);
        _items = items;
    }

    /// <summary>Collection-expression builder (<c>[a, b]</c> literals); copies the span.</summary>
    public static OutputBundle Create(ReadOnlySpan<Expr> items)
        => items.Length == 0 ? Empty : new(ValidateItems(items.ToArray()), ownedStorage: true);

    /// <summary>
    /// Returns <paramref name="items"/> itself when it already is a bundle
    /// (its membership is already stable — no copy); otherwise snapshots it
    /// like the constructor.
    /// </summary>
    public static OutputBundle From(IReadOnlyList<Expr> items)
    {
        ArgumentNullException.ThrowIfNull(items);
        return items as OutputBundle ?? (items.Count == 0 ? Empty : new(items));
    }

    /// <summary>
    /// TRUSTED zero-copy construction over a freshly built array whose
    /// exclusive ownership transfers to the bundle: the caller must hold no
    /// other reference and must never mutate the array afterwards. Mirrors
    /// <see cref="Result.ListValue.TakeOwnership"/>; used only by runtime
    /// reification paths that build a private array per call.
    /// </summary>
    internal static OutputBundle TakeOwnership(Expr[] items)
        => items.Length == 0 ? Empty : new(items, ownedStorage: true);

    public static implicit operator OutputBundle(List<Expr> items) => From(items);

    public static implicit operator OutputBundle(Expr[] items)
        => From(items);

    public int Count => _items.Length + (_tail?.Count ?? 0);

    public Expr this[int index] => index < _items.Length ? _items[index] : _tail is { } tail ? tail[index - _items.Length] : _items[index];

    public IEnumerator<Expr> GetEnumerator()
    {
        foreach (var item in _items) yield return item;
        if (_tail is { } tail)
            foreach (var item in tail._items) yield return item;
    }

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}

/// <summary>
/// Algorithm parameter metadata.
/// Source spans are populated for explicit clause binders that elaborate to an
/// ordinary <see cref="Algorithm.User"/>. Implicit parameters inferred later by
/// the front end's parameter-detection pass have no source declaration span; a capture
/// LIFTED from a callee by implicit-argument resolution is the callee's declaration and
/// keeps its span, so a span never decides whether an owner's list was written
/// (<see cref="Algorithm.User.HasExplicitParameterList"/> does).
/// </summary>
public enum ParameterKind
{
    Normal,
    Collecting,

    /// <summary>
    /// The META modifier <c>meta name</c> (CallReference S1, October 2026): the capture binds a
    /// run-scoped call reference (<see cref="Result.CallReference"/>) to the SUPPLIED CALL's
    /// invocation plan instead of the call's cell, without evaluating it. A fixed, one-slot capture
    /// valid only as a unique top-level capture of an explicitly written ordinary parameter list
    /// (<see cref="ParameterPattern.FindMetaViolation"/>). Lean: <c>ParameterKind.metaRef</c>.
    /// </summary>
    Meta,
}

/// <summary>
/// The rule a parameter-pattern list breaks as a callable signature
/// (<see cref="ParameterPattern.FindSignatureViolation"/>), in rule order.
/// Lean: <c>ParameterPattern.SignatureViolation</c>.
/// </summary>
internal enum ParameterSignatureViolation
{
    /// <summary>A one-item SEQUENCE pattern at some depth (the singleton rule).</summary>
    SingletonSequencePattern,

    /// <summary>More than one collecting capture at one pattern level.</summary>
    MultipleCollectingAtOneLevel,

    /// <summary>A repeated capture name one of whose occurrences is a collecting binding.</summary>
    RepeatedNameIncludesCollecting,
}

public sealed record ParameterDeclaration(string Name, SourceSpan? Span = null, ParameterKind Kind = ParameterKind.Normal)
{
    private readonly RuntimeStateSlot<ImplicitParameterProvenance?> _inferredProvenance;
    private readonly RuntimeStateSlot<ParameterDeclaration?> _originalDeclaration;
    private readonly RuntimeStateSlot<bool> _isRecoveryPlaceholder;

    // A parser-inserted hole, independent of source positions: imported real
    // parameters are locationless too. Presentation only, never binding semantics.
    internal bool IsRecoveryPlaceholder
    {
        get => _isRecoveryPlaceholder.Value;
        init => _isRecoveryPlaceholder = new(value);
    }

    /// <summary>Exact span of the source prefix <c>*</c> collect marker, when source-backed.</summary>
    public SourceSpan? CollectMarkerSpan { get; init; }

    /// <summary>
    /// Diagnostic-only provenance for an implicit parameter that the front
    /// end's parameter-detection pass inferred from an unresolved identifier;
    /// <c>null</c> for every explicitly declared or host-built parameter.
    /// Carries the unresolved name's first semantic source occurrence and an
    /// optional conservative near-miss suggestion. It never participates in
    /// name resolution, binding, arity, or evaluation — it only enriches
    /// eventual arity/unresolved-parameter diagnostics — and has no Lean
    /// counterpart (wording/provenance metadata, like
    /// <see cref="EvalError.ArityMismatch.Signature"/>).
    /// Carried in an equality-transparent slot: every <c>with</c> copy and the
    /// pattern/declaration conversions (<see cref="ToPattern"/>,
    /// <see cref="ParameterPattern.Captures"/>) reference the SAME note object
    /// (the sharing that <see cref="ImplicitParameterProvenance"/> defines),
    /// and record equality, hashing, and printing ignore it.
    /// </summary>
    internal ImplicitParameterProvenance? InferredProvenance
    {
        get => _inferredProvenance.Value;
        init => _inferredProvenance = new(value);
    }

    /// <summary>
    /// The record a kind-changing copy stands for (a lifted META capture, a collector X-02 recovery made plain), or null
    /// for a record that is no such copy. Such a copy is a new record of the same declaration, so origin identity reads
    /// this rather than a record's own identity; locationless module content has nothing else to compare. Metadata only,
    /// equality-transparent like <see cref="InferredProvenance"/>.
    /// </summary>
    internal ParameterDeclaration? OriginalDeclaration
    {
        get => _originalDeclaration.Value;
        init => _originalDeclaration = new(value);
    }

    /// <summary>Where this declaration's source is written, or null for location-free module content or a generated record.</summary>
    internal SourceSpan? OriginSpan => (OriginalDeclaration ?? this).Span ?? InferredProvenance?.Span;

    /// <summary>A copy of this record with another kind, standing for the same declaration.</summary>
    internal ParameterDeclaration WithKindOf(ParameterKind kind) => this with
    {
        Kind = kind,
        CollectMarkerSpan = kind == ParameterKind.Collecting ? CollectMarkerSpan : null,
        OriginalDeclaration = OriginalDeclaration ?? this,
    };

    public string DisplayName => DisplayKindPrefix is { Length: > 0 } prefix ? string.Concat(prefix, Name) : Name;

    /// <summary>
    /// What <see cref="DisplayName"/> writes before <see cref="Name"/>: <c>*</c> for a collector, <c>meta </c> for a
    /// meta parameter, nothing otherwise — read on its own by the bounded written form of a pattern
    /// (<see cref="ParameterPattern.DisplayNamePrefix"/>), which never copies a whole long name.
    /// </summary>
    internal string DisplayKindPrefix => Kind switch
    {
        ParameterKind.Collecting => "*",
        ParameterKind.Meta => "meta ",
        _ => "",
    };

    /// <summary>
    /// This declaration as a capture leaf (Lean: <c>ParameterPattern.capture</c>). The leaf
    /// HOLDS this very declaration — no copy, so the pattern and the declaration it came
    /// from share one provenance note and one identity.
    /// </summary>
    public CaptureParameterPattern ToPattern() => new(this);
}

/// <summary>
/// THE SUPPLIED-SLOT RULE OF ONE PATTERN LEVEL, written once and read by every layer that
/// decides or reports a cardinality: the binder's gate at the top level and at every structural
/// level, the zero-argument demand law, the signature arity facts, the binding plans and the
/// arity diagnostics.
/// <list type="bullet">
///   <item>Every pattern consumes exactly ONE supplied slot, whatever it contains. A structural
///   pattern (sequence or list) is one slot that the binder opens afterwards, so nested structure
///   never changes the count at this level.</item>
///   <item>A collecting capture at THIS level consumes NONE and lifts the upper bound. It collects
///   whatever slots the fixed prefix and suffix leave, and an empty leftover is the exact empty
///   list.</item>
/// </list>
/// A level with several collecting captures is a signature refused before evaluation (X-02). It
/// keeps the one-collector minimum, never a lower one, so every supply count this rule accepts
/// allocates inside the supply whatever the level holds (<c>Evaluator.NeedSourceRange</c>).
/// Lean: <c>ParameterPattern.minimumSuppliedSlots</c> for a signature, and
/// <c>needMinimumSuppliedSlots</c> / <c>needAcceptsCardinality</c> for the binder. The theorem
/// <c>binder_minimum_is_the_signature_minimum</c> proves them equal on every level with at most
/// one collector.
/// </summary>
/// <param name="PatternCount">The number of patterns at this level.</param>
/// <param name="HasCollectingCapture">Whether a collecting capture stands at this level.</param>
internal readonly record struct PatternLevelArity(int PatternCount, bool HasCollectingCapture)
{
    /// <summary>The fewest supplied slots the level accepts.</summary>
    public int Minimum => HasCollectingCapture ? PatternCount - 1 : PatternCount;

    /// <summary>The most supplied slots the level accepts; <c>null</c> (unbounded) when it collects.</summary>
    public int? Maximum => HasCollectingCapture ? null : PatternCount;

    /// <summary>Whether the level binds exactly <paramref name="supplied"/> supplied slots.</summary>
    public bool Accepts(int supplied) => HasCollectingCapture ? supplied >= Minimum : supplied == PatternCount;

    /// <summary>The arity of a parameter-pattern list's top level.</summary>
    public static PatternLevelArity Of(IReadOnlyList<ParameterPattern> level)
        => new(level.Count, ParameterPattern.HasCollectingCaptureAtCurrentLevel(level));
}

/// <summary>
/// Recursive explicit parameter pattern for ordinary user-call binding.
/// Capture nodes bind names; structural nodes preserve one parent-level slot and
/// destructure that slot's immediate elements, and their delimiter selects the value
/// kind they destructure (September 2026): a <see cref="SequenceValueParameterPattern"/>
/// <c>(p1, …, pn)</c> opens a SEQUENCE value only and a <see cref="ListValueParameterPattern"/>
/// <c>[p1, …, pn]</c> a LIST value only; neither opens the other kind or treats a scalar as
/// a one-item structure. A sequence pattern with exactly one non-collecting item is invalid
/// (<see cref="IsSingletonSequenceItems"/>): there is no one-item sequence value.
/// A C# <c>closed</c> hierarchy: <see cref="CaptureParameterPattern"/>,
/// <see cref="SequenceValueParameterPattern"/>, <see cref="ListValueParameterPattern"/> and
/// the never-written deconstruction receiver <see cref="UnpackingParameterPattern"/>
/// (top-level records of this assembly) are its only variants, no other assembly can
/// derive from it, and a switch EXPRESSION naming all four is compiler-exhaustive with
/// no catch-all arm (the signature/binding planners are written that way).
/// Lean: <c>ParameterPattern</c>.
/// </summary>
public closed record ParameterPattern
{
    private protected ParameterPattern() { }

    public abstract string DisplayName { get; }

    /// <summary>
    /// THE DISPLAY TEXT OF A STRUCTURAL PATTERN, written once for the three structural kinds: the
    /// items' display names joined by <c>", "</c> inside the kind's delimiters — <c>(…)</c> for a
    /// sequence pattern, <c>[…]</c> for a list pattern, none for the unpacking receiver — exactly
    /// the text of the per-level <c>string.Join</c> it replaces. Written into ONE builder with an
    /// explicit stack: parameter patterns are host-constructible to arbitrary depth, and neither
    /// <see cref="DisplayName"/> nor the record-generated <c>ToString</c> that prints it may
    /// recurse on the caller's stack (the per-level join also copied every nested text once per
    /// enclosing level). The text is per occurrence by definition: a host-built pattern that
    /// shares a node along many paths prints it once per path, so the work is the size of the
    /// text. Never a cache: a host that mutates a retained items list reads the current text.
    /// A diagnostic that shows the text bounded writes only the prefix its bound reads, through
    /// the same walk (<see cref="DisplayNamePrefix"/>).
    /// </summary>
    private protected static string StructuralDisplayName(ParameterPattern structure)
    {
        if (structure is CaptureParameterPattern)
            throw new InvalidOperationException("A capture pattern has no structural display.");

        var text = new Rendering.TextPrefixBuilder(int.MaxValue);
        _ = WriteDisplayName(structure, text);
        return text.ToString();
    }

    /// <summary>
    /// The first <paramref name="maxLength"/> UTF-16 units of <paramref name="pattern"/>'s
    /// <see cref="DisplayName"/>, written by the walk that writes the whole text and stopped
    /// there (a raw cut; see <see cref="Rendering.TextPrefixBuilder"/>): no pattern node after
    /// the prefix is read, and no part of a long name after it is copied. A bounded diagnostic
    /// name reads only its bound plus one unit, so it takes exactly this prefix
    /// (<see cref="ExprNameRenderer.BoundDisplayName(ParameterPattern, out int)"/>).
    /// <paramref name="nodesWritten"/> counts the pattern nodes — groups and capture leaves —
    /// whose text the walk began; at most about one per unit of the prefix for every written
    /// pattern, whose groups and leaves each write at least one unit.
    /// </summary>
    internal static string DisplayNamePrefix(ParameterPattern pattern, int maxLength, out int nodesWritten)
    {
        var text = new Rendering.TextPrefixBuilder(maxLength);
        nodesWritten = WriteDisplayName(pattern, text);
        return text.ToString();
    }

    /// <summary>
    /// Writes the display text of <paramref name="pattern"/> — a capture leaf's declaration text, a
    /// structural pattern's items inside its delimiters — into <paramref name="text"/>, stopping once
    /// the text keeps all it can. Returns the pattern nodes whose text it began.
    /// </summary>
    private static int WriteDisplayName(ParameterPattern pattern, Rendering.TextPrefixBuilder text)
    {
        if (text.IsComplete)
            return 0;
        var nodes = 1;
        if (!TryOpenDisplayGroup(pattern, text, out var items, out var closer))
        {
            AppendCaptureDisplayName(pattern, text);
            return nodes;
        }

        // The groups whose remaining items wait for a nested group to be written.
        Stack<(IReadOnlyList<ParameterPattern> Items, int Next, char Closer)>? suspended = null;
        var next = 0;
        while (!text.IsComplete)
        {
            // Enumerable.Select used to reject a null items list as "source", including
            // one reached through a nested group. Keep that host-visible exception.
            ArgumentNullException.ThrowIfNull(items, "source");
            if (next < items.Count)
            {
                if (next > 0 && !text.Append(", "))
                    break;
                var item = items[next++];
                nodes++;
                if (TryOpenDisplayGroup(item, text, out var nestedItems, out var nestedCloser))
                {
                    (suspended ??= new Stack<(IReadOnlyList<ParameterPattern>, int, char)>()).Push((items, next, closer));
                    (items, next, closer) = (nestedItems, 0, nestedCloser);
                }
                else
                {
                    AppendCaptureDisplayName(item, text);
                }

                continue;
            }

            if (closer != NoDisplayDelimiter)
                text.Append(closer);
            if (suspended is null || !suspended.TryPop(out var outer))
                break;
            (items, next, closer) = outer;
        }

        return nodes;
    }

    /// <summary>
    /// A capture leaf's text, its declaration's <see cref="ParameterDeclaration.DisplayName"/>, written
    /// without copying the whole name first. A null item of a host-built list is the
    /// NullReferenceException it always was.
    /// </summary>
    private static void AppendCaptureDisplayName(ParameterPattern capture, Rendering.TextPrefixBuilder text)
    {
        var parameter = ((CaptureParameterPattern)capture).Parameter;
        _ = text.Append(parameter.DisplayKindPrefix) && text.Append(parameter.Name);
    }

    /// <summary>The closer of a structural kind written without delimiters (the unpacking receiver).</summary>
    private const char NoDisplayDelimiter = '\0';

    /// <summary>
    /// Writes the opening delimiter of a structural pattern and yields its items and closer;
    /// <c>false</c>, writing nothing, for a capture leaf.
    /// </summary>
    private static bool TryOpenDisplayGroup(
        ParameterPattern pattern,
        Rendering.TextPrefixBuilder text,
        out IReadOnlyList<ParameterPattern> items,
        out char closer)
    {
        switch (pattern)
        {
            case SequenceValueParameterPattern sequence:
                text.Append('(');
                (items, closer) = (sequence.Items, ')');
                return true;
            case ListValueParameterPattern list:
                text.Append('[');
                (items, closer) = (list.Items, ']');
                return true;
            case UnpackingParameterPattern unpacking:
                (items, closer) = (unpacking.Items, NoDisplayDelimiter);
                return true;
            default:
                (items, closer) = ([], NoDisplayDelimiter);
                return false;
        }
    }

    /// <summary>
    /// The capture declarations this pattern binds, left to right and depth first
    /// (Lean: <c>ParameterPattern.captures</c>). A capture leaf yields the declaration it
    /// holds; a structural pattern yields the flattened captures of its items. Never a
    /// cache: a host that mutates a retained <see cref="SequenceValueParameterPattern.Items"/>
    /// list sees the current captures on the next read.
    /// </summary>
    public abstract IReadOnlyList<ParameterDeclaration> Captures { get; }

    public bool ContainsCollectingCapture => Captures.Any(static capture => capture.Kind == ParameterKind.Collecting);

    /// <summary>One capture leaf per declaration (Lean: <c>ParameterPattern.fromParameters</c>).</summary>
    public static IReadOnlyList<ParameterPattern> FromDeclarations(IEnumerable<ParameterDeclaration> parameters)
        => parameters.Select(static parameter => (ParameterPattern)parameter.ToPattern()).ToList();

    /// <summary>
    /// Left-to-right depth-first capture flatten of a pattern list (Lean:
    /// <c>patterns.flatMap ParameterPattern.captures</c>), returning the declarations the
    /// capture leaves hold. Walked with an explicit stack that is allocated only when a
    /// sequence-value pattern is met: parameter patterns are host-constructible to arbitrary
    /// depth, and this public helper must not recurse on the caller's stack.
    /// </summary>
    public static IReadOnlyList<ParameterDeclaration> FlattenCaptures(IEnumerable<ParameterPattern> patterns)
    {
        var captures = new List<ParameterDeclaration>();
        Stack<ParameterPattern>? pending = null;
        foreach (var pattern in patterns)
            AppendCaptures(pattern, captures, ref pending);
        return captures;
    }

    /// <summary>
    /// The number of captures a pattern list binds — <c>FlattenCaptures(patterns).Count</c>
    /// without materializing the list (Lean: <c>(patterns.flatMap captures).length</c>).
    /// Allocation-free for a flat list of capture leaves; a nested structural pattern is
    /// walked with an explicit stack like <see cref="FlattenCaptures"/>.
    /// </summary>
    internal static int CountCaptures(IReadOnlyList<ParameterPattern> patterns)
    {
        // A shared implicit-signature template counts its captures once (FE-3).
        if (patterns is ImplicitSignatureTemplate template)
            return template.Facts.CaptureCount;

        var count = 0;
        Stack<ParameterPattern>? pending = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            if (StructuralItems(patterns[index]) is not { } groupItems)
            {
                count++;
                continue;
            }

            pending ??= new Stack<ParameterPattern>();
            PushItems(pending, groupItems);
            while (pending.Count > 0)
            {
                if (StructuralItems(pending.Pop()) is { } nestedItems)
                    PushItems(pending, nestedItems);
                else
                    count++;
            }
        }

        return count;
    }

    /// <summary>
    /// <c>FlattenCaptures(patterns).Where(select)</c> — EXACTLY, occurrence for occurrence, in
    /// the same left-to-right depth-first order, duplicates included — with OUTPUT-SENSITIVE
    /// work on a host-built pattern that shares structural nodes. SHARED-DAG RULE: the selected
    /// captures of a structural node's first complete expansion occupy a contiguous range in
    /// the result. Remember that range by reference identity for this call only. A later
    /// occurrence copies the range (including duplicates), or skips it if barren, without
    /// re-reading the subtree. Each structural node is expanded once and every appended capture
    /// belongs to the final result: O(distinct nodes + edges + selected occurrences) work,
    /// including on a shared long tail contributing just one capture. The selector must be a
    /// pure predicate of the declaration. For a tree — every parsed program — no node is met
    /// twice, and the walk is <see cref="FlattenCaptures"/>'s. Iterative (an explicit stack): a
    /// host pattern may be arbitrarily deep. Nothing is attached to a pattern, so a host that
    /// mutates a retained items list sees its current content on the next call. A flat list of
    /// capture leaves allocates only the result.
    /// </summary>
    internal static IReadOnlyList<ParameterDeclaration> SelectCapturesSkippingBarrenNodes(
        IReadOnlyList<ParameterPattern> patterns,
        Func<ParameterDeclaration, bool>? select = null)
    {
        var count = patterns.Count;
        if (count == 0)
            return [];

        List<ParameterDeclaration>? selected = null;
        for (var index = 0; index < count; index++)
        {
            if (patterns[index] is not CaptureParameterPattern capture)
                return Walk(patterns, select);
            if (select is null || select(capture.Parameter))
                (selected ??= new List<ParameterDeclaration>(count)).Add(capture.Parameter);
        }

        return selected is null ? [] : selected;

        static List<ParameterDeclaration> Walk(IReadOnlyList<ParameterPattern> patterns, Func<ParameterDeclaration, bool>? select)
        {
            const int Enter = -1;
            var captures = new List<ParameterDeclaration>();
            // (pattern, Enter) visits a pattern; (group, n) closes a group whose expansion began
            // when the result held n captures.
            var pending = new Stack<(ParameterPattern Pattern, int Start)>();
            var completed = new Dictionary<ParameterPattern, (int Start, int Count)>(ReferenceEqualityComparer.Instance);
            for (var index = patterns.Count - 1; index >= 0; index--)
                pending.Push((patterns[index], Enter));

            while (pending.TryPop(out var entry))
            {
                var (pattern, start) = entry;
                if (start != Enter)
                {
                    completed.Add(pattern, (start, captures.Count - start));
                    continue;
                }

                if (StructuralItems(pattern) is not { } items)
                {
                    var parameter = ((CaptureParameterPattern)pattern).Parameter;
                    if (select is null || select(parameter))
                        captures.Add(parameter);
                    continue;
                }

                if (completed.TryGetValue(pattern, out var range))
                {
                    // The source range is already complete and precedes the appended copy.
                    // Read through the list, so capacity growth cannot invalidate a source span.
                    for (var index = 0; index < range.Count; index++)
                        captures.Add(captures[range.Start + index]);
                    continue;
                }
                pending.Push((pattern, captures.Count));
                for (var index = items.Count - 1; index >= 0; index--)
                    pending.Push((items[index], Enter));
            }

            return captures;
        }
    }

    /// <summary>
    /// The per-occurrence capture names — exactly <see cref="Algorithm.User.Params"/> of a user
    /// algorithm with these patterns, duplicates and order included — read output-sensitively
    /// (<see cref="SelectCapturesSkippingBarrenNodes"/>): a shared capture-free group of a
    /// host-built signature is expanded once, never once per path.
    /// </summary>
    internal static string[] CaptureNamesSkippingBarrenNodes(IReadOnlyList<ParameterPattern> patterns)
    {
        var captures = SelectCapturesSkippingBarrenNodes(patterns);
        if (captures.Count == 0)
            return [];
        var names = new string[captures.Count];
        for (var index = 0; index < names.Length; index++)
            names[index] = captures[index].Name;
        return names;
    }

    /// <summary>
    /// The captures of a pattern list in <see cref="FlattenCaptures"/> order with every
    /// STRUCTURAL node expanded at most once (reference identity): for a tree — every parsed
    /// program — exactly <see cref="FlattenCaptures"/>, element for element. SHARED-DAG RULE
    /// (expand once): a host-built pattern may share a structural node along many paths; the
    /// node's captures were all produced at its first, depth-first expansion, so a NAME-SET
    /// consumer sees the same names, in first-occurrence order, with work linear in the distinct
    /// pattern edges. Never for a consumer that needs the per-occurrence list or count
    /// (<see cref="Algorithm.User.Parameters"/>, binding, arity). A flat list of capture leaves
    /// takes one array; the reference set is allocated only when a structural pattern appears.
    /// </summary>
    internal static IReadOnlyList<ParameterDeclaration> CapturesExpandingSharedNodesOnce(IReadOnlyList<ParameterPattern> patterns)
    {
        if (patterns.Count == 0)
            return [];

        var flat = new ParameterDeclaration[patterns.Count];
        for (var index = 0; index < flat.Length; index++)
        {
            if (patterns[index] is not CaptureParameterPattern capture)
                return CollectCapturesExpandingSharedNodesOnce(patterns);
            flat[index] = capture.Parameter;
        }

        return flat;

        static List<ParameterDeclaration> CollectCapturesExpandingSharedNodesOnce(IReadOnlyList<ParameterPattern> patterns)
        {
            var captures = new List<ParameterDeclaration>();
            var pending = new Stack<ParameterPattern>();
            var expanded = new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance);
            PushItems(pending, patterns);
            while (pending.TryPop(out var pattern))
            {
                if (StructuralItems(pattern) is not { } items)
                    captures.Add(((CaptureParameterPattern)pattern).Parameter);
                else if (expanded.Add(pattern))
                    PushItems(pending, items);
            }

            return captures;
        }
    }

    /// <summary>
    /// Whether <paramref name="match"/> holds for a capture of <paramref name="pattern"/>: exactly
    /// <c>CapturesExpandingSharedNodesOnce([pattern]).Any(capture =&gt; match(state, capture))</c>, without the list.
    /// <paramref name="match"/> is offered the same captures in the same order — left to right, depth first, every
    /// STRUCTURAL node expanded at most once by reference identity (<paramref name="pattern"/> itself included), so a
    /// node met again is skipped as that list skips it. The walk reads through the first matching capture, or visits
    /// every item of every expanded group once if none matches. It keeps one cursor per open group and one reference
    /// per distinct group expanded. Both the stack and the reference set are allocated lazily, so a capture leaf or
    /// a flat group of leaves needs neither. Iteration also supports arbitrarily deep host patterns.
    /// <paramref name="match"/> must not mutate the pattern.
    /// </summary>
    internal static bool AnyCaptureExpandingSharedNodesOnce<TState>(
        ParameterPattern pattern,
        TState state,
        Func<TState, ParameterDeclaration, bool> match)
    {
        if (StructuralItems(pattern) is not { } items)
            return match(state, ((CaptureParameterPattern)pattern).Parameter);

        return FindMatchingCapture(items, items.Count, state, match, enteredGroup: pattern) is not null;
    }

    /// <summary>The first matching capture in a prefix of at most <paramref name="count"/> patterns.
    /// One depth-first search shares its visited groups across the prefix and stops at the match.</summary>
    internal static ParameterDeclaration? FindCaptureInPrefix(
        IReadOnlyList<ParameterPattern> patterns, int count, Predicate<ParameterDeclaration> match)
        => FindMatchingCapture(patterns, Math.Min(count, patterns.Count), match,
            static (predicate, capture) => predicate(capture), enteredGroup: null);

    private static ParameterDeclaration? FindMatchingCapture<TState>(
        IReadOnlyList<ParameterPattern> items, int end, TState state,
        Func<TState, ParameterDeclaration, bool> match, ParameterPattern? enteredGroup)
    {
        // The groups whose remaining items wait for a nested group, and the groups expanded so far.
        Stack<(IReadOnlyList<ParameterPattern> Items, int Next, int End)>? suspended = null;
        HashSet<ParameterPattern>? expanded = null;
        var next = 0;
        while (true)
        {
            if (next < end)
            {
                var item = items[next++];
                if (StructuralItems(item) is not { } nestedItems)
                {
                    var capture = ((CaptureParameterPattern)item).Parameter;
                    if (match(state, capture))
                        return capture;
                }
                else if (!ReferenceEquals(item, enteredGroup)
                    && (expanded ??= new(ReferenceEqualityComparer.Instance)).Add(item))
                {
                    (suspended ??= new()).Push((items, next, end));
                    (items, next, end) = (nestedItems, 0, nestedItems.Count);
                }

                continue;
            }

            if (suspended is null || !suspended.TryPop(out var outer))
                return null;
            (items, next, end) = outer;
        }
    }

    /// <summary>
    /// <c>CapturesExpandingSharedNodesOnce(patterns).Count</c> without materializing the list:
    /// for a tree exactly <see cref="CountCaptures"/>, so a charge that reads it is unchanged for
    /// every parsed program, while a host-built pattern sharing structural nodes is counted with
    /// work linear in its distinct pattern edges (SHARED-DAG RULE, expand once). Allocation-free
    /// for a flat list of capture leaves.
    /// </summary>
    internal static int CountCapturesExpandingSharedNodesOnce(IReadOnlyList<ParameterPattern> patterns)
    {
        // Reuse existing template facts only when every capture name is unique: a shared
        // capture-bearing group would repeat a name, so its per-path count then equals this
        // walk's count. Never initialize Facts here: it materializes the occurrence list.
        if (patterns is ImplicitSignatureTemplate { ComputedFacts: { } facts }
            && facts.CaptureCount == facts.NameSet.Count)
            return facts.CaptureCount;

        var count = 0;
        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            var top = patterns[index];
            if (StructuralItems(top) is null)
            {
                count++;
                continue;
            }

            pending ??= new Stack<ParameterPattern>();
            pending.Push(top);
            while (pending.TryPop(out var pattern))
            {
                if (StructuralItems(pattern) is not { } items)
                    count++;
                else if ((expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                    PushItems(pending, items);
            }
        }

        return count;
    }

    /// <summary>
    /// Whether a pattern list binds at least one capture at any depth —
    /// <c>CountCaptures(patterns) &gt; 0</c> without counting: it stops at the first capture leaf,
    /// and a structural node met again is skipped (it held no capture the first time), so a
    /// host-built pattern sharing structural nodes is decided linearly in its distinct pattern
    /// edges (SHARED-DAG RULE, expand once). Allocation-free when the first item is a capture.
    /// Lean: <c>(patterns.flatMap captures) ≠ []</c>.
    /// </summary>
    internal static bool HasAnyCapture(IReadOnlyList<ParameterPattern> patterns)
    {
        // Completed occurrence facts can answer nonemptiness, but building them would
        // expand a shared host signature per path before this short-circuiting walk ran.
        if (patterns is ImplicitSignatureTemplate { ComputedFacts: { } facts })
            return facts.CaptureCount > 0;

        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            var top = patterns[index];
            if (StructuralItems(top) is null)
                return true;

            pending ??= new Stack<ParameterPattern>();
            pending.Push(top);
            while (pending.TryPop(out var pattern))
            {
                if (StructuralItems(pattern) is not { } items)
                    return true;
                if ((expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                    PushItems(pending, items);
            }
        }

        return false;
    }

    /// <summary>
    /// The items of a STRUCTURAL pattern — a sequence pattern <c>(…)</c>, a list pattern
    /// <c>[…]</c>, or the deconstruction unpacking receiver — or <c>null</c> for a capture
    /// leaf: the ONE accessor every kind-agnostic walk (capture flattening, name searches,
    /// collector scans) reads, so a walk that does not depend on the kind cannot forget one.
    /// Compiler-exhaustive over the closed hierarchy. Lean: <c>ParameterPattern.isStructural</c>
    /// with the constructor's items.
    /// </summary>
    internal static IReadOnlyList<ParameterPattern>? StructuralItems(ParameterPattern pattern)
        => pattern switch
        {
            CaptureParameterPattern => null,
            SequenceValueParameterPattern group => group.Items,
            ListValueParameterPattern list => list.Items,
            UnpackingParameterPattern unpacking => unpacking.Items,
        };

    /// <summary>
    /// A structural pattern of the SAME kind as <paramref name="pattern"/> over
    /// <paramref name="items"/>: the one rebuild every structure-preserving rewrite uses, so a
    /// rewrite can never turn a list pattern into a sequence pattern or back.
    /// </summary>
    /// <remarks>The rebuilt group stands for the same written group, so it keeps its source. A rewrite that
    /// drops part of the group's content uses <see cref="WithFilteredStructuralItems"/> instead.</remarks>
    internal static ParameterPattern WithStructuralItems(ParameterPattern pattern, IReadOnlyList<ParameterPattern> items)
        => pattern switch
        {
            SequenceValueParameterPattern sequence => sequence with { Items = items },
            ListValueParameterPattern list => list with { Items = items },
            UnpackingParameterPattern unpacking => unpacking with { Items = items },
            CaptureParameterPattern => throw new InvalidOperationException("A capture pattern has no structural items."),
        };

    /// <summary>
    /// Contract equality for forwarding: kind, shape, binding names and collecting kinds,
    /// recursively; declaration spans and other source metadata do not participate. Display text
    /// is not an identity: an unpacking receiver has no delimiters and can print like its items.
    /// Lean: <c>ParameterPattern.sameContract</c> / <c>sameContracts</c>.
    /// </summary>
    internal static IEqualityComparer<ParameterPattern> ContractComparer { get; } = new ContractEqualityComparer();

    // SHARED-DAG RULE (memoize per call): a host-built pattern may share a structural node along
    // many paths. Each Equals call remembers the structural (left, right) reference pairs it has
    // already proven equal — a pair that differs ends the call — and each GetHashCode call each
    // structural node's hash, so both are linear in the distinct pattern nodes (pairs) instead of
    // their paths. The memos are call-local: nothing is attached to a pattern, and a host that
    // mutates a retained items list sees its current content on the next call. For a tree no memo
    // entry is ever hit, so verdicts and hash values are exactly those of the plain recursion.
    private sealed class ContractEqualityComparer : IEqualityComparer<ParameterPattern>
    {
        public bool Equals(ParameterPattern? left, ParameterPattern? right)
        {
            HashSet<(ParameterPattern, ParameterPattern)>? proven = null;
            return Equal(left, right, ref proven);
        }

        private static bool Equal(ParameterPattern? left, ParameterPattern? right, ref HashSet<(ParameterPattern, ParameterPattern)>? proven)
        {
            if (ReferenceEquals(left, right))
                return true;
            IReadOnlyList<ParameterPattern> leftItems, rightItems;
            switch (left, right)
            {
                case (CaptureParameterPattern a, CaptureParameterPattern b):
                    return a.Name == b.Name && a.Kind == b.Kind;
                case (SequenceValueParameterPattern a, SequenceValueParameterPattern b):
                    (leftItems, rightItems) = (a.Items, b.Items);
                    break;
                case (ListValueParameterPattern a, ListValueParameterPattern b):
                    (leftItems, rightItems) = (a.Items, b.Items);
                    break;
                case (UnpackingParameterPattern a, UnpackingParameterPattern b):
                    (leftItems, rightItems) = (a.Items, b.Items);
                    break;
                default:
                    return false;
            }

            if (proven?.Contains((left, right)) == true)
                return true;
            if (leftItems.Count != rightItems.Count)
                return false;
            for (var index = 0; index < leftItems.Count; index++)
            {
                var leftItem = leftItems[index];
                var rightItem = rightItems[index];
                if (!Equal(leftItem, rightItem, ref proven))
                    return false;
                // Only a nested pair can be met again; the root pair of a call never is.
                if (StructuralItems(leftItem) is not null && !ReferenceEquals(leftItem, rightItem))
                    (proven ??= new HashSet<(ParameterPattern, ParameterPattern)>(ReferencePairComparer.Instance)).Add((leftItem, rightItem));
            }

            return true;
        }

        public int GetHashCode(ParameterPattern pattern)
        {
            Dictionary<ParameterPattern, int>? hashes = null;
            return Hash(pattern, ref hashes);
        }

        private static int Hash(ParameterPattern pattern, ref Dictionary<ParameterPattern, int>? hashes)
        {
            if (pattern is not CaptureParameterPattern && hashes?.TryGetValue(pattern, out var known) == true)
                return known;
            var hash = new HashCode();
            hash.Add(pattern switch
            {
                CaptureParameterPattern => 0,
                SequenceValueParameterPattern => 1,
                ListValueParameterPattern => 2,
                UnpackingParameterPattern => 3,
            });
            if (pattern is CaptureParameterPattern capture)
            {
                hash.Add(capture.Name, StringComparer.Ordinal);
                hash.Add(capture.Kind);
            }
            else
            {
                foreach (var item in StructuralItems(pattern)!)
                {
                    var itemHash = Hash(item, ref hashes);
                    // Only a nested node can be met again; the root of a call never is.
                    if (item is not CaptureParameterPattern)
                        (hashes ??= new Dictionary<ParameterPattern, int>(ReferenceEqualityComparer.Instance))[item] = itemHash;
                    hash.Add(itemHash);
                }
            }
            return hash.ToHashCode();
        }
    }

    // Reference identity of both members of a pattern pair (records compare by value).
    private sealed class ReferencePairComparer : IEqualityComparer<(ParameterPattern Left, ParameterPattern Right)>
    {
        public static ReferencePairComparer Instance { get; } = new();

        public bool Equals((ParameterPattern Left, ParameterPattern Right) x, (ParameterPattern Left, ParameterPattern Right) y)
            => ReferenceEquals(x.Left, y.Left) && ReferenceEquals(x.Right, y.Right);

        public int GetHashCode((ParameterPattern Left, ParameterPattern Right) pair)
            => HashCode.Combine(
                System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(pair.Left),
                System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(pair.Right));
    }

    /// <summary>
    /// THE SINGLETON RULE (September 2026): whether the items of a SEQUENCE pattern are exactly
    /// ONE non-collecting pattern. Such a pattern describes a one-item sequence boundary, and
    /// KatLang has no one-item sequence value (normalization collapses it), so no value could
    /// ever match it: <c>(x)</c>, <c>((x, y))</c> and <c>([x])</c> are invalid, while the
    /// collector-only <c>(*xs)</c> is valid (a collector is variadic: it stands for a
    /// sequence's elements, not for a sequence of one). A list pattern has no such rule —
    /// lists keep every cardinality, so <c>[x]</c> is the one-element structural pattern.
    /// Lean: <c>ParameterPattern.isSingletonSequenceItems</c>.
    /// </summary>
    internal static bool IsSingletonSequenceItems(IReadOnlyList<ParameterPattern> items)
        => items.Count == 1 && items[0] is not CaptureParameterPattern { Kind: ParameterKind.Collecting };

    /// <summary>
    /// A copy of a structural group holding only part of what was written: the copy keeps the written
    /// group as its origin but is not itself located there (<see cref="PatternGroupSource.IsFiltered"/>).
    /// </summary>
    internal static ParameterPattern WithFilteredStructuralItems(ParameterPattern pattern, IReadOnlyList<ParameterPattern> items)
        => pattern switch
        {
            SequenceValueParameterPattern sequence => sequence with { Items = items, Source = Filtered(sequence.Source) },
            ListValueParameterPattern list => list with { Items = items, Source = Filtered(list.Source) },
            UnpackingParameterPattern unpacking => unpacking with { Items = items },
            CaptureParameterPattern => throw new InvalidOperationException("A capture pattern has no structural items."),
        };

    private static PatternGroupSource? Filtered(PatternGroupSource? source)
        => source is { } written ? written with { IsFiltered = true } : null;

    /// <summary>The source of a written structural group; null for every other pattern, a capture included.</summary>
    internal static PatternGroupSource? GroupSource(ParameterPattern pattern)
        => pattern switch
        {
            SequenceValueParameterPattern sequence => sequence.Source,
            ListValueParameterPattern list => list.Source,
            CaptureParameterPattern or UnpackingParameterPattern => null,
        };

    /// <summary>
    /// Whether an invalid one-item SEQUENCE pattern (<see cref="IsSingletonSequenceItems"/>)
    /// occurs at any depth of a pattern list. Lean: <c>ParameterPattern.anyHasSingletonSequenceGroup</c>.
    /// </summary>
    internal static bool HasSingletonSequenceGroup(IReadOnlyList<ParameterPattern> patterns)
        => FindSingletonSequenceGroup(patterns) is not null;

    /// <summary>
    /// The first invalid one-item SEQUENCE pattern of a pattern list, depth first, or null. Walked
    /// with an explicit stack: patterns are host-constructible to arbitrary depth.
    /// </summary>
    /// <remarks>
    /// SHARED-DAG RULE (expand once): a host-built pattern may share a structural node along many
    /// paths, so each structural node is expanded at most once (reference identity, a set
    /// allocated only when a structural pattern appears). Depth first, a node met again was fully
    /// explored without a hit the first time, so the verdict and the first witness are those of
    /// the equivalent tree while the work is linear in the distinct pattern nodes.
    /// </remarks>
    internal static SequenceValueParameterPattern? FindSingletonSequenceGroup(IReadOnlyList<ParameterPattern> patterns, ValidationWork? work = null)
    {
        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = patterns.Count - 1; index >= 0; index--)
        {
            work?.Step();
            if (patterns[index] is CaptureParameterPattern)
                continue;
            pending ??= new Stack<ParameterPattern>();
            pending.Push(patterns[index]);
        }

        while (pending is { Count: > 0 })
        {
            work?.Step();
            var pattern = pending.Pop();
            if (pattern is SequenceValueParameterPattern sequence && IsSingletonSequenceItems(sequence.Items))
                return sequence;

            if (StructuralItems(pattern) is { } items
                && (expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                PushItems(pending, items, work);
        }

        return null;
    }

    /// <summary>
    /// Whether some capture of a pattern list is named <paramref name="name"/> (ordinal, a null name
    /// included): exactly <c>FlattenCaptures(patterns).Any(capture =&gt; capture.Name == name)</c>, that is,
    /// membership in <see cref="Algorithm.User.Params"/>, without projecting the names. Read where the
    /// evaluator asks whether a head pushed without a head scope declares a name
    /// (<c>Evaluator.HeadDeclaresParameter</c>). The SHARED-DAG RULE of <see cref="FindFirstCapture"/>:
    /// a structural node met again was fully explored the first time, so it is skipped, and a flat list
    /// of capture leaves allocates nothing.
    /// </summary>
    internal static bool HasCaptureNamed(IReadOnlyList<ParameterPattern> patterns, string name)
    {
        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            var top = patterns[index];
            if (top is CaptureParameterPattern topCapture)
            {
                if (string.Equals(topCapture.Name, name, StringComparison.Ordinal))
                    return true;
                continue;
            }

            pending ??= new Stack<ParameterPattern>();
            pending.Push(top);
            while (pending.Count > 0)
            {
                var pattern = pending.Pop();
                if (StructuralItems(pattern) is { } items)
                {
                    if ((expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                        PushItems(pending, items);
                }
                else if (string.Equals(((CaptureParameterPattern)pattern).Name, name, StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// The first capture of a pattern list in <see cref="FlattenCaptures"/> order — the first one
    /// whose declaration has a span when <paramref name="requireSpan"/> — or null: exactly
    /// <c>FlattenCaptures(patterns).FirstOrDefault(…)</c> without the per-occurrence projection.
    /// SHARED-DAG RULE (expand once): a structural node met again was fully explored without a
    /// hit the first time, so it is skipped; the work is linear in the distinct pattern nodes, and
    /// a flat list of capture leaves allocates nothing.
    /// </summary>
    internal static ParameterDeclaration? FindFirstCapture(IReadOnlyList<ParameterPattern> patterns, bool requireSpan, ValidationWork? work = null)
    {
        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            work?.Step();
            var top = patterns[index];
            if (top is CaptureParameterPattern topCapture)
            {
                if (!requireSpan || topCapture.Parameter.Span is not null)
                    return topCapture.Parameter;
                continue;
            }

            pending ??= new Stack<ParameterPattern>();
            pending.Push(top);
            while (pending.Count > 0)
            {
                work?.Step();
                var pattern = pending.Pop();
                if (StructuralItems(pattern) is { } items)
                {
                    if ((expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                        PushItems(pending, items, work);
                }
                else if (!requireSpan || ((CaptureParameterPattern)pattern).Parameter.Span is not null)
                {
                    return ((CaptureParameterPattern)pattern).Parameter;
                }
            }
        }

        return null;
    }

    /// <summary>
    /// The capture declarations of a pattern list in <see cref="FlattenCaptures"/> order, produced
    /// LAZILY: a caller that stops early reads only the captures it consumed, however wide the list
    /// or its groups are. Walked with index cursors on an explicit stack, never recursing on the
    /// caller's stack. Every occurrence of a shared group is walked again, so a consumer that must stay
    /// bounded on a host-built signature reads <see cref="EnumerateCapturesSkippingBarrenNodes"/>.
    /// </summary>
    internal static IEnumerable<ParameterDeclaration> EnumerateCaptures(IReadOnlyList<ParameterPattern> patterns)
    {
        var cursors = new Stack<(IReadOnlyList<ParameterPattern> Items, int Index)>();
        cursors.Push((patterns, 0));
        while (cursors.TryPop(out var cursor))
        {
            if (cursor.Index >= cursor.Items.Count)
                continue;

            cursors.Push((cursor.Items, cursor.Index + 1));
            var item = cursor.Items[cursor.Index];
            if (StructuralItems(item) is { } groupItems)
                cursors.Push((groupItems, 0));
            else
                yield return ((CaptureParameterPattern)item).Parameter;
        }
    }

    /// <summary>
    /// <see cref="FlattenCaptures"/> — exactly, occurrence for occurrence, in the same left-to-right
    /// depth-first order, duplicates included — produced LAZILY and with OUTPUT-SENSITIVE work on a
    /// host-built pattern that shares structural nodes: the lazy twin of
    /// <see cref="SelectCapturesSkippingBarrenNodes"/>, for a consumer that stops early, such as a
    /// diagnostic quoting a bounded prefix of a parameter list. Index cursors read an item only when
    /// the walk reaches it, so the caller reads only up to the capture it consumed, however wide the
    /// list or its groups are. SHARED-DAG RULE: the captures produced by a structural node's first
    /// COMPLETE expansion are a contiguous run of the captures produced so far, remembered by
    /// reference identity for this call only; a later occurrence replays that run — or skips the node
    /// when the run is empty — without reading its items again. Each structural node's items are
    /// therefore read at most once, and a later occurrence costs one lookup plus the captures it
    /// produces: O(distinct nodes + their item edges + captures produced). The captures produced
    /// inside groups are kept for the replays, so a caller that bounds what it takes bounds that store
    /// too. For a tree — every parsed program — no node is met twice and the sequence is
    /// <see cref="EnumerateCaptures"/>'s. Nothing is attached to a pattern: a host that mutates a
    /// retained items list sees its current content on the next call. Iterative, for an arbitrarily
    /// deep host pattern; a cycle, which the structural preflight rejects at every entry point, has
    /// no finite expansion.
    /// </summary>
    internal static IEnumerable<ParameterDeclaration> EnumerateCapturesSkippingBarrenNodes(IReadOnlyList<ParameterPattern> patterns)
    {
        // The captures produced inside groups, in order: the source of every replay. A capture produced
        // outside all groups belongs to no run, so a flat list stores nothing.
        List<ParameterDeclaration>? produced = null;
        // Each structural node whose first expansion completed, with its run in `produced`.
        Dictionary<ParameterPattern, (int Start, int Count)>? completed = null;
        // The groups waiting for a nested one: their items, the next item, the group and its run's start.
        Stack<(IReadOnlyList<ParameterPattern> Items, int Next, ParameterPattern? Group, int Start)>? suspended = null;
        var (items, next, group, start) = (patterns, 0, (ParameterPattern?)null, 0);
        while (true)
        {
            if (next == items.Count)
            {
                if (group is null)
                    yield break;

                (completed ??= new Dictionary<ParameterPattern, (int Start, int Count)>(ReferenceEqualityComparer.Instance))[group] =
                    (start, (produced?.Count ?? 0) - start);
                (items, next, group, start) = suspended!.Pop();
                continue;
            }

            var item = items[next++];
            if (StructuralItems(item) is not { } nestedItems)
            {
                var parameter = ((CaptureParameterPattern)item).Parameter;
                if (group is not null)
                    (produced ??= []).Add(parameter);
                yield return parameter;
                continue;
            }

            if (completed is not null && completed.TryGetValue(item, out var run))
            {
                // The run precedes everything appended here; reading through the list keeps every
                // source index valid while the list grows.
                for (var index = 0; index < run.Count; index++)
                {
                    var parameter = produced![run.Start + index];
                    if (group is not null)
                        produced.Add(parameter);
                    yield return parameter;
                }

                continue;
            }

            (suspended ??= new Stack<(IReadOnlyList<ParameterPattern> Items, int Next, ParameterPattern? Group, int Start)>()).Push((items, next, group, start));
            (items, next, group, start) = (nestedItems, 0, item, produced?.Count ?? 0);
        }
    }

    private static void AppendCaptures(
        ParameterPattern pattern,
        List<ParameterDeclaration> captures,
        ref Stack<ParameterPattern>? pending)
    {
        if (StructuralItems(pattern) is not { } groupItems)
        {
            captures.Add(((CaptureParameterPattern)pattern).Parameter);
            return;
        }

        pending ??= new Stack<ParameterPattern>();
        PushItems(pending, groupItems);
        while (pending.Count > 0)
        {
            var item = pending.Pop();
            if (StructuralItems(item) is { } nestedItems)
                PushItems(pending, nestedItems);
            else
                captures.Add(((CaptureParameterPattern)item).Parameter);
        }
    }

    // Items are pushed last-first so the pop order is the written left-to-right order.
    private static void PushItems(Stack<ParameterPattern> pending, IReadOnlyList<ParameterPattern> items, ValidationWork? work = null)
    {
        for (var index = items.Count - 1; index >= 0; index--)
        {
            work?.Step();
            pending.Push(items[index]);
        }
    }

    public static bool HasCollectingCaptureAtCurrentLevel(IEnumerable<ParameterPattern> patterns)
        => patterns is ImplicitSignatureTemplate template
            // A shared implicit-signature template knows its top-level collecting count (FE-3).
            ? template.Facts.TopLevelCollectingCount > 0
            : patterns.Any(static pattern => pattern is CaptureParameterPattern { Kind: ParameterKind.Collecting });

    /// <summary>
    /// The MINIMUM number of supplied argument slots a parameter-pattern list accepts: the
    /// <see cref="PatternLevelArity.Minimum"/> of its top level, the ONE supplied-slot rule
    /// (see <see cref="PatternLevelArity"/>) that the binder's cardinality gate, the arity
    /// metadata (<see cref="CallableArityFacts.MinTopLevelArgumentCount"/>,
    /// <see cref="PatternListBindingPlan.MinSlotCount"/>) and every arity diagnostic read. So
    /// <c>Only(*xs)</c> accepts zero supplied slots while <c>Head(x, *rest)</c>,
    /// <c>Tail(*rest, z)</c>, <c>P((x, *rest))</c> and <c>Pair(x, y)</c> each require at
    /// least one. Lean: <c>ParameterPattern.minimumSuppliedSlots</c>.
    /// </summary>
    internal static int MinimumSuppliedSlots(IReadOnlyList<ParameterPattern> patterns)
        => PatternLevelArity.Of(patterns).Minimum;

    /// <summary>
    /// Whether an ORDINARY call supplying ZERO argument slots can bind a parameter-pattern
    /// list: its top level <see cref="PatternLevelArity.Accepts">accepts</see> zero supplied
    /// slots — no top-level pattern, or only a top-level collecting capture. This is the ONE
    /// zero-supply rule for a signature, read by BOTH halves of the language that must never
    /// disagree about it (Q-03, September 2026): the evaluator's zero-argument value demand and
    /// property-cache eligibility (<see cref="Evaluator.AcceptsZeroSuppliedArguments"/> for a
    /// user algorithm), and the front end's implicit-lifting decision
    /// (<see cref="CallableSignature.AcceptsZeroSuppliedArguments"/>, read by
    /// <see cref="ImplicitArgumentResolver"/>): a bare value reference to a callable this
    /// accepts is a cached property-style read, never a fresh forwarding call.
    /// Lean: <c>ParameterPattern.minimumSuppliedSlots … == 0</c>
    /// (<c>Algorithm.acceptsZeroSuppliedArguments</c>, <c>liftsBareValueReference</c>).
    /// </summary>
    internal static bool AcceptsZeroSuppliedSlots(IReadOnlyList<ParameterPattern> patterns)
        => PatternLevelArity.Of(patterns).Accepts(0);

    public static bool HasMultipleCollectingCapturesAtAnyLevel(IReadOnlyList<ParameterPattern> patterns)
        => MultipleCollectingAtAnyLevel(patterns, null);

    internal static bool MultipleCollectingAtAnyLevel(IReadOnlyList<ParameterPattern> patterns, ValidationWork? work)
    {
        // Iterative per-level scan: patterns are host-constructible to arbitrary
        // depth, and this public helper must not recurse on the caller's stack.
        // SHARED-DAG RULE (expand once): a level's verdict depends only on its items, so a
        // structural node shared along many paths is scanned once (reference identity, a set
        // allocated only when a structural pattern appears); the work is linear in the distinct
        // pattern nodes and a flat list of capture leaves allocates nothing.
        Stack<IReadOnlyList<ParameterPattern>>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        IReadOnlyList<ParameterPattern>? level = patterns;
        while (level is not null)
        {
            work?.Step();
            var collectingAtLevel = 0;
            for (var index = 0; index < level.Count; index++)
            {
                work?.Step();
                var pattern = level[index];
                if (pattern is CaptureParameterPattern { Kind: ParameterKind.Collecting })
                {
                    if (++collectingAtLevel > 1)
                        return true;
                }
                else if (StructuralItems(pattern) is { } groupItems
                    && (expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                {
                    (pending ??= new Stack<IReadOnlyList<ParameterPattern>>()).Push(groupItems);
                }
            }

            if (pending is null || !pending.TryPop(out level))
                return false;
        }

        return false;
    }

    /// <summary>
    /// Whether two capture occurrences of a pattern list share a name. SHARED-DAG RULE (visit at
    /// most twice, as <see cref="EnumerateCapturesAtMostTwicePerNode"/>): "repeated" needs only
    /// zero/one/many occurrences per name, so a host DAG is never expanded per path; a flat list of
    /// capture leaves skips the walk.
    /// </summary>
    public static bool HasRepeatedCaptureNames(IEnumerable<ParameterPattern> patterns)
    {
        var list = patterns as IReadOnlyList<ParameterPattern> ?? patterns.ToList();
        if (list.Count < 2 && (list.Count == 0 || list[0] is CaptureParameterPattern))
            return false;

        var seen = new HashSet<string>(StringComparer.Ordinal);
        if (IsFlatCaptureList(list, out _))
        {
            for (var index = 0; index < list.Count; index++)
            {
                if (!seen.Add(((CaptureParameterPattern)list[index]).Name))
                    return true;
            }

            return false;
        }

        foreach (var capture in EnumerateCapturesAtMostTwicePerNode(list, nestedOnly: false))
        {
            if (!seen.Add(capture.Name))
                return true;
        }

        return false;
    }

    /// <summary>
    /// Whether a name occurs more than once in a pattern list with at least one of its occurrences
    /// collecting. SHARED-DAG RULE (visit at most twice, as
    /// <see cref="EnumerateCapturesAtMostTwicePerNode"/>): each name is counted up to two
    /// occurrences with whether any occurrence collects, which is all the rule reads, so a host DAG
    /// is never expanded per path; a flat list without a collecting capture allocates nothing.
    /// </summary>
    public static bool HasRepeatedCaptureNameIncludingCollecting(IEnumerable<ParameterPattern> patterns)
        => RepeatedCaptureIncludingCollecting(patterns as IReadOnlyList<ParameterPattern> ?? patterns.ToList(), null);

    internal static bool RepeatedCaptureIncludingCollecting(IReadOnlyList<ParameterPattern> list, ValidationWork? work)
    {
        var flat = IsFlatCaptureList(list, out var flatHasCollecting, work);
        if (flat && (!flatHasCollecting || list.Count < 2))
            return false;

        var occurrences = new Dictionary<string, (int Count, bool Collecting)>(StringComparer.Ordinal);
        if (flat)
        {
            for (var index = 0; index < list.Count; index++)
            {
                work?.Step();
                Record(occurrences, ((CaptureParameterPattern)list[index]).Parameter);
            }
        }
        else
        {
            foreach (var capture in EnumerateCapturesAtMostTwicePerNode(list, nestedOnly: false, work))
                Record(occurrences, capture);
        }

        foreach (var (count, collecting) in occurrences.Values)
        {
            work?.Step();
            if (count > 1 && collecting)
                return true;
        }

        return false;

        static void Record(Dictionary<string, (int Count, bool Collecting)> occurrences, ParameterDeclaration capture)
        {
            var (count, collecting) = occurrences.GetValueOrDefault(capture.Name);
            occurrences[capture.Name] = (Math.Min(2, count + 1), collecting || capture.Kind == ParameterKind.Collecting);
        }
    }

    // Whether every item is a capture leaf, and whether one of them collects. Reads each item once.
    private static bool IsFlatCaptureList(IReadOnlyList<ParameterPattern> patterns, out bool hasCollecting, ValidationWork? work = null)
    {
        hasCollecting = false;
        for (var index = 0; index < patterns.Count; index++)
        {
            work?.Step();
            if (patterns[index] is not CaptureParameterPattern capture)
                return false;
            hasCollecting |= capture.Kind == ParameterKind.Collecting;
        }

        return true;
    }

    /// <summary>
    /// THE STRUCTURAL VALIDITY OF A SIGNATURE (X-02, September 30 2026): the first rule a
    /// parameter-pattern list breaks as a callable signature, or <c>null</c> for a valid one. The
    /// rules are exactly the ones a WRITTEN parameter list is held to — the parser reports each for a
    /// written head (<see cref="DiagnosticCode.SingletonSequencePattern"/>, and
    /// <see cref="DiagnosticCode.InvalidCollectingBinding"/> for the two collector rules) — and an
    /// INFERRED signature satisfies them too: formula lifting reports a violation where it would
    /// synthesize one (<see cref="ImplicitArgumentResolver"/>), never manufacturing a contract no
    /// source may declare. Checked in the parser's order:
    /// <list type="number">
    ///   <item>no one-item SEQUENCE pattern at any depth (<see cref="HasSingletonSequenceGroup"/>);</item>
    ///   <item>at most ONE collecting capture per pattern level
    ///   (<see cref="HasMultipleCollectingCapturesAtAnyLevel"/>): the binder allocates a level's
    ///   supply around one movable collector, so a second one leaves the allocation undefined;</item>
    ///   <item>no repeated name that includes a collecting binding
    ///   (<see cref="HasRepeatedCaptureNameIncludingCollecting"/>).</item>
    /// </list>
    /// A shared implicit-signature template answers from its facts, computed once (FE-3).
    /// Lean: <c>ParameterPattern.signatureViolation?</c>.
    /// </summary>
    internal static ParameterSignatureViolation? FindSignatureViolation(IReadOnlyList<ParameterPattern> patterns, ValidationWork? work = null)
        => patterns is ImplicitSignatureTemplate template
            ? template.GetSignatureViolation(work)
            : SignatureViolationOf(
                FindSingletonSequenceGroup(patterns, work) is not null,
                MultipleCollectingAtAnyLevel(patterns, work),
                RepeatedCaptureIncludingCollecting(patterns, work));

    /// <summary>The first violated rule of <see cref="FindSignatureViolation"/>, from its three facts in rule order.</summary>
    internal static ParameterSignatureViolation? SignatureViolationOf(
        bool singletonSequenceGroup,
        bool multipleCollectingAtOneLevel,
        bool repeatedNameIncludesCollecting)
        => singletonSequenceGroup ? ParameterSignatureViolation.SingletonSequencePattern
            : multipleCollectingAtOneLevel ? ParameterSignatureViolation.MultipleCollectingAtOneLevel
            : repeatedNameIncludesCollecting ? ParameterSignatureViolation.RepeatedNameIncludesCollecting
            : null;

    /// <summary>
    /// THE META PLACEMENT RULE (CallReference S1, October 2026): the first META capture of
    /// <paramref name="patterns"/> that is misplaced — one inside a sequence, list or unpacking
    /// pattern, or a top-level one whose name occurs more than once in the list — or <c>null</c>
    /// for a valid list. A META capture is fixed by construction (<see cref="ParameterKind.Meta"/>
    /// is not collecting). Clause families carry no META at all: the parser and the pre-evaluation
    /// preflight reject a META clause binder. Lean: <c>ParameterPattern.metaViolation?</c>.
    /// </summary>
    internal static ParameterDeclaration? FindMetaViolation(IReadOnlyList<ParameterPattern> patterns, ValidationWork? work = null)
    {
        if (!HasMetaCapture(patterns, work))
            return null;

        // A META capture nested in a structural pattern is misplaced wherever it stands.
        foreach (var nested in EnumerateCapturesAtMostTwicePerNode(patterns, nestedOnly: true, work))
        {
            work?.Step();
            if (nested.Kind == ParameterKind.Meta)
                return nested;
        }

        // A top-level META capture whose name the list binds more than once.
        var occurrences = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var capture in EnumerateCapturesAtMostTwicePerNode(patterns, nestedOnly: false, work))
            occurrences[capture.Name] = Math.Min(2, occurrences.GetValueOrDefault(capture.Name) + 1);
        foreach (var pattern in patterns)
        {
            work?.Step();
            if (pattern is CaptureParameterPattern { Kind: ParameterKind.Meta } meta && occurrences[meta.Name] > 1)
                return meta.Parameter;
        }

        return null;
    }

    // META validity and the repeated-name rules need only zero/one/many occurrences, never the
    // expanded capture list. SHARED-DAG RULE (visit at most twice): a node is visited
    // min(2, paths to it) times, so each name keeps min(2, its occurrences). Visit a shared node at most twice so repeated bindings remain repeated while a small
    // host DAG cannot expand to exponentially many paths. Nested-only roots omit top-level
    // captures, preserving the rule's first nested-META rejection before duplicate names.
    private static IEnumerable<ParameterDeclaration> EnumerateCapturesAtMostTwicePerNode(
        IReadOnlyList<ParameterPattern> patterns, bool nestedOnly, ValidationWork? work = null)
    {
        var pending = new Stack<ParameterPattern>();
        var visits = new Dictionary<ParameterPattern, int>(ReferenceEqualityComparer.Instance);
        for (var index = patterns.Count - 1; index >= 0; index--)
        {
            work?.Step();
            var pattern = patterns[index];
            if (!nestedOnly || StructuralItems(pattern) is not null)
                pending.Push(pattern);
        }
        while (pending.TryPop(out var pattern))
        {
            work?.Step();
            var count = visits.GetValueOrDefault(pattern);
            if (count == 2) continue;
            visits[pattern] = count + 1;
            if (StructuralItems(pattern) is { } items)
                PushItems(pending, items, work);
            else
                yield return ((CaptureParameterPattern)pattern).Parameter;
        }
    }

    /// <summary>
    /// Whether a META capture occurs anywhere in <paramref name="patterns"/>, at any depth. Allocation-free
    /// for a flat list of capture leaves (the pre-evaluation validation reads it once per signature of
    /// every run); a structural pattern is walked with an explicit stack.
    /// </summary>
    internal static bool HasMetaCapture(IReadOnlyList<ParameterPattern> patterns, ValidationWork? work = null)
    {
        Stack<ParameterPattern>? pending = null;
        HashSet<ParameterPattern>? expanded = null;
        for (var index = 0; index < patterns.Count; index++)
        {
            work?.Step();
            switch (patterns[index])
            {
                case CaptureParameterPattern { Kind: ParameterKind.Meta }:
                    return true;
                case CaptureParameterPattern:
                    continue;
                default:
                    (pending ??= new Stack<ParameterPattern>()).Push(patterns[index]);
                    break;
            }
        }

        while (pending is { Count: > 0 })
        {
            work?.Step();
            var pattern = pending.Pop();
            if (pattern is CaptureParameterPattern { Kind: ParameterKind.Meta })
                return true;
            if (StructuralItems(pattern) is { } items
                && (expanded ??= new HashSet<ParameterPattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                PushItems(pending, items, work);
        }

        return false;
    }

    /// <summary>
    /// The recovery shape of a signature with several collecting captures at one level — the
    /// parameter-pattern twin of the parser's recovery for a written head: the first collecting
    /// capture of every level is kept and every later one becomes an ordinary fixed capture (its
    /// collect marker dropped), so no recovered tree carries a signature the binding plans behind
    /// evaluation and editor signatures refuse. Applied only AFTER the violation was reported: it is
    /// error recovery, never a meaning of the program. The same list instance when nothing changes.
    /// </summary>
    /// <remarks>
    /// SHARED-DAG RULE (map each node once, keep sharing): a structural group starts a fresh level,
    /// so its recovery depends on the group alone. A call-local reference-identity memo maps each
    /// shared group once and reuses the one recovered group at every path that reaches it, so a
    /// host-built signature sharing groups is rewritten linearly in its distinct pattern nodes and
    /// the recovered signature shares exactly where the input did. For a tree the memo is never
    /// hit and the result is the plain recursive rewrite. Nothing is attached to a pattern.
    /// </remarks>
    internal static IReadOnlyList<ParameterPattern> KeepFirstCollectingCapturePerLevel(IReadOnlyList<ParameterPattern> patterns)
    {
        Dictionary<ParameterPattern, ParameterPattern>? recoveredGroups = null;
        return KeepFirstCollectingCapturePerLevelMemoized(patterns, ref recoveredGroups);
    }

    private static IReadOnlyList<ParameterPattern> KeepFirstCollectingCapturePerLevelMemoized(
        IReadOnlyList<ParameterPattern> patterns,
        ref Dictionary<ParameterPattern, ParameterPattern>? recoveredGroups)
    {
        List<ParameterPattern>? kept = null;
        var levelHasCollecting = false;
        for (var index = 0; index < patterns.Count; index++)
        {
            var pattern = patterns[index];
            var recovered = pattern switch
            {
                CaptureParameterPattern { Kind: ParameterKind.Collecting } collecting when levelHasCollecting
                    => new CaptureParameterPattern(collecting.Parameter.WithKindOf(ParameterKind.Normal)),
                CaptureParameterPattern => pattern,
                _ => KeepFirstCollectingCapturePerGroupLevel(pattern, ref recoveredGroups),
            };
            levelHasCollecting |= pattern is CaptureParameterPattern { Kind: ParameterKind.Collecting };
            if (kept is null && !ReferenceEquals(recovered, pattern))
                kept = [.. patterns.Take(index)];
            kept?.Add(recovered);
        }

        return kept ?? patterns;

        static ParameterPattern KeepFirstCollectingCapturePerGroupLevel(
            ParameterPattern group,
            ref Dictionary<ParameterPattern, ParameterPattern>? recoveredGroups)
        {
            if (recoveredGroups?.TryGetValue(group, out var known) == true)
                return known;
            var items = StructuralItems(group)!;
            var recoveredItems = KeepFirstCollectingCapturePerLevelMemoized(items, ref recoveredGroups);
            var recovered = ReferenceEquals(recoveredItems, items) ? group : WithStructuralItems(group, recoveredItems);
            (recoveredGroups ??= new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance))[group] = recovered;
            return recovered;
        }
    }
}

/// <summary>
/// The source of a written structural parameter group (<see cref="SequenceValueParameterPattern"/>,
/// <see cref="ListValueParameterPattern"/>). <see cref="OriginSpan"/> is the exact extent of the group
/// as written, delimiters included. <see cref="IsFiltered"/> marks a group derived from that written
/// group by dropping content (lifting drops a capture an earlier one binds, a branch head's literal
/// has no binder): the origin stays true, but nobody wrote this pattern there, so
/// <see cref="WrittenSpan"/> is null. A group no parser wrote has no source at all, and an
/// <see cref="UnpackingParameterPattern"/> has no delimiters to have one. Diagnostic and tooling
/// metadata with no Lean counterpart: it never takes part in binding, identity, equality or display.
/// </summary>
internal readonly record struct PatternGroupSource(SourceSpan OriginSpan, bool IsFiltered = false)
{
    /// <summary>The exact location of this very pattern, or null for a filtered group.</summary>
    public SourceSpan? WrittenSpan => IsFiltered ? null : OriginSpan;

    /// <summary>The source of a group holding exactly what is written at <paramref name="span"/>, if anything is.</summary>
    public static PatternGroupSource? Written(SourceSpan? span) => span is { } written ? new(written) : null;
}

/// <summary>
/// A capture leaf: binds ONE name (Lean: <c>ParameterPattern.capture : CallableParameter →
/// ParameterPattern</c>). The leaf HOLDS its <see cref="Parameter"/> declaration — name, span,
/// kind, collect-marker span, and the diagnostic provenance note — so flattening a pattern
/// list into declarations (<see cref="ParameterPattern.Captures"/>,
/// <see cref="Algorithm.User.Parameters"/>) returns the stored declarations instead of
/// allocating copies, and a user algorithm's flat parameter view is a projection of its
/// stored patterns with no second parameter channel. Structural equality, hashing, and
/// printing are those of the held declaration.
/// </summary>
public sealed record CaptureParameterPattern(ParameterDeclaration Parameter) : ParameterPattern
{
    /// <summary>A normal or collecting capture of <paramref name="Name"/>, holding a fresh declaration.</summary>
    public CaptureParameterPattern(string Name, SourceSpan? Span = null, ParameterKind Kind = ParameterKind.Normal)
        : this(new ParameterDeclaration(Name, Span, Kind))
    {
    }

    public string Name => Parameter.Name;

    public SourceSpan? Span => Parameter.Span;

    public ParameterKind Kind => Parameter.Kind;

    /// <summary>Exact span of the source prefix <c>*</c> collect marker, when source-backed.</summary>
    public SourceSpan? CollectMarkerSpan
    {
        get => Parameter.CollectMarkerSpan;
        init => Parameter = Parameter with { CollectMarkerSpan = value };
    }

    /// <summary>
    /// Diagnostic-only provenance when this capture was inferred from an
    /// unresolved identifier; see <see cref="ParameterDeclaration.InferredProvenance"/>.
    /// The inferred capture is the note's FIRST carrier
    /// (<see cref="Algorithm.MergeParameterPatterns"/>), and implicit argument
    /// resolution lifts this very record into every transitive caller's
    /// signature, so the callers share the note by construction.
    /// </summary>
    internal ImplicitParameterProvenance? InferredProvenance
    {
        get => Parameter.InferredProvenance;
        init => Parameter = Parameter with { InferredProvenance = value };
    }

    public override string DisplayName => Parameter.DisplayName;

    public override IReadOnlyList<ParameterDeclaration> Captures => [Parameter];
}

/// <summary>
/// A SEQUENCE structural pattern <c>(p1, …, pn)</c> (Lean: <c>ParameterPattern.sequenceValue</c>):
/// consumes ONE supplied slot and binds its items against that slot's value only when it is a
/// SEQUENCE value — a list or a scalar is the pattern's kind mismatch, never an opened list and
/// never a one-item supply. <c>()</c> matches the empty sequence; a pattern of exactly one
/// non-collecting item is invalid (<see cref="ParameterPattern.IsSingletonSequenceItems"/>),
/// while the collector-only <c>(*xs)</c> is valid.
/// </summary>
public sealed record SequenceValueParameterPattern(IReadOnlyList<ParameterPattern> Items)
    : ParameterPattern
{
    private readonly RuntimeStateSlot<PatternGroupSource?> _source;

    /// <summary>Where this group is written, or null for a host-built, generated or imported group.</summary>
    internal PatternGroupSource? Source
    {
        get => _source.Value;
        init => _source = new(value);
    }

    /// <summary>The written form <c>(p1, …, pn)</c>, rendered without recursion (<see cref="ParameterPattern.StructuralDisplayName"/>).</summary>
    public override string DisplayName => StructuralDisplayName(this);

    /// <summary>
    /// Left-to-right depth-first capture flatten of <see cref="Items"/>
    /// (<see cref="ParameterPattern.FlattenCaptures"/>): the declarations the nested capture
    /// leaves hold, in written order, duplicates included.
    /// </summary>
    public override IReadOnlyList<ParameterDeclaration> Captures => FlattenCaptures(Items);
}

/// <summary>
/// A LIST structural pattern <c>[p1, …, pn]</c> (Lean: <c>ParameterPattern.listValue</c>):
/// consumes ONE supplied slot and binds its items against that slot's value only when it is a
/// LIST value — a sequence or a scalar is the pattern's kind mismatch. Lists keep every
/// cardinality, so <c>[]</c>, <c>[x]</c> and <c>[x, *rest]</c> match lists of zero, one and
/// at least one element; <c>[x]</c> is the one-element structural pattern.
/// </summary>
public sealed record ListValueParameterPattern(IReadOnlyList<ParameterPattern> Items)
    : ParameterPattern
{
    private readonly RuntimeStateSlot<PatternGroupSource?> _source;

    /// <summary>Where this group is written, or null for a host-built, generated or imported group.</summary>
    internal PatternGroupSource? Source
    {
        get => _source.Value;
        init => _source = new(value);
    }

    /// <summary>The written form <c>[p1, …, pn]</c>, rendered without recursion (<see cref="ParameterPattern.StructuralDisplayName"/>).</summary>
    public override string DisplayName => StructuralDisplayName(this);

    /// <summary>
    /// Left-to-right depth-first capture flatten of <see cref="Items"/>
    /// (<see cref="ParameterPattern.FlattenCaptures"/>).
    /// </summary>
    public override IReadOnlyList<ParameterDeclaration> Captures => FlattenCaptures(Items);
}

/// <summary>
/// The UNPACKING RECEIVER of assignment deconstruction (Lean: <c>ParameterPattern.unpacking</c>):
/// never written — the front end elaborates <c>x, *rest, z = RHS</c> into one per-target helper
/// whose single parameter pattern is this receiver over the written targets, applied to the
/// hoisted right-hand side. It consumes ONE supplied slot, demands its VALUE like any pattern
/// that opens a value (a slot without one fails with its own recorded outcome, so a right-hand
/// side without output is that missing output — never a spread failure), and binds
/// <see cref="Items"/> against the value's ONE-LEVEL items (the spread view, Lean <c>Result.spreadItems</c>):
/// a sequence or a list opens one level and any other value is one item, so
/// <c>x, y, z = A</c> splits a stored sequence or list and <c>x, *rest = 1</c> binds
/// <c>rest = []</c>. It has no delimiter that could select a value kind, so it opens both
/// kinds alike — the written structural patterns (<see cref="SequenceValueParameterPattern"/>,
/// <see cref="ListValueParameterPattern"/>) never do. Its display is the written target list.
/// </summary>
public sealed record UnpackingParameterPattern(IReadOnlyList<ParameterPattern> Items)
    : ParameterPattern
{
    /// <summary>The written target list <c>p1, …, pn</c>, rendered without recursion (<see cref="ParameterPattern.StructuralDisplayName"/>).</summary>
    public override string DisplayName => StructuralDisplayName(this);

    /// <summary>
    /// Left-to-right depth-first capture flatten of <see cref="Items"/>
    /// (<see cref="ParameterPattern.FlattenCaptures"/>).
    /// </summary>
    public override IReadOnlyList<ParameterDeclaration> Captures => FlattenCaptures(Items);
}

// ── Expressions (Lean: Expr) ────────────────────────────────────────────────

/// <summary>
/// The KatLang expression hierarchy: a C# <c>closed</c> record whose direct
/// descendants are exactly the sealed nested records below, mirroring the Lean
/// <c>Expr</c> forms plus front-end/native-only forms. Because the hierarchy is closed, a switch
/// expression that handles every nested variant is compiler-exhaustive with no
/// catch-all arm, and adding a variant is a compile error at every such dispatch
/// until the new case is decided (<c>CS8509</c> is an error in this project).
/// Variants are kept nested here by repository convention. The private parameterless
/// constructor does not prevent same-assembly derivation through the synthesized
/// protected copy constructor; <c>closed</c> prevents derivation from other assemblies.
/// </summary>
public closed record Expr
{
    /// <summary>Source location of this expression, populated by the parser.</summary>
    public SourceSpan? Span { get; init; }

    private Expr() { }

    // ── Native record equality over record-valued fields (RecordGraphEquality) ──
    // A variant that holds an expression or an algorithm describes its fields through the five
    // members below and declares Equals(T) and GetHashCode() over the iterative walk: synthesized
    // record equality would recurse once per level of a host-built chain. Every other variant
    // keeps its synthesized members, which are shallow. Field order is declaration order, exactly
    // as the compiler compares and hashes. NativeRecordEqualityTests holds each of these records to
    // the synthesized contract field by field (it reads the fields from metadata), so a field
    // added to one of them and left out of its members below fails there.

    /// <summary>The number of this record's own record-valued fields (0 for a variant with none).</summary>
    internal int RecordChildCount() => this switch
    {
        Unary or Comparison or Index or SequenceSpread or Grace or AlgorithmExpr or Call => 1,
        Binary or SequenceConstruct or DotCall => 2,
        Param or Num or StringLiteral or BoolLiteral or EmptySequence
            or ListLiteral or Resolve or Capture or NativeCall => 0,
    };

    /// <summary>The record-valued field at <paramref name="index"/>, in declaration order; possibly null.</summary>
    internal virtual object? RecordChild(int index) => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>
    /// Whether one segment of this record's fields equals <paramref name="other"/>'s, a record of the
    /// same variant: segment 0 is the base record's part and the fields declared before the first
    /// record-valued field, segment <c>i</c> the fields declared after record-valued field
    /// <c>i - 1</c> and before the next.
    /// </summary>
    internal virtual bool RecordFieldsEqual(Expr other, int segment) => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>The synthesized hash over segment 0: the base record's part and the fields before the first record-valued field.</summary>
    internal virtual int RecordHashStart() => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>
    /// <paramref name="hash"/> with record-valued field <paramref name="index"/>'s completed
    /// <paramref name="childHash"/> folded in, and then the fields of the segment that follows it.
    /// </summary>
    internal virtual int RecordHashAfterChild(int index, int hash, int childHash)
        => RecordGraphEquality.CombineChild(hash, childHash);

    /// <summary>Refers to a parameter declared in the enclosing algorithm.</summary>
    public sealed record Param(string Name) : Expr;

    /// <summary>Numeric literal.</summary>
    public sealed record Num(Decimal128 Value) : Expr;

    /// <summary>String literal. Evaluates to <c>Result.Str</c> (first-class string value).
    /// Also used for compile-time directives (e.g. load URLs) which are eliminated by elaboration.</summary>
    public sealed record StringLiteral(string Value) : Expr
    {
        // A lexer-rejected token keeps its text for editor recovery, but that text is not
        // a source-authorized module target. Copies preserve this provenance without
        // making it part of the literal's structural equality or public AST surface.
        private readonly RuntimeStateSlot<bool> _isRecoveryLiteral;

        internal bool IsRecoveryLiteral
        {
            get => _isRecoveryLiteral.Value;
            init => _isRecoveryLiteral = new(value);
        }
    }

    /// <summary>
    /// The reserved Boolean literal <c>true</c> / <c>false</c>. Evaluates to
    /// <see cref="Result.Bool"/>. The literals are lexer keywords, never identifiers, so
    /// they can be neither declared nor shadowed and never become implicit parameters.
    /// Lean: <c>Expr.boolLiteral</c>.
    /// </summary>
    public sealed record BoolLiteral(bool Value) : Expr;

    /// <summary>Numeric negation or Boolean negation.</summary>
    public sealed record Unary(UnaryOp Op, Expr Operand) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Operand"/>.</summary>
        public bool Equals(Unary? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Operand;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment != 0 || (base.Equals(other) && RecordGraphEquality.FieldEquals(Op, ((Unary)other).Op));

        internal override int RecordHashStart() => RecordGraphEquality.Combine(base.GetHashCode(), Op);
    }

    /// <summary>Binary arithmetic or logical expression (never a comparison — see <see cref="Comparison"/>).</summary>
    public sealed record Binary(BinaryOp Op, Expr Left, Expr Right) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on the operands.</summary>
        public bool Equals(Binary? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => index == 0 ? Left : Right;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment != 0 || (base.Equals(other) && RecordGraphEquality.FieldEquals(Op, ((Binary)other).Op));

        internal override int RecordHashStart() => RecordGraphEquality.Combine(base.GetHashCode(), Op);
    }

    /// <summary>
    /// A COMPARISON CHAIN: <c>First op1 x1 op2 x2 …</c>, the ONE representation of
    /// every comparison, whether it has one link (<c>a &lt; b</c>) or many
    /// (<c>a &lt; b &lt;= c == d != e</c>). Unparenthesized comparison operators at one
    /// syntactic level form one chain; a parenthesized comparison is an ordinary
    /// operand (<c>(a &lt; b) == c</c> is a one-link chain whose first operand is a
    /// chain). Each link compares the PREVIOUS operand with its own — adjacent-pair
    /// semantics, so <c>1 != 2 != 1</c> is <c>1 != 2</c> and <c>2 != 1</c> — and the
    /// chain is <c>true</c> iff every link holds. Evaluation is incremental and left to
    /// right: every operand is evaluated EXACTLY ONCE (the previous operand's VALUE is
    /// reused, never its expression), each link is compared as soon as its operand is
    /// available, a <c>false</c> link never stops the chain (a chain is eager, unlike
    /// <c>and</c> / <c>or</c>, so a later invalid comparison is still reported), and an
    /// error terminates it (later operands are not evaluated). A host-built chain with no
    /// links evaluates its first operand and is <c>true</c>. Lean: <c>Expr.comparison</c>.
    /// </summary>
    public sealed record Comparison(Expr First, IReadOnlyList<ComparisonLink> Links) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="First"/>; <see cref="Links"/> compares as a list.</summary>
        public bool Equals(Comparison? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => First;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment == 0 ? base.Equals(other) : RecordGraphEquality.FieldEquals(Links, ((Comparison)other).Links);

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
            => RecordGraphEquality.Combine(RecordGraphEquality.CombineChild(hash, childHash), Links);
    }

    /// <summary>
    /// VARIADIC POSTFIX SELECTION <c>Target[s1, ..., sn]</c> (October 2026; the retired colon form
    /// <c>Target:s</c> is no longer syntax). <see cref="Selectors"/> is an ordinary written expression
    /// list — zero, one, or several slots, explicit spread slots included — over the receiver
    /// <see cref="Target"/>. PARENTHESES INVOKE A COMPUTATION; POSTFIX BRACKETS SELECT FROM A VALUE;
    /// selection never changes how its receiver obtains that value. Evaluation: the receiver is
    /// demanded ONCE through its ordinary value path (a cached property read for <c>Data</c>, one
    /// fresh call for <c>Data()</c>), even when no selector is supplied; the selector supply is formed
    /// like a call's (explicit spreads run during formation, ordinary selectors stay unevaluated);
    /// each supplied selector is then demanded, validated and selected LEFT TO RIGHT against the
    /// receiver's immediate positional view (the view <c>count</c>, <c>first</c> and <c>last</c>
    /// read), the first failure ending the selection; the selected values are captured by ordinary
    /// normalization of the result grouping — zero selections are <c>()</c>, one is the selected
    /// value itself, several are ONE sequence of the selected values kept whole (selection is a
    /// value boundary: a selected value is never opened; <c>*</c> opens it). A selection has no
    /// callable identity. Lean: <c>Expr.index</c>.
    /// </summary>
    public sealed record Index(Expr Target, OutputBundle Selectors) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Target"/>.</summary>
        public bool Equals(Index? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Target;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment == 0 ? base.Equals(other) : RecordGraphEquality.FieldEquals(Selectors, ((Index)other).Selectors);

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
            => RecordGraphEquality.Combine(RecordGraphEquality.CombineChild(hash, childHash), Selectors);
    }

    /// <summary>
    /// INTERNAL sequence-join node retained for semantic AST compatibility
    /// with the Lean model. Surface spreading is the attached postfix
    /// spread marker <c>expr*</c> (<see cref="SequenceSpread"/>), never
    /// this node.
    ///
    /// This is NOT the AST representation of written sequence-value syntax:
    /// the parser and all production transformations have ZERO ORIGIN SITES
    /// for it — surviving parenthesized lists parse to <see cref="Capture"/>
    /// and <c>()</c> to <see cref="EmptySequence"/>; elaboration visitors may REBUILD an
    /// existing node but cannot introduce one into an AST that did not
    /// already contain it. This public constructor (with the public
    /// <c>Evaluator.Run(Expr)</c>) is the intentional EXTERNAL origin
    /// mechanism. Its value evaluation DROPS <c>()</c> leaves (join
    /// semantics: an empty contribution adds no items), which written
    /// parentheses never do, so routing surface syntax through this node
    /// would silently violate the visible-empty rule. A spread leaf contributes
    /// exactly its spread items (one boundary per written star, like a spread
    /// row of a written capture);
    /// <c>SequenceConstructContainmentTests</c> and the semantic explorer's
    /// internal-node cases enforce that surface syntax and elaboration keep
    /// zero origin sites and that its semantics stay pinned and Lean-aligned.
    /// Lean: <c>Expr.sequenceConstruct</c>.
    /// </summary>
    public sealed record SequenceConstruct(Expr Left, Expr Right) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on the two sides.</summary>
        public bool Equals(SequenceConstruct? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => index == 0 ? Left : Right;

        internal override bool RecordFieldsEqual(Expr other, int segment) => segment != 0 || base.Equals(other);

        internal override int RecordHashStart() => base.GetHashCode();
    }

    /// <summary>
    /// Empty sequence value <c>()</c>. Repeated ordinary parentheses around the
    /// empty sequence are useful-structure normalized back to <c>()</c>.
    /// Lean: <c>emptySequence : Nat -> Expr</c>.
    /// </summary>
    public sealed record EmptySequence(int Depth) : Expr;

    /// <summary>
    /// Spread expression. The one surface spelling — the postfix spread
    /// marker <c>operand*</c>, a star directly attached to a completed
    /// expression — lowers to this ONE node at parse time, so there is a
    /// single evaluation path and the spelling never crosses an ordinary
    /// call/property value boundary. <c>SequenceSpread(operand)</c> evaluates
    /// its operand exactly once and contributes the operand's item view to the
    /// surrounding item supply; it does not return or materialize a sequence
    /// or list itself (the receiver decides what the supplied items become).
    /// The fluent dot continuation <c>operand*.Target(...)</c> lowers to the
    /// ordinary lexical call <c>Target(operand*, ...)</c> at parse time, so a
    /// spread node itself never appears as a dot-call target.
    /// Lean: <c>sequenceSpread : Expr → Expr</c>.
    /// </summary>
    public sealed record SequenceSpread(Expr Operand) : Expr
    {
        /// <summary>
        /// Exact span of the source postfix <c>*</c> spread-marker token when
        /// the parser has source information for it. Chained spreads carry
        /// one distinct marker span per written star. Synthetic spreads
        /// (e.g. collecting-parameter forwarding) stay spanless.
        /// </summary>
        public SourceSpan? SpreadMarkerSpan { get; init; }

        private readonly RuntimeStateSlot<OutputSpreadMarker?> _insertedFor;

        /// <summary>
        /// The output-spreading marker of the declaration a call to which the FRONT END spread here
        /// (declaration-level output spreading, <c>A(x, y)* = …</c>): implicit-argument resolution
        /// inserts this node around an eligible call to a marked declaration exactly where a written
        /// <c>*</c> would stand, parameter detection inserts it around a written marked call that is
        /// the receiver of an extension edge when it lowers the edge to the call <c>F(R*, args)</c>
        /// (where the inferred names are ordered), and no other producer sets it. Null for every written spread and for
        /// every other synthetic one. Evaluation never reads it to decide anything: the inserted node
        /// IS the written spread, and only the C# diagnostics name the declaration that put it there.
        /// Equality-transparent (<see cref="RuntimeStateSlot{T}"/>), not a child, and not encoded for
        /// Lean, which sees the inserted spread as an ordinary <c>.sequenceSpread</c>.
        /// </summary>
        internal OutputSpreadMarker? InsertedFor
        {
            get => _insertedFor.Value;
            init => _insertedFor = new(value);
        }

        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Operand"/>.</summary>
        public bool Equals(SequenceSpread? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Operand;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment == 0
                ? base.Equals(other)
                : RecordGraphEquality.FieldEquals(SpreadMarkerSpan, ((SequenceSpread)other).SpreadMarkerSpan)
                    && RecordGraphEquality.FieldEquals(_insertedFor, ((SequenceSpread)other)._insertedFor);

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
            => RecordGraphEquality.Combine(
                RecordGraphEquality.Combine(RecordGraphEquality.CombineChild(hash, childHash), SpreadMarkerSpan),
                _insertedFor);
    }

    /// <summary>
    /// Surface list literal <c>[e1, ..., en]</c>. Evaluates to exactly ONE
    /// list value (<see cref="Result.ListValue"/>). The
    /// element slots form a transparent <see cref="OutputBundle"/> — the same
    /// expression-list body language as written parentheses (an explicit
    /// spread slot opens its operand's immediate items, a non-spread <c>()</c>
    /// slot stays one visible element; free identifiers belong to the
    /// enclosing algorithm) — but the LIST RECEIVER collects the elements
    /// EXACTLY: no singleton erasure and no empty-nesting collapse, so
    /// <c>[7]</c>, <c>[[7]]</c>, and <c>[]</c> are all distinct values.
    /// Lean: <c>listLiteral : OutputBundle → Expr</c>.
    /// </summary>
    public sealed record ListLiteral(OutputBundle Items) : Expr;

    /// <summary>Resolves a named algorithm by lexical lookup.</summary>
    public sealed record Resolve(string Name) : Expr
    {
        private readonly RuntimeStateSlot<ClosedListForwardingGap?> _forwardingGap;

        /// <summary>
        /// Diagnostic-only: set by implicit-argument resolution on a bare VALUE-role reference that a CLOSED parameter
        /// list leaves unlifted because it cannot supply every name the callee requires
        /// (<see cref="ClosedListForwardingGap"/>); <c>null</c> on every other reference, on a raw parser tree and on a
        /// host-built one. The reference resolves and evaluates exactly like any other: only the rejection of its own
        /// zero-argument value demand reads the note. Carried in an equality-transparent slot, like
        /// <see cref="DotCall.InferredFallbackProvenance"/>. Copies keep the evidence for the recorded name.
        /// A host can use <c>with</c> to change <see cref="Name"/>, in which case the evidence no longer applies.
        /// Record equality, hashing, printing and the Lean encoding ignore the slot.
        /// </summary>
        internal ClosedListForwardingGap? ForwardingGap
        {
            get => _forwardingGap.Value is { } gap && gap.ReadName == Name ? gap : null;
            init => _forwardingGap = new(value);
        }
    }

    /// <summary>
    /// Dot-call syntax. <c>DotCall(a, "f", args?)</c> represents <c>a.f</c> or <c>a.f(args)</c>
    /// with smart resolution: property access when f has 0 params, otherwise call with receiver.
    /// <c>Args</c> is an ordered <see cref="OutputBundle"/> of the original written
    /// argument expressions, evaluated transparently in the caller's lexical
    /// context. <c>null</c> means NO argument-list syntax (property-style access
    /// <c>a.f</c>); <see cref="OutputBundle.Empty"/> means an explicit empty
    /// list (<c>a.f()</c>) — the two remain distinct.
    /// <para><b>Resolution:</b> a dot edge tries structural member lookup on
    /// the resolved receiver first and uses the lexical fallback only on a
    /// structural miss. Written Grace composes with this ordinary edge:
    /// <c>a~.f</c> carries postfix Grace on the receiver occurrence, while
    /// <c>a.~f</c> carries prefix Grace on the fallback/name occurrence.
    /// Parameter detection consumes either annotation; Grace changes inferred
    /// parameter ORDER only and never selects a different resolution.</para>
    /// <para><b>Lexical fallback identity:</b> <see cref="LexicalFallback"/>
    /// carries the member's lexical-fallback callee as an ordinary
    /// elaboratable name expression — <see cref="Expr.Resolve"/>, or
    /// <see cref="Expr.Param"/> once front-end elaboration decides the name is
    /// a parameter reference — so every runtime consumer CONSUMES the
    /// front-end's Param-vs-Resolve decision instead of reconstructing it.
    /// <c>null</c> means the unelaborated default <c>Resolve(Name)</c>
    /// (host-built trees keep plain lexical-fallback semantics). Elaborated
    /// producers must store only Resolve/Param nodes here; a raw
    /// parser tree may temporarily store the documented Grace wrapper, and any
    /// other expression is outside the elaborated contract (host-built
    /// defensive evaluation still follows that expression's ordinary
    /// <c>ResolveAlg</c> behavior).</para>
    /// Lean: <c>dotMember : Expr → Ident → Expr → Option OutputBundle → Expr</c>
    /// (with <c>Expr.dotCall</c> kept as the ordinary/lexical smart constructor).
    /// </summary>
    public sealed record DotCall(Expr Target, string Name, OutputBundle? Args = null) : Expr
    {
        private readonly RuntimeStateSlot<ImplicitParameterProvenance?> _inferredFallbackProvenance;

        /// <summary>
        /// Exact span of the member identifier to the right of the dot when the
        /// parser has source information for it.
        /// </summary>
        public SourceSpan? MemberSpan { get; init; }

        /// <summary>
        /// The member's lexical-fallback callee identity as an ordinary name
        /// expression (<see cref="Expr.Resolve"/> or <see cref="Expr.Param"/>),
        /// decided once by front-end elaboration. A raw parser tree may temporarily
        /// carry <see cref="Expr.Grace"/> around its Resolve when prefix Grace is
        /// written on the member occurrence (<c>a.~f</c>); elaboration consumes
        /// that wrapper. <c>null</c> means the unelaborated default
        /// <c>Resolve(Name)</c>.
        /// </summary>
        public Expr? LexicalFallback { get; init; }

        /// <summary>
        /// The effective lexical-fallback callee: the stored elaborated
        /// identity, or the unelaborated default <c>Resolve(Name)</c> spanned
        /// at the member identifier.
        /// </summary>
        public Expr EffectiveLexicalFallback
            => LexicalFallback ?? new Resolve(Name) { Span = MemberSpan };

        /// <summary>
        /// The front end's SCOPE-AWARE verdict on whether the receiver's structural
        /// lookup MISSES (<see cref="LexicalFallbackSelection"/>: NEVER — a declared
        /// member, a branch-only member or a statically failing receiver is selected;
        /// MUST — a certain miss; MAY — the runtime receiver decides), stamped by
        /// parameter detection from the receiver's elaborated static structural-member
        /// provider (<see cref="AstHelpers.GetStructuralMissSelection"/>) — the same
        /// classification implicit-signature inference acts on — and refined from MAY to
        /// MUST by implicit-argument resolution where that decides a lift and the receiver
        /// as it PROCESSED it certainly lacks the member (M4★: a link body that keeps an
        /// input, a navigated body whose head is its own input; never to NEVER). On a miss the edge takes
        /// its miss route: the lexical fallback, or for an edge spelled <c>string</c> the
        /// intrinsic, so for every other edge this IS the fallback's selection, and every
        /// pass reads the edge's route from it (the formula-lifting roles; the sibling
        /// order, which for a MAY resolution may refine also records what a certain miss
        /// reads; exposure through <see cref="AstHelpers.LexicalFallbackMayBeSelected"/>,
        /// which charges a fallback that names an enclosing owner's parameter exactly when
        /// the runtime may take it). After resolution the verdict is final: selection never
        /// depends on exposure (K1-08), so later passes never recheck it. <c>null</c> on an
        /// unelaborated tree (a raw parser tree or a host-built one), where consumers fall
        /// back to the receiver expression's raw shape classification
        /// (<see cref="AstHelpers.EffectiveMissSelection"/>).
        /// </summary>
        internal LexicalFallbackSelection? ElaboratedMissSelection { get; init; }

        /// <summary>
        /// Diagnostic-only: the provenance note of the implicit parameter that
        /// THIS edge's lexical-fallback occurrence promoted — the same note
        /// object the owner's inferred capture carries — stamped by parameter
        /// detection when the receiver is a statically known algorithm that
        /// provably lacks the member, or (M4★) a receiver of a MAY edge claimed as
        /// WRITTEN, which only resolution decides
        /// (<see cref="ImplicitParameterProvenance.DotMemberOrigin"/>); <c>null</c> for
        /// a parameter or ambiguous receiver, a fallback that resolved, a raw parser
        /// tree, and a host-built one. It exists so the post-exposure provenance walk
        /// (<see cref="DotMemberProvenanceFinalizer"/>) can re-examine the edge against
        /// the completed tree and update the shared note in place — a claim is kept
        /// exactly when the elaborated receiver certainly lacks the member — and it
        /// never takes part in resolution. Carried in an
        /// equality-transparent slot, so every <c>with</c> copy of the edge — the
        /// resolver's, completion's, and exposure's rewrites — keeps it while
        /// record equality, hashing, and printing ignore it.
        /// </summary>
        internal ImplicitParameterProvenance? InferredFallbackProvenance
        {
            get => _inferredFallbackProvenance.Value;
            init => _inferredFallbackProvenance = new(value);
        }

        private readonly RuntimeStateSlot<ProvisionalMiss?> _provisionalMiss;

        /// <summary>
        /// Diagnostic-only: for an edge parameter detection stamped as a miss the runtime receiver decides
        /// (<see cref="ElaboratedMissSelection"/> <see cref="LexicalFallbackSelection.Conditional"/>) while it made a
        /// report that holds only if the miss is CERTAIN — a closed body's undeclared fallback name (Q-75 F-A), an
        /// ambiguously opened one (Q-29 A-U), a Grace marker on a dot-only intrinsic — the edge's
        /// <see cref="KatLang.ProvisionalMiss"/>: the checks that wait on it, and the decision implicit-argument
        /// resolution registers where it rewrites the edge (M4★: the receiver's PROCESSED structure decides).
        /// Equality-transparent, like <see cref="InferredFallbackProvenance"/>.
        /// </summary>
        internal ProvisionalMiss? ProvisionalMiss
        {
            get => _provisionalMiss.Value;
            init => _provisionalMiss = new(value);
        }

        // META-S3-4: the argumentless edge of this argument-bearing edge, derived once by an invocation
        // plan's route and memoized on THIS node. The memo names its owner: a `with` copy — whose
        // synthesized copy constructor copies the slot — derives its own edge instead of reusing a stale
        // one. Equality-transparent (RuntimeStateSlot), so structural identity, hashing and printing are
        // unchanged; a racing derivation stores an equal edge.
        private RuntimeStateSlot<ArgumentlessEdgeMemo?> _argumentlessEdge;

        private sealed record ArgumentlessEdgeMemo(DotCall Owner, DotCall Edge);

        /// <summary>
        /// The argumentless edge <c>Target.Name</c> of this edge — the same receiver, name, elaborated facts
        /// and spans, without the argument list (this node itself when it has none): the callee of a planned
        /// member or <c>.Algorithm</c> invocation (META-S3-4). Allocated at most once per node.
        /// </summary>
        internal DotCall ArgumentlessEdge()
        {
            if (Args is null) return this;
            if (_argumentlessEdge.Value is { } memo && ReferenceEquals(memo.Owner, this)) return memo.Edge;
            var edge = this with { Args = null };
            _argumentlessEdge = new(new ArgumentlessEdgeMemo(this, edge));
            return edge;
        }

        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>
        /// Record equality, as synthesized, without recursion on <see cref="Target"/> or
        /// <see cref="LexicalFallback"/>.
        /// </summary>
        public bool Equals(DotCall? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => index == 0 ? Target : LexicalFallback;

        internal override bool RecordFieldsEqual(Expr other, int segment)
        {
            var dot = (DotCall)other;
            return segment switch
            {
                0 => base.Equals(other),
                1 => RecordGraphEquality.FieldEquals(Name, dot.Name)
                    && RecordGraphEquality.FieldEquals(Args, dot.Args)
                    && RecordGraphEquality.FieldEquals(_inferredFallbackProvenance, dot._inferredFallbackProvenance)
                    && RecordGraphEquality.FieldEquals(MemberSpan, dot.MemberSpan),
                _ => RecordGraphEquality.FieldEquals(ElaboratedMissSelection, dot.ElaboratedMissSelection)
                    && RecordGraphEquality.FieldEquals(_provisionalMiss, dot._provisionalMiss)
                    && RecordGraphEquality.FieldEquals(_argumentlessEdge, dot._argumentlessEdge),
            };
        }

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
        {
            hash = RecordGraphEquality.CombineChild(hash, childHash);
            if (index == 0)
            {
                hash = RecordGraphEquality.Combine(hash, Name);
                hash = RecordGraphEquality.Combine(hash, Args);
                hash = RecordGraphEquality.Combine(hash, _inferredFallbackProvenance);
                return RecordGraphEquality.Combine(hash, MemberSpan);
            }

            hash = RecordGraphEquality.Combine(hash, ElaboratedMissSelection);
            hash = RecordGraphEquality.Combine(hash, _provisionalMiss);
            return RecordGraphEquality.Combine(hash, _argumentlessEdge);
        }
    }

    /// <summary>
    /// Grace weight annotation on exactly ONE bare parameter/name occurrence.
    /// Prefix <c>~x</c> → weight -1 (one position earlier), postfix
    /// <c>x~</c> → weight +1 (one position later); repeated markers and
    /// repeated graced occurrences of the same name sum. SOURCE-VALID Grace
    /// wraps a single <see cref="Resolve"/> occurrence — the parser produces
    /// it only for written identifier Grace: this includes postfix Grace on a
    /// receiver before an ordinary dot (<c>a~.f</c>) and prefix Grace on the
    /// dot member's fallback/name occurrence (<c>a.~f</c>). Repeated markers
    /// still decorate that same one occurrence (<c>a~~.f</c>). Grace is NOT an
    /// expression operator: it
    /// never distributes a weight through a compound operand (complex
    /// operands are parse errors; a host-built one is handled defensively
    /// with no reordering effect).
    /// Grace affects implicit parameter ordering ONLY: front-end elaboration
    /// sums the weights exactly and moves the owner's own inferred parameters
    /// by the movement law (<c>GraceMovement</c>, PAR-06), then strips
    /// the wrapper, so no elaborated tree contains one and evaluation
    /// semantics never observe it.
    /// Not part of the Lean specification.
    /// </summary>
    public sealed record Grace(Expr Inner, int Weight) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Inner"/>.</summary>
        public bool Equals(Grace? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Inner;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment == 0 ? base.Equals(other) : RecordGraphEquality.FieldEquals(Weight, ((Grace)other).Weight);

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
            => RecordGraphEquality.Combine(RecordGraphEquality.CombineChild(hash, childHash), Weight);
    }

    /// <summary>
    /// An algorithm used in expression position, exposing ALGORITHM IDENTITY:
    /// the contained algorithm owns its lexical scope (parameters, properties,
    /// <c>open</c>, declaration namespace) according to ordinary algorithm
    /// rules, and the expression participates in value interpretation,
    /// algorithm/callable interpretation, and namespace/<c>open</c>
    /// interpretation. Surface forms are <c>{ }</c> brace algorithm literals;
    /// front-end elaboration also uses it for elaborated modules and synthetic
    /// scoped helpers, and parser error recovery uses it to retain rejected
    /// algorithm-level declarations written inside parentheses.
    /// Lean: <c>Expr.algorithmExpr</c>.
    /// </summary>
    public sealed record AlgorithmExpr(Algorithm Algorithm) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Algorithm"/>.</summary>
        public bool Equals(AlgorithmExpr? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Algorithm;

        internal override bool RecordFieldsEqual(Expr other, int segment) => segment != 0 || base.Equals(other);

        internal override int RecordHashStart() => base.GetHashCode();
    }

    /// <summary>
    /// A surviving parenthesized capture boundary over an
    /// <see cref="OutputBundle"/>: the normalized value/output boundary that
    /// written parentheses perform (<c>capture : Supply → Value</c>). The
    /// bundle owns no lexical scope — free identifiers inside it belong to the
    /// nearest enclosing scope-owning algorithm — and CAPTURE IS NOT ALGORITHM
    /// IDENTITY: resolving a capture on the algorithm channel yields only a
    /// zero-parameter output thunk over the bundle, never the algorithm
    /// identity of any inner expression. Redundant parentheses normalize away
    /// at parse time; only meaningful boundaries survive as this node
    /// (multi-slot groups, spread groups, grouped references, and nested
    /// captures).
    /// Lean: <c>Expr.capture</c>.
    /// </summary>
    public sealed record Capture(OutputBundle Body) : Expr;

    /// <summary>
    /// Algorithm application. <c>Call(f, args)</c> applies <c>f</c> to the
    /// argument slots of <c>args</c> — an ordered <see cref="OutputBundle"/> of
    /// the original written argument expressions. The bundle owns no lexical
    /// scope: each slot is evaluated transparently in the caller's context — an
    /// explicit spread while the call's supply is formed, every other slot only
    /// when the callee first demands its value, and never if it does not — and
    /// each original expression can independently participate in the value
    /// channel and, where permitted, the algorithm channel (dual-view binding).
    /// Lean: <c>call : Expr → OutputBundle → Expr</c>.
    /// </summary>
    public sealed record Call(Expr Function, OutputBundle Args) : Expr
    {
        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>Record equality, as synthesized, without recursion on <see cref="Function"/>.</summary>
        public bool Equals(Call? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Function;

        internal override bool RecordFieldsEqual(Expr other, int segment)
            => segment == 0 ? base.Equals(other) : RecordGraphEquality.FieldEquals(Args, ((Call)other).Args);

        internal override int RecordHashStart() => base.GetHashCode();

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
            => RecordGraphEquality.Combine(RecordGraphEquality.CombineChild(hash, childHash), Args);
    }

    /// <summary>
    /// Native function call. Evaluates a C# function using parameter values from the environment.
    /// Used internally by built-in Math functions. Not produced by the parser.
    /// Not part of the Lean specification.
    /// </summary>
    public sealed record NativeCall(string FnName, IReadOnlyList<string> ArgNames) : Expr;
}

// ── Patterns (Lean: Pattern — for clause heads and conditional algorithms) ──

/// <summary>
/// Pattern language for clause heads and conditional algorithm branch matching.
/// Conditional patterns match against <see cref="Result"/> values at call time.
/// Lean: <c>Pattern</c> inductive.
///
/// Surface clause-definition elaboration uses these patterns too:
/// a same-name clause group elaborates as ordinary
/// <see cref="Algorithm.User"/> only when it contains exactly one clause and
/// that sole head is a supported recursive explicit parameter pattern; multi-clause
/// families and literal/mixed heads elaborate as <see cref="Algorithm.Conditional"/>.
///
/// STRUCTURAL PATTERN DELIMITERS SELECT THE VALUE KIND THEY DESTRUCTURE (September 2026):
/// a nested <see cref="SequenceValue"/> <c>(p1, …, pn)</c> matches SEQUENCE values only and
/// a <see cref="ListValue"/> <c>[p1, …, pn]</c> LIST values only. Fixed items each consume one
/// element. A collecting binder takes the remaining elements as one list. A sequence pattern
/// whose only item is fixed is invalid, while <c>(*xs)</c> matches every sequence. At the
/// TOP of a clause head a <see cref="SequenceValue"/> is the head's own argument list —
/// <c>F(x, y)</c> is <c>SequenceValue[x, y]</c>, and a lone structural pattern is wrapped in
/// it (<c>F((x, y))</c> is <c>SequenceValue[SequenceValue[x, y]]</c>, <c>F([x])</c> is
/// <c>SequenceValue[ListValue[x]]</c>) — never a structural pattern.
///
/// A C# <c>closed</c> hierarchy, like the Lean inductive: <see cref="Bind"/>,
/// <see cref="LitInt"/>, <see cref="LitString"/>, <see cref="LitBool"/>,
/// <see cref="SequenceValue"/>, and <see cref="ListValue"/> are its only variants, no other
/// assembly can derive from it, and a switch EXPRESSION naming all six is compiler-exhaustive
/// with no catch-all arm — the evaluator's
/// pattern matchers are written that way, so a new pattern kind fails the build
/// there until decided; statement-form pattern walks need separate coverage review.
/// </summary>
public closed record Pattern
{
    private Pattern() { }

    /// <summary>Binds one supplied item by name, or a list of items when collecting.</summary>
    public sealed record Bind(string Name) : Pattern
    {
        private readonly RuntimeStateSlot<bool> _isRecoveryPlaceholder;

        internal bool IsRecoveryPlaceholder
        {
            get => _isRecoveryPlaceholder.Value;
            init => _isRecoveryPlaceholder = new(value);
        }

        /// <summary>Exact span of the binder identifier when available.</summary>
        public SourceSpan? NameSpan { get; init; }

        /// <summary>Binding kind in an ordinary head or clause family. Family heads permit collecting
        /// binders inside structural patterns and fixed binders at any argument position.</summary>
        public ParameterKind ParameterKind { get; init; } = ParameterKind.Normal;

        /// <summary>Exact span of the source prefix <c>*</c> collect marker, when source-backed.</summary>
        public SourceSpan? CollectMarkerSpan { get; init; }
    }

    /// <summary>Matches only <c>Result.Atom(n)</c> where n equals <see cref="Value"/>.</summary>
    public sealed record LitInt(Decimal128 Value) : Pattern;

    /// <summary>Matches only <c>Result.Str(s)</c> where s equals <see cref="Value"/> (exact string equality).</summary>
    public sealed record LitString(string Value) : Pattern;

    /// <summary>
    /// Matches only <c>Result.Bool(b)</c> where b equals <see cref="Value"/> — the reserved
    /// literals <c>true</c> / <c>false</c> in a clause head. A Boolean is never a number, so
    /// <c>F(1)</c> and <c>F(true)</c> are different clauses. Lean: <c>Pattern.litBool</c>.
    /// </summary>
    public sealed record LitBool(bool Value) : Pattern;

    /// <summary>
    /// Inside an argument, matches a <c>Result.SequenceValue</c> using the fixed items and optional
    /// collecting binder. At the top of a clause head, holds its argument list (Lean:
    /// <c>Pattern.sequenceValue</c>).
    /// </summary>
    public sealed record SequenceValue(IReadOnlyList<Pattern> Items) : Pattern
    {
        private readonly RuntimeStateSlot<SourceSpan?> _span;

        /// <summary>
        /// The exact written extent of this group, delimiters included, taken from its real opening and closing
        /// tokens. Null for a clause head's own argument list, which is no sequence pattern, and for a host-built,
        /// imported or unclosed group. Metadata only: equality, hashing and printing ignore it.
        /// </summary>
        internal SourceSpan? Span
        {
            get => _span.Value;
            init => _span = new(value);
        }
    }

    /// <summary>
    /// Matches a <c>Result.ListValue</c> using the fixed items and optional collecting binder
    /// (Lean: <c>Pattern.listValue</c>).
    /// </summary>
    public sealed record ListValue(IReadOnlyList<Pattern> Items) : Pattern
    {
        private readonly RuntimeStateSlot<SourceSpan?> _span;

        /// <summary>The exact written extent of this group, delimiters included (see <see cref="SequenceValue.Span"/>).</summary>
        internal SourceSpan? Span
        {
            get => _span.Value;
            init => _span = new(value);
        }
    }

    /// <summary>
    /// Collect all binder names in this pattern (left-to-right). Walked with an
    /// explicit stack: patterns are host-constructible to arbitrary depth, and this
    /// public convenience must not recurse on the caller's stack.
    /// </summary>
    public IReadOnlyList<string> BoundNames()
    {
        var names = new List<string>();
        var pending = new Stack<Pattern>();
        pending.Push(this);

        while (pending.Count > 0)
        {
            switch (pending.Pop())
            {
                case Bind(var name):
                    names.Add(name);
                    break;
                case SequenceValue(var items):
                    for (var i = items.Count - 1; i >= 0; i--)
                        pending.Push(items[i]);
                    break;
                case ListValue(var items):
                    for (var i = items.Count - 1; i >= 0; i--)
                        pending.Push(items[i]);
                    break;
            }
        }

        return names;
    }

    /// <summary>
    /// <see cref="BoundNames"/> with every structural node expanded at most once (reference
    /// identity): for a tree — every parsed head — exactly <see cref="BoundNames"/>, name for name.
    /// SHARED-DAG RULE (expand once): a host-built head may share a nested group along many paths;
    /// its binders were all produced at its first, depth-first expansion, so a NAME-SET consumer
    /// sees the same names in first-occurrence order with work linear in the distinct head edges.
    /// Never for a consumer that needs the per-occurrence list.
    /// </summary>
    internal IReadOnlyList<string> BoundNamesExpandingSharedNodesOnce()
    {
        var names = new List<string>();
        var pending = new Stack<Pattern>();
        HashSet<Pattern>? expanded = null;
        pending.Push(this);

        while (pending.TryPop(out var pattern))
        {
            switch (pattern)
            {
                case Bind(var name):
                    names.Add(name);
                    break;
                case SequenceValue or ListValue:
                    if (!(expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(pattern))
                        break;
                    var items = pattern is SequenceValue sequence ? sequence.Items : ((ListValue)pattern).Items;
                    for (var i = items.Count - 1; i >= 0; i--)
                        pending.Push(items[i]);
                    break;
            }
        }

        return names;
    }

    /// <summary>
    /// THE SINGLETON RULE over the items of one SEQUENCE clause pattern — the <see cref="Pattern"/>
    /// twin of <see cref="ParameterPattern.IsSingletonSequenceItems"/>: exactly one item that is not
    /// a collecting binder. Shared by the parser's report and <see cref="HeadHasSingletonSequenceGroup"/>.
    /// </summary>
    internal static bool IsSingletonSequenceItems(IReadOnlyList<Pattern> items)
        => items is [var only] && only is not Bind { ParameterKind: ParameterKind.Collecting };

    /// <summary>
    /// THE SINGLETON RULE over a whole clause HEAD (Lean:
    /// <c>Pattern.headHasSingletonSequenceGroup</c>): whether a NESTED sequence pattern has
    /// exactly one item that is not a collecting binder. A top-level
    /// <see cref="SequenceValue"/> is the head's own argument list and is not itself checked.
    /// </summary>
    internal bool HeadHasSingletonSequenceGroup() => FindHeadSingletonSequenceGroup() is not null;

    /// <summary>
    /// The first nested one-item sequence pattern of this clause head, depth first, or null
    /// (<see cref="HeadHasSingletonSequenceGroup"/>). Walked with an explicit stack.
    /// SHARED-DAG RULE (expand once): a host-built head may share a nested structural node along
    /// many paths, so each one is expanded at most once (reference identity, a set allocated only
    /// when a nested structural pattern appears). Depth first, a node met again was fully explored
    /// without a hit the first time, so the first witness is the tree's and the work is linear in
    /// the distinct pattern nodes.
    /// </summary>
    internal SequenceValue? FindHeadSingletonSequenceGroup(ValidationWork? work = null)
    {
        var pending = new Stack<Pattern>();
        HashSet<Pattern>? expanded = null;
        if (this is SequenceValue(var headItems))
        {
            for (var i = headItems.Count - 1; i >= 0; i--)
            {
                work?.Step();
                pending.Push(headItems[i]);
            }
        }
        else
        {
            pending.Push(this);
        }

        while (pending.Count > 0)
        {
            work?.Step();
            switch (pending.Pop())
            {
                case SequenceValue sequence:
                    if (IsSingletonSequenceItems(sequence.Items))
                        return sequence;
                    if (!(expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(sequence))
                        break;
                    for (var i = sequence.Items.Count - 1; i >= 0; i--)
                    {
                        work?.Step();
                        pending.Push(sequence.Items[i]);
                    }
                    break;
                case ListValue list:
                    if (!(expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(list))
                        break;
                    var items = list.Items;
                    for (var i = items.Count - 1; i >= 0; i--)
                    {
                        work?.Step();
                        pending.Push(items[i]);
                    }
                    break;
            }
        }

        return null;
    }

    /// <summary>
    /// A COLLECTOR DIRECTLY AMONG A CLAUSE FAMILY'S CALL ARGUMENTS (Q-47, decided 2026-11-27; Lean:
    /// <c>Pattern.headHasDirectCollector</c>): the head's own argument list holds a collecting
    /// binder (<c>F(head, *rest)</c>, <c>F(*xs)</c>), or a host-built head is itself one. A clause
    /// family has ONE fixed call arity (<see cref="TopLevelArity"/>), which such a binder would make
    /// variable, so the head is invalid in a family: the parser reports
    /// <see cref="DiagnosticCode.InvalidCollectingBinding"/> and the pre-evaluation gate refuses a
    /// host-built tree (<see cref="PreEvaluationAstViolation.CollectingClauseBinder"/>). A collecting
    /// binder INSIDE a sequence or list pattern of an argument is not one: that pattern still
    /// consumes exactly one argument, whatever its collector collects. Allocation-free.
    /// </summary>
    internal bool HeadHasDirectCollector(ValidationWork? work = null)
    {
        if (this is not SequenceValue(var items))
            return this is Bind { ParameterKind: ParameterKind.Collecting };

        for (var index = 0; index < items.Count; index++)
        {
            work?.Step();
            if (items[index] is Bind { ParameterKind: ParameterKind.Collecting })
                return true;
        }

        return false;
    }

    /// <summary>Heads up to this arity compare their binder names pairwise; a wider head uses a set.</summary>
    private const int CatchAllPairwiseNameArity = 8;

    /// <summary>
    /// AN UNCONDITIONAL CATCH-ALL HEAD (Q-49, owner decision recorded 2026-11-28): a plain binder in every top-level
    /// argument position, each name written once — <c>F(x)</c>, <c>F(x, y)</c>. Such a head inspects
    /// nothing (a plain binder whose name does not repeat demands nothing, PAT-07), so it matches every
    /// supply of its arity, and no later clause of that arity is ever selected. Judged from the WRITTEN
    /// head alone. A repeated name is a compatibility check (<c>F(x, x)</c>), and a literal, a list
    /// pattern or a sequence pattern inspects its argument (<c>F([x])</c>, <c>F((a, b))</c>), so a head
    /// with one is no catch-all, whatever that pattern contains — a collecting binder nested in it
    /// included, which a family head may carry (Q-47: <c>F([head, *rest])</c>). Neither is a head with a
    /// collecting or META binder in a top-level position, both of which a family refuses there, or
    /// with a recovery placeholder. Its one
    /// consumer is the parser's advisory <see cref="DiagnosticCode.UnreachableClauseAfterCatchAll"/>:
    /// dispatch never reads it. C# front end only (Lean has no parser diagnostics).
    /// </summary>
    internal bool IsUnconditionalCatchAllHead()
    {
        if (this is not SequenceValue(var items))
            return IsPlainBinder(this);
        if (items.Count == 0)
            return false;

        for (var index = 0; index < items.Count; index++)
        {
            if (!IsPlainBinder(items[index]))
                return false;
        }

        if (items.Count <= CatchAllPairwiseNameArity)
        {
            for (var later = 1; later < items.Count; later++)
            {
                var name = ((Bind)items[later]).Name;
                for (var earlier = 0; earlier < later; earlier++)
                {
                    if (string.Equals(((Bind)items[earlier]).Name, name, StringComparison.Ordinal))
                        return false;
                }
            }

            return true;
        }

        var names = new HashSet<string>(items.Count, StringComparer.Ordinal);
        for (var index = 0; index < items.Count; index++)
        {
            if (!names.Add(((Bind)items[index]).Name))
                return false;
        }

        return true;

        static bool IsPlainBinder(Pattern pattern)
            => pattern is Bind { ParameterKind: ParameterKind.Normal, IsRecoveryPlaceholder: false };
    }

    /// <summary>
    /// AT MOST ONE COLLECTING BINDER PER PATTERN LEVEL (X-02; Lean:
    /// <c>Pattern.hasMultipleCollectingLevel</c>, the <see cref="Pattern"/> twin of
    /// <see cref="ParameterPattern.HasMultipleCollectingCapturesAtAnyLevel"/>): whether some level of
    /// this clause head holds more than one. The head's own argument list is a level too, since a
    /// top-level <see cref="SequenceValue"/> IS that list. Iterative and linear in the distinct
    /// pattern nodes of a host-built head that shares subtrees (expand once: a group met again held
    /// no violation the first time or is still waiting to be read); allocation-free for a head whose
    /// items are leaves.
    /// </summary>
    internal bool HasMultipleCollectingLevel(ValidationWork? work = null)
    {
        Stack<IReadOnlyList<Pattern>>? pending = null;
        HashSet<Pattern>? expanded = null;
        var items = ClauseGroupItems(this);
        while (items is not null)
        {
            work?.Step();
            var collecting = 0;
            for (var index = 0; index < items.Count; index++)
            {
                work?.Step();
                var item = items[index];
                if (item is Bind { ParameterKind: ParameterKind.Collecting } && ++collecting > 1)
                    return true;
                if (ClauseGroupItems(item) is { Count: > 0 } nested
                    && (expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(item))
                    (pending ??= new Stack<IReadOnlyList<Pattern>>()).Push(nested);
            }

            if (pending is null || !pending.TryPop(out items))
                return false;
        }

        return false;
    }

    /// <summary>
    /// Whether a repeated binder name of this clause head includes a collecting binder (X-02; Lean:
    /// <c>Pattern.hasRepeatedNameIncludingCollecting</c>, the <see cref="Pattern"/> twin of
    /// <see cref="ParameterPattern.HasRepeatedCaptureNameIncludingCollecting"/>): a head may repeat a
    /// name only among fixed binders (PAT-09), never with a collector. A head without a collecting
    /// binder is answered by <see cref="HeadHasBinderOfKind"/> alone. SHARED-DAG RULE (visit at most
    /// twice): the rule reads only zero/one/many occurrences per name and whether one of them
    /// collects, so a structural node a host-built head shares along many paths is visited
    /// min(2, paths to it) times and the work stays linear in the head's distinct nodes and edges.
    /// </summary>
    internal bool HasRepeatedNameIncludingCollecting(ValidationWork? work = null)
    {
        // A lone binder or literal repeats nothing.
        if (ClauseGroupItems(this) is not { } headItems)
            return false;
        if (!HeadHasBinderOfKind(ParameterKind.Collecting, work))
            return false;

        var seenNames = new HashSet<string>(StringComparer.Ordinal);
        var collectingNames = new HashSet<string>(StringComparer.Ordinal);
        var visits = new Dictionary<Pattern, int>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<Pattern>();
        for (var index = headItems.Count - 1; index >= 0; index--)
        {
            work?.Step();
            pending.Push(headItems[index]);
        }

        while (pending.TryPop(out var pattern))
        {
            work?.Step();
            if (pattern is Bind binder)
            {
                var collects = binder.ParameterKind == ParameterKind.Collecting;
                if (!seenNames.Add(binder.Name) && (collects || collectingNames.Contains(binder.Name)))
                    return true;
                if (collects)
                    collectingNames.Add(binder.Name);
                continue;
            }

            // A literal binds nothing.
            if (ClauseGroupItems(pattern) is not { } items)
                continue;
            var seen = visits.GetValueOrDefault(pattern);
            if (seen == 2)
                continue;
            visits[pattern] = seen + 1;
            for (var index = items.Count - 1; index >= 0; index--)
            {
                work?.Step();
                pending.Push(items[index]);
            }
        }

        return false;
    }

    /// <summary>
    /// Whether this branch head holds a binder of <paramref name="kind"/> (a
    /// <see cref="Bind"/> whose <see cref="Bind.ParameterKind"/> is that kind) at any depth. A clause
    /// family never carries a <c>meta</c> binder — the parser refuses one, and Lean's clause binder
    /// has no META kind — so the pre-evaluation gate refuses a head with one
    /// (<see cref="PreEvaluationAstViolation.MetaClauseBinder"/>). A collecting binder is judged by
    /// its position instead (<see cref="HeadHasDirectCollector"/>, Q-47). Iterative, linear in the
    /// distinct pattern nodes of a host-built head that shares subtrees, and allocation-free for a
    /// head whose items are leaves (every run validates every clause head).
    /// </summary>
    internal bool HeadHasBinderOfKind(ParameterKind kind, ValidationWork? work = null)
    {
        if (this is Bind self)
            return self.ParameterKind == kind;

        Stack<IReadOnlyList<Pattern>>? pending = null;
        HashSet<Pattern>? expanded = null;
        var items = ClauseGroupItems(this);
        while (items is not null)
        {
            work?.Step();
            for (var index = 0; index < items.Count; index++)
            {
                work?.Step();
                var item = items[index];
                if (item is Bind bind && bind.ParameterKind == kind)
                    return true;
                if (ClauseGroupItems(item) is { Count: > 0 } nested
                    && (expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(item))
                    (pending ??= new Stack<IReadOnlyList<Pattern>>()).Push(nested);
            }

            if (pending is null || !pending.TryPop(out items))
                return false;
        }

        return false;
    }

    /// <summary>
    /// Compute the top-level arity of a pattern.
    /// Lean: <c>Pattern.topLevelArity</c>.
    /// <list type="bullet">
    ///   <item><c>SequenceValue [p1, ..., pn]</c> → n (the head's own argument list)</item>
    ///   <item>Any other pattern, a list pattern included -> 1</item>
    /// </list>
    /// This defines the outer call interface of a conditional algorithm branch.
    /// All branches of the same conditional algorithm must have the same
    /// top-level pattern arity. Nested substructure may vary.
    /// </summary>
    public int TopLevelArity() => this switch
    {
        SequenceValue(var items) => items.Count,
        _ => 1,
    };

    /// <summary>
    /// Returns declared parameter names only for the strict flat multi-binder
    /// core subset: a top-level flat sequence-value pattern of multiple plain binders.
    ///
    /// This is intentionally narrower than the full surface clause
    /// elaboration rule. It is kept for evaluator compatibility fallback over
    /// manually constructed conditional ASTs.
    /// </summary>
    internal IReadOnlyList<string>? TryGetFlatMultiBinderParams()
    {
        var binders = TryGetFlatMultiBinderBindings();
        if (binders is null)
            return null;

        return binders.Select(binder => binder.Name).ToList();
    }

    internal IReadOnlyList<Bind>? TryGetFlatMultiBinderBindings()
    {
        if (this is not SequenceValue(var items) || items.Count <= 1)
            return null;

        var binders = new List<Bind>(items.Count);
        foreach (var item in items)
        {
            if (item is not Bind binder)
                return null;
            binders.Add(binder);
        }

        return binders;
    }

    /// <summary>
    /// Returns declared parameter names when a sole surface clause head
    /// consists only of recursive binder/structural (sequence or list) parameter patterns.
    ///
    /// This is only an eligibility helper for the whole same-name
    /// clause-group rule. Front-ends must still classify at the family level:
    /// a same-name clause group elaborates as ordinary only if it contains
    /// exactly one clause and that sole head qualifies here.
    ///
    /// Accepted shapes:
    /// <list type="bullet">
    ///   <item><c>Bind(x)</c>, corresponding to <c>F(x) = ...</c></item>
    ///   <item><c>SequenceValue [Bind(x), Bind(y), ...]</c></item>
    ///   <item>Nested binder-only structural patterns such as <c>F((head, *tail))</c> or
    ///   <c>F([x, [y]])</c>, each keeping its kind</item>
    /// </list>
    ///
    /// Rejected on purpose:
    /// <list type="bullet">
    ///   <item>Literal or mixed non-binder pattern structure</item>
    /// </list>
    /// </summary>
    public IReadOnlyList<string>? TryGetOrdinaryClauseParams()
        => IsLiteralFreeClauseHead() ? OrdinaryClauseBinderNames() : null;

    /// <summary>
    /// The binder names of a literal-free head, one per occurrence in written order — exactly the
    /// capture names of <see cref="TryGetOrdinaryClauseParameterPatterns"/>, duplicates included —
    /// read without building a parameter pattern and with OUTPUT-SENSITIVE work on a host-built
    /// head that shares structural nodes. SHARED-DAG RULE: the names of a structural node's first
    /// complete expansion occupy a contiguous range of the result, remembered by reference
    /// identity for this call only; a later occurrence copies that range (an empty one included)
    /// without reading the subtree again. Work is linear in the distinct nodes and edges plus the
    /// names returned; for a tree — every parsed head — no node is met twice and the walk is that
    /// of <see cref="BoundNames"/>. Iterative: a host head may be arbitrarily deep.
    /// </summary>
    private List<string> OrdinaryClauseBinderNames()
    {
        const int Enter = -1;
        var names = new List<string>();
        if (this is Bind(var onlyName))
        {
            names.Add(onlyName);
            return names;
        }

        // (pattern, Enter) visits a pattern; (group, n) closes a group whose expansion began
        // when the result held n names.
        var pending = new Stack<(Pattern Pattern, int Start)>();
        Dictionary<Pattern, (int Start, int Count)>? completed = null;
        pending.Push((this, Enter));
        while (pending.TryPop(out var entry))
        {
            var (pattern, start) = entry;
            if (start != Enter)
            {
                (completed ??= new Dictionary<Pattern, (int, int)>(ReferenceEqualityComparer.Instance))[pattern] = (start, names.Count - start);
                continue;
            }

            if (pattern is Bind(var name))
            {
                names.Add(name);
                continue;
            }

            // A literal binds nothing (none is reachable in a literal-free head).
            if (ClauseGroupItems(pattern) is not { } items)
                continue;

            if (completed is not null && completed.TryGetValue(pattern, out var range))
            {
                // The source range is complete and precedes the copy; read through the list,
                // so capacity growth cannot invalidate it.
                for (var index = 0; index < range.Count; index++)
                    names.Add(names[range.Start + index]);
                continue;
            }

            pending.Push((pattern, names.Count));
            for (var index = items.Count - 1; index >= 0; index--)
                pending.Push((items[index], Enter));
        }

        return names;
    }

    internal IReadOnlyList<Bind>? TryGetOrdinaryClauseBindings()
        => this switch
        {
            Bind binder => [binder],
            _ => TryGetFlatMultiBinderBindings(),
        };

    /// <summary>The items of a structural clause pattern — a sequence or a list — or null for a binder or a literal.</summary>
    private static IReadOnlyList<Pattern>? ClauseGroupItems(Pattern pattern) => pattern switch
    {
        SequenceValue(var sequenceItems) => sequenceItems,
        ListValue(var listItems) => listItems,
        _ => null,
    };

    /// <summary>
    /// Whether this clause head holds NO literal at any depth: the ordinary-clause verdict
    /// (<see cref="TryGetOrdinaryClauseParameterPatterns"/> is non-null exactly then; Lean:
    /// <c>Pattern.plainClauseParameterPatterns?</c> is <c>some</c>), decided without building a
    /// parameter pattern. Walked with an explicit stack — a host head may be arbitrarily deep —
    /// and stopped at the first literal. SHARED-DAG RULE (expand once): a host-built head may
    /// share a nested group along many paths, so each one is expanded at most once (reference
    /// identity; a group met again held no literal the first time or is still waiting to be
    /// read), and the work is linear in the head's distinct nodes and edges. Allocation-free for
    /// a head whose items are binders and literals.
    /// </summary>
    internal bool IsLiteralFreeClauseHead()
    {
        // A top-level sequence pattern IS the head's own argument list; any other head is one
        // parameter position.
        if (this is not SequenceValue(var items))
        {
            if (this is Bind)
                return true;
            if (ClauseGroupItems(this) is not { } onlyGroupItems)
                return false;
            items = onlyGroupItems;
        }

        Stack<IReadOnlyList<Pattern>>? pending = null;
        HashSet<Pattern>? expanded = null;
        while (true)
        {
            for (var index = 0; index < items.Count; index++)
            {
                var item = items[index];
                if (item is Bind)
                    continue;
                if (ClauseGroupItems(item) is not { } nested)
                    return false;
                if (nested.Count > 0
                    && (expanded ??= new HashSet<Pattern>(ReferenceEqualityComparer.Instance)).Add(item))
                    (pending ??= new Stack<IReadOnlyList<Pattern>>()).Push(nested);
            }

            if (pending is null || !pending.TryPop(out items!))
                return true;
        }
    }

    /// <summary>
    /// One clause-head item as the parameter pattern it declares — a binder as a capture, a
    /// structural pattern as the same kind over its converted items — or <c>false</c> when the
    /// item holds a literal at any depth (a literal-holding item declares no literal-free
    /// pattern). ONE RECORD PER OCCURRENCE: a host-built head that shares a group along many
    /// paths is expanded into the tree it denotes, exactly as the parser's tree is converted
    /// (the result of <see cref="Algorithm.ElaborateClauseGroup"/> is public, and two
    /// occurrences of one group are distinct records there). Built with an explicit stack: a
    /// host head may be arbitrarily deep.
    /// </summary>
    internal static bool TryCreateOrdinaryClauseParameterPattern(
        Pattern pattern,
        [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out ParameterPattern? parameterPattern)
    {
        Dictionary<Pattern, ParameterPattern?>? none = null;
        parameterPattern = CreateOrdinaryClauseParameterPattern(pattern, keepSharing: false, ref none);
        return parameterPattern is not null;
    }

    /// <summary>
    /// <see cref="TryCreateOrdinaryClauseParameterPattern"/> for a consumer that reads the result
    /// only as a CONTRACT — kind, shape, names and collecting kinds
    /// (<see cref="ParameterPattern.ContractComparer"/>) — and never hands it on: bare
    /// forwarding's branch-head contracts (<c>ImplicitArgumentResolver.BareForwardingSources</c>).
    /// SHARED-DAG RULE (convert once): a group the head shares along many paths becomes ONE
    /// record, remembered in <paramref name="convertedGroups"/> by reference identity together
    /// with every group found to hold a literal, so one memo serves all the items of a head with
    /// work linear in its distinct nodes and edges. The shared result denotes the same tree as
    /// the per-occurrence one: equal contracts, equal contract hashes, equal captures in order.
    /// The memo is the caller's and call-local; nothing is attached to a pattern.
    /// </summary>
    internal static bool TryCreateOrdinaryClauseParameterPatternKeepingSharing(
        Pattern pattern,
        ref Dictionary<Pattern, ParameterPattern?>? convertedGroups,
        [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out ParameterPattern? parameterPattern)
    {
        parameterPattern = CreateOrdinaryClauseParameterPattern(pattern, keepSharing: true, ref convertedGroups);
        return parameterPattern is not null;
    }

    /// <summary>
    /// The one conversion behind both entry points: an iterative post-order build in which a
    /// group is created when its last item has been converted, so its items list is complete
    /// before any record holds it. <paramref name="convertedGroups"/> is read and written only
    /// when <paramref name="keepSharing"/> is set; a null entry records a group that holds a
    /// literal.
    /// </summary>
    private static ParameterPattern? CreateOrdinaryClauseParameterPattern(
        Pattern pattern,
        bool keepSharing,
        ref Dictionary<Pattern, ParameterPattern?>? convertedGroups)
    {
        if (pattern is Bind binder)
            return CaptureOf(binder);
        if (ClauseGroupItems(pattern) is not { } items)
            return null;
        if (keepSharing && convertedGroups is not null && convertedGroups.TryGetValue(pattern, out var known))
            return known;

        // The enclosing groups whose remaining items wait for the current group to complete.
        Stack<(Pattern Group, IReadOnlyList<Pattern> Items, List<ParameterPattern> Converted)>? suspended = null;
        var group = pattern;
        var converted = new List<ParameterPattern>(items.Count);
        while (true)
        {
            if (converted.Count < items.Count)
            {
                var item = items[converted.Count];
                if (item is Bind itemBinder)
                {
                    converted.Add(CaptureOf(itemBinder));
                    continue;
                }

                if (ClauseGroupItems(item) is { } nestedItems)
                {
                    if (!keepSharing || convertedGroups is null || !convertedGroups.TryGetValue(item, out var knownItem))
                    {
                        (suspended ??= new Stack<(Pattern, IReadOnlyList<Pattern>, List<ParameterPattern>)>()).Push((group, items, converted));
                        (group, items, converted) = (item, nestedItems, new List<ParameterPattern>(nestedItems.Count));
                        continue;
                    }

                    if (knownItem is not null)
                    {
                        converted.Add(knownItem);
                        continue;
                    }
                }

                // A literal, or a group already known to hold one: every group still open holds
                // it too.
                if (keepSharing)
                {
                    convertedGroups ??= new Dictionary<Pattern, ParameterPattern?>(ReferenceEqualityComparer.Instance);
                    convertedGroups[group] = null;
                    while (suspended is not null && suspended.TryPop(out var open))
                        convertedGroups[open.Group] = null;
                }

                return null;
            }

            // Each structural pattern keeps its KIND: a sequence pattern stays a sequence
            // pattern and a list pattern a list pattern (Lean: `Pattern.parameterPattern?`).
            ParameterPattern completed = group is ListValue list
                ? new ListValueParameterPattern(converted) { Source = PatternGroupSource.Written(list.Span) }
                : new SequenceValueParameterPattern(converted) { Source = PatternGroupSource.Written(((SequenceValue)group).Span) };
            if (keepSharing)
                (convertedGroups ??= new Dictionary<Pattern, ParameterPattern?>(ReferenceEqualityComparer.Instance))[group] = completed;
            if (suspended is null || !suspended.TryPop(out var outer))
                return completed;
            (group, items, converted) = outer;
            converted.Add(completed);
        }

        static CaptureParameterPattern CaptureOf(Bind binder)
            => new(new ParameterDeclaration(binder.Name, binder.NameSpan, binder.ParameterKind)
            {
                CollectMarkerSpan = binder.CollectMarkerSpan,
                IsRecoveryPlaceholder = binder.IsRecoveryPlaceholder,
            });
    }

    /// <summary>
    /// Returns declared parameters for ordinary explicit clause heads: a top-level
    /// <see cref="SequenceValue"/> is the head's own argument list, one parameter per item; any
    /// other head is one parameter (a top-level list pattern only in a host-built tree — the parser
    /// wraps a lone structural pattern in the head's argument list). Recursive structural patterns
    /// keep their kind. Lean: <c>Pattern.plainClauseParameterPatterns?</c>.
    /// </summary>
    /// <remarks>
    /// The verdict is decided first (<see cref="IsLiteralFreeClauseHead"/>), so a head that holds
    /// a literal builds nothing and is refused with work linear in its distinct nodes. An ordinary
    /// head is then converted with one record per occurrence
    /// (<see cref="TryCreateOrdinaryClauseParameterPattern"/>): output-sized work, which for a
    /// host-built head that shares groups is the size of its expanded tree.
    /// </remarks>
    internal IReadOnlyList<ParameterPattern>? TryGetOrdinaryClauseParameterPatterns()
    {
        if (!IsLiteralFreeClauseHead())
            return null;

        if (this is not SequenceValue(var items))
            return TryCreateOrdinaryClauseParameterPattern(this, out var single) ? [single] : null;

        var parameterPatterns = new List<ParameterPattern>(items.Count);
        for (var index = 0; index < items.Count; index++)
        {
            if (!TryCreateOrdinaryClauseParameterPattern(items[index], out var parameterPattern))
                return null;

            parameterPatterns.Add(parameterPattern);
        }

        return parameterPatterns;
    }

    /// <summary>
    /// True when a sole clause head requires conditional whole-argument
    /// semantics instead of ordinary user-call binding. Front-ends must still
    /// classify at the whole same-name clause-group level, because a plain
    /// binder head can still belong to a multi-clause family that remains
    /// conditional.
    /// </summary>
    /// <remarks>
    /// Answered by <see cref="IsLiteralFreeClauseHead"/>: no parameter pattern is built, the walk
    /// does not recurse, and a host-built head that shares groups is decided with work linear in
    /// its distinct nodes.
    /// </remarks>
    public bool RequiresConditionalClauseSemantics()
        => !IsLiteralFreeClauseHead();

    /// <summary>
    /// Check whether two patterns have the same structure up to binder renaming.
    /// For example, <c>[x, *r]</c> and <c>[*r, x]</c> both accept every nonempty list
    /// and have different collector positions. Binder spelling is irrelevant, but repeated
    /// binder names impose equality constraints whose position must agree, and the
    /// structural KIND is part of the shape: a sequence pattern is never
    /// match-equivalent to a list pattern, and a fixed binder never to a collecting one
    /// (<c>[x]</c> and <c>[*xs]</c> are different heads, while <c>[head, *rest]</c> and
    /// <c>[first, *others]</c> are duplicates). Lean: <c>Pattern.isMatchEquivalent</c>.
    /// Duplicate detection over many patterns uses <see cref="PatternMatchEquivalenceIndex"/>,
    /// whose canonical key encodes exactly this relation.
    /// </summary>
    internal bool IsMatchEquivalent(Pattern other)
    {
        var leftToRight = new Dictionary<string, string>(StringComparer.Ordinal);
        var rightToLeft = new Dictionary<string, string>(StringComparer.Ordinal);

        bool Match(Pattern left, Pattern right)
        {
            switch (left, right)
            {
                case (Bind leftBind, Bind rightBind):
                    // The collecting flag is part of the shape (Q-47; Lean:
                    // `matchEquivalentWithRenaming`): `[x]` and `[*xs]` are different heads.
                    if ((leftBind.ParameterKind == ParameterKind.Collecting) != (rightBind.ParameterKind == ParameterKind.Collecting))
                        return false;
                    if (leftToRight.TryGetValue(leftBind.Name, out var mappedName))
                        return string.Equals(mappedName, rightBind.Name, StringComparison.Ordinal);
                    if (rightToLeft.ContainsKey(rightBind.Name))
                        return false;

                    leftToRight[leftBind.Name] = rightBind.Name;
                    rightToLeft[rightBind.Name] = leftBind.Name;
                    return true;

                // Structural numeric equality (Decimal128.Equals), matching runtime
                // LitInt matching and the value-canonical key of
                // PatternMatchEquivalenceIndex: NaN is one value and quantum is ignored,
                // so a LitInt(NaN) pattern stays match-equivalent to itself and the
                // duplicate index keeps a reflexive equality.
                case (LitInt leftInt, LitInt rightInt):
                    return leftInt.Value.Equals(rightInt.Value);

                case (LitString leftString, LitString rightString):
                    return string.Equals(leftString.Value, rightString.Value, StringComparison.Ordinal);

                case (LitBool leftBool, LitBool rightBool):
                    return leftBool.Value == rightBool.Value;

                case (SequenceValue leftGroup, SequenceValue rightGroup):
                    return MatchItems(leftGroup.Items, rightGroup.Items);

                case (ListValue leftList, ListValue rightList):
                    return MatchItems(leftList.Items, rightList.Items);

                default:
                    return false;
            }
        }

        bool MatchItems(IReadOnlyList<Pattern> left, IReadOnlyList<Pattern> right)
        {
            if (left.Count != right.Count)
                return false;

            for (var index = 0; index < left.Count; index++)
            {
                if (!Match(left[index], right[index]))
                    return false;
            }

            return true;
        }

        return Match(this, other);
    }
}

/// <summary>
/// A branch of a conditional algorithm: a pattern and a body algorithm.
/// Lean: <c>CondBranch</c> structure.
/// The pattern is the complete input specification of the branch.
/// Branch bodies receive bindings only from the matched pattern (plus ordinary
/// lexical resolution). No extra implicit parameters are inferred at the branch's own
/// level, and Grace <c>~</c> is not permitted in branch patterns or on that level; an
/// algorithm nested in the body is an ordinary independent owner whose own inferred
/// parameters may carry Grace (Q-16 G-O).
/// </summary>
public sealed record CondBranch(Pattern Pattern, Algorithm Body)
{
    private readonly RuntimeStateSlot<bool> _hasRecoveredHead;

    // Parser-only trust metadata for invalid documents. Copies through elaboration
    // retain it; core equality and evaluation never depend on it. Editor signatures
    // must choose the same clean reference head as parser family diagnostics.
    internal bool HasRecoveredHead
    {
        get => _hasRecoveredHead.Value;
        init => _hasRecoveredHead = new(value);
    }

    /// <summary>
    /// Compute the top-level output arity of this branch body.
    /// Lean: <c>Algorithm.topLevelOutputArity</c> / <c>body.output.length</c>.
    /// This is the number of top-level output expressions in the branch body.
    /// All branches of the same conditional algorithm must have the same
    /// top-level output arity. Nested internal output structure may vary.
    /// </summary>
    public int TopLevelOutputArity() => Body.Output.Count;
}

// ── Algorithm (Lean: Algorithm — discriminated union) ───────────────────────

/// <summary>
/// Exposure classification of a property, computed by the C# front end
/// (<c>PropertyExposureResolver</c>) and consumed as an INPUT by every lookup.
/// Lean: <c>PropExposure</c>. The classification is a fact about the property's VALUE,
/// never about where the declaration is written. Selection never depends on it:
/// <c>open</c> selects public members and structural dot access selects declared members;
/// whether the selected member may be USED at an access site is the separate
/// accessibility question below, which both evaluators decide AFTER selection.
/// The evaluator also trusts this classification for zero-parameter caching:
/// exported results are shared across the run; local-only results retain binding
/// context. Publicly constructed ASTs must supply accurate exposure themselves
/// (including <see cref="Property.RequiredAncestorParameters"/>); Evaluator.Run*
/// performs preflight but does not elaborate or reclassify them.
/// </summary>
public enum PropertyExposure
{
    /// <summary>
    /// Self-contained: evaluable wherever the property can be reached. A detached reader's refused reuse
    /// of an exported alias's retained binding still names this declared exposure, with the
    /// <see cref="EvalError.LocalOnlyProperty.Reason"/> <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/>.
    /// </summary>
    Exported,

    /// <summary>
    /// The value (transitively) requires an input that only an enclosing owner's call binds —
    /// a parameter of an enclosing parameterized algorithm, or a pattern binder of an
    /// enclosing conditional branch — named by <see cref="Property.RequiredAncestorParameters"/>.
    /// Such a member is LOCAL-CONTEXT-DEPENDENT, not universally hidden: it may be used
    /// (by name, through <c>open</c>, or through dot access) from any lexical context that
    /// lies inside the owner of every required input, because that owner's activation is
    /// then the one the inherited environments carry; from a context outside such an owner
    /// the access is refused (<c>EvalError.LocalOnlyProperty</c>), never given an invented
    /// meaning. The owner is selected at the capturing reference; transitive dependencies
    /// retain that owner across intervening same-named binders (Lean: <c>memberAccessible?</c>).
    /// </summary>
    LocalOnlyCapturedAncestorParameters,

    /// <summary>
    /// The family-level reachability reason, never assigned to a property by classification:
    /// a conditional family exposes no structural members, so a name access into one of its
    /// branch bodies (<c>F.Helper</c>, <c>open F.Helper</c>) is refused with this reason
    /// (Lean: <c>conditionalBranchesDefineProperty</c>). Inside the branch, its declarations
    /// classify exactly like declarations in any other body. It is also the placeholder exposure
    /// for a refused reuse of an alias with no property of its own
    /// (<see cref="EvalError.LocalOnlyProperty"/> named <c>alias</c>). That refusal concerns the cell's
    /// recorded input, and its <see cref="EvalError.LocalOnlyProperty.Reason"/> is
    /// <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>.
    /// </summary>
    LocalOnlyConditionalAlgorithm,
}

/// <summary>
/// A named property within an algorithm, with visibility metadata.
/// Lean: PropDef { name, alg, isPublic, exposure }.
/// </summary>
public sealed record Property(
    string Name,
    Algorithm Value,
    bool IsPublic = false,
    PropertyExposure Exposure = PropertyExposure.Exported)
{
    /// <summary>
    /// Exact source spans of this property's declared name occurrences.
    /// Conditional clause families may contribute more than one declaration span.
    /// </summary>
    public IReadOnlyList<SourceSpan> DeclarationSpans { get; init; } = [];

    /// <summary>
    /// The property's canonical declaration anchor: its FIRST declared name occurrence, or
    /// <c>null</c> when it has none. Absence is the ordinary state of a property no document
    /// wrote — a deconstruction's hoisted source, a prelude or host-operation binding, a
    /// module's locationless import view, a host-built node — and a collection of spans spells
    /// it as emptiness, so reading the anchor must translate that emptiness into the nullable
    /// absence the location model uses. <c>DeclarationSpans.FirstOrDefault()</c> does NOT: the
    /// element type is a value type, so an empty list yields <c>default(SourceSpan)</c>, which
    /// a <see cref="SourceSpan"/>? then carries as a PRESENT location at the invalid
    /// coordinates <c>0:0</c> — a fabricated position that renders as <c>[0:0]</c> and blocks
    /// the attach-if-missing law from ever supplying a real enclosing one.
    /// </summary>
    internal SourceSpan? FirstDeclarationSpan
        => DeclarationSpans.Count == 0 ? null : DeclarationSpans[0];

    /// <summary>
    /// For <see cref="PropertyExposure.LocalOnlyCapturedAncestorParameters"/>: the names of
    /// the inputs the value requires that only an enclosing owner's call binds (sorted,
    /// distinct). Elaborated properties also retain exact owner positions internally so
    /// transitive captures survive shadowing. Host-built properties supplying names alone
    /// use the nearest binding owner. Access requires that owner's exact lexical activation
    /// (Lean: the diagnostic payload of
    /// <c>PropExposure.localCapturedAncestorParams</c>). Empty for exported properties. A
    /// host-built local-only property that names no required parameter states no
    /// requirement and is therefore accessible everywhere while keeping the local-only
    /// (per-binding-context) cache scope. Elaborated lists are immutable, ordered by ordinal
    /// name, and may share backing storage. Nonempty lists have a distinct wrapper per property
    /// so storage sharing preserves the record's existing reference-based list equality and
    /// hashing; a record copy keeps its wrapper. Collection reference identity is not semantic
    /// requirement identity. K equal W-wide lists retain W backing entries plus K wrappers.
    /// </summary>
    public IReadOnlyList<string> RequiredAncestorParameters { get; init; } = [];

    // The diagnostic names alone cannot identify a transitive capture across a
    // same-named intervening binder. Depth is relative to this property's declaring
    // scope; null metadata preserves the nearest-owner convention of host-built trees.
    // Immutable shared backing with per-property wrapper identity, like the public names (FE-4a).
    internal IReadOnlyList<CapturedParameterRequirement>? CaptureRequirements { get; init; }
}

/// <summary>
/// Represents a KatLang algorithm — the fundamental building block.
/// Discriminated union matching the Lean specification:
/// <c>Algorithm.mk</c> (user-defined), <c>Algorithm.builtin</c> (built-in operation),
/// <c>Algorithm.conditional</c> (conditional algorithm with pattern branches), and
/// <c>Algorithm.alias</c> (a callable alias: a binding whose callable is the one its
/// written target resolves to).
///
/// <para><b>Variant-owned payload.</b> The base type carries NO payload: every stored
/// fact belongs to the variant that owns it, exactly as each Lean constructor carries its
/// own fields — <see cref="User"/> owns its parent, parameter patterns, opens, properties,
/// and output; <see cref="Conditional"/> owns its parent, opens, and branches;
/// <see cref="Alias"/> owns its parent, opens, properties, and target; a
/// <see cref="Builtin"/> owns only its identity. Because no payload member exists on the
/// base, no <c>with</c> expression or object initializer over a base-typed value can give
/// an algorithm payload its variant does not have (a builtin with properties, a family with
/// an output, a user algorithm with branches): those states are unrepresentable in Lean's
/// inductive and are compile-time errors here. Code that holds a base-typed value
/// pattern-matches to read or update variant payload; the implementation additionally has
/// INTERNAL total read accessors (<c>AlgorithmAccessors</c>: the Lean <c>parent</c>,
/// <c>parameterPatterns</c>, <c>parameters</c>, <c>params</c>, <c>opens</c>, <c>props</c>,
/// <c>output</c>, <c>branches</c> functions), which read and never write.</para>
///
/// <para>A C# <c>closed</c> hierarchy, like the Lean inductive: <see cref="User"/>,
/// <see cref="Builtin"/>, <see cref="Conditional"/>, and <see cref="Alias"/> are its only
/// variants, no other assembly can derive from it, and a switch EXPRESSION naming all four is
/// compiler-exhaustive with no catch-all arm — the Lean-mirroring dispatches
/// (<c>withParent</c>, <c>acceptsZeroSuppliedArguments</c>, signature and exposure classification,
/// the <c>WithParams</c> family here, the internal total accessors) name the variants a
/// case applies to instead of hiding them under <c>_</c>, so a new variant fails the build
/// there until decided.</para>
///
/// <para><b>Declaration identity.</b> Every <see cref="User"/>, <see cref="Conditional"/>, and
/// <see cref="Alias"/> CONSTRUCTED with <c>new</c> is one written declaration and carries its own
/// <see cref="Declaration"/> token (Lean: <c>Algorithm.declarationId</c>, assigned once per
/// declaration at run preparation). A <c>with</c> copy is a VIEW of that same declaration —
/// the evaluator's parent wiring, the front end's elaboration passes, and a host's own
/// copies alike — and keeps the token through the record copy constructor, so no copy can
/// become a new declaration by accident and no copy needs any registration step. Two
/// declarations with identical bodies are distinct because they were constructed separately.
/// The one exception is the front end's: an elaboration that changes the written body of its
/// source (a context-specific elaboration of a body shared by two binding regions,
/// SHARED-GRAPH-1, among them) receives its own ELABORATION IDENTITY, which keeps a link to the
/// written declaration (<see cref="DeclarationIdentity.Written"/>, <see cref="FrontEndElaborations"/>).
/// The private storage slot excludes the token from structural record equality and printing;
/// equal algorithms still hash alike. The token itself has ordinary reference equality.</para>
///
/// <para><b>One declaration, one written body.</b> A view may change what is not the body: its
/// parent, its opens and properties (distinct lists are distinct views), its source positions and
/// front-end marks; one algorithm runs under different parents or with different arguments and
/// returns different results. Within one submitted program, the views of one standalone algorithm
/// declaration (<see cref="User"/>, <see cref="Conditional"/>) share ONE written body: the kind,
/// then the parameter patterns and output rows, or the branches (owner decision of 2026-12-08,
/// option 4; Lean: <c>algorithmBodyViolation?</c>). A host that gives a <c>with</c> copy other
/// parameters, output rows or branches and submits it beside another view of the declaration has
/// the program refused before evaluation (<see cref="PreEvaluationAstViolation.AlgorithmBodyConflict"/>,
/// naming the first differing part): to change a body, construct a new algorithm, which is a fresh
/// declaration. Every program the evaluator receives is compared, on every entry point: a tree the
/// host built or obtained from <c>Parser.Parse</c>, and the source engine's own compiler output,
/// which holds the rule because the front end gives each elaboration that changes a written
/// body an identity of its own (owner decision of 2026-12-09, option 2). Aliases follow the alias
/// declaration rules (FWD-03) (<see cref="AlgorithmDeclarationBodies"/>).</para>
///
/// <para><b>Deferred-region state.</b> The one other equality-transparent fact an algorithm
/// value carries is <see cref="DeferredRegion"/>: the deferred module-elaboration region a
/// branch-body PLACEHOLDER stands for (B2c; null for every ordinary algorithm). It lives in
/// the same kind of slot, so a <c>with</c> copy of a placeholder is a view of the same
/// region with no registration step, while the front-end passes install a forked region
/// (the same loader facts plus their own context) on the output view they produce. Region
/// identity is NOT declaration identity: two placeholders cloned from one shared raw body
/// share a declaration and have two independent regions.</para>
/// </summary>
public closed record Algorithm
{
    // Written only by the constructor and by WithElaborationIdentity on its own fresh copy.
    private RuntimeStateSlot<DeclarationIdentity?> _declaration;
    private readonly RuntimeStateSlot<DeferredModuleRegion?> _deferredRegion;
    private Algorithm(DeclarationIdentity? declaration)
    {
        _declaration = new(declaration);
    }

    /// <summary>
    /// A copy of this algorithm under <paramref name="elaboration"/>, an identity of the SAME written declaration
    /// (<see cref="DeclarationIdentity.Written"/>): the one way a front-end pass gives an elaboration that changed its
    /// source's written body its own declaration identity (<see cref="FrontEndElaborations"/>). Everything else is the
    /// record copy's, so the copy keeps its spans, front-end marks and payload.
    /// </summary>
    internal Algorithm WithElaborationIdentity(DeclarationIdentity elaboration)
    {
        if (this is Builtin || Declaration is not { } declaration || !ReferenceEquals(declaration.Written, elaboration.Written))
            throw new InvalidOperationException("An elaboration identity must belong to the algorithm's own written declaration.");
        var copy = this with { };
        copy._declaration = new(elaboration);
        return copy;
    }

    /// <summary>
    /// The identity of the written declaration this algorithm value represents: shared by
    /// every <c>with</c> copy of one constructed <see cref="User"/> or <see cref="Conditional"/>,
    /// distinct for every separately constructed one, and null for a <see cref="Builtin"/>
    /// (Lean: <c>Algorithm.declarationId</c>, <c>none</c> for <c>.builtin</c>). Compared by
    /// reference. Runtime-only: it takes no part in record equality.
    /// </summary>
    internal DeclarationIdentity? Declaration => _declaration.Value;

    /// <summary>
    /// [HOST] B2c: the deferred module-elaboration region this algorithm value is the
    /// placeholder body of, or null for every ordinary algorithm (Lean has no counterpart:
    /// its input model has no external modules and no demand timing). Set by the module
    /// loader when it defers a load-bearing branch body, and REPLACED — never registered
    /// anywhere — by each front-end pass on the output view it produces for that placeholder
    /// (<see cref="DeferredModuleRegion.WithStructure"/> and its siblings fork the region
    /// with the pass's own context). Every <c>with</c> copy of a placeholder carries the same
    /// region object through the record copy constructor: the evaluator's parent wiring and
    /// the flat-binder equivalent of a one-clause family read the very state machine the
    /// branch body carries, so one materialization serves them all. Takes no part in record
    /// equality, hashing, or printing, and is not a structural child: no traversal follows it.
    /// </summary>
    internal DeferredModuleRegion? DeferredRegion
    {
        get => _deferredRegion.Value;
        init => _deferredRegion = new(value);
    }

    private readonly RuntimeStateSlot<OutputSpreadMarker?> _outputSpread;

    /// <summary>
    /// The declaration-level OUTPUT-SPREADING MARKER of the written declaration this algorithm is
    /// the body of (<c>A(x, y)* = x, y</c>, <c>A* = …</c>, every clause of a family), or null. A
    /// front-end fact only: implicit-argument resolution spreads every eligible call that statically
    /// resolves to a marked declaration (<see cref="Expr.SequenceSpread.InsertedFor"/>), so after
    /// elaboration a marked program IS the program with those stars written, and evaluation never
    /// reads this. Set by the parser on the body it builds, carried by every <c>with</c> copy and by
    /// the alias the front end forms from the body (<see cref="Alias(User, Expr)"/>); a host-built
    /// algorithm has none. Takes no part in record equality, hashing, or printing (Lean has no
    /// counterpart: it receives the inserted spreads).
    /// </summary>
    internal OutputSpreadMarker? OutputSpread
    {
        get => _outputSpread.Value;
        init => _outputSpread = new(value);
    }

    // All three slots are the ONE equality-transparent storage shape for carried state
    // (RuntimeStateSlot<T>): the record copy constructor copies the one-reference value
    // automatically, and only the PRIVATE SLOT is transparent, never the value exposed
    // above (a declaration token's ordinary Equals, dictionaries, and LINQ all retain
    // reference identity).

    // ── Native record equality over record-valued fields (RecordGraphEquality) ──
    // The scope-owning variants hold a parent scope, and an alias its target expression: they
    // describe their fields through the members below, exactly as Expr's variants do, and declare
    // Equals(T) and GetHashCode() over the iterative walk. A builtin keeps its synthesized members.

    /// <summary>The number of this record's own record-valued fields (0 for a variant with none).</summary>
    internal int RecordChildCount() => this switch
    {
        User or Conditional => 1,
        Alias => 2,
        Builtin => 0,
    };

    /// <summary>The record-valued field at <paramref name="index"/>, in declaration order; possibly null.</summary>
    internal virtual object? RecordChild(int index) => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>Whether one segment of this record's fields equals <paramref name="other"/>'s (see <see cref="Expr.RecordFieldsEqual"/>).</summary>
    internal virtual bool RecordFieldsEqual(Algorithm other, int segment) => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>The synthesized hash over segment 0 (see <see cref="Expr.RecordHashStart"/>).</summary>
    internal virtual int RecordHashStart() => throw RecordGraphEquality.NoRecordChildren(this);

    /// <summary>The hash with a record-valued field and the segment after it folded in (see <see cref="Expr.RecordHashAfterChild"/>).</summary>
    internal virtual int RecordHashAfterChild(int index, int hash, int childHash)
        => RecordGraphEquality.CombineChild(hash, childHash);

    /// <summary>
    /// The ONE diagnostic-transparency test: true for an algorithm the FRONT END synthesized
    /// as assignment-deconstruction plumbing rather than one the programmer wrote — the
    /// hoisted <c>$deconstruct$N</c> right-hand-side source and each target's inline
    /// projection helper (<see cref="User.IsSyntheticDeconstructionPlumbing"/>). Neither is a
    /// callable, property, or value the KatLang programmer wrote or can name: both exist only
    /// because <c>x, *y, z = RHS</c> is elaborated into ordinary properties and calls.
    ///
    /// <para>Such a frame is DIAGNOSTICALLY TRANSPARENT: the generic evaluation-context
    /// enrichment that describes a user-semantic frame ("while evaluating call to F",
    /// "while evaluating property P") must not describe it. The deconstruction's own shape
    /// failures are phrased against the WRITTEN pattern by
    /// <see cref="DeconstructionBindingContext"/>, and every other failure belongs to the
    /// user-written expression that actually raised it.</para>
    ///
    /// <para>Transparency is decided by this STRUCTURAL parser provenance and never by the
    /// synthetic name's spelling, so a written identifier can never be suppressed for
    /// resembling one, and a user-authored anonymous algorithm (a host-built inline
    /// <c>{ ... }</c> callee) is never mistaken for plumbing. Diagnostics only: the
    /// structured error kind, its payload, and every source span are unchanged, and no
    /// evaluation semantics depend on it. Not part of the Lean model (Lean's elaborated tree
    /// is ordinary properties and calls, and Lean does not model C# user-facing context
    /// rendering).</para>
    /// </summary>
    internal static bool IsSyntheticDeconstructionFrame(Algorithm? algorithm)
        => algorithm is User { IsSyntheticDeconstructionPlumbing: true };

    /// <summary>
    /// Replace the parameter list of a user-defined algorithm by name, keeping the existing
    /// patterns of names already present and appending fresh captures for new names.
    /// Clause elaboration uses this to preserve ignored binders such as
    /// <c>K(a, b) = a</c>, where <c>b</c> must remain part of the ordinary call
    /// interface even though it is unused in the body.
    /// Lean: <c>Algorithm.withParams</c> — a TOTAL functional update that is the identity on
    /// <c>.builtin</c>, <c>.conditional</c>, and <c>.alias</c>, which have no parameter list (this is the
    /// modeled behavior, not a fallback).
    /// </summary>
    public Algorithm WithParams(IReadOnlyList<string> parameters) => this switch
    {
        User user => user with { ParameterPatterns = MergeParameterPatterns(user.ParameterPatterns, parameters) },
        Builtin or Conditional or Alias => this,
    };

    /// <summary>
    /// <see cref="WithParams(IReadOnlyList{string})"/> with diagnostic-only
    /// provenance for the parameters that were inferred from unresolved
    /// identifiers (see <see cref="ImplicitParameterProvenance"/>). Only
    /// newly created captures consult the map; existing declared patterns are
    /// preserved untouched, so provenance can never attach to an explicit
    /// parameter.
    /// </summary>
    internal Algorithm WithParams(
        IReadOnlyList<string> parameters,
        IReadOnlyDictionary<string, ImplicitParameterProvenance>? inferredProvenance) => this switch
        {
            User user => user with
            {
                ParameterPatterns = MergeParameterPatterns(user.ParameterPatterns, parameters, inferredProvenance),
            },
            Builtin or Conditional or Alias => this,
        };

    /// <summary>
    /// Replace a user-defined algorithm's parameter list with one flat capture per
    /// declaration (Lean: <c>withParameterPatterns (ParameterPattern.fromParameters ps)</c>);
    /// the identity on <see cref="Builtin"/>, <see cref="Conditional"/>, and <see cref="Alias"/>.
    /// </summary>
    public Algorithm WithParameters(IReadOnlyList<ParameterDeclaration> parameters)
        => this switch
        {
            User user => user with { ParameterPatterns = ParameterPattern.FromDeclarations(parameters) },
            Builtin or Conditional or Alias => this,
        };

    /// <summary>
    /// Replace a user-defined algorithm's stored parameter patterns — its ONE parameter
    /// channel, from which <see cref="User.Parameters"/> and <see cref="User.Params"/> are
    /// derived. Lean: <c>Algorithm.withParameterPatterns</c>, the identity on
    /// <c>.builtin</c>, <c>.conditional</c>, and <c>.alias</c>.
    /// </summary>
    public Algorithm WithParameterPatterns(IReadOnlyList<ParameterPattern> parameterPatterns) => this switch
    {
        User user => user with { ParameterPatterns = parameterPatterns },
        Builtin or Conditional or Alias => this,
    };

    /// <summary>
    /// Replace a SCOPE BODY's own <c>open</c> targets and declarations — those of a user algorithm
    /// or a callable alias, the two variants that own both (Lean: the <c>opens</c> and
    /// <c>properties</c> fields of <c>Algorithm.mk</c> and <c>Algorithm.alias</c>) — as a
    /// <c>with</c> copy of the SAME variant: the declaration identity, parent, module-root mark and
    /// every other carried field stay, including a user's parameter patterns, explicit-list bit and
    /// output and an alias's target row and elaborated target facts. The lists are stored as given,
    /// never copied. A builtin owns no scope and a family's opens are not a scope body's, so either
    /// receiver is a caller defect rather than a silent identity. A front-end rewrite with no Lean
    /// counterpart (Lean's tree is already elaborated).
    /// </summary>
    internal Algorithm WithOwnScope(IReadOnlyList<Expr> opens, IReadOnlyList<Property> properties) => this switch
    {
        User user => user with { Opens = opens, Properties = properties },
        Alias alias => alias with { Opens = opens, Properties = properties },
        Builtin or Conditional => throw new InvalidOperationException(
            $"Only a scope body (a user algorithm or a callable alias) has an own scope to replace, not a {GetType().Name}."),
    };

    /// <summary>
    /// <see cref="WithOwnScope"/> that also replaces the body's stored OUTPUT rows, read as the total
    /// <c>Output</c> accessor reads them: a user algorithm's output bundle, or an alias's ONE target
    /// row (Lean: <c>Algorithm.output (.alias …) = [target]</c>). An alias stays an alias with
    /// exactly one row, so any other row count is an internal defect that throws instead of
    /// truncating or inventing a target; a user is never turned into an alias or back. These are
    /// output rows only, not the complete written-row stream of <c>AstHelpers.WrittenRows</c>.
    /// </summary>
    internal Algorithm WithOwnScopeBody(
        IReadOnlyList<Expr> opens,
        IReadOnlyList<Property> properties,
        IReadOnlyList<Expr> rows) => this switch
        {
            User user => user with { Opens = opens, Properties = properties, Output = OutputBundle.From(rows) },
            Alias alias => rows.Count == 1
                ? alias with { Opens = opens, Properties = properties, Target = rows[0] }
                : throw new InvalidOperationException(
                    $"A callable alias has exactly one written row, its target reference; a rewrite produced {rows.Count}."),
            Builtin or Conditional => throw new InvalidOperationException(
                $"Only a scope body (a user algorithm or a callable alias) has an own scope to replace, not a {GetType().Name}."),
        };

    /// <summary>One flat normal capture per name. Lean: <c>Algorithm.normalParameters</c>.</summary>
    internal static IReadOnlyList<ParameterPattern> NormalParameters(IEnumerable<string> names)
        => names.Select(static name => (ParameterPattern)new CaptureParameterPattern(name)).ToList();

    internal static IReadOnlyList<ParameterPattern> MergeParameterPatterns(
        IReadOnlyList<ParameterPattern> oldPatterns,
        IReadOnlyList<string> newParameterNames,
        IReadOnlyDictionary<string, ImplicitParameterProvenance>? inferredProvenance = null)
    {
        var oldCaptures = ParameterPattern.SelectCapturesSkippingBarrenNodes(oldPatterns);
        if (newParameterNames.Take(oldCaptures.Count).SequenceEqual(oldCaptures.Select(static capture => capture.Name)))
        {
            var merged = oldPatterns.ToList();
            foreach (var name in newParameterNames.Skip(oldCaptures.Count))
                merged.Add(CreateMergedCapture(name, inferredProvenance));
            return merged;
        }

        // Lean's parameterForName? selects the first capture of a repeated name.
        // Host-built patterns can repeat names; total parameter updates must not throw.
        var existingByName = new Dictionary<string, ParameterDeclaration>(StringComparer.Ordinal);
        foreach (var parameter in oldCaptures)
            existingByName.TryAdd(parameter.Name, parameter);
        return newParameterNames
            .Select(name => existingByName.TryGetValue(name, out var parameter)
                ? (ParameterPattern)parameter.ToPattern()
                : CreateMergedCapture(name, inferredProvenance))
            .ToList();
    }

    private static CaptureParameterPattern CreateMergedCapture(
        string name,
        IReadOnlyDictionary<string, ImplicitParameterProvenance>? inferredProvenance)
        => new(new ParameterDeclaration(name)
        {
            InferredProvenance = inferredProvenance is not null && inferredProvenance.TryGetValue(name, out var provenance)
                ? provenance
                : null,
        });

    /// <summary>
    /// Elaborate a whole same-name clause family after all of its clauses are
    /// known. This is the real ordinary-vs-conditional decision boundary.
    ///
    /// A same-name clause group elaborates as ordinary only when it contains
    /// exactly one clause and that sole head is a supported explicit parameter pattern.
    /// Otherwise the whole family remains conditional. This is intentional:
    /// later clauses may force the entire family to stay conditional, for
    /// example <c>F(0) = 0</c> followed by <c>F(x) = 1</c>.
    ///
    /// <para><b>Normative Lean (Q-35, owner decision 2026-11-30).</b> Lean's
    /// <c>Algorithm.elaborateClauseGroup</c> is normative for a complete ordered group of
    /// clauses representable in both models: this method must build the algorithm it builds
    /// from the same clauses. The front-end decision differential applies it to the very
    /// clauses the parser passes here and compares the result with this method's (formal
    /// correspondence ledger FD-11).
    /// <see cref="User.HasExplicitParameterList"/>, set below, is C# front-end metadata
    /// with no Lean counterpart.</para>
    /// </summary>
    public static Algorithm ElaborateClauseGroup(IReadOnlyList<CondBranch> clauses)
    {
        if (clauses.Count == 1 && clauses[0].Pattern.TryGetOrdinaryClauseParameterPatterns() is { } explicitParameterPatterns)
        {
            // Lean: `branch.body.withParameterPatterns patterns` — the written head becomes the
            // body's CLOSED explicit parameter list. The update is total: a body that is not a
            // user algorithm has no parameter list and is returned as it is (Lean's
            // withParameterPatterns is the identity on .builtin, .conditional, and .alias).
            return clauses[0].Body switch
            {
                User body => body with
                {
                    ParameterPatterns = explicitParameterPatterns,
                    HasExplicitParameterList = true,
                },
                Builtin or Conditional or Alias => clauses[0].Body,
            };
        }

        if (clauses.Count == 0)
            return new Conditional(Parent: null, Opens: [], Branches: []);

        // Open ownership for a clause family is BRANCH-OWNED: an `open` written inside a
        // clause body stays owned by that branch body, which is the location every
        // consumer (parameter detection, implicit-argument resolution, exposure, and
        // evaluator lookup) actually resolves through, and it provides its names to that
        // body and its nested scopes only — never to a sibling branch (MOD-05). The family
        // itself owns no opens (Lean `Algorithm.elaborateClauseGroup`: `opens := []`).
        //
        // The conditional previously ALSO received `clauses[0].Body.Opens`, so clause 0's
        // open expressions stayed reachable through BOTH Conditional.Opens and
        // Branches[0].Body.Opens. That copy was not merely redundant: the family scope is
        // the parent level of EVERY selected branch, so clause 0's opens reached its
        // sibling branches (a sibling read clause 0's inline-open member, and a copied
        // named target was re-resolved from the family's scope). It was also actively
        // harmful: an open target can itself contain a nested algorithm (notably under
        // malformed recovery such as an unclosed `(open(...`), so the duplicate ownership
        // made the same subtree reachable by two paths per nesting level.
        // ImplicitArgumentResolver and PropertyExposureResolver rebuild each path
        // independently, so a linear-size reference DAG unfolded into an exponential
        // (2^depth) tree.
        //
        // Giving every source-derived open exactly one owner removes the duplication at
        // its source rather than memoizing it away in every frontend visitor.
        var parent = clauses[0].Body.Parent;
        var conditionalBranches = clauses
            .Select(branch => branch with { Body = branch.Body.WithParams([]) })
            .ToList();

        return new Conditional(
            parent,
            Opens: [],
            conditionalBranches);
    }

    /// <summary>
    /// Convenience wrapper for an already-known single-clause group.
    /// Front-ends must not use this while parsing a same-name clause family
    /// incrementally; they should first collect the full group and then call
    /// <see cref="ElaborateClauseGroup(IReadOnlyList{CondBranch})"/>.
    /// </summary>
    public static Algorithm ElaborateClauseDefinition(Pattern pattern, Algorithm body)
        => ElaborateClauseGroup([new CondBranch(pattern, body)]);

    /// <summary>
    /// User-defined algorithm. Corresponds to <c>Algorithm.mk</c> in the Lean specification
    /// and owns exactly its fields: <see cref="Parent"/>, <see cref="ParameterPatterns"/>,
    /// <see cref="Opens"/>, <see cref="Properties"/>, and <see cref="Output"/>.
    ///
    /// <para><b>One parameter channel.</b> <see cref="ParameterPatterns"/> is the ONE stored
    /// parameter representation (Lean's <c>parameterPatterns</c> field). The flat
    /// declaration list <see cref="Parameters"/> (Lean <c>parameters</c>) and the name list
    /// <see cref="Params"/> (Lean <c>params</c>) are LIVE projections computed from it on
    /// every read, never stored: they cannot diverge from the patterns, and a host that
    /// keeps and later mutates the caller-owned pattern list (or a nested
    /// <see cref="SequenceValueParameterPattern.Items"/> list) sees the current state through
    /// every projection and every <c>with</c> copy. Whether that list was WRITTEN as an
    /// explicit, closed parameter list is the one further fact,
    /// <see cref="HasExplicitParameterList"/>.</para>
    ///
    /// Parser elaboration may also predeclare parameters here for recursive
    /// capture/sequence-value clause syntax such as <c>Apply(f) = f(4)</c>,
    /// <c>PairSum((x, y)) = x + y</c>, or
    /// <c>CountSequenceValue((*values)) = values.count</c>.
    /// </summary>
    public sealed record User : Algorithm
    {
        private RuntimeStateSlot<CompletedStructurePublication?> _completedStructure;

        /// <summary>Completed lookup metadata; equality-transparent and never an AST child.</summary>
        internal CompletedStructurePublication? CompletedStructure
        {
            get => _completedStructure.Value;
            set => _completedStructure = new(value);
        }

        public User(
            ScopeCtx? Parent,
            IReadOnlyList<ParameterPattern> ParameterPatterns,
            IReadOnlyList<Expr> Opens,
            IReadOnlyList<Property> Properties,
            OutputBundle Output)
            : base(new DeclarationIdentity())
        {
            this.Parent = Parent;
            this.ParameterPatterns = ParameterPatterns;
            this.Opens = Opens;
            this.Properties = Properties;
            this.Output = Output;
        }

        /// <summary>
        /// The VALUE VIEW of a runtime-target alias (META-S3-2, M4★): the same written declaration
        /// (<see cref="Algorithm.Declaration"/>), wired where the alias is, with the alias's own opens and
        /// declarations and its one row as its output — exactly the open body the alias was elaborated from.
        /// A runtime alias whose binding cell projects NO callable identity (a value-only row: a value
        /// parameter, a member path's miss) normalizes to it — an identity of any arity is followed instead
        /// (L-RUN) — so no consumer receives the unresolved alias again; its zero-supply invocation answers
        /// the cell's VALUE, never a rerun of the row. Lean: <c>Algorithm.aliasPropertyView</c>.
        /// </summary>
        internal User(Alias alias)
            : base(alias.Declaration)
        {
            Parent = alias.Parent;
            ParameterPatterns = [];
            Opens = alias.Opens;
            Properties = alias.Properties;
            Output = OutputBundle.From([alias.Target]);
            IsModuleElaborated = alias.IsModuleElaborated;
        }

        /// <summary>Lean: the <c>parent</c> field of <c>Algorithm.mk</c>.</summary>
        public ScopeCtx? Parent { get; init; }

        /// <summary>
        /// The stored top-level recursive parameter patterns for ordinary call binding —
        /// the algorithm's ONE parameter channel (Lean: the <c>parameterPatterns</c> field of
        /// <c>Algorithm.mk</c>). <see cref="Parameters"/> and <see cref="Params"/> derive from
        /// it. The list instance is caller-owned and read through on every projection.
        /// </summary>
        public IReadOnlyList<ParameterPattern> ParameterPatterns { get; init; }

        /// <summary>
        /// The flat capture declarations of <see cref="ParameterPatterns"/>, left to right and
        /// depth first, duplicates included (Lean: <c>Algorithm.parameters a =
        /// (parameterPatterns a).flatMap ParameterPattern.captures</c>). A fresh projection of
        /// the CURRENT patterns on every read, never a cache: an empty stored pattern list
        /// returns the shared empty list; flat captures use one array of stored declarations,
        /// and nested groups use the iterative flatten. Count-only consumers read
        /// <see cref="ParameterCount"/> without allocating a flattened projection (flat lists
        /// allocate nothing; nested groups use an explicit traversal stack).
        /// </summary>
        public IReadOnlyList<ParameterDeclaration> Parameters
        {
            get
            {
                var patterns = ParameterPatterns;
                var count = patterns.Count;
                if (count == 0)
                    return [];

                // Fast path for the overwhelmingly common flat list: one array of the stored
                // declarations. A nested sequence-value pattern takes the general flatten.
                var declarations = new ParameterDeclaration[count];
                for (var index = 0; index < declarations.Length; index++)
                {
                    if (patterns[index] is not CaptureParameterPattern capture)
                        return ParameterPattern.FlattenCaptures(patterns);
                    declarations[index] = capture.Parameter;
                }

                return declarations;
            }
        }

        /// <summary>
        /// The parameter names, in order, duplicates included: exactly
        /// <c>Parameters.Select(parameter => parameter.Name)</c> (Lean: <c>Algorithm.params</c>).
        /// A fresh projection of the CURRENT <see cref="ParameterPatterns"/> on every read,
        /// never a cache: a host-built algorithm keeps its caller-owned pattern list and this
        /// reads through to it (<c>LoopStrategyPreparationTests.HostOwnedCallableMetadata_*</c>),
        /// which no stored derived copy could honor. The cost stays where the evaluator pays
        /// it: an empty stored pattern list returns the shared empty list without allocating,
        /// and a flat capture list allocates one array per read. Nested groups use the
        /// iterative flatten plus a name array; they do not share the flat allocation bound.
        /// </summary>
        public IReadOnlyList<string> Params
        {
            get
            {
                var patterns = ParameterPatterns;
                var count = patterns.Count;
                if (count == 0)
                    return [];

                var names = new string[count];
                for (var index = 0; index < names.Length; index++)
                {
                    if (patterns[index] is not CaptureParameterPattern capture)
                        return NamesOf(ParameterPattern.FlattenCaptures(patterns));
                    names[index] = capture.Parameter.Name;
                }

                return names;
            }
        }

        private static string[] NamesOf(IReadOnlyList<ParameterDeclaration> parameters)
        {
            var names = new string[parameters.Count];
            for (var index = 0; index < names.Length; index++)
                names[index] = parameters[index].Name;
            return names;
        }

        /// <summary>
        /// <c>Parameters.Count</c> without materializing the projection (Lean:
        /// <c>(Algorithm.params a).length</c>): the capture count of the CURRENT
        /// <see cref="ParameterPatterns"/>, allocation-free for a flat pattern list.
        /// </summary>
        internal int ParameterCount => ParameterPattern.CountCaptures(ParameterPatterns);

        /// <summary>
        /// <c>ParameterCount &gt; 0</c> without counting (<see cref="ParameterPattern.HasAnyCapture"/>):
        /// stops at the first capture, and is linear in the distinct pattern nodes of a host-built
        /// signature that shares structural nodes.
        /// </summary>
        internal bool HasAnyParameter => ParameterPattern.HasAnyCapture(ParameterPatterns);

        /// <summary>Lean: the <c>opens</c> field of <c>Algorithm.mk</c>.</summary>
        public IReadOnlyList<Expr> Opens { get; init; }

        /// <summary>Lean: the <c>properties</c> field of <c>Algorithm.mk</c>.</summary>
        public IReadOnlyList<Property> Properties { get; init; }

        /// <summary>
        /// The algorithm's output as an <see cref="OutputBundle"/> — ordered
        /// original written expression rows. The algorithm is the scope-owning
        /// DEFINITION of this bundle; the bundle itself owns no scope.
        /// Lean: the <c>output</c> field of <c>Algorithm.mk</c>.
        /// </summary>
        public OutputBundle Output { get; init; }

        /// <summary>
        /// True when <see cref="ParameterPatterns"/> is a WRITTEN explicit parameter list
        /// (<c>F(a, (b, c), *rest) = …</c>, or an assignment deconstruction's target helper):
        /// a CLOSED direct-call interface — the front end lifts no implicit parameter into
        /// it, reports an unresolved name inside the body as undeclared instead, and
        /// classifies every capture as an explicit parameter.
        /// False for an inferred (implicit) signature, whose captures were promoted from the
        /// body's unresolved names or lifted from a callee. A lifted declaration can retain
        /// the callee's source span; explicitness belongs to this owner, not the capture. Set by
        /// <see cref="ElaborateClauseGroup"/> when a single ordinary clause head becomes the
        /// body's parameter list. A front-end fact with no Lean counterpart (Lean's tree is
        /// already elaborated); it replaces the former parallel <c>ExplicitParameters</c> /
        /// <c>ExplicitParameterPatterns</c> lists, which were always either empty or equal to
        /// the stored parameter channel.
        /// </summary>
        public bool HasExplicitParameterList { get; init; }

        private readonly RuntimeStateSlot<int?> _forwardingParameterStart;

        /// <summary>
        /// Q-04 (decided September 28 2026): the index of the first <see cref="ParameterPatterns"/>
        /// entry that AUTOMATIC PARAMETER FORWARDING appended — a parameter the owner receives only
        /// so that it can hand it on to a referenced callee that needs it (implicit lifting) — or
        /// null when forwarding appended none. The patterns before it are the ones NAME RESOLUTION
        /// established (written, or inferred from the body's own unresolved names); only those can
        /// be what a written name denotes (<see cref="NameResolutionParameterPatterns"/>).
        /// A forwarded parameter is an ordinary parameter of the owner for every CALLER — arity,
        /// order, binding, activation — but it never changes what an existing name refers to: a
        /// written name keeps the binding name resolution gave it, however its owner's signature
        /// was completed afterwards. Set only by <see cref="ImplicitArgumentResolver"/>; a front-end
        /// fact with no Lean counterpart (Lean's tree is already elaborated), carried in an
        /// equality-transparent slot so every <c>with</c> copy keeps it and record equality stays
        /// the structural identity.
        /// </summary>
        internal int? ForwardingParameterStart
        {
            get => _forwardingParameterStart.Value;
            init => _forwardingParameterStart = new(value);
        }

        /// <summary>
        /// The <see cref="ParameterPatterns"/> NAME RESOLUTION established — every pattern before
        /// <see cref="ForwardingParameterStart"/>, or all of them when forwarding appended none.
        /// These are the parameter bindings a written name in this body (or in a body nested in
        /// it) can denote, and the ones automatic forwarding in a nested body may reuse.
        /// </summary>
        internal IReadOnlyList<ParameterPattern> NameResolutionParameterPatterns
            => ForwardingParameterStart is { } start && start < ParameterPatterns.Count
                ? ParameterPatterns.Take(start).ToArray()
                : ParameterPatterns;

        /// <summary>
        /// Q-42 (decided 2026-11-28): for a PROGRAM ROOT whose inferred signature still requires a
        /// supplied argument, the root inputs each written output row requires
        /// (<see cref="KatLang.RootRowInputs"/>); null for every other algorithm, for a host-built
        /// root, and for a root none of whose output rows requires an input. Set only by the
        /// exposure pass for the eager compilation's root and read only by the root-program
        /// contract (<c>Evaluator.EvalWiredRootProgramCounted</c>), which then stops at the first
        /// requiring row instead of rejecting the root before any row. A front-end fact of the
        /// root, so it rides on the publication the root already carries
        /// (<see cref="CompletedStructurePublication.RootRowInputs"/>) and NOT in a field of its
        /// own: a field here is paid by every algorithm copy a run makes, and only one root has
        /// the fact. The publication sits in an equality-transparent slot, so every <c>with</c>
        /// copy (root wiring included) keeps it and record equality stays the structural identity.
        /// Lean: the <c>rootRows</c> argument of <c>runResultM</c>.
        /// </summary>
        internal RootRowInputs? RootRowInputs => _completedStructure.Value?.RootRowInputs is { } inputs && inputs.AppliesTo(this)
            ? inputs : null;

        /// <summary>
        /// Check whether the property list contains duplicate property names.
        /// Returns the first duplicate name found, or null if all names are unique.
        /// Lean: Algorithm.findDuplicatePropName (the <c>.mk</c> case; the other
        /// constructors have no properties). Allocation-free for a short property list
        /// (<see cref="AlgorithmAccessors.FirstDuplicatePropertyName"/>). The evaluator's admission asks
        /// the same verdict of every level of a submitted program (THE DUPLICATE NAME RULE,
        /// <see cref="DuplicatePropertyNames"/>), whose property this names. A host-built
        /// list can hold a property whose name is null: when the first duplicate is such a nameless
        /// property, the duplicated name is itself null, so this also returns null, while
        /// admission refuses the program (<see cref="EvalError.DuplicateProperty"/> with a null name).
        /// </summary>
        public string? FindDuplicatePropName()
            => AlgorithmAccessors.FirstDuplicatePropertyName(Properties);

        private readonly object? _assignmentGroup;
        private readonly int _assignmentTargetIndex;

        /// <summary>
        /// Non-null exactly for the synthetic inline helper the parser elaborates ONE
        /// target of an assignment deconstruction (<c>x, *y, z = RHS</c>) into: the
        /// deconstruction group the helper belongs to and the index of the target it
        /// projects, as one unit (see <see cref="KatLang.AssignmentDeconstructionTarget"/>).
        /// Null for every other algorithm. Its compact private storage is copied by
        /// <c>with</c>, so record transformations preserve it without allocating metadata
        /// objects or enlarging every ordinary algorithm with a nullable struct field.
        /// Not part of the Lean model:
        /// the group and index drive a run-scoped reuse mechanism (the shared bind of
        /// the group's N targets), and the helper identity is diagnostics-only
        /// (binding failures are phrased against the written assignment pattern instead
        /// of the anonymous helper call — wording only, the structured error kind is
        /// unchanged).
        /// </summary>
        internal AssignmentDeconstructionTarget? AssignmentDeconstructionTarget
        {
            get => _assignmentGroup is { } group ? new(group, _assignmentTargetIndex) : null;
            init
            {
                if (value is { Group: null })
                    throw new ArgumentException("A deconstruction target requires a group identity.", nameof(value));
                _assignmentGroup = value?.Group;
                _assignmentTargetIndex = value?.Index ?? 0;
            }
        }

        /// <summary>
        /// Non-null exactly for the parser-synthesized <c>$deconstruct$N</c> property that
        /// hoists an assignment deconstruction's right-hand side (<c>x, *y, z = RHS</c>) so it
        /// is evaluated once and shared by the target helpers: the number of output rows the
        /// ENCLOSING body had written when the deconstruction was parsed, i.e. the right-hand
        /// side is written before that body's output row of this index (equal to the row
        /// count when it follows every row). The right-hand side is written as an expression
        /// of the enclosing body, so the front end elaborates this algorithm's output rows
        /// as rows of the enclosing algorithm IN WRITTEN ORDER (<c>AstHelpers.WrittenRows</c>
        /// merges them by this index — never by source spans, which an imported module view
        /// does not carry) — its free names become that algorithm's implicit parameters
        /// (read back through the inherited value environment) and its sibling references
        /// lift in that algorithm's context — and the property itself stays a zero-parameter
        /// shared source. Not part of the Lean model (the elaborated tree is an ordinary
        /// zero-parameter property).
        /// </summary>
        internal int? AssignmentDeconstructionRowIndex { get; init; }

        /// <summary>True for the hoisted right-hand side of an assignment deconstruction; see <see cref="AssignmentDeconstructionRowIndex"/>.</summary>
        internal bool IsAssignmentDeconstructionSource => AssignmentDeconstructionRowIndex is not null;

        /// <summary>
        /// The two marks above together: true for either algorithm shape the parser
        /// synthesizes as assignment-deconstruction PLUMBING — the hoisted
        /// <c>$deconstruct$N</c> source and each target's inline projection helper. Read
        /// through <see cref="Algorithm.IsSyntheticDeconstructionFrame"/>, which states the
        /// one diagnostic rule this provenance decides.
        /// </summary>
        internal bool IsSyntheticDeconstructionPlumbing
            => IsAssignmentDeconstructionSource || AssignmentDeconstructionTarget is not null;

        /// <summary>
        /// True for a module root spliced into the tree by load elaboration — the mark of
        /// an IMPORT VIEW. The spliced module is LOCATIONLESS (<c>ModuleLoader.ToImportView</c>
        /// clears every source location of the fetched module's tree, whose spans were
        /// positioned in the MODULE's text and mean nothing in the loading document), so
        /// this mark is what the front end and the semantic model recognize an import by:
        /// a front-end diagnostic raised against imported content is positioned at the
        /// import site the pass reached the view through (<see cref="ImportSite"/>), and
        /// the semantic model treats the whole marked subtree — at every nesting depth,
        /// modules opened by the module included — as module-provided: it emits no scope
        /// regions, declaration occurrences, reference sites, or classification sites for
        /// it, and a document reference to one of its members resolves to a locationless
        /// target. When this algorithm itself is the semantic model's root, its own mark is
        /// ignored (it still carries no positions) and only nested imports are suppressed.
        /// Not part of the Lean model — no observable evaluation semantics depend on it.
        /// </summary>
        internal bool IsModuleElaborated { get; init; }

        /// <summary>
        /// THE WRITTEN-BRACE FACT (M4★, ALIAS-UNIFY-1, October 2026): <c>true</c> for a body the parser
        /// read from a written brace block <c>{ … }</c> — a definition <c>A = { … }</c> adopts it, an
        /// inline <c>{ … }</c> keeps it — and never for an unbraced body (<c>A = R</c>, <c>A = (R)</c>),
        /// the root, a recovery block or a synthesized one. It decides whether an open body whose one
        /// row is an algorithm reference elaborates to a TRANSPARENT REFERENCE or a STRUCTURAL
        /// FORWARDING CARRIER (<see cref="Alias.IsReference"/>). A front-end fact carried by every
        /// <c>with</c> copy and compared by record equality — two bodies that differ only in their
        /// braces are different algorithms; Lean receives only the resulting alias kind.
        /// </summary>
        internal bool IsWrittenBlock { get; init; }

        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>
        /// Record equality, as synthesized, without recursion on the <see cref="Parent"/> chain; the
        /// pattern, open, property and output collections compare as collections.
        /// </summary>
        public bool Equals(User? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Parent;

        internal override bool RecordFieldsEqual(Algorithm other, int segment)
        {
            var user = (User)other;
            return segment == 0
                ? base.Equals(other) && RecordGraphEquality.FieldEquals(_completedStructure, user._completedStructure)
                : RecordGraphEquality.FieldEquals(ParameterPatterns, user.ParameterPatterns)
                    && RecordGraphEquality.FieldEquals(Opens, user.Opens)
                    && RecordGraphEquality.FieldEquals(Properties, user.Properties)
                    && RecordGraphEquality.FieldEquals(Output, user.Output)
                    && RecordGraphEquality.FieldEquals(HasExplicitParameterList, user.HasExplicitParameterList)
                    && RecordGraphEquality.FieldEquals(_forwardingParameterStart, user._forwardingParameterStart)
                    && RecordGraphEquality.FieldEquals(_assignmentGroup, user._assignmentGroup)
                    && RecordGraphEquality.FieldEquals(_assignmentTargetIndex, user._assignmentTargetIndex)
                    && RecordGraphEquality.FieldEquals(AssignmentDeconstructionRowIndex, user.AssignmentDeconstructionRowIndex)
                    && RecordGraphEquality.FieldEquals(IsModuleElaborated, user.IsModuleElaborated)
                    && RecordGraphEquality.FieldEquals(IsWrittenBlock, user.IsWrittenBlock);
        }

        internal override int RecordHashStart() => RecordGraphEquality.Combine(base.GetHashCode(), _completedStructure);

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
        {
            hash = RecordGraphEquality.CombineChild(hash, childHash);
            hash = RecordGraphEquality.Combine(hash, ParameterPatterns);
            hash = RecordGraphEquality.Combine(hash, Opens);
            hash = RecordGraphEquality.Combine(hash, Properties);
            hash = RecordGraphEquality.Combine(hash, Output);
            hash = RecordGraphEquality.Combine(hash, HasExplicitParameterList);
            hash = RecordGraphEquality.Combine(hash, _forwardingParameterStart);
            hash = RecordGraphEquality.Combine(hash, _assignmentGroup);
            hash = RecordGraphEquality.Combine(hash, _assignmentTargetIndex);
            hash = RecordGraphEquality.Combine(hash, AssignmentDeconstructionRowIndex);
            hash = RecordGraphEquality.Combine(hash, IsModuleElaborated);
            return RecordGraphEquality.Combine(hash, IsWrittenBlock);
        }
    }

    /// <summary>
    /// Built-in algorithm. Corresponds to <c>Algorithm.builtin</c> in the Lean specification
    /// and owns exactly its identity. A builtin is not a written declaration and has no
    /// <see cref="Declaration"/> token; it has no scope, parameters, properties, or output.
    /// </summary>
    public sealed record Builtin(BuiltinId Id) : Algorithm(declaration: null);

    /// <summary>
    /// Conditional algorithm with ordered pattern branches.
    /// Corresponds to <c>Algorithm.conditional</c> in the Lean specification and owns
    /// exactly its fields: <see cref="Parent"/>, <see cref="Opens"/>, and <see cref="Branches"/>
    /// (a family has no parameter list, properties, or output of its own — its branch bodies do).
    /// At call time the argument supply is formed like every call's (explicit spreads
    /// evaluated, every other argument a suspended computation) and its count checked;
    /// the branch patterns are then tried in source order against those same arguments,
    /// and an argument is evaluated only when a pattern inspects it (a literal,
    /// structural or repeated-name position) — a plain binder binds it unevaluated.
    /// The first matching branch body is evaluated.
    /// If no branch matches, evaluation fails with <c>NoMatchingBranch</c>.
    ///
    /// <para><b>Full-input-specification rule</b>: each branch pattern <c>Name(...)</c>
    /// is the complete input specification of that branch. A branch's own level does
    /// NOT infer additional implicit parameters from free identifiers. All branch inputs
    /// must appear in the pattern. Unused bound names are allowed. Grace <c>~</c> is
    /// not permitted in branch patterns or on the branch's own level; an algorithm
    /// nested in a branch body is an ordinary independent owner whose own inferred
    /// parameters may carry Grace and are never added to the branch (Q-16 G-O).</para>
    ///
    /// <para><b>Uniform top-level arity invariant</b>: all branches of the same
    /// conditional algorithm must have the same top-level pattern arity
    /// (as defined by <see cref="Pattern.TopLevelArity"/>). Nested internal
    /// pattern structure may vary, but the outer number of inputs must remain
    /// consistent. This preserves a unified outer call interface.</para>
    ///
    /// <para><b>Uniform top-level output arity invariant</b>: all branches of the
    /// same conditional algorithm must have the same top-level output arity
    /// (as defined by <see cref="CondBranch.TopLevelOutputArity"/>). Nested
    /// internal output structure may vary, but the outer number of outputs must
    /// remain consistent. This preserves a unified output interface across
    /// branches. Conditional algorithms are not ad hoc overloading by varying
    /// result shape.</para>
    ///
    /// <para><b>Clause elaboration rule</b>: front-ends should call
    /// <see cref="ElaborateClauseGroup(IReadOnlyList{CondBranch})"/> when
    /// lowering <c>Name(pattern) = body</c>. The ordinary-vs-conditional split
    /// is decided for the whole same-name clause group, not per clause. A
    /// group elaborates to <see cref="User"/> only when it contains exactly
    /// one clause and that sole head is a supported explicit parameter pattern.
    /// Multi-clause families and literal/mixed heads such as
    /// <c>F(0) = 0</c> / <c>F(x) = 1</c> remain <see cref="Conditional"/>.</para>
    /// </summary>
    public sealed record Conditional : Algorithm
    {
        private RuntimeStateSlot<CompletedStructurePublication?> _completedStructure;

        /// <summary>Completed lookup metadata; equality-transparent and never an AST child.</summary>
        internal CompletedStructurePublication? CompletedStructure
        {
            get => _completedStructure.Value;
            set => _completedStructure = new(value);
        }

        public Conditional(
            ScopeCtx? Parent,
            IReadOnlyList<Expr> Opens,
            IReadOnlyList<CondBranch> Branches)
            : base(new DeclarationIdentity())
        {
            this.Parent = Parent;
            this.Opens = Opens;
            this.Branches = Branches;
        }

        /// <summary>Lean: the <c>parent</c> field of <c>Algorithm.conditional</c>.</summary>
        public ScopeCtx? Parent { get; init; }

        /// <summary>Lean: the <c>opens</c> field of <c>Algorithm.conditional</c>.</summary>
        public IReadOnlyList<Expr> Opens { get; init; }

        /// <summary>Lean: the <c>branches</c> field of <c>Algorithm.conditional</c>.</summary>
        public IReadOnlyList<CondBranch> Branches { get; init; }

        /// <summary>
        /// Check whether the branch list contains match-equivalent patterns.
        /// Returns true if a duplicate is found.
        /// Lean: Algorithm.hasDuplicateBranchPatterns (the <c>.conditional</c> case; the
        /// other constructors have no branches).
        /// </summary>
        public bool HasDuplicateBranchPatterns()
            => HasDuplicatePatterns(Branches, observations: null, CancellationToken.None);

        /// <summary>
        /// The ONE duplicate-head decision over an explicit branch list, shared by the public
        /// <see cref="HasDuplicateBranchPatterns()"/> and the evaluator's run-local family preparation,
        /// which decides it ONCE per run per branch list and observes the run's cancellation token
        /// here. Cancellation surfaces as <see cref="OperationCanceledException"/> carrying
        /// <paramref name="cancellationToken"/>; it is never a verdict. The work is AST-bounded and
        /// uncharged (no step or structural unit), like the structural preflight.
        /// </summary>
        internal static bool HasDuplicatePatterns(
            IReadOnlyList<CondBranch> branches,
            PatternComparisonObservations? observations,
            CancellationToken cancellationToken)
        {
            // Single pass over the shared duplicate index: a branch duplicates an earlier one
            // exactly when its pattern fails to enter the index (the ordered branch list is
            // untouched). The boolean equals the all-pairs scan's because match-equivalence is a
            // genuine equivalence relation, so one representative per class suffices. The index
            // uses ordered canonical keys and binder maps (see its precise worst-case bound),
            // independently of any hash (SEC-03; no bucket an attacker or a host-built AST could flood).
            if (branches.Count < 2)
                return false;

            var seen = new PatternMatchEquivalenceIndex(observations);
            for (var i = 0; i < branches.Count; i++)
            {
                if (!seen.TryAdd(branches[i].Pattern, cancellationToken))
                    return true;
            }
            return false;
        }

        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>
        /// Record equality, as synthesized, without recursion on the <see cref="Parent"/> chain; the
        /// open and branch collections compare as collections.
        /// </summary>
        public bool Equals(Conditional? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => Parent;

        internal override bool RecordFieldsEqual(Algorithm other, int segment)
        {
            var family = (Conditional)other;
            return segment == 0
                ? base.Equals(other) && RecordGraphEquality.FieldEquals(_completedStructure, family._completedStructure)
                : RecordGraphEquality.FieldEquals(Opens, family.Opens) && RecordGraphEquality.FieldEquals(Branches, family.Branches);
        }

        internal override int RecordHashStart() => RecordGraphEquality.Combine(base.GetHashCode(), _completedStructure);

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
        {
            hash = RecordGraphEquality.CombineChild(hash, childHash);
            hash = RecordGraphEquality.Combine(hash, Opens);
            return RecordGraphEquality.Combine(hash, Branches);
        }
    }

    /// <summary>
    /// AN ALIAS (FWD-02 binding indirection, October 1 2026; M4★ whole-algorithm transport, ALIAS-UNIFY-1,
    /// October 2026). Corresponds to <c>Algorithm.alias</c> in the Lean specification and owns exactly its
    /// fields: <see cref="Parent"/>, <see cref="Opens"/>, <see cref="Properties"/>, the written
    /// <see cref="Target"/> reference and <see cref="IsReference"/>.
    ///
    /// <para>A non-root OPEN body — a named definition or an inline block with no written parameter list
    /// and no parameter of its own after inference — whose ONE written row is a bare reference <c>F</c> is
    /// an alias when name resolution selects ONE algorithm identity, OF ANY ARITY (a parameterized user
    /// algorithm, a zero-parameter property, a builtin, a clause family, a Math member, a host operation,
    /// or another alias, so a chain normalizes to one target). The front end
    /// (<see cref="ImplicitArgumentResolver"/>) produces this node; nothing is synthesized: an alias has no
    /// parameter list, no inherited signature and no wrapper call. An unbraced row with nothing declared
    /// or opened beside it is a TRANSPARENT REFERENCE (<see cref="IsReference"/>): every observation —
    /// structural identity, members, open provider, invocation, bare VALUE, publication origin — is the
    /// target's. Written braces, the body's own declarations or opens, or a loaded module's root make a
    /// STRUCTURAL FORWARDING CARRIER: its structure — its declaration, its activation and its members, its
    /// own <see cref="Properties"/> only, never its target's — is its own, while every explicit invocation
    /// forwards its exact supplied computations freshly to the target, resolved in the carrier's scope at
    /// its declaring activation.</para>
    ///
    /// <para><b>No entry of its own.</b> Neither kind owns a zero-argument cache entry (OD-E): a bare read
    /// is the target's bare read under the target's own owner and activation, and a call publishes under
    /// the target's origin. The evaluator normalizes an alias where it resolves a binding (one chase per
    /// purpose: INVOCATION, STRUCTURE, VALUE); an alias is not an invocation and charges no step or
    /// depth.</para>
    ///
    /// <para><see cref="Target"/> is a STATIC PATH — a name (<see cref="Expr.Resolve"/>) or an
    /// argumentless structural dot path whose head is a name or a block — or a RUNTIME ROW
    /// (<see cref="AliasTargetRows.IsRuntimeRow"/>, META-S3-2): a parameter reference, an argumentless
    /// <c>.Algorithm</c> link, or an argumentless parameter-rooted member path, whose callable identity
    /// is known only at run time. A RUNTIME-TARGET ALIAS is an alias whose own target is a runtime row;
    /// its callable is the identity its ONE binding cell projects — a cell with the lifetime of the same
    /// row's property cache entry (per owning invocation for an exported alias, run-scoped outside
    /// any owning call, per declaring binding identity for a local-only alias) — OF ANY ARITY
    /// (M4★), and when the cell projects none the alias is its VALUE VIEW (<see cref="User(Alias)"/>),
    /// whose zero-supply invocation returns that cell's VALUE, never a rerun of the row. A host-built alias whose target is
    /// anything else, or whose static targets form a cycle, is rejected before evaluation
    /// (<see cref="EvalError.IllegalInEval"/>).</para>
    /// </summary>
    public sealed record Alias : Algorithm
    {
        private RuntimeStateSlot<CompletedStructurePublication?> _completedStructure;

        /// <summary>Completed lookup metadata; equality-transparent and never an AST child.</summary>
        internal CompletedStructurePublication? CompletedStructure
        {
            get => _completedStructure.Value;
            set => _completedStructure = new(value);
        }

        public Alias(
            ScopeCtx? Parent,
            IReadOnlyList<Expr> Opens,
            IReadOnlyList<Property> Properties,
            Expr Target)
            : base(new DeclarationIdentity())
        {
            this.Parent = Parent;
            this.Opens = Opens;
            this.Properties = Properties;
            this.Target = Target;
        }

        /// <summary>
        /// The alias the front end elaborates one written declaration into: the SAME declaration
        /// as the open body <paramref name="body"/> it replaces (one written declaration keeps one
        /// <see cref="Algorithm.Declaration"/> token through elaboration), with that body's scope.
        /// </summary>
        internal Alias(User body, Expr target)
            : base(body.Declaration)
        {
            Parent = body.Parent;
            Opens = body.Opens;
            Properties = body.Properties;
            Target = target;
            IsModuleElaborated = body.IsModuleElaborated;
            // The written declaration keeps its own marker: a carrier's is its own, and a marked
            // reference is the front end's OutputSpreadMarkerOnAlias error, never a silent drop.
            OutputSpread = body.OutputSpread;
            // Only a bare written reference is transparent: a body that owns a namespace of its own —
            // written braces, its own declarations or opens, or a loaded module's root (a source unit,
            // Q-31) — keeps its structure as a forwarding carrier.
            IsReference = !body.IsWrittenBlock && !body.IsModuleElaborated && body.Properties.Count == 0 && body.Opens.Count == 0;
        }

        /// <summary>
        /// THE ALIAS KIND (M4★, ALIAS-UNIFY-1, October 2026). <c>true</c> — a TRANSPARENT REFERENCE, the
        /// unbraced <c>A = R</c>: every observation of the alias is <c>R</c>'s — its structural identity,
        /// members, open providers, invocation, bare VALUE and publication origin. <c>false</c> — a
        /// STRUCTURAL FORWARDING CARRIER, the written braces <c>A = { R }</c> (own declarations allowed,
        /// an inline <c>{ R }</c> too): its STRUCTURE is its own (its declaration and activation, its own
        /// <see cref="Properties"/> only — no inheritance — and its own public declarations for
        /// <c>open</c>) while every explicit invocation forwards its exact supplied computations FRESHLY
        /// to <c>R</c>'s target and its bare VALUE delegates to the target's bare view. Neither kind owns a
        /// zero-argument cache entry. A host-built alias is a reference unless the host sets this to
        /// <c>false</c>. Lean: the <c>reference</c> field of <c>Algorithm.alias</c>.
        /// </summary>
        public bool IsReference { get; init; } = true;

        /// <summary>Lean: the <c>parent</c> field of <c>Algorithm.alias</c>.</summary>
        public ScopeCtx? Parent { get; init; }

        /// <summary>Lean: the <c>opens</c> field of <c>Algorithm.alias</c>: the alias body's own <c>open</c> targets.</summary>
        public IReadOnlyList<Expr> Opens { get; init; }

        /// <summary>
        /// Lean: the <c>properties</c> field of <c>Algorithm.alias</c>: what the alias body itself
        /// declares (normally nothing; <c>A = { F(x) = x * 100 ⏎ F }</c> declares <c>F</c>). These are a
        /// carrier's only members — never its target's; a transparent reference declares none, and its
        /// members are its target's (M4★).
        /// </summary>
        public IReadOnlyList<Property> Properties { get; init; }

        /// <summary>
        /// Lean: the <c>target</c> field of <c>Algorithm.alias</c>: the written row naming the
        /// callable, resolved in the alias's own scope.
        /// </summary>
        public Expr Target { get; init; }

        /// <summary>
        /// The <see cref="User.IsModuleElaborated"/> mark of the body this alias was elaborated
        /// from: true for a module root spliced by load elaboration whose one row is an alias row.
        /// </summary>
        internal bool IsModuleElaborated { get; init; }

        private readonly RuntimeStateSlot<AliasTargetCell?> _resolvedTarget;

        /// <summary>
        /// The FRONT END's facts about the callable <see cref="Target"/> resolved to when the alias
        /// was elaborated — its identity, kind, lifting signature and written name — which every
        /// later front-end question asked of the alias (argument roles, formula lifting, bare
        /// forwarding, another alias) and the editor read instead of the alias's own (empty)
        /// signature. Null for a host-built alias (the evaluator resolves <see cref="Target"/>
        /// itself and never reads this). A front-end fact with no Lean counterpart. Read from
        /// <see cref="ResolvedTargetCell"/>, so it is the processed target's once that target is processed.
        /// </summary>
        internal ImplicitArgumentResolver.AliasTarget? ResolvedTarget => _resolvedTarget.Value?.Target;

        /// <summary>
        /// The cell <see cref="ResolvedTarget"/> is read from (<see cref="AliasTargetCell"/>), shared by an alias whose target
        /// is this alias's and by every <c>with</c> copy. Equality-transparent.
        /// </summary>
        internal AliasTargetCell? ResolvedTargetCell
        {
            get => _resolvedTarget.Value;
            init => _resolvedTarget = new(value);
        }

        private readonly RuntimeStateSlot<AliasStructureCell?> _resolvedStructure;

        /// <summary>
        /// The FRONT END's static STRUCTURE of a transparent reference (M4★, ALIAS-UNIFY-1): the algorithm
        /// its structure chase reaches when it was elaborated — references followed through their own
        /// recorded structures, a structural carrier the end (its own members, never its target's) — so
        /// static member navigation (<c>A.K</c> with <c>A = Lib</c> is <c>Lib.K</c>) agrees with the
        /// evaluator's <c>ResolveAliasStructure</c>. Null for a carrier (its structure is itself), a
        /// runtime-target alias (no static structure) and a host-built alias. Read from
        /// <see cref="ResolvedStructureCell"/>, so it is the processed body once the body it reaches is processed.
        /// </summary>
        internal Algorithm? ResolvedStructure => _resolvedStructure.Value?.Structure;

        /// <summary>
        /// The cell <see cref="ResolvedStructure"/> is read from, shared by every reference whose structure is
        /// this one's (<see cref="AliasStructureCell"/>) and by every <c>with</c> copy. Equality-transparent, like
        /// <see cref="ResolvedTarget"/>.
        /// </summary>
        internal AliasStructureCell? ResolvedStructureCell
        {
            get => _resolvedStructure.Value;
            init => _resolvedStructure = new(value);
        }

        private readonly RuntimeStateSlot<bool> _hasRuntimeTarget;

        /// <summary>
        /// The FRONT END's classification of an alias whose callable identity is known only at run
        /// time (FWD-02 runtime-target alias, META-S3-2): its own row is a runtime row
        /// (<see cref="AliasTargetRows.IsRuntimeRow"/>), or its static row names another such alias (a
        /// chain). Such an alias has no <see cref="ResolvedTarget"/> — no known arity, lifting
        /// signature, forwarding contract or static target identity — and every front-end question
        /// asked of it is answered as for its ordinary zero-parameter property; the editor presents an
        /// unknown signature. The namespace gate reads it; callable normalization still decides each runtime
        /// step by the written row and structural route, exactly as Lean does. Equality-transparent, like
        /// <see cref="ResolvedTarget"/>.
        /// </summary>
        internal bool HasRuntimeTarget
        {
            get => _hasRuntimeTarget.Value;
            init => _hasRuntimeTarget = new(value);
        }

        private RuntimeStateSlot<ScopeCtx?> _wiredOpenScope;

        /// <summary>
        /// The plain head scope created with an evaluator wiring that has opens. The input alias
        /// may be shared by hosts. Only the newly wired copy receives a scope. A later record
        /// copy can carry this slot, so the scope identifies its wiring by reference.
        /// </summary>
        internal ScopeCtx? WiredOpenScope
        {
            get => _wiredOpenScope.Value is { } scope && ReferenceEquals(scope.Owner, this) ? scope : null;
            set => _wiredOpenScope = new(value);
        }

        protected override bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

        /// <summary>
        /// Record equality, as synthesized, without recursion on the <see cref="Parent"/> chain or on
        /// <see cref="Target"/>; the open and property collections compare as collections.
        /// </summary>
        public bool Equals(Alias? other)
            => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

        /// <inheritdoc />
        public override int GetHashCode() => RecordGraphEquality.HashOf(this);

        internal override object? RecordChild(int index) => index == 0 ? Parent : Target;

        internal override bool RecordFieldsEqual(Algorithm other, int segment)
        {
            var alias = (Alias)other;
            return segment switch
            {
                0 => base.Equals(other)
                    && RecordGraphEquality.FieldEquals(_completedStructure, alias._completedStructure)
                    && RecordGraphEquality.FieldEquals(IsReference, alias.IsReference),
                1 => RecordGraphEquality.FieldEquals(Opens, alias.Opens) && RecordGraphEquality.FieldEquals(Properties, alias.Properties),
                _ => RecordGraphEquality.FieldEquals(IsModuleElaborated, alias.IsModuleElaborated)
                    && RecordGraphEquality.FieldEquals(_resolvedTarget, alias._resolvedTarget)
                    && RecordGraphEquality.FieldEquals(_resolvedStructure, alias._resolvedStructure)
                    && RecordGraphEquality.FieldEquals(_hasRuntimeTarget, alias._hasRuntimeTarget)
                    && RecordGraphEquality.FieldEquals(_wiredOpenScope, alias._wiredOpenScope),
            };
        }

        internal override int RecordHashStart()
            => RecordGraphEquality.Combine(RecordGraphEquality.Combine(base.GetHashCode(), _completedStructure), IsReference);

        internal override int RecordHashAfterChild(int index, int hash, int childHash)
        {
            hash = RecordGraphEquality.CombineChild(hash, childHash);
            if (index == 0)
            {
                hash = RecordGraphEquality.Combine(hash, Opens);
                return RecordGraphEquality.Combine(hash, Properties);
            }

            hash = RecordGraphEquality.Combine(hash, IsModuleElaborated);
            hash = RecordGraphEquality.Combine(hash, _resolvedTarget);
            hash = RecordGraphEquality.Combine(hash, _resolvedStructure);
            hash = RecordGraphEquality.Combine(hash, _hasRuntimeTarget);
            return RecordGraphEquality.Combine(hash, _wiredOpenScope);
        }
    }
}

/// <summary>
/// The RUNTIME ROWS of a callable alias (FWD-02 runtime-target aliases, META-S3-2): the argumentless
/// reference shapes whose CALLABLE is the NEED-06 runtime projection of a supplied cell, exactly the
/// META-S3-1 runtime projection sources — a parameter reference (its own cell), an argumentless edge
/// spelled <c>Algorithm</c> whose intrinsic route is not statically excluded (a link), and an
/// argumentless member path whose head is a parameter (a structural hit transports the member's
/// identity; a miss is a computed value with none). <see cref="IsRuntimeRowShape"/> is the shape
/// alone (Lean: <c>Expr.isRuntimeAliasRow</c>); <see cref="IsRuntimeRow"/> also reads the front end's
/// structural verdict, so an <c>Algorithm</c> edge whose receiver statically declares that member is
/// the ordinary static path it denotes (the run decides it member-first just the same).
/// </summary>
internal static class AliasTargetRows
{
    internal static bool IsRuntimeRow(Expr target)
        => IsRuntimeRowShape(target)
            && !(target is Expr.DotCall edge && !IsParamHeaded(edge.Target)
                && edge.EffectiveMissSelection() == LexicalFallbackSelection.Never);

    /// <summary>The runtime-row SHAPE (Lean: <c>Expr.isRuntimeAliasRow</c>).</summary>
    internal static bool IsRuntimeRowShape(Expr target)
        => target is Expr.Param
            || (target is Expr.DotCall { Args: null } edge && (edge.UsesDotAlgorithmIntrinsic() || IsParamHeaded(edge.Target)));

    /// <summary>A parameter, or an argumentless member path rooted at one (Lean: <c>Expr.isParamHeaded</c>).</summary>
    internal static bool IsParamHeaded(Expr expr)
    {
        while (expr is Expr.DotCall { Args: null } inner)
            expr = inner.Target;
        return expr is Expr.Param;
    }

    /// <summary>
    /// The targets pre-evaluation admits (FWD-02): a static path (<see cref="StaticAliasTargets.IsStaticPath"/>)
    /// or a runtime row. Lean: <c>Expr.isAliasTarget</c>.
    /// </summary>
    internal static bool IsAdmitted(Expr target)
        => StaticAliasTargets.IsStaticPath(target) || IsRuntimeRow(target);
}

/// <summary>
/// The recorded TARGET of a callable alias (<see cref="Algorithm.Alias.ResolvedTarget"/>), shared by an alias whose target is
/// another alias's (<c>C = A</c>) — a front-end fact with no Lean counterpart. An alias elaborated while its target is a
/// written body not yet processed — the body enclosing it (<c>R = { public a = R ⏎ … }</c>) or an unsettled sibling — records
/// the target as that body reads, PENDING until implicit-argument resolution completes it with the target as the processed
/// body reads (its lifted parameters included), so lifting, forwarding, roles and the editor read the processed target.
/// </summary>
internal sealed class AliasTargetCell
{
    private AliasTargetCell(ImplicitArgumentResolver.AliasTarget? target, bool pending)
    {
        Target = target;
        IsPending = pending;
    }

    /// <summary>A target known when it is recorded.</summary>
    internal static AliasTargetCell Of(ImplicitArgumentResolver.AliasTarget? target) => new(target, pending: false);

    /// <summary>A target that is a written body not yet processed, as it reads now.</summary>
    internal static AliasTargetCell PendingOn(ImplicitArgumentResolver.AliasTarget target) => new(target, pending: true);

    /// <summary>The target: as the written body reads while pending, then as the processed one reads.</summary>
    internal ImplicitArgumentResolver.AliasTarget? Target { get; private set; }

    internal bool IsPending { get; private set; }

    /// <summary>Records the target as the processed body reads (once; a completed cell is final).</summary>
    internal void Complete(ImplicitArgumentResolver.AliasTarget? processed)
    {
        if (!IsPending)
            return;
        Target = processed;
        IsPending = false;
    }
}

/// <summary>
/// One dot edge parameter detection stamped as a miss the runtime receiver decides (MAY) while a report it makes holds
/// only for a CERTAIN miss (<see cref="Expr.DotCall.ProvisionalMiss"/>, M4★): the receiver may be a body whose structure
/// only implicit-argument resolution decides (a link-row body, a navigated body whose head an enclosing body may infer),
/// whose miss it then decides; any other MAY receiver (a parameter's) stays the runtime's. Detection attaches the checks
/// that wait on the edge (<see cref="Depend"/>); resolution registers, where it rewrites the edge, how the miss is
/// decided from the PROCESSED receiver (<see cref="Register"/>), and decides it — once, after it processed every body
/// (<see cref="IsCertain"/>), so the decision never depends on the processing order — and then lets go of both
/// (<see cref="Release"/>), so the published tree that keeps the cell reaches no pass state (SEC-S1). One per detection
/// input edge and the scope that reads it (a host tree may share one body under two scopes, whose receivers may
/// differ): every rewrite of the edge in that scope shares it. A front-end fact with no Lean counterpart.
/// </summary>
internal sealed class ProvisionalMiss
{
    private Func<bool>? _decider;
    private bool? _certain;
    private List<DeferredFallbackCheck>? _checks;

    /// <summary>The checks that wait on this edge, in the order detection made them.</summary>
    internal IReadOnlyList<DeferredFallbackCheck> Checks => _checks is null ? [] : _checks;

    /// <summary>Whether the cell still holds a decider or checks — the passes' state (tests: released after resolution).</summary>
    internal bool HoldsPassState => _decider is not null || _checks is not null;

    /// <summary>Detection: <paramref name="check"/> waits on this edge.</summary>
    internal void Depend(DeferredFallbackCheck check) => (_checks ??= []).Add(check);

    /// <summary>Resolution, where it rewrites the edge: how the miss is decided (the first registration stands).</summary>
    internal void Register(Func<bool> decider) => _decider ??= decider;

    /// <summary>
    /// Whether the miss is certain — decided once, when first asked, which is after resolution processed every body; an
    /// edge resolution never rewrote stays one the runtime receiver decides.
    /// </summary>
    internal bool IsCertain => _certain ??= _decider?.Invoke() ?? false;

    /// <summary>
    /// Resolution, once every check waiting on the edge is made: drops the decider and the checks — the closures over
    /// both passes' state — keeping only a decision already taken.
    /// </summary>
    internal void Release()
    {
        _decider = null;
        _checks = null;
    }
}

/// <summary>
/// A check parameter detection defers until implicit-argument resolution has decided the provisional misses it waits
/// on (<see cref="ProvisionalMiss"/>): made once, when resolution has processed every body, into the place in its
/// diagnostic list detection reserved for it (<see cref="DiagnosticBag.ReserveAnchor"/>). A front-end fact with no Lean
/// counterpart.
/// </summary>
internal sealed class DeferredFallbackCheck(Action commit)
{
    private bool _committed;

    /// <summary>Makes the check (once).</summary>
    internal void Commit()
    {
        if (_committed)
            return;
        _committed = true;
        commit();
    }
}

/// <summary>
/// The recorded static STRUCTURE of a transparent reference (<see cref="Algorithm.Alias.ResolvedStructure"/>, M4★),
/// shared by every reference whose structure is the same reference's (<c>C = A</c> reads A's cell) — a front-end fact
/// with no Lean counterpart. A reference elaborated while the body its structure chase reaches is still unprocessed —
/// the body enclosing it (<c>R = { public a = R ⏎ … }</c>) or a member of a sibling cycle — records that WRITTEN body,
/// PENDING until implicit-argument resolution completes it (<see cref="Complete"/>); the processed body then replaces
/// it, so a structure read after resolution is never an input body. A pending structure is read statically, never
/// navigated as if processed (its members are written bodies too).
/// </summary>
internal sealed class AliasStructureCell
{
    private AliasStructureCell(Algorithm? structure, bool pending)
    {
        Structure = structure;
        IsPending = pending;
    }

    /// <summary>A structure known when it is recorded (null: none statically known).</summary>
    internal static AliasStructureCell Of(Algorithm? structure) => new(structure, pending: false);

    /// <summary>A structure that is the processed form of the written body <paramref name="written"/>, not yet processed.</summary>
    internal static AliasStructureCell PendingOn(Algorithm written) => new(written, pending: true);

    /// <summary>The structure: the written body while pending, then the processed one.</summary>
    internal Algorithm? Structure { get; private set; }

    internal bool IsPending { get; private set; }

    /// <summary>Records the processed form of the pending written body (once; a completed cell is final).</summary>
    internal void Complete(Algorithm? processed)
    {
        if (!IsPending)
            return;
        Structure = processed;
        IsPending = false;
    }
}

/// <summary>
/// The assignment-deconstruction target a synthetic inline helper projects
/// (<see cref="Algorithm.User.AssignmentDeconstructionTarget"/>): <paramref name="Group"/>
/// is the stable identity token shared by all N target helpers of one
/// <c>x0, ..., x{N-1} = RHS</c> (a fresh token per deconstruction, minted at parse), by
/// which the run-scoped deconstruction binding cache binds the shared N-capture pattern
/// once per group per binding context instead of once per demanded target;
/// <paramref name="Index"/> is the zero-based position of this helper's target within
/// the group, i.e. the capture it projects out of the shared ordered bind. The two are
/// one unit because neither is meaningful without the other. Not part of the Lean model.
/// </summary>
internal readonly record struct AssignmentDeconstructionTarget(object Group, int Index);

/// <summary>
/// Parser-origin signature of a deconstruction group. A record copy retains the group token,
/// but replacing its pattern list cannot thereby certify the replacement as parser lowering.
/// AST lists must remain unchanged during evaluation, like every other evaluator input.
/// </summary>
internal sealed class AssignmentDeconstructionGroup(IReadOnlyList<ParameterPattern> patterns)
{
    internal IReadOnlyList<ParameterPattern> Patterns { get; } = patterns;
}

/// <summary>
/// The identity of ONE written declaration (<see cref="Algorithm.Declaration"/>): minted by
/// the constructor of every <see cref="Algorithm.User"/> and <see cref="Algorithm.Conditional"/>
/// and carried unchanged by every record copy, or of one front-end ELABORATION of a written declaration
/// (<see cref="NewElaboration"/>, owner decision of 2026-12-09, option 2). Within one submitted program
/// it identifies ONE written body (<see cref="AlgorithmDeclarationBodies"/>, owner decision of 2026-12-08,
/// option 4): a record copy given another body must be constructed anew instead. Ordinary equality and hashing
/// are REFERENCE identity, including in collections. Algorithm's private storage slot excludes the
/// token from synthesized record equality; semantic consumers never see that slot. Lean:
/// <c>PropertyIdentity</c> as an <c>Algorithm.declarationId</c>, where the C# object reference
/// plays the role of the number assigned at run preparation.
/// </summary>
internal sealed class DeclarationIdentity
{
    /// <summary>A written declaration: its own <see cref="Written"/> declaration.</summary>
    internal DeclarationIdentity() => Written = this;

    private DeclarationIdentity(DeclarationIdentity written) => Written = written;

    /// <summary>
    /// The written declaration this identity came from: itself for a written declaration, and for an ELABORATION
    /// IDENTITY (<see cref="NewElaboration"/>) the declaration whose written body the front end elaborated. The
    /// front end's static structure (scope keys, provider identities, its publications) and the tooling that points
    /// at source read this link; evaluation and admission read the identity itself.
    /// </summary>
    internal DeclarationIdentity Written { get; }

    /// <summary>Whether this identity is a front-end elaboration of another written declaration.</summary>
    internal bool IsElaboration => !ReferenceEquals(Written, this);

    /// <summary>
    /// A fresh declaration identity for an elaboration that changed the written body of this identity's declaration
    /// (<see cref="FrontEndElaborations"/>): distinct from every other identity, with the same <see cref="Written"/>
    /// declaration.
    /// </summary>
    internal DeclarationIdentity NewElaboration() => new(Written);

    public override string ToString()
        => IsElaboration
            ? $"declaration#{System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(this):x8}(of {Written})"
            : $"declaration#{System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(this):x8}";
}

/// <summary>
/// One written declaration-level OUTPUT-SPREADING MARKER: the <c>*</c> directly after a
/// declaration's name or its parameter list (<c>A* = x, y</c>, <c>A(x, y)* = x, y</c>). It
/// changes no algorithm — parameters, inference, body and result value stay what they are —
/// only how the FRONT END elaborates calls to the declaration: every eligible call it resolves
/// statically to the declaration (through transparent aliases) is spread where a written <c>*</c>
/// would stand (<see cref="Expr.SequenceSpread.InsertedFor"/>). <see cref="DeclarationName"/> is the
/// declared name and <see cref="Span"/> the written marker (absent in a module's locationless
/// import view); both serve diagnostics only. A C#-only front-end fact with no Lean counterpart.
/// </summary>
internal sealed record OutputSpreadMarker(string DeclarationName, SourceSpan? Span);

internal sealed record ExplicitParameterOutputViolation(SourceSpan? Span);

/// <summary>
/// One violation found by the shared pre-evaluation validation walk over a
/// preconstructed AST. Lean: <c>AdmissionViolation</c> in <c>lean/KatLang.lean</c>, the
/// closed violation type of the public admission check (<c>checkProgramAdmission</c>), which
/// <c>runResultM</c> runs before any evaluation. The evaluator's translation to
/// <see cref="EvalError"/> (<c>Evaluator.PreEvaluationValidationError</c>) is Lean's
/// <c>AdmissionViolation.toError</c>. Lean's two host-token cases have no kind here (a C# host
/// scope is an object, and the Lean encoder gives it its token by reference), nor do Lean's four
/// internal step cases <c>internalMaterializer</c>, <c>internalMapElement</c>,
/// <c>internalFilterVerdict</c> and <c>internalTakeVerdict</c> (a tree holding one of the internal
/// pipeline steps <c>materializedBuiltin</c>, <c>mappedBuiltin</c>, <c>keptBuiltin</c> or
/// <c>takenBuiltin</c>, builtins C# does not have: its lazy-list stages compute positions and
/// verdicts, and <c>Evaluator.MaterializeValue</c> reads a list whole), nor do Lean's declaration identity
/// cases <c>propertyIdentityConflict</c> and <c>ownerViewConflict</c> (option D, 2026-12-07) and its owner view
/// open case <c>ownerOpensConflict</c> (owner decision of 2026-12-08, option 4): a Lean tree states its property
/// and owner identities explicitly, while a C# view IS its component lists (<see cref="Evaluation.Caching.StructuralOwnerIdentity"/>)
/// and the C# encoder derives the Lean identities from object references, which satisfy the three rules by
/// construction. The algorithm body rule of the same decision is a kind here
/// (<see cref="PreEvaluationAstViolation.AlgorithmBodyConflict"/>, Lean <c>algorithmBodyConflict</c>): a C#
/// <c>with</c> copy keeps its declaration whatever body it is given. The duplicate name rule (owner decision of
/// 2026-12-10, option A-1) is a kind here too (<see cref="PreEvaluationAstViolation.DuplicateProperty"/>, Lean
/// <c>duplicateProperty</c>). <see cref="PreEvaluationAstViolation.MetaClauseBinder"/> has no Lean case.
/// A C# <c>closed</c> record: its sealed nested records are its only kinds, so the
/// evaluator's translation to <see cref="EvalError"/> names each one with no catch-all arm.
/// </summary>
internal closed record PreEvaluationAstViolation
{
    private PreEvaluationAstViolation() { }

    /// <summary>Lean: <c>Error.explicitParamsRequireOutput</c>.</summary>
    internal sealed record ExplicitParametersWithoutOutput(SourceSpan? Span) : PreEvaluationAstViolation
    {
        /// <summary>
        /// The parser's anchor when <see cref="Span"/> is absent although the list was
        /// written: the first parameter that has a source span, else the enclosing
        /// property's declaration (a recovered head's first parameter can be the
        /// spanless recovery binder). Parse diagnostics use it; the evaluator's error
        /// keeps <see cref="Span"/>.
        /// </summary>
        public SourceSpan? WrittenAnchor { get; init; }
    }

    /// <summary>Lean: <c>Error.branchArityMismatch name expected actual</c>.</summary>
    internal sealed record ConditionalBranchArityMismatch(string AlgorithmName, int Expected, int Actual) : PreEvaluationAstViolation;

    /// <summary>Lean: <c>Error.branchOutputArityMismatch name expected actual</c>.</summary>
    internal sealed record ConditionalBranchOutputArityMismatch(string AlgorithmName, int Expected, int Actual) : PreEvaluationAstViolation;

    /// <summary>
    /// A parameter pattern or branch pattern holding a one-item SEQUENCE pattern (the singleton
    /// rule; the parser reports <see cref="DiagnosticCode.SingletonSequencePattern"/> for the
    /// written form, so only a host-built tree or a recovered tree handed to the evaluator reaches
    /// this). <see cref="Span"/> is the offending group's exact written extent, if it has one. Lean:
    /// <c>Error.illegalInEval singletonSequencePatternMessage</c>.
    /// </summary>
    internal sealed record SingletonSequencePattern(SourceSpan? Span) : PreEvaluationAstViolation;

    /// <summary>
    /// A parameter-pattern level holding more than one collecting capture (X-02: the binders
    /// allocate a level around ONE movable collector). The parser reports
    /// <see cref="DiagnosticCode.InvalidCollectingBinding"/> for a written head and formula lifting
    /// for an inferred signature, so only a host-built tree reaches this. Lean:
    /// <c>Error.illegalInEval multipleCollectingBindingsPerLevelMessage</c>.
    /// </summary>
    internal sealed record MultipleCollectingCaptures() : PreEvaluationAstViolation;

    /// <summary>A repeated capture name including a collecting binding (X-02).</summary>
    internal sealed record RepeatedNameIncludesCollecting() : PreEvaluationAstViolation;

    /// <summary>
    /// A clause-family branch head holding a collecting binder DIRECTLY among its call arguments
    /// (<see cref="Pattern.HeadHasDirectCollector"/>; Q-47, decided 2026-11-27): a family has one
    /// fixed call arity. The parser reports <see cref="DiagnosticCode.InvalidCollectingBinding"/>
    /// for a written clause family and elaborates a single literal-free clause into a user
    /// algorithm, so only a host-built tree reaches this. A collecting binder inside a sequence or
    /// list pattern of an argument is valid and is held to the two collector rules of every
    /// signature (<see cref="MultipleCollectingCaptures"/>, <see cref="RepeatedNameIncludesCollecting"/>).
    /// Lean: <c>Error.illegalInEval familyDirectCollectorMessage</c>.
    /// </summary>
    internal sealed record CollectingClauseBinder() : PreEvaluationAstViolation;

    /// <summary>
    /// A misplaced META capture in a parameter-pattern list (CallReference S1): one inside a
    /// structural pattern, or one whose name the list binds again
    /// (<see cref="ParameterPattern.FindMetaViolation"/>). The parser reports
    /// <see cref="DiagnosticCode.InvalidMetaParameter"/> for a written head, so only a host-built tree
    /// reaches this. Lean: <c>Error.illegalInEval invalidMetaParameterMessage</c>.
    /// </summary>
    internal sealed record InvalidMetaParameter() : PreEvaluationAstViolation;

    /// <summary>
    /// A clause-family branch head holding a META binder (CallReference S1). The parser reports
    /// <see cref="DiagnosticCode.InvalidMetaParameter"/> for a written family. C#-only: Lean's
    /// clause binder has no META kind, so Lean's <c>AdmissionViolation</c> has no case for it. The
    /// evaluator translates it like <see cref="InvalidMetaParameter"/>, to the existing invalid-meta
    /// diagnostic (<c>IllegalInEval</c> with <c>Parser.InvalidMetaParameterDiagnostic</c>), the
    /// error Lean's <c>invalidMetaParameter</c> translates to.
    /// </summary>
    internal sealed record MetaClauseBinder() : PreEvaluationAstViolation;

    /// <summary>
    /// A callable alias whose written target is not a STATIC PATH — a name, or an argumentless
    /// structural dot path whose head is a name or a block (the front end only forms an alias over
    /// one, so only a host-built tree reaches this). Lean:
    /// <c>Error.illegalInEval (aliasTargetNotStaticPathMessage …)</c>.
    /// </summary>
    internal sealed record AliasTargetNotStaticPath(Expr Target) : PreEvaluationAstViolation;

    /// <summary>
    /// A callable alias whose target resolves — by the ownership-first property lookup over its own
    /// scope chain and structural member navigation — back to an alias already on its chain (the
    /// front end never forms one, so only a host-built tree reaches this). Lean:
    /// <c>Error.illegalInEval (aliasCycleMessage …)</c>.
    /// </summary>
    internal sealed record AliasCycle(Expr Target) : PreEvaluationAstViolation;

    /// <summary>
    /// A declaring level holding two callable aliases of ONE declaration identity whose written targets
    /// differ (FWD-03, owner decision of 2026-12-04): typically a record copy of an alias whose target
    /// was changed, placed beside the original. <see cref="FirstTarget"/> is the first target the level
    /// records for the declaration, <see cref="ConflictingTarget"/> the first one that disagrees with it
    /// (<see cref="AliasDeclarationTargets"/>). Only a host-built tree reaches this: elaboration gives
    /// every written declaration one identity and one target. Found before the validation walk. Lean:
    /// <c>Error.illegalInEval (aliasDeclarationConflictMessage …)</c>.
    /// </summary>
    internal sealed record AliasDeclarationConflict(Expr FirstTarget, Expr ConflictingTarget) : PreEvaluationAstViolation;

    /// <summary>
    /// A declaring level holding two callable aliases of ONE declaration identity with ONE written target whose other
    /// declaration fields differ (FWD-03, owner decision of 2026-12-07, option 2): typically a record copy of an alias
    /// switched between a transparent reference and a structural forwarding carrier
    /// (<see cref="Algorithm.Alias.IsReference"/>), or given other <c>open</c> targets or other own declarations,
    /// placed beside the original. <see cref="Target"/> is the conflicting alias's written target, <see cref="Field"/>
    /// the first differing field in the order kind, opens, declarations
    /// (<see cref="AliasDeclarationTargets.FieldDifference"/>), and <see cref="FirstIsReference"/> the earlier alias's
    /// kind. Only a host-built tree reaches this. Found by the alias declaration scan after every written-target
    /// conflict (<see cref="AliasDeclarationConflict"/>) and before the validation walk. Lean:
    /// <c>Error.illegalInEval (aliasDeclarationFieldConflictMessage …)</c>.
    /// </summary>
    internal sealed record AliasDeclarationFieldConflict(Expr Target, AliasDeclarationField Field, bool FirstIsReference)
        : PreEvaluationAstViolation;

    /// <summary>
    /// Two standalone algorithms (<see cref="Algorithm.User"/>, <see cref="Algorithm.Conditional"/>) of ONE declaration
    /// identity whose written bodies differ (owner decision of 2026-12-08, option 4): typically a record copy of an
    /// algorithm given other parameters, output rows or branches, placed beside the original. <see cref="Field"/> is
    /// the first differing part in the order kind, parameters, output, branches
    /// (<see cref="AlgorithmDeclarationBodies.BodyDifference"/>), and <see cref="FirstIsFamily"/> the earlier
    /// algorithm's kind. Opens, properties and the parent are views and wiring, never the body. Only a host-built tree
    /// reaches this. Found by the algorithm body scan after the alias declaration scan and before the validation walk.
    /// Lean: <c>Error.illegalInEval (algorithmBodyConflictMessage …)</c>.
    /// </summary>
    internal sealed record AlgorithmBodyConflict(AlgorithmBodyField Field, bool FirstIsFamily) : PreEvaluationAstViolation;

    /// <summary>
    /// A level of the program — the declarations of an algorithm or of a host-supplied parent scope — that declares
    /// ONE NAME TWICE (THE DUPLICATE NAME RULE, owner decision of 2026-12-10, option A-1,
    /// <see cref="DuplicatePropertyNames"/>). <see cref="Name"/> is the repeated name: the name of the level's first
    /// declaration, in declaration order, that an earlier declaration of the level already has (null for a second
    /// nameless property of a host-built list), and <see cref="Span"/> is where that declaration was written, when the
    /// tree records it. Only a host-built tree reaches this: the parser refuses a second declaration of a name in one
    /// scope. Found after the algorithm body scan and before the validation walk, whether or not anything reads the
    /// level. Lean: <c>AdmissionViolation.duplicateProperty</c>, translated to <c>Error.duplicateProperty</c>.
    /// </summary>
    internal sealed record DuplicateProperty(string Name, SourceSpan? Span) : PreEvaluationAstViolation;
}

/// <summary>
/// The STATIC view of callable-alias targets that pre-evaluation validation checks a host-built tree
/// against (FWD-02): every alias target is a static path, and resolving targets statically — the
/// ownership-first PROPERTY lookup over an alias's own declarations and its enclosing scopes, then
/// structural navigation of declared members — never leads back to an alias already on the chain.
/// The static resolution consults no <c>open</c> and no prelude (a target that leaves the static
/// chain ends it); the evaluator's own chase (<c>Evaluator.ResolveAliasTarget</c>) rejects a cycle
/// closed through an <c>open</c> with the same error. A settled chase is memoized per alias reference
/// and resolving property context, never per node alone: a shared alias can select different
/// targets in different scopes. Scopes declaring none of the reachable alias-target heads do not
/// split the context; each scope's property names are indexed once.
/// </summary>
internal sealed class StaticAliasTargets(IReadOnlySet<string>? targetHeads = null, ValidationWork? work = null)
{
    private readonly HashSet<AliasSite> _settled = [];
    // Per property list: name -> the FIRST property of that name, and, kept apart, the first nameless property (Lookup).
    private readonly Dictionary<IReadOnlyList<Property>, (Dictionary<string, Property> Named, Property? Unnamed)> _indexes = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<int, Dictionary<IReadOnlyList<Property>, int>> _contexts = [];
    private readonly Dictionary<IReadOnlyList<Property>, bool> _relevantScopes = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<(int Region, string Head, int Context), int> _regions = [];
    private readonly RegionFreeNames _freeNames = new(new NameSetInterner(work: work), work);
    private int _nextContext;

    internal int ContextOf(IReadOnlyList<Algorithm> chain) => ContextOf(chain, chain.Count);

    /// <summary>
    /// What the chases below <paramref name="node"/> read of <paramref name="chain"/>: for each alias-target head free in
    /// the node, the chain prefix ending at the scope that declares it. A chase inside the node resolves its head there or
    /// inside the node and continues in that prefix, so contexts agreeing here settle every alias below the node alike, and
    /// parents that declare none of those heads do not split it, whichever heads they declare for their own aliases.
    /// </summary>
    internal int RegionOf(object node, IReadOnlyList<Algorithm> chain)
    {
        var region = 0;
        var free = _freeNames.IncludingNull(node);
        foreach (var name in free.Named.Names)
        {
            work?.Step();
            if (targetHeads?.Contains(name) == false) continue;
            region = RegionWith(region, name, chain);
        }

        if (free.HasNull && targetHeads?.Contains(null!) != false)
            region = RegionWith(region, null!, chain);

        return region;
    }

    // The region after `region` that also records where `name` is declared on `chain`: the chain prefix ending at
    // the innermost scope that declares it, or none.
    private int RegionWith(int region, string name, IReadOnlyList<Algorithm> chain)
    {
        var context = -1;
        for (var level = chain.Count - 1; level >= 0 && context < 0; level--)
            if (Lookup(chain[level], name) is not null)
                context = ContextOf(chain, level + 1);
        if (!_regions.TryGetValue((region, name, context), out var next))
            _regions.Add((region, name, context), next = _regions.Count + 1);
        return next;
    }

    private int ContextOf(IReadOnlyList<Algorithm> chain, int count)
    {
        var context = 0;
        for (var index = 0; index < count; index++)
        {
            work?.Step();
            var owner = chain[index];
            if (owner.Properties.Count == 0 || !HasRelevantDeclarations(owner.Properties))
                continue;
            if (!_contexts.TryGetValue(context, out var children))
                _contexts.Add(context, children = new(ReferenceEqualityComparer.Instance));
            if (!children.TryGetValue(owner.Properties, out var child))
                children.Add(owner.Properties, child = ++_nextContext);
            context = child;
        }

        return context;
    }

    private bool HasRelevantDeclarations(IReadOnlyList<Property> properties)
    {
        if (targetHeads is null)
            return true;
        if (!_relevantScopes.TryGetValue(properties, out var relevant))
        {
            foreach (var property in properties)
            {
                work?.Step();
                if (targetHeads.Contains(property.Name))
                {
                    relevant = true;
                    break;
                }
            }
            _relevantScopes.Add(properties, relevant);
        }

        return relevant;
    }

    private readonly struct AliasSite(Algorithm alias, int context) : IEquatable<AliasSite>
    {
        private readonly Algorithm _alias = alias;
        private readonly int _context = context;

        public bool Equals(AliasSite other)
            => ReferenceEquals(_alias, other._alias) && _context == other._context;

        public override bool Equals(object? obj) => obj is AliasSite other && Equals(other);

        public override int GetHashCode()
            => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(_alias), _context);
    }

    /// <summary>
    /// A STATIC PATH: a name, or an argumentless dot edge whose receiver is itself a static path
    /// or a block — an edge spelled <c>string</c> included, since a declared member named
    /// <c>string</c> is selected like any member (Q-17 S-C); whether the path's members exist is
    /// decided where the chase resolves it. Lean: <c>Expr.isStaticAliasPath</c>.
    /// </summary>
    internal static bool IsStaticPath(Expr target)
    {
        var current = target;
        while (true)
        {
            switch (current)
            {
                case Expr.Resolve:
                    return true;
                case Expr.DotCall { Args: null } edge:
                    if (edge.Target is Expr.AlgorithmExpr)
                        return true;
                    current = edge.Target;
                    continue;
                default:
                    return false;
            }
        }
    }

    /// <summary>
    /// The target at which the static chase from <paramref name="alias"/> — declared inside
    /// <paramref name="enclosing"/> (outermost scope first) — reaches an alias already on its chain,
    /// or null when the chase ends (at a callable that is not an alias, or by leaving the static chain).
    /// </summary>
    internal Expr? FindCycle(Algorithm.Alias alias, IReadOnlyList<Algorithm> enclosing)
    {
        var site = new AliasSite(alias, ContextOf(enclosing));
        var onChain = new HashSet<AliasSite> { site };
        var current = alias;
        IReadOnlyList<Algorithm> chain = enclosing;
        while (!_settled.Contains(site)
            && TryResolve(current, chain, out var value, out var valueChain)
            && value is Algorithm.Alias next)
        {
            work?.Step();
            site = new AliasSite(next, ContextOf(valueChain));
            if (!onChain.Add(site))
                return current.Target;
            current = next;
            chain = valueChain;
        }

        foreach (var completed in onChain)
        {
            work?.Step();
            _settled.Add(completed);
        }
        return null;
    }

    // Namespace classification follows static links without projecting a supplied cell. In
    // particular a forward reference has the same status as its final runtime row.
    internal bool ReachesRuntimeRow(Algorithm.Alias alias, IReadOnlyList<Algorithm> enclosing)
    {
        var visited = new HashSet<AliasSite>();
        var current = alias;
        var chain = enclosing;
        while (visited.Add(new AliasSite(current, ContextOf(chain))))
        {
            // A declared member named Algorithm is a static edge, even though its spelling
            // has runtime-row shape. Structural selection precedes the intrinsic.
            if (!TryResolve(current, chain, out var next, out chain))
                return AliasTargetRows.IsRuntimeRow(current.Target);
            if (next is not Algorithm.Alias link) return false;
            current = link;
        }
        return false;
    }

    private bool TryResolve(Algorithm.Alias alias, IReadOnlyList<Algorithm> chain, out Algorithm value, out IReadOnlyList<Algorithm> valueChain)
    {
        var steps = new Stack<string>();
        var head = alias.Target;
        while (head is Expr.DotCall { Args: null } edge)
        {
            steps.Push(edge.Name);
            head = edge.Target;
        }

        var scope = new List<Algorithm>(chain) { alias };
        switch (head)
        {
            case Expr.Resolve(var name):
            {
                var found = false;
                value = alias;
                for (var level = scope.Count - 1; level >= 0 && !found; level--)
                {
                    if (Lookup(scope[level], name) is { } property)
                    {
                        value = property.Value;
                        scope.RemoveRange(level + 1, scope.Count - level - 1);
                        found = true;
                    }
                }

                if (!found)
                {
                    valueChain = scope;
                    return false;
                }

                break;
            }

            case Expr.AlgorithmExpr(var block):
                value = block;
                break;

            default:
                valueChain = scope;
                value = alias;
                return false;
        }

        while (steps.TryPop(out var step))
        {
            if (Lookup(value, step) is not { } member)
            {
                valueChain = scope;
                return false;
            }

            // A loaded module is rooted at the prelude (Q-31 H-P): what it declares resolves in a
            // chain that starts at the module, never at the chain the chase navigated in through.
            if (value.IsModuleRoot)
                scope.Clear();
            scope.Add(value);
            value = member.Value;
        }

        // … and the module itself has no enclosing chain (Lean: `staticAliasStep?`).
        valueChain = value.IsModuleRoot ? [] : scope;
        return true;
    }

    /// <summary>
    /// The first property of <paramref name="owner"/>, of any visibility, named <paramref name="name"/>, or null:
    /// what the ordered scan selects (Lean <c>Algorithm.lookupPropDefAny?</c>), from an index built once per
    /// property list. A host-built list can hold a property whose name is null (no front end builds one), which
    /// the scan compares like any other name: a named lookup never selects it, and a null lookup selects the
    /// first one. The index keeps that property apart from its name dictionary, which refuses a null key
    /// (2026-11-23: indexing such a list threw <see cref="ArgumentNullException"/> in pre-evaluation validation
    /// of a tree with a callable alias, at every width), as <c>PropertyBindingIndexCache.Lookup</c> does.
    /// </summary>
    private Property? Lookup(Algorithm owner, string name)
    {
        var properties = owner.Properties;
        if (properties.Count == 0)
            return null;
        if (!_indexes.TryGetValue(properties, out var index))
        {
            index = (new Dictionary<string, Property>(StringComparer.Ordinal), null);
            foreach (var property in properties)
            {
                work?.Step();
                if (property.Name is null)
                    index.Unnamed ??= property;
                else
                    index.Named.TryAdd(property.Name, property);
            }
            _indexes.Add(properties, index);
        }

        return name is null ? index.Unnamed : index.Named.GetValueOrDefault(name);
    }
}

internal static class AlgorithmValidation
{
    internal const string ExplicitParametersRequireOutputMessage =
        "This algorithm declares explicit parameters but does not define an output. Remove the algorithm parameters if it is only a container, declare parameters on the relevant property instead, or define an algorithm output.";

    /// <summary>
    /// The wording of <see cref="DiagnosticCode.ExplicitParametersRequireOutput"/> for an algorithm
    /// whose parameters were all INFERRED (<see cref="InferredParameterOutputValidator"/>): it names the
    /// parameters — at most three, each bounded — and says where implicit parameters come from, never
    /// that the algorithm declares them. A named parameter is written only as far as its bound reads
    /// (<see cref="ExprNameRenderer.BoundDisplayName(ParameterPattern)"/>): a lifted structural pattern can be wide.
    /// </summary>
    internal static string InferredParametersRequireOutputMessage(IReadOnlyList<ParameterPattern> parameters)
    {
        const int MaxNamed = 3;
        var named = Math.Min(parameters.Count, MaxNamed);
        var names = new string[named];
        for (var index = 0; index < named; index++)
            names[index] = $"'{ExprNameRenderer.BoundDisplayName(parameters[index])}'";

        var list = parameters.Count > MaxNamed
            ? $"{string.Join(", ", names)}, and {parameters.Count - MaxNamed} more"
            : named switch
            {
                1 => names[0],
                2 => $"{names[0]} and {names[1]}",
                _ => $"{string.Join(", ", names[..^1])}, and {names[^1]}",
            };
        var subject = parameters.Count == 1 ? "the implicit parameter" : "the implicit parameters";
        return $"This algorithm takes {subject} {list} but does not define an output. "
            + "Implicit parameters are inferred from what an algorithm's definition uses (a name that nothing in scope declares, "
            + "or an argument that a callable it uses needs), and an algorithm with parameters must define an output. "
            + "Define an algorithm output, or, if the algorithm is only a container, declare the names its definition uses "
            + "and call the callables it uses with explicit arguments, so that it takes no parameters.";
    }

    public static IReadOnlyList<ExplicitParameterOutputViolation> FindExplicitParameterOutputViolations(Algorithm algorithm)
    {
        // The parser's post-parse walk reports only the explicit-parameter invariant:
        // clause elaboration already rejects conditional branch-arity mismatches with
        // richer source-positioned diagnostics, so a parsed tree cannot contain one.
        var walker = new PreEvaluationValidationWalker(stopAfterFirst: false, checkConditionalBranchArities: false);
        walker.VisitAlgorithm(algorithm);
        return [.. walker.Violations.Select(v =>
        {
            var violation = (PreEvaluationAstViolation.ExplicitParametersWithoutOutput)v;
            return new ExplicitParameterOutputViolation(violation.Span ?? violation.WrittenAnchor);
        })];
    }

    /// <summary>
    /// The pre-evaluation validation walk shared by every prebuilt-AST evaluator
    /// entry point. Mirrors the pass Lean's <c>runResultM</c> runs before evaluation
    /// (<c>validateExplicitParamOutputInvariantExpr</c>): first the alias declaration rule
    /// (FWD-03, <see cref="AliasDeclarationTargets.FindFirstConflict"/>; Lean: the end of
    /// <c>hostProvenanceViolation?</c>) and its declaration field rule (FWD-03 option 2, the same scan,
    /// reported only when no written-target conflict exists; Lean: <c>aliasDeclarationFieldViolation?</c>),
    /// then the algorithm body rule (owner decision of 2026-12-08, option 4,
    /// <see cref="AlgorithmDeclarationBodies.FindFirstConflict"/>; Lean: <c>algorithmBodyViolation?</c>),
    /// then the duplicate name rule (owner decision of 2026-12-10, option A-1,
    /// <see cref="DuplicatePropertyNames.FindFirst"/>; Lean: <c>duplicateNameViolation?</c>),
    /// then one depth-first walk in Lean's traversal order that checks, at each node and in Lean's precedence,
    /// the explicit-parameters-require-output invariant and the uniform conditional
    /// branch input/output arity invariants. The walk covers the whole tree, every
    /// host-built parent scope included. Returns the first violation, or
    /// <c>null</c> for a valid tree.
    /// </summary>
    public static PreEvaluationAstViolation? FindFirstPreEvaluationViolation(Expr expr)
        => FindFirstPreEvaluationViolation(expr, observations: null);

    /// <summary>
    /// Observation overload of <see cref="FindFirstPreEvaluationViolation(Expr)"/>: the base walker's
    /// passive counters record the walk (scaling regressions only); the verdict is identical.
    /// <paramref name="nodeCountHint"/> is the capacity the walk's reference tables start with — the
    /// evaluator passes the node count its structural preflight just counted over this graph — and
    /// changes no verdict either: a count that is too small grows as before, and 0 is the former behavior.
    /// The evaluator also passes its run's <paramref name="tables"/>: the walk takes the tables earlier
    /// passes handed over, CLEARED, instead of allocating its own (storage only, never contents;
    /// <see cref="PreEvaluationTables"/>). <paramref name="graphIsAliasFree"/> is the run's admission proof
    /// that no node of this graph is an alias (<see cref="AstStructuralPreflight.AdmittedProgramFacts.IsAliasFree"/>):
    /// every alias reach would answer <c>false</c>, so the walk builds no alias-reach table and asks none.
    /// Pass <c>true</c> only with that proof for the same graph; <c>false</c> is always safe.
    /// <paramref name="aliasDeclarationsAgree"/> is the run's admission proof that every two aliases of one
    /// declaration in this graph have one written target and one set of declaration fields
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.AliasDeclarationsAgree"/>):
    /// the alias declaration scan could then find nothing, so it is skipped. <c>false</c> is always safe: the
    /// scan runs, before the walk.
    /// <paramref name="algorithmBodiesAgree"/> is the run's admission proof that every two standalone algorithms of one
    /// declaration in this graph share their parameter, row or branch lists
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.AlgorithmBodiesAgree"/>): the algorithm body scan could
    /// then find nothing, so it is skipped. <c>false</c> is always safe: the scan runs, after the alias scan and
    /// before the walk.
    /// <paramref name="declaresEachNameOnce"/> is the run's admission proof that no level of this graph declares a
    /// name twice (<see cref="AstStructuralPreflight.AdmittedProgramFacts.DeclaresEachNameOnce"/>): the duplicate
    /// name scan could then find nothing, so it is skipped. <c>false</c> is always safe: the levels are then asked
    /// over <paramref name="propertyBindings"/>, the run's per-list verdict table (a private one when the caller has
    /// no run) — by the algorithm body scan when it runs, which visits the same levels, and the ordered scan for the
    /// verdict follows only when a level repeats a name, after the body scan and before the walk.
    /// <paramref name="repeatedNamesDecided"/> is the run's
    /// admission fact that the walk asked every level and stored the verdict of each list that repeats a name
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.RepeatedNamesDecided"/>): the scan then reads those
    /// verdicts and decides no list again. <c>false</c> is always safe: the levels are asked as described.
    /// <paramref name="cancellationToken"/> is the evaluator run's token, observed at every algorithm the walk
    /// expands (<see cref="FrontEndCancellationCheckpoint.WalkerAlgorithm"/>) and once per
    /// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> units of work below them
    /// (<see cref="FrontEndCancellationCheckpoint.EvaluatorValidationBlock"/>: expression visits, join-spine nodes, clause-head
    /// nodes and prescans, parameter patterns), so one wide body is cancellable inside its walk; it changes no verdict of
    /// a walk it does not cancel. The pattern and alias helpers share the countdown across nested scans.
    /// </summary>
    internal static PreEvaluationAstViolation? FindFirstPreEvaluationViolation(
        Expr expr, FrontEndTraversalObservations? observations, int nodeCountHint = 0,
        PreEvaluationTables? tables = null, bool graphIsAliasFree = false, bool aliasDeclarationsAgree = false,
        bool algorithmBodiesAgree = false, bool declaresEachNameOnce = false, bool repeatedNamesDecided = false,
        Evaluation.PropertyBindingIndexCache? propertyBindings = null, CancellationToken cancellationToken = default)
    {
        var work = cancellationToken.CanBeCanceled ? new ValidationWork(observations, cancellationToken) : null;
        // An alias-free graph holds no two aliases either.
        if (!aliasDeclarationsAgree && !graphIsAliasFree
            && AliasDeclarationTargets.FindFirstConflict(expr, work, nodeCountHint) is { } aliasDeclarationConflict)
            return aliasDeclarationConflict;

        // The algorithm body rule (owner decision of 2026-12-08, option 4; Lean: `algorithmBodyViolation?`, after the
        // declaration identity rules and the internal step rule, which have no C# kind): one standalone algorithm
        // declaration, one written body.
        if (!algorithmBodiesAgree)
        {
            if (declaresEachNameOnce || repeatedNamesDecided)
            {
                if (AlgorithmDeclarationBodies.FindFirstConflict(expr, work, nodeCountHint) is { } algorithmBodyConflict)
                    return algorithmBodyConflict;
            }
            else
            {
                // No admission walk answered the duplicate name rule: the body scan visits the levels that rule
                // judges and asks each, so a graph that holds both rules is traversed once for the two.
                propertyBindings ??= new Evaluation.PropertyBindingIndexCache();
                if (AlgorithmDeclarationBodies.FindFirstConflictAskingLevels(expr, work, nodeCountHint, propertyBindings, out var someLevelRepeatsName)
                    is { } algorithmBodyConflict)
                    return algorithmBodyConflict;
                declaresEachNameOnce = !someLevelRepeatsName;
                repeatedNamesDecided = someLevelRepeatsName;
            }
        }

        // THE DUPLICATE NAME RULE (owner decision of 2026-12-10, option A-1; Lean: `duplicateNameViolation?`, after the
        // declaration structure rule and before the walk): every level declares a name once, read or not.
        if (!declaresEachNameOnce
            && DuplicatePropertyNames.FindFirst(expr, work, nodeCountHint, propertyBindings, repeatedNamesDecided) is { } duplicateProperty)
            return duplicateProperty;

        var walker = new PreEvaluationValidationWalker(
            stopAfterFirst: true, checkConditionalBranchArities: true, nodeCountHint, tables, graphIsAliasFree, observations, work)
        {
            TraversalObservations = observations,
            // The base walker also observes it on algorithm expansion (WalkerAlgorithm).
            CancellationToken = cancellationToken,
        };
        walker.VisitExpr(expr);
        return walker.Violations.Count > 0 ? walker.Violations[0] : null;
    }

    private sealed class PreEvaluationValidationWalker(
        bool stopAfterFirst,
        bool checkConditionalBranchArities,
        int nodeCountHint = 0,
        PreEvaluationTables? tables = null,
        bool graphIsAliasFree = false,
        FrontEndTraversalObservations? tableObservations = null, ValidationWork? work = null) : AstWalker
    {
        /// <summary>
        /// Lean's default diagnostic label for a conditional reached outside a
        /// property context (<c>validateExplicitParamOutputInvariant</c>'s
        /// <c>name := "conditional"</c> default).
        /// </summary>
        private const string AnonymousConditionalName = "conditional";

        public List<PreEvaluationAstViolation> Violations { get; } = [];

        // Nearest enclosing property name for conditional branch-arity diagnostics.
        // Lean threads it the same way: a property's directly-held algorithm (and a
        // conditional's branch bodies) inherit the property name, while any algorithm
        // reached through an EXPRESSION (block literal, call/dot-call arguments) is
        // validated by the nameless expression walker and gets the default label.
        private string _enclosingPropertyName = AnonymousConditionalName;

        // The enclosing property's declaration anchor, threaded exactly like the name:
        // the fallback position of an explicit-parameter violation whose parameter list
        // has no source-backed parameter (see WrittenAnchor).
        private SourceSpan? _enclosingPropertySpan;

        // Node-local invariants remain reference-memoized. Alias cycles also depend on the
        // enclosing property chain, so only subtrees reaching an alias need a contextual visit.
        // `nodeCountHint` is capacity only: the node count the evaluator's structural preflight just
        // counted over this graph (0 for every other caller), so both tables start at their final size.
        // An evaluator run hands over the storage of its earlier passes' tables (`tables`), which
        // arrive EMPTY: no entry of the entry guard's set or the preflight's heights is read here.
        private readonly HashSet<object> _visited = TakeVisitedSet(tables, nodeCountHint, tableObservations);

        // The alias-reach memo (AstStructuralPreflight.ReachesAlias), or null when no alias reach is
        // ever asked: the parser's walk checks no alias, and on a graph the run's admission walk proved
        // alias-free every reach would answer false, so the walk is the same without the table.
        private readonly Dictionary<object, int>? _aliasReach = checkConditionalBranchArities && !graphIsAliasFree
            ? TakeAliasReachTable(tables, nodeCountHint, tableObservations)
            : null;

        private readonly Dictionary<int, HashSet<object>> _scopedVisits = [];

        private static HashSet<object> TakeVisitedSet(
            PreEvaluationTables? tables, int capacity, FrontEndTraversalObservations? observations)
        {
            if (tables?.TakeNodeSet(capacity) is { } handedOver)
            {
                observations?.RecordPreEvaluationHandedOverTable();
                return handedOver;
            }

            return new(capacity, ReferenceEqualityComparer.Instance);
        }

        private static Dictionary<object, int> TakeAliasReachTable(
            PreEvaluationTables? tables, int capacity, FrontEndTraversalObservations? observations)
        {
            observations?.RecordPreEvaluationAliasReachTable();
            if (tables?.TakeNodeTable(capacity) is { } handedOver)
            {
                observations?.RecordPreEvaluationHandedOverTable();
                return handedOver;
            }

            return new(capacity, ReferenceEqualityComparer.Instance);
        }

        private bool FirstVisit(object node)
        {
            var first = _visited.Add(node);
            if (_aliasReach is null || !AstStructuralPreflight.ReachesAlias(node, _aliasReach, work))
                return first;

            var context = (_aliasTargets ??= new(AstStructuralPreflight.AliasTargetHeads(node, work), work)).RegionOf(node, _chain);
            if (!_scopedVisits.TryGetValue(context, out var visited))
                _scopedVisits.Add(context, visited = new(ReferenceEqualityComparer.Instance));
            return visited.Add(node);
        }

        // This walker only inspects parameter COUNTS (via ParameterPatterns.Count below), never
        // individual declarations, so skip the per-declaration loop. That keeps validation of a wide
        // assignment deconstruction linear instead of O(N^2) across its N synthetic N-capture helpers.
        protected override bool VisitsExplicitParameterDeclarations => false;

        public override void VisitAlgorithm(Algorithm algorithm)
        {
            // Per-level host-stack probe (FrontEndStack): the parser's post-parse walk is the
            // first recursive consumer of a flat chain, and evaluator entry runs it too.
            FrontEndStack.Ensure();
            if (stopAfterFirst && Violations.Count > 0)
                return;

            work?.Step(); // Includes placeholders, builtins and revisits that skip the base walker.

            // A deferred module region's placeholder body is a PROVISIONAL elaboration: a name the
            // region's module will supply reads as undeclared there, so judging it here would blame
            // written code for a module that is merely not loaded yet — the very verdict provisional
            // elaboration withholds. The body is validated when it materializes (the parser checked
            // its written parameter lists; the front-end validators check the completed ones).
            // Its host-built parent is already a complete scope, however, and remains subject to
            // the whole-tree gate even when this provisional body is never demanded.
            if (algorithm.DeferredRegion is not null)
            {
                if (algorithm.Parent is { } deferredParent)
                    VisitParentScopes(deferredParent);
                return;
            }

            // A loaded module is a source unit rooted at the prelude (Q-31 H-P): the static chain
            // its aliases resolve in restarts at the module, whatever holds it (Lean: the `.module`
            // arm of `validateExplicitParamOutputInvariant`).
            List<Algorithm>? holderChain = null;
            if (algorithm.IsModuleRoot && _chain.Count > 0)
            {
                holderChain = [.. _chain];
                _chain.Clear();
            }

            try
            {
                if (!FirstVisit(algorithm))
                    return;

                // The static scope chain (outermost first) the alias check below resolves targets in.
                _chain.Add(algorithm);
                try { base.VisitAlgorithm(algorithm); }
                finally { _chain.RemoveAt(_chain.Count - 1); }

                if (algorithm.Parent is { } parent)
                    VisitParentScopes(parent);
            }
            finally
            {
                if (holderChain is not null)
                {
                    _chain.Clear();
                    _chain.AddRange(holderChain);
                }
            }
        }

        private List<Algorithm> _chain = [];
        private StaticAliasTargets? _aliasTargets;

        /// <summary>
        /// The host-built PARENT scope chain of an algorithm, after the algorithm's own content (Lean:
        /// <c>validateScopeTree</c>, which ends each arm of <c>validateAlgorithmTree</c>). The
        /// evaluator keeps such a scope for an <c>open</c> block target
        /// (<c>Evaluator.WireOpenBlockToGlobalScope</c>), so its members are reachable at run time, and
        /// the whole tree is held to the same rules wherever a scope sits (owner decision, 2026-10-12;
        /// formerly the walk never entered one). Each scope's <c>open</c> targets and property
        /// algorithms — what lexical lookup and <c>open</c> resolution read — are validated against
        /// the scope chain they resolve names in, innermost scope first, then its own parent. A scope
        /// is validated once, whatever it parents: its members' chain is its own. No front end builds
        /// one; a host may.
        /// </summary>
        private void VisitParentScopes(ScopeCtx scope)
        {
            if (stopAfterFirst && Violations.Count > 0)
                return;

            // A scope is marked only when its own content is entered. Marking an entire pending
            // chain here would hide an outer scope reached through an earlier inner property,
            // changing Lean's depth-first error precedence on a shared acyclic graph.
            if (_visited.Contains(scope))
            {
                TraversalObservations?.RecordPreEvaluationParentScopeLink();
                return;
            }

            // The members' static chain, outermost first: each scope as a plain algorithm holding its
            // opens and properties (Lean: `ScopeCtx.staticChain`). Only the alias check reads a chain,
            // so one is built only for a scope chain that reaches an alias; each step outward drops the
            // innermost level.
            var held = _chain;
            _chain = [];
            if (_aliasReach is not null && AstStructuralPreflight.ReachesAlias(scope, _aliasReach, work))
            {
                var levels = new Stack<ScopeCtx>();
                for (var current = scope; current is not null; current = current.Parent)
                    levels.Push(current);
                while (levels.TryPop(out var level))
                {
                    _chain.Add(new Algorithm.User(
                        Parent: null, ParameterPatterns: [], Opens: level.Opens, Properties: level.Properties, Output: []));
                }
            }

            try
            {
                for (var current = scope; current is not null; current = current.Parent)
                {
                    TraversalObservations?.RecordPreEvaluationParentScopeLink();
                    if (!_visited.Add(current))
                        break;
                    TraversalObservations?.RecordPreEvaluationParentScopeExpansion();
                    foreach (var open in current.Opens)
                        VisitOpenExpression(open);
                    foreach (var property in current.Properties)
                        VisitProperty(property);
                    if (stopAfterFirst && Violations.Count > 0)
                        return;
                    if (_chain.Count > 0)
                        _chain.RemoveAt(_chain.Count - 1);
                }
            }
            finally
            {
                _chain = held;
            }
        }

        /// <summary>
        /// A callable alias (FWD-02): its written target must be a STATIC PATH, and the static chase
        /// of its target must not lead back to an alias already on its chain
        /// (<see cref="StaticAliasTargets"/>). The front end never builds either kind of tree; a host
        /// may. Lean: the <c>.alias</c> arm of <c>validateExplicitParamOutputInvariant</c>.
        /// </summary>
        protected override void VisitAliasAlgorithm(Algorithm.Alias algorithm)
        {
            if (checkConditionalBranchArities)
            {
                PreEvaluationAstViolation? aliasViolation = !AliasTargetRows.IsAdmitted(algorithm.Target)
                    ? new PreEvaluationAstViolation.AliasTargetNotStaticPath(algorithm.Target)
                    : (_aliasTargets ??= new(work: work)).FindCycle(algorithm, _chain.GetRange(0, _chain.Count - 1)) is { } cycleTarget
                        ? new PreEvaluationAstViolation.AliasCycle(cycleTarget)
                        : null;
                if (aliasViolation is not null)
                {
                    Violations.Add(aliasViolation);
                    if (stopAfterFirst)
                        return;
                }
            }

            base.VisitAliasAlgorithm(algorithm);
        }

        public override void VisitExpr(Expr expr)
        {
            FrontEndStack.Ensure();
            if (stopAfterFirst && Violations.Count > 0)
                return;

            // Every visit, a revisit of a shared node included: a wide body's rows and slots are visits.
            work?.Step();
            if (!FirstVisit(expr))
                return;

            // Expression descent is nameless in Lean, so any algorithm reached
            // below this point gets the default conditional label. Restore the
            // enclosing name afterwards: a conditional's opens are visited before
            // its branch bodies, and those bodies must keep the conditional's name.
            var enclosingName = _enclosingPropertyName;
            var enclosingSpan = _enclosingPropertySpan;
            _enclosingPropertyName = AnonymousConditionalName;
            _enclosingPropertySpan = null;

            if (expr is Expr.SequenceConstruct or Expr.SequenceSpread)
                VisitFlatOutputExpr(expr);
            else
                base.VisitExpr(expr);

            _enclosingPropertyName = enclosingName;
            _enclosingPropertySpan = enclosingSpan;
        }

        // A call argument bundle shared by several call nodes (implicit lifting's synthesized
        // arguments, FE-2) is validated once, like a shared node.
        private protected override void VisitCallArguments(OutputBundle arguments)
        {
            if (stopAfterFirst && Violations.Count > 0)
                return;

            if (FirstVisit(arguments))
                base.VisitCallArguments(arguments);
        }

        private void VisitFlatOutputExpr(Expr expr)
        {
            var stack = new Stack<Expr>();
            stack.Push(expr);

            while (stack.Count != 0)
            {
                if (stopAfterFirst && Violations.Count > 0)
                    return;

                var current = stack.Pop();
                if (current is Expr.SequenceConstruct(var outputLeft, var outputRight))
                {
                    // A join spine is unwound here, not through VisitExpr: a long zero-weight spread chain has one leaf.
                    work?.Step();
                    if (!ReferenceEquals(current, expr) && !FirstVisit(current))
                        continue;

                    stack.Push(outputRight);
                    stack.Push(outputLeft);
                    continue;
                }

                if (current is Expr.SequenceSpread(var spreadOperand))
                {
                    work?.Step();
                    if (!ReferenceEquals(current, expr) && !FirstVisit(current))
                        continue;

                    stack.Push(spreadOperand);
                    continue;
                }

                VisitExpr(current);
            }
        }

        protected override void VisitUserAlgorithm(Algorithm.User algorithm)
        {
            // Lean: `a.hasSingletonSequencePattern` is checked FIRST, before the explicit-
            // parameter output invariant (validateExplicitParamOutputInvariant). A pattern list
            // shared by several algorithms (an assignment deconstruction's N target helpers share
            // one N-capture list; FE-3 templates) is validated once, like a shared node, so a
            // wide deconstruction stays linear.
            // Lean then checks `a.hasMultipleCollectingCaptures` (X-02) on the same once-per-list
            // visit: the binders allocate a level around ONE collector.
            if (checkConditionalBranchArities && _visited.Add(algorithm.ParameterPatterns))
            {
                PreEvaluationAstViolation? patternViolation =
                    ParameterPattern.FindSignatureViolation(algorithm.ParameterPatterns, work) switch
                    {
                        ParameterSignatureViolation.SingletonSequencePattern => new PreEvaluationAstViolation.SingletonSequencePattern(
                            ParameterPattern.FindSingletonSequenceGroup(algorithm.ParameterPatterns, work)?.Source?.WrittenSpan),
                        ParameterSignatureViolation.MultipleCollectingAtOneLevel => new PreEvaluationAstViolation.MultipleCollectingCaptures(),
                        ParameterSignatureViolation.RepeatedNameIncludesCollecting => new PreEvaluationAstViolation.RepeatedNameIncludesCollecting(),
                        null => null,
                        _ => throw new InvalidOperationException("Unknown parameter signature violation."),
                    };
                if (patternViolation is not null)
                {
                    Violations.Add(patternViolation);
                    if (stopAfterFirst)
                        return;
                }

                // Lean: `ParameterPattern.metaViolation?` follows the X-02 rules (CallReference S1).
                if (HasInvalidMeta(algorithm.ParameterPatterns))
                {
                    Violations.Add(new PreEvaluationAstViolation.InvalidMetaParameter());
                    if (stopAfterFirst)
                        return;
                }
            }

            // Test the STORED parameter-pattern list, Lean's actual Algorithm.mk field
            // (validateExplicitParamOutputInvariant checks !parameterPatterns.isEmpty):
            // a legal pattern may contain zero captures (SequenceValueParameterPattern([])),
            // so the flattened Parameters list can be empty while an explicit parameter
            // pattern exists. Not Params.Count either: Params is a computed property that
            // materializes a fresh O(N) name list on every access, so touching it once per
            // algorithm makes walking a wide assignment deconstruction's N synthetic helpers
            // O(N^2). ParameterPatterns is a stored list, so this stays an O(1) count check.
            if (algorithm.ParameterPatterns.Count > 0 && algorithm.Output.Count == 0)
            {
                // The diagnostic points at the first WRITTEN parameter; an inferred signature has no
                // source-backed declaration to point at. (A parsed program never reaches the gate with
                // one: the front end reports an output-less algorithm with INFERRED parameters once its
                // signature is complete, positioned at what inferred it — InferredParameterOutputValidator.)
                // SHARED-DAG RULE (expand once): both anchors are first-witness walks over the
                // patterns (ParameterPattern.FindFirstCapture), never the per-occurrence Parameters
                // projection, so a host pattern sharing subtrees is read linearly in its distinct nodes.
                var span = algorithm.HasExplicitParameterList
                    ? ParameterPattern.FindFirstCapture(algorithm.ParameterPatterns, requireSpan: false, work)?.Span
                    : null;
                Violations.Add(new PreEvaluationAstViolation.ExplicitParametersWithoutOutput(span)
                {
                    WrittenAnchor = algorithm.HasExplicitParameterList
                        ? ParameterPattern.FindFirstCapture(algorithm.ParameterPatterns, requireSpan: true, work)?.Span
                            ?? _enclosingPropertySpan
                        : null,
                });
                if (stopAfterFirst)
                    return;
            }

            base.VisitUserAlgorithm(algorithm);
        }

        // SHARED-DAG RULE (visit once): the base walk of a branch head recurses into every item
        // of every path, so a host-built head sharing a nested group would be walked once per path.
        // This walker reads nothing from a pattern node (it overrides no binder hook), so a
        // structural node already walked is skipped, keeping the head walk linear in its distinct
        // nodes. Its own reference set: a pattern never reaches an alias region.
        public override void VisitPattern(Pattern pattern)
        {
            work?.Step();
            if (pattern is Pattern.SequenceValue or Pattern.ListValue
                && !(_visitedPatterns ??= new(ReferenceEqualityComparer.Instance)).Add(pattern))
                return;
            base.VisitPattern(pattern);
        }

        private HashSet<Pattern>? _visitedPatterns;

        // A composed signature's head and tail have disjoint binding names, and composition keeps
        // their pattern levels. A nested or repeated META is therefore invalid in exactly one or
        // both parts. This gate needs only the verdict. The parser still asks for the declaration.
        // Memoize only flat immutable tails. Host-supplied pattern lists use the ordinary rule.
        private Dictionary<ImplicitSignatureTemplate, bool>? _tailMetaViolations;

        private bool HasInvalidMeta(IReadOnlyList<ParameterPattern> patterns)
        {
            if (patterns is not ImplicitSignatureTemplate { Tail: { } tail } composed)
                return ScanMeta(patterns);
            if (ScanMeta(composed.Head))
                return true;

            _tailMetaViolations ??= new(ReferenceEqualityComparer.Instance);
            if (!_tailMetaViolations.TryGetValue(tail, out var invalid))
            {
                invalid = ScanMeta(tail);
                _tailMetaViolations.Add(tail, invalid);
            }
            return invalid;
        }

        private bool ScanMeta(IReadOnlyList<ParameterPattern> patterns)
        {
            TraversalObservations?.RecordPreEvaluationMetaPlacementSlots(patterns.Count);
            return ParameterPattern.FindMetaViolation(patterns, work) is not null;
        }

        protected override void VisitProperty(Property property)
        {
            // Lean: validateExplicitParamOutputInvariant prop.alg prop.name — the
            // property's directly-held algorithm is validated under the property name.
            var enclosingName = _enclosingPropertyName;
            var enclosingSpan = _enclosingPropertySpan;
            _enclosingPropertyName = property.Name;
            _enclosingPropertySpan = property.FirstDeclarationSpan;
            // Declaration-span hooks are empty on this walker. The first span above is its only input.
            VisitAlgorithm(property.Value);
            _enclosingPropertyName = enclosingName;
            _enclosingPropertySpan = enclosingSpan;
        }

        protected override void VisitConditionalAlgorithm(Algorithm.Conditional algorithm)
        {
            // Lean: the singleton rule over every branch head runs first
            // (`a.hasSingletonSequencePattern`), then validateConditionalBranchArities, both
            // BEFORE the conditional's opens and branch bodies are walked.
            if (checkConditionalBranchArities && FirstHeadSingletonSequenceGroup(algorithm.Branches) is { } singleton)
            {
                Violations.Add(new PreEvaluationAstViolation.SingletonSequencePattern(singleton.Span));
                if (stopAfterFirst)
                    return;
            }

            // THE COLLECTOR RULES OF A CLAUSE-FAMILY HEAD (Q-47, decided 2026-11-27), in Lean's
            // order (`validateAlgorithmTree`): at most one collecting binder per pattern level, no
            // collecting binder directly among the head's call arguments, no repeated name that
            // includes one. A family has one fixed call arity; inside an argument, a sequence or
            // list pattern collects under the ordinary rules and the one binder binds it. A
            // host-built head that breaks a rule is refused here, before that binder sees it
            // (FORMAL-07 research, October 2026): two collecting binders at one level made a short
            // supply index out of range — a raw ArgumentOutOfRangeException escaped Evaluator.Run —
            // and silently bound the second collector to ONE raw item otherwise; a collecting
            // binder at the top of a head lost its kind in the single-clause flat-binder conversion
            // and was ignored by zero-argument acceptance while the binder accepted an empty supply.
            // A family without any collecting binder — the common one — is answered by the one
            // scan it always had; the three rules run only when a head collects.
            if (checkConditionalBranchArities && AnyHeadHasBinderOfKind(algorithm.Branches, ParameterKind.Collecting))
            {
                if (AnyHead(algorithm.Branches, static (head, work) => head.HasMultipleCollectingLevel(work)))
                {
                    Violations.Add(new PreEvaluationAstViolation.MultipleCollectingCaptures());
                    if (stopAfterFirst)
                        return;
                }

                if (AnyHead(algorithm.Branches, static (head, work) => head.HeadHasDirectCollector(work)))
                {
                    Violations.Add(new PreEvaluationAstViolation.CollectingClauseBinder());
                    if (stopAfterFirst)
                        return;
                }

                if (AnyHead(algorithm.Branches, static (head, work) => head.HasRepeatedNameIncludingCollecting(work)))
                {
                    Violations.Add(new PreEvaluationAstViolation.RepeatedNameIncludesCollecting());
                    if (stopAfterFirst)
                        return;
                }
            }

            // A clause binder is never META (CallReference S1): the parser refuses one in a clause
            // family, and Lean's clause binder has no META kind.
            if (checkConditionalBranchArities && AnyHeadHasBinderOfKind(algorithm.Branches, ParameterKind.Meta))
            {
                Violations.Add(new PreEvaluationAstViolation.MetaClauseBinder());
                if (stopAfterFirst)
                    return;
            }

            if (checkConditionalBranchArities)
                ValidateConditionalBranchArities(algorithm);

            if (stopAfterFirst && Violations.Count > 0)
                return;

            base.VisitConditionalAlgorithm(algorithm);
        }

        // The family prescans, in branch order with the first answer winning (formerly LINQ over the branches): each
        // prescanned head advances the countdown, so a family of many clauses is cancellable inside them.
        private Pattern.SequenceValue? FirstHeadSingletonSequenceGroup(IReadOnlyList<CondBranch> branches)
        {
            foreach (var branch in branches)
            {
                work?.Step();
                if (branch.Pattern.FindHeadSingletonSequenceGroup(work) is { } group)
                    return group;
            }

            return null;
        }

        private bool AnyHeadHasBinderOfKind(IReadOnlyList<CondBranch> branches, ParameterKind kind)
        {
            foreach (var branch in branches)
            {
                work?.Step();
                if (branch.Pattern.HeadHasBinderOfKind(kind, work))
                    return true;
            }

            return false;
        }

        // One head rule over a family's branches, in branch order with the first answer winning.
        private bool AnyHead(IReadOnlyList<CondBranch> branches, Func<Pattern, ValidationWork?, bool> rule)
        {
            foreach (var branch in branches)
            {
                work?.Step();
                if (rule(branch.Pattern, work))
                    return true;
            }

            return false;
        }

        /// <summary>
        /// Lean: <c>Algorithm.validateBranchArities</c> then
        /// <c>Algorithm.validateBranchOutputArities</c> — expected comes from the
        /// first branch, actual from the first mismatching branch, and an input-arity
        /// mismatch suppresses the output-arity check for the same conditional.
        /// </summary>
        private void ValidateConditionalBranchArities(Algorithm.Conditional algorithm)
        {
            var branches = algorithm.Branches;
            if (branches.Count == 0)
                return;

            var expectedArity = branches[0].Pattern.TopLevelArity();
            for (var i = 1; i < branches.Count; i++)
            {
                work?.Step();
                var actualArity = branches[i].Pattern.TopLevelArity();
                if (actualArity != expectedArity)
                {
                    Violations.Add(new PreEvaluationAstViolation.ConditionalBranchArityMismatch(
                        _enclosingPropertyName, expectedArity, actualArity));
                    return;
                }
            }

            var expectedOutputArity = branches[0].TopLevelOutputArity();
            for (var i = 1; i < branches.Count; i++)
            {
                work?.Step();
                var actualOutputArity = branches[i].TopLevelOutputArity();
                if (actualOutputArity != expectedOutputArity)
                {
                    Violations.Add(new PreEvaluationAstViolation.ConditionalBranchOutputArityMismatch(
                        _enclosingPropertyName, expectedOutputArity, actualOutputArity));
                    return;
                }
            }
        }
    }
}

// ── ScopeCtx (Lean: ScopeCtx) ─────────────────────────────────────────────

/// <summary>
/// Scope context used during evaluation for name resolution.
/// Populated by the evaluator, not the parser.
/// This belongs to the advanced Lean-shaped semantic AST, not to source syntax.
/// Its public components describe a lexical environment; evaluation wires algorithm
/// expressions to their actual caller, so this is not a host closure-injection API.
/// Runtime activations and declaration identities remain internal. Collections may be caller-owned, like other
/// host-built AST components, and must not be mutated during evaluation or analysis.
/// <para><see cref="Parameters"/> are the parameter names the scope's algorithm binds — its
/// explicit and inferred parameters, or, on the family scope a conditional call wires the
/// selected branch body under, the matched pattern binders. They take no part in property
/// lookup; they let the accessibility check of a local-only member find the owner of each
/// required input by the same nearest-owner walk the front end elaborated the reference with
/// (Lean: <c>ScopeCtx.params</c>, <c>requiredParameterOwner?</c>).</para>
/// <para>An evaluator-wired scope additionally carries its runtime OWNERSHIP —
/// <see cref="Owner"/>, the algorithm it was wired from (and through it the
/// <see cref="Declaration"/> the scope is a level of), and <see cref="Activation"/>, the call
/// of that owner it belongs to, if any (Lean: <c>ScopeCtx.declarationId</c> and
/// <c>ScopeCtx.activation</c>, plus the owner's <c>output</c>/<c>branches</c> components).
/// Ownership is internal runtime state: a host-constructed scope has none, and structural
/// equality — the public positional components — never sees it.</para>
/// </summary>
public sealed record ScopeCtx(
    ScopeCtx? Parent,
    IReadOnlyList<Expr> Opens,
    IReadOnlyList<Property> Properties,
    IReadOnlyList<string> Parameters)
{
    private bool PrintMembers(StringBuilder builder) => AstRecordText.PrintMembers(builder, this);

    /// <summary>A scope whose algorithm binds no parameters.</summary>
    public ScopeCtx(
        ScopeCtx? Parent,
        IReadOnlyList<Expr> Opens,
        IReadOnlyList<Property> Properties)
        : this(Parent, Opens, Properties, [])
    {
    }

    /// <summary>
    /// The algorithm this scope was wired from — the owner whose opens, properties, and
    /// parameters (or matched binders) the scope publishes — or null for a scope a host
    /// constructed directly. Every evaluator-created scope has one; the owner's
    /// <see cref="Algorithm.Declaration"/> is this scope's declaration identity.
    /// </summary>
    internal Algorithm? Owner { get; init; }

    /// <summary>
    /// The activation of the owner's call this scope belongs to: the parameter bindings
    /// captured when that call entered its body (or matched its clause), read by every
    /// captured-parameter reference and compared by identity by the accessibility law. Null
    /// for a static scope or a parameterless user-body entry. A matched clause always
    /// has an activation, including when its pattern binds no names.
    /// </summary>
    internal ParameterActivation? Activation
    {
        get => _runtimeState.Value as ParameterActivation;
        init => _runtimeState = new(value);
    }

    // The runtime state of an evaluator-wired level, in ONE equality-transparent slot so a scope keeps its
    // six fields: its activation (above) or, for a STATIC evaluator-owned level, its memos — the resolved
    // open providers (StaticOpenLevel) and the key facts of its chain (StaticKeyFacts), alone or, when a
    // level has both, together in one StaticLevelMemos. An activated level keeps both on its activation
    // instead (ParameterActivation.OpenLevel, ParameterActivation.KeyFacts), so they never compete with it
    // for the slot. A `with` copy carries the slot like any field; each memo names the level it was
    // computed for, so a copy never reuses it.
    private RuntimeStateSlot<object?> _runtimeState;

    /// <summary>
    /// The resolved open providers of this STATIC level (<see cref="Evaluator.ResolvedOpenLevel"/>), memoized
    /// by the first lexical lookup that consulted its opens, or null. Never set on an activated or a
    /// host-constructed scope (see <see cref="PublishStaticOpenLevel"/>). Runtime-only, like <see cref="Owner"/>.
    /// </summary>
    internal Evaluator.ResolvedOpenLevel? StaticOpenLevel => _runtimeState.Value switch
    {
        Evaluator.ResolvedOpenLevel level => level,
        StaticLevelMemos memos => memos.OpenLevel,
        _ => null,
    };

    /// <summary>
    /// Memoizes <paramref name="level"/> as this static evaluator-owned level's resolved open providers. The
    /// slot holds no activation here (an activation is set only at construction), so publication replaces at
    /// most an earlier memo — a stale one carried by a <c>with</c> copy, or a racing equal one — and keeps
    /// this level's own key facts.
    /// </summary>
    internal void PublishStaticOpenLevel(Evaluator.ResolvedOpenLevel level)
    {
        System.Diagnostics.Debug.Assert(Owner is not null && _runtimeState.Value is not ParameterActivation,
            "Only a static evaluator-owned level memoizes its open providers on itself.");
        // Only evaluator-owned static levels enter either publisher. Serialize the two cold writes
        // so a provider publication and a key-facts publication cannot drop each other's memo.
        lock (this)
        {
            _runtimeState = StaticKeyFacts is { } facts && ReferenceEquals(facts.Level, this)
                ? new(new StaticLevelMemos(level, facts))
                : new(level);
        }
    }

    /// <summary>
    /// The key facts of this STATIC level's chain (<see cref="Evaluation.Caching.ScopeKeyFacts"/>), memoized by
    /// the first cache key built over it, or null. Never set on an activated or a host-constructed scope (see
    /// <see cref="PublishStaticKeyFacts"/>). Runtime-only, like <see cref="Owner"/>.
    /// </summary>
    internal Evaluation.Caching.ScopeKeyFacts? StaticKeyFacts => _runtimeState.Value switch
    {
        Evaluation.Caching.ScopeKeyFacts facts => facts,
        StaticLevelMemos memos => memos.KeyFacts,
        _ => null,
    };

    /// <summary>
    /// Memoizes <paramref name="facts"/> as this static evaluator-owned level's key facts, keeping this level's
    /// own resolved open providers. Like <see cref="PublishStaticOpenLevel"/>, it replaces at most a stale memo
    /// carried by a <c>with</c> copy or a racing equal one.
    /// </summary>
    internal void PublishStaticKeyFacts(Evaluation.Caching.ScopeKeyFacts facts)
    {
        System.Diagnostics.Debug.Assert(Owner is not null && _runtimeState.Value is not ParameterActivation,
            "Only a static evaluator-owned level memoizes its key facts on itself.");
        lock (this)
        {
            _runtimeState = StaticOpenLevel is { } openLevel && ReferenceEquals(openLevel.Level, this)
                ? new(new StaticLevelMemos(openLevel, facts))
                : new(facts);
        }
    }

    // Both memos of one static level (each still names the level it was computed for).
    private sealed class StaticLevelMemos(Evaluator.ResolvedOpenLevel openLevel, Evaluation.Caching.ScopeKeyFacts keyFacts)
    {
        internal Evaluator.ResolvedOpenLevel OpenLevel { get; } = openLevel;

        internal Evaluation.Caching.ScopeKeyFacts KeyFacts { get; } = keyFacts;
    }

    /// <summary>The identity of the declaration this scope is a level of; null without an owner or for a builtin owner.</summary>
    internal DeclarationIdentity? Declaration => Owner?.Declaration;

    /// <summary>
    /// Structural equality over the positional components only. The runtime ownership
    /// members (<see cref="Owner"/>, <see cref="Activation"/>) are deliberately excluded:
    /// two rebuilt scopes of one declaring scope are equal whichever call they belong to.
    /// </summary>
    /// <remarks>
    /// The <see cref="Parent"/> chain is followed by <see cref="RecordGraphEquality"/> on an explicit
    /// stack — a host-built chain is as deep as the host makes it — in the order this member always
    /// used: the parent first, then <see cref="Opens"/>, <see cref="Properties"/> and
    /// <see cref="Parameters"/>, each as a collection.
    /// </remarks>
    public bool Equals(ScopeCtx? other)
        => ReferenceEquals(this, other) || (other is not null && RecordGraphEquality.AreEqual(this, other));

    /// <summary>
    /// <c>HashCode.Combine(Parent, Opens, Properties, Parameters)</c>, with the parent's hash
    /// computed without recursion: the same value as before for every scope.
    /// </summary>
    public override int GetHashCode() => RecordGraphEquality.HashOf(this);

    /// <summary>The one record-valued field equality follows: <see cref="Parent"/>.</summary>
    internal const int RecordChildCount = 1;

    /// <summary>Segment 0 (before the parent) holds nothing; segment 1 is the three collections.</summary>
    internal bool RecordFieldsEqual(ScopeCtx other, int segment)
        => segment == 0
            || (RecordGraphEquality.FieldEquals(Opens, other.Opens)
                && RecordGraphEquality.FieldEquals(Properties, other.Properties)
                && RecordGraphEquality.FieldEquals(Parameters, other.Parameters));

    /// <summary>
    /// This scope's hash given its parent's (0 for no parent). <see cref="HashCode.Combine{T1, T2, T3, T4}"/>
    /// reads its first component as <c>value?.GetHashCode() ?? 0</c>, and an <see cref="int"/> hashes to
    /// itself, so passing the parent's hash is passing the parent.
    /// </summary>
    internal int RecordHashAfterParent(int parentHash)
        => HashCode.Combine(parentHash, Opens, Properties, Parameters);

}
