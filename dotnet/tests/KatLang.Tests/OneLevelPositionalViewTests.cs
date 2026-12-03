using static KatLang.Tests.EvaluatorTestSupport;

namespace KatLang.Tests;

/// <summary>
/// THE ONE-LEVEL VIEW HAS ONE OWNER. Postfix selection, the spread marker and the post-binding
/// collection view of a collection builtin read the SAME immediate positions of a value: a sequence or
/// an exact list offers its immediate elements exactly as stored, an empty collection has no position,
/// and every other value — a number, a Boolean, a string (the empty string included), a call reference
/// or an argument view — is its own single position. C# states that decision once, in
/// <see cref="Result.ProjectionItems"/>; <see cref="Result.SpreadItems"/> and
/// <c>Evaluator.BuiltinCollectionItems</c> are its names at the spread marker and at the bound
/// <c>collection</c> argument, and <see cref="Result.Index"/> selects from it.
///
/// <para>The first half pins the three names against each other on every <see cref="Result"/> variant,
/// with what the view shares (a collection's own stored read-only view, each element by reference) and
/// what stays a different rule: <see cref="Result.ToItems"/> keeps a list whole, the structural
/// pattern views open only their own kind, and a list evaluated on demand is never read through the
/// pure view. The second half runs selection, the explicit spread (in a list, in an argument supply,
/// through assignment deconstruction's receiver) and the collection builtins over the same operands on
/// every route of <see cref="SixRouteAgreement"/>, with the cases each consumer keeps for itself: an
/// argument view's cells and a lazy list's positions.</para>
///
/// <para>Lean: <c>Result.projectionItems</c>, through which <c>Result.spreadItems</c> and
/// <c>builtinCollectionItems</c> are defined; laws <c>positional_view_is_shared</c> and
/// <c>spread_view_is_the_positional_view</c> (<c>lean/KatLangArityLaws.lean</c>).</para>
/// </summary>
public sealed class OneLevelPositionalViewTests
{
    // ── 1. The pure view: three names, one decision ───────────────────────────────────────────

    private static readonly Result.CallReference Reference =
        new(new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []));

    private static readonly Result Pair = SequenceValue(Atom(1), Atom(2));

    private static readonly Result PairList = ListValue(Atom(1), Atom(2));

    /// <summary>Every supported variant, in the shapes the rule distinguishes.</summary>
    private static Result Stored(string shape) => shape switch
    {
        "number" => Atom(7),
        "zero" => Atom(0),
        "string" => new Result.Str("abc"),
        "empty string" => new Result.Str(""),
        "true" => Bool(true),
        "false" => Bool(false),
        "call reference" => Reference,
        "argument view" => Reference.ArgumentView,
        "empty sequence" => SequenceValue(),
        // Not canonical — evaluation never stores it — but a host can build one.
        "one-item sequence" => SequenceValue(Atom(7)),
        "sequence" => SequenceValue(Atom(1), Atom(2), Atom(3)),
        "sequence of a sequence" => SequenceValue(Pair, Atom(3)),
        "sequence of a list" => SequenceValue(PairList, Atom(3)),
        "sequence of empties" => SequenceValue(SequenceValue(), ListValue(), new Result.Str("")),
        "sequence of handles" => SequenceValue(Reference, Reference.ArgumentView),
        "empty list" => ListValue(),
        "singleton list" => ListValue(Atom(7)),
        "list" => ListValue(Atom(1), Atom(2), Atom(3)),
        "list of a list" => ListValue(PairList),
        "list of a sequence" => ListValue(Pair),
        "list of an empty sequence" => ListValue(SequenceValue()),
        "list of an empty list" => ListValue(ListValue()),
        "list of lists" => ListValue(PairList, ListValue(ListValue(Atom(3)))),
        "list of handles" => ListValue(Reference, Reference.ArgumentView),
        _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
    };

    private static readonly string[] ScalarShapes =
        ["number", "zero", "string", "empty string", "true", "false", "call reference", "argument view"];

    private static readonly string[] CollectionShapes =
    [
        "empty sequence", "one-item sequence", "sequence", "sequence of a sequence", "sequence of a list",
        "sequence of empties", "sequence of handles",
        "empty list", "singleton list", "list", "list of a list", "list of a sequence",
        "list of an empty sequence", "list of an empty list", "list of lists", "list of handles",
    ];

    public static TheoryData<string> Scalars() => new(ScalarShapes);

    public static TheoryData<string> Collections() => new(CollectionShapes);

    public static TheoryData<string> EveryShape() => new([.. ScalarShapes, .. CollectionShapes]);

    private static IReadOnlyList<Result> StoredItems(Result collection) => collection switch
    {
        Result.SequenceValue sequence => sequence.Items,
        Result.ListValue list => list.Items,
        _ => throw new ArgumentException("Not a collection.", nameof(collection)),
    };

    private static void AssertSamePositions(IReadOnlyList<Result> expected, IReadOnlyList<Result> actual)
    {
        Assert.Equal(expected.Count, actual.Count);
        for (var position = 0; position < expected.Count; position++)
            Assert.Same(expected[position], actual[position]);
    }

    [Theory]
    [MemberData(nameof(EveryShape))]
    public void SelectionSpreadAndTheCollectionView_ReadTheSamePositions(string shape)
    {
        var value = Stored(shape);
        var positions = value.ProjectionItems();

        AssertSamePositions(positions, value.SpreadItems());
        AssertSamePositions(positions, Evaluator.BuiltinCollectionItems(value));

        // Selection chooses among exactly those positions and returns each as stored.
        for (var position = 0; position < positions.Count; position++)
            Assert.Same(positions[position], value.Index(position));
        Assert.Null(value.Index(positions.Count));
        Assert.Null(value.Index(-1));
    }

    [Theory]
    [MemberData(nameof(Collections))]
    public void ACollection_OffersItsOwnStoredView(string shape)
    {
        var value = Stored(shape);
        var items = StoredItems(value);

        // Nothing is copied and nothing is opened: each name answers with the value's one stored
        // read-only view, so every element is the stored element, nested collections included.
        Assert.Same(items, value.ProjectionItems());
        Assert.Same(items, value.SpreadItems());
        Assert.Same(items, Evaluator.BuiltinCollectionItems(value));
    }

    [Theory]
    [MemberData(nameof(Scalars))]
    public void EveryOtherValue_IsItsOwnSinglePosition(string shape)
    {
        var value = Stored(shape);

        // A string is one position, never its characters; so is the empty string, and so is an
        // internal handle (the consumers that read an argument view's cells do so before this view).
        Assert.Same(value, Assert.Single(value.ProjectionItems()));
        Assert.Same(value, Assert.Single(value.SpreadItems()));
        Assert.Same(value, Assert.Single(Evaluator.BuiltinCollectionItems(value)));
        Assert.Same(value, value.Index(0));
    }

    [Theory]
    [MemberData(nameof(EveryShape))]
    public void ToItems_KeepsAListWhole_AndIsOtherwiseTheSameItems(string shape)
    {
        var value = Stored(shape);

        if (value is Result.ListValue)
            Assert.Same(value, Assert.Single(value.ToItems()));
        else
            AssertSamePositions(value.ProjectionItems(), value.ToItems());
    }

    [Theory]
    [MemberData(nameof(EveryShape))]
    public void StructuralPatternViews_OpenOnlyTheirOwnKind(string shape)
    {
        var value = Stored(shape);

        if (value is Result.SequenceValue)
            Assert.Same(StoredItems(value), value.SequencePatternItems());
        else
            Assert.Null(value.SequencePatternItems());

        if (value is Result.ListValue)
            Assert.Same(StoredItems(value), value.ListPatternItems());
        else
            Assert.Null(value.ListPatternItems());
    }

    /// <summary>Positions that count every read: the pure view must make none.</summary>
    private sealed class CountingPositions : Evaluator.LazyList
    {
        internal int Reads;

        internal override int Discovered { get { Reads++; return 2; } }
        internal override bool IsExhausted { get { Reads++; return true; } }

        internal override ValueTask<EvalError?> Discover(int wanted, bool asynchronous)
        {
            Reads++;
            return default;
        }

        internal override object Slot(int index) { Reads++; return Atom(index); }
        internal override object? PeekSlot(int index) { Reads++; return Atom(index); }
        internal override Result? ValueAt(int index) { Reads++; return Atom(index); }
    }

    [Fact]
    public void AListEvaluatedOnDemand_IsNeverReadThroughThePureView()
    {
        var positions = new CountingPositions();
        var lazy = Result.ListValue.Deferred(positions);

        // Every consumer reads such a list through its position source first. Reaching the pure view
        // with one is the same refusal under all three names — never a discovery or a position read.
        Assert.Throws<InvalidOperationException>(() => lazy.ProjectionItems());
        Assert.Throws<InvalidOperationException>(() => lazy.SpreadItems());
        Assert.Throws<InvalidOperationException>(() => Evaluator.BuiltinCollectionItems(lazy));
        Assert.Throws<InvalidOperationException>(() => lazy.Index(0));

        // It is still one item where a list stays whole.
        Assert.Same(lazy, Assert.Single(lazy.ToItems()));
        Assert.Null(lazy.SequencePatternItems());
        Assert.Equal(0, positions.Reads);
    }

    // ── 2. The consumers, on every route ──────────────────────────────────────────────────────

    private static string Outcome(SixRouteAgreement.Observation observation) => observation.Kind switch
    {
        "ok" => $"ok {observation.Value}",
        "err" => $"err {observation.Errors[0][..observation.Errors[0].IndexOf(':')]}",
        _ => observation.Kind,
    };

    private static async Task Expect(string source, string expected, string hostCalls = "")
    {
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal(expected, Outcome(observation));
        Assert.Equal(hostCalls, string.Join(",", observation.HostCalls));
    }

    private static string ListOf(IEnumerable<string> items) => "L[" + string.Join(", ", items) + "]";

    private static string SequenceOf(params string[] rows) => "S[" + string.Join(", ", rows) + "]";

    /// <summary>
    /// A written operand and its immediate positions, in order, as <see cref="SixRouteAgreement.Neutral"/>
    /// renders them. The positions of one operand are distinct values, so <c>distinct</c> keeps them all.
    /// </summary>
    public static TheoryData<string, string[]> Operands() => new()
    {
        // Scalars: one position, the value itself.
        { "7", ["7"] },
        { "'abc'", ["'abc'"] },
        { "''", ["''"] },
        { "true", ["true"] },
        // Empty collections: no position.
        { "()", [] },
        { "[]", [] },
        // A singleton list keeps its boundary; its one element is its one position.
        { "[7]", ["7"] },
        { "[[]]", ["L[]"] },
        { "[()]", ["S[]"] },
        { "[[1, 2]]", ["L[1, 2]"] },
        { "[(1, 2)]", ["S[1, 2]"] },
        // Sequences and lists: the immediate elements, nested values kept whole.
        { "(1, 2)", ["1", "2"] },
        { "[1, 2]", ["1", "2"] },
        { "((1, 2), 3)", ["S[1, 2]", "3"] },
        { "([1, 2], 3)", ["L[1, 2]", "3"] },
        { "((), 3)", ["S[]", "3"] },
        { "[[1, 2], (3, 4)]", ["L[1, 2]", "S[3, 4]"] },
        { "[[[1]], ([2], 3)]", ["L[L[1]]", "S[L[2], 3]"] },
        // Lists evaluated on demand: the same positions, found and read by each consumer.
        { "[1, 2, 3].map{x * 10}", ["10", "20", "30"] },
        { "[1, 2, 3, 4].filter{x > 2}", ["3", "4"] },
        { "[5, 6, 7].take(2)", ["5", "6"] },
        { "[[1, 2], (3, 4)].map{x}", ["L[1, 2]", "S[3, 4]"] },
        { "[1, 2].filter{x > 5}", [] },
    };

    [Theory]
    [MemberData(nameof(Operands))]
    public Task SpreadAndCollectionBuiltins_OpenTheSamePositions(string operand, string[] positions)
    {
        var count = ListOf([positions.Length.ToString(System.Globalization.CultureInfo.InvariantCulture)]);
        var opened = ListOf(positions);

        // count reads the cardinality, the list spread and the argument spread open the level, skip
        // and distinct are strict readers of the bound collection, and the dotted filter is the
        // sequence pipeline's receiver mirror.
        return Expect(
            "Coll(*xs) = xs\n"
            + "Same(x) = x == x\n"
            + $"V = {operand}\n"
            + "[count(V)], [V*], Coll(V*), skip(V, 0), distinct(V), [V.filter(Same).count]",
            "ok " + SequenceOf(count, opened, opened, opened, opened, count));
    }

    [Theory]
    [MemberData(nameof(Operands))]
    public async Task Selection_ChoosesAmongTheSamePositions(string operand, string[] positions)
    {
        var binding = $"V = {operand}\n";
        var past = positions.Length.ToString(System.Globalization.CultureInfo.InvariantCulture);

        // One past the last position is no position, for a scalar and an empty collection too.
        await Expect(binding + $"V[{past}]", "err BadIndex");

        if (positions.Length == 0)
        {
            await Expect(binding + "V[0]", "err BadIndex");
            await Expect(binding + "first(V)", "err BadIndex");
            await Expect(binding + "last(V)", "err BadIndex");
            return;
        }

        // Each selected element is the stored element, kept whole inside its own list.
        var selections = Enumerable.Range(0, positions.Length).Select(static i => $"[V[{i}]]");
        await Expect(
            binding + string.Join(", ", selections.Append("[first(V)]").Append("[last(V)]")),
            "ok " + SequenceOf([.. positions.Select(static p => ListOf([p])), ListOf([positions[0]]), ListOf([positions[^1]])]));
    }

    [Theory]
    [MemberData(nameof(Operands))]
    public Task DeconstructionReceiver_OpensTheSamePositions(string operand, string[] positions)
    {
        var source = $"V = {operand}\nhead, *rest = V\n[head], rest";

        // The unpacking receiver reads the spread view: the first position, then the others collected.
        return positions.Length == 0
            ? Expect(source, "err ArityMismatch")
            : Expect(source, "ok " + SequenceOf(ListOf([positions[0]]), ListOf(positions.Skip(1))));
    }

    private const string CapturedSquare =
        "Capture(meta operation) = operation\nSquare(x) = x * x\nR = Capture(Square(5))\n";

    [Fact]
    public async Task ACallReference_IsOnePositionForEveryReader()
    {
        // A reference never leaves its run, so it is observed by identity, never as an output.
        await Expect(
            CapturedSquare
            + "[count(R)], [R[0] == R], [first(R) == R], [last(R) == R], "
            + "[count([R*])], [[R*][0] == R], [count(skip(R, 0))], [distinct(R)[0] == R]",
            "ok " + SequenceOf("L[1]", "L[true]", "L[true]", "L[true]", "L[1]", "L[true]", "L[1]", "L[true]"));
        await Expect(CapturedSquare + "R[1]", "err BadIndex");
        await Expect(CapturedSquare + "head, *rest = R\n[head == R], rest", "ok " + SequenceOf("L[true]", "L[]"));
    }

    private const string CapturedPair =
        "Capture(meta operation) = operation\nPair(x, y) = x + y\nColl(*xs) = xs\nKeep(x, y) = x\n";

    /// <summary>source after <see cref="CapturedPair"/>, expected outcome, expected host-call log.</summary>
    public static TheoryData<string, string, string> ArgumentViewCases() => new()
    {
        // count, selection, first and last read the view's CELLS: the cardinality reads no argument,
        // and a position is its own cell's VALUE.
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\ncount(A)", "ok 2", "" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nA[1]", "ok 4", "trace(4)" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nfirst(A)", "ok 3", "trace(3)" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nlast(A)", "ok 4", "trace(4)" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nA[2]", "err BadIndex", "" },
        // The argument spread transports the original cells: an argument nobody reads stays suspended.
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nKeep(A*)", "ok 3", "trace(3)" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nPair(A*)", "ok 7", "trace(3),trace(4)" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nColl(A*)", "ok L[3, 4]", "trace(3),trace(4)" },
        // Deconstruction binds the positions lazily.
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nhead, *rest = A\nhead", "ok 3", "trace(3)" },
        // A view is never opened into values, and no other collection builtin reads one.
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\n[A*]", "err TypeMismatch", "" },
        { "A = Capture(Pair(trace(3), trace(4))).Arguments\nskip(A, 0)", "err TypeMismatch", "" },
    };

    [Theory]
    [MemberData(nameof(ArgumentViewCases))]
    public Task AnArgumentView_KeepsItsCells(string program, string expected, string hostCalls)
        => Expect(CapturedPair + program, expected, hostCalls);

    /// <summary>source, expected outcome, expected host-call log.</summary>
    public static TheoryData<string, string, string> DemandCases() => new()
    {
        // Each consumer decides what it reads; the shared view decides only which positions exist.
        { "[trace(1), trace(2)].count", "ok 2", "" },
        { "[trace(1), trace(2)][1]", "ok 2", "trace(2)" },
        { "[trace(1), trace(2)].first", "ok 1", "trace(1)" },
        { "[10, 1 / 0][0]", "ok 10", "" },
        // A spread reads the level it opens; a strict builtin reads every position, in order.
        { "[[trace(1), trace(2)]*]", "ok L[1, 2]", "trace(1),trace(2)" },
        { "skip([trace(1), trace(2)], 1)", "ok L[2]", "trace(1),trace(2)" },
        { "[[10, 1 / 0]*]", "err DivisionByZero", "" },
        // Nested values are never read to open the level above them.
        { "[[trace(1)], [trace(2)]].count", "ok 2", "" },
        { "count([[[trace(1)], [trace(2)]]*])", "ok 2", "" },
    };

    [Theory]
    [MemberData(nameof(DemandCases))]
    public Task EachConsumer_KeepsItsOwnDemand(string source, string expected, string hostCalls)
        => Expect(source, expected, hostCalls);
}
