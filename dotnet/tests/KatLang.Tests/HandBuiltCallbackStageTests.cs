using System.Reflection;
using KatLang.Evaluation;
using KatLang.TestInfrastructure;

namespace KatLang.Tests;

/// <summary>
/// A <c>map</c> OR <c>filter</c> CALLBACK OF A HAND-BUILT CALL — the builtin entry
/// (<c>Evaluator.ApplyBuiltinCountedResolved</c> and its twin) applied directly to a written block supplied as a cell
/// (<see cref="SuppliedArguments.Block"/>; <see cref="Evaluator.ResolvedArgumentAlgorithm"/>) — gets the lazy stage
/// of issue #204 (ledger E-33). Consumer demand decides when positions are read, when the callback is used and
/// which of its failures are observed. BUILDING the stage reads no element and uses no callback, so a callback that
/// fails on every item still builds it, and an empty collection never uses the callback. The FIRST demand reads
/// only the first position, and only a LATER demand exposes a later item's failure. The first position remains readable
/// after the later failure.
/// <para><c>lean/KatLangArityLaws/HandBuiltCallbackStagesGuards.lean</c> checks the corresponding stages for
/// Lean's hand-built callbacks. The alias rows below exercise the CALLABLE projection of a supplied block.
/// Every row runs on the synchronous consumer and its asynchronous twin, over an ordinary list and over a PENDING one (a <c>filter</c>
/// stage's result, whose positions are found by judging candidates).</para>
/// </summary>
public sealed class HandBuiltCallbackStageTests
{
    private delegate EvalResult<Evaluator.CountedResult> ApplyResolved(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private delegate ValueTask<EvalResult<Evaluator.CountedResult>> ApplyResolvedAsync(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private static readonly ApplyResolved ApplySynchronous =
        typeof(Evaluator).GetMethod("ApplyBuiltinCountedResolved", BindingFlags.NonPublic | BindingFlags.Static)!
            .CreateDelegate<ApplyResolved>();

    private static readonly ApplyResolvedAsync ApplyAsynchronous =
        typeof(Evaluator).GetMethod("ApplyBuiltinCountedResolvedAsync", BindingFlags.NonPublic | BindingFlags.Static)!
            .CreateDelegate<ApplyResolvedAsync>();

    /// <summary>One evaluation context per row, shared by building the stage and every later read of it.</summary>
    private sealed class Run(bool asynchronous, Evaluator.EvalCtx? context = null)
    {
        private readonly Evaluator.EvalCtx _ctx = context ?? Evaluator.EvalCtx.Empty;

        public async Task<EvalResult<Evaluator.CountedResult>> Apply(BuiltinId builtin, params Evaluator.ResolvedArgumentAlgorithm[] args)
        {
            IReadOnlyList<(string Name, Result Value)> values = [];
            return asynchronous
                ? await ApplyAsynchronous(builtin, args, _ctx, values)
                : ApplySynchronous(builtin, args, _ctx, values);
        }

        /// <summary>
        /// Builds <paramref name="builtin"/>'s stage over <paramref name="collection"/> with the written block
        /// <paramref name="callback"/>, supplied in the row's context.
        /// </summary>
        public async Task<Result> Stage(BuiltinId builtin, Result collection, Algorithm callback)
        {
            var built = await Apply(builtin, Supplied(collection), SuppliedArguments.Block(callback, _ctx));
            Assert.True(built.IsOk, built.IsError ? built.Error.ToString() : null);
            return built.Value.Value;
        }

        /// <summary>Reads <paramref name="list"/> with <paramref name="reader"/> (<c>first</c>, <c>last</c>, <c>count</c>).</summary>
        public Task<EvalResult<Evaluator.CountedResult>> Read(BuiltinId reader, Result list) => Apply(reader, Supplied(list));

        /// <summary>
        /// The source a row maps or filters: the ordinary list <c>[1, 2]</c>, or a PENDING list with the same
        /// items — <c>filter([1, 2], KeepAll)</c>, itself a stage over a supplied block.
        /// </summary>
        public async Task<Result> Source(bool pending)
        {
            var ordinary = new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]);
            return pending ? await Stage(BuiltinId.filter, ordinary, KeepAll()) : ordinary;
        }
    }

    public static TheoryData<bool, bool> Routes => new()
    {
        { false, false },
        { true, false },
        { false, true },
        { true, true },
    };

    // ── Callbacks ─────────────────────────────────────────────────────────────────────────────────

    // 10 / (2 - x): 10 at 1, a division by zero at 2.
    private static Expr Quotient()
        => new Expr.Binary(BinaryOp.Div, new Expr.Num(10), new Expr.Binary(BinaryOp.Sub, new Expr.Num(2), new Expr.Param("x")));

    private static Algorithm Callback(Expr output) => new Algorithm.User(
        Parent: null,
        ParameterPatterns: [new CaptureParameterPattern("x")],
        Opens: [],
        Properties: [],
        Output: [output]);

    /// <summary><c>F(x) = 10 / (2 - x)</c>: <c>10</c> at <c>1</c>, a division by zero at <c>2</c>.</summary>
    private static Algorithm Reciprocal() => Callback(Quotient());

    /// <summary><c>P(x) = 10 / (2 - x) > 0</c>: <c>true</c> at <c>1</c>, a division by zero at <c>2</c>.</summary>
    private static Algorithm PositiveReciprocal()
        => Callback(new Expr.Comparison(Quotient(), [new ComparisonLink(ComparisonOp.Gt, new Expr.Num(0))]));

    /// <summary><c>G(x) = 1 / 0</c>: fails whenever it is used.</summary>
    private static Algorithm AlwaysFails() => Callback(new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0)));

    private static Algorithm KeepAll() => Callback(new Expr.BoolLiteral(true));

    private static Algorithm RejectAll() => Callback(new Expr.BoolLiteral(false));

    private static Evaluator.ResolvedArgumentAlgorithm Supplied(Result value) => SuppliedArguments.Value(value);

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    private static void AssertAtom(decimal expected, EvalResult<Evaluator.CountedResult> outcome)
    {
        Assert.True(outcome.IsOk, outcome.IsError ? outcome.Error.ToString() : null);
        Assert.Equal(expected, Assert.IsType<Result.Atom>(outcome.Value.Value).Value);
    }

    private static void AssertDivByZero(EvalResult<Evaluator.CountedResult> outcome)
    {
        Assert.True(outcome.IsError, outcome.IsOk ? outcome.Value.Value.ToString() : null);
        Assert.IsType<EvalError.DivByZero>(Innermost(outcome.Error));
    }

    // ── map ───────────────────────────────────────────────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Map_BuildsTheStage_TheFirstDemandSucceeds_AndOnlyTheLaterDemandFails(bool asynchronous, bool pending)
    {
        var run = new Run(asynchronous);
        var source = await run.Source(pending);

        // Building the stage reads no item and uses no callback, although F fails at the second item.
        var mapped = Assert.IsType<Result.ListValue>(await run.Stage(BuiltinId.map, source, Reciprocal()));
        Assert.NotNull(mapped.Lazy);

        // Finding the positions uses no mapper.
        AssertAtom(2, await run.Read(BuiltinId.count, mapped));
        // The first demand reads only the first position: F(1).
        AssertAtom(10, await run.Read(BuiltinId.first, mapped));
        // A later demand reaches the second position and exposes F(2)'s failure.
        AssertDivByZero(await run.Read(BuiltinId.last, mapped));
        // The first position keeps its value.
        AssertAtom(10, await run.Read(BuiltinId.first, mapped));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Map_WithACallbackThatAlwaysFails_BuildsTheStage_AndFailsOnlyWhenAnItemIsDemanded(bool asynchronous, bool pending)
    {
        var run = new Run(asynchronous);
        var mapped = await run.Stage(BuiltinId.map, await run.Source(pending), AlwaysFails());

        AssertAtom(2, await run.Read(BuiltinId.count, mapped));
        AssertDivByZero(await run.Read(BuiltinId.first, mapped));
    }

    // ── filter ────────────────────────────────────────────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Filter_ReturnsTheFirstMatch_BeforeTheLaterPredicateFails(bool asynchronous, bool pending)
    {
        var run = new Run(asynchronous);
        var source = await run.Source(pending);

        // Building the stage judges no candidate.
        var filtered = Assert.IsType<Result.ListValue>(await run.Stage(BuiltinId.filter, source, PositiveReciprocal()));
        Assert.NotNull(filtered.Lazy);

        // The first match: P(1) only.
        AssertAtom(1, await run.Read(BuiltinId.first, filtered));
        // A further demand judges the second candidate and exposes P(2)'s failure.
        AssertDivByZero(await run.Read(BuiltinId.count, filtered));
        AssertDivByZero(await run.Read(BuiltinId.last, filtered));
        // The first match stays found.
        AssertAtom(1, await run.Read(BuiltinId.first, filtered));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Filter_WithAPredicateThatAlwaysFails_BuildsTheStage_AndFailsOnlyWhenACandidateIsJudged(bool asynchronous, bool pending)
    {
        var run = new Run(asynchronous);
        var filtered = await run.Stage(BuiltinId.filter, await run.Source(pending), AlwaysFails());

        AssertDivByZero(await run.Read(BuiltinId.first, filtered));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task HandBuiltAlias_InvokesTheParameterFromTheStageContext(bool asynchronous, bool pending)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            var ctx = Evaluator.EvalCtx.Empty;
            var target = builtin == BuiltinId.map ? Reciprocal() : PositiveReciprocal();
            var cell = new NeedCell(
                () => throw new InvalidOperationException("The callback must only be invoked."),
                () => throw new InvalidOperationException("The callback must only be invoked."),
                () => EvalResult<Algorithm?>.Ok(target), budget: ctx.Budget);
            var run = new Run(asynchronous, ctx.WithNeedEnv([("fn", cell)]));
            var callback = new Algorithm.Alias(null, [], [], new Expr.Param("fn"));
            var result = await run.Stage(builtin, await run.Source(pending), callback);

            AssertAtom(builtin == BuiltinId.map ? 10 : 1, await run.Read(BuiltinId.first, result));
            AssertDivByZero(await run.Read(BuiltinId.last, result));
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ValueOnlyAlias_ReportsItsCallArityWhenTheFirstItemIsDemanded(bool asynchronous, bool pending)
    {
        var ctx = Evaluator.EvalCtx.Empty.WithNeedEnv([("fn", NeedCell.Ready(new(new Result.Atom(7), 1)))]);
        var run = new Run(asynchronous, ctx);
        var source = await run.Source(pending);
        var reference = new Algorithm.Alias(null, [], [], new Expr.Param("fn"));
        // A written forwarding block has its own callable identity and forwards the item to fn.
        var carrier = new Algorithm.Alias(null, [], [], new Expr.Param("fn")) { IsReference = false };
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            var stage = await run.Stage(builtin, source, carrier);
            var first = await run.Read(BuiltinId.first, stage);
            Assert.True(first.IsError);
            var arity = Assert.IsType<EvalError.ArityMismatch>(Innermost(first.Error));
            Assert.Equal((0, 1), (arity.Expected, arity.Actual));

            var referenceStage = await run.Stage(builtin, source, reference);
            var referenceFirst = await run.Read(BuiltinId.first, referenceStage);
            Assert.True(referenceFirst.IsError);
            Assert.IsType<EvalError.NotAnAlgorithm>(Innermost(referenceFirst.Error));
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task AnUnreadSourceFailureSurvivesStageConstructionAndTheFirstDemand(bool asynchronous, bool pending)
    {
        var run = new Run(asynchronous);
        var ordinary = await run.Source(false);
        var source = pending
            ? await run.Stage(BuiltinId.filter, ordinary, PositiveReciprocal())
            : await run.Stage(BuiltinId.map, ordinary, Reciprocal());
        var mapped = await run.Stage(BuiltinId.map, source, Callback(new Expr.Num(7)));
        var filtered = await run.Stage(BuiltinId.filter, source, KeepAll());

        AssertAtom(7, await run.Read(BuiltinId.first, mapped));
        AssertAtom(pending ? 1 : 10, await run.Read(BuiltinId.first, filtered));
        AssertDivByZero(await run.Read(BuiltinId.last, mapped));
        AssertDivByZero(await run.Read(BuiltinId.last, filtered));
    }

    // ── An empty collection never uses the callback ──────────────────────────────────────────────

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task EmptyCollection_NeverUsesTheCallback(bool asynchronous)
    {
        var run = new Run(asynchronous);
        var empty = new Result.ListValue([]);

        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.map, empty, AlwaysFails())));
        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.filter, empty, AlwaysFails())));

        // A pending source with no surviving candidate: counting the stage judges the source's candidates and
        // never uses the stage's callback.
        var none = await run.Stage(BuiltinId.filter, new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]), RejectAll());
        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.map, none, AlwaysFails())));
        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.filter, none, AlwaysFails())));
    }
}
