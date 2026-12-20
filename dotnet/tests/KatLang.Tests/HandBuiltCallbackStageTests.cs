using System.Reflection;
using KatLang.Evaluation;
using KatLang.TestInfrastructure;

namespace KatLang.Tests;

/// <summary>
/// Hand-built callback controls use the same complete stage as ordinary calls. A nonempty
/// input exposes a failing first or later callback before returning any result.
/// <para><c>lean/KatLangArityLaws/HandBuiltCallbackStagesGuards.lean</c> checks the corresponding stages of
/// Lean's hand-built calls. The alias rows below exercise the CALLABLE projection of a supplied block.
/// Every row runs synchronously and asynchronously over literal and filtered inputs.</para>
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
            var built = await TryStage(builtin, collection, callback);
            Assert.True(built.IsOk, built.IsError ? built.Error.ToString() : null);
            return built.Value.Value;
        }

        public Task<EvalResult<Evaluator.CountedResult>> TryStage(BuiltinId builtin, Result collection, Algorithm callback)
            => Apply(builtin, Supplied(collection), SuppliedArguments.Block(callback, _ctx));

        /// <summary>Reads <paramref name="list"/> with <paramref name="reader"/> (<c>first</c>, <c>last</c>, <c>count</c>).</summary>
        public Task<EvalResult<Evaluator.CountedResult>> Read(BuiltinId reader, Result list) => Apply(reader, Supplied(list));

        /// <summary>
        /// The same two items, supplied directly or by a preceding filter.
        /// </summary>
        public async Task<Result> Source(bool filtered)
        {
            var ordinary = new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]);
            return filtered ? await Stage(BuiltinId.filter, ordinary, KeepAll()) : ordinary;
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

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task BothStages_FailAtTheFirstOrLaterCallback(bool asynchronous, bool filtered)
    {
        var run = new Run(asynchronous);
        var source = await run.Source(filtered);
        AssertDivByZero(await run.TryStage(BuiltinId.map, source, Reciprocal()));
        AssertDivByZero(await run.TryStage(BuiltinId.map, source, AlwaysFails()));
        AssertDivByZero(await run.TryStage(BuiltinId.filter, source, PositiveReciprocal()));
        AssertDivByZero(await run.TryStage(BuiltinId.filter, source, AlwaysFails()));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task HandBuiltAlias_InvokesTheParameterFromTheStageContext(bool asynchronous, bool filtered)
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
            AssertDivByZero(await run.TryStage(builtin, await run.Source(filtered), callback));
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ValueOnlyAlias_ReportsItsCallArityDuringTheFirstCall(bool asynchronous, bool filtered)
    {
        var ctx = Evaluator.EvalCtx.Empty.WithNeedEnv([("fn", NeedCell.Ready(new(new Result.Atom(7), 1)))]);
        var run = new Run(asynchronous, ctx);
        var source = await run.Source(filtered);
        var reference = new Algorithm.Alias(null, [], [], new Expr.Param("fn"));
        // A written forwarding block has its own callable identity and forwards the item to fn.
        var carrier = new Algorithm.Alias(null, [], [], new Expr.Param("fn")) { IsReference = false };
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            var first = await run.TryStage(builtin, source, carrier);
            Assert.True(first.IsError);
            var arity = Assert.IsType<EvalError.ArityMismatch>(Innermost(first.Error));
            Assert.Equal((0, 1), (arity.Expected, arity.Actual));

            var referenceFirst = await run.TryStage(builtin, source, reference);
            Assert.True(referenceFirst.IsError);
            Assert.IsType<EvalError.NotAnAlgorithm>(Innermost(referenceFirst.Error));
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task OneItemInput_ReturnsOneCompleteResult(bool asynchronous, bool filtered)
    {
        var run = new Run(asynchronous);
        var one = new Result.ListValue([new Result.Atom(1)]);
        var input = filtered ? await run.Stage(BuiltinId.filter, one, KeepAll()) : one;
        var mapped = await run.Stage(BuiltinId.map, input, Reciprocal());
        var kept = await run.Stage(BuiltinId.filter, input, PositiveReciprocal());
        AssertAtom(10, await run.Read(BuiltinId.first, mapped));
        AssertAtom(1, await run.Read(BuiltinId.first, kept));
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

        // A preceding filter that rejected every item also leaves the callback unused.
        var none = await run.Stage(BuiltinId.filter, new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]), RejectAll());
        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.map, none, AlwaysFails())));
        AssertAtom(0, await run.Read(BuiltinId.count, await run.Stage(BuiltinId.filter, none, AlwaysFails())));
    }
}
