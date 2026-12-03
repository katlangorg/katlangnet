using System.Reflection;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// The bare builtin refusal (<c>Evaluator.BareBuiltinError</c>, Lean <c>bareBuiltinError</c>,
/// ledger row E-27): a builtin read as a value with nothing supplied is an error, never a value.
/// <c>tick</c> demands its invocation; every other builtin reports the arity error its empty call
/// reports. Each body reader and its async twin returns the refusal upon matching a builtin body.
///
/// <para><b>Production reachability of each reader's builtin arm.</b> Direct internal calls are
/// separate evidence, at the end of this class.</para>
/// <list type="bullet">
/// <item><b>Output reader</b> (<c>EvalAlgOutputPreparedCore</c> and its async twin). Ordinary source
/// reaches it through any bare builtin read: <c>tick</c>, <c>count</c>, a property alias, an argument,
/// a list element or a branch. Host-built trees reach it too.</item>
/// <item><b>Loop row readers</b> (<c>EvalAlgOutputSlots</c>, <c>EvalWhileVerdictSlots</c> and their
/// async twins). Only a host-built conditional family whose selected clause body IS a builtin, used as
/// a <c>repeat</c> or <c>while</c> step, reaches them. Source cannot write such a clause body: a
/// reference to a builtin in a written clause is an expression inside that clause's body.
/// A builtin used as the step is invoked over the state supply.</item>
/// <item><b>Explicit written-slot items</b> (<c>EvalExplicitSequenceValueItems</c> and its async twin).
/// Production cannot reach it. Its only caller is the block arm of
/// <c>EvalExplicitSequenceValueExprSlots</c>, whose only outside caller is the list-literal entry. That
/// entry passes only a spread or a literal constant, and neither takes the block arm (or the capture
/// arm). For each other position the list obtains a supplied cell. A parameter can transfer its
/// existing cell or be refused during list construction. The controls below exercise captures and
/// blocks, whose values are evaluated on demand through ordinary expression evaluation.</item>
/// </list>
/// </summary>
public class BareBuiltinRefusalTests
{
    /// <summary>The routes of a host-built tree, each with its expected reader family.</summary>
    public enum HostRoute
    {
        /// <summary><see cref="Evaluator.Run(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/>: the sync readers.</summary>
        EvalRun,

        /// <summary><see cref="Evaluator.RunAsync(Expr, HostOperations, EvaluationLimits?, long?, CancellationToken)"/> with a suspending host operation: the async twins.</summary>
        EvalRunAsync,

        /// <summary>The generic evaluator (optimizations disabled).</summary>
        Generic,

        /// <summary>The optimized evaluator (loop planning and sequence fusion enabled).</summary>
        Optimized,

        /// <summary>The async twin forced by an async-capable property cache, with a suspending host operation.</summary>
        ForcedTwin,
    }

    /// <summary>How a host-built program reads a builtin body.</summary>
    public enum Shape
    {
        /// <summary>A root row that is a builtin block: the output reader.</summary>
        RootRow,

        /// <summary><c>F(1)</c>, the family's clause body a builtin: the output reader.</summary>
        FamilyCall,

        /// <summary><c>repeat(F(0), 1)</c>: the step's row reader.</summary>
        RepeatStep,

        /// <summary><c>while(F(0))</c>: the round's verdict reader.</summary>
        WhileStep,
    }

    private static readonly HostRoute[] HostRoutes = Enum.GetValues<HostRoute>();

    private sealed record HostOutcome(EvalError? Error, Result? Value, long? TickCount);

    // ── Ordinary source: the output reader on every route ──

    [Theory]
    [InlineData("tick", BuiltinId.tick, 1, 1, 1, 5, "")]
    [InlineData("count", BuiltinId.count, 1, 1, 1, 6, "")]
    [InlineData("tick + 1", BuiltinId.tick, 1, 1, 1, 5, "")]
    [InlineData("A = tick\nA + 1", BuiltinId.tick, 2, 1, 2, 2, "")]
    [InlineData("F(x) = x + 1\nF(tick)", BuiltinId.tick, 2, 3, 2, 7, "while evaluating call to F")]
    [InlineData("sum([tick])", BuiltinId.tick, 1, 6, 1, 10, "while evaluating call to sum")]
    [InlineData("if(true, tick, 0)", BuiltinId.tick, 1, 10, 1, 14, "while evaluating call to if")]
    [InlineData("[{ count }][0]", BuiltinId.count, 1, 4, 1, 9, "")]
    public async Task AnOrdinarySourceBareRead_IsTheRefusal_OnEveryRoute(
        string source, BuiltinId builtin, int startLine, int startColumn, int endLine, int endColumn, string frames)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", oracle.Kind);
        Assert.Single(oracle.Errors);

        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(new SourceSpan(startLine, startColumn, endLine, endColumn), error.Span);
        Assert.Equal(frames.Length == 0 ? [] : frames.Split(" | "), Frames(error.Source!));
        AssertRefusal(builtin, Innermost(error.Source!));

        // Nothing runs: not even a `tick` read counts.
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = Evaluator.RunCountedObserved(program, enableOptimizations: optimized);
            AssertRefusal(builtin, Innermost(result.Error));
            Assert.Equal(0, budget.TickCount);
        }

        var (twinResult, twinBudget) = await Evaluator.RunCountedObservedAsync(
            program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        AssertRefusal(builtin, Innermost(twinResult.Error));
        Assert.Equal(0, twinBudget.TickCount);
    }

    /// <summary>
    /// The refusal leaves actual invocation intact. A builtin step (<c>count</c>, the builtin row of
    /// <c>LoopStepCallableDispatchTests.CallableCategories</c>) is invoked over the state supply and
    /// never read through a row reader, and <c>tick()</c> is the invocation.
    /// </summary>
    [Theory]
    [InlineData("repeat(count([1, 2]), 1)", "2")]
    [InlineData("tick() + tick()", "3")]
    [InlineData("count([1, 2, 3])", "3")]
    public async Task AnActualInvocation_IsNotTheRefusal(string source, string expected)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal(("ok", expected), (oracle.Kind, oracle.Value));
    }

    // ── Ordinary source: list elements are formed when they are read ──

    /// <summary>
    /// The list-literal entry forms only a spread or a literal constant at once, so a capture or
    /// block element is not formed until it is read. If either reached the explicit written-slot
    /// arms, the <c>1 / 0</c> would fail the whole list.
    /// </summary>
    [Theory]
    [InlineData("[10, (1 / 0, 2)][0]", "10")]
    [InlineData("[10, { 1 / 0 }][0]", "10")]
    [InlineData("[(1, 2)*, { 1 / 0 }][1]", "2")]
    public async Task AListLiteral_DefersEveryElementExceptASpreadOrAConstant(string source, string expected)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal(("ok", expected), (oracle.Kind, oracle.Value));
    }

    // ── Host-built trees: every builtin, every reader that production reaches ──

    public static TheoryData<BuiltinId, Shape> HostBuiltCases()
    {
        var data = new TheoryData<BuiltinId, Shape>();
        foreach (var descriptor in BuiltinRegistry.AllBuiltins)
        {
            foreach (var shape in Enum.GetValues<Shape>())
                data.Add(descriptor.Id, shape);
        }

        return data;
    }

    /// <summary>
    /// A host-built builtin body refuses on every route with the error its own reader returns. Only
    /// the caller's frames are added. These host fixtures carry no spans. The two loop shapes
    /// exercise the builtin arms of the repeat and while row readers.
    /// </summary>
    [Theory]
    [MemberData(nameof(HostBuiltCases))]
    public async Task AHostBuiltBuiltinBody_IsTheRefusal_OnEveryRoute(BuiltinId builtin, Shape shape)
    {
        var program = HostProgram(builtin, shape);
        string[] frames = shape switch
        {
            Shape.RootRow => [],
            Shape.FamilyCall => ["while evaluating call to F"],
            Shape.RepeatStep => ["while evaluating call to repeat", "while evaluating call to F"],
            Shape.WhileStep => ["while evaluating call to while", "while evaluating call to F"],
            _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
        };

        foreach (var route in HostRoutes)
        {
            var outcome = await RunOn(route, program);
            Assert.True(outcome.Error is not null, $"{route}: expected the refusal, got {outcome.Value}");
            Assert.Equal(frames, Frames(outcome.Error));
            AssertRefusal(builtin, Innermost(outcome.Error));
            Assert.Null(KatLangError.FromEvalError(outcome.Error).Span);
            if (outcome.TickCount is { } ticks)
                Assert.Equal(0, ticks);
        }
    }

    /// <summary>
    /// A host-built builtin block in a list is a deferred element. It is never formed if the list is
    /// read elsewhere, and a read of it, or of a capture holding it, is the output reader's refusal
    /// with no frame. A spread of such a capture is formed at once, through the one spread arm, and
    /// refuses the same way.
    /// </summary>
    [Fact]
    public async Task AHostBuiltBuiltinListElement_IsFormedOnlyWhenRead()
    {
        Expr Count() => new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count));
        Expr Tick() => new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick));

        foreach (var route in HostRoutes)
        {
            var unread = await RunOn(route, Root(At(List(new Expr.Num(10), Count()), 0)));
            Assert.True(unread.Error is null, $"{route}: {unread.Error}");
            Assert.Equal("10", SixRouteAgreement.Neutral(unread.Value!));

            foreach (var (row, builtin) in new (Expr, BuiltinId)[]
            {
                (At(List(new Expr.Num(10), Count()), 1), BuiltinId.count),
                (At(List(new Expr.Num(10), Tick()), 1), BuiltinId.tick),
                (At(List(Capture(Count(), new Expr.Num(1))), 0), BuiltinId.count),
                (At(List(Capture(Count())), 0), BuiltinId.count),
                // The selection reads only the first position. The refusal must occur
                // while constructing the list, before selection or whole-result export.
                (At(List(new Expr.Num(10), new Expr.SequenceSpread(Capture(Count(), new Expr.Num(1)))), 0), BuiltinId.count),
            })
            {
                var read = await RunOn(route, Root(row));
                Assert.True(read.Error is not null, $"{route}: expected the refusal, got {read.Value}");
                Assert.Empty(Frames(read.Error));
                AssertRefusal(builtin, read.Error);
                Assert.Null(KatLangError.FromEvalError(read.Error).Span);
                if (read.TickCount is { } ticks)
                    Assert.Equal(0, ticks);
            }
        }
    }

    // ── Direct internal evidence (no production route) ──

    /// <summary>The four body readers and their async twins.</summary>
    public static TheoryData<string> Readers() => new()
    {
        "EvalAlgOutputPreparedCore",
        "EvalAlgOutputPreparedCoreAsync",
        "EvalAlgOutputSlots",
        "EvalAlgOutputSlotsAsync",
        "EvalWhileVerdictSlots",
        "EvalWhileVerdictSlotsAsync",
        "EvalExplicitSequenceValueItems",
        "EvalExplicitSequenceValueItemsAsync",
    };

    /// <summary>
    /// DIRECT INTERNAL EVIDENCE, NOT A PRODUCTION ROUTE. Each reader is called directly with a
    /// builtin body, for every builtin. It returns the refusal itself, unframed, and counts no tick.
    /// An async twin completes synchronously. This is the only evidence for the explicit written-slot
    /// readers, which production cannot reach (see the class summary). The other readers' production
    /// routes are pinned above.
    /// </summary>
    [Theory]
    [MemberData(nameof(Readers))]
    public void EveryReader_CalledDirectly_ReturnsTheRefusalForEveryBuiltin(string reader)
    {
        var method = typeof(Evaluator).GetMethod(reader, BindingFlags.NonPublic | BindingFlags.Static);
        Assert.NotNull(method);
        var parameters = method.GetParameters();
        Assert.Equal(typeof(Algorithm), parameters[0].ParameterType);
        Assert.Equal(typeof(Evaluator.EvalCtx), parameters[1].ParameterType);
        Assert.Equal(typeof(IReadOnlyList<(string Name, Result Value)>), parameters[2].ParameterType);
        Assert.All(parameters.Skip(3), static parameter => Assert.True(parameter.HasDefaultValue, parameter.Name));
        var isAsync = method.ReturnType.IsGenericType && method.ReturnType.GetGenericTypeDefinition() == typeof(ValueTask<>);
        Assert.Equal(reader.EndsWith("Async", StringComparison.Ordinal), isAsync);

        foreach (var descriptor in BuiltinRegistry.AllBuiltins)
        {
            var ctx = Evaluator.EvalCtx.Empty;
            IReadOnlyList<(string Name, Result Value)> valEnv = [];
            object?[] arguments = [new Algorithm.Builtin(descriptor.Id), ctx, valEnv, .. parameters.Skip(3).Select(static parameter => parameter.DefaultValue)];
            var returned = method.Invoke(null, arguments);
            Assert.NotNull(returned);
            if (isAsync)
            {
                var task = returned.GetType();
                Assert.True(
                    (bool)task.GetProperty(nameof(ValueTask<int>.IsCompletedSuccessfully))!.GetValue(returned)!,
                    $"{reader}({descriptor.Id}): the refusal completes synchronously");
                // The completed task's result, read by reflection: the reader's result type is private.
                returned = task.GetProperty("Result")!.GetValue(returned);
                Assert.NotNull(returned);
            }

            var result = returned.GetType();
            Assert.True((bool)result.GetProperty("IsError")!.GetValue(returned)!, $"{reader}({descriptor.Id}): expected the refusal");
            var error = (EvalError)result.GetProperty("Error")!.GetValue(returned)!;
            Assert.Null(RefusalMismatch(descriptor.Id, error));
            Assert.Null(error.Span);
            Assert.Equal(0, ctx.Budget.TickCount);
        }
    }

    // ── Helpers ──

    private static void AssertRefusal(BuiltinId builtin, EvalError error)
        => Assert.Null(RefusalMismatch(builtin, error));

    /// <summary>
    /// Null when <paramref name="error"/> is the refusal a bare read of <paramref name="builtin"/>
    /// reports: the invocation-required demand for a zero-arity builtin, otherwise the arity
    /// mismatch of its empty call, carrying the registry signature itself.
    /// </summary>
    private static string? RefusalMismatch(BuiltinId builtin, EvalError error)
    {
        var descriptor = BuiltinRegistry.GetBuiltin(builtin);
        if (descriptor.FixedArity == 0)
        {
            return error is EvalError.IllegalInEval { Reason: var reason }
                && reason == Evaluator.BuiltinInvocationRequiredMessage(builtin)
                    ? null
                    : $"{builtin}: expected the invocation-required refusal, got {error}";
        }

        return error is EvalError.ArityMismatch mismatch
            && mismatch.Expected == descriptor.FixedArity
            && mismatch.Actual == 0
            && ReferenceEquals(mismatch.Signature, descriptor.PlainSignature)
                ? null
                : $"{builtin}: expected ArityMismatch({descriptor.FixedArity}, 0) with the registry signature, got {error}";
    }

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    private static string[] Frames(EvalError error)
    {
        var frames = new List<string>();
        while (error is EvalError.WithContext context)
        {
            frames.Add(context.Context);
            error = context.Inner;
        }

        return [.. frames];
    }

    private static HostOperations SyncHostOperations()
        => HostOperations.Create(HostOperation.Create("tock", static (_, _) => new Result.Atom(1)));

    private static HostOperations SuspendingHostOperations()
        => HostOperations.Create(HostOperation.CreateAsync("tock", static async (_, _) =>
        {
            await Task.Yield();
            return new Result.Atom(1);
        }));

    private static async Task<HostOutcome> RunOn(HostRoute route, Expr program)
    {
        switch (route)
        {
            case HostRoute.EvalRun:
            {
                var result = Evaluator.Run(program, SyncHostOperations(), null, null, CancellationToken.None);
                return result.IsError ? new(result.Error, null, null) : new(null, result.Value, null);
            }

            case HostRoute.EvalRunAsync:
            {
                var result = await Evaluator.RunAsync(program, SuspendingHostOperations(), null, null, CancellationToken.None);
                return result.IsError ? new(result.Error, null, null) : new(null, result.Value, null);
            }

            case HostRoute.Generic:
            case HostRoute.Optimized:
            {
                var (result, budget) = Evaluator.RunCountedObserved(
                    program, enableOptimizations: route == HostRoute.Optimized, hostOperations: SyncHostOperations());
                return result.IsError ? new(result.Error, null, budget.TickCount) : new(null, result.Value.Value, budget.TickCount);
            }

            case HostRoute.ForcedTwin:
            {
                var (result, budget) = await Evaluator.RunCountedObservedAsync(
                    program,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                    hostOperations: SuspendingHostOperations());
                return result.IsError ? new(result.Error, null, budget.TickCount) : new(null, result.Value.Value, budget.TickCount);
            }

            default:
                throw new ArgumentOutOfRangeException(nameof(route), route, null);
        }
    }

    private static Expr HostProgram(BuiltinId builtin, Shape shape)
    {
        if (shape == Shape.RootRow)
            return Root(new Expr.AlgorithmExpr(new Algorithm.Builtin(builtin)));

        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), new Algorithm.Builtin(builtin))]);
        var call = Call("F", new Expr.Num(shape == Shape.FamilyCall ? 1 : 0));
        var row = shape switch
        {
            Shape.FamilyCall => call,
            Shape.RepeatStep => Call("repeat", call, new Expr.Num(1)),
            Shape.WhileStep => Call("while", call),
            _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
        };
        return Root(row, new Property("F", family, false));
    }

    private static Expr Root(Expr row, params Property[] properties)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], properties, new OutputBundle([row])));

    private static Expr Call(string callee, params Expr[] arguments)
        => new Expr.Call(new Expr.Resolve(callee), new OutputBundle(arguments));

    private static Expr List(params Expr[] items) => new Expr.ListLiteral(new OutputBundle(items));

    private static Expr Capture(params Expr[] rows) => new Expr.Capture(new OutputBundle(rows));

    private static Expr At(Expr target, int index) => new Expr.Index(target, new OutputBundle([new Expr.Num(index)]));
}
