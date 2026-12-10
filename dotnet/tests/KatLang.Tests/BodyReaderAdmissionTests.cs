using System.Reflection;
using KatLang.Evaluation.Caching;
using static KatLang.Tests.BareBuiltinRefusalTests;

namespace KatLang.Tests;

/// <summary>
/// THE BODY ADMISSION (<c>Evaluator.OutputRowsAccessError</c>; Lean <c>ActivatedBody.admissionError?</c>, asked through
/// <c>ActivatedBody.check</c>; ledger E-27 and E-34). Before it enters a non-builtin body or forms one of its rows, every body
/// reader refuses, in this order, a clause family read as a value and a user body without written output. The three body
/// readers and their async twins ask that one helper, so they refuse and admit alike.
/// <para><b>A duplicate is not the readers' to judge.</b> A program in which any level declares a name twice is refused at
/// admission, before any body is read (THE DUPLICATE NAME RULE, <see cref="DuplicateNameAdmissionTests"/>): the refusal carries
/// no caller's frame, whatever route would have read the body, and it comes before the missing output of the same body, on a
/// read and on a call alike. So no reader is handed a body that declares a name twice, and the C# admission holds no duplicate
/// arm (Lean keeps one in <c>ActivatedBody.admissionError?</c>, which no admitted program is expected to reach).</para>
/// <para>The fixtures tell the arms apart, as <c>lean/KatLangArityLaws/BodyAdmissionGuards.lean</c> does: a body with BOTH a
/// duplicate property and no output and a duplicate beside rows that would otherwise succeed and tick (both refused at
/// admission), an output-less body, a family read as a value through each arm of the conditional refusal (a literal clause,
/// a flat multi-binder clause), and an ordinary body that every reader admits, each reader returning its own output
/// shape.</para>
/// <para><b>Routes.</b> Host-built trees reach the output reader (<c>EvalAlgOutputPreparedCore</c> and its twin) through a
/// root block row and through a family call whose clause body is the fixture. Only the call reaches the reader's conditional
/// arm here: a block read of a family is refused earlier, with the same error, by the zero-argument demand law. A
/// <c>repeat</c> and a <c>while</c> step over that family reach the loop row readers. The direct calls at the end, made for
/// all six readers with every body an admitted program can hand them, isolate each reader's admission from the frames its
/// callers add. An ordinary user call is not one of these readers: it checks its callee's output before the bound body's
/// admission, an order pinned separately.</para>
/// </summary>
public class BodyReaderAdmissionTests
{
    /// <summary>A body that every body reader reads the same way.</summary>
    public enum Fixture
    {
        /// <summary>Two properties named <c>P</c> and no written output: the program is refused for the duplicate.</summary>
        DuplicateWithoutOutput,

        /// <summary>Two properties named <c>P</c> beside the rows of <see cref="OrdinaryBody"/>: the program is refused, no row is formed.</summary>
        DuplicateBesideRows,

        /// <summary>One property and no written output.</summary>
        WithoutOutput,

        /// <summary>A family of one literal clause read as a value: <c>NoMatchingBranch</c>.</summary>
        LiteralFamily,

        /// <summary>A family of one flat multi-binder clause read as a value: the arity of its call.</summary>
        FlatBinderFamily,

        /// <summary>The rows <c>tick(), P</c> read the body's own <c>P = false</c>.</summary>
        OrdinaryBody,
    }

    // ── Fixtures ──

    private static Expr Tick() => new Expr.Call(new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick)), OutputBundle.Empty);

    private static Property P(bool value) => new("P", new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.BoolLiteral(value)])));

    private static OutputBundle OrdinaryRows() => new([Tick(), new Expr.Resolve("P")]);

    private static Algorithm.User ClauseBody() => new(null, [], [], [], new OutputBundle([new Expr.Num(0)]));

    private static Algorithm Body(Fixture fixture) => fixture switch
    {
        Fixture.DuplicateWithoutOutput => new Algorithm.User(null, [], [], [P(false), P(true)], OutputBundle.Empty),
        Fixture.DuplicateBesideRows => new Algorithm.User(null, [], [], [P(false), P(true)], OrdinaryRows()),
        Fixture.WithoutOutput => new Algorithm.User(null, [], [], [P(false)], OutputBundle.Empty),
        Fixture.LiteralFamily => new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), ClauseBody())]),
        Fixture.FlatBinderFamily => new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.SequenceValue([new Pattern.Bind("a"), new Pattern.Bind("b")]), ClauseBody())]),
        Fixture.OrdinaryBody => new Algorithm.User(null, [], [], [P(false)], OrdinaryRows()),
        _ => throw new ArgumentOutOfRangeException(nameof(fixture), fixture, null),
    };

    private static bool IsFamily(Fixture fixture) => fixture is Fixture.LiteralFamily or Fixture.FlatBinderFamily;

    /// <summary>A body that declares a name twice: the program holding it is refused at admission, before any reader.</summary>
    private static bool IsDuplicate(Fixture fixture) => fixture is Fixture.DuplicateWithoutOutput or Fixture.DuplicateBesideRows;

    /// <summary>
    /// The refusal of a program that reads <paramref name="fixture"/>, or null when the body is admitted and read: the
    /// program's admission refuses a duplicate, the body admission the rest. A missing output is the reader's own; the row
    /// loop of a program nests it (Q-36).
    /// </summary>
    private static string? Refusal(Fixture fixture, bool nested) => fixture switch
    {
        Fixture.DuplicateWithoutOutput or Fixture.DuplicateBesideRows => "DuplicateProperty P",
        Fixture.WithoutOutput => nested ? "MissingOutput nested" : "MissingOutput own",
        Fixture.LiteralFamily => "NoMatchingBranch conditional",
        Fixture.FlatBinderFamily => "ArityMismatch 2 0",
        Fixture.OrdinaryBody => null,
        _ => throw new ArgumentOutOfRangeException(nameof(fixture), fixture, null),
    };

    private static string Describe(EvalError error) => error switch
    {
        EvalError.DuplicateProperty duplicate => "DuplicateProperty " + duplicate.Name,
        EvalError.MissingOutput missing => missing.IsNested ? "MissingOutput nested" : "MissingOutput own",
        EvalError.NoMatchingBranch noMatch => "NoMatchingBranch " + noMatch.AlgorithmName,
        EvalError.ArityMismatch arity => $"ArityMismatch {arity.Expected} {arity.Actual}",
        _ => error.ToString(),
    };

    // ── Host-built trees on every route ──

    public static TheoryData<Fixture, Shape> HostCases()
    {
        var data = new TheoryData<Fixture, Shape>();
        foreach (var fixture in Enum.GetValues<Fixture>())
        {
            foreach (var shape in Enum.GetValues<Shape>())
            {
                if (!(shape == Shape.RootRow && IsFamily(fixture)))
                    data.Add(fixture, shape);
            }
        }

        return data;
    }

    /// <summary>
    /// Each host-built read of a fixture, on every route, either refuses with exactly the admission's error under the caller's
    /// frames alone, forming no row and counting no tick, or reads the admitted body. A body that declares a name twice is
    /// refused with the program, before any caller's frame exists. The admitted body ticks once where its rows are formed. A
    /// <c>while</c> round reads its <c>false</c> flag first, so it forms no earlier row and returns the incoming state.
    /// </summary>
    [Theory]
    [MemberData(nameof(HostCases))]
    public async Task AHostBuiltRead_IsAdmittedOrRefused_AsTheAdmissionDecides_OnEveryRoute(Fixture fixture, Shape shape)
    {
        var program = HostProgram(Body(fixture), shape);
        string[] frames = IsDuplicate(fixture) ? [] : shape switch
        {
            Shape.RootRow => [],
            Shape.FamilyCall => ["while evaluating call to F"],
            Shape.RepeatStep => ["while evaluating call to repeat", "while evaluating call to F"],
            Shape.WhileStep => ["while evaluating call to while", "while evaluating call to F"],
            _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
        };
        var (value, ticks) = shape == Shape.WhileStep ? ("0", 0) : ("S[1, false]", 1);

        foreach (var route in HostRoutes)
        {
            var outcome = await RunOn(route, program);
            if (Refusal(fixture, nested: true) is { } refusal)
            {
                Assert.True(outcome.Error is not null, $"{route}: expected {refusal}, got {outcome.Value}");
                Assert.Equal(frames, Frames(outcome.Error));
                Assert.Equal(refusal, Describe(Innermost(outcome.Error)));
                Assert.Null(KatLangError.FromEvalError(outcome.Error).Span);
                if (outcome.TickCount is { } refusedTicks)
                    Assert.Equal(0, refusedTicks);
            }
            else
            {
                Assert.True(outcome.Error is null, $"{route}: {outcome.Error}");
                Assert.Equal(value, SixRouteAgreement.Neutral(outcome.Value!));
                if (outcome.TickCount is { } admittedTicks)
                    Assert.Equal(ticks, admittedTicks);
            }
        }
    }

    /// <summary>
    /// NOT the admission's order: an ordinary call of a user algorithm checks its callee's written output itself, after binding
    /// the supply and before the bound body's admission (Lean <c>evalNeedUserSupplyOutput</c>; C# <c>EvalNeedUserSupplyCounted</c>
    /// and its twin), so that check stays the call's own. A parameterless property <c>F</c> holding the fixture shows the read
    /// <c>F</c> and the call <c>F()</c>: both report a missing output under their own frame, and a body that declares a name
    /// twice is refused with the program, before either, whether or not it writes output. Frames: a read names the property
    /// only for its missing output, and the program's refusal carries none.
    /// </summary>
    [Theory]
    [InlineData(Fixture.DuplicateWithoutOutput, "DuplicateProperty P", "DuplicateProperty P")]
    [InlineData(Fixture.DuplicateBesideRows, "DuplicateProperty P", "DuplicateProperty P")]
    [InlineData(Fixture.WithoutOutput, "MissingOutput nested", "MissingOutput nested")]
    [InlineData(Fixture.OrdinaryBody, null, null)]
    public async Task AUserCall_ChecksItsCalleesOutputBeforeTheBodyAdmission_OnEveryRoute(Fixture fixture, string? readRefusal, string? callRefusal)
    {
        foreach (var call in new[] { false, true })
        {
            var refusal = call ? callRefusal : readRefusal;
            string[] frames = IsDuplicate(fixture) ? []
                : call ? ["while evaluating call to F"]
                : refusal is "MissingOutput nested" ? ["while evaluating property F"] : [];
            var program = Root(call ? Call("F") : new Expr.Resolve("F"), new Property("F", Body(fixture), false));
            foreach (var route in HostRoutes)
            {
                var outcome = await RunOn(route, program);
                var label = $"{route} {(call ? "F()" : "F")}";
                if (refusal is not null)
                {
                    Assert.True(outcome.Error is not null, $"{label}: expected {refusal}, got {outcome.Value}");
                    Assert.Equal(frames, Frames(outcome.Error));
                    Assert.Equal(refusal, Describe(Innermost(outcome.Error)));
                    if (outcome.TickCount is { } refusedTicks)
                        Assert.Equal(0, refusedTicks);
                }
                else
                {
                    Assert.True(outcome.Error is null, $"{label}: {outcome.Error}");
                    Assert.Equal("S[1, false]", SixRouteAgreement.Neutral(outcome.Value!));
                    if (outcome.TickCount is { } admittedTicks)
                        Assert.Equal(1, admittedTicks);
                }
            }
        }
    }

    // ── Direct internal evidence: every reader ──

    public static TheoryData<string, Fixture> DirectCases()
    {
        var data = new TheoryData<string, Fixture>();
        foreach (var reader in BareBuiltinRefusalTests.Readers())
        {
            // A reader is handed bodies of an admitted program only: none declares a name twice.
            foreach (var fixture in Enum.GetValues<Fixture>().Where(static fixture => !IsDuplicate(fixture)))
                data.Add(reader, fixture);
        }

        return data;
    }

    /// <summary>
    /// DIRECT INTERNAL EVIDENCE. Each of the six readers is called directly with each fixture an admitted program can hold. A
    /// refused body returns exactly the admission's error, unframed and unpositioned, before any row (no tick), and an async
    /// twin completes synchronously. The admitted body is entered once, and each reader returns its own shape: the output
    /// reader the combined value with its emitted count and output slots, the supply reader the slots, and the <c>while</c>
    /// round the stop of its <c>false</c> flag, read before any earlier row.
    /// </summary>
    [Theory]
    [MemberData(nameof(DirectCases))]
    public async Task EveryReader_CalledDirectly_AdmitsOrRefusesAsTheAdmissionDecides(string reader, Fixture fixture)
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

        var ctx = Evaluator.EvalCtx.Empty;
        if (isAsync)
            ctx = ctx with { Services = ctx.Services with { ZeroArgPropertyResultCache = new RunScopedAsyncZeroArgPropertyResultCache() } };

        IReadOnlyList<(string Name, Result Value)> valEnv = [];
        object?[] arguments = [Body(fixture), ctx, valEnv, .. parameters.Skip(3).Select(static parameter => parameter.DefaultValue)];
        var returned = method.Invoke(null, arguments);
        Assert.NotNull(returned);
        var refusal = Refusal(fixture, nested: false);
        if (isAsync)
        {
            var task = returned.GetType();
            if (refusal is not null)
            {
                Assert.True(
                    (bool)task.GetProperty(nameof(ValueTask<int>.IsCompletedSuccessfully))!.GetValue(returned)!,
                    $"{reader}({fixture}): the refusal completes synchronously");
            }

            // The reader's result type is private: complete the task and read its result by reflection.
            var completion = (Task)task.GetMethod(nameof(ValueTask<int>.AsTask))!.Invoke(returned, null)!;
            await completion;
            returned = completion.GetType().GetProperty("Result")!.GetValue(completion);
            Assert.NotNull(returned);
        }

        var result = returned.GetType();
        var isError = (bool)result.GetProperty("IsError")!.GetValue(returned)!;
        if (refusal is not null)
        {
            Assert.True(isError, $"{reader}({fixture}): expected {refusal}");
            var error = (EvalError)result.GetProperty("Error")!.GetValue(returned)!;
            Assert.Equal(refusal, Describe(error));
            Assert.Null(error.Span);
            Assert.Equal(0, ctx.Budget.TickCount);
            return;
        }

        Assert.False(isError, isError ? $"{reader}({fixture}): {result.GetProperty("Error")!.GetValue(returned)}" : null);
        var shape = DescribeShape(result.GetProperty("Value")!.GetValue(returned)) + " ticks=" + ctx.Budget.TickCount;
        var expected = reader.Replace("Async", "", StringComparison.Ordinal) switch
        {
            "EvalAlgOutputPreparedCore" => "value=S[1, false] emitted=2 slots=[1, false] ticks=1",
            "EvalAlgOutputSlots" => "slots=[1, false] ticks=1",
            "EvalWhileVerdictSlots" => "stop ticks=0",
            _ => throw new ArgumentOutOfRangeException(nameof(reader), reader, null),
        };
        Assert.Equal(expected, shape);
    }

    // ── Helpers ──

    /// <summary>A reader's success, by its shape: the prepared output, a slot list, or a <c>while</c> stop (null).</summary>
    private static string DescribeShape(object? value)
    {
        if (value is null)
            return "stop";
        if (value is IReadOnlyList<Result> slots)
            return "slots=" + Slots(slots);

        var prepared = value.GetType();
        var counted = (Evaluator.CountedResult)prepared.GetProperty("Counted")!.GetValue(value)!;
        var outputSlots = (IReadOnlyList<Result>)prepared.GetProperty("OutputSlots")!.GetValue(value)!;
        return $"value={SixRouteAgreement.Neutral(counted.Value)} emitted={counted.EmittedCount} slots={Slots(outputSlots)}";
    }

    private static string Slots(IReadOnlyList<Result> slots) => "[" + string.Join(", ", slots.Select(SixRouteAgreement.Neutral)) + "]";
}
