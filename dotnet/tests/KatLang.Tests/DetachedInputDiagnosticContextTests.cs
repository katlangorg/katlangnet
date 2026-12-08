using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;
using KatLang.Tests.LanguageSpec;

namespace KatLang.Tests;

/// <summary>
/// THE DIAGNOSTIC CONTEXT OF A DETACHED-INPUT REFUSAL (C# diagnostics only; the structured kind, payload and source
/// location are those of the plain refusal, and Lean's error carries no such context). On Option K's worksheet
/// (the portable case <c>exported-property-refused-through-callable-of-its-own-call</c>, owner decision recorded
/// 2026-12-06), <c>B(1)</c> runs <c>G(1)</c> inside <c>F(1)</c>, which demands the exported <c>P</c>; <c>P</c>'s
/// evaluation detaches <c>F(1)</c>, and its <c>B(0)</c> returns into <c>F(1)</c> and reads <c>y</c>: <c>UnknownName(y)</c>.
/// Formerly the frames named only <c>B</c> and <c>if</c>. Now the refusal names the enclosing call whose input
/// <c>y</c> is (<c>Evaluator.UnboundParameter</c>, by its declaration's path, never a runtime identity), and the
/// exported property whose evaluation detached that call adds its own frame as the error leaves it
/// (<c>Evaluator.FrameDetachedParameterRefusal</c>, "while evaluating property P"). Every other failure of an
/// exported evaluation, and every refusal of an input that is not one of the property's own enclosing calls, passes
/// through unchanged. The successful controls <c>F.P</c> and <c>C(1)</c>, and <c>P</c>'s zero publications on
/// refusal, are unchanged; the source runner and the generated Lean guards (the spec case and HP-39) check them too.
/// </summary>
public class DetachedInputDiagnosticContextTests
{
    private const string Worksheet = """
        Cap(meta r) = r

        F(y) = {
          G(k) = if(k == 0, y, P)
          P = B(0) + 0
          Cap(G(0))
        }

        B = F(1).Algorithm

        """;

    private const string DetachedY = "parameter 'y' is an input of the enclosing call to F, not of an exported (self-contained) property";

    private const string WorksheetMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating property P: "
        + "while evaluating call to B: while evaluating call to if: " + DetachedY + ": Unknown name: y";

    private static readonly SourceSpan WrittenY = new(new SourcePosition(4, 21), new SourcePosition(4, 22));

    private static readonly string[] WorksheetFrames =
        ["call(B)", "call(if)", "property(P)", "call(B)", "call(if)", $"text({DetachedY})"];

    public enum Route { Generic, Optimized, AsyncTwin }

    public static TheoryData<Route> Routes => new() { Route.Generic, Route.Optimized, Route.AsyncTwin };

    [Fact]
    public void Worksheet_IsTheSpecificationsSourceAndProbes()
    {
        var specCase = Assert.Single(LanguageSpecCorpus.AllCases(), c => c.Id == "exported-property-refused-through-callable-of-its-own-call");
        Assert.Equal(Worksheet + "B(1)", specCase.Source);
        Assert.Equal(Worksheet + "F.P", specCase.Probes[0].Probe);
        Assert.Equal(Worksheet + "C = F(2).Algorithm\nC(1)", specCase.Probes[1].Probe);
    }

    /// <summary>
    /// The public runner, synchronous and asynchronous: the code, the location of the written <c>y</c>, the rendered
    /// message naming <c>P</c> and <c>F</c>, and the structured chain whose terminal is the plain refusal.
    /// </summary>
    [Fact]
    public async Task Worksheet_PublicRunner_NamesTheExportedPropertyAndItsEnclosingCall()
    {
        foreach (var run in new[] { KatLangEngine.Run(Worksheet + "B(1)"), await KatLangEngine.RunAsync(Worksheet + "B(1)") })
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(run);
            var error = Assert.Single(failure.Errors);
            Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
            Assert.Equal(WrittenY, error.Span);
            Assert.Equal(WorksheetMessage, error.Message);
            Assert.Equal($"[4:21] {WorksheetMessage}", error.ToString());

            var source = Assert.IsAssignableFrom<EvalError>(error.Source);
            Assert.Equal(WorksheetFrames, Frames(source));
            Assert.All(Chain(source), part => Assert.Equal(WrittenY, part.Span));
            // The terminal is the plain refusal: its kind, name and span, by record equality.
            Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, Terminal(source));
            Assert.Equal(new PropertyEvaluationContext("P"), Chain(source).OfType<EvalError.WithContext>().ElementAt(2).ErrorContext);
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Worksheet_EveryEvaluatorRoute_HasTheSameChain_AndPublishesNothing(Route route)
    {
        var (result, published) = await Run(Worksheet + "B(1)", route);

        Assert.True(result.IsError);
        Assert.Equal(WorksheetFrames, Frames(result.Error));
        Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, Terminal(result.Error));
        Assert.Equal(KatLangErrorCode.UnknownName, result.Error.Code);
        Assert.Equal(WrittenY, result.Error.Span);
        Assert.Equal(0, published);
    }

    /// <summary>The two successful controls keep their values on every route.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Worksheet_Controls_StillSucceed(Route route)
    {
        foreach (var rows in new[] { "F.P", "C = F(2).Algorithm\nC(1)" })
        {
            var (result, published) = await Run(Worksheet + rows, route);
            Assert.Equal("ok raw=1 n=1", AsyncEvaluationHarness.NeutralOf(result));
            Assert.Equal(1, published);
        }
    }

    [Fact]
    public async Task Worksheet_Controls_PublicRunner_StillSucceed()
    {
        foreach (var rows in new[] { "F.P", "C = F(2).Algorithm\nC(1)" })
        {
            foreach (var run in new[] { KatLangEngine.Run(Worksheet + rows), await KatLangEngine.RunAsync(Worksheet + rows) })
            {
                var success = Assert.IsType<RunResult.Success>(run);
                Assert.Equal(new Result.Atom(1), success.Value);
            }
        }
    }

    /// <summary>Each exported evaluation that detached the refused call adds its frame, the outer property first.</summary>
    [Fact]
    public void NestedExportedProperties_EachAddTheirFrame()
    {
        var run = KatLangEngine.Run(Worksheet.Replace("G(k) = if(k == 0, y, P)", "G(k) = if(k == 0, y, Q)", StringComparison.Ordinal)
            .Replace("  P = B(0) + 0\n", "  P = B(0) + 0\n  Q = P + 0\n", StringComparison.Ordinal) + "B(1)");

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
        Assert.Equal(["call(B)", "call(if)", "property(Q)", "property(P)", "call(B)", "call(if)", $"text({DetachedY})"],
            Frames(error.Source!));
        Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, Terminal(error.Source!));
    }

    [Fact]
    public async Task DetachedRefusal_LeavesTheSyntheticDeconstructionSourceTransparent()
    {
        var source = Worksheet.Replace("  P = B(0) + 0\n", "  x, w = B(0) + 0, 0\n  P = x + w\n", StringComparison.Ordinal) + "B(1)";

        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
            Assert.Equal(WrittenY, error.Span);
            var structured = Assert.IsAssignableFrom<EvalError>(error.Source);
            Assert.Equal(["call(B)", "call(if)", "property(P)", "property(x)", "call(B)", "call(if)", $"text({DetachedY})"],
                Frames(structured));
            Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, Terminal(structured));
            Assert.DoesNotContain("$deconstruct$", error.ToString(), StringComparison.Ordinal);
        }
    }

    /// <summary>
    /// The refusal names the call that owns the refused parameter: here <c>F</c>, an outer call of <c>P</c>'s declaring
    /// level <c>H(2)</c>; P's chain holds both activations, so P still adds its frame.
    /// </summary>
    [Fact]
    public void RefusedInputOfAnOuterCall_NamesThatCall()
    {
        const string source = """
            Cap(meta r) = r

            F(y) = {
              H(z) = {
                G(k) = if(k == 0, y, P)
                P = B(0) + 0
                Cap(G(0))
              }
              H(2)
            }

            B = F(1).Algorithm
            B(1)
            """;

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(["call(B)", "call(if)", "property(P)", "call(B)", "call(if)", $"text({DetachedY})"], Frames(error.Source!));
        Assert.Equal(new SourceSpan(new SourcePosition(5, 23), new SourcePosition(5, 24)), error.Span);
    }

    /// <summary>
    /// An exported evaluation whose own declaring chain does not hold the refused call adds no frame: the root property
    /// <c>R</c> detaches nothing, and the refusal belongs to <c>P</c>, which detached <c>F(1)</c>.
    /// </summary>
    [Fact]
    public void ExportedEvaluationThatDidNotDetachTheCall_AddsNoFrame()
    {
        const string source = """
            Cap(meta r) = r

            F(y) = {
              G(k) = if(k == 0, y, P)
              P = R + 0
              Cap(G(0))
            }

            R = B(0) + 0
            B = F(1).Algorithm
            B(1)
            """;

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(["call(B)", "call(if)", "property(P)", "call(B)", "call(if)", $"text({DetachedY})"], Frames(error.Source!));
        Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
    }

    /// <summary>A zero-supply invocation <c>P()</c> keeps its call frame, which already names <c>P</c>, and adds no other.</summary>
    [Fact]
    public void ZeroSupplyInvocation_KeepsItsCallFrame()
    {
        var run = KatLangEngine.Run(Worksheet.Replace("if(k == 0, y, P)", "if(k == 0, y, P())", StringComparison.Ordinal) + "B(1)");

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
        Assert.Equal(["call(B)", "call(if)", "call(P)", "call(B)", "call(if)", $"text({DetachedY})"], Frames(error.Source!));
    }

    /// <summary>Any other failure of an exported evaluation passes through it unchanged: no property frame.</summary>
    [Fact]
    public void OtherFailuresOfAnExportedEvaluation_AreUnchanged()
    {
        const string source = """
            F(y) = {
              P = 1 / 0
              P + y
            }
            F(1)
            """;

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(KatLangErrorCode.DivisionByZero, error.Code);
        Assert.DoesNotContain(Chain(error.Source!).OfType<EvalError.WithContext>(), frame => frame.ErrorContext is PropertyEvaluationContext);
    }

    /// <summary>
    /// The ordinary missing name: a host-built free name is the plain refusal, with no detached-input context and no
    /// property frame, and its message is unchanged. The unnamed form of the detached context is the former text.
    /// </summary>
    [Fact]
    public void OrdinaryMissingName_IsUnchanged()
    {
        var result = Evaluator.Run(new Expr.AlgorithmExpr(new Algorithm.User(
            null, [], [], [new Property("P", new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.Resolve("q")])))],
            new OutputBundle([new Expr.Resolve("P")]))));

        Assert.True(result.IsError);
        Assert.Equal(new EvalError.UnknownName("q"), Terminal(result.Error) with { Span = null });
        Assert.DoesNotContain(Chain(result.Error).OfType<EvalError.WithContext>(), frame => frame.ErrorContext is PropertyEvaluationContext or TextErrorContext);
        Assert.Equal("Unknown name: q", KatLangError.FromEvalError(result.Error).Message);
        Assert.Equal(
            "parameter 'y' is an input of the enclosing call, not of an exported (self-contained) property",
            Evaluator.DetachedParameterMessage("y", null));
    }

    // ── Helpers ────────────────────────────────────────────────────────────────────────────────────

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, int Published)> Run(string source, Route route)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        if (route == Route.AsyncTwin)
        {
            var asyncCache = new RunScopedAsyncZeroArgPropertyResultCache();
            var asyncResult = (await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
                program, zeroArgPropertyResultCache: asyncCache))).Result;
            return (asyncResult, asyncCache.PublishedCount);
        }

        var cache = new RunScopedZeroArgPropertyResultCache();
        var result = Evaluator.RunCountedObserved(program, enableOptimizations: route == Route.Optimized, zeroArgPropertyResultCache: cache).Result;
        return (result, cache.GetSnapshot().Stores);
    }

    private static IEnumerable<EvalError> Chain(EvalError error)
    {
        var current = error;
        for (; current is EvalError.WithContext frame; current = frame.Inner)
            yield return current;
        yield return current;
    }

    private static EvalError Terminal(EvalError error) => Chain(error).Last();

    private static string[] Frames(EvalError error)
        => Chain(error).OfType<EvalError.WithContext>().Select(frame => frame.ErrorContext switch
        {
            CallContext call => $"call({call.CalleeDescription})",
            PropertyEvaluationContext property => $"property({property.PropertyName})",
            TextErrorContext text => $"text({text.Message})",
            var other => other.GetType().Name,
        }).ToArray();
}
