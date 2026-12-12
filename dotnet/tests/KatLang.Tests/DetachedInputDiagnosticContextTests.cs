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
/// (<c>Evaluator.FrameDetachedInputRefusal</c>, "while evaluating property P"). Every other failure of an
/// exported evaluation, and every refusal of an input that is not one of the property's own enclosing calls, passes
/// through unchanged. The successful controls <c>F.P</c> and <c>C(1)</c>, and <c>P</c>'s zero publications on
/// refusal, are unchanged; the source runner and the generated Lean guards (the spec case and HP-39) check them too.
/// <para>EVERY DETACHED ROUTE (Option 1, owner decision 2026-12-09): the same frame, under the same condition, on
/// the two routes that had none — the ROW of a runtime-target alias whose own property is exported
/// (<c>Evaluator.FrameExportedAliasRowRefusal</c>, at the binding cell's VALUE and CALLABLE finish, so every reader
/// of the cell sees it) and a detached READ OF A LOCAL-ONLY PROPERTY (<c>LocalOnlyProperty</c> records the
/// activation its key names, <c>EvalError.LocalOnlyProperty.DetachedOwnerSerial</c>, in the direct refusal and in a
/// retained cell's refused input read). The local-only message keeps a property frame directly around it (every
/// other frame there is still absorbed).</para>
/// <para>EVERY REFUSAL A DETACHED ACTIVATION CAUSES: the ACCESS refusal of a local-only member records the required
/// owner activation the site detaches (<c>Evaluator.AccessOwnersUsable</c>: a structural step, an <c>open</c>-provided
/// name, an <c>open</c> target's step, and a retained cell's refused access), and a retained alias's REUSE refusal
/// records the call its binding read an input through, which the reader detaches (<c>AliasCellInputs.Admit</c>). So the
/// exported property whose evaluation detached that call names itself there too. A refusal of another owner's
/// activation, a refusal no detached activation caused (a static owner's member, a conditional family's member), an
/// explicit invocation and a local-only alias row add no frame.</para>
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
            Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, error.InnermostEvalError);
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
        Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, error.InnermostEvalError);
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
            Assert.Equal(new EvalError.UnknownName("y") { Span = WrittenY }, error.InnermostEvalError);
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

    // ── Every detached route (Option 1, owner decision 2026-12-09) ───────────────────────────────────

    private const string Selector = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        Sel(k) = if(k > 1, Cap(Dbl(0)), Cap(Inc(0)))

        """;

    // The worksheet's shape through an alias: F.A is exported (its row reads no input of F), so its row runs detached;
    // the row's B(0) returns into F(1) and reads y.
    private const string AliasRow = Selector + """
        F(y) = {
          G(k) = if(k == 0, y, A(5))
          A = Sel(B(0)).Algorithm
          Cap(G(0))
        }
        B = F(1).Algorithm
        B(1)
        """;

    private const string AliasRowMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating call to A: while evaluating property A: "
        + "while evaluating call to Sel: while evaluating call to if: while evaluating call to B: while evaluating call to if: "
        + DetachedY + ": Unknown name: y";

    private static readonly SourceSpan AliasRowY = new(new SourcePosition(6, 21), new SourcePosition(6, 22));

    private static readonly string[] AliasRowFrames =
        ["call(B)", "call(if)", "call(A)", "property(A)", "call(Sel)", "call(if)", "call(B)", "call(if)", $"text({DetachedY})"];

    // The worksheet's shape through a local-only property: the exported P's B(0) returns into F(1) and reads L, keyed on F(1).
    private const string LocalOnlyRead = """
        Cap(meta r) = r
        F(y) = {
          L = y * 10
          G(k) = if(k == 0, L, P)
          P = B(0) + 0
          Cap(G(0))
        }
        B = F(1).Algorithm
        B(1)
        """;

    private const string RefusedLText =
        "Property 'L' on `F` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";

    private const string LocalOnlyReadMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating property P: while evaluating call to B: " + RefusedLText;

    private static readonly SourceSpan WrittenL = new(new SourcePosition(4, 21), new SourcePosition(4, 22));

    private static readonly string[] LocalOnlyReadFrames = ["call(B)", "call(if)", "property(P)", "call(B)", "call(if)"];

    // The mis-exposed rows of DetachedExportedEvaluationTests: F.A (or F.P) forced exported, which the front end classifies local-only.
    private const string MisExposedAliasRow = Selector + """
        F(y) = {
          A = Sel(y).Algorithm
          A(5)
        }
        F(1)
        """;

    private const string MisExposedLocalOnlyRead = """
        F(y) = {
          L = y * 10
          P = L + 1
          L + P
        }
        F(1)
        """;

    private static EvalError.LocalOnlyProperty RefusedL(SourceSpan span)
        => new("F", "L", PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredParameters = ["y"], Span = span };

    /// <summary>
    /// THE ROW OF AN EXPORTED RUNTIME ALIAS through the public runner, synchronous and asynchronous: <c>A</c>'s row is
    /// a detached evaluation, and the refusal of <c>y</c> it reaches names <c>A</c> below the call that needed the
    /// alias's callable. The code, the location of the written <c>y</c>, the message, the chain frame by frame and the
    /// innermost error, which is the plain refusal.
    /// </summary>
    [Fact]
    public async Task ExportedAliasRow_PublicRunner_NamesTheAlias()
    {
        DetachedExportedEvaluationTests.ClassifiedWithExposure(AliasRow, PropertyExposure.Exported, "F.A");
        foreach (var run in new[] { KatLangEngine.Run(AliasRow), await KatLangEngine.RunAsync(AliasRow) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
            Assert.Equal(AliasRowY, error.Span);
            Assert.Equal(AliasRowMessage, error.Message);
            Assert.Equal($"[6:21] {AliasRowMessage}", error.ToString());

            var source = Assert.IsAssignableFrom<EvalError>(error.Source);
            Assert.Equal(AliasRowFrames, Frames(source));
            Assert.All(Chain(source), part => Assert.Equal(AliasRowY, part.Span));
            Assert.Equal(new PropertyEvaluationContext("A"), Chain(source).OfType<EvalError.WithContext>().ElementAt(3).ErrorContext);
            Assert.Equal(new EvalError.UnknownName("y") { Span = AliasRowY }, error.InnermostEvalError);
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExportedAliasRow_EveryEvaluatorRoute_HasTheSameChain_AndPublishesNothing(Route route)
    {
        var (result, published) = await Run(AliasRow, route);

        Assert.True(result.IsError);
        Assert.Equal(AliasRowFrames, Frames(result.Error));
        Assert.Equal(new EvalError.UnknownName("y") { Span = AliasRowY }, Terminal(result.Error));
        Assert.Equal(KatLangErrorCode.UnknownName, result.Error.Code);
        Assert.Equal(AliasRowY, result.Error.Span);
        Assert.Equal(0, published);
    }

    /// <summary>
    /// The alias's binding cell publishes the framed failure once, so every reader reports it: the bare read (the cell's
    /// VALUE, whose row reports its own dot-call frame) names <c>A</c> exactly as the call through it (the CALLABLE) does.
    /// </summary>
    [Fact]
    public async Task ExportedAliasRow_BareRead_NamesTheAliasAboveItsRow()
    {
        var source = AliasRow.Replace("if(k == 0, y, A(5))", "if(k == 0, y, A)", StringComparison.Ordinal);
        const string message =
            "while evaluating call to B: while evaluating call to if: while evaluating property A: "
            + "while evaluating dotCall .Algorithm of Sel(...): while evaluating call to Sel: while evaluating call to if: "
            + "while evaluating call to B: while evaluating call to if: " + DetachedY + ": Unknown name: y";
        string[] frames = ["call(B)", "call(if)", "property(A)", "dotCall(Sel(...).Algorithm)", "call(Sel)", "call(if)", "call(B)", "call(if)", $"text({DetachedY})"];

        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
            Assert.Equal(message, error.Message);
            Assert.Equal(frames, Frames(error.Source!));
            Assert.Equal(new EvalError.UnknownName("y") { Span = AliasRowY }, error.InnermostEvalError);
        }

        foreach (var route in new[] { Route.Generic, Route.Optimized, Route.AsyncTwin })
        {
            var (result, published) = await Run(source, route);
            Assert.Equal(frames, Frames(result.Error));
            Assert.Equal(0, published);
        }
    }

    /// <summary>
    /// The mis-exposed row of <c>DetachedExportedEvaluationTests.ExportedRuntimeAliasRow_IsSuppliedDetached</c>
    /// (<c>F.A</c> forced exported, so its row <c>Sel(y)</c> reads <c>F</c>'s input) on every channel of the cell —
    /// the call <c>A(5)</c>, the zero-supply invocation <c>A()</c>, a parameter-rooted row <c>y.Inc</c> (the CALLABLE)
    /// and the bare read <c>A</c> (the VALUE) — through the public evaluator entries and on every evaluator route.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task MisExposedAliasRow_NamesTheAlias_OnEveryChannel(Route route)
    {
        var y = new SourceSpan(new SourcePosition(6, 11), new SourcePosition(6, 12));
        var cases = new (string Source, string Message, string[] Frames, SourceSpan Span)[]
        {
            (MisExposedAliasRow,
                "while evaluating call to F: while evaluating call to A: while evaluating property A: while evaluating call to Sel: " + DetachedY + ": Unknown name: y",
                ["call(F)", "call(A)", "property(A)", "call(Sel)", $"text({DetachedY})"], y),
            (MisExposedAliasRow.Replace("  A(5)\n", "  A\n", StringComparison.Ordinal),
                "while evaluating call to F: while evaluating property A: while evaluating dotCall .Algorithm of Sel(...): while evaluating call to Sel: " + DetachedY + ": Unknown name: y",
                ["call(F)", "property(A)", "dotCall(Sel(...).Algorithm)", "call(Sel)", $"text({DetachedY})"], y),
            (MisExposedAliasRow.Replace("  A(5)\n", "  A()\n", StringComparison.Ordinal),
                "while evaluating call to F: while evaluating call to A: while evaluating property A: while evaluating call to Sel: " + DetachedY + ": Unknown name: y",
                ["call(F)", "call(A)", "property(A)", "call(Sel)", $"text({DetachedY})"], y),
            ("Lib = { Inc(x) = x + 1 }\nF(y) = {\n  A = y.Inc\n  A(5)\n}\nF(Lib)\n",
                "while evaluating call to F: while evaluating call to A: while evaluating property A: " + DetachedY + ": Unknown name: y",
                ["call(F)", "call(A)", "property(A)", $"text({DetachedY})"], new SourceSpan(new SourcePosition(3, 7), new SourcePosition(3, 8))),
        };

        foreach (var (source, message, frames, span) in cases)
        {
            var program = DetachedExportedEvaluationTests.MisExposed(source, "F.A");
            var (result, _) = await Run(program, route);
            Assert.True(result.IsError);
            Assert.Equal(frames, Frames(result.Error));
            Assert.Equal(new EvalError.UnknownName("y") { Span = span }, Terminal(result.Error));

            foreach (var entry in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
            {
                var error = KatLangError.FromEvalError(entry.Error);
                Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
                Assert.Equal(span, error.Span);
                Assert.Equal(message, error.Message);
                Assert.Equal(frames, Frames(error.Source!));
                Assert.Equal(new EvalError.UnknownName("y") { Span = span }, error.InnermostEvalError);
            }
        }
    }

    /// <summary>
    /// The frame names the alias whose row runs detached: <c>A = B</c> is a transparent reference, so a call of
    /// <c>A</c> runs <c>B</c>'s row, and the refusal names <c>B</c> when <c>B</c> is exported. Forcing only <c>A</c>
    /// exported detaches nothing (<c>A</c> has no row of its own), and the run keeps its value.
    /// </summary>
    [Fact]
    public async Task AliasReference_NamesTheAliasWhoseRowRan()
    {
        var source = Selector + "F(y) = {\n  B = Sel(y).Algorithm\n  A = B\n  A(5)\n}\nF(1)\n";

        var refused = await Run(DetachedExportedEvaluationTests.MisExposed(source, "F.B"), Route.Generic);
        Assert.Equal(["call(F)", "call(A)", "property(B)", "call(Sel)", $"text({DetachedY})"], Frames(refused.Result.Error));
        Assert.Equal(["call(F)", "call(A)", "property(B)", "call(Sel)", $"text({DetachedY})"],
            Frames((await Run(DetachedExportedEvaluationTests.MisExposed(source, "F.A", "F.B"), Route.AsyncTwin)).Result.Error));

        Assert.Equal("ok raw=6 n=1", AsyncEvaluationHarness.NeutralOf((await Run(DetachedExportedEvaluationTests.MisExposed(source, "F.A"), Route.Generic)).Result));
    }

    /// <summary>
    /// A DETACHED READ OF A LOCAL-ONLY PROPERTY through the public runner, synchronous and asynchronous: <c>P</c>'s
    /// evaluation detaches <c>F(1)</c>, and <c>L</c>, keyed on <c>F(1)</c>, is refused there. The message keeps the
    /// property frame directly above the refusal (it names <c>P</c>, which the local-only message does not) and still
    /// absorbs the call frame below it, as before.
    /// </summary>
    [Fact]
    public async Task LocalOnlyRead_PublicRunner_NamesTheExportedProperty()
    {
        DetachedExportedEvaluationTests.ClassifiedWithExposure(LocalOnlyRead, PropertyExposure.Exported, "F.P");
        DetachedExportedEvaluationTests.ClassifiedWithExposure(LocalOnlyRead, PropertyExposure.LocalOnlyCapturedAncestorParameters, "F.L");
        foreach (var run in new[] { KatLangEngine.Run(LocalOnlyRead), await KatLangEngine.RunAsync(LocalOnlyRead) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(WrittenL, error.Span);
            Assert.Equal(LocalOnlyReadMessage, error.Message);
            Assert.Equal($"[4:21] {LocalOnlyReadMessage}", error.ToString());

            var source = Assert.IsAssignableFrom<EvalError>(error.Source);
            Assert.Equal(LocalOnlyReadFrames, Frames(source));
            Assert.All(Chain(source), part => Assert.Equal(WrittenL, part.Span));
            Assert.Equal(new PropertyEvaluationContext("P"), Chain(source).OfType<EvalError.WithContext>().ElementAt(2).ErrorContext);
            // The innermost error is the plain refusal: kind, names, exposure, required names, reason and span.
            Assert.Equal(RefusedL(WrittenL), error.InnermostEvalError);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, Assert.IsType<EvalError.LocalOnlyProperty>(error.InnermostEvalError).Reason);
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyRead_EveryEvaluatorRoute_HasTheSameChain_AndPublishesNothing(Route route)
    {
        var (result, published) = await Run(LocalOnlyRead, route);

        Assert.True(result.IsError);
        Assert.Equal(LocalOnlyReadFrames, Frames(result.Error));
        Assert.Equal(RefusedL(WrittenL), Terminal(result.Error));
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, result.Error.Code);
        Assert.Equal(WrittenL, result.Error.Span);
        Assert.Equal(0, published);
    }

    /// <summary>
    /// The mis-exposed read of <c>DetachedExportedEvaluationTests.LocalOnlyRead_IsRefused_EvenWhenItsEntryIsAlreadyEstablished</c>
    /// (<c>F.P</c> forced exported): its read of <c>L</c>, a HIT after the row read <c>L</c> and a miss when <c>P</c> comes
    /// first, names <c>P</c> on every evaluator route and through the public evaluator entries.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task MisExposedLocalOnlyRead_NamesTheProperty_HitAndMiss(Route route)
    {
        const string message = "while evaluating call to F: while evaluating property P: " + RefusedLText;
        var writtenL = new SourceSpan(new SourcePosition(3, 7), new SourcePosition(3, 8));
        foreach (var source in new[] { MisExposedLocalOnlyRead, MisExposedLocalOnlyRead.Replace("  L + P\n", "  P + L\n", StringComparison.Ordinal) })
        {
            var program = DetachedExportedEvaluationTests.MisExposed(source, "F.P");
            var (result, _) = await Run(program, route);
            Assert.True(result.IsError);
            Assert.Equal(["call(F)", "property(P)"], Frames(result.Error));
            Assert.Equal(RefusedL(writtenL), Terminal(result.Error));

            foreach (var entry in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
            {
                var error = KatLangError.FromEvalError(entry.Error);
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(writtenL, error.Span);
                Assert.Equal(message, error.Message);
                Assert.Equal(RefusedL(writtenL), error.InnermostEvalError);
            }
        }
    }

    /// <summary>
    /// A RETAINED CELL'S REFUSED INPUT READ (ledger R-1): the lazy position of the local alias <c>A</c> reads <c>L</c>
    /// when the mis-exposed <c>P</c> demands it, after the channel answered — refused at the read because <c>P</c>,
    /// being served, detaches <c>F(1)</c> — in both row orders. The refusal records <c>F(1)</c> as the direct one does,
    /// so it names <c>P</c>; the map frame directly around it is still absorbed by the message.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task RetainedCellsDeferredLocalOnlyRead_NamesTheExportedProperty(Route route)
    {
        const string lazy = """
            Cap(meta r) = r
            F(y) = {
              L = y * 10
              Mk(v) = {
                Z(*xs) = [1, 2].map{ n + L }
                Cap(Z())
              }
              A = Mk(5).Algorithm
              P = A[0] + 0
              ROWS
            }
            F(1), F(2)
            """;
        const string message = "while evaluating call to F: while evaluating property P: while evaluating dotCall .map of [1, 2]: " + RefusedLText;
        var deferredL = new SourceSpan(new SourcePosition(5, 30), new SourcePosition(5, 31));
        foreach (var rows in new[] { "A.count, P", "P, A.count" })
        {
            var program = DetachedExportedEvaluationTests.MisExposed(lazy.Replace("ROWS", rows, StringComparison.Ordinal), "F.P");
            var (result, published) = await Run(program, route);
            Assert.True(result.IsError);
            var frames = Frames(result.Error);
            Assert.Equal(["call(F)", "property(P)", "dotCall([1, 2].map)"], frames[..3]);
            Assert.StartsWith("text(while evaluating map transform", Assert.Single(frames[3..]), StringComparison.Ordinal);
            Assert.Equal(RefusedL(deferredL), Terminal(result.Error));
            Assert.Equal(1, published);

            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(message, error.Message);
            Assert.Equal(RefusedL(deferredL), error.InnermostEvalError);
        }
    }

    /// <summary>Nested exported properties that each detached the call add their frames, the outer property first.</summary>
    [Fact]
    public void LocalOnlyRead_NestedExportedProperties_EachAddTheirFrame()
    {
        var source = LocalOnlyRead.Replace("if(k == 0, L, P)", "if(k == 0, L, Q)", StringComparison.Ordinal)
            .Replace("  P = B(0) + 0\n", "  P = B(0) + 0\n  Q = P + 0\n", StringComparison.Ordinal);

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(["call(B)", "call(if)", "property(Q)", "property(P)", "call(B)", "call(if)"], Frames(error.Source!));
        Assert.Equal(
            "while evaluating call to B: while evaluating call to if: while evaluating property Q: while evaluating property P: "
            + "while evaluating call to B: " + RefusedLText,
            error.Message);
        Assert.Equal(RefusedL(WrittenL), error.InnermostEvalError);
    }

    // ── Controls: the cases that get no frame, on both new routes ──────────────────────────────────

    /// <summary>
    /// An exported evaluation whose declaring chain does not hold the refused call adds no frame: the root alias
    /// <c>A</c> (its row detaches nothing of <c>F</c>) and the root property <c>R</c> run inside <c>P</c>, which
    /// detached <c>F(1)</c> and alone names itself.
    /// </summary>
    [Fact]
    public async Task ExportedEvaluationsThatDidNotDetachTheCall_AddNoFrame()
    {
        var rootAlias = Selector + """
            F(y) = {
              G(k) = if(k == 0, y, P)
              P = A(5) + 0
              Cap(G(0))
            }
            A = Sel(B(0)).Algorithm
            B = F(1).Algorithm
            B(1)
            """;
        DetachedExportedEvaluationTests.ClassifiedWithExposure(rootAlias, PropertyExposure.Exported, "A", "F.P");
        var rootProperty = LocalOnlyRead.Replace("  P = B(0) + 0\n", "  P = R + 0\n", StringComparison.Ordinal)
            .Replace("B = F(1).Algorithm\n", "R = B(0) + 0\nB = F(1).Algorithm\n", StringComparison.Ordinal);

        foreach (var run in new[] { KatLangEngine.Run(rootAlias), await KatLangEngine.RunAsync(rootAlias) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(["call(B)", "call(if)", "property(P)", "call(A)", "call(Sel)", "call(if)", "call(B)", "call(if)", $"text({DetachedY})"],
                Frames(error.Source!));
            Assert.Equal(new EvalError.UnknownName("y") { Span = AliasRowY }, error.InnermostEvalError);
        }

        foreach (var run in new[] { KatLangEngine.Run(rootProperty), await KatLangEngine.RunAsync(rootProperty) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(LocalOnlyReadFrames, Frames(error.Source!));
            Assert.Equal(LocalOnlyReadMessage, error.Message);
            Assert.Equal(RefusedL(WrittenL), error.InnermostEvalError);
        }
    }

    /// <summary>
    /// An explicit invocation <c>P()</c> keeps its call frame, which already names <c>P</c>.
    /// The local-only message absorbs the innermost <c>if</c> frame and renders the call to <c>P</c>.
    /// </summary>
    [Fact]
    public async Task LocalOnlyRead_ZeroSupplyInvocation_KeepsItsCallFrame()
    {
        var source = LocalOnlyRead.Replace("if(k == 0, L, P)", "if(k == 0, L, P())", StringComparison.Ordinal);

        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(["call(B)", "call(if)", "call(P)", "call(B)", "call(if)"], Frames(error.Source!));
            Assert.Equal(
                "while evaluating call to B: while evaluating call to if: while evaluating call to P: while evaluating call to B: " + RefusedLText,
                error.Message);
            Assert.Equal(RefusedL(WrittenL), error.InnermostEvalError);
        }
    }

    /// <summary>
    /// A LOCAL-ONLY alias's row is no detached evaluation, so it adds no frame: with <c>P</c> first, <c>P</c>'s use of
    /// <c>A</c> establishes the cell and its row's read of <c>L</c> is refused while <c>P</c> is served — named by
    /// <c>P</c>, never by <c>A</c>. With the row first, <c>P</c>'s reuse of the cell is the alias's own REUSE REFUSAL:
    /// it records the call the cell read its input through (<c>F(1)</c>, which <c>P</c> detaches), so <c>P</c> names
    /// itself there too, above the call of <c>A</c> that the message absorbs.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyAliasRow_AddsNoAliasFrame_AndAReuseRefusalNamesItsReader(Route route)
    {
        const string retained = """
            Cap(meta r) = r
            Inc(n) = n + 1
            Dbl(n) = n * 2
            Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
            F(y) = {
              L = Sel(y)
              A = L.Algorithm
              P = A(5) + 0
              ROWS
            }
            F(1), F(2)
            """;

        var sibling = await Run(DetachedExportedEvaluationTests.MisExposed(retained.Replace("ROWS", "P, L.Algorithm(5), A(5)", StringComparison.Ordinal), "F.P"), route);
        Assert.True(sibling.Result.IsError);
        Assert.Equal(["call(F)", "property(P)", "call(A)"], Frames(sibling.Result.Error));
        Assert.Equal(LocalOnlyPropertyReason.Exposure, Assert.IsType<EvalError.LocalOnlyProperty>(Terminal(sibling.Result.Error)).Reason);

        var program = DetachedExportedEvaluationTests.MisExposed(retained.Replace("ROWS", "L.Algorithm(5), A(5), P", StringComparison.Ordinal), "F.P");
        var refusedReuse = new EvalError.LocalOnlyProperty("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters)
        {
            RequiredParameters = ["y"],
            Reason = LocalOnlyPropertyReason.NamedAliasReuse,
            Span = new SourceSpan(8, 7, 8, 8),
        };
        var reuse = await Run(program, route);
        Assert.Equal(["call(F)", "property(P)", "call(A)"], Frames(reuse.Result.Error));
        Assert.Equal(refusedReuse, Terminal(reuse.Result.Error));
        Assert.Equal(1, reuse.Published);

        foreach (var entry in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
        {
            var error = KatLangError.FromEvalError(entry.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(
                "while evaluating call to F: while evaluating property P: "
                + "Cannot reuse the binding of local-only alias 'A' here because it depends on an input from an enclosing call.",
                error.Message);
            Assert.Equal(refusedReuse, error.InnermostEvalError);
        }
    }

    // ── Access and reuse refusals (Option 1 on every refusal a detached activation causes) ────────────

    private const string RefusedQText =
        "Property 'Q' on `Box` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";

    private static EvalError.LocalOnlyProperty Refused(string owner, string member, SourceSpan? span = null)
        => new(owner, member, PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredParameters = ["y"], Span = span };

    // The worksheet's shape through a member: the exported P's B(0) returns into F(1) and selects Box.Q, whose owner is F(1).
    private const string MemberAccess = """
        Cap(meta r) = r
        F(y) = {
          Box = { public Q = y * 10 }
          G(k) = if(k == 0, Box.Q, P)
          P = B(0) + 0
          Cap(G(0))
        }
        B = F(1).Algorithm
        B(1)
        """;

    private const string MemberAccessMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating property P: while evaluating call to B: "
        + "while evaluating call to if: " + RefusedQText;

    private static readonly SourceSpan WrittenBoxQ = new(4, 21, 4, 26);

    private static readonly string[] MemberAccessFrames = ["call(B)", "call(if)", "property(P)", "call(B)", "call(if)", "dotCall(Box.Q)"];

    // The same through an `open`: Q is the name the open provides, refused where it is read.
    private const string OpenProvidedName = """
        Cap(meta r) = r
        F(y) = {
          open Box
          Box = { public Q = y * 10 }
          G(k) = if(k == 0, Q, P)
          P = B(0) + 0
          Cap(G(0))
        }
        B = F(1).Algorithm
        B(1)
        """;

    private static readonly SourceSpan WrittenQ = new(5, 21, 5, 22);

    /// <summary>
    /// THE ACCESS REFUSAL OF A LOCAL-ONLY MEMBER through the public runner, synchronous and asynchronous: <c>P</c>'s
    /// evaluation detaches <c>F(1)</c>, the owner <c>Box.Q</c> requires, so the access is refused through that
    /// activation and <c>P</c> names itself — on a structural step (whose member-access frame the message absorbs, as
    /// before) and for a name an <c>open</c> provides. The code, the location, the message, the chain frame by frame
    /// and the innermost error, which is the plain refusal.
    /// </summary>
    [Fact]
    public async Task MemberAccess_PublicRunner_NamesTheExportedProperty()
    {
        var cases = new (string Source, string Message, string[] Frames, SourceSpan Span, EvalError Innermost)[]
        {
            (MemberAccess, MemberAccessMessage, MemberAccessFrames, WrittenBoxQ, Refused("Box", "Q")),
            (OpenProvidedName,
                "while evaluating call to B: while evaluating call to if: while evaluating property P: while evaluating call to B: " + RefusedQText,
                ["call(B)", "call(if)", "property(P)", "call(B)", "call(if)"], WrittenQ, Refused("Box", "Q", WrittenQ)),
        };

        foreach (var (source, message, frames, span, innermost) in cases)
        {
            DetachedExportedEvaluationTests.ClassifiedWithExposure(source, PropertyExposure.Exported, "F.P");
            foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            {
                var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(span, error.Span);
                Assert.Equal(message, error.Message);
                Assert.Equal($"[{span.Start.Line}:{span.Start.Column}] {message}", error.ToString());

                var structured = Assert.IsAssignableFrom<EvalError>(error.Source);
                Assert.Equal(frames, Frames(structured));
                Assert.Equal(new PropertyEvaluationContext("P"), Chain(structured).OfType<EvalError.WithContext>().ElementAt(2).ErrorContext);
                Assert.Equal(innermost, error.InnermostEvalError);
                Assert.Equal(LocalOnlyPropertyReason.Exposure, Assert.IsType<EvalError.LocalOnlyProperty>(error.InnermostEvalError).Reason);
            }
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task MemberAccess_EveryEvaluatorRoute_HasTheSameChain_AndPublishesNothing(Route route)
    {
        var (result, published) = await Run(MemberAccess, route);

        Assert.True(result.IsError);
        Assert.Equal(MemberAccessFrames, Frames(result.Error));
        Assert.Equal(Refused("Box", "Q"), Terminal(result.Error));
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, result.Error.Code);
        Assert.Equal(WrittenBoxQ, result.Error.Span);
        Assert.Equal(0, published);
    }

    /// <summary>
    /// EVERY ACCESS ROUTE (the mis-exposed rows of <c>DetachedExportedEvaluationTests</c> § 2, <c>F.P</c> forced
    /// exported): the member read as a VALUE, with <c>P</c> first and after the row's own admitted read; a name an
    /// <c>open</c> provides, in both orders; a step of an <c>open</c> TARGET (<c>Lib.Sub</c>, refused while the level is
    /// resolved); a member CALL; the member's CALLABLE handed to another algorithm; a static alias path through the
    /// member; the refusal of an OUTER call's input (<c>P</c>'s chain holds both calls); two exported properties that
    /// each detached the call; a step of a dotted RECEIVER and a nested receiver's member; the receiver of a
    /// <c>.Algorithm</c> link, inline and as a runtime-target alias's row (an exported alias names itself, and its
    /// exported reader names itself above it); and an <c>open</c> target that is a reference to the refused member.
    /// Each names the exported property on every evaluator route and through the public evaluator entries, with the
    /// plain refusal as the innermost error and the publications of the unframed run.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task MisExposedMemberAccess_NamesTheProperty_OnEveryAccessRoute(Route route)
    {
        const string head = "while evaluating call to F: while evaluating property P: ";
        const string refusedMk = "Property 'Mk' on `Box` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";
        const string refusedSub = "Property 'Sub' on `Lib` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";
        const string refusedInQ = "Property 'Q' on `Box.In` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";
        const string refusedR = "Property 'R' on `Box` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";
        const string openTarget = "F(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public V = 7\n      y\n    }\n    0\n  }\n  P = V + 0\n  ROW\n}\nF(1)\n";
        const string linked = "Cap(meta r) = r\nInc(x) = x + 1\nF(y) = {\n  Box = { public R = Cap(Inc(y)) }\nROWS}\nF(1)\n";
        var cases = new (string Source, string[] Exported, string[] Frames, string Message, EvalError Terminal, SourceSpan Span, int Published)[]
        {
            ("F(y) = {\n  Box = { public Q = y * 10 }\n  P = Box.Q + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "dotCall(Box.Q)"], head + RefusedQText, Refused("Box", "Q"), new(3, 7, 3, 12), 0),
            ("F(y) = {\n  Box = { public Q = y * 10 }\n  P = Box.Q + 0\n  Box.Q + P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "dotCall(Box.Q)"], head + RefusedQText, Refused("Box", "Q"), new(3, 7, 3, 12), 1),
            ("F(y) = {\n  open Box\n  Box = { public Q = y * 10 }\n  P = Q + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)"], head + RefusedQText, Refused("Box", "Q", new(4, 7, 4, 8)), new(4, 7, 4, 8), 0),
            ("F(y) = {\n  open Box\n  Box = { public Q = y * 10 }\n  P = Q + 0\n  Q + P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)"], head + RefusedQText, Refused("Box", "Q", new(4, 7, 4, 8)), new(4, 7, 4, 8), 1),
            (openTarget.Replace("ROW", "P", StringComparison.Ordinal), ["F.P"],
                ["call(F)", "property(P)", "OpenResolutionContext"], head + refusedSub, Refused("Lib", "Sub", new(2, 8, 2, 15)), new(2, 8, 2, 15), 0),
            (openTarget.Replace("ROW", "V + P", StringComparison.Ordinal), ["F.P"],
                ["call(F)", "property(P)", "OpenResolutionContext"], head + refusedSub, Refused("Lib", "Sub", new(2, 8, 2, 15)), new(2, 8, 2, 15), 1),
            ("F(y) = {\n  Box = { public Mk(k) = k + y }\n  P = Box.Mk(5) + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "dotCall(Box.Mk)"], head + refusedMk, Refused("Box", "Mk"), new(3, 7, 3, 16), 0),
            ("Ap(f) = f(5)\nF(y) = {\n  Box = { public Mk(k) = k + y }\n  P = Ap(Box.Mk) + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "call(Ap)", "call(f)"], head + "while evaluating call to Ap: " + refusedMk,
                Refused("Box", "Mk", new(4, 10, 4, 16)), new(4, 10, 4, 16), 0),
            ("F(y) = {\n  Box = { public Mk(k) = k + y }\n  A = Box.Mk\n  P = A(5) + 0\n  P\n}\nF(1)\n", ["F.P", "F.A"],
                ["call(F)", "property(P)", "call(A)"], head + refusedMk, Refused("Box", "Mk", new(3, 7, 3, 13)), new(3, 7, 3, 13), 0),
            ("F(y) = {\n  H(z) = {\n    Box = { public Q = y * 10 }\n    P = Box.Q + z\n    P\n  }\n  H(2)\n}\nF(1)\n", ["F.H.P"],
                ["call(F)", "call(H)", "property(P)", "dotCall(Box.Q)"],
                "while evaluating call to F: while evaluating call to H: while evaluating property P: " + RefusedQText,
                Refused("Box", "Q"), new(4, 9, 4, 14), 0),
            ("F(y) = {\n  Box = { public Q = y * 10 }\n  P = Box.Q + 0\n  R = P + 0\n  R\n}\nF(1)\n", ["F.P", "F.R"],
                ["call(F)", "property(R)", "property(P)", "dotCall(Box.Q)"],
                "while evaluating call to F: while evaluating property R: while evaluating property P: " + RefusedQText,
                Refused("Box", "Q"), new(3, 7, 3, 12), 0),
            // A step of the receiver walk (`Sub`, before `V` is selected), and a nested receiver's member.
            ("F(y) = {\n  Lib = {\n    public Sub = {\n      public V = 7\n      y\n    }\n    0\n  }\n  P = Lib.Sub.V + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "dotCall(Lib.Sub.V)"], head + refusedSub, Refused("Lib", "Sub", new(9, 7, 9, 14)), new(9, 7, 9, 14), 0),
            ("F(y) = {\n  Box = { public In = { public Q = y * 10 } }\n  P = Box.In.Q + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "dotCall(Box.In.Q)"], head + refusedInQ, Refused("Box.In", "Q"), new(3, 7, 3, 15), 0),
            // The receiver of a `.Algorithm` link: written inline, and as the row of a runtime-target alias. The
            // exported alias's row is its own detached evaluation, so the alias names itself below its call.
            (linked.Replace("ROWS", "  P = Box.R.Algorithm(5) + 0\n  P\n", StringComparison.Ordinal), ["F.P"],
                ["call(F)", "property(P)", "dotCall(Box.R.Algorithm)"], head + refusedR, Refused("Box", "R", new(5, 7, 5, 12)), new(5, 7, 5, 12), 0),
            (linked.Replace("ROWS", "  A = Box.R.Algorithm\n  A(5)\n", StringComparison.Ordinal), ["F.A"],
                ["call(F)", "call(A)", "property(A)"], "while evaluating call to F: while evaluating call to A: while evaluating property A: " + refusedR,
                Refused("Box", "R", new(5, 7, 5, 12)), new(5, 7, 5, 12), 0),
            (linked.Replace("ROWS", "  A = Box.R.Algorithm\n  P = A(5) + 0\n  P\n", StringComparison.Ordinal), ["F.P", "F.A"],
                ["call(F)", "property(P)", "call(A)", "property(A)"],
                head + "while evaluating call to A: while evaluating property A: " + refusedR,
                Refused("Box", "R", new(5, 7, 5, 12)), new(5, 7, 5, 12), 0),
            // An `open` target that is a reference to the refused member (`T = Lib.Sub`).
            ("F(y) = {\n  open T\n  T = Lib.Sub\n  Lib = {\n    public Sub = {\n      public V = 7\n      y\n    }\n    0\n  }\n  P = V + 0\n  P\n}\nF(1)\n", ["F.P"],
                ["call(F)", "property(P)", "OpenResolutionContext"], head + refusedSub, Refused("Lib", "Sub", new(3, 7, 3, 14)), new(3, 7, 3, 14), 0),
        };

        foreach (var (source, exported, frames, message, terminal, span, expectedPublished) in cases)
        {
            var program = DetachedExportedEvaluationTests.MisExposed(source, exported);
            var (result, published) = await Run(program, route);
            Assert.True(result.IsError);
            Assert.Equal(frames, Frames(result.Error));
            Assert.Equal(terminal, Terminal(result.Error));
            Assert.Equal(span, result.Error.Span);
            Assert.Equal(expectedPublished, published);

            foreach (var entry in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
            {
                var error = KatLangError.FromEvalError(entry.Error);
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(span, error.Span);
                Assert.Equal(message, error.Message);
                Assert.Equal(frames, Frames(error.Source!));
                Assert.Equal(terminal, error.InnermostEvalError);
            }
        }
    }

    /// <summary>
    /// A RETAINED ALIAS'S REUSE REFUSAL through the public runner, synchronous and asynchronous (the receiver-head
    /// replay's WC4, and HP-29a's unnamed alias): the exported <c>P</c> of <c>F(1)</c> reuses a binding whose
    /// computation read <c>F(1)</c>'s <c>y</c>, the call <c>P</c> detaches, so <c>P</c> names itself above the
    /// refusal. The frame directly around the refusal — the call of <c>A</c>, the <c>.Algorithm</c> link — is still
    /// absorbed by the message; the innermost error is the alias's own refusal with its reason.
    /// </summary>
    [Fact]
    public async Task AliasReuse_PublicRunner_NamesTheReader()
    {
        const string selected = "while evaluating call to B: while evaluating call to if: while evaluating call to if: while evaluating property P: ";
        var cases = new (string Source, string Message, string[] Frames, SourceSpan Span, EvalError Innermost)[]
        {
            (HostParentDifferentialCorpus.HeldMemberCallWitness.Replace("B(1), A(1)", "A(1), B(1)", StringComparison.Ordinal),
                selected + "Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.",
                ["call(B)", "call(if)", "call(if)", "property(P)", "call(A)"], new(8, 7, 8, 8),
                new EvalError.LocalOnlyProperty("an enclosing call", "A", PropertyExposure.Exported)
                {
                    RequiredParameters = [], Reason = LocalOnlyPropertyReason.NamedAliasReuse, Span = new SourceSpan(8, 7, 8, 8),
                }),
            (HostParentDifferentialCorpus.UnnamedAliasReuse,
                selected + "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.",
                ["call(B)", "call(if)", "call(if)", "property(P)", "dotCall(X.Algorithm)"], new(4, 7, 4, 21),
                new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm)
                {
                    Reason = LocalOnlyPropertyReason.UnnamedAliasReuse,
                }),
        };

        foreach (var (source, message, frames, span, innermost) in cases)
        {
            foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            {
                var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(span, error.Span);
                Assert.Equal(message, error.Message);
                Assert.Equal(frames, Frames(error.Source!));
                Assert.Equal(new PropertyEvaluationContext("P"), Chain(error.Source!).OfType<EvalError.WithContext>().ElementAt(3).ErrorContext);
                Assert.Equal(innermost, error.InnermostEvalError);
            }

            foreach (var route in new[] { Route.Generic, Route.Optimized, Route.AsyncTwin })
                Assert.Equal(frames, Frames((await Run(source, route)).Result.Error));
        }
    }

    /// <summary>
    /// A RETAINED CELL'S REFUSED ACCESS (ledger R-1), on the held member call's witness: the access of <c>Box.Mk</c>
    /// is an input of the exported root alias's cell, admitted while <c>F(1)</c> is attached and refused when the
    /// exported <c>Q</c> of <c>F(1)</c>, being served, demands it again — through the member itself, and through a step
    /// of the <c>open</c> target that provides <c>Box</c> (the admission the cell kept for it). Each records
    /// <c>F(1)</c>, so <c>Q</c> names itself; the root alias, whose chain holds no call, adds nothing.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task RetainedCellsRefusedAccess_NamesTheExportedProperty(Route route)
    {
        var repeated = HostParentDifferentialCorpus.HeldMemberCallWitness.Replace("[v]", "[Cap(v).Invoke()]", StringComparison.Ordinal)
            .Replace("Cap(v).Arguments.count", "Cap(v).Invoke()", StringComparison.Ordinal);
        var opened = repeated.Replace("  Box = { public Mk(k) = if(true, k + 1, y + 0) }\n",
            "  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = k + 1 }\n      y\n    }\n    0\n  }\n", StringComparison.Ordinal);
        Assert.NotEqual(repeated, opened);
        string[] selection = ["call(B)", "call(if)", "call(if)", "call(if)", "property(Q)"];

        var member = await Run(repeated, route);
        Assert.Equal([.. selection, "dotCall(Cap(...).Invoke)", "dotCall(Box.Mk)"], Frames(member.Result.Error));
        Assert.Equal(Refused("Box", "Mk"), Terminal(member.Result.Error));

        var step = await Run(opened, route);
        Assert.Equal([.. selection, "dotCall(Cap(...).Invoke)", "dotCall(Box.Mk)", "OpenResolutionContext"], Frames(step.Result.Error));
        Assert.Equal(Refused("Lib", "Sub", new SourceSpan(7, 8, 7, 15)), Terminal(step.Result.Error));
        Assert.Equal(
            "while evaluating call to B: while evaluating call to if: while evaluating call to if: while evaluating call to if: "
            + "while evaluating property Q: while evaluating dotCall .Invoke of Cap(...): while evaluating dotCall .Mk of Box: "
            + "Property 'Sub' on `Lib` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.",
            KatLangError.FromEvalError(step.Result.Error).Message);
    }

    // ── Controls: an access refusal that gets no frame ─────────────────────────────────────────────

    /// <summary>
    /// The cases that keep their chain: an exported evaluation whose declaring chain does not hold the refused call
    /// (the root <c>R</c> runs inside <c>P</c>, which alone names itself); an explicit invocation <c>P()</c>, already
    /// framed by its call; and an access no detached activation refused — a member of a STATIC owner, which has no
    /// activation, and a member declared only in a conditional family's branches — which records none, so the
    /// exported root property <c>R</c> that reads it adds nothing. Both, read at the root, can never pass: since the
    /// never-passing read (Option B, 2026-12-09, and the owner decision of 2026-12-11, question 1 (a), for the branch-only
    /// member) the public surface refuses those programs before they run, and their trees, handed to the evaluator as a
    /// host would, keep the run-time refusals pinned here.
    /// </summary>
    [Fact]
    public async Task MemberAccess_Controls_KeepTheirChain()
    {
        var cases = new (string Source, string[] Frames, string Message)[]
        {
            (MemberAccess.Replace("  P = B(0) + 0\n", "  P = R + 0\n", StringComparison.Ordinal)
                .Replace("B = F(1).Algorithm\n", "R = B(0) + 0\nB = F(1).Algorithm\n", StringComparison.Ordinal),
                MemberAccessFrames, MemberAccessMessage),
            (MemberAccess.Replace("if(k == 0, Box.Q, P)", "if(k == 0, Box.Q, P())", StringComparison.Ordinal),
                ["call(B)", "call(if)", "call(P)", "call(B)", "call(if)", "dotCall(Box.Q)"],
                "while evaluating call to B: while evaluating call to if: while evaluating call to P: while evaluating call to B: while evaluating call to if: " + RefusedQText),
        };

        foreach (var (source, frames, message) in cases)
        {
            foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            {
                var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(frames, Frames(error.Source!));
                Assert.Equal(message, error.Message);
                Assert.IsType<EvalError.LocalOnlyProperty>(error.InnermostEvalError);
            }
        }

        const string staticOwner = "Algo = {\n  Prop = x + 1\n  x\n}\nR = Algo.Prop + 0\nR\n";
        foreach (var run in new[] { KatLangEngine.Run(staticOwner), await KatLangEngine.RunAsync(staticOwner) })
            NeverPassingReadTests.AssertRefusedBeforeRunning(run, "Prop", 5, 5);
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            var refused = (await Run(new Expr.AlgorithmExpr(DetachedExportedEvaluationTests.HostTree(staticOwner)), route)).Result;
            Assert.True(refused.IsError, AsyncEvaluationHarness.NeutralOf(refused));
            Assert.Equal(["dotCall(Algo.Prop)"], Frames(refused.Error));
            Assert.Equal(
                "Property 'Prop' on `Algo` is local-only because it depends on parameter 'x', and a required owner activation is unavailable in this lexical context.",
                KatLangError.FromEvalError(refused.Error).Message);
            Assert.IsType<EvalError.LocalOnlyProperty>(Terminal(refused.Error));
        }

        // A member declared only inside a conditional family's branches, read through the statically known family, can never
        // pass either: since the owner decision of 2026-12-11 (question 1 (a)) the public surface refuses that program before
        // it runs, with the evaluator's message at the read, and its tree keeps the run-time refusal and its chain.
        const string branchOnly = "Outer(0) = {\n  Inner = 1\n  0\n}\nOuter(x) = {\n  Inner = x + 1\n  x\n}\nR = Outer.Inner + 0\nR\n";
        const string branchOnlyMessage =
            "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.";
        foreach (var run in new[] { KatLangEngine.Run(branchOnly), await KatLangEngine.RunAsync(branchOnly) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(new SourceSpan(9, 5, 9, 16), error.Span);
            Assert.Equal(branchOnlyMessage, error.Message);
        }
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            var refused = (await Run(new Expr.AlgorithmExpr(DetachedExportedEvaluationTests.HostTree(branchOnly)), route)).Result;
            Assert.True(refused.IsError, AsyncEvaluationHarness.NeutralOf(refused));
            Assert.Equal(["dotCall(Outer.Inner)"], Frames(refused.Error));
            Assert.Equal(branchOnlyMessage, KatLangError.FromEvalError(refused.Error).Message);
            Assert.IsType<EvalError.LocalOnlyProperty>(Terminal(refused.Error));
        }
    }

    /// <summary>
    /// The local-only message absorbs the one frame directly around the refusal when it describes the access itself — a
    /// call, a member access or any other text — and keeps a PROPERTY frame, structured or its legacy prose alike, which
    /// names the exported property whose detached evaluation the read was refused in.
    /// </summary>
    [Fact]
    public void LocalOnlyMessage_KeepsAPropertyFrame_AndAbsorbsEveryOtherFrame()
    {
        var refused = RefusedL(WrittenL);
        Assert.Equal("while evaluating property P: " + RefusedLText,
            KatLangError.FromEvalError(new EvalError.WithContext(new PropertyEvaluationContext("P"), refused)).Message);
        Assert.Equal("while evaluating property P: " + RefusedLText,
            KatLangError.FromEvalError(new EvalError.WithContext("while evaluating property P", refused)).Message);
        Assert.Equal(RefusedLText, KatLangError.FromEvalError(new EvalError.WithContext(new CallContext("P"), refused)).Message);
        Assert.Equal(RefusedLText, KatLangError.FromEvalError(new EvalError.WithContext(new DotCallContext("F", "L"), refused)).Message);
        Assert.Equal(RefusedLText, KatLangError.FromEvalError(new EvalError.WithContext("while evaluating map transform", refused)).Message);
        Assert.Equal(RefusedLText, KatLangError.FromEvalError(refused).Message);
    }

    // ── Helpers ────────────────────────────────────────────────────────────────────────────────────

    private static Task<(EvalResult<Evaluator.CountedResult> Result, int Published)> Run(string source, Route route)
        => Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root), route);

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, int Published)> Run(Expr program, Route route)
    {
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
            DotCallContext dot => $"dotCall({dot.ReceiverDescription}.{dot.PropertyName})",
            var other => other.GetType().Name,
        }).ToArray();
}
