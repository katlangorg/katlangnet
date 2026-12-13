using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;
using KatLang.Tests.LanguageSpec;

namespace KatLang.Tests;

/// <summary>
/// THE DIAGNOSTIC CONTEXT OF AN EXPORTED EVALUATION'S FAILURE (C# diagnostics only; Lean's error carries no such
/// context). From the owner decision recorded 2026-12-06 (Option K) until the owner decision of 2026-12-12 (option B
/// with B1 (ii)) this class pinned the context of a DETACHED-INPUT REFUSAL: on Option K's worksheet (the portable case
/// <c>exported-property-reads-through-callable-of-its-own-call</c>, named <c>…-refused-through-…</c> until then),
/// <c>P</c>'s evaluation detached <c>F(1)</c>, its <c>B(0)</c> returned into <c>F(1)</c> and read <c>y</c>, and the
/// refusal <c>UnknownName(y)</c> named the enclosing call and the exported property ("while evaluating property P"),
/// on every detached route (Option 1, owner decision 2026-12-09). Since option B an exported calculation inherits
/// nothing from its reader and nothing is detached: the worksheet returns <c>1</c>, the refusals that only detachment
/// gave are gone, and so is their frame; those pins were retired (the task's report lists them). What stays: the
/// worksheet's successful controls, the unchanged chain of every other failure of an exported evaluation and of an
/// ordinary missing name, the run-time refusals of the never-passing member reads a host can still hand to the
/// evaluator, and the local-only message's treatment of the frames around it.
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

    public enum Route { Generic, Optimized, AsyncTwin }

    public static TheoryData<Route> Routes => new() { Route.Generic, Route.Optimized, Route.AsyncTwin };

    [Fact]
    public void Worksheet_IsTheSpecificationsSourceAndProbes()
    {
        var specCase = Assert.Single(LanguageSpecCorpus.AllCases(), c => c.Id == "exported-property-reads-through-callable-of-its-own-call");
        Assert.Equal(Worksheet + "B(1)", specCase.Source);
        Assert.Equal(Worksheet + "F.P", specCase.Probes[0].Probe);
        Assert.Equal(Worksheet + "C = F(2).Algorithm\nC(1)", specCase.Probes[1].Probe);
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
    /// The ordinary missing name: a host-built free name is the plain refusal, with no other context and no property
    /// frame, and its message is unchanged.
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
    }

    // ── Controls: an access refusal that gets no frame ─────────────────────────────────────────────

    /// <summary>
    /// An access refusal no activation of an enclosing call explains — a member of a STATIC owner, which has no
    /// activation, and a member declared only in a conditional family's branches — gets no property frame from the
    /// exported root property <c>R</c> that reads it. Both, read at the root, can never pass: since the never-passing
    /// read (Option B, 2026-12-09, and the owner decision of 2026-12-11, question 1 (a), for the branch-only member) the
    /// public surface refuses those programs before they run, and their trees, handed to the evaluator as a host would,
    /// keep the run-time refusals pinned here. (Until the owner decision of 2026-12-12 this test also pinned two refusals
    /// that only detachment gave, which now return values.)
    /// </summary>
    [Fact]
    public async Task MemberAccess_Controls_KeepTheirChain()
    {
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

    private const string RefusedLText =
        "Property 'L' on `F` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.";

    private static readonly SourceSpan WrittenL = new(new SourcePosition(4, 21), new SourcePosition(4, 22));

    private static EvalError.LocalOnlyProperty RefusedL(SourceSpan span)
        => new("F", "L", PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredParameters = ["y"], Span = span };

    /// <summary>
    /// The local-only message absorbs the one frame directly around the refusal when it describes the access itself — a
    /// call, a member access or any other text — and keeps a PROPERTY frame, structured or its legacy prose alike. (Until
    /// the owner decision of 2026-12-12 that frame named the exported property whose detached evaluation the read was
    /// refused in; the formatter keeps it for any error that carries one.)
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
