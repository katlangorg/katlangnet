using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE HELD MEMBER CALL THROUGH THE PUBLIC ENTRY POINTS (ledger R-1; owner decision 2026-12-05, Option A). Selecting a
/// dotted member while its enclosing call is attached records that selection; every actual execution of the held member
/// call then resolves its argumentless member path again, in the plan's captured caller context and under the access state
/// of that execution, and a refusal there ends the call before its arguments are prepared or the member is dispatched.
/// The public entry points run without an observer. The host-parent differential checks the same programs (HP-25o…t)
/// against Lean. <c>KatLangEngine.Run</c> and <c>KatLangEngine.RunAsync</c> must report the refusal
/// with the structure, frames and location of Lean's <c>localOnlyProperty "Box" "Mk" (localCapturedAncestorParams ["y"])</c>,
/// and one frame more, which Lean's error does not carry: the exported <c>Q</c>, whose detached evaluation demanded
/// the held call, names itself (<c>Evaluator.FrameDetachedInputRefusal</c>; C# diagnostics only, Option 1 of 2026-12-09).
/// The programs are the tracked replay's witness W (<c>docs/design/experiments/receiver-head/witness.kat</c>) and its
/// one-edit variants.
/// </summary>
public class HeldMemberCallExecutionTests
{
    // Lean's frames of W's refusal, outermost first (the replay's `#eval` of `runResult treeW`).
    private static readonly string[] LeanFrames =
    [
        "while evaluating call to B", "while evaluating call to if", "while evaluating call to if",
        "while evaluating call to if", "while evaluating dotCall .Mk of Box",
    ];

    // The C#-only frame of the exported property whose evaluation detached F(1): below the three `if` frames that
    // selected Q, above everything Q's evaluation demanded.
    private const string DetachedReaderFrame = "while evaluating property Q";

    // The C# chain: Lean's frames with Q's frame where Q's evaluation starts.
    private static readonly string[] ExpectedFrames = [.. LeanFrames[..4], DetachedReaderFrame, LeanFrames[4]];

    private const string MkRefusalMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating call to if: while evaluating call to if: "
        + DetachedReaderFrame + ": "
        + "Property 'Mk' on `Box` is local-only because it depends on parameter 'y', and a required owner activation is "
        + "unavailable in this lexical context.";

    // `Box.Mk(5)` in line 10 of every variant below.
    private static readonly SourceSpan HeldCall = new(10, 28, 10, 37);

    private static string W => HostParentDifferentialCorpus.HeldMemberCallWitness;

    private static string WC1 => W.Replace("B(1), A(1)", "B(1), A(0)", StringComparison.Ordinal);

    private static string AttachedLast(string source) => source.Replace(", B(2)\n", ", B(1)[0]\n", StringComparison.Ordinal);

    // The same held call executed by Invoke() at A(1), attached, and again by Q's demand of P's position.
    private static string Repeated(string source) => source.Replace("[v]", "[Cap(v).Invoke()]", StringComparison.Ordinal)
        .Replace("Cap(v).Arguments.count", "Cap(v).Invoke()", StringComparison.Ordinal);

    [Fact]
    public void Variants_AreOneEditOfTheTrackedWitness()
    {
        Assert.Equal(File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs/design/experiments/receiver-head/witness.kat")).ReplaceLineEndings("\n"), W);
        Assert.NotEqual(W, WC1);
        Assert.NotEqual(W, AttachedLast(W));
        Assert.NotEqual(W, Repeated(W));
        Assert.True(SourceProvenance.ParseValid(W).Root is not null);
    }

    /// <summary>
    /// W: <c>A(1)</c> inspects the held <c>Box.Mk(5)</c>'s argument count while <c>F(1)</c> is attached, which selects
    /// <c>Mk</c>; <c>B(2)</c>'s exported <c>Q</c> then demands <c>P[0]</c>, whose VALUE executes the held call while the run
    /// serves the detached <c>F(1)</c>. That execution's own selection of <c>Mk</c> is refused, with Lean's payload, Lean's
    /// frames around <c>Q</c>'s own and the held call's location — on the synchronous and the asynchronous entry alike.
    /// </summary>
    [Fact]
    public async Task Witness_IsRefusedAtTheExecutionsSelectionOfTheHeldMember()
    {
        foreach (var run in new[] { KatLangEngine.Run(W), await KatLangEngine.RunAsync(W) })
            AssertMkRefusal(run);

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(W).Root);
        var suspended = await RunSuspending(program);
        Assert.True(suspended.IsError);
        Assert.Equal(ExpectedFrames, Frames(suspended.Error));
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(suspended.Error.UnwrapContext());
        Assert.Equal(("Box", "Mk"), (refusal.ObjectDesc, refusal.PropertyName));
    }

    [Theory]
    [InlineData("W", "select, execute refused")]
    [InlineData("WC1", "select refused")]
    [InlineData("WC2", "select, execute")]
    [InlineData("repeated", "select, execute, execute refused")]
    public async Task DirectMemberReads_FollowTheHeldCallsRoute(string variant, string expected)
    {
        var source = variant switch
        {
            "W" => W,
            "WC1" => WC1,
            "WC2" => AttachedLast(W),
            "repeated" => Repeated(W),
            _ => throw new ArgumentOutOfRangeException(nameof(variant)),
        };
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var asyncTwin in new[] { false, true })
        {
            var reads = new List<(Evaluator.InvocationPlan Plan, bool Execution, bool HasRoute, EvalError? Error)>();
            var observations = new EvaluationObservations
            {
                PlannedMemberSelected = (plan, execution, error) =>
                {
                    if (plan.Source.Span == HeldCall)
                        reads.Add((plan, execution, plan.RouteState is not null, error));
                },
            };
            var result = asyncTwin
                ? await RunSuspending(program, observations)
                : Evaluator.RunCountedObserved(program, observations: observations).Result;
            Assert.Equal(variant == "WC2", result.IsOk);
            Assert.All(reads, read =>
            {
                Assert.Same(reads[0].Plan, read.Plan);
                Assert.Equal(read.Execution, read.HasRoute);
                if (read.Error is not null)
                    Assert.Equal("Mk", Assert.IsType<EvalError.LocalOnlyProperty>(read.Error).PropertyName);
            });
            Assert.Equal(expected, string.Join(", ", reads.Select(read =>
                (read.Execution ? "execute" : "select") + (read.Error is null ? "" : " refused"))));
        }
    }

    private static async Task<EvalResult<Evaluator.CountedResult>> RunSuspending(Expr program, EvaluationObservations? observations = null)
    {
        var cache = new SuspendingAsyncZeroArgPropertyResultCache();
        var run = await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache, observations: observations);
        Assert.True(cache.AsyncAccesses > 0);
        Assert.Equal(0, cache.SyncAccesses);
        return run.Result;
    }

    /// <summary>
    /// WC1 (<c>A(0)</c> for <c>A(1)</c>): nothing selects <c>Mk</c> before <c>Q</c>, so the FIRST selection — the route's
    /// classification by the VALUE under <c>Q</c> — is refused: the same structured error, frames and location as W.
    /// </summary>
    [Fact]
    public async Task WC1_IsRefusedAtTheFirstSelection_WithTheSameErrorAndLocation()
    {
        foreach (var run in new[] { KatLangEngine.Run(WC1), await KatLangEngine.RunAsync(WC1) })
            AssertMkRefusal(run);
    }

    /// <summary>
    /// WC2 (<c>B(1)[0]</c> for <c>B(2)</c>): the late execution is the row's own, attached, so nothing detached is served and
    /// the five values are returned.
    /// </summary>
    [Fact]
    public async Task WC2_AttachedExecution_ReturnsTheFiveValues()
    {
        var source = AttachedLast(W);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            Assert.Equal("S[7, L[6], L[6], 1, 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));
    }

    /// <summary>
    /// ONE ACCESS CHECK PER EXECUTION, NOT PER PLAN. The repeated invocation runs the same held call twice through
    /// <c>Invoke()</c>: at <c>A(1)</c>, attached, it is admitted and returns 6; under <c>Q</c> its second execution selects
    /// <c>Mk</c> again and is refused, inside the <c>Invoke</c> frame, which <c>Q</c>'s frame encloses. Had the first execution's selection been kept for the
    /// plan, the run would return <c>S[7, L[6], L[6], 6, 6]</c>, as it does when both executions are attached.
    /// </summary>
    [Fact]
    public async Task RepeatedInvocation_ChecksTheMemberAtEachExecution()
    {
        var source = Repeated(W);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(HeldCall, error.Span);
            AssertMkPayload(error);
            Assert.Equal([.. LeanFrames[..4], DetachedReaderFrame, "while evaluating dotCall .Invoke of Cap(...)", LeanFrames[4]], Frames(error.Source!));
        }

        var attached = AttachedLast(source);
        foreach (var run in new[] { KatLangEngine.Run(attached), await KatLangEngine.RunAsync(attached) })
            Assert.Equal("S[7, L[6], L[6], 6, 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));
    }

    /// <summary>
    /// ARGUMENT LAZINESS IS KEPT: the refusal ends the execution before the member runs or its argument is demanded. With the
    /// held call's argument counting through <c>tick()</c> (<c>Box.Mk(tick() + 5)</c>), the argument count <c>A(1)</c> reads
    /// demands nothing, and W's refused execution under <c>Q</c> runs no tick either: the run fails with the counter at zero.
    /// In the attached control (the last row <c>B(1)[0]</c>) the one execution demands the argument once — the first tick is 1,
    /// so the member returns 7 — and the memoized VALUE serves every later read. Executing over a member kept from the classification would
    /// demand the argument under <c>Q</c> and return a value.
    /// </summary>
    [Fact]
    public void RefusedExecution_DemandsNoArgument_AndRunsNoMember()
    {
        var ticking = W.Replace("Hold(Box.Mk(5))", "Hold(Box.Mk(tick() + 5))", StringComparison.Ordinal);
        Assert.NotEqual(W, ticking);
        static (EvalResult<Evaluator.CountedResult> Result, long Ticks) Run(string source)
        {
            var (result, budget) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
            return (result, budget.TickCount);
        }

        var refused = Run(ticking);
        Assert.True(refused.Result.IsError);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(refused.Result.Error.UnwrapContext());
        Assert.Equal(("Box", "Mk"), (refusal.ObjectDesc, refusal.PropertyName));
        Assert.Equal(0, refused.Ticks);

        var attached = Run(AttachedLast(ticking));
        Assert.True(attached.Result.IsOk);
        Assert.Equal("S[7, L[7], L[7], 1, 7]", SemanticExplorerHarness.Neutral(attached.Result.Value.Value));
        Assert.Equal(1, attached.Ticks);
    }

    /// <summary>
    /// THE ORDER OF THE READS, through the opened path of the repeated invocation (W's <c>Box</c> provided by
    /// <c>open Lib.Sub</c>, whose step <c>Sub</c> requires <c>F</c>'s <c>y</c>): the route's classification reads <c>Box</c>
    /// once (admitted), the first execution reads it again (admitted, at <c>A(1)</c>), and the second execution reads it a
    /// third time and is refused at <c>Sub</c> before anything else runs — on the optimized, generic and asynchronous routes
    /// that record the reads.
    /// </summary>
    [Fact]
    public async Task RepeatedInvocation_ReadsTheHeadAgainAtEachExecution_InOrder()
    {
        var source = Repeated(W).Replace("  Box = { public Mk(k) = if(true, k + 1, y + 0) }\n",
            "  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = k + 1 }\n      y\n    }\n    0\n  }\n",
            StringComparison.Ordinal);
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var route in new[] { "optimized", "generic", "async" })
        {
            var observer = new OpenSelectionObservations();
            var observations = new EvaluationObservations { OpenSelections = observer };
            var result = route == "async"
                ? await RunSuspending(program, observations)
                : Evaluator.RunCountedObserved(program, enableOptimizations: route == "optimized", observations: observations).Result;
            Assert.True(result.IsError);
            Assert.Equal(new[] { "Lib", "Sub" }, new[] { ((EvalError.LocalOnlyProperty)result.Error.UnwrapContext()).ObjectDesc,
                ((EvalError.LocalOnlyProperty)result.Error.UnwrapContext()).PropertyName });
            var reads = observer.Consumptions;
            Assert.Equal(
                [(OpenSelectionSite.PlainRouteHead, false), (OpenSelectionSite.PlainRouteRepeat, false), (OpenSelectionSite.PlainRouteRepeat, true)],
                reads.Select(c => (c.Site, c.TargetStepRefused)));
            Assert.All(reads, c => Assert.Equal(("A", "Box", reads[0].Receiver), (c.Record, c.Name, c.Receiver)));
        }
    }

    private static void AssertMkRefusal(RunResult run)
    {
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(HeldCall, error.Span);
        AssertMkPayload(error);
        Assert.Equal(ExpectedFrames, Frames(error.Source!));
        Assert.Equal(MkRefusalMessage, error.Message);
    }

    private static void AssertMkPayload(KatLangError error)
    {
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
        Assert.Equal(("Box", "Mk", PropertyExposure.LocalOnlyCapturedAncestorParameters),
            (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
        Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
    }

    private static List<string> Frames(EvalError error)
    {
        var frames = new List<string>();
        for (var current = error; current is EvalError.WithContext frame; current = frame.Inner)
            frames.Add(frame.Context);
        return frames;
    }
}
