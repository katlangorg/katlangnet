using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE HELD MEMBER CALL THROUGH THE PUBLIC ENTRY POINTS (owner decision 2026-12-05, Option A). Selecting a dotted member
/// records that selection; every actual execution of the held member call then resolves its argumentless member path
/// again, in the plan's captured caller context and under the access state of that execution, before its arguments are
/// prepared or the member is dispatched. The public entry points run without an observer. The host-parent differential
/// checks the same programs (HP-25o…t) against Lean. Until 2026-12-12 the exported <c>Q</c>'s late execution of the held
/// call ran in a detached evaluation of <c>F(1)</c>, and its selection of the local-only <c>Mk</c> was refused. An
/// exported calculation now inherits nothing from its reader and runs inside <c>F(1)</c>'s activation (owner decision
/// 2026-12-12, option B), so every execution's selection is admitted and every variant returns the values of its
/// attached control. The programs are the tracked replay's witness W
/// (<c>docs/design/experiments/receiver-head/witness.kat</c>) and its one-edit variants.
/// </summary>
public class HeldMemberCallExecutionTests
{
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
    /// <c>Mk</c>; <c>B(2)</c>'s exported <c>Q</c> then demands <c>P[0]</c>, whose VALUE executes the held call inside
    /// <c>F(1)</c>'s activation. That execution's own selection of <c>Mk</c> is admitted, and the run returns the values of
    /// its attached control (<see cref="WC2_AttachedExecution_ReturnsTheFiveValues"/>) on the synchronous, the
    /// asynchronous and the genuinely suspending entry alike.
    /// </summary>
    [Fact]
    public async Task Witness_TheExecutionsSelectionIsAdmitted_AndReturnsTheAttachedValues()
    {
        foreach (var run in new[] { KatLangEngine.Run(W), await KatLangEngine.RunAsync(W) })
            Assert.Equal("S[7, L[6], L[6], 1, 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));

        var suspended = await RunSuspending(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(W).Root));
        Assert.Equal("ok raw=S[7, L[6], L[6], 1, 6] n=5", AsyncEvaluationHarness.NeutralOf(suspended));
    }

    [Theory]
    [InlineData("W", "select, execute")]
    [InlineData("WC1", "select, execute")]
    [InlineData("WC2", "select, execute")]
    [InlineData("repeated", "select, execute, execute, execute")]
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
            Assert.True(result.IsOk);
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
    /// WC1 (<c>A(0)</c> for <c>A(1)</c>): nothing selects <c>Mk</c> before <c>Q</c>, so the FIRST selection is the route's
    /// classification by the VALUE under <c>Q</c>, inside <c>F(1)</c>'s activation: admitted, and the run returns its values.
    /// </summary>
    [Fact]
    public async Task WC1_TheFirstSelectionUnderTheExportedReader_IsAdmitted()
    {
        foreach (var run in new[] { KatLangEngine.Run(WC1), await KatLangEngine.RunAsync(WC1) })
            Assert.Equal("S[7, L[6], L[6], L[6], 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));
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
    /// ONE ACCESS CHECK PER EXECUTION, NOT PER PLAN. The repeated invocation runs the same held call three times through
    /// <c>Invoke()</c>, as its attached control does (HP-25s): at <c>A(1)</c>, under <c>Q</c>, and once more after <c>Q</c>
    /// has published. Each runs inside <c>F(1)</c>'s activation, selects <c>Mk</c> and is admitted
    /// (<see cref="DirectMemberReads_FollowTheHeldCallsRoute"/> counts the selections), and the run returns
    /// <c>S[7, L[6], L[6], 6, 6]</c>, as it does when every execution is attached. (Until 2026-12-12 the execution under
    /// <c>Q</c> was refused, and the run ended there.)
    /// </summary>
    [Fact]
    public async Task RepeatedInvocation_AdmitsTheMemberAtEachExecution()
    {
        var source = Repeated(W);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            Assert.Equal("S[7, L[6], L[6], 6, 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));

        var attached = AttachedLast(source);
        foreach (var run in new[] { KatLangEngine.Run(attached), await KatLangEngine.RunAsync(attached) })
            Assert.Equal("S[7, L[6], L[6], 6, 6]", SemanticExplorerHarness.Neutral(Assert.IsType<RunResult.Success>(run).Value));
    }

    /// <summary>
    /// ARGUMENT LAZINESS IS KEPT. With the held call's argument counting through <c>tick()</c> (<c>Box.Mk(tick() + 5)</c>),
    /// the argument count <c>A(1)</c> reads demands nothing; the one execution, under <c>Q</c>, demands the argument once —
    /// the first tick is 1, so the member returns 7 — and the memoized VALUE serves every later read: the values and the
    /// single tick of the attached control (the last row <c>B(1)[0]</c>). (Until 2026-12-12 the execution under <c>Q</c> was
    /// refused before its argument was demanded, with the counter at zero.)
    /// </summary>
    [Fact]
    public void HeldExecution_DemandsItsArgumentOnce_AndServesEveryLaterRead()
    {
        var ticking = W.Replace("Hold(Box.Mk(5))", "Hold(Box.Mk(tick() + 5))", StringComparison.Ordinal);
        Assert.NotEqual(W, ticking);
        static (EvalResult<Evaluator.CountedResult> Result, long Ticks) Run(string source)
        {
            var (result, budget) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
            return (result, budget.TickCount);
        }

        var served = Run(ticking);
        Assert.True(served.Result.IsOk);
        Assert.Equal("S[7, L[7], L[7], 1, 7]", SemanticExplorerHarness.Neutral(served.Result.Value.Value));
        Assert.Equal(1, served.Ticks);

        var attached = Run(AttachedLast(ticking));
        Assert.True(attached.Result.IsOk);
        Assert.Equal("S[7, L[7], L[7], 1, 7]", SemanticExplorerHarness.Neutral(attached.Result.Value.Value));
        Assert.Equal(1, attached.Ticks);
    }

    /// <summary>
    /// THE ORDER OF THE SELECTIONS, through the opened path of the repeated invocation (W's <c>Box</c> provided by
    /// <c>open Lib.Sub</c>, whose step <c>Sub</c> requires <c>F</c>'s <c>y</c>): the route's classification selects the
    /// member path once, and each of the three executions selects it again (at <c>A(1)</c>, under <c>Q</c>, and after
    /// <c>Q</c> has published); all four selections are admitted inside <c>F(1)</c>'s activation — on the optimized, generic
    /// and asynchronous routes. (Until 2026-12-12 the selection under <c>Q</c> was refused at <c>Sub</c>, and the run ended
    /// there. Until 2026-12-13 this test read the same order from the record of consumed <c>open</c> selections, removed with
    /// the bookkeeping of detached evaluation.)
    /// </summary>
    [Fact]
    public async Task RepeatedInvocation_SelectsTheMemberAgainAtEachExecution_InOrder()
    {
        var source = Repeated(W).Replace("  Box = { public Mk(k) = if(true, k + 1, y + 0) }\n",
            "  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = k + 1 }\n      y\n    }\n    0\n  }\n",
            StringComparison.Ordinal);
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var route in new[] { "optimized", "generic", "async" })
        {
            var selections = new List<(Evaluator.InvocationPlan Plan, bool Execution, EvalError? Error)>();
            var observations = new EvaluationObservations
            {
                PlannedMemberSelected = (plan, execution, error) =>
                {
                    if (plan.Source is Expr.DotCall { Name: "Mk" })
                        selections.Add((plan, execution, error));
                },
            };
            var result = route == "async"
                ? await RunSuspending(program, observations)
                : Evaluator.RunCountedObserved(program, enableOptimizations: route == "optimized", observations: observations).Result;
            Assert.Equal("ok raw=S[7, L[6], L[6], 6, 6] n=5", AsyncEvaluationHarness.NeutralOf(result));
            Assert.Equal([false, true, true, true], selections.Select(selection => selection.Execution));
            Assert.All(selections, selection => Assert.Same(selections[0].Plan, selection.Plan));
            Assert.All(selections, selection => Assert.Null(selection.Error));
        }
    }
}
