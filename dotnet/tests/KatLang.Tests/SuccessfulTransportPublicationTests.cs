using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Only a SUCCESSFULLY obtained transport is published into a plan's callee slot
/// (<see cref="Evaluator.InvocationPlan.CalleeCell"/>, CR-13; Lean <c>NeedPlan.calleeCell</c>) or a link's
/// receiver slot (<see cref="Evaluator.LinkSuspension.Receiver"/>, CR-15; Lean <c>NeedLink.receiverCell</c>):
/// owner decision of 2026-12-06 (Option A). A REFUSED transport — a parameter callee or receiver that is
/// UNAVAILABLE where it is supplied (EXPORTED-DETACHED, <see cref="NeedCell.Refusal"/>) — goes back to the
/// operation that obtained it and is never installed, so a later establishment on the same plan or link
/// supplies again and transports the parameter's ORIGINAL cell once it is available. The first published
/// cell keeps its identity under contention, and a racing refusal neither occupies the slot nor displaces
/// a published cell. Lean records the callee and the receiver only after <c>supplyCallee</c> and
/// <c>supplyReceiver</c> succeed (<c>KatLangArityLaws/TransportRefusal.lean</c>).
///
/// <para><b>What ordinary source shows, and what only the seam shows.</b> The MODA fixtures — T1, a plan
/// whose callee is a parameter (<c>y(5)</c>); T2, a planned <c>y.Algorithm(5)</c>, whose callee link has a
/// parameter receiver; T3, a supplied link <c>y.Algorithm</c> — reach the INITIAL refusal from ordinary
/// source: the exported property <c>Q</c> is served detached (ledger R-1 (ii)) while its demand reaches the
/// parameter transport, which refuses, and the run ends with that <c>UnknownName(y)</c>, so no later read
/// of the slot happens in the same run. <see cref="PublicOutcomes_AndDiagnostics_AreThePreChangeOnes"/>
/// holds every public outcome and diagnostic to the values recorded before the change. The LATER
/// RECOVERY is reachable only through the internal META seam (<see cref="InvocationPlanTestSeam"/>):
/// <c>Spy</c> captures the transported cell without demanding it, and <c>Bridge</c> demands the failing
/// row and continues past the failure inside the still-live run, outside every served evaluation, where
/// it retries the establishment on the same plan or link. The bridge demands synchronously, which an
/// async run permits only where no runtime CALLABLE projection is reached (META-S3-0b): the T1 bridges run
/// on both engines, the T2 and T3 bridges on the synchronous engine, and the async engine's T2 and T3 runs
/// end with their refusal and are inspected, and retried, after the run.</para>
///
/// <para><b>Contention.</b> The run's served set is run-wide (<see cref="EvaluationBudget.ServingDetached"/>),
/// and every served read the fixtures make after a success reuses a completed memo, so ordinary evaluation
/// offers no deterministic interleaving of a refusing and a succeeding establishment of one slot. The
/// contention tests therefore drive the two publication operations
/// (<see cref="Evaluator.InvocationPlan.PublishCalleeCell"/>, <see cref="Evaluator.LinkSuspension.PublishReceiver"/>)
/// — the step every establishment ends in — directly: with REAL refusals from the slots' own suppliers in a
/// context that refuses <c>y</c> whoever asks (T1-U), interleaved with a published success, and with
/// synthetic successful and refused candidates, sequentially and from racing threads.</para>
/// </summary>
public class SuccessfulTransportPublicationTests
{
    private const string Detached = "parameter 'y' is an input of the enclosing call to F, not of an exported (self-contained) property";

    private static readonly TimeSpan WaitLimit = TimeSpan.FromSeconds(60);

    // ── The MODA fixtures (public text: `Spy(x) = 0` is an ordinary function) ──────────────────────────

    /// <summary>T1: the plan <c>y(5)</c> (route <c>call</c>); its callee is the parameter <c>y</c>.</summary>
    private const string T1 = """
        Cap(meta r) = r
        Spy(x) = 0
        Hold(v) = {
          G(x) = if(x == 0, [Cap(v).Algorithm], 7)
          if(Spy(v) == 0, Cap(G(0)), 0)
        }
        F(y) = {
          P = A(0)
          Q = P[0] + 0
          Sel(k) = if(k == 0, Hold(y(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        B(7), A(7), B(1), B(2)
        """;

    /// <summary>T1C: T1 through <c>.Algorithm(5)</c>, a fresh call of the callee's CALLABLE (<c>y</c> is <c>K</c>).</summary>
    private const string T1Call = """
        Cap(meta r) = r
        Spy(x) = 0
        K(x) = x + 1
        Hold(v) = {
          G(x) = if(x == 0, [Cap(v).Algorithm(5)], 7)
          if(Spy(v) == 0, Cap(G(0)), 0)
        }
        F(y) = {
          P = A(0)
          Q = P[0] + 0
          Sel(k) = if(k == 0, Hold(y(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(K).Algorithm
        A = B(0).Algorithm
        B(7), A(7), B(1), B(2)
        """;

    /// <summary>
    /// T2: the planned <c>y.Algorithm(5)</c>. <c>A(1)</c> establishes its route while attached; the receiver
    /// transport of its callee link is first needed while <c>Q</c> is served.
    /// </summary>
    private const string T2 = """
        Cap(meta r) = r
        Spy(x) = 0
        K(x) = x + 1
        Hold(v) = {
          G(x) = if(x == 0, [v + 0], if(x == 1, Cap(v).Arguments.count, 7))
          if(Spy(v) == 0, Cap(G(0)), 0)
        }
        F(y) = {
          P = A(0)
          Q = P[0] + 0
          Sel(k) = if(k == 0, Hold(y.Algorithm(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(Cap(K(1))).Algorithm
        A = B(0).Algorithm
        B(7), A(7), B(1), A(1), B(2)
        """;

    /// <summary>T3: the supplied link <c>y.Algorithm</c>, whose CALLABLE is first projected while <c>Q</c> is served.</summary>
    private const string T3 = """
        Cap(meta r) = r
        Spy(x) = 0
        K(x) = x + 1
        Hold(v) = {
          G(x) = if(x == 0, [v(5)], 7)
          if(Spy(v) == 0, Cap(G(0)), 0)
        }
        F(y) = {
          P = A(0)
          Q = P[0] + 0
          Sel(k) = if(k == 0, Hold(y.Algorithm), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(Cap(K(1))).Algorithm
        A = B(0).Algorithm
        B(7), A(7), B(1), B(2)
        """;

    /// <summary>
    /// T1-U / T1-UC: the plan <c>y(5)</c> is made inside <c>P</c>. Forced exported (T1-U), <c>P</c> runs
    /// detached and <c>y</c> is unavailable in the plan's own context whoever asks; as classified
    /// (T1-UC, local-only), the same transport succeeds.
    /// </summary>
    private const string T1Static = """
        Cap(meta r) = r
        Spy(x) = 0
        W(v) = if(Spy(v) == 0, Cap(v).Algorithm + 0, 0)
        F(y) = {
          P = W(y(5))
          P
        }
        F(1)
        """;

    private static string Source(string id) => id switch
    {
        "T1-F" => T1,
        "T1-S" => Attached(T1),
        "T1-R" => FailThenAttached(T1),
        "T1-AS" => AttachedThenServed(T1),
        "T1C-F" => T1Call,
        "T1C-S" => Attached(T1Call),
        "T1L-F" => LoopSetup(T1Call),
        "T1L-S" => Attached(LoopSetup(T1Call)),
        "T2-F" => T2,
        "T2-S" => Attached(T2),
        "T2-AS" => AttachedThenServed(T2),
        "T3-F" => T3,
        "T3-S" => Attached(T3),
        "T3-AS" => AttachedThenServed(T3),
        "T1-U" or "T1-UC" => T1Static,
        _ => throw new ArgumentOutOfRangeException(nameof(id), id, null),
    };

    // The success control: the same element demanded by the attached root row instead of the served `Q`.
    private static string Attached(string text) => text.Replace(", B(2)", ", B(1)[0]", StringComparison.Ordinal);

    // The failing row, then an attached row (ordinary source stops at the failure).
    private static string FailThenAttached(string text) => text.Replace(", B(2)", ", B(2), B(1)[0]", StringComparison.Ordinal);

    // Success first, then the served demand (which reuses the element the attached row completed).
    private static string AttachedThenServed(string text) => text.Replace(", B(2)", ", B(1)[0], B(2)", StringComparison.Ordinal);

    // T1L: the callee cell is a `repeat` step.
    private static string LoopSetup(string text) => text.Replace("[Cap(v).Algorithm(5)]", "[repeat(v, 1)]", StringComparison.Ordinal);

    // The served row B(2) under Sel and its ifs, then the exported Q whose detached evaluation refuses F(1)'s y (the property
    // frame of a detached-input refusal, 2026-12-08: `Evaluator.FrameDetachedParameterRefusal`).
    private static readonly string[] Rows = ["call(B)", "call(if)", "call(if)", "call(if)", "property(Q)"];

    // ── Public outcomes and diagnostics: unchanged ─────────────────────────────────────────────────────

    /// <summary>
    /// Each fixture's public outcome (<see cref="KatLangEngine.Run"/>, <see cref="KatLangEngine.RunAsync"/>:
    /// code, span and message) and its evaluator outcome with the full context chain on the generic,
    /// optimized and async-twin routes. The expected values are the ones the same fixtures produced on
    /// <c>b0306402</c>, before the change: ordinary source reaches only the initial refusal, which the change
    /// does not alter. Since 2026-12-08 the refusal names its enclosing call <c>F</c> and carries the frame of the
    /// exported property <c>Q</c> whose evaluation detached it (diagnostics only: the code, span and terminal error are
    /// unchanged). (T2-NR, the route-classification case, belongs to the route-publication rule.)
    /// </summary>
    public static TheoryData<string, string, string> PublicCases => new()
    {
        { "T1-F", PublicRefusal("[10:28, 10:29)", Rows), Refusal("[10:28, 10:29)", Rows) },
        { "T1-S", "Success S[7, 7, L[1], 1]", "ok S[7, 7, L[1], 1] n=4" },
        { "T1-R", PublicRefusal("[10:28, 10:29)", Rows), Refusal("[10:28, 10:29)", Rows) },
        { "T1-AS", "Success S[7, 7, L[1], 1, 1]", "ok S[7, 7, L[1], 1, 1] n=5" },
        { "T1C-F", PublicRefusal("[11:28, 11:29)", [.. Rows, "dot(Cap(...).Algorithm)"]), Refusal("[11:28, 11:29)", [.. Rows, "dot(Cap(...).Algorithm)"]) },
        { "T1C-S", "Success S[7, 7, L[6], 6]", "ok S[7, 7, L[6], 6] n=4" },
        { "T1L-F", PublicRefusal("[11:28, 11:29)", [.. Rows, "call(repeat)"]), Refusal("[11:28, 11:29)", [.. Rows, "call(repeat)"]) },
        { "T1L-S", "Success S[7, 7, L[6], 6]", "ok S[7, 7, L[6], 6] n=4" },
        { "T2-F", PublicRefusal("[11:28, 11:29)", [.. Rows, "dot(y.Algorithm)"]), Refusal("[11:28, 11:29)", [.. Rows, "dot(y.Algorithm)"]) },
        { "T2-S", "Success S[7, 7, L[6], 1, 6]", "ok S[7, 7, L[6], 1, 6] n=5" },
        { "T2-AS", "Success S[7, 7, L[6], 1, 6, 6]", "ok S[7, 7, L[6], 1, 6, 6] n=6" },
        { "T3-F", PublicRefusal("[11:28, 11:29)", [.. Rows, "call(v)"]), Refusal("[11:28, 11:29)", [.. Rows, "call(v)"]) },
        { "T3-S", "Success S[7, 7, L[6], 6]", "ok S[7, 7, L[6], 6] n=4" },
        { "T3-AS", "Success S[7, 7, L[6], 6, 6]", "ok S[7, 7, L[6], 6, 6] n=5" },
        { "T1-UC", "Success 1", "ok 1 n=1" },
    };

    [Theory]
    [MemberData(nameof(PublicCases))]
    public async Task PublicOutcomes_AndDiagnostics_AreThePreChangeOnes(string id, string expectedPublic, string expectedChain)
    {
        var source = Source(id);
        Assert.Equal(expectedPublic, Public(KatLangEngine.Run(source)));
        Assert.Equal(expectedPublic, Public(await KatLangEngine.RunAsync(source)));

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        Assert.Equal(expectedChain, Outcome(Evaluator.RunCountedObserved(program, enableOptimizations: false).Result));
        Assert.Equal(expectedChain, Outcome(Evaluator.RunCountedObserved(program).Result));
        Assert.Equal(expectedChain, Outcome((await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
            program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()))).Result));
    }

    /// <summary>T1-U is not a source program (its exposure is forced): its evaluator outcome on every route.</summary>
    [Fact]
    public async Task PersistentRefusal_EvaluatorOutcome_IsThePreChangeOne()
    {
        var program = new Expr.AlgorithmExpr(Export(SourceProvenance.ParseValid(T1Static).Root, ["F", "P"], 0));
        var expected = Refusal("[5:9, 5:10)", ["call(F)", "property(P)", "call(W)", "call(if)", "dot(Cap(...).Algorithm)"]);
        Assert.Equal(expected, Outcome(Evaluator.RunCountedObserved(program, enableOptimizations: false).Result));
        Assert.Equal(expected, Outcome(Evaluator.RunCountedObserved(program).Result));
        Assert.Equal(expected, Outcome((await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
            program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()))).Result));
    }

    // ── Refusal, then recovery on the same plan or link (internal seam) ────────────────────────────────

    public static TheoryData<string, string, bool> RefusedCallees => new()
    {
        { "T1-F", Refusal("[9:28, 9:29)", Rows), false },
        { "T1-F", Refusal("[9:28, 9:29)", Rows), true },
        { "T1C-F", Refusal("[10:28, 10:29)", [.. Rows, "dot(Cap(...).Algorithm)"]), false },
        { "T1C-F", Refusal("[10:28, 10:29)", [.. Rows, "dot(Cap(...).Algorithm)"]), true },
        { "T1L-F", Refusal("[10:28, 10:29)", [.. Rows, "call(repeat)"]), false },
        { "T1L-F", Refusal("[10:28, 10:29)", [.. Rows, "call(repeat)"]), true },
    };

    /// <summary>
    /// T1: the served demand's callee lookup refuses and the refusal is not installed; a later lookup on the
    /// SAME plan, attached, supplies again and publishes the parameter's ORIGINAL cell, which every later
    /// lookup returns.
    /// </summary>
    [Theory]
    [MemberData(nameof(RefusedCallees))]
    public async Task RefusedCalleeLookup_IsNotInstalled_AndARetryOnTheSamePlanRecoversTheOriginalParameterCell(
        string id, string initial, bool asyncEngine)
    {
        var outcome = await RunSeam(Source(id), asyncEngine, (captured, first) =>
        {
            // The initial refusal, exactly as ordinary source reaches it.
            Assert.Equal(initial, Outcome(first));
            var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
            AssertLiveAndAttached(plan);
            Assert.False(plan.NeedsRoute);
            Assert.False(plan.HasCalleeCell);

            var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", plan.Caller));
            Assert.Null(original.Refusal);
            var retry = Evaluator.PlanCalleeCell(plan);
            Assert.True(retry.IsOk, retry.IsError ? Chain(retry.Error) : null);
            Assert.Same(original, retry.Value);
            Assert.True(plan.HasCalleeCell);
            Assert.Same(original, plan.CalleeCell);
            Assert.Same(original, Evaluator.PlanCalleeCell(plan).Value);

            if (id == "T1-F")
                Assert.Equal("ok 1 n=1", Outcome(original.Demand()));
            else
                Assert.NotNull(original.ProjectCallable().Value);
        });
        Assert.Equal("ok S[7, 7, 1, 0] n=4", outcome);
    }

    /// <summary>
    /// T2: the plan's callee — the link <c>y.Algorithm</c> — is a successful transport and stays published;
    /// its RECEIVER's refusal is not installed. A later establishment on the ORIGINAL link publishes the
    /// parameter's original cell, the link's CALLABLE (never projected before) resolves through it, and a
    /// fresh invocation of the same plan returns <c>K(5)</c>. The plan owner's VALUE keeps the refusal its
    /// demand completed with: the channels' memos are independent. (Synchronous engine: the bridge demands
    /// synchronously, which an async run refuses for a runtime projection; the async engine's refusal is
    /// <see cref="AsyncEngine_RefusedReceiver_IsNotInstalled_TheOriginalLinkLaterEstablishesTheOriginalCell"/>.)
    /// </summary>
    [Fact]
    public async Task RefusedReceiver_IsNotInstalled_AndTheOriginalLinkRecoversTheOriginalParameterCell()
    {
        var outcome = await RunSeam(T2, asyncEngine: false, (captured, first) =>
        {
            Assert.Equal(Refusal("[10:28, 10:29)", [.. Rows, "dot(y.Algorithm)"]), Outcome(first));
            var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
            AssertLiveAndAttached(plan);
            Assert.Equal(Evaluator.PlanRouteKind.AlgorithmIntrinsic, plan.RouteState?.Kind);
            Assert.True(plan.HasCalleeCell);
            var link = plan.CalleeCell;
            var suspension = Assert.IsType<Evaluator.LinkSuspension>(link.Suspension);
            Assert.True(suspension.InvocationReceiver);
            Assert.False(suspension.HasReceiver);

            // A(1) already counted the argument view. The failed receiver and the fresh
            // invocation share the argument cell prepared by that earlier observation.
            Assert.Equal(1, plan.SupplyFormations);
            var argument = Assert.Single(plan.PreparedCells!);
            var edge = Assert.IsType<Expr.DotCall>(link.Source);
            var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
            Assert.Same(original, suspension.Receiver(edge));
            Assert.True(suspension.HasReceiver);
            Assert.Same(original, suspension.Receiver(edge));

            var callable = link.ProjectCallable();
            Assert.True(callable.IsOk, callable.IsError ? Chain(callable.Error) : null);
            Assert.NotNull(callable.Value);
            Assert.Equal("ok 6 n=1", Outcome(Evaluator.InvokePlan(plan)));
            Assert.Equal(1, plan.SupplyFormations);
            Assert.Same(argument, Assert.Single(plan.PreparedCells!));
            Assert.Same(link, plan.CalleeCell);
            Assert.Same(original, suspension.Receiver(edge));

            Assert.Equal(Refusal("[10:28, 10:29)", ["dot(y.Algorithm)"]), Outcome(captured.Demand()));
        });
        Assert.Equal("ok S[7, 7, 1, 1, 0] n=5", outcome);
    }

    // At the invocation boundary, a second parameter lookup could see a different activation.
    // Count reads of a synthetic tier that returns a refused cell to isolate that boundary.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task PlannedInvocation_ReturnsTheReceiverTransportRefusalWithoutRereadingTheParameter(bool asyncEngine)
    {
        var binding = Refused();
        var inputs = new FrameReadCountingList<(string, NeedCell)>([("y", binding)]);
        var caller = Evaluator.EvalCtx.Empty.WithNeedEnv(inputs);
        var plan = new Evaluator.InvocationPlan(caller, []);
        var edge = new Expr.DotCall(new Expr.Param("y"), "Algorithm", OutputBundle.Empty);
        _ = new NeedCell(edge, plan, caller.Budget, runtimeProjection: false, default);
        plan.PublishRouteState(Evaluator.PlanRoute.AlgorithmIntrinsic);

        var result = asyncEngine ? await Evaluator.InvokePlanAsync(plan) : Evaluator.InvokePlan(plan);

        Assert.True(result.IsError);
        Assert.IsType<EvalError.UnknownName>(Assert.IsType<EvalError.WithContext>(result.Error).Inner);
        Assert.Equal(1, inputs.Reads);
        Assert.False(Assert.IsType<Evaluator.LinkSuspension>(plan.CalleeCell.Suspension).HasReceiver);
    }

    /// <summary>
    /// T3: the supplied link's route fact — whether <c>y.Algorithm</c> is the intrinsic — refuses BEFORE its
    /// receiver is established, so nothing reaches the receiver slot; the link's CALLABLE memo keeps that
    /// refusal. A later establishment on the same link publishes the parameter's original cell and leaves
    /// the CALLABLE memo as it was. (Synchronous engine, as for T2.)
    /// </summary>
    [Fact]
    public async Task SuppliedLink_RouteFactRefusesBeforeTheReceiver_ALaterEstablishmentPublishesTheOriginalCell()
    {
        var outcome = await RunSeam(T3, asyncEngine: false, (captured, first) =>
        {
            Assert.Equal(Refusal("[10:28, 10:29)", [.. Rows, "call(v)"]), Outcome(first));
            var suspension = Assert.IsType<Evaluator.LinkSuspension>(captured.Suspension);
            AssertLiveAndAttached(suspension);
            Assert.False(suspension.InvocationReceiver);
            Assert.False(suspension.HasReceiver);
            var memo = captured.ProjectCallable();
            Assert.True(memo.IsError);
            Assert.Equal(Refusal("[10:28, 10:29)", []), "err " + Chain(memo.Error));

            var edge = Assert.IsType<Expr.DotCall>(captured.Source);
            var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
            Assert.Same(original, suspension.Receiver(edge));
            Assert.True(suspension.HasReceiver);
            Assert.Same(original, suspension.Receiver(edge));
            Assert.Same(memo.Error, captured.ProjectCallable().Error);
        });
        Assert.Equal("ok S[7, 7, 1, 0] n=4", outcome);
    }

    /// <summary>
    /// The async engine's T2 and T3 refusals install nothing either. The run ends with the refusal (no
    /// bridge: an async run demands a runtime projection only asynchronously); afterwards the receiver slot
    /// of the original link is still empty, and a later establishment on that link publishes the parameter's
    /// original cell — supplying a parameter evaluates nothing, so it needs no live run.
    /// </summary>
    [Theory]
    [InlineData("T2-F")]
    [InlineData("T3-F")]
    public async Task AsyncEngine_RefusedReceiver_IsNotInstalled_TheOriginalLinkLaterEstablishesTheOriginalCell(string id)
    {
        var (outcome, captured) = await RunSeamToEnd(Source(id));
        Assert.Equal(Refusal("[10:28, 10:29)", [.. Rows, id == "T2-F" ? "dot(y.Algorithm)" : "call(v)"]), outcome);
        var link = id == "T2-F" ? Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension).CalleeCell : captured;
        var suspension = Assert.IsType<Evaluator.LinkSuspension>(link.Suspension);
        Assert.Equal(id == "T2-F", suspension.InvocationReceiver);
        Assert.False(suspension.HasReceiver);

        var edge = Assert.IsType<Expr.DotCall>(link.Source);
        var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
        Assert.Same(original, suspension.Receiver(edge));
        Assert.True(suspension.HasReceiver);
        Assert.Same(original, suspension.Receiver(edge));
    }

    /// <summary>The async engine's T2 and T3 success controls publish the original parameter cell and keep it.</summary>
    [Theory]
    [InlineData("T2-S", "ok S[7, 7, 1, 1, 6] n=5")]
    [InlineData("T3-S", "ok S[7, 7, 1, 6] n=4")]
    public async Task AsyncEngine_SuccessControls_PublishTheOriginalReceiver(string id, string expected)
    {
        var (outcome, captured) = await RunSeamToEnd(Source(id));
        Assert.Equal(expected, outcome);
        var link = id == "T2-S" ? Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension).CalleeCell : captured;
        var suspension = Assert.IsType<Evaluator.LinkSuspension>(link.Suspension);
        Assert.True(suspension.HasReceiver);
        var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
        Assert.Same(original, suspension.Receiver(Assert.IsType<Expr.DotCall>(link.Source)));
    }

    /// <summary>
    /// T1-U: <c>y</c> is unavailable in the plan's own (detached) context whoever asks. Every lookup refuses
    /// AFRESH — a retained refusal would be one object — and the slot stays empty.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task PersistentRefusal_IsNeverInstalled_EveryAttemptRefusesAfresh(bool asyncEngine)
    {
        var outcome = await RunSeam(T1Static, asyncEngine, (captured, first) =>
        {
            Assert.Equal(Refusal("[4:9, 4:10)", ["call(F)", "property(P)", "call(W)", "call(if)", "dot(Cap(...).Algorithm)"]), Outcome(first));
            var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
            AssertLiveAndAttached(plan);
            Assert.False(plan.HasCalleeCell);

            var attempts = Enumerable.Range(0, 3).Select(_ => Evaluator.PlanCalleeCell(plan)).ToArray();
            Assert.All(attempts, attempt => Assert.Equal(Refusal("[4:9, 4:10)", []), Outcome(attempt)));
            Assert.Equal(3, attempts.Select(attempt => attempt.Error).Distinct(ReferenceEqualityComparer.Instance).Count());
            var direct = plan.CalleeCell;
            Assert.NotNull(direct.Refusal);
            Assert.NotSame(direct, plan.CalleeCell);
            Assert.False(plan.HasCalleeCell);
        }, forced: ["F", "P"]);
        Assert.Equal("ok 0 n=1", outcome);
    }

    /// <summary>
    /// THE RACING INTERLEAVING on real slots, deterministically. T1-U's context refuses <c>y</c> whoever asks,
    /// so the slots' own suppliers produce real refusals there: a refusing establishment computes its
    /// candidate, another establishment publishes a success, and then the refusing one reaches its
    /// publication step. The refusal goes back to its own caller; the published success stays, and every
    /// later establishment in the same refusing context returns it without supplying again (Lean
    /// <c>calleeCell_recorded</c>, <c>receiverCell_recorded</c>). The callee slot is the captured plan's; the
    /// receiver slot is a link over the plan's written <c>y</c> in the same context.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task RacingRefusal_NeitherOccupiesNorDisplacesThePublishedSuccess_InARefusingContext(bool asyncEngine)
    {
        var outcome = await RunSeam(T1Static, asyncEngine, (captured, _) =>
        {
            var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
            var refusal = Evaluator.CalleeCellOf(plan);
            Assert.Equal(Refusal("[4:9, 4:10)", []), "err " + Chain(Assert.IsAssignableFrom<EvalError>(refusal.Refusal)));
            var success = Success(1);
            Assert.Same(success, plan.PublishCalleeCell(success));
            Assert.Same(refusal, plan.PublishCalleeCell(refusal));
            Assert.Same(success, plan.CalleeCell);
            Assert.Same(success, Evaluator.PlanCalleeCell(plan).Value);
            Assert.True(plan.HasCalleeCell);

            var link = new Evaluator.LinkSuspension(plan.Caller, plan.Values);
            var edge = new Expr.DotCall(plan.CalleeExpression, "Algorithm");
            var refusedReceiver = link.Receiver(edge);
            Assert.NotNull(refusedReceiver.Refusal);
            Assert.False(link.HasReceiver);
            Assert.NotSame(refusedReceiver, link.Receiver(edge));
            var receiver = Success(2);
            Assert.Same(receiver, link.PublishReceiver(receiver));
            Assert.Same(refusedReceiver, link.PublishReceiver(refusedReceiver));
            Assert.Same(receiver, link.Receiver(edge));
            Assert.Same(receiver, link.Receiver(edge));
        }, forced: ["F", "P"]);
        Assert.Equal("ok 0 n=1", outcome);
    }

    // ── Success controls: the first published cell is kept ─────────────────────────────────────────────

    public static TheoryData<string, string, bool> SuccessControls => new()
    {
        { "T1-S", "ok 1 n=1", false },
        { "T1-S", "ok 1 n=1", true },
        // Success first, then the served row (which reuses the element the attached row completed).
        { "T1-AS", "ok 1 n=1", false },
        { "T1-AS", "ok 1 n=1", true },
        { "T1C-S", "ok 6 n=1", false },
        { "T1L-S", "ok 6 n=1", true },
        { "T1-UC", "ok 1 n=1", false },
        { "T1-UC", "ok 1 n=1", true },
        // T2 and T3 bridge on the synchronous engine only (see AsyncEngine_SuccessControls_PublishTheOriginalReceiver).
        { "T2-S", "ok 6 n=1", false },
        { "T3-S", "ok 6 n=1", false },
    };

    [Theory]
    [MemberData(nameof(SuccessControls))]
    public async Task SuccessControls_PublishTheOriginalParameterCell_AndKeepIt(string id, string value, bool asyncEngine)
    {
        var outcome = await RunSeam(Source(id), asyncEngine, (captured, first) =>
        {
            Assert.Equal(value, Outcome(first));
            switch (id[..2])
            {
                case "T1":
                {
                    var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
                    AssertLiveAndAttached(plan);
                    Assert.True(plan.HasCalleeCell);
                    var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", plan.Caller));
                    Assert.Same(original, plan.CalleeCell);
                    Assert.Same(original, Evaluator.PlanCalleeCell(plan).Value);
                    break;
                }
                case "T2":
                {
                    var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
                    AssertLiveAndAttached(plan);
                    var link = plan.CalleeCell;
                    var suspension = Assert.IsType<Evaluator.LinkSuspension>(link.Suspension);
                    Assert.True(suspension.HasReceiver);
                    var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
                    Assert.Same(original, suspension.Receiver(Assert.IsType<Expr.DotCall>(link.Source)));
                    Assert.NotNull(link.ProjectCallable().Value);
                    Assert.Equal("ok 6 n=1", Outcome(Evaluator.InvokePlan(plan)));
                    Assert.Same(link, plan.CalleeCell);
                    Assert.Equal("ok 6 n=1", Outcome(captured.Demand()));
                    break;
                }
                default:
                {
                    var suspension = Assert.IsType<Evaluator.LinkSuspension>(captured.Suspension);
                    AssertLiveAndAttached(suspension);
                    Assert.True(suspension.HasReceiver);
                    var original = Assert.IsType<NeedCell>(Evaluator.ParameterNeedCell("y", suspension.Caller));
                    Assert.Same(original, suspension.Receiver(Assert.IsType<Expr.DotCall>(captured.Source)));
                    Assert.NotNull(captured.ProjectCallable().Value);
                    break;
                }
            }
        }, forced: null);
        Assert.Equal(id switch
        {
            "T1-AS" => "ok S[7, 7, 1, 1, 0] n=5",
            "T2-S" => "ok S[7, 7, 1, 1, 0] n=5",
            "T1-UC" => "ok 0 n=1",
            _ => "ok S[7, 7, 1, 0] n=4",
        }, outcome);
    }

    // ── The slots' publication: successes only, first writer wins ──────────────────────────────────────

    public enum SlotKind
    {
        /// <summary>A plan's callee slot (<see cref="Evaluator.InvocationPlan.PublishCalleeCell"/>).</summary>
        Callee,

        /// <summary>A link's receiver slot (<see cref="Evaluator.LinkSuspension.PublishReceiver"/>).</summary>
        Receiver,
    }

    [Theory]
    [InlineData(SlotKind.Callee)]
    [InlineData(SlotKind.Receiver)]
    public void Slot_PublishesOnlyASuccess_TheFirstWins_ARefusalNeitherOccupiesNorDisplaces(SlotKind kind)
    {
        var slot = new Slot(kind);
        var refusal = Refused();
        Assert.Same(refusal, slot.Publish(refusal));
        Assert.False(slot.Has);
        Assert.False(slot.HasHolder);
        var again = Refused();
        Assert.Same(again, slot.Publish(again));
        Assert.False(slot.Has);

        var first = Success(1);
        Assert.Same(first, slot.Publish(first));
        Assert.True(slot.Has);
        Assert.Same(first, slot.Established);
        Assert.Same(first, slot.Publish(Success(2)));

        var late = Refused();
        Assert.Same(late, slot.Publish(late));
        Assert.Same(first, slot.Established);
    }

    [Theory]
    [InlineData(SlotKind.Callee)]
    [InlineData(SlotKind.Receiver)]
    public void Slot_RacingSuccessesAndRefusals_AgreeOnTheFirstPublishedSuccess(SlotKind kind)
    {
        const int Workers = 4;
        const int Rounds = 1000;
        Slot? slot = null;
        var candidates = new NeedCell[Workers];
        var returned = new NeedCell?[Workers];
        var failures = new List<Exception>();
        using var barrier = new Barrier(Workers + 1);
        var threads = Enumerable.Range(0, Workers).Select(worker => new Thread(() =>
        {
            for (var round = 0; round < Rounds; round++)
            {
                barrier.SignalAndWait();
                try
                {
                    returned[worker] = slot!.Publish(candidates[worker]);
                }
                catch (Exception error)
                {
                    lock (failures) failures.Add(error);
                }
                barrier.SignalAndWait();
            }
        }) { IsBackground = true }).ToArray();
        foreach (var thread in threads) thread.Start();

        for (var round = 0; round < Rounds; round++)
        {
            slot = new Slot(kind);
            // Even workers offer successes and odd workers refusals; every third round only refusals race.
            var refusalsOnly = round % 3 == 2;
            for (var worker = 0; worker < Workers; worker++)
                candidates[worker] = !refusalsOnly && worker % 2 == 0 ? Success(worker) : Refused();
            barrier.SignalAndWait();
            barrier.SignalAndWait();
            try
            {
                if (refusalsOnly)
                {
                    Assert.False(slot.Has);
                    Assert.False(slot.HasHolder);
                }
                else
                {
                    var winner = slot.Established;
                    Assert.Null(winner.Refusal);
                    Assert.Contains(candidates, candidate => ReferenceEquals(candidate, winner));
                }
                for (var worker = 0; worker < Workers; worker++)
                    Assert.Same(candidates[worker].Refusal is null ? slot.Established : candidates[worker], returned[worker]);
            }
            catch (Exception error)
            {
                // Drain every worker before reporting failure.
                lock (failures) failures.Add(error);
            }
        }
        foreach (var thread in threads) Assert.True(thread.Join(WaitLimit));
        Assert.Empty(failures);
    }

    /// <summary>A fresh plan callee slot or link receiver slot.</summary>
    private sealed class Slot(SlotKind kind)
    {
        private static readonly Expr.DotCall Edge = new(new Expr.Param("y"), "Algorithm");
        private readonly Evaluator.InvocationPlan _plan = new(Evaluator.EvalCtx.Empty, []);
        private readonly Evaluator.LinkSuspension _link = new(Evaluator.EvalCtx.Empty, []);

        public NeedCell Publish(NeedCell candidate)
            => kind == SlotKind.Callee ? _plan.PublishCalleeCell(candidate) : _link.PublishReceiver(candidate);

        public bool Has => kind == SlotKind.Callee ? _plan.HasCalleeCell : _link.HasReceiver;

        // A refused candidate creates no observation holder (the link has none).
        public bool HasHolder => kind == SlotKind.Callee && _plan.HasObservationHolder;

        // Read only once established: neither read supplies anything then.
        public NeedCell Established
        {
            get
            {
                Assert.True(Has);
                return kind == SlotKind.Callee ? _plan.CalleeCell : _link.Receiver(Edge);
            }
        }
    }

    private static NeedCell Success(int value) => NeedCell.Ready(new Evaluator.CountedResult(new Result.Atom(value), 1));

    private static NeedCell Refused() => NeedCell.Refused(new EvalError.UnknownName("y"), new Expr.Param("y"));

    // ── Harness ────────────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Runs the SEAM form of a public fixture on the synchronous or the async engine. The <c>Spy(x) = 0</c>
    /// declaration is dropped and <c>Spy</c> becomes a META receiver that captures the transported cell it is
    /// given, unforced. In the last row, a bare <c>B(1)</c> becomes <c>B(1).count</c> (its element is not
    /// demanded) and the last item is wrapped in <c>Bridge(...)</c>, a META receiver that demands that item
    /// and passes its outcome with the captured cell to <paramref name="bridge"/>, then lets the run go on.
    /// </summary>
    private static async Task<string> RunSeam(
        string source, bool asyncEngine, Action<NeedCell, EvalResult<Evaluator.CountedResult>> bridge, string[]? forced = null)
    {
        var bridged = 0;
        var (outcome, _) = await RunSeamCore(source, asyncEngine, forced, (capture, cells) =>
        {
            bridged++;
            // Demand first: a capture made by this very demand (T1-U, T1-UC) is then visible.
            var first = Assert.Single(cells)!.Demand();
            bridge(capture.Cell ?? throw new InvalidOperationException("Spy captured no cell."), first);
            return new Result.Atom(0);
        });
        Assert.Equal(1, bridged);
        return outcome;
    }

    /// <summary>
    /// Runs the seam form of a public fixture WITHOUT a bridge on the async engine: the run ends with the
    /// last row's outcome, and the captured cell is returned for inspection after the run.
    /// </summary>
    private static async Task<(string Outcome, NeedCell Captured)> RunSeamToEnd(string source)
    {
        var (outcome, capture) = await RunSeamCore(source, asyncEngine: true, forced: null, bridge: null);
        return (outcome, capture.Cell ?? throw new InvalidOperationException("Spy captured no cell."));
    }

    private static async Task<(string Outcome, Capture Capture)> RunSeamCore(
        string source, bool asyncEngine, string[]? forced, Func<Capture, IReadOnlyList<NeedCell?>, Result>? bridge)
    {
        var operations = HostOperations.Create(
            HostOperation.Create("Spy", (_, _) => throw new InvalidOperationException("Spy reached as an ordinary host operation"), "x"),
            HostOperation.Create("Bridge", (_, _) => throw new InvalidOperationException("Bridge reached as an ordinary host operation"), "x"));
        var parsed = Parser.Parse(SeamText(source, bridge is not null), new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        Algorithm root = parsed.Root;
        if (forced is not null) root = Export(root, forced, 0);
        var program = new Expr.AlgorithmExpr(root);

        var capture = new Capture();
        var receivers = new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
        {
            ["Spy"] = cells =>
            {
                Assert.Null(capture.Cell);
                capture.Cell = Assert.Single(cells);
                return new Result.Atom(0);
            },
        };
        if (bridge is not null) receivers["Bridge"] = cells => bridge(capture, cells);

        EvalResult<Evaluator.CountedResult> result;
        using (InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam(receivers)))
        {
            result = asyncEngine
                ? (await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                    observations: new EvaluationObservations(), hostOperations: operations))).Result
                : Evaluator.RunCountedObserved(program, hostOperations: operations, observations: new EvaluationObservations()).Result;
        }
        return (Outcome(result), capture);
    }

    // The cell Spy captured, once it has run.
    private sealed class Capture
    {
        public NeedCell? Cell;
    }

    private static string SeamText(string source, bool bridge)
    {
        var lines = source.ReplaceLineEndings("\n").Split('\n').Where(line => line != "Spy(x) = 0").ToArray();
        var items = lines[^1].Split(", ");
        for (var i = 0; i < items.Length - 1; i++)
            if (items[i] == "B(1)") items[i] = "B(1).count";
        if (bridge) items[^1] = "Bridge(" + items[^1] + ")";
        lines[^1] = string.Join(", ", items);
        return string.Join('\n', lines);
    }

    /// <summary>
    /// Forces the property at the declaration <paramref name="path"/> to <see cref="PropertyExposure.Exported"/>;
    /// the front end's own verdict on it must be local-only (the test breaks a correct classification).
    /// </summary>
    private static Algorithm Export(Algorithm algorithm, string[] path, int depth)
    {
        var owner = Assert.IsType<Algorithm.User>(algorithm);
        var properties = owner.Properties.ToList();
        var index = properties.FindIndex(property => property.Name == path[depth]);
        Assert.True(index >= 0, $"No property '{path[depth]}' on the path {string.Join('.', path)}.");
        var selected = properties[index];
        if (depth < path.Length - 1)
            properties[index] = selected with { Value = Export(selected.Value, path, depth + 1) };
        else
        {
            Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, selected.Exposure);
            properties[index] = selected with { Exposure = PropertyExposure.Exported, RequiredAncestorParameters = [], CaptureRequirements = null };
        }
        return owner with { Properties = properties };
    }

    // Inside the bridge: the run is live and no detached evaluation is being served.
    private static void AssertLiveAndAttached(Evaluator.ExpressionSuspension owner)
    {
        Assert.False(owner.Caller.Budget.RunEnded);
        Assert.Null(owner.Caller.Budget.ServingDetached);
    }

    private static string Outcome(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk
            ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) + " n=" + result.Value.EmittedCount
            : "err " + Chain(result.Error);

    private static string Outcome(EvalResult<NeedCell> result)
        => result.IsOk ? "ok cell" : "err " + Chain(result.Error);

    private static string Public(RunResult run) => run switch
    {
        RunResult.Success ok => "Success " + SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => "EvalFailure " + string.Join(" | ", failure.Errors.Select(error => $"{error.Code} @{error.Span}: {error.Message}")),
        _ => run.GetType().Name,
    };

    /// <summary>The refusal of <c>y</c> at <paramref name="span"/> under the written <paramref name="frames"/>.</summary>
    private static string Refusal(string span, string[] frames)
        => "err " + string.Concat(frames.Select(frame => frame + " > ")) + $"text(\"{Detached}\") > UnknownName(y)@{span}";

    /// <summary>The same refusal as the public engine reports it.</summary>
    private static string PublicRefusal(string span, string[] frames)
        => $"EvalFailure UnknownName @{span}: "
            + string.Concat(frames.Select(frame => "while evaluating " + PublicFrame(frame) + ": "))
            + Detached + ": Unknown name: y";

    private static string PublicFrame(string frame)
    {
        var inner = frame[(frame.IndexOf('(') + 1)..^1];
        if (frame.StartsWith("call(", StringComparison.Ordinal)) return "call to " + inner;
        if (frame.StartsWith("property(", StringComparison.Ordinal)) return "property " + inner;
        var dot = inner.LastIndexOf('.');
        return $"dotCall .{inner[(dot + 1)..]} of {inner[..dot]}";
    }

    private static string Chain(EvalError error)
    {
        var parts = new List<string>();
        var current = error;
        while (current is EvalError.WithContext frame)
        {
            parts.Add(frame.ErrorContext switch
            {
                TextErrorContext text => $"text(\"{text.Message}\")",
                CallContext call => $"call({call.CalleeDescription})",
                PropertyEvaluationContext property => $"property({property.PropertyName})",
                DotCallContext dot => $"dot({dot.ReceiverDescription}.{dot.PropertyName})",
                var other => other.GetType().Name,
            });
            current = frame.Inner;
        }
        parts.Add(current is EvalError.UnknownName unknown
            ? $"UnknownName({unknown.Name})@{current.Span}"
            : $"{current.GetType().Name}@{current.Span}");
        return string.Join(" > ", parts);
    }
}
