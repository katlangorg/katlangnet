using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;

namespace KatLang.Tests;

/// <summary>
/// P1 (J7 per-transition allocation): an invocation plan keeps its route, its one reference and its
/// canonical callee cell in ONE observation slot — the route alone while only executions have read it,
/// an out-of-line holder once an observation needs the reference or the callee cell. These cases pin
/// that the representation change is unobservable: every established route is retained first-writer-wins
/// across the slot's move to the holder, the reference and callee cell stay unique, an unobserved plan's
/// VALUE allocates no holder, and racing route publications and observations agree on one of each. Only a
/// successful classification is ever published (owner decision of 2026-12-04, Lean <c>routeOf_fresh</c>):
/// the last section pins, with synthetic seam fixtures, that a failed classification leaves the slot as it
/// was and a later one classifies again.
/// </summary>
public partial class InvocationPlanTests
{
    // A plain call (no route slot use), a member route and an extension route; each plan's VALUE traces
    // its argument once, whether VALUE or the observation comes first.
    public static TheoryData<string, string, bool> ObservationSlotPlans => new()
    {
        { "F(x) = x + 1\nMeta(F(trace(1)))", "2", false },
        { "Box = { F(x) = x + 1 }\nMeta(Box.F(trace(1)))", "2", true },
        { "Add(a, b) = a + b\nMeta(trace(1).Add(2))", "3", true },
    };

    [Theory]
    [MemberData(nameof(ObservationSlotPlans))]
    public void ObservationSlot_ValueThenMeta_KeepsTheRetainedRoute(string source, string value, bool routed)
    {
        var probe = new Probe();
        probe.OnMeta = cells =>
        {
            var cell = cells[0]!;
            var plan = Assert.IsType<Evaluator.InvocationPlan>(cell.Suspension);
            Assert.Equal(routed, plan.NeedsRoute);
            Assert.False(plan.HasObservationHolder);
            Assert.Null(plan.RouteState);

            Assert.Equal(value, Neutral(cell.Demand().Value.Value));
            // VALUE publishes a route-bearing plan's route into the slot itself: no holder.
            Assert.False(plan.HasObservationHolder);
            var route = plan.RouteState;
            if (routed) Assert.IsType<Evaluator.PlanRoute>(route);
            else Assert.Null(route);

            var reference = Reify(cell);
            Assert.True(plan.HasObservationHolder);
            Assert.Same(route, plan.RouteState);
            Assert.Same(reference, Reify(cell));
            var callee = plan.CalleeCell;
            Assert.True(plan.HasCalleeCell);
            Assert.Same(callee, plan.CalleeCell);
            Assert.Same(route, plan.RouteState);

            Assert.Equal(value, Neutral(reference.Invoke().Value.Value));
            Assert.Same(route, plan.RouteState);
            Assert.Equal(1, plan.SupplyFormations);
            Assert.Equal(1, probe.Traces);
            return Zero;
        };
        Assert.Equal("0", probe.Run(source));
    }

    [Theory]
    [MemberData(nameof(ObservationSlotPlans))]
    public void ObservationSlot_MetaThenValue_PublishesTheRouteIntoTheHolder(string source, string value, bool routed)
    {
        var probe = new Probe();
        probe.OnMeta = cells =>
        {
            var cell = cells[0]!;
            var plan = Assert.IsType<Evaluator.InvocationPlan>(cell.Suspension);
            var reference = Reify(cell);
            // Capture is inert: a holder, but no route, no callee cell, nothing prepared or demanded.
            Assert.True(plan.HasObservationHolder);
            Assert.Null(plan.RouteState);
            Assert.False(plan.HasCalleeCell);
            Assert.Equal(0, plan.SupplyFormations);
            Assert.Equal(0, probe.Traces);

            Assert.Equal(value, Neutral(cell.Demand().Value.Value));
            var route = plan.RouteState;
            if (routed)
            {
                Assert.IsType<Evaluator.PlanRoute>(route);
                Assert.Same(route, Evaluator.PlanRouteOf(plan).Value);
            }
            else Assert.Null(route);
            Assert.Same(reference, Reify(cell));
            Assert.Same(plan.CalleeCell, plan.CalleeCell);
            Assert.Equal(value, Neutral(reference.Invoke().Value.Value));
            Assert.Same(route, plan.RouteState);
            Assert.Equal(1, plan.SupplyFormations);
            Assert.Equal(1, probe.Traces);
            return Zero;
        };
        Assert.Equal("0", probe.Run(source));
    }

    [Fact]
    public void ObservationSlot_EstablishedRoute_SurvivesTheMoveToTheHolder_FirstWriterWins()
    {
        // An established route is never replaced; the slot's move to the holder carries it, and a later
        // publication — a nested or concurrent classification's success — returns it instead of its own.
        var plan = new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []);
        var member = new Evaluator.PlanRoute(Evaluator.PlanRouteKind.Member);
        Assert.Null(plan.RouteState);
        Assert.Same(member, plan.PublishRouteState(member));
        Assert.False(plan.HasObservationHolder);
        Assert.Same(member, plan.RouteState);
        Assert.Same(member, plan.PublishRouteState(Evaluator.PlanRoute.Call));
        var reference = plan.Reference;
        Assert.True(plan.HasObservationHolder);
        Assert.Same(member, plan.RouteState);
        Assert.Same(member, plan.PublishRouteState(Evaluator.PlanRoute.Intrinsic));
        Assert.Same(reference, plan.Reference);

        // Holder first, then the route: published into the holder, first writer wins there too.
        var observed = new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []);
        var observedReference = observed.Reference;
        Assert.Null(observed.RouteState);
        Assert.Same(Evaluator.PlanRoute.AlgorithmIntrinsic, observed.PublishRouteState(Evaluator.PlanRoute.AlgorithmIntrinsic));
        Assert.Same(Evaluator.PlanRoute.AlgorithmIntrinsic, observed.PublishRouteState(new Evaluator.PlanRoute(Evaluator.PlanRouteKind.Extension)));
        Assert.Same(Evaluator.PlanRoute.AlgorithmIntrinsic, observed.RouteState);
        Assert.Same(observedReference, observed.Reference);
    }

    [Fact]
    public void ObservationSlot_RacingRoutePublicationsAndObservations_AgreeOnOneOfEach()
    {
        const int Workers = 4;
        const int Rounds = 2000;
        Evaluator.InvocationPlan? plan = null;
        var routes = new Evaluator.PlanRoute?[Workers];
        var references = new Result.CallReference?[Workers];
        var failures = new List<Exception>();
        using var barrier = new Barrier(Workers + 1);
        var threads = Enumerable.Range(0, Workers).Select(worker => new Thread(() =>
        {
            for (var round = 0; round < Rounds; round++)
            {
                barrier.SignalAndWait();
                try
                {
                    var target = plan!;
                    // Even workers publish a fresh candidate route, odd workers observe first; every
                    // candidate is a successful classification (only those are published).
                    if (worker % 2 == 0)
                    {
                        routes[worker] = target.PublishRouteState(worker == 0
                            ? new Evaluator.PlanRoute(Evaluator.PlanRouteKind.Member)
                            : Evaluator.PlanRoute.AlgorithmIntrinsic);
                        references[worker] = target.Reference;
                    }
                    else
                    {
                        references[worker] = target.Reference;
                        routes[worker] = target.PublishRouteState(new Evaluator.PlanRoute(Evaluator.PlanRouteKind.Extension));
                    }
                    Assert.Same(routes[worker], target.RouteState);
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
            plan = new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []);
            barrier.SignalAndWait();
            barrier.SignalAndWait();
            try
            {
                var retained = plan.RouteState;
                Assert.NotNull(retained);
                Assert.All(routes, route => Assert.Same(retained, route));
                Assert.All(references, reference => Assert.Same(plan.Reference, reference));
                Assert.True(plan.HasObservationHolder);
            }
            catch (Exception error)
            {
                // Drain every worker before reporting failure; disposing a barrier with workers
                // still waiting would obscure the assertion with unhandled thread exceptions.
                lock (failures) failures.Add(error);
            }
        }
        foreach (var thread in threads) Assert.True(thread.Join(WaitLimit));
        Assert.Empty(failures);
    }

    // ── Only a successful classification is published (owner decision of 2026-12-04) ──────────────────────
    //
    // SYNTHETIC fixture. The seam receiver `Meta` classifies a plan while that plan's receiver is still being
    // projected and then lets evaluation continue past the failed attempt. The ordinary-source cases in
    // `InvocationRoute/PlanRouteFailureContextTests` observe the failure context of a nested classification.
    // Lean pairing (December 2026): the final-heap section of `lean/CoreTests/PlanRouteFailureContext.lean` leaves
    // the nested witness's route unset, and on that real post-failure heap a stand-in classifier's failing attempt
    // records nothing while a later succeeding attempt records its route — this retry, at the level of
    // `NeedPlan.routeOf` (`PlanRouteFailureContextTests.LeanTable_GuardsTheFinalHeapOfTheNestedWitness`).

    /// <summary>Row 1 reads <c>T</c>; projecting <c>T</c>'s link reads <c>N</c>, whose <c>Meta</c> argument is
    /// the plan <c>T.G(1)</c> — classified there while <c>T</c>'s projection is in flight. Row 2 retries.
    /// <c>G(t, x)</c> is the extension fallback (an undeclared one would be lifted); the member wins.</summary>
    private const string TemporarilyFailingReceiver = """
        G(t, x) = x * 100
        Box = { public G(x) = x + 1 }
        Cap(meta op) = op
        N = if(Meta(T.G(1)) == 0, Cap(Box()), 0)
        T = N.Algorithm
        T.G(5), Meta(0)
        """;

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Route_TemporarilyFailingReceiver_IsClassifiedAgainAfterItCompletes(bool optimized)
    {
        Evaluator.InvocationPlan? plan = null;
        Evaluator.PlanRoute? established = null;
        var calls = 0;
        var probe = new Probe();
        probe.OnMeta = cells =>
        {
            switch (++calls)
            {
                case 1:
                {
                    // Inside T's receiver projection: the plan's receiver is in flight, so its classification
                    // meets the bare cycle (NEED-09) ...
                    var target = Assert.IsType<Evaluator.InvocationPlan>(cells[0]!.Suspension);
                    plan = target;
                    Assert.True(target.NeedsRoute);
                    var failed = Evaluator.PlanRouteOf(target);
                    Assert.True(failed.IsError);
                    Assert.IsType<EvalError.DemandCycle>(failed.Error);
                    // ... and publishes nothing: no route and no holder.
                    Assert.Null(target.RouteState);
                    Assert.False(target.HasObservationHolder);
                    // A second attempt while the receiver is still in flight classifies afresh and fails alike.
                    var again = Evaluator.PlanRouteOf(target);
                    Assert.True(again.IsError);
                    Assert.IsType<EvalError.DemandCycle>(again.Error);
                    Assert.Null(target.RouteState);
                    break;
                }
                case 2:
                {
                    // After the projection completed, the retry classifies the member route and publishes it
                    // into the slot itself (the plan was never reified, so there is no holder yet).
                    var target = plan!;
                    var retried = Evaluator.PlanRouteOf(target);
                    Assert.True(retried.IsOk, retried.IsError ? retried.Error.ToString() : "");
                    established = retried.Value;
                    Assert.Equal(Evaluator.PlanRouteKind.Member, established.Kind);
                    Assert.Same(established, target.RouteState);
                    Assert.False(target.HasObservationHolder);
                    // The first success is retained: no reclassification, and the holder carries it.
                    Assert.Same(established, Evaluator.PlanRouteOf(target).Value);
                    var reference = target.Reference;
                    Assert.True(target.HasObservationHolder);
                    Assert.Same(established, target.RouteState);
                    // The member route (`Box.G(1)`), not the extension fallback `G(T, 1)`.
                    Assert.Equal("2", Neutral(reference.Invoke().Value.Value));
                    Assert.Same(established, target.RouteState);
                    break;
                }
                default:
                    throw new InvalidOperationException("Meta was reached a third time.");
            }
            return Zero;
        };

        Assert.Equal("ok S[6, 0]", probe.Observe(TemporarilyFailingReceiver, experiment: true, optimized));
        Assert.Equal(2, calls);
        Assert.Same(established, plan!.RouteState);
    }

    [Fact]
    public void Route_FailingAttemptReturnsItsOwnErrorWhenAnotherWriterPublishes()
    {
        const string source = """
            N = Meta(0) + (1 div 0)
            T = N.Algorithm
            Meta(T.Algorithm())
            """;
        var winner = Evaluator.PlanRoute.AlgorithmIntrinsic;
        Evaluator.InvocationPlan? inFlight = null;
        var probe = new Probe();
        probe.OnMeta = cells =>
        {
            if (inFlight is { } plan)
            {
                // While the outer classifier resolves T, simulate a successful publisher at its CAS.
                Assert.Null(plan.RouteState);
                Assert.Same(winner, plan.PublishRouteState(winner));
                return Zero;
            }

            var target = Assert.IsType<Evaluator.InvocationPlan>(cells[0]!.Suspension);
            inFlight = target;
            var failed = Evaluator.PlanRouteOf(target);
            Assert.True(failed.IsError);
            Assert.IsType<EvalError.DivByZero>(failed.Error.UnwrapContext());
            Assert.Same(winner, target.RouteState);
            Assert.Same(winner, Evaluator.PlanRouteOf(target).Value);
            return Zero;
        };
        Assert.Equal("0", probe.Run(source));
        Assert.NotNull(inFlight);
    }

    // ── The P1 workloads keep their values on every engine ──────────────────────────────────────────────

    public static TheoryData<string, string, int, int, int, int> ObservationSlotWorkloads => new()
    {
        // F11/F12: two plannable nested arguments per accepted transition, plus the captured step, under FULL
        // retention (the last column, a forced-plan process); a loop-only production run plans only the captured
        // step, because `Id`'s parameter cannot pass its cell on (J7 per-site retention).
        { "Id(x) = x\nS(x) = Id(Id(Id(x + 1))), x < 1000\n\nS(0).while", "1000", 1, 1, 0, 2001 },
        { "Id(x) = x\nS(x) = Id(Id(Id(x + 1))), x < 0\n\nS(0).while", "0", 1, 1, 0, 1 },
        { "Step(x) = x + 1, x < 3\n\nLoop(meta op) = op.Algorithm(op.Arguments*).while\n\nStep(0).Loop", "3", 2, 1, 0, 2 },
        { "Inc(x) = x + 1\nInc(0).repeat(1000)", "1000", 1, 1, 0, 1 },
        { "Inc(x) = x + 1\nInc(0).repeat(0)", "0", 1, 0, 0, 1 },
        { "Fib(a, b) = b, a + b\nFib(0, 1).repeat(10)", "S[55, 89]", 1, 1, 0, 1 },
        { "Z = false\nZ().while", "S[]", 1, 0, 1, 1 },
    };

    [Theory]
    [MemberData(nameof(ObservationSlotWorkloads))]
    public async Task ObservationSlot_LoopWorkloads_KeepValuesAndPlanCounts_OnEveryEngine(
        string source, string expected, int productionPlans, int optimizedHits, int optimizedFallbacks, int fullRetentionPlans)
    {
        var root = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var plans = ForcedInvocationPlansHook.Forced ? fullRetentionPlans : productionPlans;
        foreach (var optimized in new[] { false, true })
        {
            var observations = new EvaluationObservations();
            var loops = new LoopOptimizationDiagnostics();
            var (result, _) = Evaluator.RunCountedObserved(root, enableOptimizations: optimized, loopDiagnostics: loops, observations: observations);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
            Assert.Equal(expected, Neutral(result.Value.Value));
            Assert.Equal(plans, observations.InvocationPlanCount);
            Assert.Equal(plans, observations.PlanSupplyFormationCount);
            var snapshot = loops.GetSnapshot();
            Assert.Equal(optimized ? optimizedHits : 0, snapshot.OptimizedLoopHits);
            if (optimized) Assert.Equal(optimizedFallbacks, snapshot.OptimizedLoopFallbacks);
        }

        var asyncObservations = new EvaluationObservations();
        var (asyncResult, _) = await Evaluator.RunCountedObservedAsync(
            root, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), observations: asyncObservations);
        Assert.True(asyncResult.IsOk, asyncResult.IsError ? asyncResult.Error.ToString() : "");
        Assert.Equal(expected, Neutral(asyncResult.Value.Value));
        Assert.Equal(plans, asyncObservations.InvocationPlanCount);
        Assert.Equal(plans, asyncObservations.PlanSupplyFormationCount);
    }
}
