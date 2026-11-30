using System.Globalization;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;

namespace KatLang.Tests;

/// <summary>
/// The metamorphic LOOP-NESTING dimension (Constitution Q-39; <see cref="MetamorphicResourceDimension.LoopNesting"/>):
/// the boundary policy reads the most <c>while</c>/<c>repeat</c> loops a run kept running at once off the run's own
/// budget (<c>EvaluationBudget.PeakLoopNesting</c>), and the budget laws place <c>MaxLoopNesting</c> just below, at
/// and above it.
///
/// <para><b>Independent expectations.</b> The number of loops each budget-law source keeps running at once is
/// written here from the program's structure, never read off the counter the dimension measures. A policy that
/// measured another counter — call depth, the continuations of a fold, the loop rounds — or a runtime that released
/// a loop early or late disagrees with it. The table includes a nested overlap (three loops, each started by a round
/// of the one above it) and a non-overlap control (two sibling loops that run one after the other inside a step, so
/// the step's own loop and ONE of them run at once, never three).</para>
///
/// <para>The runtime rule itself is pinned on every route by <see cref="LoopNestingLimitTests"/>; this class pins
/// what the harness derives from it.</para>
/// </summary>
public class MetamorphicLoopNestingBoundaryTests
{
    private const MetamorphicResourceDimension LoopNesting = MetamorphicResourceDimension.LoopNesting;

    /// <summary>
    /// Loops each budget-law source keeps running at once. No loop at all; one loop of six rounds; a three-deep
    /// nest; a step whose two loops run in turn beside the step's own loop; a fold of four elements whose every
    /// step starts a loop that waits for the previous accumulator.
    /// </summary>
    private static readonly Dictionary<string, int> ExpectedSimultaneousLoops = new(StringComparer.Ordinal)
    {
        ["range-count"] = 0,
        ["list-literal"] = 0,
        ["string-rows"] = 0,
        ["string-projection"] = 0,
        ["direct-recursion"] = 0,
        ["counted-loop"] = 1,
        ["map-pipeline"] = 0,
        ["filter-count-pipeline"] = 0,
        ["nested-structures"] = 0,
        ["mixed-collection"] = 0,
        ["exact-collected-list"] = 0,
        ["nested-loops"] = 3,
        ["sequential-loops"] = 2,
        ["waiting-fold"] = 4,
    };

    /// <summary>
    /// The sources with a usable loop-nesting boundary, with what is known about each without running it: the value,
    /// the steps of the complete run (one per round, one per reducer invocation) and the steps charged before the
    /// refused admission one below the boundary.
    /// <list type="bullet">
    /// <item><c>nested-loops</c>: 3 outer, 6 middle and 12 inner rounds. One below, the outer and the middle loop
    /// each run one round, and the inner loop is refused before its step runs.</item>
    /// <item><c>sequential-loops</c>: 2 outer rounds, each running loops of 2 and 3 rounds. One below, the outer loop
    /// runs one round and its first inner loop is refused.</item>
    /// <item><c>waiting-fold</c>: 4 reducer invocations and 4 rounds. One below, the four reducer steps run (the last
    /// one first, each demanding the previous accumulator from inside its loop's round) and the loop of the first
    /// element is refused after three rounds.</item>
    /// </list>
    /// </summary>
    public static TheoryData<string, int, int, long, long> Boundaries() => new()
    {
        { "nested-loops", 3, 12, 21, 2 },
        { "sequential-loops", 2, 15, 12, 1 },
        { "waiting-fold", 4, 14, 8, 7 },
    };

    private static string Source(string id) => MetamorphicBudgetLawTemplate.Sources.Single(s => s.Id == id).Source;

    private static int SourceIndex(string id)
    {
        var index = MetamorphicBudgetLawTemplate.Sources.ToList().FindIndex(s => s.Id == id);
        Assert.True(index >= 0, $"no budget-law source '{id}'");
        return index;
    }

    private static int DimensionIndex => MetamorphicBoundaryPolicy.All.ToList().FindIndex(d => d.Dimension == LoopNesting);

    private static EvaluationLimits LimitsAt(long value) => MetamorphicBoundaryPolicy.LimitsAt(LoopNesting, value);

    /// <summary>One run through the loop-nesting dimension's own surface, exactly as the policy observes it.</summary>
    private static MetamorphicOperationalObservation Observe(string source, EvaluationLimits? limits, bool enableOptimizations = true)
    {
        var profile = new MetamorphicExecutionProfile(
            MetamorphicBoundaryPolicy.Get(LoopNesting).Surface, limits, enableOptimizations);
        Assert.True(
            MetamorphicSurfaces.TryObserve(source, profile, MetamorphicExecutor.OptionsFor(profile), false, out var observation, out var reason),
            reason);
        return observation;
    }

    /// <summary>A budget-law case over the loop-nesting dimension, decoded from its payload as a campaign would.</summary>
    private static MetamorphicCase BudgetCase(
        int sourceIndex,
        MetamorphicBudgetLaw law,
        int offsetIndex = 1,
        MetamorphicIsolationMode isolation = MetamorphicIsolationMode.Sequential)
    {
        byte[] payload =
        [
            (byte)MetamorphicDecoder.FamilyTable.IndexOf(MetamorphicFamily.BudgetLaw), 0, 0, (byte)offsetIndex, 1, 0,
            (byte)sourceIndex,
            (byte)MetamorphicBudgetLawTemplate.Laws.IndexOf(law),
            (byte)DimensionIndex,
            (byte)MetamorphicBudgetLawTemplate.IsolationModes.IndexOf(isolation),
        ];
        var parameters = MetamorphicDecoder.Decode(payload);
        Assert.Equal(LoopNesting, MetamorphicBudgetLawTemplate.DimensionOf(parameters).Dimension);
        return MetamorphicTemplates.Build(parameters);
    }

    // ── The policy ─────────────────────────────────────────────────────────────────────────────

    /// <summary>The dimension is declared as a measured, exact, single-limit boundary with its own refusal.</summary>
    [Fact]
    public void TheDimension_IsAMeasuredCounterWithItsOwnRefusal()
    {
        var definition = MetamorphicBoundaryPolicy.Get(LoopNesting);

        Assert.Equal("loop-nesting", definition.Id);
        // The resource byte in a persisted budget-law payload selects loop nesting with the value 7.
        Assert.Equal(7, DimensionIndex);
        Assert.Equal(MetamorphicBoundarySource.MeasuredCounter, definition.BoundarySource);
        Assert.Equal(nameof(EvalError.EvaluationLoopNestingExceeded), definition.ExpectedResourceKind);
        Assert.Equal(MetamorphicBoundaryStop.ResourceError, definition.Stop);
        Assert.Equal(MetamorphicSurface.EvaluatorRunCountedObserved, definition.Surface);
        Assert.Null(definition.Baseline);
        // EvaluationLimits rejects a limit below one, and clamps one above the ceiling.
        Assert.Equal(1, definition.MinimumLegalLimit);
        Assert.Equal(EvaluationLimits.MaxSupportedLoopNesting, definition.SearchCeiling);

        // Placing the dimension configures MaxLoopNesting and nothing else.
        foreach (var value in new long[] { 1, 3, EvaluationLimits.MaxSupportedLoopNesting, EvaluationLimits.MaxSupportedLoopNesting + 7 })
        {
            var limits = MetamorphicBoundaryPolicy.LimitsAt(LoopNesting, value);
            Assert.Equal((int)Math.Min(value, EvaluationLimits.MaxSupportedLoopNesting), limits.MaxLoopNesting);
            Assert.Equal(
                $"maxLoopNesting={limits.MaxLoopNesting!.Value.ToString(CultureInfo.InvariantCulture)}",
                MetamorphicCase.DescribeLimits(limits));
        }

        Assert.Equal(1003, MetamorphicBoundaryPolicy.GenerousLimits(LoopNesting, 3).MaxLoopNesting);
    }

    /// <summary>
    /// Every budget-law source has an independently written loop count, the run keeps exactly that many loops
    /// running at once, and the derived boundary follows from it: none is a source that does not exercise the
    /// dimension, one has no legal limit one below it, and two or more is the boundary itself.
    /// </summary>
    [Fact]
    public void TheDerivedBoundary_IsTheIndependentlyExpectedSimultaneousLoopCount()
    {
        Assert.Equal(
            MetamorphicBudgetLawTemplate.Sources.Select(static s => s.Id).Order(StringComparer.Ordinal),
            ExpectedSimultaneousLoops.Keys.Order(StringComparer.Ordinal));

        foreach (var source in MetamorphicBudgetLawTemplate.Sources)
        {
            var expected = ExpectedSimultaneousLoops[source.Id];
            var where = $"'{source.Id}'";

            foreach (var optimize in new[] { true, false })
            {
                var run = Observe(source.Source, limits: null, optimize);
                Assert.True(run.Semantic.Outcome == "ok", $"{where}: {run}");
                Assert.True(expected == run.PeakLoopNesting, $"{where} (optimizer {optimize}): expected {expected} loops at once, measured {run}");
            }

            var boundary = MetamorphicBoundaryPolicy.Derive(source.Source, LoopNesting);
            Assert.True(boundary.Probes == 1, $"{where}: a measured boundary costs one run, not {boundary.Probes}");
            switch (expected)
            {
                case 0:
                    Assert.False(boundary.Found, where);
                    Assert.Equal("loop-nesting-not-exercised-by-this-source", boundary.Reason);
                    Assert.Equal(MetamorphicBoundaryStopReason.DimensionNotExercised, boundary.Stop);
                    break;
                case 1:
                    Assert.False(boundary.Found, where);
                    Assert.Equal("loop-nesting-boundary-below-smallest-usable-limit", boundary.Reason);
                    Assert.Equal(MetamorphicBoundaryStopReason.LowerBoundAlreadySucceeds, boundary.Stop);
                    break;
                default:
                    Assert.True(boundary.Found, $"{where}: {boundary.Reason}");
                    Assert.Equal(expected, boundary.Value);
                    Assert.Equal(MetamorphicBoundaryStopReason.Found, boundary.Stop);
                    break;
            }
        }
    }

    /// <summary>
    /// Non-overlap controls outside the table: two loops written one after the other keep ONE loop running, and a
    /// <c>repeat</c> of zero rounds never runs, so it takes no slot. The first fits the tightest legal limit with
    /// nothing changed.
    /// </summary>
    [Theory]
    [InlineData("MmRInc(x) = x + 1\nMmRInc(0).repeat(3), MmRInc(10).repeat(2)", 1, 5)]
    [InlineData("MmRInc(x) = x + 1\nMmRInc(7).repeat(0)", 0, 0)]
    public void LoopsThatNeverOverlap_KeepAtMostOneRunning(string source, int expectedLoops, long rounds)
    {
        var unlimited = Observe(source, limits: null);
        Assert.Equal("ok", unlimited.Semantic.Outcome);
        Assert.Equal(expectedLoops, unlimited.PeakLoopNesting);
        Assert.Equal(rounds, unlimited.EvaluationSteps);

        var boundary = MetamorphicBoundaryPolicy.Derive(source, LoopNesting);
        Assert.False(boundary.Found);
        Assert.Equal(
            expectedLoops == 0 ? "loop-nesting-not-exercised-by-this-source" : "loop-nesting-boundary-below-smallest-usable-limit",
            boundary.Reason);

        // The tightest legal limit observes the run and changes nothing.
        Assert.Equal(unlimited, Observe(source, LimitsAt(1)));
    }

    // ── Just below, at and above the boundary ──────────────────────────────────────────────────

    /// <summary>
    /// At the boundary the run completes with every loop admitted and exactly its rounds charged; any larger limit,
    /// the default one included, changes nothing at all; one below, the run stops with the structured refusal that
    /// carries the configured limit, after exactly the work that precedes the refused admission, with the refused
    /// loop counted nowhere.
    /// </summary>
    [Theory]
    [MemberData(nameof(Boundaries))]
    public void JustBelowAtAndAbove_TheRefusalThePeakAndTheStepsAreExact(string id, int boundary, int value, long stepsAt, long stepsBefore)
    {
        Assert.Equal(boundary, ExpectedSimultaneousLoops[id]);
        var source = Source(id);
        var derived = MetamorphicBoundaryPolicy.Derive(source, LoopNesting);
        Assert.True(derived.Found, derived.Reason);
        Assert.Equal(boundary, derived.Value);

        foreach (var optimize in new[] { true, false })
        {
            var at = Observe(source, LimitsAt(boundary), optimize);
            Assert.Equal(MetamorphicSemanticObservation.OfValue(new Result.Atom(value), 1), at.Semantic);
            Assert.Equal(boundary, at.PeakLoopNesting);
            Assert.Equal(stepsAt, at.EvaluationSteps);

            foreach (var larger in new EvaluationLimits?[] { LimitsAt(boundary + 1), LimitsAt(boundary + 4), MetamorphicBoundaryPolicy.GenerousLimits(LoopNesting, boundary), null })
                Assert.Equal(at, Observe(source, larger, optimize));

            var below = Observe(source, LimitsAt(boundary - 1), optimize);
            var refusal = new EvalError.EvaluationLoopNestingExceeded(boundary - 1);
            Assert.Equal(MetamorphicSemanticObservation.OfError(refusal), below.Semantic);
            Assert.True(below.Semantic.IsResourceLimit);
            Assert.Equal("limit=" + (boundary - 1).ToString(CultureInfo.InvariantCulture), below.Semantic.ErrorPayload);
            // The refused loop moved no peak and charged no round.
            Assert.Equal(boundary - 1, below.PeakLoopNesting);
            Assert.Equal(stepsBefore, below.EvaluationSteps);
            // A prefix of the complete run: it reached no deeper and materialized no more.
            Assert.True(below.PeakDynamicDepth <= at.PeakDynamicDepth, $"{below} | {at}");
            Assert.True(below.MaterializedItems <= at.MaterializedItems, $"{below} | {at}");
        }
    }

    /// <summary>
    /// The budget laws derive their loop-nesting cases from the measured boundary: the boundary sweep at every offset
    /// of the frozen table (one below, at, one above, comfortably above), in-budget neutrality, the failed admission
    /// followed by a clean control run, and both isolation plans. Each case configures <c>MaxLoopNesting</c> alone,
    /// is admitted, and satisfies the relation it declares.
    /// </summary>
    [Theory]
    [InlineData("nested-loops", 3)]
    [InlineData("sequential-loops", 2)]
    [InlineData("waiting-fold", 4)]
    public void TheBudgetLaws_DeriveTheirLoopNestingCasesFromTheMeasuredBoundary(string id, int boundary)
    {
        Assert.Equal(boundary, ExpectedSimultaneousLoops[id]);
        var sourceIndex = SourceIndex(id);

        for (var offsetIndex = 0; offsetIndex < MetamorphicDecoder.OffsetTable.Length; offsetIndex++)
        {
            var offset = MetamorphicDecoder.OffsetTable[offsetIndex];
            var testCase = BudgetCase(sourceIndex, MetamorphicBudgetLaw.BoundarySweep, offsetIndex);
            Assert.True(testCase.Precondition.Satisfied, testCase.Precondition.Reason);
            Assert.Equal(boundary, testCase.LeftProfile.Limits!.MaxLoopNesting);
            Assert.Equal(boundary + offset, testCase.RightProfile.Limits!.MaxLoopNesting);
            Assert.Equal($"maxLoopNesting={(boundary + offset).ToString(CultureInfo.InvariantCulture)}", testCase.RightProfile.LimitsText);
            Assert.Equal(
                offset < 0 ? MetamorphicSemanticRelation.SameResourceBoundary : MetamorphicSemanticRelation.MonotonicSuccess,
                testCase.SemanticRelation);
            Assert.Equal(
                offset < 0 ? MetamorphicOperationalRelation.NotCompared : MetamorphicOperationalRelation.IdenticalWork,
                testCase.OperationalRelation);
            Assert.Equal(offset < 0 ? MetamorphicBoundaryStop.ResourceError : MetamorphicBoundaryStop.None, testCase.BoundaryStop);
            Assert.Equal(nameof(EvalError.EvaluationLoopNestingExceeded), testCase.ExpectedResourceKind);

            var execution = MetamorphicExecutor.Execute(testCase);
            Assert.True(execution.Accepted, execution.RejectionReason);
            Assert.Null(MetamorphicComparator.Compare(testCase, execution.Left!, execution.Right!));
            Assert.Equal(offset < 0 ? "err" : "ok", execution.Right!.Semantic.Outcome);
            Assert.Equal(offset < 0 ? boundary - 1 : boundary, execution.Right.PeakLoopNesting);
        }

        var laws = new (MetamorphicBudgetLaw Law, MetamorphicIsolationMode Isolation)[]
        {
            (MetamorphicBudgetLaw.InBudgetNeutral, MetamorphicIsolationMode.Sequential),
            (MetamorphicBudgetLaw.FailedReservationStability, MetamorphicIsolationMode.Sequential),
            (MetamorphicBudgetLaw.RunIsolation, MetamorphicIsolationMode.Sequential),
            (MetamorphicBudgetLaw.RunIsolation, MetamorphicIsolationMode.BoundedParallel),
        };

        foreach (var (law, isolation) in laws)
        {
            var testCase = BudgetCase(sourceIndex, law, isolation: isolation);
            Assert.True(testCase.Precondition.Satisfied, $"{law}: {testCase.Precondition.Reason}");
            if (law == MetamorphicBudgetLaw.FailedReservationStability)
                Assert.Equal(boundary - 1, testCase.InterferenceLimits!.MaxLoopNesting);

            var execution = MetamorphicExecutor.Execute(testCase);
            Assert.True(execution.Accepted, $"{law}/{isolation}: {execution.RejectionReason}");
            Assert.Null(MetamorphicComparator.Compare(testCase, execution.Left!, execution.Right!));
            Assert.Equal(boundary, execution.Left!.PeakLoopNesting);
        }
    }

    /// <summary>
    /// The effects of a run stop where the refused loop would have started: in a nest whose middle step traces before
    /// it starts the inner loop, the run at the boundary traces every middle round, and one below it traces exactly
    /// the first one, on the synchronous routes with and without the optimizer and on the asynchronous twin.
    /// </summary>
    [Fact]
    public void TheRefusal_StopsTheEffectsAtTheRefusedLoop_OnEveryObservedRoute()
    {
        const string traced =
            "MmRInc(x) = x + 1\nMmRTwice(x) = trace(x) + MmRInc(0).repeat(2)\nMmRFour(x) = MmRTwice(x).repeat(2)\nMmRFour(0).repeat(3)";
        var routes = new (MetamorphicSurface Surface, bool Optimize)[]
        {
            (MetamorphicSurface.EvaluatorRunCountedObserved, false),
            (MetamorphicSurface.EvaluatorRunCountedObserved, true),
            (MetamorphicSurface.EvaluatorRunCountedObservedAsync, false),
        };

        foreach (var (surface, optimize) in routes)
        {
            var route = $"{MetamorphicSurfaces.Get(surface).Id}/optimizer={optimize}";
            (MetamorphicOperationalObservation Run, IReadOnlyList<string> Events) At(int limit)
            {
                var host = MetamorphicHostFixture.Synchronous();
                var profile = new MetamorphicExecutionProfile(surface, LimitsAt(limit), optimize);
                Assert.True(
                    MetamorphicSurfaces.TryObserve(traced, profile, MetamorphicExecutor.OptionsFor(profile), false, host, out var observation, out var reason),
                    $"{route}: {reason}");
                return (observation, host.Events);
            }

            var (complete, completeEvents) = At(3);
            Assert.Equal(MetamorphicSemanticObservation.OfValue(new Result.Atom(12), 1), complete.Semantic);
            Assert.Equal(3, complete.PeakLoopNesting);
            // 21 rounds and 6 host calls.
            Assert.Equal(27, complete.EvaluationSteps);
            Assert.Equal(new[] { "trace:0", "trace:2", "trace:4", "trace:6", "trace:8", "trace:10" }, completeEvents);

            var (above, aboveEvents) = At(4);
            Assert.Equal(complete, above);
            Assert.Equal(completeEvents, aboveEvents);

            var (refused, refusedEvents) = At(2);
            Assert.True(refused.Semantic.IsResourceLimit, $"{route}: {refused}");
            Assert.Equal(nameof(EvalError.EvaluationLoopNestingExceeded), refused.Semantic.ErrorCategory);
            Assert.Equal("limit=2", refused.Semantic.ErrorPayload);
            Assert.Equal(2, refused.PeakLoopNesting);
            // The outer round, the middle round and its trace; the inner loop ran nothing.
            Assert.Equal(3, refused.EvaluationSteps);
            Assert.Equal(new[] { "trace:0" }, refusedEvents);
        }
    }

    /// <summary>
    /// Post-failure cleanup, read off the refused run's own budget on the generic, planned and asynchronous routes:
    /// the refusal is the run's retained terminal failure, every admitted loop, depth level and fold continuation was
    /// released on the way out, and the peak stopped at the limit. A later run is then an unrelated fresh run, which
    /// the failed-reservation law checks above.
    /// </summary>
    [Theory]
    [InlineData("nested-loops")]
    [InlineData("sequential-loops")]
    [InlineData("waiting-fold")]
    public async Task ARefusedRun_ReleasesEveryLoopItAdmitted_OnEveryRoute(string id)
    {
        var limit = ExpectedSimultaneousLoops[id] - 1;
        var program = new Expr.AlgorithmExpr(EvaluatorTestSupport.ParseValidRoot(Source(id)));
        var limits = new EvaluationLimits { MaxLoopNesting = limit };

        foreach (var optimize in new[] { false, true })
        {
            var (result, budget) = Evaluator.RunCountedObserved(
                program, limits, optimize, new RunScopedZeroArgPropertyResultCache());
            AssertRefusedAndReleased(result, budget, limit, $"{id}/optimizer={optimize}");
        }

        var (asyncResult, asyncBudget) = await Evaluator.RunCountedObservedAsync(
            program, limits, new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(asyncBudget.IsAsynchronousRun, "the twin route was requested but the run stayed synchronous");
        AssertRefusedAndReleased(asyncResult, asyncBudget, limit, $"{id}/twin");
    }

    private static void AssertRefusedAndReleased(
        EvalResult<Evaluator.CountedResult> result, EvaluationBudget budget, int limit, string route)
    {
        Assert.True(result.IsError, $"{route}: expected the refusal, got a value");
        var refusal = Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(result.Error);
        Assert.Equal(limit, refusal.Limit);
        Assert.Equal(KatLangErrorCode.EvaluationLoopNestingExceeded, refusal.Code);
        Assert.IsType<EvalError.EvaluationLoopNestingExceeded>(budget.RetainedTerminalFailure);
        Assert.Equal(limit, budget.PeakLoopNesting);
        Assert.True(budget.CurrentLoopNesting == 0, $"{route}: {budget.CurrentLoopNesting} loop(s) still counted");
        Assert.True(budget.CurrentDepth == 0, $"{route}: {budget.CurrentDepth} depth level(s) still open");
        Assert.Equal(0, budget.ActiveFoldContinuations);
    }

    // ── Distinct counters ──────────────────────────────────────────────────────────────────────

    /// <summary>
    /// A recursion of five calls whose deepest call runs a nest of two loops: a call-depth boundary of five and a
    /// loop-nesting boundary of two in one program, with 5 invocations and 6 rounds.
    /// </summary>
    private const string CallsThenLoops =
        "MmRInc(x) = x + 1\nMmRTwice(x) = MmRInc(x).repeat(2)\nMmRF(0) = MmRTwice(0).repeat(2)\nMmRF(n) = MmRF(n - 1) + 1\nMmRF(4)";

    /// <summary>
    /// Loop nesting is its own count: not call depth, not the depth of a fold's continuations, and not the loop
    /// rounds. Each program below makes the four numbers differ where a conflation would show, with the expected
    /// values written from the program: a fold whose loops wait for the accumulator (four loops, four continuations,
    /// one level of call depth); the same fold whose loops finish before the accumulator is demanded (one loop, four
    /// continuations); the nest (three loops, 21 rounds and no call depth at all, since a loop's round charges a step
    /// and never depth); a recursion of six calls (no loop); five calls over a nest of two loops.
    /// </summary>
    [Theory]
    [InlineData("waiting-fold", 4, 4, 1, 8)]
    [InlineData("MmRInc(v) = v + 1\nMmRAdd(item, acc) = MmRInc(item).repeat(1) + acc\nrange(1, 4).reduce(MmRAdd, 0)", 1, 4, 1, 8)]
    [InlineData("nested-loops", 3, 0, 0, 21)]
    [InlineData("direct-recursion", 0, 0, 6, 6)]
    [InlineData(CallsThenLoops, 2, 0, 5, 11)]
    public void LoopNesting_IsNeitherCallDepthNorFoldContinuationDepthNorLoopRounds(
        string sourceOrId, int loops, int foldContinuations, int callDepth, long rounds)
    {
        var source = sourceOrId.Contains('\n', StringComparison.Ordinal) ? sourceOrId : Source(sourceOrId);
        var (result, budget) = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(EvaluatorTestSupport.ParseValidRoot(source)), limits: null, enableOptimizations: true,
            new RunScopedZeroArgPropertyResultCache());

        Assert.False(result.IsError);
        Assert.Equal(loops, budget.PeakLoopNesting);
        Assert.Equal(foldContinuations, budget.PeakFoldContinuations);
        Assert.Equal(callDepth, budget.PeakDepth);
        Assert.Equal(rounds, budget.ConsumedSteps);

        // The policy reports the loop count, whichever of the other counters is larger.
        var observation = Observe(source, limits: null);
        Assert.Equal(loops, observation.PeakLoopNesting);
        Assert.Equal(budget.PeakDepth, observation.PeakDynamicDepth);
        Assert.Equal(budget.ConsumedSteps, observation.EvaluationSteps);
        var boundary = MetamorphicBoundaryPolicy.Derive(source, LoopNesting);
        Assert.Equal(loops >= 2 ? loops : 0, boundary.Value);
    }

    /// <summary>
    /// Each limit binds only its own resource. The nest keeps three loops running and opens no call depth, so the
    /// depth dimension finds nothing to bound in it and the tightest legal depth limit changes nothing; its 21 rounds
    /// are a step boundary of their own. Five calls over a nest of two loops have a depth boundary AND a loop boundary:
    /// at each, the other resource is used in full, and one below each is that dimension's own refusal.
    /// </summary>
    [Fact]
    public void TheDepthStepAndLoopNestingBoundaries_BindOnlyTheirOwnResource()
    {
        static EvaluationLimits At(MetamorphicResourceDimension dimension, long value)
            => MetamorphicBoundaryPolicy.LimitsAt(dimension, value);

        var nest = Source("nested-loops");
        var nestDepth = MetamorphicBoundaryPolicy.Derive(nest, MetamorphicResourceDimension.Depth);
        Assert.False(nestDepth.Found);
        Assert.Equal("depth-not-exercised-by-this-source", nestDepth.Reason);
        Assert.Equal(Observe(nest, limits: null), Observe(nest, At(MetamorphicResourceDimension.Depth, 1)));
        Assert.Equal(21, MetamorphicBoundaryPolicy.Derive(nest, MetamorphicResourceDimension.Steps).Value);
        var belowSteps = Observe(nest, At(MetamorphicResourceDimension.Steps, 20));
        Assert.Equal(nameof(EvalError.EvaluationStepLimitExceeded), belowSteps.Semantic.ErrorCategory);
        // The last round is refused while all three loops are running.
        Assert.Equal(3, belowSteps.PeakLoopNesting);

        var depth = MetamorphicBoundaryPolicy.Derive(CallsThenLoops, MetamorphicResourceDimension.Depth);
        var loops = MetamorphicBoundaryPolicy.Derive(CallsThenLoops, LoopNesting);
        Assert.Equal((true, 5L), (depth.Found, depth.Value));
        Assert.Equal((true, 2L), (loops.Found, loops.Value));

        var complete = Observe(CallsThenLoops, limits: null);
        Assert.Equal(MetamorphicSemanticObservation.OfValue(new Result.Atom(8), 1), complete.Semantic);
        Assert.Equal((5, 2), (complete.PeakDynamicDepth, complete.PeakLoopNesting));
        Assert.Equal(complete, Observe(CallsThenLoops, At(MetamorphicResourceDimension.Depth, 5)));
        Assert.Equal(complete, Observe(CallsThenLoops, LimitsAt(2)));

        // One call too deep: refused before the deepest call starts its loops.
        var belowDepth = Observe(CallsThenLoops, At(MetamorphicResourceDimension.Depth, 4));
        Assert.Equal(nameof(EvalError.EvaluationDepthExceeded), belowDepth.Semantic.ErrorCategory);
        Assert.Equal((4, 0), (belowDepth.PeakDynamicDepth, belowDepth.PeakLoopNesting));

        // One loop too many: refused at full call depth, after the outer loop's first round.
        var belowLoops = Observe(CallsThenLoops, LimitsAt(1));
        Assert.Equal(nameof(EvalError.EvaluationLoopNestingExceeded), belowLoops.Semantic.ErrorCategory);
        Assert.Equal((5, 1), (belowLoops.PeakDynamicDepth, belowLoops.PeakLoopNesting));
    }

    /// <summary>
    /// The tracked seeds cover the dimension: canonical payloads (each re-encodes to its own bytes) for one below,
    /// at and one above the nest's boundary, one below the other two loop sources, the failed admission,
    /// neutrality and isolation, and one deliberately rejected single loop. Replay reaches the declared outcome.
    /// </summary>
    [Fact]
    public void TheTrackedSeeds_CoverTheLoopNestingBoundary()
    {
        var problems = new List<string>();
        var manifest = Path.Combine(RepoRoot.Find(), "dotnet", "fuzz", "KatLang.ParserFuzz", "MetamorphicTestcases", "seeds.txt");
        var seeds = MetamorphicSeedFile.Load(manifest, problems)
            .Where(seed => seed.DeclaredFamily == MetamorphicFamily.BudgetLaw)
            .Select(seed => (Seed: seed, Parameters: MetamorphicDecoder.Decode(seed.Payload)))
            .Where(entry => MetamorphicBudgetLawTemplate.DimensionOf(entry.Parameters).Dimension == LoopNesting)
            .ToList();
        Assert.Empty(problems);

        var covered = new HashSet<string>(StringComparer.Ordinal);
        foreach (var (seed, parameters) in seeds)
        {
            Assert.Equal(seed.Payload, parameters.Encode());
            var law = MetamorphicBudgetLawTemplate.LawOf(parameters);
            var source = MetamorphicBudgetLawTemplate.SourceOf(parameters).Id;
            covered.Add($"{source}/{law}/{MetamorphicBudgetLawTemplate.BoundaryOffset(parameters).ToString(CultureInfo.InvariantCulture)}");

            var report = MetamorphicInvariants.Run(seed.Payload);
            Assert.Null(report.Mismatch);
            if (seed.Description.StartsWith("REJECTED:", StringComparison.Ordinal))
            {
                Assert.False(report.Accepted, seed.Location);
                Assert.Equal("loop-nesting-boundary-below-smallest-usable-limit", report.RejectionReason);
            }
            else
            {
                Assert.True(report.Accepted, $"{seed.Location}: {report.RejectionReason}");
            }
        }

        foreach (var expected in new[]
        {
            "nested-loops/BoundarySweep/-1", "nested-loops/BoundarySweep/0", "nested-loops/BoundarySweep/1",
            "sequential-loops/BoundarySweep/-1", "sequential-loops/BoundarySweep/0", "waiting-fold/BoundarySweep/-1",
            "nested-loops/FailedReservationStability/0", "nested-loops/InBudgetNeutral/0", "waiting-fold/RunIsolation/0",
            "counted-loop/BoundarySweep/0",
        })
        {
            Assert.Contains(expected, covered);
        }
    }

    // ── Negative controls ──────────────────────────────────────────────────────────────────────

    /// <summary>
    /// The exact-work relations catch a different number of loops running at once — as an operational mismatch at
    /// and above the boundary, and as a state leak between two independent runs — while the materialization-only
    /// relation, which never claims invocation accounting, does not.
    /// </summary>
    [Fact]
    public void ADifferentLoopPeak_IsAMismatchWhereExactWorkIsClaimed()
    {
        var sourceIndex = SourceIndex("nested-loops");
        var at = Observe(Source("nested-loops"), LimitsAt(3));
        var drifted = at with { PeakLoopNesting = at.PeakLoopNesting + 1 };

        var sweep = BudgetCase(sourceIndex, MetamorphicBudgetLaw.BoundarySweep, offsetIndex: 2);
        var operational = Assert.IsType<MetamorphicMismatch>(MetamorphicComparator.Compare(sweep, at, drifted));
        Assert.Equal(MetamorphicMismatchKind.PeakLoopNesting, operational.Kind);
        Assert.Equal(MetamorphicMismatchClass.Operational, operational.Class);
        Assert.Equal(("3", "4"), (operational.LeftValue, operational.RightValue));

        var isolation = BudgetCase(sourceIndex, MetamorphicBudgetLaw.RunIsolation);
        var leak = Assert.IsType<MetamorphicMismatch>(MetamorphicComparator.Compare(isolation, at, drifted));
        Assert.Equal(MetamorphicMismatchKind.PeakLoopNesting, leak.Kind);
        Assert.Equal(MetamorphicMismatchClass.StateIsolation, leak.Class);

        var materializationOnly = sweep with { OperationalRelation = MetamorphicOperationalRelation.ExactMaterializationEqual };
        Assert.Null(MetamorphicComparator.Compare(materializationOnly, at, drifted));
        Assert.Null(MetamorphicComparator.Compare(sweep, at, at));
    }
}
