using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using static KatLang.Tests.RootPropertyObservations.PropertyObservationTestSupport;

namespace KatLang.Tests.RootPropertyObservations;

/// <summary>Publication completes ordinary data. A snapshot only checks exportability.</summary>
public class PropertyObservationPositionReadTests
{
    private static readonly string[] Engines = ["sync", "async", "suspending"];

    private static Task<RunResult> RunOn(string engine, string source, RunOptions options)
        => engine == "sync" ? Task.FromResult(KatLangEngine.Run(source, options)) : KatLangEngine.RunAsync(source, options);

    /// <summary>
    /// Runs <paramref name="source"/> on every engine route with observation off and on: the outcome
    /// and the host-call log are the same either way, the log is <paramref name="expectedLog"/>, and
    /// the snapshot is <paramref name="expectedObservations"/> on every route.
    /// </summary>
    private static async Task<RunResult[]> ObserveOnEveryEngine(string source, string expectedObservations, string expectedLog)
    {
        var observed = new List<RunResult>();
        foreach (var engine in Engines)
        {
            var offLog = new TickLog();
            var onLog = new TickLog();
            AssertLegal(source, offLog.Operations());
            var off = await RunOn(engine, source, Options(observe: false, offLog.Operations(engine == "suspending")));
            var on = await RunOn(engine, source, Options(observe: true, onLog.Operations(engine == "suspending")));

            Assert.Equal(Outcome(off), Outcome(on));
            Assert.Equal(offLog.Calls, onLog.Calls);
            Assert.Equal(expectedLog, string.Join(",", onLog.Calls));
            Assert.Null(off.PropertyObservations);
            Assert.Equal(expectedObservations, Describe(on));
            observed.Add(on);
        }

        Assert.All(observed, result => Assert.Equal(Outcome(observed[0]), Outcome(result)));
        return [.. observed];
    }

    private static string Display(RunResult result)
        => Assert.IsType<RunResult.Success>(result).ToDisplayString().ReplaceLineEndings("\n");


    public static TheoryData<string, string, string, string> PublishedLists() => new()
    {
        { "L = [tock(), tock(), tock()]\nL[2]\nL[0]\nL[1]\nL[2] + L[0] + L[1]", "2\n0\n1\n3", "L=[0, 1, 2]#1", "tock:0,tock:1,tock:2" },
        { "L = [tock(), tock(), tock()]\nL[2, 0]\nL[1, 2]", "(2, 0)\n(1, 2)", "L=[0, 1, 2]#1", "tock:0,tock:1,tock:2" },
        { "M = [10, 20, 30].map{trace(x)}\nM[1]\nM[2]\nM[0]", "20\n30\n10", "M=[10, 20, 30]#1", "trace:10,trace:20,trace:30" },
        { "P = [tock(), tock(), tock()].take(2)\nP[1]\nP[0]", "1\n0", "P=[0, 1]#1", "tock:0,tock:1,tock:2" },
        { "F = [tock(), tock(), tock()].filter{x >= 1}\nF.count", "2", "F=[1, 2]#1", "tock:0,tock:1,tock:2" },
        { "F = [tock(), tock(), tock()].filter{x >= 1}\nF.last", "2", "F=[1, 2]#1", "tock:0,tock:1,tock:2" },
        { "F = [tock(), tock(), tock()].filter{x >= 1}\nF[1]\nF.count", "2\n2", "F=[1, 2]#1", "tock:0,tock:1,tock:2" },
        { "E = [tock(), tock()].filter{x > 5}\nE.count", "0", "E=[]#1", "tock:0,tock:1" },
        { "E = [tock(), tock()].filter{x > 5}.map{x * 2}\nE.count", "0", "E=[]#1", "tock:0,tock:1" },
        { "E = [tock()].filter{x > 5}.take(3)\nE.count", "0", "E=[]#1", "tock:0" },
        { "L = [tock(), tock(), tock()]\nL[2]\nL[0]", "2\n0", "L=[0, 1, 2]#1", "tock:0,tock:1,tock:2" },
        { "M = [10, 20, 30].map{trace(x)}\nM[1]", "20", "M=[10, 20, 30]#1", "trace:10,trace:20,trace:30" },
        { "L = [tock(), tock()]\nL.count", "2", "L=[0, 1]#1", "tock:0,tock:1" },
        { "M = [tock(), tock()].filter{x >= 0}.map{x + 1}\nM.count", "2", "M=[1, 2]#1", "tock:0,tock:1" },
        { "F = [tock(), tock(), tock()].filter{x >= 1}\nF.first", "1", "F=[1, 2]#1", "tock:0,tock:1,tock:2" },
        { "F = [tock(), tock(), tock()].filter{x >= 1}\nF[1]", "2", "F=[1, 2]#1", "tock:0,tock:1,tock:2" },
        { "Outer = [[tock(), tock()]]\nOuter[0][1]", "1", "Outer=[[0, 1]]#1", "tock:0,tock:1" },
    };

    [Theory]
    [MemberData(nameof(PublishedLists))]
    public async Task AList_IsAvailableRegardlessOfReader(string source, string expectedDisplay, string expectedObservations, string expectedLog)
    {
        foreach (var result in await ObserveOnEveryEngine(source, expectedObservations, expectedLog))
        {
            Assert.Equal(expectedDisplay, Display(result));
            var observation = Assert.Single(result.PropertyObservations!);
            Assert.Equal(PropertyValueStatus.Available, observation.Status);
            Assert.Equal(1, observation.EmittedCount);
            Assert.Equal(new SourceSpan(1, 1, 1, source.IndexOf(' ') + 1), observation.DeclarationSpan);
        }
    }

    public static TheoryData<string, string, string, string> WithReference() => new()
    {
        // Every position read, one of them a call reference: the run-result boundary withholds it.
        {
            "Square(x) = x * x\nCapture(meta operation) = operation\nR = Capture(Square(5))\nL = [R, tock()]\nL[1]\nL[0] == L[0]",
            "0\ntrue", "R=<withheld>#1; L=<withheld>#1", "tock:0"
        },
    };

    [Theory]
    [MemberData(nameof(WithReference))]
    public async Task AListWithReference_IsWithheld(string source, string expectedDisplay, string expectedObservations, string expectedLog)
    {
        foreach (var result in await ObserveOnEveryEngine(source, expectedObservations, expectedLog))
        {
            Assert.Equal(expectedDisplay, Display(result));
            foreach (var observation in result.PropertyObservations!)
            {
                Assert.Equal(PropertyValueStatus.Withheld, observation.Status);
                Assert.Null(observation.Value);
                Assert.Equal(1, observation.EmittedCount);
            }
        }
    }

    [Fact]
    public async Task APositionWhoseReadFailed_IsNotAValue()
    {
        foreach (var result in await ObserveOnEveryEngine("L = [tock(), 1 / 0]\nL[0]\nL[1]", "", "tock:0"))
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(result);
            Assert.Equal(KatLangErrorCode.DivisionByZero, Assert.Single(failure.Errors).Code);
        }
    }

    [Fact]
    public async Task NestedAndSharedLists_AreAssembledOnce_AndStayShared()
    {
        const string source = "Inner = [tock(), tock()]\nOuter = [Inner, [tock()], Inner]\nOuter[2][1]\nOuter[1][0]\nOuter[0][0]";
        foreach (var result in await ObserveOnEveryEngine(source, "Inner=[0, 1]#1; Outer=[[0, 1], [2], [0, 1]]#1", "tock:0,tock:1,tock:2"))
        {
            Assert.Equal("1\n2\n0", Display(result));
            var outer = Assert.IsType<Result.ListValue>(Single(result, "Outer").Value).Items;
            Assert.Same(outer[0], outer[2]);
            Assert.Same(Single(result, "Inner").Value, outer[0]);
        }

        const string concrete = "Big = range(1, 50)\nL = [Big, tock()]\nL[1]\ncount(L[0])";
        var big = "[" + string.Join(", ", Enumerable.Range(1, 50)) + "]";
        foreach (var result in await ObserveOnEveryEngine(concrete, $"Big={big}#1; L=[{big}, 0]#1", "tock:0"))
        {
            Assert.Equal("0\n50", Display(result));
            var positions = Assert.IsType<Result.ListValue>(Single(result, "L").Value).Items;
            Assert.Same(Single(result, "Big").Value, positions[0]);
        }
    }

    [Fact]
    public async Task AOneLevelFormHoldingAListReadOnePositionAtATime_IsAvailable()
    {
        const string source = "Inner = [tock(), tock()]\nOuter = [Inner, 5 + 5]\nOuter.skip(2)\nInner[1]\nInner[0]";
        foreach (var result in await ObserveOnEveryEngine(source, "Inner=[0, 1]#1; Outer=[[0, 1], 10]#1", "tock:0,tock:1"))
        {
            Assert.Equal("[]\n1\n0", Display(result));
            var outer = Assert.IsType<Result.ListValue>(Single(result, "Outer").Value).Items;
            Assert.Same(Single(result, "Inner").Value, outer[0]);
        }
    }

    [Fact]
    public async Task ASharedList_IsVisibleFromEveryHolder()
    {
        const string partial = "Shared = [tock(), tock()]\nA = [Shared, 1 + 1]\nB = [Shared, 2 + 2]\nA[1] + B[1] + count(A[0]) + count(B[0]) + Shared[0]";
        foreach (var result in await ObserveOnEveryEngine(partial, "Shared=[0, 1]#1; A=[[0, 1], 2]#1; B=[[0, 1], 4]#1", "tock:0,tock:1"))
            Assert.Equal("10", Display(result));

        const string complete = partial + " + Shared[1]";
        foreach (var result in await ObserveOnEveryEngine(complete, "Shared=[0, 1]#1; A=[[0, 1], 2]#1; B=[[0, 1], 4]#1", "tock:0,tock:1"))
        {
            Assert.Equal("11", Display(result));
            var shared = Single(result, "Shared").Value;
            Assert.Same(shared, Assert.IsType<Result.ListValue>(Single(result, "A").Value).Items[0]);
            Assert.Same(shared, Assert.IsType<Result.ListValue>(Single(result, "B").Value).Items[0]);
        }
    }

    private static string BudgetState(EvaluationBudget budget)
        => $"steps={budget.ConsumedSteps} checkpoints={budget.ConsumedExpressionCheckpoints} items={budget.MaterializedItems}"
            + $" chars={budget.MaterializedStringChars} transient={budget.PeakTransientExpansion}"
            + $" structural={budget.ConsumedStructuralWorkUnits} ticks={budget.TickCount}";

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task TakingTheSnapshot_EvaluatesNothing_AndLeavesTheRunAsItEnded(bool asynchronous)
    {
        const string source = """
            Sparse = [tock(), tock(), tock()]
            Mapped = [10, 20, 30].map{trace(x)}
            Scan = [tock(), tock(), tock()].filter{x >= 0}
            Whole = [tock(), tock()]
            Sparse[2] + Mapped[1] + Scan[1] + Whole[1] + Whole[0]
            """;
        var log = new TickLog();
        var operations = log.Operations();
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        var sink = new RootPropertyObservationSink(parsed.Root);
        var program = new Expr.AlgorithmExpr(parsed.Root);
        using var cancellation = new CancellationTokenSource();

        var (result, budget) = asynchronous
            ? await Evaluator.RunCountedObservedAsync(
                program,
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(sink),
                hostOperations: operations,
                cancellationToken: cancellation.Token)
            : Evaluator.RunCountedObserved(
                program,
                zeroArgPropertyResultCache: new RunScopedZeroArgPropertyResultCache(sink),
                hostOperations: operations,
                cancellationToken: cancellation.Token);
        Assert.False(result.IsError, result.ToString());
        Assert.Equal("39", SemanticExplorerHarness.Neutral(result.Value.Value));
        Assert.Equal(["tock:0", "tock:1", "tock:2", "trace:10", "trace:20", "trace:30", "tock:3", "tock:4", "tock:5", "tock:6", "tock:7"], log.Calls);

        var budgetBefore = BudgetState(budget);

        cancellation.Cancel();
        var snapshot = sink.Complete();

        Assert.Equal(
            "Sparse=Available; Mapped=Available; Scan=Available; Whole=Available",
            string.Join("; ", snapshot.Select(static o => $"{o.Name}={o.Status}")));
        var whole = Assert.Single(snapshot, static o => o.Name == "Whole");
        Assert.Equal("L[6, 7]", SemanticExplorerHarness.Neutral(whole.Value!));
        Assert.Equal(budgetBefore, BudgetState(budget));
        Assert.Equal(11, log.Calls.Count);
    }

    [Fact]
    public void AWideListUnderSelection_IsAvailableWithoutCopyingItsStorage()
    {
        const string source = "M = range(1, 50000).map{x + 1}\nM[0]";
        static RootPropertyObservationSink RunObserved()
        {
            var parsed = Parser.Parse(source);
            Assert.False(parsed.HasErrors);
            var sink = new RootPropertyObservationSink(parsed.Root);
            var (result, _) = Evaluator.RunCountedObserved(
                new Expr.AlgorithmExpr(parsed.Root),
                zeroArgPropertyResultCache: new RunScopedZeroArgPropertyResultCache(sink));
            Assert.False(result.IsError, result.ToString());
            return sink;
        }

        _ = RunObserved().Complete();
        var sink = RunObserved();
        var allocatedBefore = GC.GetAllocatedBytesForCurrentThread();
        var snapshot = sink.Complete();
        var allocated = GC.GetAllocatedBytesForCurrentThread() - allocatedBefore;

        Assert.Equal(PropertyValueStatus.Available, Assert.Single(snapshot).Status);
        Assert.True(allocated < 64 * 1024, $"the snapshot allocated {allocated} bytes");
    }

    [Fact]
    public void RootsSharingADeepConcreteValue_ReuseTheExportCheck()
    {
        Result graph = new Result.Atom(1);
        for (var depth = 0; depth < 2048; depth++)
            graph = new Result.ListValue([graph]);

        var completed = new Dictionary<Result, bool>(ReferenceEqualityComparer.Instance);
        Assert.False(Evaluator.ContainsCallReference(graph, completed));

        // Traversal of each new root stops at the previously inspected subgraph.
        var roots = Enumerable.Range(0, 32).Select(_ => new Result.SequenceValue([graph])).ToArray();
        var before = GC.GetAllocatedBytesForCurrentThread();
        foreach (var root in roots)
        {
            Assert.False(Evaluator.ContainsCallReference(root, completed));
        }
        var allocated = GC.GetAllocatedBytesForCurrentThread() - before;
        Assert.True(allocated < 128 * 1024, $"additional roots allocated {allocated} bytes");
    }
}
