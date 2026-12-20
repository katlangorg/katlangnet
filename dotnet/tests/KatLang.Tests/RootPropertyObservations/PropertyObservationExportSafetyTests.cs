using System.Reflection;
using KatLang.Evaluation.Caching;
using static KatLang.Tests.RootPropertyObservations.PropertyObservationTestSupport;

namespace KatLang.Tests.RootPropertyObservations;

/// <summary>
/// The observation snapshot is a NEW way for values to leave a run, so it keeps the run-result
/// boundary (CallReference S1, J4): a published value that contains a call reference anywhere in
/// its sequence/list structure is <see cref="PropertyValueStatus.Withheld"/> — classified by the
/// existing context-free predicate (<see cref="Evaluator.ContainsCallReference(Result, Dictionary{Result, bool})"/>) after the run —
/// and never exposed, while the ordinary outcome is exactly the unobserved run's. The public
/// snapshot types hold nothing but names, spans, counts, statuses, and export-safe values.
///
/// <para>Successful list construction is complete before publication. A reference anywhere in
/// the graph withholds the observation, including when a reader only requests the count.</para>
/// </summary>
public class PropertyObservationExportSafetyTests
{
    private const string Meta = "Square(x) = x * x\nCapture(meta operation) = operation\n";

    public static TheoryData<string, string, string> ReferenceCases => new()
    {
        { "direct", Meta + "R = Capture(Square(5))\nR.Invoke()", "R=<withheld>#1" },
        { "list", Meta + "R = Capture(Square(5))\nL = [R, 1]\nR.Invoke() + count(L)", "R=<withheld>#1; L=<withheld>#1" },
        { "sequence", Meta + "R = Capture(Square(5))\nS = R, 2\ncount(S)", "R=<withheld>#1; S=<withheld>#2" },
        {
            "mixed nesting",
            Meta + "R = Capture(Square(5))\nL = [[R], 1]\nS = (L, R), 2\nM = [S, [L]]\nPlain = [1, [2]]\ncontains(M, 0), contains(Plain, 0)",
            // Publication follows completion of each dependency.
            "R=<withheld>#1; L=<withheld>#1; S=<withheld>#2; M=<withheld>#1; Plain=[1, [2]]#1"
        },
        {
            "shared DAG",
            Meta + "R = Capture(Square(5))\nShared = [R, R]\nA = [Shared, Shared]\nB = [Shared]\ncontains(A, 0), contains(B, 0)",
            "R=<withheld>#1; Shared=<withheld>#1; A=<withheld>#1; B=<withheld>#1"
        },
        { "before failure", Meta + "R = Capture(Square(5))\nOk = 3\nBoom = 1 / 0\nR.Invoke() + Ok + Boom", "R=<withheld>#1; Ok=3#1" },
        { "refused output", Meta + "R = Capture(Square(5))\nR", "R=<withheld>#1" },
    };

    [Theory]
    [MemberData(nameof(ReferenceCases))]
    public async Task CallReferenceValues_AreWithheld_AndTheOrdinaryOutcomeIsUnchanged(string label, string source, string expected)
    {
        _ = label;
        AssertLegal(source);
        var unobserved = KatLangEngine.Run(source);
        var observed = Run(source);
        var observedAsync = await RunAsync(source);

        Assert.Equal(Outcome(unobserved), Outcome(observed));
        Assert.Equal(Outcome(unobserved), Outcome(observedAsync));
        Assert.Equal(expected, Describe(observed));
        Assert.Equal(expected, Describe(observedAsync));

        foreach (var observation in observed.PropertyObservations!)
        {
            if (observation.Status == PropertyValueStatus.Withheld)
            {
                Assert.Null(observation.Value);
                var refused = Assert.Throws<ArgumentException>(() => observed.RenderPropertyValue(observation));
                Assert.Equal("observation", refused.ParamName);
            }
            else
            {
                Assert.NotNull(observation.Value);
                Assert.False(Evaluator.ContainsCallReference(observation.Value, new Dictionary<Result, bool>(ReferenceEqualityComparer.Instance)));
            }
        }
    }

    [Fact]
    public void SnapshotMemo_NeverProvesAStructureCleanThatAFailedScanEntered()
    {
        // Dirty = [[R], 1] is scanned before First = Dirty.first, which IS the inner [R] that the
        // failed scan expanded on its way to R. The unfinished path must be memoized as forbidden,
        // never clean, so First must still be withheld; Clean shares Big with a later dirty root
        // and stays available without hiding that root's reference.
        const string source = Meta + """
            R = Capture(Square(5))
            Big = range(1, 100)
            Clean = [Big, 1]
            Dirty = [[R], 1]
            First = Dirty.first
            Later = [Big, R]
            Whole(x) = if(contains(x, 0), 1, 0)
            count(Clean) + count(Dirty) + count(First) + count(Later) + Whole(Clean) + Whole(Dirty) + Whole(First) + Whole(Later)
            """;

        var result = Run(source);

        Assert.Equal("7", result.ToDisplayString());
        var big = "[" + string.Join(", ", Enumerable.Range(1, 100)) + "]";
        Assert.Equal(
            $"Big={big}#1; Clean=[{big}, 1]#1; R=<withheld>#1; Dirty=<withheld>#1; First=<withheld>#1; Later=<withheld>#1",
            Describe(result));
        var clean = (Result.ListValue)Single(result, "Clean").Value!;
        Assert.Same(Single(result, "Big").Value, clean.Items[0]);
    }

    [Fact]
    public void SnapshotMemo_ReusesForbiddenGraphs_AndCleanPrefixesOfFailedScans()
    {
        var reference = new Result.CallReference(new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []));
        var clean = new Result.ListValue(Enumerable.Range(0, 1000).Select(static n => (Result)new Result.Atom(n)).ToArray());
        var unvisited = new Result.ListValue([new Result.Atom(9)]);
        var dirty = new Result.ListValue([clean, reference, unvisited]);
        var completed = new Dictionary<Result, bool>(ReferenceEqualityComparer.Instance);

        Assert.True(Evaluator.ContainsCallReference(dirty, completed));
        Assert.True(completed[dirty]);
        Assert.False(completed[clean]);
        Assert.False(completed.ContainsKey(unvisited));
        Assert.True(Evaluator.ContainsCallReference(dirty, completed));
        Assert.Equal(2, completed.Count);

        // A different root can reuse both the known forbidden child and the known clean prefix.
        var wrapped = new Result.ListValue([dirty]);
        Assert.True(Evaluator.ContainsCallReference(wrapped, completed));
        Assert.True(completed[wrapped]);
        var anotherDirty = new Result.SequenceValue([clean, reference]);
        Assert.True(Evaluator.ContainsCallReference(anotherDirty, completed));
        Assert.True(completed[anotherDirty]);
        Assert.False(Evaluator.ContainsCallReference(unvisited, completed));
        Assert.False(completed[unvisited]);
    }

    [Fact]
    public void SnapshotMemo_ClassifiesDeepSharedGraphs_WithoutRecursionOrLosingVerdicts()
    {
        const int depth = 2048;
        var reference = new Result.CallReference(new Evaluator.InvocationPlan(Evaluator.EvalCtx.Empty, []));
        var clean = new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]);
        Result graph = reference;
        for (var i = 0; i < depth; i++)
            graph = i % 2 == 0 ? new Result.ListValue([clean, graph]) : new Result.SequenceValue([clean, graph]);
        var completed = new Dictionary<Result, bool>(ReferenceEqualityComparer.Instance);

        Assert.True(Evaluator.ContainsCallReference(graph, completed));
        Assert.Equal(depth + 1, completed.Count);
        Assert.False(completed[clean]);
        Assert.Equal(depth, completed.Values.Count(static containsReference => containsReference));
        Assert.True(Evaluator.ContainsCallReference(graph, completed));
        Assert.False(Evaluator.ContainsCallReference(clean, completed));
    }

    [Fact]
    public void RefusedOutput_StaysTheOrdinaryExportFailure()
    {
        var observed = Run(Meta + "R = Capture(Square(5))\nR");
        var failure = Assert.IsType<RunResult.EvalFailure>(observed);
        Assert.Equal(KatLangErrorCode.TypeMismatch, Assert.Single(failure.Errors).Code);
    }

    [Fact]
    public void PublicSnapshotTypes_HoldOnlyNamesSpansCountsStatusesAndValues()
    {
        // No cache key, context, budget, environment, plan, cell, or sink can be reachable from a
        // snapshot: the fields of its types admit none.
        static IEnumerable<Type> FieldTypes(Type type)
            => type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).Select(static f => f.FieldType);

        Assert.Equal([typeof(PropertyValueObservation[])], FieldTypes(typeof(PropertyObservations)));
        Assert.Equal(
            new[] { typeof(int), typeof(PropertyValueStatus), typeof(Result), typeof(SourceSpan), typeof(string) }.Select(static t => t.FullName).Order(),
            FieldTypes(typeof(PropertyValueObservation)).Select(static t => t.FullName).Order());
    }

    [Fact]
    public void Complete_ReleasesTheRawRecords()
    {
        var parsed = Parser.Parse(Meta + "R = Capture(Square(5))\nL = [R]\nR.Invoke() + count(L)");
        Assert.False(parsed.HasErrors);
        var sink = new RootPropertyObservationSink(parsed.Root);
        var (result, _) = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(parsed.Root),
            zeroArgPropertyResultCache: new RunScopedZeroArgPropertyResultCache(sink));
        Assert.False(result.IsError, result.ToString());

        var records = (System.Collections.ICollection)typeof(RootPropertyObservationSink)
            .GetField("_records", BindingFlags.Instance | BindingFlags.NonPublic)!
            .GetValue(sink)!;
        Assert.Equal(2, records.Count);

        var snapshot = sink.Complete();

        Assert.Empty(records);
        Assert.All(snapshot, o => Assert.Equal(PropertyValueStatus.Withheld, o.Status));
        Assert.All(snapshot, o => Assert.Null(o.Value));
    }

    [Fact]
    public void ReferenceFreeValues_AreSharedNotCopied()
    {
        var result = Assert.IsType<RunResult.Success>(Run("Big = range(1, 1000)\nTwice = [Big, Big]\nBig.count + Twice.count + if(contains(Twice, 0), 1, 0)"));
        var big = Single(result, "Big").Value!;
        var twice = (Result.ListValue)Single(result, "Twice").Value!;

        Assert.Same(big, twice.Items[0]);
        Assert.Same(big, twice.Items[1]);
    }

    // ── Remembered one-level forms: shared, and never followed in a circle ────────────────────

    // An async host operation selects the async evaluator even when the program never calls it.
    private static HostOperations AsyncOperations => new TickLog().Operations(suspending: true);

    // Before publication, a recursive ordinary calculation is re-entrant. It never
    // hands a partial list to the snapshot, even after an unrelated successful row.
    [Theory]
    [InlineData("L = [L]\nL.skip(1)")]
    [InlineData("L = [L]\nL")]
    [InlineData("A = [B]\nB = [A]\nA.skip(1), B.skip(1)")]
    [InlineData("L = [L]\nW = [L]\nL.skip(1), W.skip(1)")]
    [InlineData("L = [L]\nS = L, 1\nL.skip(1), S.count")]
    [InlineData("L = [1 + 1, L]\nL.skip(2)")]
    [InlineData("A = [B]\nB = [C]\nC = [A]\nA.skip(1), B.skip(1), C.skip(1)")]
    public async Task ReentryPublishesNoPartialValue(string source)
    {
        AssertLegal(source, null);
        var limits = new EvaluationLimits { MaxDepth = 32 };
        var options = new RunOptions { EvaluationLimits = limits, ObservePropertyValues = true };
        var ordinary = KatLangEngine.Run(source, new RunOptions { EvaluationLimits = limits });
        var sync = KatLangEngine.Run(source, options);
        var twin = await KatLangEngine.RunAsync(source, new RunOptions
        {
            EvaluationLimits = limits,
            ObservePropertyValues = true,
            HostOperations = AsyncOperations,
        });
        foreach (var result in new[] { sync, twin })
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(result);
            Assert.Equal(KatLangErrorCode.EvaluationDepthExceeded, Assert.Single(failure.Errors).Code);
            Assert.Equal(Outcome(ordinary), Outcome(result));
            Assert.Empty(result.PropertyObservations!);
        }
    }

    [Fact]
    public async Task ASharedChildReachedTwiceThroughOneLevelForms_IsAvailable_AndStaysShared()
    {
        const string source = "Leaf = [1 + 1, 3]\nC = [Leaf]\nP = [C, C]\nLeaf.sum, C.skip(1), P.skip(2)";
        var observed = Run(source);
        var observedAsync = await RunAsync(source, AsyncOperations);

        foreach (var result in new[] { observed, observedAsync })
        {
            Assert.Equal("5\n[]\n[]", Assert.IsType<RunResult.Success>(result).ToDisplayString().ReplaceLineEndings("\n"));
            Assert.Equal("Leaf=[2, 3]#1; C=[[2, 3]]#1; P=[[[2, 3]], [[2, 3]]]#1", Describe(result));
            var parent = Single(result, "P");
            Assert.Equal(PropertyValueStatus.Available, parent.Status);

            var positions = Assert.IsType<Result.ListValue>(parent.Value).Items;
            Assert.Equal(2, positions.Count);
            Assert.Same(positions[0], positions[1]);
            var leaf = Assert.Single(Assert.IsType<Result.ListValue>(positions[0]).Items);
            Assert.Same(Single(result, "Leaf").Value, leaf);
        }
    }

    /// <summary>
    /// A diamond of one-level forms: <c>D</c> is reached through <c>A</c> and through <c>B</c>. Its
    /// frame has completed — it is off the active path and in the completed memo — when the second
    /// parent reaches it, so sharing is never mistaken for a cycle.
    /// </summary>
    [Fact]
    public async Task AChildSharedByTwoParents_IsNotMistakenForACycle()
    {
        const string source = "D = [1 + 1]\nA = [D]\nB = [D]\nP = [A, B]\nD.sum, A.skip(1), B.skip(1), P.skip(2)";
        var observed = Run(source);
        var observedAsync = await RunAsync(source, AsyncOperations);

        foreach (var result in new[] { observed, observedAsync })
        {
            Assert.Equal("D=[2]#1; A=[[2]]#1; B=[[2]]#1; P=[[[2]], [[2]]]#1", Describe(result));
            var top = Assert.IsType<Result.ListValue>(Single(result, "P").Value).Items;
            var throughA = Assert.IsType<Result.ListValue>(top[0]).Items[0];
            var throughB = Assert.IsType<Result.ListValue>(top[1]).Items[0];
            Assert.Same(throughA, throughB);
            Assert.Same(Single(result, "D").Value, throughA);
        }
    }

    [Fact]
    public async Task FirstFailure_LeavesEarlierPublicationsVisible()
    {
        const string source = "First = [1 + 1, 3]\nL = [1 / 0]\nLast = [4 + 1]\nFirst.sum, L.skip(1), Last.sum";
        var ordinary = KatLangEngine.Run(source);
        foreach (var result in new[] { Run(source), await RunAsync(source, AsyncOperations) })
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(result);
            Assert.Equal(KatLangErrorCode.DivisionByZero, Assert.Single(failure.Errors).Code);
            Assert.Equal(Outcome(ordinary), Outcome(result));
            Assert.Equal("First=[2, 3]#1", Describe(result));
        }
    }
}
