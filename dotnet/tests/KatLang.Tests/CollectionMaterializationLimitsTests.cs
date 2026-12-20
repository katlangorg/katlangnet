using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Deterministic collection materialization limits: the always-active per-collection
/// item ceiling (host-process safety) and the optional cumulative per-run budget.
///
/// <para>Boundary assertions configure explicit small limits so every assertion is exact
/// and platform-independent. The one test that uses the default ceiling asserts only
/// that the established <c>range(1, 10000000)</c> reproducer is rejected — not how long
/// it takes.</para>
/// </summary>
public class CollectionMaterializationLimitsTests
{
    private static EvalResult<Result> Eval(string source, EvaluationLimits? limits = null)
        => Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root), limits);

    private static EvalError ErrorOf(string source, EvaluationLimits? limits = null)
    {
        var result = Eval(source, limits);
        if (!result.IsError)
            Assert.Fail($"expected a structured error, got {result.Value}");
        return result.Error;
    }

    private static EvaluationLimits Items(int maxCollectionItems) => new() { MaxCollectionItems = maxCollectionItems };

    private static EvaluationLimits Total(long maxMaterializedItems) => new() { MaxMaterializedItems = maxMaterializedItems };

    private static EvaluationLimits Chars(long maxMaterializedStringChars) => new() { MaxMaterializedStringChars = maxMaterializedStringChars };

    private static (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) Observe(
        string source,
        EvaluationLimits? limits = null,
        bool optimized = true)
        => Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root),
            limits,
            enableOptimizations: optimized);

    // ── Configuration and validation ─────────────────────────────────────────

    [Theory]
    [InlineData(0)]
    [InlineData(-1)]
    [InlineData(int.MinValue)]
    public void MaxCollectionItems_ZeroOrNegative_Throws(int value)
        => Assert.Throws<ArgumentOutOfRangeException>(() => new EvaluationLimits { MaxCollectionItems = value });

    [Theory]
    [InlineData(0L)]
    [InlineData(-1L)]
    public void MaxMaterializedItems_ZeroOrNegative_Throws(long value)
        => Assert.Throws<ArgumentOutOfRangeException>(() => new EvaluationLimits { MaxMaterializedItems = value });

    [Fact]
    public void MaxCollectionItems_AboveSupportedMaximum_IsClampedDown()
    {
        Assert.Equal(
            EvaluationLimits.MaxSupportedCollectionItems,
            new EvaluationLimits { MaxCollectionItems = int.MaxValue }.EffectiveMaxCollectionItems);
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, EvaluationLimits.Default.EffectiveMaxCollectionItems);
        Assert.Equal(16, new EvaluationLimits { MaxCollectionItems = 16 }.EffectiveMaxCollectionItems);
    }

    [Fact]
    public void Defaults_AreCollectionCeilingAndNoCumulativeBudget()
    {
        Assert.Null(EvaluationLimits.Default.MaxCollectionItems);
        Assert.Null(EvaluationLimits.Default.MaxMaterializedItems);
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, EvaluationBudget.Create(null).MaxCollectionItems);
        Assert.Equal(0, EvaluationBudget.Create(null).MaterializedItems);
    }

    // ── The established reproducer ───────────────────────────────────────────

    [Fact]
    public void GiantRange_IsRejectedUnderDefaultLimits()
    {
        var error = ErrorOf("range(1, 10000000).count");
        var limit = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(error);
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, limit.Limit);
        Assert.Equal(10_000_000L, limit.Requested);
    }

    [Fact]
    public void GiantRange_IsRejectedThroughEveryEngineSurface()
    {
        const string source = "range(1, 10000000).count";
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(source));
        Assert.Contains("Collection size limit", KatLangEngine.Run(source).ToDisplayString());
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
            Evaluator.RunFlat(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root)).Error);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
            Evaluator.RunCounted(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root), UncachedZeroArgPropertyResultCache.Instance).Error);
    }

    // ── Range: exact boundary and bounds handling ────────────────────────────

    [Fact]
    public void Range_ExactlyAtLimit_Succeeds()
        => Assert.False(Eval("range(1, 10).count", Items(10)).IsError);

    [Fact]
    public void Range_OneOverLimit_ReportsRequestedCount()
    {
        var limit = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf("range(1, 11).count", Items(10)));
        Assert.Equal(10, limit.Limit);
        Assert.Equal(11L, limit.Requested);
    }

    [Fact]
    public void Range_SingleItem_NeedsOneSlot()
    {
        Assert.False(Eval("range(5, 5).count", Items(1)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf("range(5, 6).count", Items(1)));
    }

    [Fact]
    public void Range_DescendingBounds_ChargeTheSameCardinality()
    {
        // Inclusive bounds always yield at least one element, in either direction.
        Assert.False(Eval("range(10, 1).count", Items(10)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf("range(11, 1).count", Items(10)));
    }

    [Fact]
    public void Range_EnormousBounds_AreRejectedWithoutOverflow()
    {
        // Cardinality is computed from the bounds with a saturating conversion, so an
        // absurd span is rejected rather than wrapping into a small count.
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
            ErrorOf("range(-100000000000000000000, 100000000000000000000).count"));
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf("range(0, 99999999999999999999).count"));
    }

    // ── Collection builtins charge their true output count ───────────────────

    [Theory]
    [InlineData("range(1, 6).map(Double).count\nDouble(x) = x * 2")]
    [InlineData("range(1, 6).order.count")]
    [InlineData("range(1, 6).orderDesc.count")]
    [InlineData("range(1, 6).distinct.count")]
    public void CollectionBuiltins_ProducingSixItems_NeedSixSlots(string source)
    {
        Assert.False(Eval(source, Items(6)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf(source, Items(5)));
    }

    [Fact]
    public void TakeAndSkip_ChargeTheirBoundedOutput_NotTheirInput()
    {
        // take(6, 2) keeps 2 items, so a 2-slot limit is enough even though the input
        // needed 6 — the limit is per collection, and `range` already paid for its own.
        Assert.False(Eval("Values = range(1, 6)\nValues.take(2).count", Items(6)).IsError);
        Assert.False(Eval("Values = range(1, 6)\nValues.skip(4).count", Items(6)).IsError);
    }

    [Fact]
    public void Filter_ChargesTheKeptCount()
    {
        const string source = "Big(x) = x > 3\nrange(1, 6).filter(Big).count";
        Assert.False(Eval(source, Items(6)).IsError);          // input needs 6, kept needs 3
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf(source, Items(5)));
    }

    /// <summary>
    /// The generic <c>filter</c> records its kept positions in 64-bit words and builds the exact
    /// list from them, and <c>map</c> hands over the array it filled (November 2026,
    /// implementation-only). The reserved count is computed from those words, so it must stay the
    /// TRUE kept count past one word: the whole run then materializes exactly the source plus the
    /// result, a cumulative budget of that total admits it and one item less refuses it, and the
    /// list holds the kept items in source order. Both routes, the synchronous generic one and the
    /// asynchronous twin, are checked against each other.
    /// </summary>
    [Theory]
    [InlineData("Keep(x) = x mod 3 == 1\nrange(1, 200).filter(Keep)", 200, 1, 199, 3)]
    [InlineData("Keep(x) = x > 0\nrange(1, 128).filter(Keep)", 128, 1, 128, 1)]
    [InlineData("Keep(x) = x mod 64 == 0\nrange(1, 200).filter(Keep)", 200, 64, 192, 64)]
    [InlineData("Keep(x) = x > 500\nrange(1, 200).filter(Keep)", 200, 1, 0, 1)]
    [InlineData("Triple(x) = x * 3\nrange(1, 130).map(Triple)", 130, 3, 390, 3)]
    public async Task GenericFilterAndMap_ListTheResultInOrder_AndReserveItsTrueCount(
        string source, int sourceCount, int first, int last, int step)
    {
        var expectedItems = first > last
            ? []
            : Enumerable.Range(0, ((last - first) / step) + 1).Select(i => first + (i * step)).ToArray();
        var expected = new Result.ListValue(expectedItems.Select(static value => (Result)new Result.Atom(value)));
        var exactTotal = sourceCount + expectedItems.Length;
        var ast = AsyncEvaluationHarness.Ast(source);

        foreach (var limits in new[] { null, Total(exactTotal), Total(exactTotal - 1) })
        {
            var (sync, syncBudget) = Evaluator.RunCountedObserved(ast, limits, enableOptimizations: false);
            var (twin, twinBudget) = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
                ast, limits, zeroArgPropertyResultCache: new PassThroughAsyncZeroArgPropertyResultCache()));

            Assert.Equal(AsyncEvaluationHarness.NeutralOf(sync), AsyncEvaluationHarness.NeutralOf(twin));
            Assert.Equal(syncBudget.MaterializedItems, twinBudget.MaterializedItems);
            if (limits?.MaxMaterializedItems < exactTotal)
            {
                Assert.IsType<EvalError.MaterializationLimitExceeded>(sync.Error);
                Assert.IsType<EvalError.MaterializationLimitExceeded>(twin.Error);
                continue;
            }

            Assert.False(sync.IsError, sync.IsError ? sync.Error.ToString() : null);
            Assert.Equal(expected, sync.Value.Value, Result.ValueComparer);
            Assert.Equal(expected, twin.Value.Value, Result.ValueComparer);
            Assert.Equal(exactTotal, syncBudget.MaterializedItems);
        }
    }

    /// <summary>
    /// <c>take</c>, <c>skip</c>, <c>distinct</c>, <c>order</c>, <c>orderDesc</c> and <c>atoms</c> reserve
    /// their exact result count and fill one array that becomes the list (November 2026,
    /// implementation-only): the list holds the same items in the same order (a prefix or suffix copied
    /// item by item, a whole collection in bulk, first occurrences past one 64-item word, the stable sort
    /// and its exact reverse), the whole run materializes exactly the source plus the result (plus the
    /// mapped list feeding <c>distinct</c>), and a cumulative budget of that total admits it while one item
    /// less refuses it, on the synchronous generic route and on the asynchronous twin alike.
    /// </summary>
    [Theory]
    [InlineData("range(1, 200).take(130)", 200, "1..130")]
    [InlineData("range(1, 200).take(500)", 200, "1..200")]
    [InlineData("range(1, 200).take(0)", 200, "")]
    [InlineData("range(1, 200).skip(70)", 200, "71..200")]
    [InlineData("range(1, 200).skip(0)", 200, "1..200")]
    [InlineData("range(1, 200).skip(300)", 200, "")]
    [InlineData("range(200, 1).order", 200, "1..200")]
    [InlineData("range(1, 200).orderDesc", 200, "200..1")]
    [InlineData("[8, 1, 5].order", 3, "1,5,8")]
    [InlineData("[8, 1, 5].orderDesc", 3, "8,5,1")]
    [InlineData("Mod(x) = x mod 70\nrange(1, 200).map(Mod).distinct", 400, "1..69,0")]
    [InlineData("atoms([range(1, 70), (range(71, 130))])", 132, "1..130")]
    public async Task ExactListBuilders_ListTheResultInOrder_AndReserveItsTrueCount(string source, int sourceCount, string expectedItems)
    {
        var expectedValues = expectedItems.Length == 0
            ? []
            : expectedItems.Split(',').SelectMany(static part =>
            {
                var bounds = part.Split("..");
                var from = int.Parse(bounds[0], System.Globalization.CultureInfo.InvariantCulture);
                var to = int.Parse(bounds[^1], System.Globalization.CultureInfo.InvariantCulture);
                return from <= to ? Enumerable.Range(from, to - from + 1) : Enumerable.Range(to, from - to + 1).Reverse();
            }).ToArray();
        var expected = new Result.ListValue(expectedValues.Select(static value => (Result)new Result.Atom(value)));
        var exactTotal = sourceCount + expectedValues.Length;
        var ast = AsyncEvaluationHarness.Ast(source);

        foreach (var limits in new[] { null, Total(exactTotal), Total(exactTotal - 1) })
        {
            var (sync, syncBudget) = Evaluator.RunCountedObserved(ast, limits, enableOptimizations: false);
            var (twin, twinBudget) = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
                ast, limits, zeroArgPropertyResultCache: new PassThroughAsyncZeroArgPropertyResultCache()));

            Assert.Equal(AsyncEvaluationHarness.NeutralOf(sync), AsyncEvaluationHarness.NeutralOf(twin));
            Assert.Equal(syncBudget.MaterializedItems, twinBudget.MaterializedItems);
            Assert.Equal(syncBudget.ConsumedSteps, twinBudget.ConsumedSteps);
            if (limits?.MaxMaterializedItems < exactTotal)
            {
                Assert.IsType<EvalError.MaterializationLimitExceeded>(sync.Error);
                Assert.IsType<EvalError.MaterializationLimitExceeded>(twin.Error);
                continue;
            }

            Assert.False(sync.IsError, sync.IsError ? sync.Error.ToString() : null);
            Assert.Equal(expected, sync.Value.Value, Result.ValueComparer);
            Assert.Equal(expected, twin.Value.Value, Result.ValueComparer);
            Assert.Equal(exactTotal, syncBudget.MaterializedItems);
        }
    }

    // ── atoms: the one expanding producer ────────────────────────────────────

    [Fact]
    public void Atoms_FlatteningWithinLimit_Succeeds()
        => Assert.False(Eval("[1, [2, 3], 4].atoms.count", Items(4)).IsError);

    [Fact]
    public void Atoms_ExpandingBeyondItsInput_IsBounded()
    {
        // Nesting a value inside itself doubles the atom count while adding only two item
        // slots, so `atoms` can vastly exceed every collection it traverses. The traversal
        // itself must stop, not merely the result construction.
        const string source =
            "A = [1, 2]\nB = [A, A]\nC = [B, B]\nD = [C, C]\nE = [D, D]\nE.atoms.count";
        Assert.False(Eval(source, Items(32)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf(source, Items(31)));
    }

    // ── Literals, capture, spread ────────────────────────────────────────────

    [Theory]
    [InlineData("[1 / 0, 2]", 2, 0, 0)]
    [InlineData("[tick(), 2], tick()", 2, 0, 0)]
    [InlineData("[tick(), [tick()]*, tick(), tick()], tick()", 4, 4, 1)]
    [InlineData("[[tick()]*, [tick()]*, [tick()]*], tick()", 3, 3, 3)]
    public void LiteralAdmission_ReportsFullWidthAndStopsAtTheRefusal(
        string source, int requested, int ticks, int charges)
    {
        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = Observe(source, Items(1), optimized);
            var failure = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(result.Error.UnwrapContext());
            Assert.Equal(1, failure.Limit);
            Assert.Equal(requested, failure.Requested);
            Assert.Equal(ticks, budget.TickCount);
            Assert.Equal(charges, budget.MaterializedItems);
        }
    }

    [Theory]
    [InlineData("Tail() = [2]\n[1 / 0, Tail()*]", "DivisionByZero", "")]
    [InlineData("Tail() = [trace(2)]\n[1 / 0, Tail()*]", "DivisionByZero", "")]
    [InlineData("Bad() = [1 / 0]\n[[trace(1)]*, [trace(2)]*, Bad()*, trace(3)]", "DivisionByZero", "trace(1),trace(2)")]
    [InlineData("[[trace(1)]*, [trace(2)]*, trace(3)], trace(4)", "CollectionSizeLimitExceeded", "trace(1),trace(2),trace(3)")]
    [InlineData("[1 / 0, trace(1)]", "CollectionSizeLimitExceeded", "")]
    [InlineData("Capture(meta op) = op\nPack(*items) = 0\nR = Capture(Pack(1, trace(2), 1 / 0))\na, *r = R.Arguments\nr", "CollectionSizeLimitExceeded", "")]
    public async Task FormationFailureWinsUntilARefusalIsTerminal(string source, string code, string trace)
    {
        var result = await SixRouteAgreement.OnEveryRouteAsync(source, limits: Items(1));
        Assert.Equal("err", result.Kind);
        Assert.StartsWith(code + ":", Assert.Single(result.Errors));
        Assert.Equal(trace, string.Join(",", result.HostCalls));
    }

    [Theory]
    [InlineData("a", 0, 1)]
    [InlineData("count(r)", 2, 2)]
    [InlineData("count(r) + count(r)", 2, 2)]
    public void OnlyTheDemandedViewTargetsSpendTheBudget(string output, int charges, int ticks)
    {
        const string source = "Capture(meta op) = op\nPack(*xs) = 0\nR = Capture(Pack(tick(), tick(), tick()))\na, *r = R.Arguments\n";
        var (result, budget) = Observe(source + output, Total(2));
        Assert.True(result.IsOk);
        Assert.Equal(ticks, budget.TickCount);
        Assert.Equal(charges, budget.MaterializedItems);
    }

    [Theory]
    [InlineData("[1, 2].map{trace(x) / 0}.count", 3, "MaterializationLimitExceeded", "")]
    [InlineData("[1, 2].map{trace(x) / 0}.count", 4, "DivisionByZero", "trace(1)")]
    [InlineData("[1, 2].filter{trace(x) > 0}.count", 3, "MaterializationLimitExceeded", "trace(1),trace(2)")]
    [InlineData("[1, 2].filter{1 / (trace(x) - 2) > 0}.count", 2, "DivisionByZero", "trace(1),trace(2)")]
    public async Task OnlyAKnownWidthStageReservesBeforeCalling(string source, int limit, string code, string trace)
    {
        var observed = await SixRouteAgreement.OnEveryRouteAsync(source, limits: Total(limit));
        Assert.Equal("err", observed.Kind);
        Assert.StartsWith(code + ":", Assert.Single(observed.Errors));
        Assert.Equal(trace, string.Join(",", observed.HostCalls));
    }

    [Theory]
    [InlineData(2, 0, 0)]
    [InlineData(3, 3, 0)]
    [InlineData(4, 3, 0)]
    [InlineData(5, 5, 0)]
    [InlineData(6, 5, 0)]
    [InlineData(7, 7, 2)]
    public void FilterThenMap_ChargesThreeTwoAndTwo(int limit, int charges, int count)
    {
        const string source = "[1, 2, 3].filter{x > 1}.map{x + 1}.count";
        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = Observe(source, Total(limit), optimized);
            if (count == 0)
                Assert.IsType<EvalError.MaterializationLimitExceeded>(result.Error.UnwrapContext());
            else
                Assert.Equal(new Result.Atom(count), result.Value.Value);
            Assert.Equal(charges, budget.MaterializedItems);
        }
    }

    [Fact]
    public void ListLiteral_ChargesItsElementSlots()
    {
        Assert.False(Eval("[1, 2, 3].count", Items(3)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf("[1, 2, 3, 4].count", Items(3)));
    }

    [Fact]
    public void ListLiteralWithSpread_ChargesTheExpandedSlots()
    {
        const string source = "Values = [1, 2, 3]\n[Values*, Values*].count";
        Assert.False(Eval(source, Items(6)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf(source, Items(5)));
    }

    [Fact]
    public void SequenceCaptureWithSpread_IsBounded()
    {
        // `(A*, A*)` doubles a captured sequence value; without charging capture this
        // is an unbounded growth path that never touches a collection builtin.
        const string source = "A = (1, 2, 3)\nB = (A*, A*)\nB.count";
        Assert.False(Eval(source, Items(6)).IsError);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(ErrorOf(source, Items(5)));
    }

    [Fact]
    public void OrdinaryFlatVariadic_IsCheckedBeforeItsExactListIsCreated()
    {
        const string source = "F(*items) = items\nF(1, 2, 3, 4)";
        var failed = Observe(source, Items(3));
        var error = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(failed.Result.Error);
        Assert.Equal(4, error.Requested);
        Assert.Equal(0, failed.Budget.MaterializedItems);

        var exact = Observe(source, Total(4));
        Assert.False(exact.Result.IsError);
        Assert.Equal(4, exact.Budget.MaterializedItems);
    }

    [Fact]
    public void CollectingBinding_DefaultHardCeilingRejectsDoubledMaximumRange()
    {
        const string source =
            "A = range(1, 100000)\n" +
            "F(*items) = items.count\n" +
            "F(A*, A*)";

        var observed = Observe(source);
        var error = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(observed.Result.Error);
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, error.Limit);
        Assert.Equal(2L * EvaluationLimits.MaxSupportedCollectionItems, error.Requested);
        // The range and the two explicit caller-side spreads each create one checked
        // 100,000-slot sequence/list value. The rejected 200,000-item collected list itself
        // is not charged because its reservation fails before construction.
        Assert.Equal(3L * EvaluationLimits.MaxSupportedCollectionItems, observed.Budget.MaterializedItems);
    }

    [Theory]
    [InlineData("F((head, *tail)) = tail\nF((1, 2, 3))", 5)]
    [InlineData("x, *tail = [1, 2, 3, 4]\ntail.count", 7)]
    [InlineData("Collect(*items) = items\nRows = [1, 2]\nRows.map(Collect)", 6)]
    [InlineData("Collect(*items) = items\nRows = [1, 2]\nRows.reduce(Collect, 0)", 6)]
    public void EveryCollectingBindingShape_ChargesItsExactPersistentList(string source, long expectedItems)
    {
        var observed = Observe(source, Total(expectedItems));
        Assert.False(observed.Result.IsError);
        Assert.Equal(expectedItems, observed.Budget.MaterializedItems);

        Assert.IsType<EvalError.MaterializationLimitExceeded>(
            Observe(source, Total(expectedItems - 1)).Result.Error);
    }

    public static TheoryData<string> MultiSlotLoopSources => new()
    {
        "Step(a, b) = a, b\nStep(1, 2).repeat(0)",
        "Step(a, b) = a + 1, b + 1\nStep(1, 2).repeat(3)",
        "Step(a, b) = a + 1, b + 1, a < 2\nStep(0, 2).while",
    };

    [Theory]
    [MemberData(nameof(MultiSlotLoopSources))]
    public void GenericAndOptimizedLoops_ChargeOnlyTheirFinalPersistentState(string source)
    {
        foreach (var optimized in new[] { false, true })
        {
            var exact = Observe(source, Total(2), optimized);
            Assert.False(exact.Result.IsError);
            Assert.Equal(2, exact.Budget.MaterializedItems);

            Assert.IsType<EvalError.MaterializationLimitExceeded>(
                Observe(source, Total(1), optimized).Result.Error);
            Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
                Observe(source, Items(1), optimized).Result.Error);
        }

        if (!source.Contains("repeat(0", StringComparison.Ordinal))
        {
            var diagnostics = new LoopOptimizationDiagnostics();
            var result = Evaluator.Run(
                new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root),
                new RunScopedZeroArgPropertyResultCache(),
                enableLoopOptimization: true,
                diagnostics,
                Total(2));
            Assert.False(result.IsError);
            Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);
        }
    }

    [Fact]
    public void GenericAndOptimizedLoops_ChargeEveryFreshTempCallString()
    {
        // The CUMULATIVE string counterpart of the test above. `T()` is an explicit call:
        // a call bypasses the zero-argument property cache (`A` versus `A()`), so the ten
        // code units are materialized on EVERY call — twice per iteration over 200
        // iterations — and the cumulative string boundary is exactly 4000 on both
        // strategies. The planned loop used to compile `T()` to its memoized per-iteration
        // slot and stopped at 2000, so a configured MaxMaterializedStringChars between the
        // two decided the verdict by execution strategy.
        const string source = "Step = {\n    T = 'xxxxxxxxxx'\n    n + if(T() == T(), 1, 0)\n}\nStep(0).repeat(200)";

        foreach (var optimized in new[] { false, true })
        {
            var exact = Observe(source, Chars(4000), optimized);
            Assert.False(exact.Result.IsError, $"optimized={optimized}: {(exact.Result.IsError ? exact.Result.Error : null)}");
            Assert.Equal(4000, exact.Budget.MaterializedStringChars);
            Assert.Equal(200m, Assert.IsType<Result.Atom>(exact.Result.Value.Value).Value);

            Assert.IsType<EvalError.StringMaterializationLimitExceeded>(
                Observe(source, Chars(3999), optimized).Result.Error);
        }

        // The optimized side really ran the planned loop with `T()` planned as a fresh
        // temp CALL — a configured cumulative string budget preserves both the
        // loop and sequence strategies and charges their logical string construction.
        var diagnostics = new LoopOptimizationDiagnostics();
        var observed = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root),
            Chars(4000),
            enableOptimizations: true,
            loopDiagnostics: diagnostics);
        Assert.False(observed.Result.IsError);
        var snapshot = diagnostics.GetSnapshot();
        Assert.Equal(1, snapshot.OptimizedLoopHits);
        Assert.Equal(0, snapshot.PlannedExpressionFallbacks);
        Assert.Equal(0, snapshot.GenericExpressionEvaluationsInsideOptimizedLoops);
        var plan = Assert.Single(snapshot.LoopPlans);
        var output = Assert.Single(plan.Expressions);
        Assert.Equal("Add(StateSlot(n), If(Equal(TempCall(T), TempCall(T)), Const(1), Const(0)))", output.PlanSummary);
    }

    [Fact]
    public void DirectNestedSpreads_ChargeEveryRealSequenceRecapture()
    {
        const string oneLayer = "A = (1, 2, 3)\nA*, 0";
        const string twoLayers = "A = (1, 2, 3)\nA**, 0";

        var one = Observe(oneLayer, Total(10));
        var two = Observe(twoLayers, Total(13));
        Assert.False(one.Result.IsError);
        Assert.False(two.Result.IsError);
        Assert.Equal(10, one.Budget.MaterializedItems);
        Assert.Equal(13, two.Budget.MaterializedItems);
        Assert.IsType<EvalError.MaterializationLimitExceeded>(Observe(twoLayers, Total(12)).Result.Error);
    }

    [Fact]
    public void NestedCollections_ChargeOuterSlotsSeparatelyFromInnerOnes()
    {
        // [[1, 2], [3, 4]] is three collections: two inner pairs and one outer pair.
        // The per-collection ceiling therefore only has to admit 2, not 4.
        Assert.False(Eval("[[1, 2], [3, 4]].count", Items(2)).IsError);
    }

    // ── Cumulative materialization budget ────────────────────────────────────

    [Fact]
    public void CumulativeBudget_ExactBoundary()
    {
        // One materialized range of ten items costs exactly ten slots.
        Assert.False(Eval("range(1, 10)", Total(10)).IsError);
        Assert.IsType<EvalError.MaterializationLimitExceeded>(ErrorOf("range(1, 10)", Total(9)));
    }

    [Fact]
    public void CumulativeBudget_SeveralIndividuallyLegalCollections_ExceedTheRunTotal()
    {
        // Each range is comfortably within the per-collection ceiling; together they are
        // not within the run total. This is the case a per-collection limit cannot catch.
        const string one = "range(1, 10)";
        const string three = "range(1, 10), range(1, 10), range(1, 10)";

        Assert.False(Eval(one, Total(10)).IsError);
        Assert.IsType<EvalError.MaterializationLimitExceeded>(ErrorOf(three, Total(10)));
        Assert.False(Eval(three, Total(1_000)).IsError);
    }

    [Fact]
    public void CumulativeBudget_CachedPropertyReuse_DoesNotRepayExistingSlots()
    {
        // `Values` read in VALUE position (the body of the receiver property `V`) is
        // materialized once and then served from the zero-argument property cache, so
        // later reads do not re-charge the slots it already created. Rebuilding an equal
        // collection each time does, and runs out of the same budget.
        Assert.False(Eval(
            "Values = range(1, 10)\nV = Values\nV.count + V.count + V.count + V.count",
            Total(30)).IsError);

        Assert.IsType<EvalError.MaterializationLimitExceeded>(ErrorOf(
            "range(1, 10).count + range(1, 10).count + range(1, 10).count + range(1, 10).count",
            Total(30)));

        // A named receiver of a collection builtin is the builtin's ordinary written
        // argument (dot-call passes a value), and a builtin argument that names a property
        // READS it through the same cache — how a property value is consumed does not affect
        // caching — so `Values.count`, `count(Values)`, and the redundantly grouped spellings
        // (parentheses group syntax) all materialize the range once and fit the same budget.
        foreach (var source in new[]
        {
            "Values = range(1, 10)\nValues.count + Values.count + Values.count + Values.count",
            "Values = range(1, 10)\ncount(Values) + count(Values) + count(Values) + count(Values)",
            "Values = range(1, 10)\n(Values).count + (Values).count + (Values).count + (Values).count",
            "Values = range(1, 10)\ncount((Values)) + count((Values)) + count((Values)) + count((Values))",
        })
        {
            var result = Eval(source, Total(30));
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        }
    }

    // Range, map, and each two-item callback result are charged even for count.
    [Fact]
    public void CumulativeBudget_IsSharedByNestedCallbacks()
    {
        Assert.IsType<EvalError.MaterializationLimitExceeded>(
            ErrorOf("Wrap(x) = [x, x]\natoms(range(1, 10).map(Wrap)).count", Total(25)));
        const string counted = "Wrap(x) = [x, x]\nrange(1, 10).map(Wrap).count";
        Assert.IsType<EvalError.MaterializationLimitExceeded>(ErrorOf(counted, Total(25)));
        Assert.IsType<EvalError.MaterializationLimitExceeded>(ErrorOf(counted, Total(39)));
        Assert.True(Eval(counted, Total(40)).IsOk);
    }

    // ── Strategy independence of the cumulative budget ───────────────────────

    [Theory]
    [InlineData("range(1, 100000).filter({x > 0}).count")]
    [InlineData("range(1, 100000).count")]
    [InlineData("range(1, 100000).sum")]
    [InlineData("D(x) = x\nrange(1, 100000).map(D).count")]
    public void MaterializationVerdict_IsIndependentOfAnUnrelatedStepBudget(string source)
    {
        // Every strategy reserves the same logical collections. An unrelated,
        // non-binding step budget cannot change the materialization verdict.
        var alone = Eval(source, new EvaluationLimits { MaxMaterializedItems = 10 });
        var withSteps = Eval(source, new EvaluationLimits { MaxMaterializedItems = 10, MaxSteps = 100_000_000 });

        Assert.True(alone.IsError, $"expected the cumulative limit to bound `{source}`");
        Assert.True(withSteps.IsError);
        Assert.Equal(alone.Error.GetType(), withSteps.Error.GetType());
    }

    [Fact]
    public void FailedReservation_DoesNotCorruptTheRunTotal()
    {
        // The over-limit collection is rejected before any counter moves, so an earlier
        // failure can never make a later legal program behave differently.
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxCollectionItems = 10, MaxMaterializedItems = 10 });
        Assert.Null(budget.TryReserveCollection(4));
        var terminal = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(budget.TryReserveCollection(11));
        Assert.Same(terminal, budget.TryReserveCollection(7));
        Assert.Same(terminal, budget.TryReserveCollection(6));
        Assert.Equal(4, budget.MaterializedItems);
        Assert.Same(terminal, budget.TryChargeStep());
        var independent = EvaluationBudget.Create(new EvaluationLimits { MaxCollectionItems = 10, MaxMaterializedItems = 10 });
        Assert.Null(independent.TryReserveCollection(4));
        Assert.Null(independent.TryReserveCollection(6));
        Assert.Equal(10, independent.MaterializedItems);
    }

    // ── Optimizer parity ─────────────────────────────────────────────────────

    private static EvalResult<Result> EvalWithOptimizations(string source, EvaluationLimits limits, bool optimized)
        => Evaluator.Run(
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root),
            UncachedZeroArgPropertyResultCache.Instance,
            enableLoopOptimization: optimized,
            loopDiagnostics: null,
            enableSequencePipelineOptimization: optimized,
            sequenceDiagnostics: null,
            limits);

    [Theory]
    [InlineData("range(1, 10).count")]
    [InlineData("range(1, 10).sum")]
    [InlineData("Big(x) = x > 3\nrange(1, 10).filter(Big).count")]
    public void OptimizedAndGenericPaths_AgreeBelowTheLimit(string source)
    {
        var optimized = EvalWithOptimizations(source, Items(10), optimized: true);
        var generic = EvalWithOptimizations(source, Items(10), optimized: false);

        Assert.False(optimized.IsError);
        Assert.False(generic.IsError);
        Assert.Equal(generic.Value, optimized.Value, Result.ValueComparer);
    }

    [Theory]
    [InlineData("range(1, 11).count")]
    [InlineData("range(1, 11).sum")]
    [InlineData("Big(x) = x > 3\nrange(1, 11).filter(Big).count")]
    public void OptimizedAndGenericPaths_ProduceTheSameErrorOneOverTheLimit(string source)
    {
        // A fused pipeline never materializes the range, but it must still reject exactly
        // what the generic path rejects: the source asked for the collection either way.
        var optimized = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
            EvalWithOptimizations(source, Items(10), optimized: true).Error);
        var generic = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(
            EvalWithOptimizations(source, Items(10), optimized: false).Error);

        Assert.Equal(generic.Limit, optimized.Limit);
        Assert.Equal(generic.Requested, optimized.Requested);
    }

    [Fact]
    public void ConfiguredCumulativeBudget_KeepsFusionAndItsLogicalReservations()
    {
        // Fusion reserves its logical source and kept list at the generic boundaries,
        // even though it does not allocate those lists.
        const string source = "Big(x) = x > 3\nrange(1, 100).filter(Big).count";
        Assert.IsType<EvalError.MaterializationLimitExceeded>(
            EvalWithOptimizations(source, Total(1), optimized: true).Error);
        Assert.IsType<EvalError.MaterializationLimitExceeded>(
            EvalWithOptimizations(source, Total(1), optimized: false).Error);

        var diagnostics = new KatLang.Optimizations.Sequences.SequencePipelineDiagnostics();
        var observed = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root), Total(200),
            enableOptimizations: true, sequenceDiagnostics: diagnostics);
        Assert.False(observed.Result.IsError);
        Assert.Equal(1, diagnostics.FilterCountFusionHits);
        Assert.Equal(197, observed.Budget.MaterializedItems);
    }

    // ── Engine host projection ───────────────────────────────────────────────

    [Fact]
    public void EngineHostAtomProjection_IsBounded_AndNeverFailsTheRun()
    {
        // The host projection opens both sequence and list boundaries recursively, so a
        // small result value can flatten into a huge host list. The run stays a success
        // whatever that size is (Q-40): the bound refuses only the flat list a host asks
        // for, so a successful evaluation is never followed by an unbounded allocation.
        const string source = "A = [1, 2]\nB = [A, A]\nC = [B, B]\nD = [C, C]\nD";
        var fits = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, new RunOptions { EvaluationLimits = Items(16) }));
        Assert.True(fits.TryGetHostAtoms(out var atoms, out var none));
        Assert.Null(none);
        Assert.Equal([1m, 2m, 1m, 2m, 1m, 2m, 1m, 2m, 1m, 2m, 1m, 2m, 1m, 2m, 1m, 2m], atoms);

        var over = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, new RunOptions { EvaluationLimits = Items(8) }));
        Assert.False(over.TryGetHostAtoms(out var partial, out var refusal));
        Assert.Null(partial);
        Assert.Contains("Collection size limit", refusal.Message);
        // The structured value and its display are those of the run that fits.
        Assert.Equal(fits.Value, over.Value, Result.ValueComparer);
        Assert.Equal(fits.ToDisplayString(), over.ToDisplayString());
    }

    /// <summary>The Q-40 result: one output row holding the two-entry outer list of two 60,000-item lists.</summary>
    private static void AssertTwoEntryOuterList(RunResult.Success success)
    {
        Assert.Equal([1], success.OutputRowCounts);
        var row = Assert.Single(success.OutputRows);
        Assert.Same(success.Value, row);
        var outer = Assert.IsType<Result.ListValue>(row);
        Assert.Equal(2, outer.Items.Count);
        foreach (var entry in outer.Items)
        {
            var inner = Assert.IsType<Result.ListValue>(entry);
            Assert.Equal(60_000, inner.Items.Count);
            Assert.Equal(new Result.Atom(1), inner.Items[0]);
            Assert.Equal(new Result.Atom(60_000), inner.Items[^1]);
        }
    }

    private static void AssertHostAtomProjectionRefusal(KatLangError? refusal, int limit)
    {
        Assert.NotNull(refusal);
        Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, refusal.Code);
        Assert.Null(refusal.Span);
        Assert.True(refusal.IsResourceLimit);
        Assert.Equal(
            "while projecting the result to host atoms (RunResult.Success.TryGetHostAtoms): "
            + $"Collection size limit of {limit} items was exceeded; requested {limit + 1L} items",
            refusal.Message);

        // The structured payload is unchanged below the one context frame: the first excess item.
        var frame = Assert.IsType<EvalError.WithContext>(refusal.Source);
        Assert.Equal(KatLangEngine.HostAtomProjectionContext, frame.Context);
        Assert.Null(frame.Span);
        var inner = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(frame.Inner);
        Assert.Equal(limit, inner.Limit);
        Assert.Equal(limit + 1L, inner.Requested);
        Assert.Null(inner.Span);
        Assert.True(frame.IsResourceLimit);
    }

    [Fact]
    public async Task EngineHostAtomProjection_Refusal_LeavesTheRunASuccess_AndNamesTheProjection()
    {
        // Every collection the program builds fits the default limit — L holds 60,000 items and
        // the root list two — so evaluation succeeds on every entry point. Only the FLAT numeric
        // list (120,000 entries) exceeds it, so only a request for that list is refused (Q-40), and
        // the refusal says so instead of reading as if the program had requested a 100,001-item
        // collection.
        const string source = "L = range(1, 60000)\n[L, L]";
        var limit = EvaluationLimits.Default.EffectiveMaxCollectionItems;
        Assert.Equal(100_000, limit);

        var expr = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var direct = Evaluator.Run(expr);
        Assert.False(direct.IsError, $"Expected the direct evaluator to succeed: {(direct.IsError ? direct.Error : null)}");

        foreach (var outcome in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var success = Assert.IsType<RunResult.Success>(outcome);
            Assert.Equal(direct.Value, success.Value, Result.ValueComparer);
            AssertTwoEntryOuterList(success);

            Assert.False(success.TryGetHostAtoms(out var atoms, out var refusal));
            Assert.Null(atoms);
            AssertHostAtomProjectionRefusal(refusal, limit);

            // The refusal changed nothing: the same success stays readable, and asking again
            // is refused alike.
            AssertTwoEntryOuterList(success);
            Assert.False(success.TryGetHostAtoms(out atoms, out var again));
            Assert.Null(atoms);
            AssertHostAtomProjectionRefusal(again, limit);
            Assert.True(success.IsSuccess);
        }

        // Both source-to-atoms conveniences refuse with the same structured error.
        var thrown = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(source));
        AssertHostAtomProjectionRefusal(Assert.Single(thrown.Errors), limit);
        var thrownAsync = await Assert.ThrowsAsync<KatLangException>(() => KatLangEngine.EvaluateToAtomsAsync(source));
        AssertHostAtomProjectionRefusal(Assert.Single(thrownAsync.Errors), limit);

        // The flat entry family keeps the bare error hosts may type-match.
        foreach (var flat in new[] { Evaluator.RunFlat(expr), await Evaluator.RunFlatAsync(expr, limits: null, CancellationToken.None) })
        {
            Assert.True(flat.IsError, "Expected the flat host projection to be refused.");
            var bare = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(flat.Error);
            Assert.Equal(limit, bare.Limit);
            Assert.Equal(limit + 1L, bare.Requested);
            Assert.Null(bare.Span);
        }
    }

    [Fact]
    public async Task GenuineCollectionSizeFailure_DuringEvaluation_StillFailsTheRun()
    {
        // The limit still stops a run that BUILDS an oversized collection: this failure belongs
        // to evaluation, carries the program's span and names no projection.
        const string source = "range(1, 11).count";
        var options = new RunOptions { EvaluationLimits = Items(10) };

        foreach (var outcome in new[] { KatLangEngine.Run(source, options), await KatLangEngine.RunAsync(source, options) })
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(outcome);
            var error = Assert.Single(failure.Errors);
            Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, error.Code);
            Assert.NotNull(error.Span);
            Assert.DoesNotContain("host atoms", error.Message, StringComparison.Ordinal);
        }

        var thrown = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(source, options));
        Assert.DoesNotContain("host atoms", Assert.Single(thrown.Errors).Message, StringComparison.Ordinal);
    }

    // ── Interaction with the existing limits ─────────────────────────────────

    [Fact]
    public void DepthAndStepErrors_AreUnchanged()
    {
        Assert.IsType<EvalError.EvaluationDepthExceeded>(
            ErrorOf("f(0) = 0\nf(n) = f(n - 1)\nf(40)", new EvaluationLimits { MaxDepth = 8 }));
        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(
            ErrorOf("Step = x, true\nStep(0).while", new EvaluationLimits { MaxSteps = 500 }));
    }

    [Fact]
    public void WhicheverLimitIsReachedFirst_IsDeterministic()
    {
        // The collection ceiling is checked when the collection is about to be built, so a
        // program that is over BOTH reports the limit it reaches first in evaluation order:
        // the range materializes before the loop that would exhaust the step budget.
        var error = ErrorOf(
            "range(1, 1000).count",
            new EvaluationLimits { MaxCollectionItems = 10, MaxSteps = 1_000_000 });
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>(error);
    }

    // ── State isolation ──────────────────────────────────────────────────────

    [Fact]
    public void RepeatedAndConcurrentRuns_SharingOneOptionsInstance_EachStartFresh()
    {
        var options = new RunOptions { EvaluationLimits = Total(1_000) };
        const string source = "range(1, 10).count + range(1, 10).count + range(1, 10).count";

        for (var i = 0; i < 3; i++)
            Assert.Equal("30", KatLangEngine.Run(source, options).ToDisplayString());

        var results = new string[16];
        Parallel.For(0, results.Length, i => results[i] = KatLangEngine.Run(source, options).ToDisplayString());
        Assert.All(results, r => Assert.Equal("30", r));
    }

    // ── In-limit programs are untouched ──────────────────────────────────────

    [Theory]
    [InlineData("range(1, 5).sum", "15")]
    [InlineData("[1, 2, 3]", "[1, 2, 3]")]
    [InlineData("()", "()")]
    [InlineData("[].count", "0")]
    [InlineData("range(1, 4).orderDesc", "[4, 3, 2, 1]")]
    public void InLimitPrograms_AreUnaffected(string source, string expected)
    {
        Assert.Equal(expected, KatLangEngine.Run(source).ToDisplayString());
        Assert.Equal(expected, KatLangEngine.Run(source, new RunOptions { EvaluationLimits = Items(64) }).ToDisplayString());
    }
}
