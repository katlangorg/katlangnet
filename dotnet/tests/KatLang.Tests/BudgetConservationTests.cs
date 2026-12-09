using System.Reflection;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Optimizations.Sequences;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Conservation of the evaluator's SCOPED resource protocol under every exit path.
///
/// <para>Dynamic depth is the evaluator's balanced (enter/leave) budget of levels:
/// <see cref="EvaluationBudget.TryEnterInvocation"/> and
/// <see cref="EvaluationBudget.TryEnterArgumentEvaluation"/> admit one level, and
/// <see cref="EvaluationBudget.ExitInvocation"/> releases it. The loop-nesting count (Q-39) is
/// the other balanced one: <see cref="EvaluationBudget.TryEnterLoop"/> admits a running loop,
/// which holds no depth, and <see cref="EvaluationBudget.ExitLoop"/> ends it, so every check
/// here also finds no loop still counted. Everything else the budget
/// tracks — steps, materialized item slots, materialized string units — is CUMULATIVE:
/// work already performed stays charged within its run and is never refunded, so those
/// counters are checked here only for the things a balanced protocol must still promise
/// (a rejected enter reserves nothing, and no counter crosses into a later run).</para>
///
/// <para>Two invariants are pinned for every admitted level:</para>
/// <list type="number">
/// <item>A REJECTED enter is non-mutating — no depth, no peak, no reservation.</item>
/// <item>An ADMITTED level is released exactly once on every exit path: success,
/// structured <see cref="EvalError"/>, a nested budget failure, an exceptional unwind,
/// and <see cref="OperationCanceledException"/>.</item>
/// </list>
///
/// <para><b>How faults get inside a charged region.</b> Evaluation takes no host callback,
/// so ordinary source cannot make the CLR throw inside an entered region. The injection
/// seam is <see cref="IZeroArgPropertyResultCache"/>, which the evaluator consults from
/// <c>GetOrEvaluateZeroArgPropertyResultCore</c> — i.e. inside the <c>try</c> of a
/// SUCCESSFUL <see cref="EvaluationBudget.TryEnterInvocation"/>, and once per nesting level
/// of a property chain. On such a nested chain the k-th access faults inside k live charged
/// regions. In the pipeline and loop fixtures the recorder measures the depth at each read. The
/// same seam hands the test the run's live <see cref="EvaluationBudget"/> (the cache key's
/// run identity IS the budget), which is how conservation is asserted after an exception
/// escapes the run entry point and the ordinary budget return value is lost.</para>
///
/// <para>Conservation is asserted two independent ways: directly through
/// <see cref="EvaluationBudget.CurrentDepth"/>, and behaviourally through
/// <see cref="RemainingDepthCapacity"/>, which counts how many levels the budget will still
/// admit. The capacity probe catches a double release as well as a leak, and it is what a
/// test could use even with no observation accessor at all.</para>
/// </summary>
public class BudgetConservationTests
{
    /// <summary>
    /// RESOURCE LIMITS ARE TERMINAL FOR THE RUN (Q-02 / PV-06): the ONE predicate every
    /// deferral site consults refuses to defer a resource-limit failure — bare or wrapped in
    /// context — and lets an ordinary failure be deferred under the site's own rule. (It
    /// replaced the builtin adapters' "retain only resource limits" helper, which kept a
    /// limit on the item and surfaced it later, after other slots had run.)
    /// </summary>
    [Fact]
    public void ResourceLimitFailures_AreNeverDeferrable_OrdinaryFailuresAre()
    {
        var limit = new EvalError.EvaluationStepLimitExceeded(17)
        {
            Span = new SourceSpan(2, 3, 2, 9),
        };
        var wrappedLimit = new EvalError.WithContext(
            new PropertyEvaluationContext("Probe"),
            limit);

        Assert.False(Evaluator.IsDeferrableEvaluationFailure(limit));
        Assert.False(Evaluator.IsDeferrableEvaluationFailure(wrappedLimit));
        Assert.True(Evaluator.IsDeferrableEvaluationFailure(new EvalError.DivByZero()));
        Assert.True(Evaluator.IsDeferrableEvaluationFailure(
            new EvalError.WithContext(new PropertyEvaluationContext("Probe"), new EvalError.DivByZero())));
    }

    // `f(k)` needs k + 1 nested invocations: f(k), f(k-1), ... f(0).
    private const string CountDown = "f(0) = 0\nf(n) = f(n - 1)\n";

    private static Expr Ast(string source)
        => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    /// <summary>
    /// Levels this budget will still admit. The probe releases its levels, but its final
    /// refusal ends the budget and its admissions can raise the peak. A leaked
    /// level shows up as one fewer; a double release as one more (or as the fail-loud
    /// underflow in <see cref="EvaluationBudget.ExitInvocation"/>, whichever comes first).
    /// </summary>
    private static int RemainingDepthCapacity(EvaluationBudget budget)
    {
        var entered = 0;
        while (budget.TryEnterArgumentEvaluation() is null)
        {
            entered++;
            if (entered > budget.MaxDepth + 8)
                Assert.Fail("depth capacity probe did not terminate; the budget is not enforcing MaxDepth");
        }

        for (var i = 0; i < entered; i++)
            budget.ExitInvocation();

        return entered;
    }

    /// <summary>
    /// Every scoped level and every admitted loop is released, and neither peak exceeded its
    /// ceiling.
    /// </summary>
    private static void AssertConserved(EvaluationBudget budget, string what)
    {
        Assert.True(budget.CurrentDepth == 0, $"{what}: leaked {budget.CurrentDepth} depth level(s)");
        Assert.True(budget.PeakDepth >= 0, $"{what}: negative peak depth {budget.PeakDepth}");
        Assert.True(
            budget.PeakDepth <= budget.MaxDepth,
            $"{what}: PeakDepth {budget.PeakDepth} exceeded MaxDepth {budget.MaxDepth}");
        Assert.True(budget.CurrentLoopNesting == 0, $"{what}: {budget.CurrentLoopNesting} loop(s) still counted");
        Assert.InRange(budget.PeakLoopNesting, 0, budget.MaxLoopNesting);
        // Balanced, not merely non-positive: one more release is the fail-loud underflow, which
        // mutates nothing (a double release during the run would have thrown there and then).
        Assert.Throws<InvalidOperationException>(budget.ExitLoop);
        Assert.Equal(0, budget.CurrentLoopNesting);
        if (budget.CheckContinuation() is { } terminal)
        {
            var steps = budget.ConsumedSteps;
            Assert.Same(terminal, budget.TryEnterArgumentEvaluation());
            Assert.Equal(steps, budget.ConsumedSteps);
            Assert.Equal(0, budget.CurrentDepth);
        }
        else Assert.Equal(budget.MaxDepth, RemainingDepthCapacity(budget));
    }

    // ── Fault injection ──────────────────────────────────────────────────────

    /// <summary>Where the injected fault is thrown relative to the production cache.</summary>
    private enum FaultSite
    {
        /// <summary>Before the production cache is consulted at all.</summary>
        BeforeCacheLookup,

        /// <summary>From inside the callback the production cache invokes on a miss.</summary>
        InsideCachedEvaluation,
    }

    /// <summary>
    /// Wraps a real cache and throws a chosen exception at the k-th zero-argument property
    /// access. Access k happens inside k live charged invocation regions for a property
    /// chain, so the fault unwinds through the production <c>finally</c> blocks. It also
    /// captures the run's live budget from the execution's run identity.
    /// </summary>
    private sealed class FaultingZeroArgPropertyResultCache(
        IZeroArgPropertyResultCache inner,
        int faultAtAccess,
        Func<Exception> fault,
        FaultSite site) : IZeroArgPropertyResultCache
    {
        private int _accesses;

        public EvaluationBudget? ObservedBudget { get; private set; }
        public CacheAccess? FaultAccess { get; private set; }

        public int Accesses => _accesses;

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            ObservedBudget = (EvaluationBudget)execution.RunIdentity;
            var access = ++_accesses;

            if (site == FaultSite.BeforeCacheLookup && access == faultAtAccess)
                throw Inject(execution);

            return inner.GetOrEvaluate(
                execution,
                () => site == FaultSite.InsideCachedEvaluation && access == faultAtAccess
                    ? throw Inject(execution)
                    : evaluate());
        }

        private Exception Inject(ZeroArgPropertyExecution execution)
        {
            FaultAccess = CacheAccess.At(execution, site);
            return fault();
        }

        // CACHE-PUB-1: an explicit zero-supply invocation keeps the inner cache's publication law; it is
        // no read-seam access, so this cache's read bookkeeping is unchanged.
        public EvalResult<ZeroArgPropertyResult> Invoke(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => inner.Invoke(execution, evaluate);
    }

    /// <summary>Counts zero-argument property accesses without changing any of them.</summary>
    private sealed class CountingZeroArgPropertyResultCache(IZeroArgPropertyResultCache inner)
        : IZeroArgPropertyResultCache
    {
        public int Accesses { get; private set; }

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            Accesses++;
            return inner.GetOrEvaluate(execution, evaluate);
        }

        // CACHE-PUB-1: an explicit zero-supply invocation keeps the inner cache's publication law; it is
        // no read-seam access, so this cache's read bookkeeping is unchanged.
        public EvalResult<ZeroArgPropertyResult> Invoke(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => inner.Invoke(execution, evaluate);
    }

    /// <summary>
    /// Runs <paramref name="source"/> with a fault injected at the k-th property access and
    /// returns the escaped exception together with the run's budget. Fails the test if the
    /// fault never fired or never escaped. The nested fixtures write every body as a
    /// calculation (<c>A = B + 0</c>): a lone reference row is an alias (M4★), which owns no
    /// property access of its own.
    /// </summary>
    private static (TException Thrown, EvaluationBudget Budget) RunFaulting<TException>(
        string source,
        int faultAtAccess,
        Func<Exception> fault,
        FaultSite site = FaultSite.InsideCachedEvaluation,
        EvaluationLimits? limits = null,
        bool enableOptimizations = true)
        where TException : Exception
    {
        var cache = new FaultingZeroArgPropertyResultCache(
            new RunScopedZeroArgPropertyResultCache(), faultAtAccess, fault, site);

        var thrown = Assert.Throws<TException>(() =>
            Evaluator.RunCountedObserved(
                Ast(source),
                limits,
                enableOptimizations,
                cache));

        Assert.NotNull(cache.ObservedBudget);
        Assert.True(
            cache.Accesses >= faultAtAccess,
            $"fault was configured for access {faultAtAccess} but only {cache.Accesses} occurred");
        return (thrown, cache.ObservedBudget!);
    }

    // ── A. A rejected enter is non-mutating ──────────────────────────────────

    [Fact]
    public void FailedArgumentDepthEnter_IsNonMutating()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 3, MaxSteps = 10 });
        for (var i = 0; i < 3; i++)
            Assert.Null(budget.TryEnterArgumentEvaluation());

        var depthBefore = budget.CurrentDepth;
        var peakBefore = budget.PeakDepth;
        var stepsBefore = budget.ConsumedSteps;
        var itemsBefore = budget.MaterializedItems;
        var charsBefore = budget.MaterializedStringChars;

        // Repeated rejection must stay non-mutating, not merely the first one.
        for (var attempt = 0; attempt < 5; attempt++)
        {
            Assert.IsType<EvalError.EvaluationDepthExceeded>(budget.TryEnterArgumentEvaluation());
            Assert.Equal(depthBefore, budget.CurrentDepth);
            Assert.Equal(peakBefore, budget.PeakDepth);
            Assert.Equal(stepsBefore, budget.ConsumedSteps);
            Assert.Equal(itemsBefore, budget.MaterializedItems);
            Assert.Equal(charsBefore, budget.MaterializedStringChars);
        }

        // The peak is ADMITTED depth, never attempted depth.
        Assert.Equal(budget.MaxDepth, budget.PeakDepth);

        for (var i = 0; i < 3; i++)
            budget.ExitInvocation();
        Assert.Equal(0, budget.CurrentDepth);
    }

    [Fact]
    public void FailedInvocationDepthEnter_IsNonMutating()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 3 });
        for (var i = 0; i < 3; i++)
            Assert.Null(budget.TryEnterInvocation());

        var depthBefore = budget.CurrentDepth;
        var peakBefore = budget.PeakDepth;
        var itemsBefore = budget.MaterializedItems;
        var charsBefore = budget.MaterializedStringChars;

        for (var attempt = 0; attempt < 5; attempt++)
        {
            Assert.IsType<EvalError.EvaluationDepthExceeded>(budget.TryEnterInvocation());
            Assert.Equal(depthBefore, budget.CurrentDepth);
            Assert.Equal(peakBefore, budget.PeakDepth);
            Assert.Equal(itemsBefore, budget.MaterializedItems);
            Assert.Equal(charsBefore, budget.MaterializedStringChars);
        }

        Assert.Equal(budget.MaxDepth, budget.PeakDepth);

        for (var i = 0; i < 3; i++)
            budget.ExitInvocation();
        Assert.Equal(0, budget.CurrentDepth);
    }

    /// <summary>
    /// A depth-rejected invocation charges NO step. The step is the invocation's own unit
    /// of semantic work, so an invocation that never entered must not consume it: a
    /// rejected enter is non-mutating in every counter, not only in depth. Without this
    /// the two always-active budgets cross-talk — a lower <c>MaxDepth</c> would consume
    /// more steps and could flip an unrelated <c>MaxSteps</c> verdict, exactly the
    /// dependency <see cref="BudgetCrossTalkMatrixTests"/> exists to forbid.
    /// </summary>
    [Fact]
    public void FailedInvocationDepthEnter_ChargesNoStep()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 2, MaxSteps = 100 });
        Assert.Null(budget.TryEnterInvocation());
        Assert.Null(budget.TryEnterInvocation());
        Assert.Equal(2L, budget.ConsumedSteps);

        for (var attempt = 0; attempt < 5; attempt++)
        {
            Assert.IsType<EvalError.EvaluationDepthExceeded>(budget.TryEnterInvocation());
            Assert.Equal(2L, budget.ConsumedSteps);
        }

        budget.ExitInvocation();
        budget.ExitInvocation();
    }

    /// <summary>
    /// Named regression for the defect this suite found. <c>TryEnterInvocation</c> charged
    /// its step BEFORE testing the depth ceiling, so a depth-REJECTED invocation still
    /// consumed a step. It was observable because a resource-limit failure of a
    /// parameter's eager value evaluation used to be RETAINED on the algorithm binding, so
    /// <c>G(A)</c> below — <c>A</c> recursing until <c>MaxDepth</c> refuses it, <c>G</c>
    /// never reading it — SUCCEEDED with 10 while charged five steps for four invocations,
    /// and <c>MaxSteps = 4</c> rejected it: a <c>MaxDepth</c> value deciding a
    /// <c>MaxSteps</c> verdict.
    ///
    /// <para>RESOURCE LIMITS ARE TERMINAL (Q-02 / PV-06): the refusal now ends the run.
    /// The conservation invariant still holds on that path, and the counters stay an exact
    /// record of the work actually performed — three admitted invocations (<c>G</c>, whose
    /// argument assembly then entered <c>A</c> and <c>A</c> again), the refused fourth
    /// charged nothing, and <c>H()</c> never ran. A step budget of four still reports the
    /// depth verdict; a budget of three is exhausted by the admitted work, so the refused
    /// enter reports the step ceiling, which it tests FIRST.</para>
    /// </summary>
    [Fact]
    public void RefusedDepthEnter_DoesNotConsumeAStep_AndEndsTheRun()
    {
        var ast = Ast("G(f) = f\nA = A\nH = 9\nG(A) + H()");
        var limits = new EvaluationLimits { MaxDepth = 3 };

        var (result, budget) = Evaluator.RunCountedObserved(ast, limits);
        Assert.True(result.IsError);
        Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(result.Error));
        Assert.Equal(3, budget.PeakDepth);

        // The admitted invocations are charged; the refused one is not.
        Assert.Equal(3L, budget.ConsumedSteps);
        AssertConserved(budget, "run that ended on a depth rejection");

        Assert.IsType<EvalError.EvaluationDepthExceeded>(
            Innermost(Evaluator.Run(ast, limits with { MaxSteps = 4 }).Error));
        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(
            Innermost(Evaluator.Run(ast, limits with { MaxSteps = 3 }).Error));
    }

    /// <summary>
    /// Two independently refusable eager values: the FIRST refusal ends the run, so the
    /// second argument is never evaluated and no phantom step is charged for either.
    /// </summary>
    [Fact]
    public void FirstRefusedDepthEnter_EndsTheRun_BeforeTheNextArgument()
    {
        var ast = Ast("G(f, g) = f\nA = A\nB = B\nH = 9\nG(A, B) + H()");
        var limits = new EvaluationLimits { MaxDepth = 3 };

        var (result, budget) = Evaluator.RunCountedObserved(ast, limits);
        Assert.True(result.IsError);
        Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(result.Error));
        Assert.Equal(3, budget.PeakDepth);
        Assert.Equal(3L, budget.ConsumedSteps);
        AssertConserved(budget, "run that ended on the first of two refusable arguments");
    }

    /// <summary>
    /// The step ceiling still takes precedence over the depth ceiling when BOTH are
    /// exhausted, and a step-rejected enter is equally non-mutating.
    /// </summary>
    [Fact]
    public void StepExhaustedInvocationEnter_ReportsStepLimit_AndIsNonMutating()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 4, MaxSteps = 2 });
        Assert.Null(budget.TryEnterInvocation());
        Assert.Null(budget.TryEnterInvocation());
        Assert.Equal(2L, budget.ConsumedSteps);
        Assert.Equal(2, budget.CurrentDepth);

        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryEnterInvocation());
        Assert.Equal(2L, budget.ConsumedSteps);
        Assert.Equal(2, budget.CurrentDepth);
        Assert.Equal(2, budget.PeakDepth);

        budget.ExitInvocation();
        budget.ExitInvocation();
    }

    [Fact]
    public void SimultaneouslyExhaustedInvocationEnter_PreservesStepFirstPrecedence()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 2, MaxSteps = 2 });
        Assert.Null(budget.TryEnterInvocation());
        Assert.Null(budget.TryEnterInvocation());

        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryEnterInvocation());
        Assert.Equal(2L, budget.ConsumedSteps);
        Assert.Equal(2, budget.CurrentDepth);
        Assert.Equal(2, budget.PeakDepth);

        budget.ExitInvocation();
        budget.ExitInvocation();
    }

    /// <summary>
    /// A bulk expression-work step is committed only when the whole 4096-checkpoint
    /// batch is admitted. If the step ceiling rejects the batch boundary, retrying that
    /// same boundary must reject again; advancing into a fresh batch would let retained
    /// or otherwise absorbed errors execute more expression work past the ceiling.
    /// </summary>
    [Fact]
    public void FailedExpressionWorkCharge_DoesNotAdvanceTheCheckpointBatch()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxSteps = 1 });

        for (var i = 0; i < 4096; i++)
            Assert.Null(budget.TryChargeExpressionNodeWork());
        Assert.Equal(1L, budget.ConsumedSteps);

        for (var i = 0; i < 4095; i++)
            Assert.Null(budget.TryChargeExpressionNodeWork());

        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryChargeExpressionNodeWork());
        Assert.Equal(1L, budget.ConsumedSteps);

        // The rejected checkpoint was not performed and therefore did not enter a new batch.
        Assert.IsType<EvalError.EvaluationStepLimitExceeded>(budget.TryChargeExpressionNodeWork());
        Assert.Equal(1L, budget.ConsumedSteps);
    }

    /// <summary>
    /// <c>count(A)</c> demands A through a supplied cell at no depth cost. A's property access
    /// holds the first level and consults the cache. With that level held, the invocation enter
    /// for B is refused before B's cache lookup (<see cref="EvaluationBudget.TryEnterInvocation"/>).
    /// </summary>
    [Fact]
    public void RejectedPropertyAccessBehindASuppliedCell_SkipsItsCacheLookup()
    {
        var ast = Ast("A = B + 0\nB = 7\ncount(A)");

        var admitted = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (okResult, okBudget) = Evaluator.RunCountedObserved(
            ast, new EvaluationLimits { MaxDepth = 3 }, zeroArgPropertyResultCache: admitted);
        Assert.False(okResult.IsError);
        Assert.Equal(2, admitted.Accesses);
        Assert.Equal(2, okBudget.PeakDepth);
        AssertConserved(okBudget, "count(A) admitted with a level to spare");

        // count's collection argument holds no level: A's access enters at level one, and B's,
        // inside A's body, is refused before its cache access.
        var rejected = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (failResult, failBudget) = Evaluator.RunCountedObserved(
            ast, new EvaluationLimits { MaxDepth = 1 }, zeroArgPropertyResultCache: rejected);
        Assert.True(failResult.IsError);
        Assert.IsType<EvalError.EvaluationDepthExceeded>(failResult.Error);
        Assert.Equal(1, rejected.Accesses);
        AssertConserved(failBudget, "count(A) refused at B's property access");

        // A's access and B's are the only two levels, so depth two — the exact boundary — admits B.
        var nested = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (nestedResult, nestedBudget) = Evaluator.RunCountedObserved(
            ast, new EvaluationLimits { MaxDepth = 2 }, zeroArgPropertyResultCache: nested);
        Assert.False(nestedResult.IsError);
        Assert.Equal(2, nested.Accesses);
        AssertConserved(nestedBudget, "count(A) at its exact depth boundary");
    }

    /// <summary>
    /// The source-reachable sites of <see cref="EvaluationBudget.TryEnterArgumentEvaluation"/>.
    /// A <c>.string</c> receiver that names a property is read inside ONE depth-only argument
    /// level (<c>Evaluator.TryEnterArgumentEvaluationLevel</c>), around that property's own
    /// access: a lexical property (<c>EvalDotStringLexicalPropertyReceiver</c>), an alias, read
    /// through its value terminal (<c>EvalAliasDotStringLexicalReceiver</c>), and a navigated
    /// structural member (<c>EvalDotStringStructuralMemberReceiver</c>). A written builtin
    /// argument such as <c>count(A)</c> is a supplied cell and holds no level. The other builtin
    /// argument site, <c>EvalArgumentAlgOutputCounted</c>, serves only cell-less hand-built
    /// plans.
    /// </summary>
    public static TheoryData<string> DotStringReceiverSites() =>
        new() { "lexical property", "alias", "structural member" };

    /// <summary>
    /// A program that reads <c>A</c>, whose body is <paramref name="body"/>, once through the
    /// <paramref name="site"/> receiver: through <c>.string</c>, or — the control — as a value
    /// read of the same receiver, which holds no argument level.
    /// </summary>
    private static string DotStringReceiverProgram(string site, string body, bool throughString = true)
    {
        var suffix = throughString ? ".string" : "";
        return site switch
        {
            "lexical property" => $"A = {body}\nA{suffix}",
            "alias" => $"N = A\nA = {body}\nN{suffix}",
            "structural member" => $"Obj = {{\nA = {body}\n}}\nObj.A{suffix}",
            _ => throw new ArgumentOutOfRangeException(nameof(site), site, "no such receiver site"),
        };
    }

    /// <summary>
    /// A rejected ARGUMENT-LEVEL enter reads nothing beneath it. B's access holds the one level
    /// of a ceiling of one, so the <c>.string</c> receiver's argument level is the refused
    /// enter: it is refused unspanned, and the run reports it at the <c>A.string</c> expression.
    /// A is never read, so the cache is not consulted and no step is charged. A ceiling of two
    /// admits the argument level and refuses A's own access, which is reported at A. A ceiling
    /// of three admits all levels and reads both properties.
    /// </summary>
    [Fact]
    public void RejectedArgumentLevelEnter_AtADotStringReceiver_ReadsNoReceiver()
    {
        var ast = Ast("B = A.string\nA = 7\nB");
        (int MaxDepth, SourceSpan? RefusedAt, int Accesses, long Steps)[] rows =
        [
            (1, new SourceSpan(1, 5, 1, 13), 1, 1),
            (2, new SourceSpan(2, 1, 2, 2), 1, 1),
            (3, null, 2, 2),
        ];

        foreach (var (maxDepth, refusedAt, accesses, steps) in rows)
        {
            var cache = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
            var (result, budget) = Evaluator.RunCountedObserved(
                ast, new EvaluationLimits { MaxDepth = maxDepth }, zeroArgPropertyResultCache: cache);
            var what = $"B = A.string at MaxDepth={maxDepth}";

            if (refusedAt is { } span)
            {
                Assert.True(result.IsError, what);
                var refusal = Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(result.Error));
                Assert.Equal(span, refusal.Span);
            }
            else
            {
                Assert.False(result.IsError, what);
                Assert.Equal(new Result.Str("7"), result.Value.Value);
            }

            Assert.Equal(accesses, cache.Accesses);
            Assert.Equal(steps, budget.ConsumedSteps);
            Assert.Equal(maxDepth, budget.PeakDepth);
            AssertConserved(budget, what);
        }
    }

    // ── B. Balanced exactly once: structured failure ─────────────────────────

    public static TheoryData<string, EvaluationLimits?> ConservationCorpus()
    {
        var data = new TheoryData<string, EvaluationLimits?>();

        // (program, limits). Each program is run at several ceilings so that the same
        // shape exits normally, through a structured error, and through a budget failure.
        string[] programs =
        [
            "1 + 1",                                              // trivial success
            $"{CountDown}f(6)",                                    // deep recursion
            "A = A\nA",                                            // self-referential property
            "A = count(A)\nA",                                     // recursion through a builtin argument
            "A = A.string\nA",                                     // recursion through the demand funnel
            "F(v) = v.string\nx = F(x)\nx",                        // dual-channel demand retry
            "range(1, 6).filter(P).count\nP(x) = x > 2",           // fused pipeline
            "count(filter(range(1, 6), P))\nP(x) = x > 2",         // plain fused pipeline
            "(1, 2, 3).map(F).sum\nF(x) = x * 2",                  // callback pipeline
            "[1, 2, 3].reduce(F, 0)\nF(a, b) = a + b",             // reducer callback
            "1 / 0",                                               // structured non-limit error
            "Missing",                                             // unknown name
            "count(1, 2)",                                         // arity error
            "while(S(4))\nS(n) = n + 1, n < 3",                    // loop
            "repeat(S(0), 4)\nS(n) = n + 1",                       // repeat loop
            "'abc'.string",                                        // string materialization
        ];

        EvaluationLimits?[] configurations =
        [
            null,
            new EvaluationLimits { MaxDepth = 1 },
            new EvaluationLimits { MaxDepth = 2 },
            new EvaluationLimits { MaxDepth = 3 },
            new EvaluationLimits { MaxDepth = 5 },
            new EvaluationLimits { MaxSteps = 1 },
            new EvaluationLimits { MaxSteps = 4 },
            new EvaluationLimits { MaxCollectionItems = 1 },
            new EvaluationLimits { MaxMaterializedItems = 2 },
            new EvaluationLimits { MaxStringLength = 1 },
            new EvaluationLimits { MaxMaterializedStringChars = 2 },
        ];

        foreach (var program in programs)
        {
            foreach (var configuration in configurations)
                data.Add(program, configuration);
        }

        return data;
    }

    /// <summary>
    /// The broad sweep: whatever a run does — succeed, fail with an ordinary error, or hit
    /// any budget, with optimizers on and off — it must end holding no depth level.
    /// </summary>
    [Theory]
    [MemberData(nameof(ConservationCorpus))]
    public void EveryRunOutcome_ReleasesAllScopedDepth(string program, EvaluationLimits? limits)
    {
        foreach (var optimizations in new[] { false, true })
        {
            var (_, budget) = Evaluator.RunCountedObserved(
                Ast(program), limits, enableOptimizations: optimizations);
            AssertConserved(budget, $"{program} @ {(limits is null ? "default" : limits.ToString())}");
        }
    }

    [Fact]
    public void InvocationDepth_IsReleasedOnStructuredFailure()
    {
        // The innermost call fails with an ordinary (non-limit) error while six
        // invocation levels are live; all six must unwind.
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast("f(0) = 1 / 0\nf(n) = f(n - 1)\nf(5)"),
            new EvaluationLimits { MaxDepth = 16 });

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        Assert.Equal(6, budget.PeakDepth);
        AssertConserved(budget, "structured failure under six live invocations");
    }

    [Fact]
    public void PropertyAccessBehindASuppliedCell_IsReleasedOnStructuredFailure()
    {
        // `count(A)` demands its collection argument through a supplied cell, which holds no
        // level: A's property access (an invocation level, not an argument level) is the one
        // level live when its body fails with an ordinary error.
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast("A = 1 / 0\ncount(A)"),
            new EvaluationLimits { MaxDepth = 8 });

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        Assert.Equal(1, budget.PeakDepth);
        AssertConserved(budget, "structured failure under count's collection argument");
    }

    /// <summary>
    /// A REAL argument-evaluation level on a structured-failure exit: A's body fails while the
    /// receiver's argument level and A's own access are both live, and both unwind. The peak of
    /// two, against one for the value read of the same receiver, shows that the argument level
    /// was held.
    /// </summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public void DotStringReceiverArgumentLevel_IsReleasedOnStructuredFailure(string site)
    {
        var (valueRead, valueReadBudget) = Evaluator.RunCountedObserved(
            Ast(DotStringReceiverProgram(site, "1 / 0", throughString: false)),
            new EvaluationLimits { MaxDepth = 8 });
        Assert.IsType<EvalError.DivByZero>(Innermost(valueRead.Error));
        Assert.Equal(1, valueReadBudget.PeakDepth);
        AssertConserved(valueReadBudget, $"structured failure of the {site} value read");

        var cache = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast(DotStringReceiverProgram(site, "1 / 0")),
            new EvaluationLimits { MaxDepth = 8 },
            zeroArgPropertyResultCache: cache);

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        Assert.Equal(1, cache.Accesses);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"structured failure under the argument level of the {site} .string receiver");
    }

    /// <summary>
    /// The argument level's release shows in the run's own outcome, without the budget accessor.
    /// At a ceiling of exactly two, each of two consecutive <c>.string</c> reads holds its
    /// argument level and its property's access, so the second read is admitted only because
    /// the first released both: had the first argument level been kept, B's access would need a
    /// third level and be refused. A ceiling of one refuses the first read before it reads
    /// anything, and the same two properties read as values need a single level.
    /// </summary>
    [Fact]
    public void DotStringReceiverArgumentLevel_IsReleasedBeforeTheNextRead_AtTheExactDepthBoundary()
    {
        var program = Ast("A = 7\nB = 8\nA.string, B.string");

        var atBoundary = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (result, budget) = Evaluator.RunCountedObserved(
            program, new EvaluationLimits { MaxDepth = 2 }, zeroArgPropertyResultCache: atBoundary);
        Assert.False(result.IsError, "two consecutive .string reads must both fit a ceiling of two");
        var values = Assert.IsType<Result.SequenceValue>(result.Value.Value);
        Assert.Equal(new Result[] { new Result.Str("7"), new Result.Str("8") }, values.Items);
        Assert.Equal(2, atBoundary.Accesses);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, "two .string reads at their exact depth boundary");

        var below = new CountingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var (refused, refusedBudget) = Evaluator.RunCountedObserved(
            program, new EvaluationLimits { MaxDepth = 1 }, zeroArgPropertyResultCache: below);
        Assert.True(refused.IsError);
        Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(refused.Error));
        Assert.Equal(0, below.Accesses);
        AssertConserved(refusedBudget, "two .string reads one level below their boundary");

        var (plain, plainBudget) = Evaluator.RunCountedObserved(
            Ast("A = 7\nB = 8\nA, B"), new EvaluationLimits { MaxDepth = 1 });
        Assert.False(plain.IsError);
        Assert.Equal(1, plainBudget.PeakDepth);
        AssertConserved(plainBudget, "the same two properties read as values");
    }

    [Fact]
    public void NestedScopedRegions_UnwindTogetherOnInnerDepthFailure()
    {
        // A's property access, then B's (count's collection argument adds no level), then the
        // invocations f(3) down to f(0), whose count(A) asks for A's access again — refused at
        // level seven. Every admitted level above the refusal must still unwind.
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast("A = count(B)\nB = f(3)\nf(0) = count(A)\nf(n) = f(n - 1)\nA"),
            new EvaluationLimits { MaxDepth = 6 });

        Assert.True(result.IsError);
        Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(result.Error));
        Assert.Equal(6, budget.PeakDepth);
        AssertConserved(budget, "nested mixed regions after an inner depth failure");
    }

    // ── C. Balanced exactly once: exceptional unwind ─────────────────────────

    [Fact]
    public void InvocationDepth_IsReleasedOnException()
    {
        // Fault at the third nested property access: three charged invocation regions are
        // live when the CLR exception is thrown.
        var (thrown, budget) = RunFaulting<InvalidOperationException>(
            "A = B + 0\nB = C + 0\nC = 1\nA",
            faultAtAccess: 3,
            () => new InvalidOperationException("fault-injection"),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal("fault-injection", thrown.Message);
        Assert.Equal(3, budget.PeakDepth);
        AssertConserved(budget, "exception under three live invocations");
    }

    [Fact]
    public void PropertyAccessBehindASuppliedCell_IsReleasedOnException()
    {
        // `A = count(B)` stacks A's property access -> count's collection argument (a supplied
        // cell: no level) -> C's property access. `B = C` is an alias (M4★), which owns no
        // property access of its own, so the second cache access — and the second level — is C's.
        // Both levels are invocation levels; no argument level is entered.
        var (_, budget) = RunFaulting<InvalidOperationException>(
            "A = count(B)\nB = C\nC = 1\nA",
            faultAtAccess: 2,
            () => new InvalidOperationException("fault-injection"),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, "exception under two property accesses across count's collection argument");
    }

    /// <summary>
    /// A REAL argument-evaluation level on an exceptional unwind: the fault is thrown at A's
    /// access, the run's one, inside the receiver's argument level and A's own invocation, so
    /// both levels are live when it is thrown.
    /// </summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public void DotStringReceiverArgumentLevel_IsReleasedOnException(string site)
    {
        var (thrown, budget) = RunFaulting<InvalidOperationException>(
            DotStringReceiverProgram(site, "7"),
            faultAtAccess: 1,
            () => new InvalidOperationException("fault-injection"),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal("fault-injection", thrown.Message);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"exception under the argument level of the {site} .string receiver");
    }

    /// <summary>
    /// The fault fires BEFORE the production cache is consulted, so it unwinds from the
    /// charged region without the run-scoped cache having recorded a miss for that access.
    /// </summary>
    [Fact]
    public void InvocationDepth_IsReleasedOnExceptionBeforeCacheLookup()
    {
        var (_, budget) = RunFaulting<InvalidOperationException>(
            "A = B + 0\nB = C + 0\nC = 1\nA",
            faultAtAccess: 3,
            () => new InvalidOperationException("fault-injection"),
            FaultSite.BeforeCacheLookup,
            new EvaluationLimits { MaxDepth = 12 });

        AssertConserved(budget, "exception before cache lookup");
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void ScopedDepth_IsReleasedOnExceptionAtEveryNestingLevel(int faultAtAccess)
    {
        var (_, budget) = RunFaulting<InvalidOperationException>(
            "A = B + 0\nB = C + 0\nC = D + 0\nD = 1\nA",
            faultAtAccess,
            () => new InvalidOperationException("fault-injection"),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal(faultAtAccess, budget.PeakDepth);
        AssertConserved(budget, $"exception at nesting level {faultAtAccess}");
    }

    // ── D. Balanced exactly once: cancellation ───────────────────────────────

    /// <summary>
    /// <see cref="OperationCanceledException"/> is not special-cased anywhere in the
    /// evaluator: it must escape unchanged (never be translated into a language
    /// <see cref="EvalError"/>) and must leave the scoped protocol conserved.
    /// </summary>
    [Fact]
    public void InvocationDepth_IsReleasedOnCancellation()
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();

        var (thrown, budget) = RunFaulting<OperationCanceledException>(
            "A = B + 0\nB = C + 0\nC = 1\nA",
            faultAtAccess: 3,
            () => new OperationCanceledException(cts.Token),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal(cts.Token, thrown.CancellationToken);
        Assert.Equal(3, budget.PeakDepth);
        AssertConserved(budget, "cancellation under three live invocations");
    }

    [Fact]
    public void PropertyAccessBehindASuppliedCell_IsReleasedOnCancellation()
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();

        // The same two property-access levels as the exception case above.
        var (thrown, budget) = RunFaulting<OperationCanceledException>(
            "A = count(B)\nB = C\nC = 1\nA",
            faultAtAccess: 2,
            () => new OperationCanceledException(cts.Token),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal(cts.Token, thrown.CancellationToken);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, "cancellation under two property accesses across count's collection argument");
    }

    /// <summary>The cancellation case of <see cref="DotStringReceiverArgumentLevel_IsReleasedOnException"/>.</summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public void DotStringReceiverArgumentLevel_IsReleasedOnCancellation(string site)
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();

        var (thrown, budget) = RunFaulting<OperationCanceledException>(
            DotStringReceiverProgram(site, "7"),
            faultAtAccess: 1,
            () => new OperationCanceledException(cts.Token),
            limits: new EvaluationLimits { MaxDepth = 12 });

        Assert.Equal(cts.Token, thrown.CancellationToken);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"cancellation under the argument level of the {site} .string receiver");
    }

    // ── D2. The cell-less argument level of a hand-built plan ────────────────

    /// <summary>
    /// <c>Evaluator.ApplyBuiltinCountedResolved</c> and its asynchronous twin, applied to a HAND-BUILT plan: resolved
    /// arguments that carry an algorithm and no supplied cell. Every production construction of
    /// <see cref="Evaluator.ResolvedArgumentAlgorithm"/> supplies a cell (a call's supply, a builtin plan's arguments,
    /// a loop's state and its step), so only such a plan reaches the depth-only argument level of
    /// <c>EvalArgumentAlgOutputCounted</c> and <c>EvalArgumentAlgOutputCountedAsync</c>: from an <c>if</c> branch
    /// (<c>EvalResolvedArgumentCounted</c>) or from a sequence builtin's collection
    /// (<c>DemandSequenceBuiltinCallItemValue</c>).
    /// </summary>
    private delegate EvalResult<Evaluator.CountedResult> ApplyResolved(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private delegate ValueTask<EvalResult<Evaluator.CountedResult>> ApplyResolvedAsync(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private static readonly ApplyResolved ApplyHandBuiltPlan =
        EvaluatorMethod("ApplyBuiltinCountedResolved").CreateDelegate<ApplyResolved>();

    private static readonly ApplyResolvedAsync ApplyHandBuiltPlanAsync =
        EvaluatorMethod("ApplyBuiltinCountedResolvedAsync").CreateDelegate<ApplyResolvedAsync>();

    private static MethodInfo EvaluatorMethod(string name)
        => typeof(Evaluator).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)
            ?? throw new InvalidOperationException($"Evaluator.{name} was not found.");

    /// <summary>The two sites that demand a cell-less argument's value, on each twin.</summary>
    public static TheoryData<string, bool> CelllessArgumentSites() => new()
    {
        { "if branch", false },
        { "if branch", true },
        { "count collection", false },
        { "count collection", true },
    };

    /// <summary>A zero-parameter hand-built algorithm whose one output row is <paramref name="row"/>.</summary>
    private static Algorithm HandBuiltArgument(Expr row, params Property[] properties)
        => new Algorithm.User(Parent: null, ParameterPatterns: [], Opens: [], Properties: properties, Output: [row]);

    /// <summary>
    /// <c>{ P = 7 ⏎ P }</c>: its row reads its own property <c>P</c>, whose access, an invocation level inside the
    /// argument level, is the fault-injection seam.
    /// </summary>
    private static Algorithm ReadsItsOwnProperty()
        => HandBuiltArgument(new Expr.Resolve("P"), new Property("P", HandBuiltArgument(new Expr.Num(7))));

    /// <summary>
    /// <c>if(true, argument, 0)</c> or <c>count(argument)</c> over cell-less arguments, through the synchronous
    /// application or its asynchronous twin, in a context with <paramref name="budget"/> and <paramref name="cache"/>.
    /// </summary>
    private static async Task<EvalResult<Evaluator.CountedResult>> ApplyCelllessArgument(
        string site, bool asynchronous, Algorithm argument, EvaluationBudget budget, IZeroArgPropertyResultCache cache)
    {
        static Evaluator.ResolvedArgumentAlgorithm Cellless(Algorithm algorithm) => new(algorithm);
        var (builtin, args) = site switch
        {
            "if branch" => (BuiltinId.@if, new[]
            {
                Cellless(HandBuiltArgument(new Expr.BoolLiteral(true))),
                Cellless(argument),
                Cellless(HandBuiltArgument(new Expr.Num(0))),
            }),
            "count collection" => (BuiltinId.count, new[] { Cellless(argument) }),
            _ => throw new ArgumentOutOfRangeException(nameof(site), site, "no such cell-less argument site"),
        };
        Assert.All(args, static arg => Assert.Null(arg.Cell));

        var ctx = Evaluator.EvalCtx.Empty with
        {
            Budget = budget,
            Services = Evaluator.RunServices.Unconfigured with { ZeroArgPropertyResultCache = cache },
        };
        IReadOnlyList<(string Name, Result Value)> noValues = [];
        return asynchronous
            ? await ApplyHandBuiltPlanAsync(builtin, args, ctx, noValues)
            : ApplyHandBuiltPlan(builtin, args, ctx, noValues);
    }

    /// <summary>
    /// Applies a cell-less argument that reads its own property, whose one access throws <paramref name="fault"/> inside
    /// the argument level and the property's invocation level, and returns the escaped exception with the budget.
    /// </summary>
    private static async Task<(TException Thrown, EvaluationBudget Budget)> ApplyCelllessArgumentFaulting<TException>(
        string site, bool asynchronous, Exception fault)
        where TException : Exception
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 12 });
        var synchronousCache = new FaultingZeroArgPropertyResultCache(
            new RunScopedZeroArgPropertyResultCache(), faultAtAccess: 1, () => fault, FaultSite.InsideCachedEvaluation);
        var asynchronousCache = new ThrowingAsyncZeroArgPropertyResultCache(fault);
        IZeroArgPropertyResultCache cache = asynchronous ? asynchronousCache : synchronousCache;

        var thrown = await Assert.ThrowsAsync<TException>(
            () => ApplyCelllessArgument(site, asynchronous, ReadsItsOwnProperty(), budget, cache));

        Assert.Equal(1, asynchronous ? asynchronousCache.AsyncAccesses + asynchronousCache.SyncAccesses : synchronousCache.Accesses);
        return (thrown, budget);
    }

    /// <summary>
    /// The cell-less argument level on a structured-failure exit: the argument's row <c>1 / 0</c> fails while the level
    /// is live, and the level unwinds. The peak of one shows that the level was held; the <c>if</c> condition's own
    /// level was released before the branch's was entered.
    /// </summary>
    [Theory]
    [MemberData(nameof(CelllessArgumentSites))]
    public async Task CelllessArgumentLevel_IsReleasedOnStructuredFailure(string site, bool asynchronous)
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 12 });
        IZeroArgPropertyResultCache cache = asynchronous
            ? new PassThroughAsyncZeroArgPropertyResultCache()
            : new RunScopedZeroArgPropertyResultCache();

        var result = await ApplyCelllessArgument(
            site, asynchronous, HandBuiltArgument(new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0))), budget, cache);

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        Assert.Equal(1, budget.PeakDepth);
        AssertConserved(budget, $"structured failure under the cell-less argument level of the {site} (asynchronous: {asynchronous})");
    }

    /// <summary>The exception case: the fault unwinds through the argument level and the property's access.</summary>
    [Theory]
    [MemberData(nameof(CelllessArgumentSites))]
    public async Task CelllessArgumentLevel_IsReleasedOnException(string site, bool asynchronous)
    {
        var fault = new InvalidOperationException("fault-injection");
        var (thrown, budget) = await ApplyCelllessArgumentFaulting<InvalidOperationException>(site, asynchronous, fault);

        Assert.Same(fault, thrown);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"exception under the cell-less argument level of the {site} (asynchronous: {asynchronous})");
    }

    /// <summary>The cancellation case of <see cref="CelllessArgumentLevel_IsReleasedOnException"/>.</summary>
    [Theory]
    [MemberData(nameof(CelllessArgumentSites))]
    public async Task CelllessArgumentLevel_IsReleasedOnCancellation(string site, bool asynchronous)
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();

        var (thrown, budget) = await ApplyCelllessArgumentFaulting<OperationCanceledException>(
            site, asynchronous, new OperationCanceledException(cts.Token));

        Assert.Equal(cts.Token, thrown.CancellationToken);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"cancellation under the cell-less argument level of the {site} (asynchronous: {asynchronous})");
    }

    // ── D3. The .string receivers' argument level on the asynchronous twin route ──
    //
    // The cases of B, C and D for the twins EvalDotStringLexicalPropertyReceiverAsync, EvalAliasDotStringLexicalReceiverAsync
    // and EvalDotStringStructuralMemberReceiverAsync, which a run reaches with an asynchronous cache. Inside the twin
    // route's host-termination boundary a host exception travels up as the run's marker, so each level is released on a
    // failed return, and the entry rethrows the exception itself.

    /// <summary>The twin route's case of <see cref="DotStringReceiverArgumentLevel_IsReleasedOnStructuredFailure"/>.</summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public async Task DotStringReceiverArgumentLevel_OnTheTwinRoute_IsReleasedOnStructuredFailure(string site)
    {
        var cache = new PassThroughAsyncZeroArgPropertyResultCache();
        var (result, budget) = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
            Ast(DotStringReceiverProgram(site, "1 / 0")), new EvaluationLimits { MaxDepth = 8 }, zeroArgPropertyResultCache: cache));

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        Assert.Equal((1, 0), (cache.AsyncAccesses, cache.SyncAccesses));
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"structured failure under the argument level of the {site} .string receiver, twin route");
    }

    /// <summary>The twin route's case of <see cref="DotStringReceiverArgumentLevel_IsReleasedOnException"/>.</summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public async Task DotStringReceiverArgumentLevel_OnTheTwinRoute_IsReleasedOnException(string site)
    {
        var fault = new InvalidOperationException("fault-injection");
        var (thrown, budget) = await RunTwinRouteFaulting<InvalidOperationException>(site, fault);

        Assert.Same(fault, thrown);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"exception under the argument level of the {site} .string receiver, twin route");
    }

    /// <summary>The twin route's case of <see cref="DotStringReceiverArgumentLevel_IsReleasedOnCancellation"/>.</summary>
    [Theory]
    [MemberData(nameof(DotStringReceiverSites))]
    public async Task DotStringReceiverArgumentLevel_OnTheTwinRoute_IsReleasedOnCancellation(string site)
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();

        var (thrown, budget) = await RunTwinRouteFaulting<OperationCanceledException>(site, new OperationCanceledException(cts.Token));

        Assert.Equal(cts.Token, thrown.CancellationToken);
        Assert.Equal(2, budget.PeakDepth);
        AssertConserved(budget, $"cancellation under the argument level of the {site} .string receiver, twin route");
    }

    /// <summary>
    /// Runs the <paramref name="site"/> receiver's program on the twin route with a cache whose one access, A's, throws
    /// <paramref name="fault"/>, and returns the exception the entry rethrows with the run's budget.
    /// </summary>
    private static async Task<(TException Thrown, EvaluationBudget Budget)> RunTwinRouteFaulting<TException>(
        string site, Exception fault)
        where TException : Exception
    {
        var cache = new ThrowingAsyncZeroArgPropertyResultCache(fault);
        var thrown = await Assert.ThrowsAsync<TException>(async () => await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(
                Ast(DotStringReceiverProgram(site, "7")), new EvaluationLimits { MaxDepth = 12 }, zeroArgPropertyResultCache: cache)));

        Assert.Equal((1, 0), (cache.AsyncAccesses, cache.SyncAccesses));
        Assert.NotNull(cache.ObservedBudget);
        return (thrown, cache.ObservedBudget!);
    }

    // A fault inside a fused pipeline's predicate, and inside a fused range bound, is a row of the
    // E4 matrix (FaultOnTheDirectRangeAndEagerFusedRoutes_…): the "direct range" rows at access 1
    // throw an exception and a cancellation inside the predicate's call and K's access, and the
    // "direct range alias bound" and "direct range bound" rows throw them inside the bound's
    // property accesses, with the same release, depth and identity checks and more.

    // ── E. Fused pipeline and range optimizer regions ────────────────────────

    /// <summary>
    /// The direct-range optimizer evaluates the range bounds itself, through the same supply
    /// cells as an ordinary range call: neither the committed fused region nor a bound holds
    /// a depth level of its own. The levels live in a bound are its property accesses, and a
    /// fault there must release them (the E4 rows "direct range alias bound" and "direct range
    /// bound" throw an exception and a cancellation there).
    ///
    /// <para>The bound is written <c>N</c> with <c>N = M</c>: an alias (M4★) owns no
    /// property access, so the run's one property access — and its one level — is M's, read
    /// through the bound's supply cell.</para>
    /// </summary>
    private const string FusedRangeBoundProgram =
        "N = M\nM = 6\nP(x) = x > 2\nrange(1, N).filter(P).count";

    /// <summary>
    /// The bound written as a calculation, <c>N = M + 0</c>: N's property access is level
    /// one and M's, inside N's body, is level two — the run's peak, since a predicate call
    /// holds one level.
    /// </summary>
    private const string FusedNestedRangeBoundProgram =
        "N = M + 0\nM = 6\nP(x) = x > 2\nrange(1, N).filter(P).count";

    /// <summary>Proves the program under test really does fuse through the DIRECT RANGE source.</summary>
    private static void AssertFusesThroughTheDirectRangeSource(string program)
    {
        var diagnostics = new SequencePipelineDiagnostics();
        var (result, _) = Evaluator.RunCountedObserved(
            Ast(program), new EvaluationLimits { MaxDepth = 12 }, sequenceDiagnostics: diagnostics);
        Assert.False(result.IsError);
        Assert.Equal(1, diagnostics.FilterCountFusionHits);
        Assert.Equal(0, diagnostics.FilterCountFusionFallbacks);
        Assert.Equal(0, diagnostics.DirectRangeFusionFallbacks);
    }

    /// <summary>
    /// A structured failure inside a fused range bound: the level is N's property access, which
    /// unwinds; the range optimizer holds none of its own.
    /// </summary>
    [Fact]
    public void FusedRangeBoundPropertyAccess_IsReleasedOnStructuredFailure()
    {
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast("N = 1 / 0\nP(x) = x > 2\nrange(1, N).filter(P).count"),
            new EvaluationLimits { MaxDepth = 12 });

        Assert.True(result.IsError);
        Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
        AssertConserved(budget, "structured failure inside a fused range bound");
    }

    /// <summary>
    /// A depth refusal INSIDE a range bound. Neither the fused region nor the bound holds a
    /// level, so the levels are the bound's property accesses: with
    /// <see cref="FusedNestedRangeBoundProgram"/> a ceiling of one admits N's access and
    /// refuses M's, inside N's body, which must reject cleanly and leave nothing held; the
    /// exact boundary, two, succeeds. (With the alias bound of
    /// <see cref="FusedRangeBoundProgram"/> the peak is one, the smallest ceiling there is, so
    /// nothing below it could be refused.)
    /// </summary>
    [Fact]
    public void FusedRangeBoundPropertyAccess_IsReleasedWhenTheNestedBoundReadIsRefused()
    {
        AssertFusesThroughTheDirectRangeSource(FusedNestedRangeBoundProgram);

        var (unlimited, unlimitedBudget) = Evaluator.RunCountedObserved(
            Ast(FusedNestedRangeBoundProgram), new EvaluationLimits { MaxDepth = 12 });
        Assert.False(unlimited.IsError);
        var boundary = unlimitedBudget.PeakDepth;
        Assert.Equal(2, boundary);

        for (var maxDepth = 1; maxDepth < boundary; maxDepth++)
        {
            var (result, budget) = Evaluator.RunCountedObserved(
                Ast(FusedNestedRangeBoundProgram), new EvaluationLimits { MaxDepth = maxDepth });
            Assert.True(result.IsError, $"MaxDepth={maxDepth} must reject below the boundary {boundary}");
            Assert.IsType<EvalError.EvaluationDepthExceeded>(Innermost(result.Error));
            AssertConserved(budget, $"fused range pipeline rejected at MaxDepth={maxDepth}");
        }

        var (atBoundary, atBoundaryBudget) = Evaluator.RunCountedObserved(
            Ast(FusedNestedRangeBoundProgram), new EvaluationLimits { MaxDepth = boundary });
        Assert.False(atBoundary.IsError);
        AssertConserved(atBoundaryBudget, "fused range pipeline at its exact depth boundary");
    }

    /// <summary>
    /// The committed fused region holds no depth level of its own — its commit point is the
    /// elided <c>filter</c> stage head's expression checkpoint, and nothing in
    /// <c>SequencePipelineOptimizer</c> enters a level — so an EXCEPTION escaping it, like a
    /// structured error returned from it
    /// (<c>BudgetCrossTalkMatrixTests.CommittedSourceFailure_HasNoTransportDepthAndPreservesInvocationCapacity</c>
    /// pins the structured case), leaves the depth untouched: no peak, nothing to release. The
    /// zero peak is the assertion: a level entered there would show as a peak even if it were
    /// released. Driven through the optimizer's own service seam so the fault lands exactly in
    /// the committed region.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FusedPipelineCommittedRegion_HoldsNoDepth_WhenAnExceptionEscapesIt(bool cancellation)
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();
        Func<Exception> fault = cancellation
            ? () => new OperationCanceledException(cts.Token)
            : () => new InvalidOperationException("fault-injection");

        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 4 });
        var ctx = Evaluator.EvalCtx.Empty with { Budget = budget };

        var thrown = Assert.Throws(
            cancellation ? typeof(OperationCanceledException) : typeof(InvalidOperationException),
            () => SequencePipelineOptimizer.TryExecute(
                FusedRangeCountInvocation(),
                FaultingRangeServices(fault),
                ctx,
                [],
                diagnostics: null,
                out _));

        Assert.NotNull(thrown);
        Assert.Equal(0, budget.PeakDepth);
        AssertConserved(budget, "exception escaping the committed fused region");
    }

    /// <summary>
    /// The same for the GENERIC (non-range) fused source, whose committed region evaluates
    /// the dot receiver instead of range bounds.
    /// </summary>
    [Fact]
    public void FusedPipelineGenericSourceRegion_HoldsNoDepth_WhenTheSourceThrows()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 4 });
        var ctx = Evaluator.EvalCtx.Empty with { Budget = budget };
        var source = new Expr.Resolve("Values");
        var filter = new Expr.DotCall(
            source, "filter", OutputBundle.From([new Expr.Resolve("Predicate")]));
        var invocation = SequencePipelineInvocation.DotCall(new Expr.DotCall(filter, "count"));
        var predicate = new Algorithm.User(null, [new CaptureParameterPattern("x")], [], [], [new Expr.Num(1)]);

        var services = new SequencePipelineEvaluationServices(
            GetDotCallLexicalBuiltinFallbackReason: (_, _) => null,
            EvaluateDotReceiverIterationItems: _ => throw new InvalidOperationException("fault-injection"),
            ResolveArgumentAlgorithms: _ => EvalResult<IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm>>.Ok(
                [new Evaluator.ResolvedArgumentAlgorithm(predicate)]),
            ResolveAlgorithm: _ => EvalResult<Algorithm>.Ok(new Algorithm.User(null, [], [], [], [])),
            EvaluateRangeCallArguments: (_, _, _) =>
                throw new Xunit.Sdk.XunitException("range evaluation must not run"));

        Assert.Throws<InvalidOperationException>(() => SequencePipelineOptimizer.TryExecute(
            invocation, services, ctx, [], diagnostics: null, out _));

        Assert.Equal(0, budget.PeakDepth);
        AssertConserved(budget, "exception escaping the committed generic fused region");
    }

    /// <summary>
    /// An optimizer that never reaches the commit point must leave the budget untouched — no
    /// stage-head checkpoint, and no depth (committing would charge none either) — so a later
    /// exact-boundary region still gets its full capacity.
    /// </summary>
    [Fact]
    public void UncommittedOptimizerFallback_ReleasesNothing()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 3 });
        var ctx = Evaluator.EvalCtx.Empty with
        {
            Budget = budget,
            Services = Evaluator.RunServices.Unconfigured with { EnableSequencePipelineOptimization = false },
        };

        var handled = SequencePipelineOptimizer.TryExecute(
            FusedRangeCountInvocation(),
            FaultingRangeServices(() => new Xunit.Sdk.XunitException("committed region must not run")),
            ctx,
            [],
            diagnostics: null,
            out _);

        Assert.False(handled);
        Assert.Equal(0, budget.PeakDepth);
        AssertConserved(budget, "uncommitted optimizer fallback");
    }

    private static SequencePipelineInvocation FusedRangeCountInvocation()
    {
        var range = new Expr.Call(
            new Expr.Resolve("range"),
            OutputBundle.From([new Expr.Num(1), new Expr.Num(3)]));
        var filter = new Expr.DotCall(
            range, "filter", OutputBundle.From([new Expr.Resolve("Predicate")]));
        return SequencePipelineInvocation.DotCall(new Expr.DotCall(filter, "count"));
    }

    private static SequencePipelineEvaluationServices FaultingRangeServices(Func<Exception> fault)
    {
        var predicate = new Algorithm.User(null, [new CaptureParameterPattern("x")], [], [], [new Expr.Num(1)]);
        return new SequencePipelineEvaluationServices(
            GetDotCallLexicalBuiltinFallbackReason: (_, _) => null,
            EvaluateDotReceiverIterationItems: _ =>
                throw new Xunit.Sdk.XunitException("generic source must not run for a direct range"),
            ResolveArgumentAlgorithms: _ => EvalResult<IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm>>.Ok(
                [new Evaluator.ResolvedArgumentAlgorithm(predicate)]),
            ResolveAlgorithm: _ => EvalResult<Algorithm>.Ok(new Algorithm.Builtin(BuiltinId.@range)),
            EvaluateRangeCallArguments: (_, _, _) => throw fault());
    }

    // ── E2. Callback regions ─────────────────────────────────────────────────

    /// <summary>
    /// Every callback dispatch is its own charged invocation. A callback that fails —
    /// structurally, or by exhausting the depth budget itself — must release its own level
    /// and every level held by its enclosing calls.
    /// </summary>
    [Theory]
    [InlineData("[1, 2, 3].map(F)\nF(x) = x / 0")]
    [InlineData("[1, 2, 3].filter(F)\nF(x) = x / 0")]
    [InlineData("[1, 2, 3].reduce(F, 0)\nF(a, b) = a / 0")]
    [InlineData("range(1, 4).filter(F).count\nF(x) = x / 0")]
    [InlineData("[1, 2, 3].map(F)\nF(x) = R\nR = R")]
    [InlineData("[1, 2, 3].reduce(F, 0)\nF(a, b) = R\nR = R")]
    public void CallbackDepth_IsReleasedOnCallbackFailure(string program)
    {
        foreach (var optimizations in new[] { false, true })
        {
            var (result, budget) = Evaluator.RunCountedObserved(
                Ast(program), new EvaluationLimits { MaxDepth = 8 }, enableOptimizations: optimizations);
            Assert.True(result.IsError);
            AssertConserved(budget, $"{program} (optimizations={optimizations})");
        }
    }

    /// <summary>
    /// The composite shape: a fused pipeline (which holds no level of its own), a predicate
    /// invocation inside it, the <c>Inner</c> invocation inside that, and a nested fused
    /// pipeline in Inner's body whose predicate fails. Everything unwinds.
    /// </summary>
    [Fact]
    public void NestedPipelineInsideAFusedPredicate_UnwindsEveryLevel()
    {
        const string Program =
            "Inner(k) = range(1, k).filter(Q).count\n" +
            "Q(y) = y / 0\n" +
            "P(x) = Inner(x) > 0\n" +
            "range(1, 3).filter(P).count";

        foreach (var optimizations in new[] { false, true })
        {
            var (result, budget) = Evaluator.RunCountedObserved(
                Ast(Program), new EvaluationLimits { MaxDepth = 16 }, enableOptimizations: optimizations);
            Assert.True(result.IsError);
            Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
            AssertConserved(budget, $"nested fused pipeline failure (optimizations={optimizations})");
        }
    }

    // ── E3. Fused filter→count over a receiver evaluated on demand ───────────

    /// <summary>The cumulative counters and the admitted peaks of one budget, compared as one value.</summary>
    private readonly record struct ChargedWork(
        long Steps,
        long ExpressionCheckpoints,
        int PeakDepth,
        int PeakLoopNesting,
        long MaterializedItems,
        long MaterializedStringChars)
    {
        public static ChargedWork Of(EvaluationBudget budget)
            => new(
                budget.ConsumedSteps,
                budget.ConsumedExpressionCheckpoints,
                budget.PeakDepth,
                budget.PeakLoopNesting,
                budget.MaterializedItems,
                budget.MaterializedStringChars);
    }

    private sealed record CacheAccess(string Property, int Depth, int Loops, ChargedWork Work)
    {
        public FaultSite Site { get; set; }

        public static CacheAccess At(ZeroArgPropertyExecution execution, FaultSite site)
        {
            var budget = (EvaluationBudget)execution.RunIdentity;
            return new(execution.Binding.Name, budget.CurrentDepth, budget.CurrentLoopNesting, ChargedWork.Of(budget))
            {
                Site = site,
            };
        }
    }

    /// <summary>
    /// Changes no access. For each one it records the property read, the depth held, the loops
    /// running and the work charged at the moment the cache is consulted: what a fault thrown at
    /// that access must leave behind when the unwind neither charges nor refunds anything.
    /// </summary>
    private sealed class WorkRecordingZeroArgPropertyResultCache(IZeroArgPropertyResultCache inner)
        : IZeroArgPropertyResultCache
    {
        public List<CacheAccess> Accesses { get; } = [];

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            var access = CacheAccess.At(execution, FaultSite.BeforeCacheLookup);
            Accesses.Add(access);
            return inner.GetOrEvaluate(execution, () =>
            {
                access.Site = FaultSite.InsideCachedEvaluation;
                return evaluate();
            });
        }

        // CACHE-PUB-1: an explicit zero-supply invocation keeps the inner cache's publication law; it is
        // no read-seam access, so this cache's read bookkeeping is unchanged.
        public EvalResult<ZeroArgPropertyResult> Invoke(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => inner.Invoke(execution, evaluate);
    }

    // The written forms of one filter→count pipeline, named as the optimizer records them.
    private const string DotFilterDotCount = "dot-filter-dot-count";
    private const string PlainCountDotFilter = "plain-count-dot-filter";
    private const string PlainCountPlainFilter = "plain-count-plain-filter";

    // How a fused pipeline reads its source, as the optimizer records it.
    private const string DirectRangeSourceExecution = "direct range iteration";
    private const string EagerSourceExecution = "eager source collection";

    /// <summary>
    /// <paramref name="source"/>, whose last line is written <c>R.filter(P).count</c>, with that line
    /// written in <paramref name="form"/>: as it is, as <c>count(R.filter(P))</c>, or as
    /// <c>count(filter(R, P))</c>.
    /// </summary>
    private static string Spelled(string source, string form)
    {
        var lineStart = source.LastIndexOf('\n') + 1;
        var pipeline = source[lineStart..];
        Assert.EndsWith(").count", pipeline);
        var filterAt = pipeline.LastIndexOf(".filter(", StringComparison.Ordinal);
        Assert.True(filterAt > 0, pipeline);
        var receiver = pipeline[..filterAt];
        var predicate = pipeline[(filterAt + ".filter(".Length)..^").count".Length];
        return source[..lineStart] + form switch
        {
            DotFilterDotCount => pipeline,
            PlainCountDotFilter => $"count({receiver}.filter({predicate}))",
            PlainCountPlainFilter => $"count(filter({receiver}, {predicate}))",
            _ => throw new ArgumentOutOfRangeException(nameof(form), form, "no such written form"),
        };
    }

    /// <summary>One site of <see cref="LazyBranchSites"/>; <c>LoopRounds</c> is 0 when no loop built the receiver.</summary>
    private sealed record LazyBranchSite(
        string Source,
        int Count,
        int Accesses,
        long ItemsDuringTheScan,
        long StepsAtCompletion,
        long ItemsAtCompletion,
        int LoopRounds = 0);

    /// <summary>
    /// A written <c>R.filter(P).count</c> — or <c>count(R.filter(P))</c>, the same pipeline in the
    /// plain count form — whose receiver is a list evaluated on demand (lazy collections, issue
    /// #204), so fusion runs <c>SequencePipelineOptimizer.ExecuteLazyFilterCount</c>: each position
    /// is discovered, read and judged in turn. Every zero-argument property access of the program is
    /// the read of <c>K</c>, made by the one step named in the key, so the n-th access is inside the
    /// n-th such step: the counted predicate judging a position, the mapper or the deferred literal
    /// cell computing the position's value, or the verdict of a scan below discovering it — below a
    /// <c>take</c> prefix, which asks its source for no position past its limit, or in a stack of
    /// scans a loop built, one per round. The range (and a <c>map</c> stage of it, and a prefix of
    /// that) or the literal reserves its items before the scan starts; an inner scan reserves its
    /// matches when it is asked past its last candidate, which a prefix that stops at its limit
    /// never does, and the counted filter reserves what it kept after its last verdict.
    /// </summary>
    private static readonly Dictionary<string, LazyBranchSite> LazyBranchSites = new()
    {
        ["predicate"] = new("K = 3\nP(x) = x > K\nrange(1, 6).map({ x + 1 }).filter(P).count", 4, 6, 12, 18, 16),
        ["mapper"] = new("K = 1\nrange(1, 6).map({ x + K }).filter({ x > 3 }).count", 4, 6, 12, 18, 16),
        ["inner scan"] = new("K = 1\nrange(1, 6).filter({ x > K }).filter({ x mod 2 == 0 }).count", 3, 6, 6, 17, 14),
        ["deferred cell"] = new("K = 1\nS(k) = k + K\n[S(1), S(2), S(3)].filter({ x > 2 }).count", 2, 3, 3, 9, 5),
        // Nine range items, nine mapped and the prefix's four before the scan; the mapper runs for the
        // prefix's four positions only.
        ["take prefix of a map"] = new("K = 1\nrange(1, 9).map({ x + K }).take(4).filter({ x > 3 }).count", 2, 4, 22, 12, 24),
        // Nine range items before the scan, and nothing more until the counted filter's two: the scan
        // below the prefix judges no candidate past its third match.
        ["take prefix of a scan"] = new("K = 1\nrange(1, 9).filter({ x > K }).take(3).filter({ x mod 2 == 0 }).count", 2, 4, 9, 11, 11),
        // The loop's three rounds stack three scans over the literal; building a stage reads nothing,
        // so the loop has ended before the first verdict. Three literal items before the scan; each
        // scan's three matches and the counted filter's two after it.
        ["stacked scans"] = new("K = 0\nStep(xs) = xs.filter{x >= K}\nrepeat(Step([0, 1, 2]), 3).filter({ x > 0 }).count", 2, 9, 3, 24, 14, LoopRounds: 3),
    };

    public static TheoryData<string, string, int, long, bool> LazyBranchFaults()
    {
        // (site, the faulting access, the steps charged when it is consulted). A step is one admitted
        // invocation — a callback call or a property access — or one loop round.
        (string Site, int FaultAtAccess, long Steps)[] faults =
        [
            // n mapper calls, n predicate calls and n reads of K.
            ("predicate", 1, 3), ("predicate", 4, 12), ("predicate", 6, 18),
            // n mapper calls and n reads of K; the predicate has judged the n - 1 earlier positions.
            ("mapper", 1, 2), ("mapper", 4, 11), ("mapper", 6, 17),
            // n verdicts of the scan below and n reads of K; that scan rejects only its first candidate,
            // so the counted predicate has judged none of the candidates at the first access and the
            // n - 2 earlier matches from the second access on.
            ("inner scan", 1, 2), ("inner scan", 4, 10), ("inner scan", 6, 16),
            // n calls of S and n reads of K; the predicate has judged the n - 1 earlier positions.
            ("deferred cell", 1, 2), ("deferred cell", 2, 5), ("deferred cell", 3, 8),
            // As for the mapper, below the prefix: its last position is the fourth access.
            ("take prefix of a map", 1, 2), ("take prefix of a map", 3, 8), ("take prefix of a map", 4, 11),
            // As for the inner scan, below the prefix: the fourth candidate is its third match, the last.
            ("take prefix of a scan", 1, 2), ("take prefix of a scan", 2, 4), ("take prefix of a scan", 4, 10),
            // The three rounds, then a verdict and a read of K per scan per candidate, innermost scan
            // first, and the counted predicate's call on each earlier candidate: the innermost scan's
            // first verdict, the middle scan's verdict on the second candidate and the outermost scan's
            // on the last.
            ("stacked scans", 1, 5), ("stacked scans", 5, 14), ("stacked scans", 9, 23),
        ];

        var data = new TheoryData<string, string, int, long, bool>();
        foreach (var (site, faultAtAccess, steps) in faults)
        {
            foreach (var form in new[] { DotFilterDotCount, PlainCountDotFilter })
            {
                data.Add(site, form, faultAtAccess, steps, false);
                data.Add(site, form, faultAtAccess, steps, true);
            }
        }

        return data;
    }

    /// <summary>
    /// One run that must end by throwing <paramref name="injected"/> itself from its
    /// <paramref name="faultAtAccess"/>-th property access, with no access after it. Returns the
    /// run's budget, the optimizers' records of it and the production cache it used.
    /// </summary>
    private static (EvaluationBudget Budget, SequencePipelineDiagnosticsSnapshot Route, LoopOptimizationDiagnosticsSnapshot Loops, RunScopedZeroArgPropertyResultCache Cache) RunThrowing(
        Expr program,
        int faultAtAccess,
        CacheAccess expectedAccess,
        Exception injected,
        EvaluationLimits limits,
        bool fusion,
        bool loopOptimization = true)
    {
        var shared = new RunScopedZeroArgPropertyResultCache();
        var cache = new FaultingZeroArgPropertyResultCache(shared, faultAtAccess, () => injected, expectedAccess.Site);
        var route = new SequencePipelineDiagnostics();
        var loops = new LoopOptimizationDiagnostics();

        var thrown = Assert.ThrowsAny<Exception>(() =>
            Evaluator.RunCountedObserved(
                program, limits, fusion, cache, loops, route, enableLoopOptimization: loopOptimization));

        // Never translated, wrapped or replaced: a cancellation keeps its token with its identity.
        Assert.Same(injected, thrown);
        Assert.Equal(faultAtAccess, cache.Accesses);
        Assert.Equal(expectedAccess, cache.FaultAccess);
        Assert.Equal(0, shared.ActiveOwnerCount);
        var budget = Assert.IsType<EvaluationBudget>(cache.ObservedBudget);
        // A seam fault leaves the run's resource budget available for the full depth-capacity probe.
        Assert.Null(budget.CheckContinuation());
        return (budget, route.GetSnapshot(), loops.GetSnapshot(), shared);
    }

    // Both ceilings admit every control and leave a small, measurable allowance after each fault.
    private const int MatrixStepLimit = 32;
    private const int MatrixItemLimit = 32;
    private static readonly EvaluationLimits MatrixLimits = new()
    {
        MaxDepth = 12,
        MaxSteps = MatrixStepLimit,
        MaxMaterializedItems = MatrixItemLimit,
    };

    private static void AssertRemainingBudget(EvaluationBudget budget, ChargedWork atFault, string what)
    {
        Assert.Equal(atFault, ChargedWork.Of(budget));
        Assert.Null(budget.TryReserveCollection(MatrixItemLimit - atFault.MaterializedItems));
        for (var step = atFault.Steps; step < MatrixStepLimit; step++)
            Assert.Null(budget.TryChargeStep());

        Assert.Equal((long)MatrixStepLimit, budget.ConsumedSteps);
        Assert.Equal((long)MatrixItemLimit, budget.MaterializedItems);
        // The depth probe deliberately reaches a terminal refusal. It runs last.
        Assert.Null(budget.CheckContinuation());
        AssertConserved(budget, what);
    }

    /// <summary>
    /// The optimizer's record of a run whose one pipeline, written in <paramref name="form"/>, fused
    /// and read its source as <paramref name="sourceExecution"/> says. The branch records its
    /// pipeline when it starts and its execution when it has finished scanning, so a pipeline built
    /// and not executed is a branch the run left while it was still scanning.
    /// </summary>
    private static void AssertFusedBranch(
        SequencePipelineDiagnosticsSnapshot route,
        string form,
        string sourceExecution,
        bool completed)
    {
        Assert.Equal(1, route.FilterCountFusionHits);
        Assert.Equal(0, route.FilterCountFusionFallbacks);
        Assert.Equal(sourceExecution == DirectRangeSourceExecution ? 1 : 0, route.DirectRangeFusionHits);
        if (sourceExecution == DirectRangeSourceExecution)
            Assert.Equal(0, route.DirectRangeFusionFallbacks);
        var pipeline = Assert.Single(route.Pipelines);
        Assert.True(pipeline.Optimized, pipeline.FallbackReason);
        Assert.Equal(form, pipeline.Form);
        Assert.Equal(sourceExecution, pipeline.SourceExecution);
        Assert.Equal(1, pipeline.BuildCount);
        Assert.Equal(completed ? 1 : 0, pipeline.ExecutionCount);
    }

    /// <summary>The optimizer's record of a run with fusion off: the generic composition of <paramref name="form"/> ran.</summary>
    private static void AssertGenericComposition(SequencePipelineDiagnosticsSnapshot route, string form)
    {
        Assert.Equal(0, route.FilterCountFusionHits);
        Assert.Equal("sequence pipeline optimization disabled", Assert.Single(route.FallbackReasons).Key);
        var pipeline = Assert.Single(route.Pipelines);
        Assert.False(pipeline.Optimized);
        Assert.Equal(form, pipeline.Form);
    }

    /// <summary>
    /// The loop optimizer's record of a run: no loop at all when <paramref name="rounds"/> is 0, and
    /// otherwise one planned loop that ran <paramref name="rounds"/> rounds.
    /// </summary>
    private static void AssertPlannedRounds(LoopOptimizationDiagnosticsSnapshot loops, int rounds)
    {
        if (rounds == 0)
        {
            Assert.Equal(0, loops.LoopExecutions);
            return;
        }

        Assert.Equal(1, loops.OptimizedLoopHits);
        Assert.Equal(0, loops.OptimizedLoopFallbacks);
        Assert.Equal(1, loops.LoopExecutions);
        Assert.Equal(rounds, loops.LoopIterations);
    }

    private static Exception InjectedFault(bool cancellation, CancellationToken token)
        => cancellation
            ? new OperationCanceledException(token)
            : new InvalidOperationException("fault-injection");

    /// <summary>
    /// An exception or a cancellation thrown through the cache seam INSIDE the fused branch that
    /// reads a receiver position by position. The unfaulted fused run is the control: it completes
    /// that branch, and its cache records the depth held and the work charged at every access. The
    /// faulted fused run must have entered the same branch and left it unfinished, with the injected
    /// exception itself, every scoped level released and exactly the work the control had charged at
    /// that access: nothing refunded, nothing charged by the unwind, and the kept items never
    /// reserved. The generic composition, faulted at the same access, is the second control: it
    /// builds the stage instead and leaves the same counters. A later run through the cache the
    /// faulted run used agrees with the control. Both forms that fuse a lazy receiver run every
    /// site: <c>R.filter(P).count</c> and <c>count(R.filter(P))</c>.
    /// </summary>
    [Theory]
    [MemberData(nameof(LazyBranchFaults))]
    public void FaultInsideTheFusedLazyReceiverBranch_ReleasesEveryScopedLevel_AndKeepsTheWorkChargedSoFar(
        string site, string form, int faultAtAccess, long stepsAtTheFault, bool cancellation)
    {
        var (source, count, accesses, itemsDuringTheScan, stepsAtCompletion, itemsAtCompletion, loopRounds) = LazyBranchSites[site];
        var program = Ast(Spelled(source, form));
        var limits = MatrixLimits;
        var what = $"{site} ({form})";

        var recording = new WorkRecordingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var completeRoute = new SequencePipelineDiagnostics();
        var completeLoops = new LoopOptimizationDiagnostics();
        var (complete, completeBudget) = Evaluator.RunCountedObserved(
            program,
            limits,
            zeroArgPropertyResultCache: recording,
            loopDiagnostics: completeLoops,
            sequenceDiagnostics: completeRoute);
        Assert.False(complete.IsError);
        Assert.Equal(new Result.Atom(count), complete.Value.Value);
        AssertFusedBranch(completeRoute.GetSnapshot(), form, LazyReceiverFilterCountFusionTests.LazySourceExecution, completed: true);
        AssertPlannedRounds(completeLoops.GetSnapshot(), loopRounds);
        Assert.Equal(accesses, recording.Accesses.Count);
        var completeWork = ChargedWork.Of(completeBudget);
        Assert.Equal(stepsAtCompletion, completeWork.Steps);
        Assert.Equal(itemsAtCompletion, completeWork.MaterializedItems);
        AssertConserved(completeBudget, $"{what}: unfaulted fused run");

        // Two scoped levels are live at every access: the callback (or S) and the read of K. A loop
        // that built the receiver has ended before the scan reads any position.
        var access = recording.Accesses[faultAtAccess - 1];
        Assert.Equal("K", access.Property);
        Assert.Equal(faultAtAccess == 1 ? FaultSite.InsideCachedEvaluation : FaultSite.BeforeCacheLookup, access.Site);
        Assert.Equal(2, access.Depth);
        Assert.Equal(0, access.Loops);
        Assert.Equal(loopRounds == 0 ? 0 : 1, access.Work.PeakLoopNesting);

        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var injected = InjectedFault(cancellation, cts.Token);
        var fused = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: true);
        AssertFusedBranch(fused.Route, form, LazyReceiverFilterCountFusionTests.LazySourceExecution, completed: false);
        AssertPlannedRounds(fused.Loops, loopRounds);
        var fusedWork = ChargedWork.Of(fused.Budget);
        Assert.Equal(stepsAtTheFault, fusedWork.Steps);
        Assert.Equal(access.Depth, fusedWork.PeakDepth);
        Assert.Equal(itemsDuringTheScan, fusedWork.MaterializedItems);
        Assert.True(fusedWork.MaterializedItems < completeWork.MaterializedItems);
        AssertRemainingBudget(fused.Budget, access.Work, $"{what}: fault at access {faultAtAccess} inside the fused lazy branch");

        var generic = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: false);
        AssertGenericComposition(generic.Route, form);
        AssertPlannedRounds(generic.Loops, loopRounds);
        AssertRemainingBudget(generic.Budget, fusedWork, $"{what}: fault at access {faultAtAccess} inside the generic stage");

        var (rerun, rerunBudget) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: fused.Cache);
        Assert.False(rerun.IsError);
        Assert.Equal(complete.Value.Value, rerun.Value.Value);
        Assert.Equal(completeWork, ChargedWork.Of(rerunBudget));
        AssertConserved(rerunBudget, $"{what}: run reusing the cache of the faulted fused run");
    }

    /// <summary>
    /// Control for the route assertion above: the same record tells apart a fault BEFORE the branch.
    /// Here the receiver is a property holding the lazy list, so the committed pipeline reads it
    /// through the seam (access 1) before any position is read, and the predicate's first read of
    /// <c>K</c> is access 2. A fault at access 1 leaves no fused pipeline on record; a fault at
    /// access 2 leaves the unfinished lazy branch. Both release every level and leave the counters
    /// the generic composition leaves.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FaultWhileTheLazyReceiverItselfIsRead_PrecedesTheBranch_AndReleasesEveryScopedLevel(bool cancellation)
    {
        var program = Ast("K = 3\nP(x) = x > K\nR = range(1, 6).map({ x + 1 })\nR.filter(P).count");
        var limits = new EvaluationLimits { MaxDepth = 12 };

        var recording = new WorkRecordingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var completeRoute = new SequencePipelineDiagnostics();
        var (complete, _) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: recording, sequenceDiagnostics: completeRoute);
        Assert.False(complete.IsError);
        Assert.Equal(new Result.Atom(4), complete.Value.Value);
        AssertFusedBranch(completeRoute.GetSnapshot(), DotFilterDotCount, LazyReceiverFilterCountFusionTests.LazySourceExecution, completed: true);

        // R once, then K once per position.
        Assert.Equal(7, recording.Accesses.Count);

        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var injected = InjectedFault(cancellation, cts.Token);

        foreach (var faultAtAccess in new[] { 1, 2 })
        {
            // Each is the first read of its property (R, then K).
            var access = recording.Accesses[faultAtAccess - 1];
            Assert.Equal(FaultSite.InsideCachedEvaluation, access.Site);
            var fused = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: true);
            if (faultAtAccess == 1)
            {
                Assert.Equal(0, fused.Route.FilterCountFusionHits);
                Assert.Equal(0, fused.Route.FilterCountFusionFallbacks);
                Assert.Empty(fused.Route.Pipelines);
            }
            else
            {
                AssertFusedBranch(fused.Route, DotFilterDotCount, LazyReceiverFilterCountFusionTests.LazySourceExecution, completed: false);
            }

            var fusedWork = ChargedWork.Of(fused.Budget);
            Assert.Equal(recording.Accesses[faultAtAccess - 1].Work, fusedWork);
            AssertConserved(fused.Budget, $"fault at access {faultAtAccess} of a fused pipeline over a named lazy receiver");

            var generic = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: false);
            AssertGenericComposition(generic.Route, DotFilterDotCount);
            Assert.Equal(fusedWork, ChargedWork.Of(generic.Budget));
            AssertConserved(generic.Budget, $"fault at access {faultAtAccess} of the generic stage over a named lazy receiver");
        }
    }

    /// <summary>
    /// Control for the route assertion above: the lazy branch is the receiver's doing, not the
    /// written form's. The predicate site's program over a concrete list of the same six values
    /// fuses as well, reads the list as a collection, and a fault at the same access is recorded
    /// on that branch. (E4 below runs the eager branch through the whole matrix.)
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FaultInsideTheFusedBranchOfAConcreteReceiver_IsRecordedOnTheEagerBranch(bool cancellation)
    {
        var program = Ast("K = 3\nP(x) = x > K\n[2, 3, 4, 5, 6, 7].filter(P).count");
        var limits = new EvaluationLimits { MaxDepth = 12 };

        var recording = new WorkRecordingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var completeRoute = new SequencePipelineDiagnostics();
        var (complete, _) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: recording, sequenceDiagnostics: completeRoute);
        Assert.False(complete.IsError);
        Assert.Equal(new Result.Atom(4), complete.Value.Value);
        AssertFusedBranch(completeRoute.GetSnapshot(), DotFilterDotCount, EagerSourceExecution, completed: true);
        Assert.Equal(6, recording.Accesses.Count);

        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var injected = InjectedFault(cancellation, cts.Token);

        var access = recording.Accesses[3];
        Assert.Equal(FaultSite.BeforeCacheLookup, access.Site);
        var fused = RunThrowing(program, 4, access, injected, limits, fusion: true);
        AssertFusedBranch(fused.Route, DotFilterDotCount, EagerSourceExecution, completed: false);
        var fusedWork = ChargedWork.Of(fused.Budget);
        Assert.Equal(recording.Accesses[3].Work, fusedWork);
        AssertConserved(fused.Budget, "fault inside the fused branch of a concrete receiver");

        var generic = RunThrowing(program, 4, access, injected, limits, fusion: false);
        AssertGenericComposition(generic.Route, DotFilterDotCount);
        Assert.Equal(fusedWork, ChargedWork.Of(generic.Budget));
        AssertConserved(generic.Budget, "fault inside the generic stage of a concrete receiver");
    }

    // ── E4. The same fault on the direct-range, eager and planned-loop routes ─

    /// <summary>One site of <see cref="FusedRouteSites"/>.</summary>
    private sealed record FusedRouteSite(
        string Source,
        string SourceExecution,
        string[] Forms,
        int Count,
        int Accesses,
        long StepsAtCompletion,
        long ItemsAtCompletion,
        string[]? BoundReads = null);

    private const string DirectRangeBoundSite = "direct range bound";
    private const string DirectRangeAliasBoundSite = "direct range alias bound";

    /// <summary>
    /// The other sources a fused <c>filter</c>→<c>count</c> reads, each in every form that fuses
    /// it (a plain <c>filter(R, P)</c> call fuses a written <c>range</c> only):
    /// <list type="bullet">
    /// <item>a written range, iterated without being built
    /// (<c>SequencePipelineOptimizer.ExecuteRangeFilterCount</c>), whose predicate reads <c>K</c>;</item>
    /// <item>the same range with a bound read through a property, which the optimizer evaluates
    /// itself before it records anything (<c>EvaluateRangeCallArgumentsForSequenceOptimizer</c>):
    /// N's access, then M's inside N's body, both before the first predicate call;</item>
    /// <item>the same range with the bound <c>N = M</c>, an alias (M4★) that owns no access, so
    /// the bound's one read is M's;</item>
    /// <item>a concrete list, read as a collection (<c>ExecuteGenericFilterCount</c>), whose
    /// predicate reads <c>K</c>.</item>
    /// </list>
    /// The range reserves its six items once its bounds are known, the list its six when it is
    /// built, and the counted filter what it kept after its last verdict. <c>BoundReads</c> names
    /// the properties a bound reads, in order, before the pipeline is planned; every other access
    /// is a read of <c>K</c>.
    /// </summary>
    private static readonly Dictionary<string, FusedRouteSite> FusedRouteSites = new()
    {
        ["direct range"] = new(
            "K = 2\nP(x) = x > K\nrange(1, 6).filter(P).count",
            DirectRangeSourceExecution, [DotFilterDotCount, PlainCountDotFilter, PlainCountPlainFilter], 4, 6, 12, 10),
        [DirectRangeBoundSite] = new(
            FusedNestedRangeBoundProgram,
            DirectRangeSourceExecution, [DotFilterDotCount, PlainCountDotFilter, PlainCountPlainFilter], 4, 2, 8, 10,
            BoundReads: ["N", "M"]),
        [DirectRangeAliasBoundSite] = new(
            FusedRangeBoundProgram,
            DirectRangeSourceExecution, [DotFilterDotCount, PlainCountDotFilter, PlainCountPlainFilter], 4, 1, 7, 10,
            BoundReads: ["M"]),
        ["eager collection"] = new(
            "K = 3\nP(x) = x > K\n[2, 3, 4, 5, 6, 7].filter(P).count",
            EagerSourceExecution, [DotFilterDotCount, PlainCountDotFilter], 4, 6, 12, 10),
    };

    public static TheoryData<string, string, int, int, long, bool> FusedRouteFaults()
    {
        // (site, the faulting access, the depth held and the steps charged when it is consulted).
        (string Site, int FaultAtAccess, int Depth, long Steps)[] faults =
        [
            // n predicate calls and n reads of K, the predicate's level and K's.
            ("direct range", 1, 2, 2), ("direct range", 4, 2, 8), ("direct range", 6, 2, 12),
            // N's access, then M's inside it: nothing of the pipeline has run.
            (DirectRangeBoundSite, 1, 1, 1), (DirectRangeBoundSite, 2, 2, 2),
            // M's access through the alias bound: nothing of the pipeline has run.
            (DirectRangeAliasBoundSite, 1, 1, 1),
            // n predicate calls and n reads of K, the predicate's level and K's.
            ("eager collection", 1, 2, 2), ("eager collection", 4, 2, 8), ("eager collection", 6, 2, 12),
        ];

        var data = new TheoryData<string, string, int, int, long, bool>();
        foreach (var (site, faultAtAccess, depth, steps) in faults)
        {
            foreach (var form in FusedRouteSites[site].Forms)
            {
                data.Add(site, form, faultAtAccess, depth, steps, false);
                data.Add(site, form, faultAtAccess, depth, steps, true);
            }
        }

        return data;
    }

    /// <summary>
    /// The E3 matrix on the fused routes that read no lazy receiver: the injected exception itself
    /// escapes, no property is read after the faulting access, every level is released, the budget
    /// keeps its full depth capacity and is not ended, and the counters are the control's at that
    /// access and the generic composition's at the same access. On the direct range and the list the
    /// fault leaves the branch unfinished, before the counted filter reserves what it kept; in a
    /// bound it precedes the plan, so the fused run records no pipeline at all — the generic
    /// composition records its own — and neither the range's items nor any predicate call is
    /// charged.
    /// </summary>
    [Theory]
    [MemberData(nameof(FusedRouteFaults))]
    public void FaultOnTheDirectRangeAndEagerFusedRoutes_ReleasesEveryScopedLevel_AndKeepsTheWorkChargedSoFar(
        string site, string form, int faultAtAccess, int depthAtTheFault, long stepsAtTheFault, bool cancellation)
    {
        var (source, sourceExecution, _, count, accesses, stepsAtCompletion, itemsAtCompletion, boundReads) = FusedRouteSites[site];
        var program = Ast(Spelled(source, form));
        var limits = MatrixLimits;
        var what = $"{site} ({form})";

        var recording = new WorkRecordingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var completeRoute = new SequencePipelineDiagnostics();
        var (complete, completeBudget) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: recording, sequenceDiagnostics: completeRoute);
        Assert.False(complete.IsError);
        Assert.Equal(new Result.Atom(count), complete.Value.Value);
        AssertFusedBranch(completeRoute.GetSnapshot(), form, sourceExecution, completed: true);
        Assert.Equal(accesses, recording.Accesses.Count);
        var completeWork = ChargedWork.Of(completeBudget);
        Assert.Equal(stepsAtCompletion, completeWork.Steps);
        Assert.Equal(itemsAtCompletion, completeWork.MaterializedItems);
        AssertConserved(completeBudget, $"{what}: unfaulted fused run");

        var access = recording.Accesses[faultAtAccess - 1];
        var isBound = boundReads is not null;
        Assert.Equal(isBound ? boundReads![faultAtAccess - 1] : "K", access.Property);
        Assert.Equal(isBound || faultAtAccess == 1 ? FaultSite.InsideCachedEvaluation : FaultSite.BeforeCacheLookup, access.Site);
        Assert.Equal(depthAtTheFault, access.Depth);
        Assert.Equal(0, access.Loops);

        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var injected = InjectedFault(cancellation, cts.Token);
        var fused = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: true);
        if (isBound)
        {
            Assert.Equal(0, fused.Route.FilterCountFusionHits);
            Assert.Equal(0, fused.Route.FilterCountFusionFallbacks);
            Assert.Equal(0, fused.Route.DirectRangeFusionHits);
            Assert.Empty(fused.Route.FallbackReasons);
            Assert.Empty(fused.Route.Pipelines);
        }
        else
        {
            AssertFusedBranch(fused.Route, form, sourceExecution, completed: false);
        }

        var fusedWork = ChargedWork.Of(fused.Budget);
        Assert.Equal(stepsAtTheFault, fusedWork.Steps);
        Assert.Equal(depthAtTheFault, fusedWork.PeakDepth);
        Assert.Equal(isBound ? 0L : 6L, fusedWork.MaterializedItems);
        Assert.True(fusedWork.MaterializedItems < completeWork.MaterializedItems);
        AssertRemainingBudget(fused.Budget, access.Work, $"{what}: fault at access {faultAtAccess} on the fused route");

        var generic = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: false);
        AssertGenericComposition(generic.Route, form);
        AssertRemainingBudget(generic.Budget, fusedWork, $"{what}: fault at access {faultAtAccess} on the generic route");

        var (rerun, rerunBudget) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: fused.Cache);
        Assert.False(rerun.IsError);
        Assert.Equal(complete.Value.Value, rerun.Value.Value);
        Assert.Equal(completeWork, ChargedWork.Of(rerunBudget));
        AssertConserved(rerunBudget, $"{what}: run reusing the cache of the faulted fused run");
    }

    /// <summary>
    /// One site of <see cref="PlannedLoopSites"/>. <c>OneReadPerRound</c>: round n makes
    /// the n-th access; otherwise every access is in the first round.
    /// </summary>
    private sealed record PlannedLoopSite(
        string Source,
        System.Numerics.Decimal128[] Atoms,
        int Accesses,
        long StepsAtCompletion,
        int Rounds,
        bool OneReadPerRound);

    /// <summary>
    /// Planned loops (<c>LoopOptimizer</c>) in which a round reads <c>K</c>. A pending initial-state
    /// cell is demanded in the first round (<c>LoopRunFrame.GetStateSlot</c>), so every access is in
    /// that round. A step output or a <c>while</c> condition that reads K is no loop temp, so the
    /// planner cannot plan it ("unsupported local property reference"), and each round evaluates it
    /// generically inside the planned loop (<c>LoopExprPlan.Fallback</c>). A false first condition
    /// can demand the pending state while returning it. A wholly planned temp call and temp read
    /// can also demand an enclosing parameter's cell while both invocation levels are held.
    /// The loop admission itself adds no depth.
    /// </summary>
    private static readonly Dictionary<string, PlannedLoopSite> PlannedLoopSites = new()
    {
        ["repeat: initial cell"] = new("K = 1\nStep(s) = s + 1\nrepeat(Step(K), 3)", [4], 1, 4, 3, OneReadPerRound: false),
        // Both cells read K; the second read finds it published.
        ["repeat: two initial cells"] = new("K = 1\nStep(a, b) = a + b, b\nrepeat(Step(K, K), 3)", [4, 1], 2, 5, 3, OneReadPerRound: false),
        ["while: initial cell"] = new("K = 1\nStep(s) = s + 1, s < 3\nwhile(Step(K))", [3], 1, 4, 3, OneReadPerRound: false),
        ["while: returned initial state"] = new("K = 1\nStep(s) = s + 1, false\nwhile(Step(K))", [1], 1, 2, 1, OneReadPerRound: false),
        [PlannedTempSite] = new(
            "K = 1\nG(k) = {\nStep(s) = {\nT = s + k\nU = T + 0\nU()\n}\nrepeat(Step(0), 3)\n}\nG(K)",
            [3], 1, 11, 3, OneReadPerRound: false),
        ["repeat: step output"] = new("K = 1\nStep(s) = s + K\nrepeat(Step(0), 3)", [3], 3, 6, 3, OneReadPerRound: true),
        // The fourth round's condition is false, so its output is never evaluated.
        ["while: step output"] = new("K = 1\nStep(s) = s + K, s < 3\nwhile(Step(0))", [3], 3, 7, 4, OneReadPerRound: true),
        ["while: condition"] = new("K = 3\nStep(s) = s + 1, s < K\nwhile(Step(0))", [3], 4, 8, 4, OneReadPerRound: true),
    };

    private const string PlannedTempSite = "repeat: captured cell inside planned temps";

    public static TheoryData<string, int, long, bool> PlannedLoopFaults()
    {
        // A step for each round and each dynamic invocation, including the read of K.
        (string Site, int FaultAtAccess, long Steps)[] faults =
        [
            ("repeat: initial cell", 1, 2),
            ("repeat: two initial cells", 1, 2), ("repeat: two initial cells", 2, 3),
            ("while: initial cell", 1, 2),
            ("while: returned initial state", 1, 2),
            // G, one round, U(), T and K. The generic cache also sees the read of T.
            (PlannedTempSite, 1, 5),
            ("repeat: step output", 1, 2), ("repeat: step output", 2, 4), ("repeat: step output", 3, 6),
            ("while: step output", 1, 2), ("while: step output", 3, 6),
            ("while: condition", 1, 2), ("while: condition", 4, 8),
        ];

        var data = new TheoryData<string, int, long, bool>();
        foreach (var (site, faultAtAccess, steps) in faults)
        {
            data.Add(site, faultAtAccess, steps, false);
            data.Add(site, faultAtAccess, steps, true);
        }

        return data;
    }

    /// <summary>
    /// The same matrix inside a planned loop round. The unfaulted planned run is the control; the
    /// faulted planned run must have planned the loop and stopped in the round that made the
    /// faulting access, running no later round, with the injected exception itself, no level and no
    /// loop still counted (the loop's admission is released exactly once), the budget not ended and
    /// the control's counters at that access. The generic loop, faulted at the same access, leaves
    /// the same counters, and a later run through the faulted run's cache agrees with the control.
    /// </summary>
    [Theory]
    [MemberData(nameof(PlannedLoopFaults))]
    public void FaultInsideAPlannedLoopRound_ReleasesTheLoopAndEveryScopedLevel_AndKeepsTheWorkChargedSoFar(
        string site, int faultAtAccess, long stepsAtTheFault, bool cancellation)
    {
        var (source, atoms, accesses, stepsAtCompletion, rounds, oneReadPerRound) = PlannedLoopSites[site];
        var program = Ast(source);
        var limits = MatrixLimits;
        var roundsAtTheFault = oneReadPerRound ? faultAtAccess : 1;

        var recording = new WorkRecordingZeroArgPropertyResultCache(new RunScopedZeroArgPropertyResultCache());
        var completeLoops = new LoopOptimizationDiagnostics();
        var (complete, completeBudget) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: recording, loopDiagnostics: completeLoops);
        Assert.False(complete.IsError);
        Assert.Equal(atoms, complete.Value.Value.ToAtoms());
        AssertPlannedRounds(completeLoops.GetSnapshot(), rounds);
        Assert.Equal(oneReadPerRound ? accesses : 0, completeLoops.GenericExpressionEvaluationsInsideOptimizedLoops);
        Assert.Equal(accesses, recording.Accesses.Count);
        var completeWork = ChargedWork.Of(completeBudget);
        Assert.Equal(stepsAtCompletion, completeWork.Steps);
        Assert.Equal(1, completeWork.PeakLoopNesting);
        AssertConserved(completeBudget, $"{site}: unfaulted planned run");

        var access = recording.Accesses[faultAtAccess - 1];
        Assert.Equal("K", access.Property);
        Assert.Equal(faultAtAccess == 1 ? FaultSite.InsideCachedEvaluation : FaultSite.BeforeCacheLookup, access.Site);
        Assert.Equal(site == PlannedTempSite ? 4 : 1, access.Depth);
        Assert.Equal(1, access.Loops);

        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var injected = InjectedFault(cancellation, cts.Token);
        var planned = RunThrowing(program, faultAtAccess, access, injected, limits, fusion: true);
        AssertPlannedRounds(planned.Loops, roundsAtTheFault);
        Assert.Equal(oneReadPerRound ? faultAtAccess : 0, planned.Loops.GenericExpressionEvaluationsInsideOptimizedLoops);
        var plannedWork = ChargedWork.Of(planned.Budget);
        Assert.Equal(stepsAtTheFault, plannedWork.Steps);
        Assert.Equal(access.Depth, plannedWork.PeakDepth);
        Assert.Equal(access.Loops, plannedWork.PeakLoopNesting);
        AssertRemainingBudget(planned.Budget, access.Work, $"{site}: fault at access {faultAtAccess} inside a planned round");

        var genericAccess = faultAtAccess;
        if (site == PlannedTempSite)
        {
            var plan = Assert.Single(planned.Loops.LoopPlans);
            Assert.Equal("TempCall(U)", Assert.Single(plan.Expressions).PlanSummary);
            Assert.Equal("Add(TempSlot(T), Const(0))", Assert.Single(plan.Temps, t => t.Name == "U").PlanSummary);
            Assert.Equal("Add(StateSlot(s), CapturedSlot(k))", Assert.Single(plan.Temps, t => t.Name == "T").PlanSummary);
            // The plan reads T from its temp slot. The generic cache sees T, then K inside T.
            genericAccess++;
        }
        var generic = RunThrowing(
            program, genericAccess, access, injected, limits, fusion: true, loopOptimization: false);
        Assert.Equal(0, generic.Loops.OptimizedLoopHits);
        Assert.Equal("loop optimization disabled", Assert.Single(generic.Loops.FallbackReasons).Key);
        AssertRemainingBudget(generic.Budget, plannedWork, $"{site}: fault at access {genericAccess} inside a generic round");

        var (rerun, rerunBudget) = Evaluator.RunCountedObserved(
            program, limits, zeroArgPropertyResultCache: planned.Cache);
        Assert.False(rerun.IsError);
        Assert.Equal(atoms, rerun.Value.Value.ToAtoms());
        Assert.Equal(completeWork, ChargedWork.Of(rerunBudget));
        AssertConserved(rerunBudget, $"{site}: run reusing the cache of the faulted planned run");
    }

    /// <summary>
    /// Cumulative budgets are NOT rolled back by a failure: work performed before the
    /// failure stays charged inside its own run. Its invocation depth unwinds.
    /// </summary>
    [Fact]
    public void CumulativeWorkBeforeAFailure_StaysChargedWithinItsRun()
    {
        var (result, budget) = Evaluator.RunCountedObserved(
            Ast("f(0) = 1 / 0\nf(n) = f(n - 1)\nf(5)"),
            new EvaluationLimits { MaxDepth = 16 });

        Assert.True(result.IsError);
        Assert.Equal(6L, budget.ConsumedSteps);
        Assert.Equal(0, budget.CurrentDepth);
    }

    // ── F. No underflow / no double release ──────────────────────────────────

    /// <summary>
    /// A double release is fail-loud. It is as damaging as a leak — it makes every later
    /// nested region look shallower than it is — and silent clamping would hide exactly the
    /// ownership bug this suite exists to catch.
    /// </summary>
    [Fact]
    public void ExitingALevelThatWasNeverEntered_FailsLoudly()
    {
        var budget = EvaluationBudget.Create(new EvaluationLimits { MaxDepth = 2 });
        Assert.Throws<InvalidOperationException>(budget.ExitInvocation);

        Assert.Null(budget.TryEnterArgumentEvaluation());
        budget.ExitInvocation();
        Assert.Throws<InvalidOperationException>(budget.ExitInvocation);
        Assert.Equal(0, budget.CurrentDepth);
        if (budget.CheckContinuation() is { } terminal)
        {
            var steps = budget.ConsumedSteps;
            Assert.Same(terminal, budget.TryEnterArgumentEvaluation());
            Assert.Equal(steps, budget.ConsumedSteps);
            Assert.Equal(0, budget.CurrentDepth);
        }
        else Assert.Equal(budget.MaxDepth, RemainingDepthCapacity(budget));
    }

    // ── G. Exact-boundary conservation ───────────────────────────────────────

    /// <summary>
    /// Off-by-one leaks hide behind generous ceilings. At the exact boundary D, a run that
    /// faulted earlier must still admit D levels — and D - 1 must still be rejected.
    /// </summary>
    [Fact]
    public void FaultedRun_LeavesTheExactDepthBoundaryIntact()
    {
        var program = $"{CountDown}f(6)";
        var (_, unlimited) = Evaluator.RunCountedObserved(Ast(program));
        var boundary = unlimited.PeakDepth;

        Assert.False(Evaluator.Run(Ast(program), new EvaluationLimits { MaxDepth = boundary }).IsError);
        Assert.True(Evaluator.Run(Ast(program), new EvaluationLimits { MaxDepth = boundary - 1 }).IsError);

        // Now fault a run at that exact ceiling and re-probe its budget: the fault consumed
        // levels while unwinding, and every one of them must be back.
        var (_, faultedBudget) = RunFaulting<InvalidOperationException>(
            "A = B + 0\nB = C + 0\nC = 1\nA",
            faultAtAccess: 3,
            () => new InvalidOperationException("fault-injection"),
            limits: new EvaluationLimits { MaxDepth = boundary });
        Assert.Equal(boundary, RemainingDepthCapacity(faultedBudget));
    }

    // ── H. Run isolation ─────────────────────────────────────────────────────

    /// <summary>
    /// A faulted run must not change the verdict of the next run. The budget is per-run, so
    /// this also pins that no state escapes through the shared, immutable
    /// <see cref="EvaluationLimits"/> instance the runs have in common.
    /// </summary>
    [Fact]
    public void FailedRun_DoesNotChangeSubsequentDepthVerdict()
    {
        var boundaryProgram = $"{CountDown}f(6)";
        var boundary = Evaluator.RunCountedObserved(Ast(boundaryProgram)).Budget.PeakDepth;
        var atBoundary = new EvaluationLimits { MaxDepth = boundary, MaxSteps = 5_000 };

        var fresh = Evaluator.Run(Ast(boundaryProgram), atBoundary);
        Assert.False(fresh.IsError);

        // Exhaust depth, exhaust steps, and fail with an ordinary error, all under the very
        // same limits instance the boundary run uses.
        foreach (var failing in new[] { "A = A\nA", $"{CountDown}f(400)", "1 / 0", "Missing" })
            Assert.True(Evaluator.Run(Ast(failing), atBoundary).IsError);

        var after = Evaluator.Run(Ast(boundaryProgram), atBoundary);
        Assert.False(after.IsError);
        Assert.Equal(fresh.Value, after.Value);

        // And the boundary is still exactly where it was.
        Assert.True(Evaluator.Run(
            Ast(boundaryProgram), atBoundary with { MaxDepth = boundary - 1 }).IsError);
    }

    [Fact]
    public void FaultedRun_DoesNotChangeSubsequentDepthVerdict()
    {
        var boundaryProgram = $"{CountDown}f(6)";
        var boundary = Evaluator.RunCountedObserved(Ast(boundaryProgram)).Budget.PeakDepth;
        var atBoundary = new EvaluationLimits { MaxDepth = boundary, MaxSteps = 5_000 };
        var expected = Evaluator.Run(Ast(boundaryProgram), atBoundary);
        Assert.False(expected.IsError);

        using var cts = new CancellationTokenSource();
        cts.Cancel();

        RunFaulting<InvalidOperationException>(
            "A = B + 0\nB = C + 0\nC = 1\nA", 3,
            () => new InvalidOperationException("fault-injection"), limits: atBoundary);
        RunFaulting<OperationCanceledException>(
            "A = B + 0\nB = C + 0\nC = 1\nA", 3,
            () => new OperationCanceledException(cts.Token), limits: atBoundary);

        var after = Evaluator.Run(Ast(boundaryProgram), atBoundary);
        Assert.False(after.IsError);
        Assert.Equal(expected.Value, after.Value);
        Assert.True(Evaluator.Run(
            Ast(boundaryProgram), atBoundary with { MaxDepth = boundary - 1 }).IsError);
    }

    /// <summary>
    /// Cumulative counters are per-RUN. A run that spent most of a cumulative budget must
    /// not leave the next run short: the second run's counters must match a fresh run's,
    /// even though the two share one immutable limits instance.
    /// </summary>
    [Fact]
    public void CumulativeBudgets_DoNotCrossIntoALaterRun()
    {
        var limits = new EvaluationLimits
        {
            MaxSteps = 400,
            MaxMaterializedItems = 40,
            MaxMaterializedStringChars = 40,
        };
        var probe = Ast("(1, 2, 3).map(F).sum\nF(x) = x * 2");

        var (freshResult, freshBudget) = Evaluator.RunCountedObserved(probe, limits);
        Assert.False(freshResult.IsError);

        // Spend most of every cumulative budget — fifteen callbacks, thirty items —, then fail
        // on the second row's thirty more.
        var (spentResult, spentBudget) = Evaluator.RunCountedObserved(
            Ast("range(1, 15).map(G).sum, range(1, 30)\nG(x) = x * 2"), limits);
        Assert.True(spentResult.IsError);
        Assert.True(spentBudget.ConsumedSteps > 0);

        var (afterResult, afterBudget) = Evaluator.RunCountedObserved(probe, limits);
        Assert.False(afterResult.IsError);
        Assert.Equal(freshResult.Value.Value, afterResult.Value.Value);
        Assert.Equal(freshBudget.ConsumedSteps, afterBudget.ConsumedSteps);
        Assert.Equal(freshBudget.MaterializedItems, afterBudget.MaterializedItems);
        Assert.Equal(freshBudget.MaterializedStringChars, afterBudget.MaterializedStringChars);
        Assert.Equal(freshBudget.PeakDepth, afterBudget.PeakDepth);
    }

    /// <summary>
    /// The same at the PUBLIC façade, where a host actually reuses configuration:
    /// <see cref="KatLangEngine"/> is static and builds fresh run state per call, and one
    /// <see cref="RunOptions"/> object drives every run here — including the extra
    /// <c>MaxDecimalPlaces</c> evaluation, which charges the same run budget.
    /// </summary>
    [Fact]
    public void PublicEngine_FailedRuns_DoNotChangeALaterRunsVerdict()
    {
        var boundaryProgram = $"{CountDown}f(6)";
        var boundary = Evaluator.RunCountedObserved(Ast(boundaryProgram)).Budget.PeakDepth;
        var options = new RunOptions
        {
            EvaluationLimits = new EvaluationLimits { MaxDepth = boundary, MaxSteps = 5_000 },
        };

        var expected = KatLangEngine.Run(boundaryProgram, options);
        Assert.True(expected.IsSuccess);

        foreach (var failing in new[] { "A = A\nA", $"{CountDown}f(400)", "1 / 0", "Missing" })
            Assert.True(KatLangEngine.Run(failing, options).IsFailure);

        var after = KatLangEngine.Run(boundaryProgram, options);
        Assert.True(after.IsSuccess);
        Assert.Equal(expected.ToDisplayString(), after.ToDisplayString());

        // A program with a MaxDecimalPlaces property charges the same budget twice over;
        // neither charge may escape into the next run.
        var withDisplay = $"MaxDecimalPlaces = 2\n{boundaryProgram}";
        var displayExpected = KatLangEngine.Run(withDisplay, options);
        Assert.True(KatLangEngine.Run("A = A\nA", options).IsFailure);
        Assert.Equal(displayExpected.ToDisplayString(), KatLangEngine.Run(withDisplay, options).ToDisplayString());
    }

    // ── I. Reusable-cache isolation ──────────────────────────────────────────

    /// <summary>
    /// The zero-argument property cache is the one evaluator object a host may legitimately
    /// carry across runs. A run that faulted while a cache entry was in flight must leave it
    /// usable: the next run through that same cache must agree with a fresh one, in value
    /// and in accounting.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FaultedRun_DoesNotContaminateAReusableCache(bool cancellation)
    {
        using var cts = new CancellationTokenSource();
        cts.Cancel();
        Func<Exception> fault = cancellation
            ? () => new OperationCanceledException(cts.Token)
            : () => new InvalidOperationException("fault-injection");

        const string Probe = "A = B + 0\nB = C + 0\nC = 41\nA + 1";
        var limits = new EvaluationLimits { MaxDepth = 16 };

        var (freshResult, freshBudget) = Evaluator.RunCountedObserved(
            Ast(Probe), limits, zeroArgPropertyResultCache: new RunScopedZeroArgPropertyResultCache());
        Assert.False(freshResult.IsError);

        // Same cache instance: first a run faulted mid-computation, then the probe.
        var shared = new RunScopedZeroArgPropertyResultCache();
        var faulting = new FaultingZeroArgPropertyResultCache(
            shared, 3, fault, FaultSite.InsideCachedEvaluation);
        Assert.Throws(
            cancellation ? typeof(OperationCanceledException) : typeof(InvalidOperationException),
            () => Evaluator.RunCountedObserved(Ast(Probe), limits, zeroArgPropertyResultCache: faulting));
        AssertConserved(faulting.ObservedBudget!, "faulted run through a shared cache");

        var (reusedResult, reusedBudget) = Evaluator.RunCountedObserved(
            Ast(Probe), limits, zeroArgPropertyResultCache: shared);
        Assert.False(reusedResult.IsError);
        Assert.Equal(freshResult.Value.Value, reusedResult.Value.Value);
        Assert.Equal(freshBudget.ConsumedSteps, reusedBudget.ConsumedSteps);
        Assert.Equal(freshBudget.PeakDepth, reusedBudget.PeakDepth);
        AssertConserved(reusedBudget, "run reusing a cache a faulted run touched");
    }

    /// <summary>
    /// The reverse order, which would expose a cache that keeps a completed entry keyed
    /// without run identity: success first, then a faulted run, then the probe again.
    /// </summary>
    [Fact]
    public void SuccessThenFaultThenSuccess_AgreesWithAFreshCache()
    {
        const string Probe = "A = B + 0\nB = C + 0\nC = 41\nA + 1";
        var limits = new EvaluationLimits { MaxDepth = 16 };
        var shared = new RunScopedZeroArgPropertyResultCache();

        var (firstResult, firstBudget) = Evaluator.RunCountedObserved(
            Ast(Probe), limits, zeroArgPropertyResultCache: shared);
        Assert.False(firstResult.IsError);

        var faulting = new FaultingZeroArgPropertyResultCache(
            shared, 2, () => new InvalidOperationException("fault-injection"),
            FaultSite.InsideCachedEvaluation);
        Assert.Throws<InvalidOperationException>(
            () => Evaluator.RunCountedObserved(Ast(Probe), limits, zeroArgPropertyResultCache: faulting));

        var (lastResult, lastBudget) = Evaluator.RunCountedObserved(
            Ast(Probe), limits, zeroArgPropertyResultCache: shared);
        Assert.False(lastResult.IsError);
        Assert.Equal(firstResult.Value.Value, lastResult.Value.Value);
        Assert.Equal(firstBudget.ConsumedSteps, lastBudget.ConsumedSteps);
        Assert.Equal(firstBudget.PeakDepth, lastBudget.PeakDepth);
    }

    // ── J. Concurrency isolation ─────────────────────────────────────────────

    /// <summary>
    /// Scoped accounting lives in per-run objects, never in ambient or thread-local state.
    /// A run failing deep on one thread cannot change an exact-boundary run on another.
    /// </summary>
    [Fact]
    public void ConcurrentFailingRuns_DoNotChangeAnExactBoundaryRun()
    {
        var boundaryProgram = $"{CountDown}f(6)";
        var boundary = Evaluator.RunCountedObserved(Ast(boundaryProgram)).Budget.PeakDepth;
        var shared = new EvaluationLimits { MaxDepth = boundary, MaxSteps = 5_000 };
        var boundaryAst = Ast(boundaryProgram);
        var failingAst = Ast("A = A\nA");
        var expected = Evaluator.Run(boundaryAst, shared);
        Assert.False(expected.IsError);

        Parallel.For(0, 64, i =>
        {
            if (i % 2 == 0)
            {
                Assert.True(Evaluator.Run(failingAst, shared).IsError);
                return;
            }

            var actual = Evaluator.Run(boundaryAst, shared);
            Assert.False(actual.IsError);
            Assert.Equal(expected.Value, actual.Value);
        });
    }

    private static EvalError Innermost(EvalError error)
        => error is EvalError.WithContext(_, var inner) ? Innermost(inner) : error;
}
