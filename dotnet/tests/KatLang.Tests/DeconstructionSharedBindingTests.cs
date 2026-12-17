using System.Text;
using System.Numerics;
using System.Threading.Tasks;

namespace KatLang.Tests;

/// <summary>
/// Regression coverage for the shared lazy binding of one assignment deconstruction. A comma binding
/// pattern <c>x0, ..., x{N-1} = RHS</c> elaborates to N target properties that each apply the SAME
/// shared N-capture pattern to the SAME hoisted <c>$deconstruct$</c> source. Demanding every target
/// formerly rebound the whole N-capture pattern once per target — O(N^2) (and, because one bind was
/// itself O(N), effectively O(N^3)). The correction binds the group once per published source entry
/// (OD-1, October 2026: one per declaring activation, whichever consumers read its targets) in a
/// run-scoped cache and projects each target's slot in O(1), and makes the single bind itself linear.
///
/// <para>These tests pin the preserved semantics (deferred binding, per-position values across every
/// pattern shape, written-pattern arity errors, demand-order independence, run isolation) AND the
/// operational contract that demanding any number of targets any number of times performs exactly ONE
/// full bind per group per run, measured through a passive RUN-SCOPED <see cref="EvaluationObservations"/>
/// object (one per observed run, carried through the evaluation context, no static state and no reset).
/// Its <see cref="EvaluationObservations.DeconstructionFullBindCount"/> is recorded in the single bind
/// path shared by the old and new implementations, so "== 1" fails under the old per-target path
/// (which records N).</para>
/// </summary>
public class DeconstructionSharedBindingTests
{
    private static Decimal128[] Atoms(string source) => KatLangEngine.EvaluateToAtoms(source).ToArray();

    /// <summary>Runs <paramref name="source"/> and returns (atoms, number of full deconstruction binds).</summary>
    private static (Decimal128[] Atoms, long Binds) RunCountingBinds(string source)
        => (Atoms(source), CountFullBinds(source));

    /// <summary>
    /// Full deconstruction binds performed by ONE fresh observed run of <paramref name="source"/>. A
    /// new <see cref="EvaluationObservations"/> is created per call (zero by construction — no reset),
    /// so sequential, repeated, and concurrent measurements are independent. Works for programs whose
    /// evaluation fails too: a failed full bind is still one begun binding computation and is counted.
    /// </summary>
    private static long CountFullBinds(string source)
    {
        var frontEnd = FrontEndPipeline.Process(source);
        Assert.False(
            frontEnd.HasErrors,
            "expected a parseable program: " + string.Join("; ", frontEnd.Diagnostics.Select(d => d.Message)));

        var observations = new EvaluationObservations();
        _ = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(frontEnd.ElaboratedRoot), observations: observations);
        return observations.DeconstructionFullBindCount;
    }

    private static string WideSource(int n, string rhs)
    {
        var sb = new StringBuilder();
        for (var i = 0; i < n; i++)
            sb.Append(i == 0 ? "x0" : $", x{i}");
        return sb.Append(" = ").Append(rhs).ToString();
    }

    private static string AllTargets(int n)
    {
        var sb = new StringBuilder();
        for (var i = 0; i < n; i++)
            sb.Append(i == 0 ? "x0" : $", x{i}");
        return sb.ToString();
    }

    // ───────────────────────── single-target compatibility ─────────────────────────

    [Fact]
    public void DemandFirstTargetOnly_ReturnsItsValue_WithOneBind()
    {
        var (atoms, binds) = RunCountingBinds("a, b, c, d = (10, 20, 30, 40)\na");
        Assert.Equal([10m], atoms);
        Assert.Equal(1, binds);
    }

    [Fact]
    public void DemandMiddleTargetOnly_ReturnsItsValue_WithOneBind()
    {
        var (atoms, binds) = RunCountingBinds("a, b, c, d = (10, 20, 30, 40)\nc");
        Assert.Equal([30m], atoms);
        Assert.Equal(1, binds);
    }

    [Fact]
    public void DemandLastTargetOnly_ReturnsItsValue_WithOneBind()
    {
        var (atoms, binds) = RunCountingBinds("a, b, c, d = (10, 20, 30, 40)\nd");
        Assert.Equal([40m], atoms);
        Assert.Equal(1, binds);
    }

    // ───────────────────────── all-target reuse (one shared bind) ─────────────────────────

    [Fact]
    public void DemandAllTargets_PerformsExactlyOneBind()
    {
        const int n = 200;
        var (atoms, binds) = RunCountingBinds(WideSource(n, $"range(1, {n})") + $"\nsum(({AllTargets(n)}))");
        Assert.Equal([n * (n + 1) / 2m], atoms); // sum 1..n
        Assert.Equal(1, binds);
    }

    [Fact]
    public void DemandAllTargetsTwice_StillOneBind()
    {
        const int n = 60;
        // Reference every target in two separate output rows: still one shared bind for the run.
        var source = WideSource(n, $"range(1, {n})") + $"\nsum(({AllTargets(n)})), sum(({AllTargets(n)}))";
        var (atoms, binds) = RunCountingBinds(source);
        var expected = n * (n + 1) / 2m;
        Assert.Equal([expected, expected], atoms);
        Assert.Equal(1, binds);
    }

    [Fact]
    public void DemandTargetsInReverseAndInterleavedOrder_AreEquivalent_AndOneBind()
    {
        const string forward = "a, b, c, d = (1, 2, 3, 4)\na, b, c, d";
        const string reverse = "a, b, c, d = (1, 2, 3, 4)\nd, c, b, a";
        const string interleaved = "a, b, c, d = (1, 2, 3, 4)\nc, a, d, b, a, d";

        var (forwardAtoms, forwardBinds) = RunCountingBinds(forward);
        Assert.Equal([1m, 2m, 3m, 4m], forwardAtoms);
        Assert.Equal(1, forwardBinds);

        var (reverseAtoms, reverseBinds) = RunCountingBinds(reverse);
        Assert.Equal([4m, 3m, 2m, 1m], reverseAtoms);
        Assert.Equal(1, reverseBinds);

        var (interleavedAtoms, interleavedBinds) = RunCountingBinds(interleaved);
        Assert.Equal([3m, 1m, 4m, 2m, 1m, 4m], interleavedAtoms);
        Assert.Equal(1, interleavedBinds); // repeated references never rebind
    }

    // ───────────────────────── pattern semantics (via the shared bind) ─────────────────────────

    [Fact]
    public void FixedTargets_BindByPosition()
        => Assert.Equal([1m, 2m, 3m], Atoms("a, b, c = (1, 2, 3)\na, b, c"));

    [Fact]
    public void CollectingBindingInMiddle_CollectsMovableItems()
        => Assert.Equal([1m, 2m, 4m], Atoms("a, *b, c = (1, 2, 3, 4)\na, b.count, c"));

    [Fact]
    public void CollectingBindingAtBeginning_CollectsLeadingItems()
        => Assert.Equal([2m, 3m], Atoms("*a, b = (1, 2, 3)\na.count, b"));

    [Fact]
    public void CollectingBindingAtEnd_CollectsTrailingItems()
        => Assert.Equal([1m, 2m], Atoms("a, *b = (1, 2, 3)\na, b.count"));

    [Fact]
    public void EmptyCollectingBinding_CollectsEmptyList()
        => Assert.Equal([1m, 2m, 0m], Atoms("a, b, *c = (1, 2)\na, b, c.count"));

    [Fact]
    public void ListRightHandSide_OpensLikeSequence()
        => Assert.Equal([1m, 2m, 3m], Atoms("a, b, c = [1, 2, 3]\na, b, c"));

    [Fact]
    public void SequenceRightHandSide_Splits()
        => Assert.Equal([1m, 2m], Atoms("a, b = (1, 2)\na, b"));

    [Fact]
    public void NestedStructuredValues_StayIntactPerTarget()
        => Assert.Equal([3m, 7m], Atoms("a, b = ((1, 2), (3, 4))\nsum(a), sum(b)"));

    // ───────────────────────── deferred + errors ─────────────────────────

    [Fact]
    public void UnusedInvalidDeconstruction_IsWarnedByTheParse_AndNeverBinds()
    {
        // The front end can prove this count wrong, so it warns (VAR-06); the run still binds nothing.
        var warning = Assert.Single(Parser.Parse("x, y = 1\n0").Diagnostics);
        Assert.Equal((DiagnosticCode.DeconstructionCountMismatch, DiagnosticSeverity.Warning), (warning.Code, warning.Severity));
        var (atoms, binds) = RunCountingBinds("x, y = 1\n0");
        Assert.Equal([0m], atoms);
        Assert.Equal(0, binds); // deferred: nothing demanded, nothing bound

        // A count only the run knows is not warned about, and an unused mismatch stays unreported.
        Assert.Empty(Parser.Parse("V = 1\nx, y = V\n0").Diagnostics);
        (atoms, binds) = RunCountingBinds("V = 1\nx, y = V\n0");
        Assert.Equal([0m], atoms);
        Assert.Equal(0, binds);
    }

    [Fact]
    public void WrongArity_WhenDemanded_FailsAgainstWrittenPattern()
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("x, y, z = (1, 2)\nx"));
        var message = failure.ToDisplayString();
        Assert.Contains("Assignment pattern `x, y, z`", message, StringComparison.Ordinal);
        Assert.DoesNotContain("(inline library)", message, StringComparison.Ordinal);
    }

    [Fact]
    public void RightHandSideError_IsDeferred_SurfacingOnlyWhenATargetIsDemanded()
    {
        // Unused: the erroring RHS never evaluates through the shared bind.
        Assert.Equal([5m], Atoms("x, y = (1, 1 / 0)\n5"));
        // Demanded: the RHS evaluates through the shared bind and its error surfaces.
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("x, y = (1, 1 / 0)\nx"));
    }

    [Fact]
    public void FailedBind_Counting_IsDeferredAndNotCached()
    {
        // Documented FAILURE-PATH policy (a residual, NOT a shared/linear path): a failed full bind is
        // counted like a successful one (it is one begun binding computation), but failures are never
        // cached, so the failure path is not shared across targets the way success is.
        //   * unused invalid deconstruction: no bind at all (deferred).
        Assert.Equal(0, CountFullBinds("x, y, z = (1, 2)\n0"));
        //   * one demanded invalid target: exactly one failed full bind.
        Assert.Equal(1, CountFullBinds("x, y, z = (1, 2)\nx"));
        //   * demanding more targets does not add binds here because evaluation short-circuits at the
        //     first failed target, so ordinary output reaches the group's bind once. (An uncached
        //     failure would rebind only if the group were demanded again past the error, which
        //     short-circuit semantics prevent within one run.)
        Assert.Equal(1, CountFullBinds("x, y, z = (1, 2)\nx, y, z"));
    }

    // ───────────────────────── binding context separation ─────────────────────────

    [Fact]
    public void RightHandSideIsEvaluatedOnce_AcrossAllTargets()
    {
        // The shared source $deconstruct$ is a zero-argument property, evaluated once and cached; the
        // shared bind consumes that one value. A side-effect-free proxy for "evaluated once" is that a
        // wide all-target demand performs exactly one bind (already covered) AND yields consistent
        // per-position values regardless of how many targets are demanded.
        Assert.Equal([1m, 5m, 10m], Atoms("a, b, c, d, e, f, g, h, i, j = range(1, 10)\na, e, j"));
    }

    [Fact]
    public void DistinctDeconstructions_EachBindOnce()
    {
        // Two independent deconstruction groups, all targets demanded: one bind per group.
        var (atoms, binds) = RunCountingBinds(
            "a, b = (1, 2)\nc, d = (3, 4)\na, b, c, d");
        Assert.Equal([1m, 2m, 3m, 4m], atoms);
        Assert.Equal(2, binds);
    }

    [Fact]
    public void SameGroupInDifferentCallContexts_BindsPerContext()
    {
        // One deconstruction whose RHS depends on the enclosing parameter, demanded from two calls.
        // Each call is a distinct activation (a=1 vs a=2) whose local-only source is a distinct entry,
        // so the shared-bind cache must NOT collapse them: two binds, correct per-call values. (Since
        // OD-1 the separation comes from the source entry's key, not from the reader.)
        const string source =
            """
            F(a) = {
                p, q = (a, a * 10)
                p + q
            }
            F(1), F(2)
            """;
        var (atoms, binds) = RunCountingBinds(source);
        Assert.Equal([11m, 22m], atoms); // 1+10, 2+20
        Assert.Equal(2, binds);
    }

    /// <summary>
    /// OD-1 (October 2026), the replacement contract for the former per-reader count: within ONE
    /// activation, targets first read from different consumers — callbacks, a helper call, an explicit
    /// <c>a()</c>, the owner body — read one published source entry through one pattern list and share
    /// ONE bind; two activations (even with numerically equal arguments) still bind twice.
    /// </summary>
    [Theory]
    [InlineData("F(k) = {\n  a, b = (k, k + 1)\n  [1].map{ n + a }[0] + b\n}\nF(3)", 8, 1)]
    [InlineData("F(k) = {\n  a, b, c = (k, k + 1, k + 2)\n  [0].map{ n + a }[0] + [0].map{ n + b }[0] + [0].map{ n + c }[0]\n}\nF(3)", 12, 1)]
    [InlineData("F(k) = {\n  a, b = (k, k + 1)\n  G(x) = x + a\n  G(1) + [1, 2].map{ n * 0 + a() }.sum + b\n}\nF(3)", 14, 1)]
    [InlineData("F(k) = {\n  a, b = (k, k + 1)\n  [1].map{ n + a }[0] + b\n}\nF(3) + F(3)", 16, 2)]
    public void SameGroupReadByDifferentConsumersOfOneActivation_BindsOnce(string source, int value, long binds)
    {
        var (atoms, observed) = RunCountingBinds(source);
        Assert.Equal([(Decimal128)value], atoms);
        Assert.Equal(binds, observed);
    }

    // ───────────────────────── run isolation ─────────────────────────

    [Fact]
    public void SeparateRuns_EachRebindFreshly()
    {
        const string source = "a, b, c = (1, 2, 3)\na, b, c";

        var first = RunCountingBinds(source);
        Assert.Equal([1m, 2m, 3m], first.Atoms);
        Assert.Equal(1, first.Binds);

        // A second, independent run gets its own run-scoped cache: it rebinds (no cross-run leakage).
        var second = RunCountingBinds(source);
        Assert.Equal([1m, 2m, 3m], second.Atoms);
        Assert.Equal(1, second.Binds);
    }

    [Fact]
    public void ObservationsAreIndependentAcrossInterleavedRuns()
    {
        // A/B/A: an unrelated run B between two runs of A must not perturb A's observation, and the
        // order of observation must not matter. Each run owns a fresh observations object.
        const string a = "a, b = (1, 2)\na, b";                 // one group
        const string b = "p, q = (1, 2)\nr, s = (3, 4)\np, q, r, s"; // two groups

        Assert.Equal(1, CountFullBinds(a));
        Assert.Equal(2, CountFullBinds(b));
        Assert.Equal(1, CountFullBinds(a));
    }

    [Fact]
    public void ConcurrentRuns_ObserveIndependentBindCounts()
    {
        // Run-scoped observations live on one object per run, so concurrent runs on different threads
        // never contend or leak — the exact failure mode a [ThreadStatic] or ambient counter risks.
        // Each of many parallel runs must see EXACTLY its own group's single shared bind.
        const string source = "a, b, c, d = (1, 2, 3, 4)\nsum((a, b, c, d))";
        var binds = new long[64];

        Parallel.For(0, binds.Length, i => binds[i] = CountFullBinds(source));

        Assert.All(binds, count => Assert.Equal(1, count));
    }

    [Fact]
    public void FreshRunAfterFailedBinding_Succeeds()
    {
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("x, y, z = (1, 2)\nx"));
        // A failed bind is never cached across runs; a subsequent valid run is unaffected.
        Assert.Equal([1m, 2m, 3m], Atoms("x, y, z = (1, 2, 3)\nx, y, z"));
    }

    // ───────────────────────── scaling regression ─────────────────────────

    [Fact]
    public void DemandAllTargets_BindCountIsOne_RegardlessOfTargetCount()
    {
        // The defining operational property: one full bind for the whole group no matter how many
        // targets are demanded. The old per-target path performed N binds; this asserts exactly one.
        foreach (var n in new[] { 50, 250, 1000 })
        {
            var (_, binds) = RunCountingBinds(WideSource(n, $"range(1, {n})") + $"\nsum(({AllTargets(n)}))");
            Assert.Equal(1, binds);
        }
    }

    [Fact]
    public void EvaluateAllTargets_AllocationGrowsLinearlyInTargetCount()
    {
        // Deterministic scaling guard over the WHOLE evaluate-all path (shared bind + per-target
        // projection). Demanding every target of a 2N deconstruction must allocate only a small linear
        // factor over N. The old path rebound the full N-capture pattern per target and each bind was
        // itself O(N), so doubling N grew the work far more than 2x; the corrected path is ~2x.
        // Thread-local allocation is measured (parallel tests never pollute it) and only the growth
        // RATIO is asserted, never elapsed time.
        _ = Atoms(EvaluateAllSource(256)); // warm

        var baseAllocation = MeasureEvaluateAllAllocation(1000);
        var doubleAllocation = MeasureEvaluateAllAllocation(2000);

        var ratio = (double)doubleAllocation / baseAllocation;
        Assert.True(
            ratio < 3.0,
            $"evaluate-all allocation for 2N targets grew {ratio:F2}x over N (expected ~2x linear; the " +
            $"previous per-target quadratic path grew super-linearly). N={baseAllocation} bytes, 2N={doubleAllocation} bytes.");
    }

    private static string EvaluateAllSource(int n)
        => WideSource(n, $"range(1, {n})") + $"\nsum(({AllTargets(n)}))";

    private static long MeasureEvaluateAllAllocation(int n)
    {
        var source = EvaluateAllSource(n);
        _ = Atoms(source); // JIT this exact size before measuring

        var before = GC.GetAllocatedBytesForCurrentThread();
        _ = Atoms(source);
        return GC.GetAllocatedBytesForCurrentThread() - before;
    }

    // ── Owner identity in the shared-bind cache key ──────────────────────────

    /// <summary>
    /// Builds a program in which ONE parser-elaborated deconstruction group is placed under TWO
    /// owners that resolve its hoisted <c>$deconstruct$</c> source differently.
    ///
    /// <para>Each library gets its OWN <see cref="Property"/> object over the SAME parsed
    /// algorithm, so the zero-argument property cache cannot alias them (distinct binding
    /// identities) and any shared result is attributable to the deconstruction bind cache alone.
    /// The public AST is host-constructible with shared (acyclic) subtrees, so this is a
    /// supported input shape for <see cref="Evaluator.Run(Expr)"/>.</para>
    /// </summary>
    private static Expr SharedDeconstructionGroupUnderTwoOwners(string sharedBody)
    {
        var parsed = Parser.Parse($"Base = 7\nShared = {sharedBody}\nShared");
        Assert.DoesNotContain(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        var sharedAlgorithm = parsed.Root.Properties.First(p => p.Name == "Shared").Value;

        static Algorithm.User Alg(IReadOnlyList<Property> properties, params Expr[] output)
            => new(Parent: null, ParameterPatterns: [], Opens: [], Properties: properties, Output: [.. output]);

        static Property Base(int value)
            => new("Base", Alg([], new Expr.Num(value)));

        var lib1 = new Property(
            "Lib1", Alg([Base(1), new Property("Shared", sharedAlgorithm, IsPublic: true)]), IsPublic: true);
        var lib2 = new Property(
            "Lib2", Alg([Base(2), new Property("Shared", sharedAlgorithm, IsPublic: true)]), IsPublic: true);

        return new Expr.AlgorithmExpr(Alg(
            [lib1, lib2],
            new Expr.DotCall(new Expr.Resolve("Lib1"), "Shared", null),
            new Expr.DotCall(new Expr.Resolve("Lib2"), "Shared", null)));
    }

    /// <summary>
    /// The shared-bind cache key separates owners. Without that, one group placed under two owners
    /// aliased to a single entry and every owner saw the first owner's bound values (<c>[1, 1]</c>).
    /// Formerly the key carried the CALLER's lexical scope identity; since OD-1 it carries only the
    /// group, the actual pattern list and the source entry's complete key, whose declaring owner is
    /// <c>Lib1</c>'s or <c>Lib2</c>'s own scope — so the two owners still bind separately.
    /// </summary>
    [Fact]
    public void SharedBind_DoesNotAliasOneGroupAcrossDifferentOwners()
    {
        var expr = SharedDeconstructionGroupUnderTwoOwners("{\n  a, b = (Base, 99)\n  a\n}");

        var plain = Evaluator.Run(expr);
        Assert.False(plain.IsError);
        Assert.Equal([1m, 2m], plain.Value.ToAtoms());

        var counted = Evaluator.RunCounted(expr);
        Assert.False(counted.IsError);
        Assert.Equal([1m, 2m], counted.Value.Value.ToAtoms());

        // Two owners declare two source entries: the group binds once per owner, never once total.
        var observations = new EvaluationObservations();
        _ = Evaluator.RunCountedObserved(expr, observations: observations);
        Assert.Equal(2, observations.DeconstructionFullBindCount);
    }

    /// <summary>
    /// Control for <see cref="SharedBind_DoesNotAliasOneGroupAcrossDifferentOwners"/>: the SAME
    /// construction without a deconstruction already resolved per owner, so the expectation above
    /// is the construct's ordinary meaning rather than a property of the bind cache.
    /// </summary>
    [Fact]
    public void SharedAlgorithmWithoutDeconstruction_AlreadyResolvesPerOwner()
    {
        var expr = SharedDeconstructionGroupUnderTwoOwners("{\n  Base\n}");

        var result = Evaluator.Run(expr);
        Assert.False(result.IsError);
        Assert.Equal([1m, 2m], result.Value.ToAtoms());

        var observations = new EvaluationObservations();
        _ = Evaluator.RunCountedObserved(expr, observations: observations);
        Assert.Equal(0, observations.DeconstructionFullBindCount);
    }

    /// <summary>
    /// The owner identity must be a STRUCTURAL scope identity, not the caller reference: the
    /// evaluator rebuilds the caller record for every demanded target, so a reference-keyed
    /// owner would give every target its own entry and restore the O(N^2) rebind this cache
    /// exists to prevent. (Since OD-1 that owner identity is the one inside the source entry's
    /// property-cache key, the zero-argument cache's own structural declaring-scope identity.) Pins that one group in one scope still binds exactly once no matter
    /// how many targets are demanded, at several nesting depths.
    /// </summary>
    [Theory]
    [InlineData("a, b, c = (1, 2, 3)\na, b, c", 1)]
    [InlineData("a, b, c = (1, 2, 3)\na, a, b, b, c, c", 1)]
    [InlineData("a, *r = (1, 2, 3)\na, r", 1)]
    [InlineData("S = {\n  a, b, c = (1, 2, 3)\n  a, b, c\n}\nS", 1)]
    [InlineData("a, b = (1, 2)\nc, d = (3, 4)\na, b, c, d", 2)]
    [InlineData("F(n) = {\n  a, b = (n, n + 1)\n  a, b\n}\nF(1), F(2)", 2)]
    public void OwnerIdentity_KeepsOneBindPerGroupPerScope(string source, long expectedBinds)
        => Assert.Equal(expectedBinds, CountFullBinds(source));

    /// <summary>
    /// The same reuse guarantee at width: N targets of one group demanded together must still
    /// perform exactly ONE bind.
    /// </summary>
    [Theory]
    [InlineData(2)]
    [InlineData(10)]
    [InlineData(64)]
    public void OwnerIdentity_KeepsOneBindForWideDeconstructions(int n)
        => Assert.Equal(1, CountFullBinds(WideSource(n, $"range(1, {n})") + "\n" + AllTargets(n)));
}
