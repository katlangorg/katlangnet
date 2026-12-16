using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;

namespace KatLang.Tests;

/// <summary>
/// CACHE-PUB-1 (owner decision, October 22 2026): EXPLICIT ZERO-ARGUMENT CALLS ESTABLISH THE PROPERTY
/// CACHE. When a property's cache entry is empty, its outermost qualifying evaluation owns publication,
/// whether it is a property-style read <c>A</c> or an explicit zero-supply invocation <c>A()</c>. The
/// owner's success establishes the entry; bare reads reuse it; explicit invocations stay FRESH — they
/// never obtain their result from an established entry and never replace it. It supersedes "an explicit
/// call neither reads, replaces, nor populates the entry" (PROP-06 before this decision).
///
/// <para>The evidence is deterministic: the logging <c>tock</c>/<c>trace</c> host operations on the six
/// execution routes (<see cref="SixRouteAgreement"/>: sync and async engines, the genuinely suspending
/// twin, the generic and optimized evaluators and the forced twin), internal publication statistics of
/// the run-scoped caches, and the IV-1/IV-2 observation snapshot. Lean: the <c>invoke</c> request of
/// <c>evalZeroArgPropertyAccessCounted</c>, <c>CoreTests/PropertyCachePublication.lean</c> and
/// <c>KatLangArityLaws/PropertyInvocationLaws.lean</c>.</para>
/// </summary>
public class ExplicitCallPublicationTests
{
    // ── 1. The call/read matrix ───────────────────────────────────────────────────────────────

    [Theory]
    [InlineData("A, A", "S[1, 1]", 1, 1)]
    [InlineData("A(), A", "S[1, 1]", 1, 1)]
    [InlineData("A, A()", "S[1, 2]", 2, 1)]
    [InlineData("A(), A()", "S[1, 2]", 2, 1)]
    [InlineData("A(), A, A(), A", "S[1, 1, 2, 1]", 2, 1)]
    [InlineData("A, A(), A", "S[1, 2, 1]", 2, 1)]
    public async Task CallReadMatrix_OnEveryRoute(string rows, string expected, int ticks, int observedValue)
    {
        var source = "A = tock()\n" + rows;
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", oracle.Kind);
        Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);

        // ONE observation: the established value (the first evaluation's), never the latest call's.
        var observed = Observe(source);
        var observation = Assert.Single(observed.Observations);
        Assert.Equal("A", observation.Name);
        Assert.Equal(1, observation.EmittedCount);
        Assert.Equal(new Result.Atom(observedValue), observation.Value);

        // Exactly one publication, and no owner left active.
        var (_, stores, invocationStores, active) = RunWithRunScopedCache(source);
        Assert.Equal(1, stores);
        Assert.Equal(rows.StartsWith("A()", StringComparison.Ordinal) ? 1 : 0, invocationStores);
        Assert.Equal(0, active);
    }

    [Fact]
    public async Task SeededDraw_TheBriefExample()
    {
        // `A = random(0, 100)` / `A(), A, A(), A`: r1, r1, r2, r1 — r1 and r2 are different DRAWS.
        const string source = "A = randomInt(0, 1000000)\nA(), A, A(), A";
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source, randomSeed: 7);
        var items = oracle.Value!.TrimStart('S', '[').TrimEnd(']').Split(", ");
        Assert.Equal(4, items.Length);
        Assert.Equal(items[0], items[1]);
        Assert.Equal(items[0], items[3]);
        var draws = await SixRouteAgreement.OnEveryRouteAsync(
            "randomInt(0, 1000000), randomInt(0, 1000000), randomInt(0, 1000000)", randomSeed: 7);
        // Exactly two draws were made, in that order: the third stream value is never consumed.
        Assert.Equal("S[" + items[0] + ", " + items[2] + ", " + draws.Value!.Split(", ")[2], draws.Value);
    }

    // ── 2. One ownership domain for reads and invocations ─────────────────────────────────────

    public static TheoryData<string, string, int> ReentrantPrograms => new()
    {
        // An explicit call owning an inner property read (formerly S[2, 1]).
        { "A = if(tock() < 3, A + 1, 0)\nA(), A", "S[2, 2]", 3 },
        // An explicit call owning an inner explicit call (formerly S[2, 0] over four ticks).
        { "A = if(tock() < 3, A() + 1, 0)\nA(), A", "S[2, 2]", 3 },
        // A property read owning an inner explicit call; a later explicit call is fresh.
        { "A = if(tock() < 3, A() + 1, 0)\nA, A, A()", "S[2, 2, 0]", 4 },
        // Indirect re-entry through a reference: `B = A` owns no entry (OD-E, M4★), so B() re-enters
        // A's own key and a bare B reads A's entry (formerly B published its own: S[2, 2, 1]).
        { "A = if(tock() < 3, B() + 1, 0)\nB = A\nA(), A, B", "S[2, 2, 2]", 3 },
        // A fresh explicit call while the entry is established: executes, replaces nothing.
        { "A = if(tock() < 3, A + 1, 0)\nA, A(), A", "S[2, 0, 2]", 4 },
    };

    [Theory]
    [MemberData(nameof(ReentrantPrograms))]
    public async Task OnlyTheSuccessfulOutermostOwnerPublishes_OnEveryRoute(string source, string expected, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", oracle.Kind);
        Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);
        Assert.Equal(0, RunWithRunScopedCache(source).Active);
    }

    [Fact]
    public async Task InnerSuccessThenOwnerFailure_PublishesNothingForTheOwnersKey_KeepsOtherKeys()
    {
        // A() owns A: its inner re-entrant A() succeeds with 5, then the owner fails. S's owner
        // completed inside the failed attempt, so S's entry stays; A has none.
        const string source = "S = tock() * 100\nA = if(tock() == 1, S + A() + 1 / 0, 5)\nA(), A";
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", oracle.Kind);
        Assert.Contains("DivisionByZero", oracle.Errors[0], StringComparison.Ordinal);
        Assert.Equal(Ticks(3), oracle.HostCalls);

        var observed = Observe(source);
        Assert.IsType<RunResult.EvalFailure>(observed.Result);
        var observation = Assert.Single(observed.Observations);
        Assert.Equal("S", observation.Name);
        Assert.Equal(new Result.Atom(200), observation.Value);

        var (_, stores, _, active) = RunWithRunScopedCache(source);
        Assert.Equal(1, stores);
        Assert.Equal(0, active);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public Task CancellationInsideAnOwningInvocation_ClearsOwnership_AndPublishesNothing(bool asynchronous)
        => AssertCancellationPublishesNothing("A = tock() + tock()\nA(), A", asynchronous);

    private static async Task AssertCancellationPublishesNothing(string source, bool asynchronous)
    {
        using var cancellation = new CancellationTokenSource();
        var ticks = 0;
        Result Tick()
        {
            if (++ticks == 2) cancellation.Cancel();
            return new Result.Atom(ticks);
        }

        var operations = HostOperations.Create(asynchronous
            ? HostOperation.CreateAsync("tock", async (_, _) => { await Task.Yield(); return Tick(); })
            : HostOperation.Create("tock", (_, _) => Tick()));
        var program = await ProgramAsync(source, operations);
        if (asynchronous)
        {
            var cache = new RunScopedAsyncZeroArgPropertyResultCache();
            await Assert.ThrowsAnyAsync<OperationCanceledException>(async () => await Evaluator.RunCountedObservedAsync(
                program, zeroArgPropertyResultCache: cache, hostOperations: operations, cancellationToken: cancellation.Token));
            Assert.Equal(0, cache.ActiveOwnerCount);
            Assert.Equal(0, cache.PublishedCount);
        }
        else
        {
            var cache = new RunScopedZeroArgPropertyResultCache();
            Assert.ThrowsAny<OperationCanceledException>(() => Evaluator.RunCountedObserved(
                program, zeroArgPropertyResultCache: cache, hostOperations: operations, cancellationToken: cancellation.Token));
            Assert.Equal(0, cache.ActiveOwnerCount);
            Assert.Equal(0, cache.GetSnapshot().Stores);
        }
    }

    [Fact]
    public async Task HostExceptionInsideAnOwningInvocation_ClearsOwnership_AndPublishesNothing()
    {
        var operations = HostOperations.Create(HostOperation.Create("boom", (_, _) => throw new InvalidOperationException("host")));
        var program = await ProgramAsync("B = 7\nA = B + boom()\nA(), A", operations);
        var cache = new RunScopedZeroArgPropertyResultCache();
        Assert.Throws<InvalidOperationException>(() => Evaluator.RunCountedObserved(
            program, zeroArgPropertyResultCache: cache, hostOperations: operations));
        Assert.Equal(0, cache.ActiveOwnerCount);
        // B's owner completed inside the failed attempt; A has no entry.
        Assert.Equal(1, cache.GetSnapshot().Stores);
    }

    // ── 3. Which invocations qualify: the EFFECTIVE supply ─────────────────────────────────────

    public static TheoryData<string, string, string, int> EligibilityPrograms => new()
    {
        // A spread contributing no slot is a zero supply: it establishes the entry.
        { "A = tock()\nE = []\nA(E*), A", "ok", "S[1, 1]", 1 },
        // A collecting-only callable accepts zero supplied slots: its zero supply qualifies …
        { "C(*xs) = tock()\nC(), C", "ok", "S[1, 1]", 1 },
        { "C(*xs) = tock()\nE = []\nC(E*), C", "ok", "S[1, 1]", 1 },
        // … one supplied EMPTY value is one slot, not zero: no publication.
        { "C(*xs) = tock()\nC(()), C", "ok", "S[1, 2]", 2 },
        { "C(*xs) = tock()\nC([]), C", "ok", "S[1, 2]", 2 },
        { "C(*xs) = tock()\nC(1), C", "ok", "S[1, 2]", 2 },
        // A nonempty spread is a nonzero supply.
        { "C(*xs) = tock()\nE = [5]\nC(E*), C", "ok", "S[1, 2]", 2 },
        // A callable that requires arguments never qualifies (its own arity rejection).
        { "F(x) = tock()\nF()", "err", "", 0 },
        // A builtin or host operation never acquires an entry from a zero-supply call.
        { "tock(), tock(), tock", "ok", "S[1, 2, 3]", 3 },
    };

    [Theory]
    [MemberData(nameof(EligibilityPrograms))]
    public async Task OnlyAnEffectivelyEmptySupplyQualifies_OnEveryRoute(string source, string kind, string expected, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal(kind, oracle.Kind);
        if (kind == "ok") Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);
    }

    [Fact]
    public async Task ClauseFamily_ZeroArityBranch_Qualifies()
    {
        // DEFENSIVE, HOST-BUILT: no valid source declares a zero-arity clause family (Q-46: a lone `Fam() = …`
        // is an ordinary algorithm). Its one `()` clause accepts zero supplied values, so `Fam()` is its qualifying
        // zero-supply invocation (here through the flat-binder arm) and establishes Fam's entry.
        var family = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.SequenceValue([]), new Algorithm.User(null, [], [], [],
                [new Expr.Call(new Expr.Resolve("tick"), OutputBundle.Empty)]))]);
        var root = new Algorithm.User(null, [], [], [new Property("Fam", family)],
            [
                new Expr.Call(new Expr.Resolve("Fam"), OutputBundle.Empty),
                new Expr.Resolve("Fam"),
                new Expr.Call(new Expr.Resolve("Fam"), OutputBundle.Empty),
            ]);
        foreach (var route in new[] { 0, 1, 2 })
        {
            var program = new Expr.AlgorithmExpr(root);
            var (result, budget) = route == 2
                ? await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())
                : Evaluator.RunCountedObserved(program, enableOptimizations: route == 1);
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.Equal([1m, 1m, 2m], result.Value.Value.ToAtoms());
            Assert.Equal(2, budget.TickCount);
        }
    }

    // ── 4. Binding and scope identity ─────────────────────────────────────────────────────────

    public static TheoryData<string, string, int> IdentityPrograms => new()
    {
        // A structural member, grouped or not, establishes the member's ONE entry.
        { "Box = { public V = tock() }\nBox.V(), Box.V, (Box.V)(), Box.V", "S[1, 1, 2, 1]", 2 },
        { "Box = { public V = tock() }\n(Box.V)(), Box.V", "S[1, 1]", 1 },
        // The opened spelling of the same binding shares that entry.
        { "open Box\nBox = { public V = tock() }\nV(), Box.V, V", "S[1, 1, 1]", 1 },
        // Activation-dependent locals: one entry per owner activation, never shared across inputs.
        { "F(x) = {\n    L = x * 100 + tock()\n    L(), L\n}\nF(1), F(2), F(1)", "S[S[101, 101], S[202, 202], S[103, 103]]", 3 },
        // A shadowing property is a different binding with its own entry.
        { "A = tock()\nInner = {\n    A = tock() * 10\n    A(), A\n}\nInner, A", "S[S[10, 10], 2]", 2 },
        // An intervening helper does not change which entry the explicit call establishes.
        { "A = tock()\nHelp = A\nA(), Help, A", "S[1, 1, 1]", 1 },
        { "A = tock()\nHelp = A()\nHelp, A, Help", "S[1, 1, 1]", 1 },
    };

    [Theory]
    [MemberData(nameof(IdentityPrograms))]
    public async Task TheExplicitCallEstablishesExactlyTheReadsEntry_OnEveryRoute(string source, string expected, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", oracle.Kind);
        Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);
    }

    [Fact]
    public void OnePropertyObject_UnderTwoOwners_KeepsTwoEntries()
    {
        // A host DAG reusing ONE Property instance under two owners: the owners stay distinct keys.
        var shared = new Property("P", new Algorithm.User(
            Parent: null, ParameterPatterns: [], Opens: [], Properties: [],
            Output: [new Expr.Call(new Expr.Resolve("tick"), OutputBundle.Empty)]), IsPublic: true);
        Property Box(string name) => new(name, new Algorithm.User(
            Parent: null, ParameterPatterns: [], Opens: [], Properties: [shared], Output: []));
        var root = new Algorithm.User(
            Parent: null, ParameterPatterns: [], Opens: [], Properties: [Box("Box1"), Box("Box2")],
            Output:
            [
                new Expr.DotCall(new Expr.Resolve("Box1"), "P", OutputBundle.Empty),
                new Expr.DotCall(new Expr.Resolve("Box2"), "P", null),
                new Expr.DotCall(new Expr.Resolve("Box1"), "P", null),
            ]);
        foreach (var optimized in new[] { false, true })
        {
            var (result, budget) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(root), enableOptimizations: optimized);
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.Equal([1m, 2m, 1m], result.Value.Value.ToAtoms());
            Assert.Equal(2, budget.TickCount);
        }
    }

    // ── 5. Callable and META routes ───────────────────────────────────────────────────────────

    public static TheoryData<string, string, int> CallableRoutePrograms => new()
    {
        // A callable parameter: the invocation's origin is the cell's written `A`.
        { "A = tock()\nCall0(f) = f()\nCall0(A), A", "S[1, 1]", 1 },
        // Forwarding transports the cell, so its origin is unchanged.
        { "A = tock()\nCall0(f) = f()\nFwd(g) = Call0(g)\nFwd(A), A", "S[1, 1]", 1 },
        // Repeated invocation stays fresh.
        { "A = tock()\nTwice0(f) = f(), f()\nTwice0(A), A", "S[S[1, 2], 1]", 2 },
        // A STATIC reference owns no entry (OD-E, M4★): OA() publishes under its target Only, which OA
        // and Only then read (formerly the alias had an entry of its own: S[1, 1, 2]).
        { "Only(*xs) = tock()\nOA = Only\nOA(), OA, Only", "S[1, 1, 1]", 1 },
        // A RUNTIME reference publishes under its binding cell's origin — the supplied `Only` — whatever
        // its target's arity (formerly a parameterized runtime-callable alias never published: S[1, 2]).
        { "Only(*xs) = tock()\nUse(f) = {\n    A = f\n    A(), A\n}\nUse(Only)", "S[1, 1]", 1 },
        // A shared argument cell is demanded once: one invocation, which establishes A.
        { "A = tock()\nTwice(v) = v, v\nTwice(A()), A", "S[S[1, 1], 1]", 1 },
        // An UNDEMANDED supplied invocation stays undemanded (Model-C laziness is unchanged).
        { "A = tock()\nIgnore(v) = 0\nIgnore(A()), A", "S[0, 1]", 1 },
    };

    [Theory]
    [MemberData(nameof(CallableRoutePrograms))]
    public async Task EquivalentCallableRoutesAgree_OnEveryRoute(string source, string expected, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", oracle.Kind);
        Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);
    }

    private const string Meta = "Capture(meta c) = c\nId(x) = x\nA = tock()\n";

    public static TheoryData<string, string, int> MetaPrograms => new()
    {
        // A META program retains invocation plans (J7): an ordinary call argument executes as a plan.
        { Meta + "Id(A()), A", "S[1, 1]", 1 },
        // Capture and pure projection are inert: nothing executes or publishes.
        { Meta + "R = Capture(A())\ncount(R.Arguments), A", "S[0, 1]", 1 },
        // R.Invoke() is an actual zero-supply invocation of A: it establishes A, and repeats stay fresh.
        { Meta + "R = Capture(A())\nR.Invoke(), A", "S[1, 1]", 1 },
        { Meta + "R = Capture(A())\nR.Invoke(), R.Invoke(), A", "S[1, 2, 1]", 2 },
        // R.Algorithm(): the captured callee's CALLABLE invoked with zero supply.
        { Meta + "R = Capture(A())\nR.Algorithm(), A", "S[1, 1]", 1 },
        { Meta + "R = Capture(A())\n(R.Algorithm)(), A", "S[1, 1]", 1 },
        // A captured MEMBER call.
        { "Capture(meta c) = c\nBox = { public V = tock() }\nR = Capture(Box.V())\nR.Invoke(), Box.V", "S[1, 1]", 1 },
        // A capture with arguments: R.Algorithm() with zero supply still names the captured binding.
        { "Capture(meta c) = c\nC(*xs) = tock()\nR = Capture(C(5))\nR.Algorithm(), C, R.Invoke()", "S[1, 1, 2]", 2 },
    };

    [Theory]
    [MemberData(nameof(MetaPrograms))]
    public async Task MetaRoutes_InvokeOrStayInert_OnEveryRoute(string source, string expected, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", oracle.Kind);
        Assert.Equal(expected, oracle.Value);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);
    }

    // ── 6. Counted results, observations and errors ───────────────────────────────────────────

    [Theory]
    [InlineData("P = 1, 2")]
    [InlineData("P = (1, 2)")]
    [InlineData("P = ()")]
    [InlineData("P = [1, [2]]")]
    [InlineData("P = (1, (2, 3)), 4")]
    public void TheEstablishedEntryHoldsThePropertyLevelCount_WhicheverEvaluationEstablishedIt(string declaration)
    {
        var readFirst = Observe(declaration + "\nP, P()");
        var callFirst = Observe(declaration + "\nP(), P");
        Assert.Equal(readFirst.Display, callFirst.Display);
        var expected = Assert.Single(readFirst.Observations);
        var actual = Assert.Single(callFirst.Observations);
        Assert.Equal(expected.EmittedCount, actual.EmittedCount);
        Assert.Equal(SixRouteAgreement.Neutral(expected.Value!), SixRouteAgreement.Neutral(actual.Value!));
        Assert.Equal(expected.DeclarationSpan, actual.DeclarationSpan);
    }

    [Fact]
    public void TheCallKeepsItsOrdinaryValueBoundary()
    {
        // `P = 1, 2` emits two rows (one sequence value); `P()` is ONE value at the call boundary:
        // one list position, holding both elements. The predicate reads that position (`count`
        // alone would not evaluate it: lazy collections, issue #204).
        var observed = Observe("P = 1, 2\n[P()].filter({ count(x) == 2 }).count");
        Assert.Equal("1", observed.Display);
        Assert.Equal(2, Assert.Single(observed.Observations).EmittedCount);
        Assert.Empty(Observe("P = 1, 2\ncount([P()])").Observations);
    }

    [Fact]
    public async Task ALaterExplicitFailure_Propagates_EvenWithACachedValue()
    {
        const string source = "A = if(tock() == 1, 5, 1 / 0)\nA, A()";
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", oracle.Kind);
        Assert.Contains("DivisionByZero", oracle.Errors[0], StringComparison.Ordinal);
        Assert.Equal(Ticks(2), oracle.HostCalls);
        // The failure is never replaced by the cached 5, and the earlier publication stays observed.
        var observation = Assert.Single(Observe(source).Observations);
        Assert.Equal(new Result.Atom(5), observation.Value);
    }

    [Fact]
    public void AValueHoldingACallReference_IsWithheld_WhenEstablishedByAnExplicitCall()
    {
        var observed = Observe("Capture(meta c) = c\nId(x) = x\nR = Capture(Id(5))\ncount(R().Arguments)");
        Assert.Equal("1", observed.Display);
        var observation = Assert.Single(observed.Observations);
        Assert.Equal("R", observation.Name);
        Assert.Equal(PropertyValueStatus.Withheld, observation.Status);
        Assert.Null(observation.Value);
    }

    [Theory]
    [InlineData("A = tock()\nA(), A, A(), A")]
    [InlineData("A = if(tock() < 3, A() + 1, 0)\nA(), A")]
    [InlineData("A = tock()\nCall0(f) = f()\nCall0(A), A")]
    [InlineData("A = tock()\nCall0(f) = f()\nCall0({ A }), A")]
    [InlineData("Capture(meta c) = c\nA = tock()\nR = Capture(A())\nR.Invoke(), A")]
    public void ObservationIsPassive_TheSameRunWithAndWithoutIt(string source)
    {
        var plain = KatLangEngine.Run(source, new RunOptions { HostOperations = TickOperations(new List<string>()) });
        var log = new List<string>();
        var observed = KatLangEngine.Run(source, new RunOptions { HostOperations = TickOperations(log), ObservePropertyValues = true });
        Assert.Equal(plain.ToDisplayString(), observed.ToDisplayString());
        Assert.Null(plain.PropertyObservations);
        Assert.NotNull(observed.PropertyObservations);
        Assert.Equal(log.Count, CountTicks(source));
    }

    // ── 7. Routes, the planned loop and resource limits ───────────────────────────────────────

    public static TheoryData<string> PlannedLoopPrograms => new()
    {
        // A local-only temp called first establishes the iteration's memo; the sibling read reuses it.
        "Step(n) = {\n    A = n * 10 + 1\n    n + A() + A + A()\n}\nStep(0).repeat(3)",
        // An exported temp's call goes through the run cache's law.
        "Step(n) = {\n    E = 6 * 7\n    n + E() + E\n}\nStep(0).repeat(3)",
        // A temp with a forwarded argument is a nonempty supply.
        "Step(n) = {\n    A = n * 10 + 1\n    n + A + A\n}\nStep(0).repeat(3)",
    };

    [Theory]
    [MemberData(nameof(PlannedLoopPrograms))]
    public async Task PlannedLoopTempCalls_AgreeWithTheGenericRoute_IncludingCharges(string source)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var diagnostics = new LoopOptimizationDiagnostics();
        var (planned, plannedBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: true, loopDiagnostics: diagnostics);
        var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        var (twin, twinBudget) = await Evaluator.RunCountedObservedAsync(
            program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);
        Assert.Equal(0, diagnostics.GetSnapshot().PlannedExpressionFallbacks);
        Assert.Equal(generic.Value.Value, planned.Value.Value);
        Assert.Equal(generic.Value.Value, twin.Value.Value);
        Assert.Equal(genericBudget.ConsumedSteps, plannedBudget.ConsumedSteps);
        Assert.Equal(genericBudget.ConsumedSteps, twinBudget.ConsumedSteps);
        Assert.Equal(genericBudget.PeakDepth, plannedBudget.PeakDepth);
    }

    public static TheoryData<string> LimitSweepPrograms => new()
    {
        "A = tock()\nA(), A, A(), A",
        "A = if(tock() < 3, A() + 1, 0)\nA(), A",
        "Box = { public V = tock() }\nCall0(f) = f()\nCall0(Box.V), Box.V, (Box.V)()",
        "Capture(meta c) = c\nA = tock()\nR = Capture(A())\nR.Invoke(), A, R.Algorithm()",
        "F(x) = {\n    L = x + tock()\n    L(), L\n}\nF(1), F(2)",
        // A call through an inline carrier (PROP-06, owner decision of 2026-12-16, Option B).
        "A = tock()\nCall0(f) = f()\nCall0({ A }), A",
    };

    [Theory]
    [MemberData(nameof(LimitSweepPrograms))]
    public async Task StepLimitSweep_EveryRouteAgrees_AtEveryLimit(string source)
    {
        var unlimitedSteps = RunWithRunScopedCache(source).Budget.ConsumedSteps;
        Assert.True(unlimitedSteps > 0);
        for (var steps = 1L; steps <= unlimitedSteps + 1; steps++)
        {
            var oracle = await SixRouteAgreement.OnEveryRouteAsync(source, limits: new EvaluationLimits { MaxSteps = steps });
            if (steps < unlimitedSteps)
                Assert.Contains("EvaluationStepLimitExceeded", oracle.Errors.FirstOrDefault() ?? "", StringComparison.Ordinal);
            else
                Assert.Equal("ok", oracle.Kind);
        }
    }

    // ── 8. A forwarding carrier publishes alike, named or inline ───────────────────────────────
    //
    // PROP-06, owner decision of 2026-12-16 (Option B; audit finding A-1): an explicit call through a
    // forwarding carrier is its target's fresh call whether the carrier has a name (`B = { A }`) or is
    // written in place (`{ A }`), so both follow the same publication rules. Before the decision the
    // inline form named no binding: `Call0({ A }), A` gave S[1, 2]. Each row pairs the inline program
    // with its named counterpart; both must give the one hand-written result on every route.
    // Lean: the `.algorithmExpr` arm of `EvalBody.writtenCalleeBinding?`.

    private const string Call0 = "Call0(f) = f()\n";

    public static TheoryData<string, string, string, int> CarrierPairs => new()
    {
        // The acceptance pair: the zero-supply call inside Call0 establishes A's empty entry.
        { "A = tock()\n" + Call0 + "Call0({ A }), A",
          "A = tock()\nB = { A }\n" + Call0 + "Call0(B), A", "S[1, 1]", 1 },
        // Two calls through one supplied carrier: the second executes again and replaces nothing.
        { "A = tock()\nTwice0(f) = f(), f()\nTwice0({ A }), A",
          "A = tock()\nB = { A }\nTwice0(f) = f(), f()\nTwice0(B), A", "S[S[1, 2], 1]", 2 },
        // The entry already exists: the call is fresh and neither reads nor replaces it.
        { "A = tock()\n" + Call0 + "A, Call0({ A }), A",
          "A = tock()\nB = { A }\n" + Call0 + "A, Call0(B), A", "S[1, 2, 1]", 2 },
        // A local target through an extra forwarding step keeps the key of the call it was written in:
        // even the second F(1) has its own L.
        { Call0 + "Forward(g) = Call0(g)\nF(x) = {\n  L = x * 100 + tock()\n  Forward({ L }), L\n}\nF(1), F(2), F(1)",
          Call0 + "Forward(g) = Call0(g)\nF(x) = {\n  L = x * 100 + tock()\n  B = { L }\n  Forward(B), L\n}\nF(1), F(2), F(1)",
          "S[S[101, 101], S[202, 202], S[103, 103]]", 3 },
        // A member path as the carrier's target.
        { "Box = { public V = tock() }\n" + Call0 + "Call0({ Box.V }), Box.V",
          "Box = { public V = tock() }\nB = { Box.V }\n" + Call0 + "Call0(B), Box.V", "S[1, 1]", 1 },
        // A carrier of a carrier, and of a transparent reference: the chain's terminal binding.
        { "A = tock()\nB = { A }\n" + Call0 + "Call0({ B }), A",
          "A = tock()\nB = { A }\nC = { B }\n" + Call0 + "Call0(C), A", "S[1, 1]", 1 },
        { "A = tock()\nB = A\n" + Call0 + "Call0({ B }), A",
          "A = tock()\nB = A\nC = { B }\n" + Call0 + "Call0(C), A", "S[1, 1]", 1 },
        // The carrier's own declarations take no part in where its target publishes.
        { "A = tock()\n" + Call0 + "Call0({\n  public X = 7\n  A\n}), A",
          "A = tock()\nB = {\n  public X = 7\n  A\n}\n" + Call0 + "Call0(B), A", "S[1, 1]", 1 },
        // An explicit spread that contributes no slot leaves the effective supply empty.
        { "A = tock()\nE = []\nCallE(f) = f(E*)\nCallE({ A }), A",
          "A = tock()\nB = { A }\nE = []\nCallE(f) = f(E*)\nCallE(B), A", "S[1, 1]", 1 },
        // The dot spelling of the same call.
        { "A = tock()\n" + Call0 + "{ A }.Call0, A",
          "A = tock()\nB = { A }\n" + Call0 + "B.Call0, A", "S[1, 1]", 1 },
        // Runtime targets: an enclosing parameter, a parameter-rooted path, a captured callee.
        { "Only(*xs) = tock()\n" + Call0 + "Use(g) = Call0({ g }), g\nUse(Only), Only",
          "Only(*xs) = tock()\n" + Call0 + "Use(g) = {\n  B = { g }\n  Call0(B), g\n}\nUse(Only), Only", "S[S[1, 1], 1]", 1 },
        { "Box = { public V = tock() }\n" + Call0 + "Use(b) = Call0({ b.V }), b.V\nUse(Box), Box.V",
          "Box = { public V = tock() }\n" + Call0 + "Use(b) = {\n  B = { b.V }\n  Call0(B), b.V\n}\nUse(Box), Box.V", "S[S[1, 1], 1]", 1 },
        { "Capture(meta c) = c\nA = tock()\nR = Capture(A())\n" + Call0 + "Call0({ R.Algorithm }), A",
          "Capture(meta c) = c\nA = tock()\nR = Capture(A())\nB = { R.Algorithm }\n" + Call0 + "Call0(B), A", "S[1, 1]", 1 },
        // A computed reference is worked out once (tock 1); the first call establishes Only (tock 2), the
        // second is fresh (tock 3), and finding where to publish evaluates nothing: the last tock is 4.
        { "Capture(meta c) = c\nOnly(*xs) = tock() * 100\nMk(n) = if(tock() > 0, Capture(Only(n)), 0)\nTwice0(f) = f(), f()\nTwice0({ Mk(5).Algorithm }), Only, tock()",
          "Capture(meta c) = c\nOnly(*xs) = tock() * 100\nMk(n) = if(tock() > 0, Capture(Only(n)), 0)\nB = { Mk(5).Algorithm }\nTwice0(f) = f(), f()\nTwice0(B), Only, tock()",
          "S[S[200, 300], 200, 4]", 4 },
        // A captured call that invokes through the carrier: each execution is fresh, the first establishes.
        { "Capture(meta c) = c\nA = tock()\n" + Call0 + "R = Capture(Call0({ A }))\nR.Invoke(), A, R.Invoke()",
          "Capture(meta c) = c\nA = tock()\nB = { A }\n" + Call0 + "R = Capture(Call0(B))\nR.Invoke(), A, R.Invoke()", "S[1, 1, 2]", 2 },
        // Only the outermost qualifying evaluation publishes: the inner call through the carrier is
        // re-entrant, and its result never takes the owner's place.
        { "A = if(tock() < 3, Call0({ A }) + 1, 0)\n" + Call0 + "Call0({ A }), A",
          "A = if(tock() < 3, Call0(B) + 1, 0)\nB = { A }\n" + Call0 + "Call0(B), A", "S[2, 2]", 3 },
    };

    [Theory]
    [MemberData(nameof(CarrierPairs))]
    public async Task InlineAndNamedCarriers_PublishAlike_OnEveryRoute(string inline, string named, string expected, int ticks)
    {
        foreach (var source in new[] { inline, named })
        {
            var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
            Assert.Equal("ok", oracle.Kind);
            Assert.Equal(expected, oracle.Value);
            Assert.Equal(Ticks(ticks), oracle.HostCalls);
            Assert.Equal(0, RunWithRunScopedCache(source).Active);
        }
    }

    public static TheoryData<string, string, string, string, int> CarrierControls => new()
    {
        // A nonempty supply never establishes an entry: an ordinary argument, one supplied empty value,
        // a spread that contributes a slot.
        { "Only(*xs) = tock()\nCall1(f) = f(5)\nCall1({ Only }), Only",
          "Only(*xs) = tock()\nB = { Only }\nCall1(f) = f(5)\nCall1(B), Only", "ok", "S[1, 2]", 2 },
        { "Only(*xs) = tock()\nCallU(f) = f(())\nCallU({ Only }), Only",
          "Only(*xs) = tock()\nB = { Only }\nCallU(f) = f(())\nCallU(B), Only", "ok", "S[1, 2]", 2 },
        { "Only(*xs) = tock()\nE = [5]\nCallE(f) = f(E*)\nCallE({ Only }), Only",
          "Only(*xs) = tock()\nB = { Only }\nE = [5]\nCallE(f) = f(E*)\nCallE(B), Only", "ok", "S[1, 2]", 2 },
        // A target that requires arguments never qualifies: its own arity rejection, nothing evaluated.
        { "Inc(x) = x + tock()\n" + Call0 + "Call0({ Inc })",
          "Inc(x) = x + tock()\nB = { Inc }\n" + Call0 + "Call0(B)", "err", "ArityMismatch", 0 },
        // A value-only runtime reference has nothing to invoke: its zero-supply call answers its binding
        // cell's one value, never a rerun, and publishes nothing.
        { Call0 + "Use(g) = Call0({ g }), g\nUse(tock()), tock()",
          Call0 + "Use(g) = {\n  B = { g }\n  Call0(B), g\n}\nUse(tock()), tock()", "ok", "S[S[1, 1], 2]", 2 },
        // A callback invocation supplies the element, so it establishes nothing.
        { "Only(*xs) = tock()\nmap([5], { Only })[0], Only, Only",
          "Only(*xs) = tock()\nB = { Only }\nmap([5], B)[0], Only, Only", "ok", "S[1, 2, 2]", 2 },
        // A failed call propagates its own failure and publishes nothing.
        { "A = if(tock() == 1, 1 / 0, 7)\n" + Call0 + "Call0({ A }), A",
          "A = if(tock() == 1, 1 / 0, 7)\nB = { A }\n" + Call0 + "Call0(B), A", "err", "DivisionByZero", 1 },
        // Passing a carrier, or reading a member of its own structure, never runs its target.
        { "A = tock()\nIgnore(f) = 0\nIgnore({ A }), tock()",
          "A = tock()\nB = { A }\nIgnore(f) = 0\nIgnore(B), tock()", "ok", "S[0, 1]", 1 },
        { "A = tock()\nGet(p) = p.X\nGet({\n  public X = 7\n  A\n}), tock()",
          "A = tock()\nB = {\n  public X = 7\n  A\n}\nGet(p) = p.X\nGet(B), tock()", "ok", "S[7, 1]", 1 },
    };

    [Theory]
    [MemberData(nameof(CarrierControls))]
    public async Task InlineAndNamedCarriers_KeepTheExistingLimits_OnEveryRoute(string inline, string named, string kind, string expected, int ticks)
    {
        foreach (var source in new[] { inline, named })
        {
            var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
            Assert.Equal(kind, oracle.Kind);
            if (kind == "ok")
                Assert.Equal(expected, oracle.Value);
            else
                Assert.Contains(expected, oracle.Errors[0], StringComparison.Ordinal);
            Assert.Equal(Ticks(ticks), oracle.HostCalls);
            Assert.Equal(0, RunWithRunScopedCache(source).Active);
        }
    }

    [Theory]
    [InlineData("A = tock()\nCall0(f) = f()\nCall0({ A }), A", 1, 1)]
    [InlineData("A = tock()\nB = { A }\nCall0(f) = f()\nCall0(B), A", 1, 1)]
    [InlineData("A = tock()\nTwice0(f) = f(), f()\nTwice0({ A }), A", 1, 1)]
    [InlineData("A = tock()\nB = { A }\nTwice0(f) = f(), f()\nTwice0(B), A", 1, 1)]
    [InlineData("A = tock()\nCall0(f) = f()\nA, Call0({ A }), A", 1, 0)]
    [InlineData("A = tock()\nB = { A }\nCall0(f) = f()\nA, Call0(B), A", 1, 0)]
    public void TheCarrierOwnsNoEntry_OnlyItsTargetIsPublished(string source, int observedValue, int invocationStores)
    {
        // ONE observation and ONE store, both the target's: the carrier, named or inline, acquires no
        // entry, and the value is the first evaluation's, never a later call's.
        var observation = Assert.Single(Observe(source).Observations);
        Assert.Equal("A", observation.Name);
        Assert.Equal(1, observation.EmittedCount);
        Assert.Equal(new Result.Atom(observedValue), observation.Value);

        var (_, stores, byInvocation, active) = RunWithRunScopedCache(source);
        Assert.Equal(1, stores);
        Assert.Equal(invocationStores, byInvocation);
        Assert.Equal(0, active);
    }

    [Fact]
    public async Task AnAnonymousCalculationBlock_HasNoPublicationBindingOfItsOwn()
    {
        // `{ A + 10 }` calculates a value, so it is no carrier: calling it stores nothing of its own. The
        // read of A inside it is an ordinary first read, which establishes 1; the block's 11 never
        // becomes A's value. Its named counterpart `B = A + 10` is a property, and Call0(B) is B's own
        // qualifying invocation, which establishes B as well.
        const string inline = "A = tock()\nCall0(f) = f()\nCall0({ A + 10 }), A";
        const string named = "A = tock()\nB = A + 10\nCall0(f) = f()\nCall0(B), A";
        foreach (var source in new[] { inline, named })
        {
            var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
            Assert.Equal("ok", oracle.Kind);
            Assert.Equal("S[11, 1]", oracle.Value);
            Assert.Equal(Ticks(1), oracle.HostCalls);
        }

        var observed = Observe(inline);
        Assert.Equal("11\n1", observed.Display);
        var observation = Assert.Single(observed.Observations);
        Assert.Equal("A", observation.Name);
        Assert.Equal(new Result.Atom(1), observation.Value);
        var (_, stores, byInvocation, active) = RunWithRunScopedCache(inline);
        Assert.Equal(1, stores);
        Assert.Equal(0, byInvocation);
        Assert.Equal(0, active);

        var namedObserved = Observe(named);
        Assert.Equal("11\n1", namedObserved.Display);
        Assert.Equal(new[] { "A", "B" }, namedObserved.Observations.Select(static o => o.Name).Order(StringComparer.Ordinal).ToArray());
        Assert.Equal(1, RunWithRunScopedCache(named).InvocationStores);
    }

    [Theory]
    [InlineData("A = if(tock() == 1, 1 / 0, 7)\nCall0(f) = f()\nCall0({ A }), A", 0, 1)]
    [InlineData("A = if(tock() == 1, 1 / 0, 7)\nB = { A }\nCall0(f) = f()\nCall0(B), A", 0, 1)]
    // The inner call through the carrier succeeds with 5 while the outer one owns A and then fails: A
    // has no entry, and S, whose owner completed inside the failed attempt, keeps its own.
    [InlineData("S = tock() * 100\nA = if(tock() == 1, S + Call0({ A }) + 1 / 0, 5)\nCall0(f) = f()\nCall0({ A }), A", 1, 3)]
    [InlineData("S = tock() * 100\nA = if(tock() == 1, S + Call0(B) + 1 / 0, 5)\nB = { A }\nCall0(f) = f()\nCall0(B), A", 1, 3)]
    public async Task AFailedCallThroughACarrier_PublishesNothingForItsTarget(string source, int otherStores, int ticks)
    {
        var oracle = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", oracle.Kind);
        Assert.StartsWith("DivisionByZero:", Assert.Single(oracle.Errors), StringComparison.Ordinal);
        Assert.Equal(Ticks(ticks), oracle.HostCalls);

        var observed = Observe(source);
        var failure = Assert.IsType<RunResult.EvalFailure>(observed.Result);
        Assert.Equal(KatLangErrorCode.DivisionByZero, Assert.Single(failure.Errors).Code);
        if (otherStores == 0)
            Assert.Empty(observed.Observations);
        else
        {
            var saved = Assert.Single(observed.Observations);
            Assert.Equal("S", saved.Name);
            Assert.Equal(new Result.Atom(200), saved.Value);
        }
        var (_, stores, _, active) = RunWithRunScopedCache(source);
        Assert.Equal(otherStores, stores);
        Assert.Equal(0, active);
    }

    [Theory]
    [InlineData(false, "A = tock() + tock()\nCall0(f) = f()\nCall0({ A }), A")]
    [InlineData(true, "A = tock() + tock()\nCall0(f) = f()\nCall0({ A }), A")]
    [InlineData(false, "A = tock() + tock()\nB = { A }\nCall0(f) = f()\nCall0(B), A")]
    [InlineData(true, "A = tock() + tock()\nB = { A }\nCall0(f) = f()\nCall0(B), A")]
    public Task CancellationInsideAnOwningCarrierInvocation_ClearsOwnership_AndPublishesNothing(bool asynchronous, string source)
        => AssertCancellationPublishesNothing(source, asynchronous);

    // ── Harness ───────────────────────────────────────────────────────────────────────────────

    private static string[] Ticks(int count) => [.. Enumerable.Range(1, count).Select(static i => $"tock#{i}")];

    private static HostOperations TickOperations(List<string> log)
        => HostOperations.Create(
            HostOperation.Create("tock", (_, _) =>
            {
                log.Add("tock");
                return new Result.Atom(log.Count);
            }),
            HostOperation.Create("trace", (args, _) => args[0], "x"));

    private static int CountTicks(string source)
    {
        var log = new List<string>();
        KatLangEngine.Run(source, new RunOptions { HostOperations = TickOperations(log) });
        return log.Count;
    }

    private sealed record Observed(RunResult Result, string Display, IReadOnlyList<PropertyValueObservation> Observations);

    private static Observed Observe(string source)
    {
        var result = KatLangEngine.Run(source, new RunOptions { HostOperations = TickOperations([]), ObservePropertyValues = true });
        return new Observed(result, result.ToDisplayString().ReplaceLineEndings("\n"), [.. result.PropertyObservations!]);
    }

    private static async Task<Expr> ProgramAsync(string source, HostOperations operations)
        => new Expr.AlgorithmExpr((await SourceProvenance.ParseValidAsync(source, new RunOptions { HostOperations = operations })).Root);

    private static (EvaluationBudget Budget, int Stores, int InvocationStores, int Active) RunWithRunScopedCache(string source)
    {
        var operations = TickOperations([]);
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValidAsync(source, new RunOptions { HostOperations = operations }).GetAwaiter().GetResult().Root);
        var cache = new RunScopedZeroArgPropertyResultCache();
        var (_, budget) = Evaluator.RunCountedObserved(program, zeroArgPropertyResultCache: cache, hostOperations: operations);
        var snapshot = cache.GetSnapshot();
        return (budget, snapshot.Stores, snapshot.GetAccessKind(ZeroArgPropertyAccessKind.Invocation).Stores, cache.ActiveOwnerCount);
    }
}
