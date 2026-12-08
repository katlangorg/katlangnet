using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// OPTION S (owner decision 2026-12-07): the supply-time classification of a supplied callee or receiver
/// projects NOTHING. C# classifies each supplied reference cell when it is supplied
/// (<c>Evaluator.ReferenceReachesRuntimeAlias</c>; Lean's <c>supplyNeed</c> classifies nothing): a cell whose identity
/// resolution may reach a runtime-target alias is a runtime projection, every other one identity-only. An
/// <c>.Algorithm</c> alias's route decision inside that classification reuses a SETTLED decision and otherwise reads
/// only static facts; a decision that would have to project a runtime receiver is left open, and the cell becomes a
/// runtime projection, resolved through the synchronous or asynchronous path only when its CALLABLE is demanded.
///
/// <para><b>What changed.</b> The classification used to decide such a route by projecting the receiver, so
/// establishing a callee cell (<see cref="Evaluator.InvocationPlan.CalleeCell"/>) ran the receiver's effects: an
/// unused loop step ran the <c>tick()</c> inside <c>Mark</c> (C# <c>S[1, 2]</c>, Lean <c>S[1, 1]</c>), a running
/// step ran it before <c>repeat</c> demanded its count (C# <c>S[3, 3]</c>, Lean <c>S[2, 3]</c>), and an asynchronous
/// run reached the runtime projection synchronously and threw <see cref="System.Diagnostics.UnreachableException"/>
/// (META-S3-0b, missing async resolution site). On the code before the change L1i, L1m and RS gave those values on
/// the synchronous routes and, with L1mRun, D1, R1 and R2, threw on the asynchronous ones, and D1 and D2 established
/// identity-only callee cells; L1p, L1a, RSSettled, D1i and S1 are controls that agreed. The Lean results are pinned
/// by the conformance cases <c>loop-step-runtime-alias-callee-setup-projects-nothing</c> (L1i),
/// <c>loop-step-runtime-alias-member-route-setup-projects-nothing</c> (L1m) and
/// <c>loop-step-runtime-alias-callee-projects-when-the-step-runs</c> (RS), and the three-engine pins are the <c>X11*</c>
/// rows of <see cref="RuntimeCallableAliasCorpusTests"/>.</para>
///
/// <para><b>The other sites (2026-12-08).</b> The same supply-time classification runs wherever the alias is supplied:
/// as a <c>map</c> callback, as a forwarded callable and as the fallback callee of an extension step <c>5.A()</c>
/// (MapUnused, ForwardUnused and ExtensionUnused; used after an earlier effect in MapApplied, Forwarded and
/// ExtensionStep). On 61e70712^, the code before the change, every one of them projected <c>y</c> at the supply: the
/// synchronous routes gave the receiver's <c>tick()</c> before the earlier effects and the asynchronous ones threw. The
/// conformance cases <c>runtime-alias-map-callback-projects-when-applied</c>,
/// <c>runtime-alias-forwarded-callable-projects-when-called</c> and
/// <c>loop-step-extension-runtime-alias-projects-when-the-step-runs</c> pin the Lean results and publications, and the
/// <c>X12*</c> rows the three engines. InlineStep (<c>loop-step-inline-algorithm-route-projects-receiver-at-setup</c>)
/// is the edge: the loop setup establishes the route of an inline <c>(R.Algorithm)(1)</c> step (D-4), which resolves
/// <c>y</c> in both engines, before and after the change.</para>
///
/// <para><b>What did not.</b> A route decision that needs no projection is made at supply time exactly as before
/// (<c>S1</c> stays identity-only), cancellation and terminal results keep their rules, and a callee cell is still
/// published only after a successful transport (4fc09ff5). A cell that is now a runtime projection instead of
/// identity-only (<c>D1</c>, <c>D2</c>, the declared-member route) gives the same demanded outcome.</para>
/// </summary>
public class SupplyTimeClassificationTests
{
    // ── Fixtures (the source report's cases) ─────────────────────────────────────────────────────────────

    /// <summary>L1i: an unused loop step whose callee <c>A</c> takes the <c>.Algorithm</c> intrinsic route.</summary>
    private const string L1i = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(A(1), 0), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>L1m: L1i whose receiver declares a member <c>Algorithm</c> (the declared-member route).</summary>
    private const string L1m = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = {
          public Algorithm = 5
          k
        }
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(A(1), 0), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>L1p (control): the unused step's callee is the plain algorithm <c>Box</c>.</summary>
    private const string L1p = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(Box(1), 0), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>L1a (control): <c>Arguments</c> establishes no callee cell.</summary>
    private const string L1a = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        G(v) = Cap(v).Arguments.count
        F(y) = {
          R = y
          A = R.Algorithm
          G(A(1)), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>
    /// RS: a step that RUNS and needs the projection. The count's <c>tick()</c> is 1, the first iteration's projection
    /// runs <c>y</c>'s receiver and its <c>tick()</c> (2), the row's <c>tick()</c> is 3; one iteration of <c>K</c> gives 2.
    /// </summary>
    private const string RS = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(A(1), tick()), tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>RS after <c>A(5)</c> projected <c>y</c> and SETTLED <c>A</c>'s route: the loop setup reuses that decision.</summary>
    private const string RSSettled = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        F(y) = {
          R = y
          A = R.Algorithm
          A(5), repeat(A(1), tick()), tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>L1m with a running step: the declared-member route's static step is no callable.</summary>
    private const string L1mRun = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = {
          public Algorithm = 5
          k
        }
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(A(1), tick()), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>D1: the captured plan <c>A(1)</c>'s callee takes the declared-member route; its static step fails.</summary>
    private const string D1 = """
        Cap(meta r) = r
        Spy(x) = 0
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = {
          public Algorithm = 5
          k
        }
        W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0)
        F(y) = {
          R = y
          A = R.Algorithm
          W(A(1))
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>D2: D1 with <c>y</c> projected first (row 1) and an unused loop over <c>A(0)</c> (row 2).</summary>
    private const string D2 = """
        Cap(meta r) = r
        Spy(x) = 0
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = {
          public Algorithm = 5
          k
        }
        W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0)
        F(y) = {
          R = y
          A = R.Algorithm
          Cap(y(0)).Algorithm(5), repeat(A(0), 0), W(A(1))
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>D1i: the intrinsic route over a call-reference VALUE (always a runtime projection).</summary>
    private const string D1i = """
        Cap(meta r) = r
        Spy(x) = 0
        K(x) = x + 1
        W(v) = if(Spy(v) == 0, Cap(v).Algorithm(7), 0)
        F(y) = {
          R = y
          A = R.Algorithm
          W(A(1))
        }
        F(Cap(K(1)))
        """;

    /// <summary>S1: a static alias route that needs no projection (identity-only).</summary>
    private const string S1 = """
        Cap(meta r) = r
        Spy(x) = 0
        Box3 = {
          public Algorithm = 5
        }
        W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0)
        F(y) = {
          R = y
          Q = Box3
          A = Q.Algorithm
          W(A(1))
        }
        F(1)
        """;

    /// <summary>
    /// MapUnused (an Option S site, 2026-12-08): <c>A</c> passed to <c>map</c> over an empty list, and to a <c>map</c>
    /// whose <c>count</c> never applies it.
    /// </summary>
    private const string MapUnused = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          map([], A), map([1, 2], A).count, tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>ForwardUnused: <c>A</c> forwarded to a parameter that is never called, directly and through <c>Pass</c>.</summary>
    private const string ForwardUnused = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        G(f) = 0
        Pass(f) = G(f)
        F(y) = {
          R = y
          A = R.Algorithm
          G(A), Pass(A), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>ExtensionUnused: an unused loop step whose callee is <c>A</c> through the extension fallback <c>5.A()</c>.</summary>
    private const string ExtensionUnused = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(5.A(), 0), tick()
        }
        F(Mark(tick(), Cap(Box(0))).Algorithm)
        """;

    /// <summary>
    /// MapApplied (the conformance case <c>runtime-alias-map-callback-projects-when-applied</c>): the empty <c>map</c>
    /// never applies <c>A</c>; the second applies it to the element it evaluated first (1), which projects <c>y</c> (2).
    /// </summary>
    private const string MapApplied = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        F(y) = {
          R = y
          A = R.Algorithm
          map([], A), map([tick(), tick()], A)[1], tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>
    /// Forwarded (<c>runtime-alias-forwarded-callable-projects-when-called</c>): <c>Pass</c> forwards <c>f</c> to
    /// <c>G</c>, which never calls it. <c>Fwd</c> forwards to <c>Use</c>, which reads <c>t</c> (1) and then
    /// calls <c>f(t)</c>, projecting <c>y</c> (2).
    /// </summary>
    private const string Forwarded = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        G(f) = 0
        Use(f, t) = if(t > 0, f(t), 0)
        Pass(f) = G(f)
        Fwd(f, t) = Use(f, t)
        F(y) = {
          R = y
          A = R.Algorithm
          Pass(A), Fwd(A, tick()), tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>
    /// ExtensionStep (<c>loop-step-extension-runtime-alias-projects-when-the-step-runs</c>): the unused step projects
    /// nothing; the running one demands its count (1) and its first iteration projects <c>y</c> (2).
    /// </summary>
    private const string ExtensionStep = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(5.A(), 0), repeat(5.A(), tick()), tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>
    /// InlineStep (<c>loop-step-inline-algorithm-route-projects-receiver-at-setup</c>, the edge of Option S): the written
    /// step <c>(R.Algorithm)(1)</c> is an invocation whose route the loop setup establishes (D-4), and deciding it resolves
    /// the runtime receiver <c>y</c>, so its <c>tick()</c> runs although no iteration does.
    /// </summary>
    private const string InlineStep = """
        Cap(meta r) = r
        Mark(t, v) = if(t >= 0, v, v)
        K(x) = x + 1
        Ref = Cap(K(1))
        F(y) = {
          R = y
          repeat((R.Algorithm)(1), 0), tick()
        }
        F(Mark(tick(), Cap(Ref())).Algorithm)
        """;

    /// <summary>R1 (the brief's source): <c>Pause</c> is a host operation.</summary>
    private const string R1 = """
        Cap(meta r) = r
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          repeat(A(1), 0), Pause(1)
        }
        F(Cap(Box(0)).Algorithm)
        """;

    /// <summary>R2: R1 whose body's final expression is <c>Pause(Cap(A(1)).Algorithm(7))</c>.</summary>
    private const string R2 = """
        Cap(meta r) = r
        Box(k) = k + 1
        F(y) = {
          R = y
          A = R.Algorithm
          Pause(Cap(A(1)).Algorithm(7))
        }
        F(Cap(Box(0)).Algorithm)
        """;

    private const string R2Message =
        "while evaluating call to F: while evaluating call to Pause: while evaluating dotCall .Algorithm of Cap(...): "
        + "Property 'Box' expects 1 parameter, but was called with 0 arguments.";

    private const string MemberRouteMessage =
        "while evaluating call to F: while evaluating call to W: while evaluating call to if: "
        + "Illegal in eval: callable alias target R.Algorithm is not a name or a declared member path";

    private const string StepNotCallableMessage =
        "while evaluating call to F: while evaluating call to repeat: The repeat step is not callable: the argument "
        + "supplied for it is a value, not an algorithm. Pass an algorithm: a named algorithm, a builtin, or a block { ... }.";

    private static string Fixture(string id) => id switch
    {
        "L1i" => L1i,
        "L1m" => L1m,
        "L1p" => L1p,
        "L1a" => L1a,
        "RS" => RS,
        "RSSettled" => RSSettled,
        "L1mRun" => L1mRun,
        "D1" => D1,
        "D2" => D2,
        "D1i" => D1i,
        "S1" => S1,
        "MapUnused" => MapUnused,
        "ForwardUnused" => ForwardUnused,
        "ExtensionUnused" => ExtensionUnused,
        "MapApplied" => MapApplied,
        "Forwarded" => Forwarded,
        "ExtensionStep" => ExtensionStep,
        "InlineStep" => InlineStep,
        _ => throw new ArgumentOutOfRangeException(nameof(id), id, null),
    };

    // ── The unused loop step: establishing its callee cell projects nothing ──────────────────────────────

    /// <summary>
    /// <c>repeat(A(1), 0)</c> returns its initial value and the <c>tick()</c> inside <c>Mark</c> never runs: the row's
    /// <c>tick()</c> is the first, so every route gives <c>S[1, 1]</c>, as Lean does — the public synchronous and
    /// asynchronous entry points, the generic and optimized evaluators and the forced asynchronous twin, and the
    /// public <see cref="KatLangEngine.RunAsync"/> with the row's <c>tick()</c> passed through a genuinely
    /// asynchronous host operation. L1p (a plain step) and L1a (<c>Arguments</c>) are the controls that always agreed.
    /// </summary>
    [Theory]
    [InlineData("L1i")]
    [InlineData("L1m")]
    [InlineData("L1p")]
    [InlineData("L1a")]
    public async Task UnusedLoopStep_EstablishesItsCallee_WithoutProjectingIt(string id)
    {
        var source = Fixture(id);
        await AssertEveryRoute(source, "Success S[1, 1]", "ok S[1, 1] n=1");

        var paused = source.ReplaceLineEndings("\n").Replace(", tick()\n", ", Pause(tick())\n");
        Assert.NotEqual(source.ReplaceLineEndings("\n"), paused);
        var host = new PauseHost();
        Assert.Equal("Success S[1, 1]", Public(await KatLangEngine.RunAsync(paused, host.Options())));
        Assert.Equal(1, host.Pauses);
    }

    // ── R1 / R2: the public asynchronous host API ────────────────────────────────────────────────────────

    /// <summary>
    /// R1 through the public API with <c>Pause</c> a GENUINELY asynchronous identity host operation returns
    /// <c>S[1, 1]</c> (it threw the META-S3-0b <see cref="System.Diagnostics.UnreachableException"/> before the change),
    /// exactly as the synchronous controls: an ordinary <c>Pause(x) = x</c> and a synchronous host operation.
    /// </summary>
    [Fact]
    public async Task R1_PublicRunAsync_WithAnAsyncHostOperation_ReturnsTheInitialValue()
    {
        Assert.Equal("Success S[1, 1]", Public(KatLangEngine.Run("Pause(x) = x\n" + R1)));
        var synchronous = new PauseHost(asynchronous: false);
        Assert.Equal("Success S[1, 1]", Public(KatLangEngine.Run(R1, synchronous.Options())));
        Assert.Equal(1, synchronous.Pauses);

        var host = new PauseHost();
        Assert.Equal("Success S[1, 1]", Public(await KatLangEngine.RunAsync(R1, host.Options())));
        Assert.Equal(1, host.Pauses);

        var twin = new PauseHost();
        var (result, budget) = await RunTwin(Parse(R1, twin.Operations), twin.Operations);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal("ok S[1, 1] n=1", Outcome(result));
        Assert.Equal(1, twin.Pauses);
    }

    /// <summary>
    /// R2 through the public API with the asynchronous <c>Pause</c> reports the ordinary <c>ArityMismatch</c> — the
    /// captured callee <c>A</c> projects <c>y</c>, whose VALUE is <c>Box</c> called with no argument — with the same
    /// code, span and message as the synchronous controls, and <c>Pause</c> never runs.
    /// </summary>
    [Fact]
    public async Task R2_PublicRunAsync_WithAnAsyncHostOperation_ReportsTheOrdinaryArityMismatch()
    {
        var plain = KatLangEngine.Run("Pause(x) = x\n" + R2);
        var failure = Assert.IsType<RunResult.EvalFailure>(plain);
        var error = Assert.Single(failure.Errors);
        Assert.Equal("ArityMismatch", error.Code.ToString());
        Assert.Equal(R2Message, error.Message);

        var synchronous = new PauseHost(asynchronous: false);
        var expected = Public(KatLangEngine.Run(R2, synchronous.Options()));
        Assert.StartsWith("EvalFailure ArityMismatch @", expected, StringComparison.Ordinal);
        Assert.EndsWith(": " + R2Message, expected, StringComparison.Ordinal);

        var host = new PauseHost();
        Assert.Equal(expected, Public(await KatLangEngine.RunAsync(R2, host.Options())));
        Assert.Equal(0, host.Pauses);
        Assert.Equal(0, synchronous.Pauses);
    }

    // ── A running step projects its callee when the iteration runs ───────────────────────────────────────

    /// <summary>
    /// A step that runs and NEEDS the projection: the first iteration projects the callee after <c>repeat</c> demanded
    /// its count, so the count is 1 and the result <c>S[2, 3]</c> (C# gave <c>S[3, 3]</c> before the change; Lean gives
    /// <c>S[2, 3]</c>). The fix cannot pass by dropping the evaluation: the iteration's result needs <c>K</c>, which
    /// only the projection of <c>y</c>'s receiver yields. A route already SETTLED by <c>A(5)</c> is reused
    /// (<c>S[6, 3, 3]</c>).
    /// </summary>
    [Theory]
    [InlineData("RS", "S[2, 3]", 1)]
    [InlineData("RSSettled", "S[6, 3, 3]", 1)]
    public async Task RunningStep_ProjectsItsCallee_WhenTheIterationRuns(string id, string expected, int emitted)
        => await AssertEveryRoute(Fixture(id), "Success " + expected, $"ok {expected} n={emitted}");

    /// <summary>
    /// The same running step with the receiver's effect passed through a GENUINELY asynchronous host operation
    /// (<c>Mark(Pause(tick()), …)</c>): the projection the iteration requires suspends on it and is resolved through
    /// the asynchronous resolution, on the public <see cref="KatLangEngine.RunAsync"/> and on the forced twin; the
    /// synchronous host operation is the control.
    /// </summary>
    [Theory]
    [InlineData("RS", "S[2, 3]", 1)]
    [InlineData("RSSettled", "S[6, 3, 3]", 1)]
    public async Task RunningStep_RequiredProjection_AwaitsAnAsyncHostOperation(string id, string expected, int emitted)
    {
        var source = Fixture(id).Replace("Mark(tick(),", "Mark(Pause(tick()),", StringComparison.Ordinal);
        Assert.NotEqual(Fixture(id), source);

        var synchronous = new PauseHost(asynchronous: false);
        Assert.Equal("Success " + expected, Public(KatLangEngine.Run(source, synchronous.Options())));
        Assert.Equal(1, synchronous.Pauses);

        var host = new PauseHost();
        Assert.Equal("Success " + expected, Public(await KatLangEngine.RunAsync(source, host.Options())));
        Assert.Equal(1, host.Pauses);

        var twin = new PauseHost();
        var (result, budget) = await RunTwin(Parse(source, twin.Operations), twin.Operations);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal($"ok {expected} n={emitted}", Outcome(result));
        Assert.Equal(1, twin.Pauses);
    }

    // ── The other Option S sites: a map callback, a forwarded callable, an extension step ─────────────────

    /// <summary>
    /// The same alias at the other sites that supply it without demanding it (2026-12-08): passed to <c>map</c> over an
    /// empty list and to a <c>map</c> whose <c>count</c> never applies it, forwarded to parameters that are never called,
    /// and the callee of an unused extension step <c>5.A()</c>. Nothing projects <c>y</c>, so the row's <c>tick()</c> is the
    /// first on every route, and through the public <see cref="KatLangEngine.RunAsync"/> with that <c>tick()</c> passed
    /// through a genuinely asynchronous host operation. Before Option S (61e70712^) the synchronous routes projected
    /// <c>y</c> at the supply (the row's <c>tick()</c> was 2) and the asynchronous ones threw
    /// <see cref="System.Diagnostics.UnreachableException"/>.
    /// </summary>
    [Theory]
    [InlineData("MapUnused", "S[L[], 2, 1]")]
    [InlineData("ForwardUnused", "S[0, 0, 1]")]
    [InlineData("ExtensionUnused", "S[5, 1]")]
    public async Task UnusedSite_SuppliesTheAlias_WithoutProjectingIt(string id, string expected)
    {
        var source = Fixture(id);
        await AssertEveryRoute(source, "Success " + expected, $"ok {expected} n=1");

        var paused = source.ReplaceLineEndings("\n").Replace(", tick()\n", ", Pause(tick())\n");
        Assert.NotEqual(source.ReplaceLineEndings("\n"), paused);
        var host = new PauseHost();
        Assert.Equal("Success " + expected, Public(await KatLangEngine.RunAsync(paused, host.Options())));
        Assert.Equal(1, host.Pauses);
    }

    /// <summary>
    /// The sites when the alias IS used, after an earlier effect: <c>map</c> applies it after evaluating the element,
    /// <c>Use</c> calls it after reading its <c>t</c>, and the extension step's first iteration resolves it after
    /// <c>repeat</c> demanded its count. The receiver's effect runs exactly once, at that demand, on every route, and with
    /// the receiver's <c>tick()</c> passed through a genuinely asynchronous host operation on the public
    /// <see cref="KatLangEngine.RunAsync"/> and the forced twin. Before Option S the synchronous routes ran it at the
    /// supply, ahead of the earlier effect (<c>S[L[], 3, 3]</c>, <c>S[0, 3, 3]</c> and <c>S[5, 7, 3]</c>), and the
    /// asynchronous ones threw.
    /// </summary>
    [Theory]
    [InlineData("MapApplied", "S[L[], 2, 3]", 3)]
    [InlineData("Forwarded", "S[0, 2, 3]", 3)]
    [InlineData("ExtensionStep", "S[5, 6, 3]", 3)]
    public async Task UsedSite_ProjectsTheAlias_WhenItsCallableIsDemanded(string id, string expected, int ticks)
        => await AssertReceiverRunsOnce(id, expected, ticks);

    /// <summary>
    /// The edge of Option S, unchanged by it: the written step <c>(R.Algorithm)(1)</c> is an invocation whose ROUTE the
    /// loop setup establishes (CR-13, D-4), and deciding the route resolves <c>R</c>, the runtime receiver <c>y</c>. So
    /// the receiver's <c>tick()</c> runs although the loop runs no iteration (<c>S[1, 2]</c>, as in Lean), and the
    /// asynchronous routes await it there. Through the alias <c>A = R.Algorithm</c> the same unused step runs nothing
    /// (L1i).
    /// </summary>
    [Fact]
    public async Task InlineAlgorithmStep_EstablishesItsRoute_AtTheLoopSetup()
        => await AssertReceiverRunsOnce("InlineStep", "S[1, 2]", ticks: 2);

    // The fixture on every route, then with the receiver's tick() passed through Pause: synchronously, through the public
    // asynchronous entry point and on the forced twin, each running the receiver exactly once.
    private static async Task AssertReceiverRunsOnce(string id, string expected, int ticks)
    {
        await AssertEveryRoute(Fixture(id), "Success " + expected, $"ok {expected} n=1");
        var source = Fixture(id).Replace("Mark(tick(),", "Mark(Pause(tick()),", StringComparison.Ordinal);
        Assert.NotEqual(Fixture(id), source);

        var synchronous = new PauseHost(asynchronous: false);
        Assert.Equal("Success " + expected, Public(KatLangEngine.Run(source, synchronous.Options())));
        Assert.Equal(1, synchronous.Pauses);

        var host = new PauseHost();
        Assert.Equal("Success " + expected, Public(await KatLangEngine.RunAsync(source, host.Options())));
        Assert.Equal(1, host.Pauses);

        var twin = new PauseHost();
        var (result, budget) = await RunTwin(Parse(source, twin.Operations), twin.Operations);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal($"ok {expected} n=1", Outcome(result));
        Assert.Equal(ticks, budget.TickCount);
        Assert.Equal(1, twin.Pauses);
    }

    // ── A callee cell that is now a runtime projection: same demanded outcome ────────────────────────────

    /// <summary>
    /// The declared-member route, demanded: D1 through <c>Cap(v).Algorithm</c> (IllegalInEval) and L1mRun through
    /// a running loop step (NotAnAlgorithm). Their callee cell is now a runtime projection instead of identity-only;
    /// the demanded outcome is unchanged on every route, and the forced asynchronous twin (which threw before the
    /// change) reports it too.
    /// </summary>
    [Theory]
    [InlineData("D1", "IllegalInEval", MemberRouteMessage)]
    [InlineData("L1mRun", "NotAnAlgorithm", StepNotCallableMessage)]
    public async Task NewlyRuntimeCallee_DemandedOutcome_IsUnchanged(string id, string code, string message)
    {
        var source = Fixture(id);
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(code, error.Code.ToString());
        Assert.Equal(message, error.Message);

        var expected = Public(failure);
        Assert.Equal(expected, Public(await KatLangEngine.RunAsync(source)));
        var program = Parse(source);
        var chain = Outcome(Evaluator.RunCountedObserved(program, enableOptimizations: false).Result);
        Assert.Equal(chain, Outcome(Evaluator.RunCountedObserved(program).Result));
        var (twin, budget) = await RunTwin(program);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal(chain, Outcome(twin));
    }

    /// <summary>
    /// The captured plan <c>A(1)</c>'s callee cell (read through the internal META seam: <c>Spy</c> captures the plan
    /// cell unforced), on the synchronous engine and the forced twin. D1 and D2 are now RUNTIME PROJECTIONS (identity-
    /// only before the change, when setup projected <c>y</c>). D1i remains a runtime projection. S1's static route
    /// keeps its cell identity-only. Every outcome is the one the ordinary program gives.
    /// </summary>
    [Theory]
    [InlineData("D1", true, "err IllegalInEval")]
    [InlineData("D2", true, "err IllegalInEval")]
    [InlineData("D1i", true, "ok 8 n=1")]
    [InlineData("S1", false, "ok 5 n=1")]
    public async Task CapturedCalleeCellKind_FollowsWhatSupplyCanKnow(string id, bool runtime, string outcome)
    {
        foreach (var asyncEngine in new[] { false, true })
        {
            var (result, captured) = await RunSpy(Fixture(id), asyncEngine);
            Assert.Equal(outcome, result.IsOk ? Outcome(result) : "err " + result.Error.Code);
            var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
            Assert.True(plan.HasCalleeCell, $"{id} (async={asyncEngine}): the callee cell was not established");
            Assert.Equal(runtime, plan.CalleeCell.HasRuntimeProjection);
            Assert.Null(plan.CalleeCell.Refusal);
        }
    }

    // Here the receiver's runtime alias is reached through a member of R. The head R
    // itself has static structure. Both the zero-iteration and first-iteration paths matter.
    [Theory]
    [InlineData("L1m", "S[1, 1]")]
    [InlineData("RS", "S[2, 3]")]
    public async Task MemberOfStaticReceiver_DefersItsProjectionUntilTheStepRuns(string id, string expected)
    {
        var original = Fixture(id).ReplaceLineEndings("\n");
        var source = original.Replace("R = y\n  A = R.Algorithm",
            "R = { public Member = y }\n  A = R.Member.Algorithm", StringComparison.Ordinal);
        Assert.NotEqual(original, source);
        await AssertEveryRoute(source, "Success " + expected, $"ok {expected} n=1");
    }

    // D1's first callee cell was established before anyone read the receiver. Its VALUE demand
    // settled the declared-member route, then failed the static path selection. Classify the
    // same name afresh in its captured activation to distinguish reuse from deferring again.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task SettledMemberRoute_ChangesFreshClassification_AndChecksContinuation(bool asyncEngine)
    {
        var (result, captured) = await RunSpy(D1, asyncEngine);
        Assert.IsType<EvalError.IllegalInEval>(result.Error.UnwrapContext());
        var plan = Assert.IsType<Evaluator.InvocationPlan>(captured.Suspension);
        var original = plan.CalleeCell;
        Assert.True(original.HasRuntimeProjection);

        var settled = Evaluator.CalleeCellOf(plan);
        Assert.False(settled.HasRuntimeProjection);
        var limit = plan.Caller.Budget.RetainTerminal(new EvalError.EvaluationStepLimitExceeded(1));
        var stopped = Evaluator.CalleeCellOf(plan);
        Assert.True(stopped.HasRuntimeProjection);
        Assert.Same(limit, stopped.ProjectCallable().Error);
        Assert.Same(original, plan.CalleeCell);
    }

    // ── Host cancellation ────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// <c>Stop</c> cancels the caller's own token when <c>y</c>'s receiver runs. An unused step never runs it, so the
    /// run succeeds with the token still live (before the change the synchronous run threw while setting the loop up,
    /// and the asynchronous one threw <see cref="System.Diagnostics.UnreachableException"/>); the plain step is the
    /// control. The other unused sites (2026-12-08) never run it either.
    /// </summary>
    [Theory]
    [InlineData("L1i", "S[1, 1]")]
    [InlineData("L1m", "S[1, 1]")]
    [InlineData("L1p", "S[1, 1]")]
    [InlineData("MapUnused", "S[L[], 2, 1]")]
    [InlineData("ForwardUnused", "S[0, 0, 1]")]
    [InlineData("ExtensionUnused", "S[5, 1]")]
    public async Task UnusedStep_NeverRunsItsReceiver_SoItsCancellationNeverHappens(string id, string expected)
    {
        var source = Fixture(id).Replace("Mark(tick(),", "Mark(Stop(0),", StringComparison.Ordinal);
        Assert.NotEqual(Fixture(id), source);
        foreach (var route in CancellationRoutes)
        {
            var host = new PauseHost(asynchronous: route is "RunAsync" or "twin");
            Assert.Equal("ok " + expected, await RunCancellable(route, source, host));
            Assert.False(host.Cancellation.IsCancellationRequested, $"{id} {route}: the receiver ran");
        }
    }

    /// <summary>
    /// Cancellation DURING A REQUIRED PROJECTION: the running step's first iteration projects <c>y</c>, whose receiver
    /// runs <c>Stop</c>. Every route ends with <see cref="OperationCanceledException"/> carrying the caller's token — the
    /// public synchronous and asynchronous entry points, the generic evaluator and the forced twin — with RS reaching
    /// the projection in the loop and RSSettled reaching it in the preceding <c>A(5)</c> call. The used sites reach it
    /// when <c>map</c> applies the alias, when <c>Use</c> calls it and in the extension step's first iteration; the inline
    /// step reaches it while the loop is set up.
    /// </summary>
    [Theory]
    [InlineData("RS")]
    [InlineData("RSSettled")]
    [InlineData("MapApplied")]
    [InlineData("Forwarded")]
    [InlineData("ExtensionStep")]
    [InlineData("InlineStep")]
    public async Task HostCancellation_DuringARequiredProjection_EndsTheRunWithTheCallersToken(string id)
    {
        var source = Fixture(id).Replace("Mark(tick(),", "Mark(Stop(0),", StringComparison.Ordinal);
        Assert.NotEqual(Fixture(id), source);
        foreach (var route in CancellationRoutes)
        {
            var host = new PauseHost(asynchronous: route is "RunAsync" or "twin");
            var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => RunCancellable(route, source, host));
            Assert.True(host.Cancellation.IsCancellationRequested, $"{id} {route}");
            Assert.Equal(host.Cancellation.Token, cancelled.CancellationToken);
        }
    }

    private static readonly string[] CancellationRoutes = ["Run", "RunAsync", "generic", "twin"];

    // Runs a cancellable fixture: the public entry points (the asynchronous one with the row's tick() passed through
    // the asynchronous Pause, so the run takes the twin), the generic evaluator and the forced twin.
    private static async Task<string> RunCancellable(string route, string source, PauseHost host)
    {
        var token = host.Cancellation.Token;
        switch (route)
        {
            case "Run":
                return PublicOutcome(KatLangEngine.Run(source, host.Options(token)));
            case "RunAsync":
                var paused = source.ReplaceLineEndings("\n").Replace(", tick()\n", ", Pause(tick())\n");
                Assert.NotEqual(source.ReplaceLineEndings("\n"), paused);
                return PublicOutcome(await KatLangEngine.RunAsync(paused, host.Options(token)));
            case "generic":
            {
                var (result, _) = Evaluator.RunCountedObserved(Parse(source, host.Operations), enableOptimizations: false,
                    hostOperations: host.Operations, cancellationToken: token);
                return SimpleOutcome(result);
            }
            default:
            {
                var (result, budget) = await RunTwin(Parse(source, host.Operations), host.Operations, token);
                Assert.True(budget.IsAsynchronousRun);
                return SimpleOutcome(result);
            }
        }
    }

    // ── Plumbing ─────────────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// The host: <c>Pause</c> (identity; genuinely asynchronous unless <c>asynchronous</c> is false) and <c>Stop</c>,
    /// which cancels the caller's token and returns its argument.
    /// </summary>
    private sealed class PauseHost
    {
        private int _pauses;

        public PauseHost(bool asynchronous = true)
        {
            var source = Cancellation;
            Operations = HostOperations.Create(
                asynchronous
                    ? HostOperation.CreateAsync("Pause", async (args, _) =>
                    {
                        Interlocked.Increment(ref _pauses);
                        await Task.Yield();
                        return args[0];
                    }, "x")
                    : HostOperation.Create("Pause", (args, _) =>
                    {
                        Interlocked.Increment(ref _pauses);
                        return args[0];
                    }, "x"),
                HostOperation.Create("Stop", (args, _) =>
                {
                    source.Cancel();
                    return args[0];
                }, "x"));
        }

        public CancellationTokenSource Cancellation { get; } = new();

        public HostOperations Operations { get; }

        public int Pauses => Volatile.Read(ref _pauses);

        public RunOptions Options(CancellationToken token = default)
            => new() { HostOperations = Operations, EvaluationCancellationToken = token };
    }

    /// <summary>The public routes and every evaluator route of a host-free fixture give the same outcome.</summary>
    private static async Task AssertEveryRoute(string source, string expectedPublic, string expectedOutcome)
    {
        Assert.Equal(expectedPublic, Public(KatLangEngine.Run(source)));
        Assert.Equal(expectedPublic, Public(await KatLangEngine.RunAsync(source)));
        var program = Parse(source);
        Assert.Equal(expectedOutcome, Outcome(Evaluator.RunCountedObserved(program, enableOptimizations: false).Result));
        Assert.Equal(expectedOutcome, Outcome(Evaluator.RunCountedObserved(program).Result));
        var (twin, budget) = await RunTwin(program);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal(expectedOutcome, Outcome(twin));
    }

    private static Expr Parse(string source) => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    private static Expr Parse(string source, HostOperations operations)
    {
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        return new Expr.AlgorithmExpr(parsed.Root);
    }

    /// <summary>The FORCED asynchronous twin: an async-capable cache routes the run through the twin family.</summary>
    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> RunTwin(
        Expr program, HostOperations? operations = null, CancellationToken token = default)
        => await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program,
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
            observations: new EvaluationObservations(), hostOperations: operations, cancellationToken: token));

    /// <summary>
    /// Runs the seam form of a D/S fixture: <c>Spy(x) = 0</c> is dropped and <c>Spy</c> becomes a META receiver
    /// (<see cref="InvocationPlanTestSeam"/>) that captures the plan cell it is given, unforced.
    /// </summary>
    private static async Task<(EvalResult<Evaluator.CountedResult> Result, NeedCell Captured)> RunSpy(string source, bool asyncEngine)
    {
        var operations = HostOperations.Create(
            HostOperation.Create("Spy", (_, _) => throw new InvalidOperationException("Spy reached as an ordinary host operation"), "x"));
        var text = string.Join('\n', source.ReplaceLineEndings("\n").Split('\n').Where(static line => line != "Spy(x) = 0"));
        var program = Parse(text, operations);
        NeedCell? captured = null;
        var receivers = new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
        {
            ["Spy"] = cells =>
            {
                Assert.Null(captured);
                captured = Assert.Single(cells);
                return new Result.Atom(0);
            },
        };
        EvalResult<Evaluator.CountedResult> result;
        using (InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam(receivers)))
        {
            result = asyncEngine
                ? (await RunTwin(program, operations)).Result
                : Evaluator.RunCountedObserved(program, hostOperations: operations, observations: new EvaluationObservations()).Result;
        }
        return (result, captured ?? throw new InvalidOperationException("Spy captured no cell."));
    }

    private static string Outcome(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk
            ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) + " n=" + result.Value.EmittedCount
            : "err " + KatLangError.FromEvalError(result.Error).Code + ": " + KatLangError.FromEvalError(result.Error).Message
                + " @" + result.Error.Span;

    private static string SimpleOutcome(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : "err " + result.Error.Code;

    private static string PublicOutcome(RunResult run) => run switch
    {
        RunResult.Success ok => "ok " + SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => "err " + string.Join(" | ", failure.Errors.Select(static e => e.Code)),
        _ => run.GetType().Name,
    };

    private static string Public(RunResult run) => run switch
    {
        RunResult.Success ok => "Success " + SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => "EvalFailure " + string.Join(" | ", failure.Errors.Select(static e => $"{e.Code} @{e.Span}: {e.Message}")),
        _ => run.GetType().Name,
    };
}
