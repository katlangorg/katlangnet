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
/// <c>X12*</c> rows the three engines.</para>
///
/// <para><b>The inline step (owner decision 2026-12-09, Option 2).</b> InlineStep was the edge of Option S: the loop
/// setup established the ROUTE of an inline <c>(R.Algorithm)(1)</c> step (D-4), and deciding it resolved the runtime
/// receiver <c>y</c> in both engines, so an unused step ran <c>Mark</c>'s <c>tick()</c> (<c>S[1, 2]</c>) and a counted
/// step ran it before <c>repeat</c> demanded its count (<c>S[3, 3]</c>, against <c>S[2, 3]</c> through the alias). Now
/// the setup establishes such a step's callee cell and leaves its route to the first iteration
/// (<c>Evaluator.LoopDefersRoute</c>, Lean <c>NeedPlan.loopDefersRoute</c>), exactly as the alias form: the conformance
/// cases <c>loop-step-inline-algorithm-setup-projects-nothing</c>,
/// <c>loop-step-inline-algorithm-projects-when-the-step-runs</c> and
/// <c>loop-step-inline-algorithm-failing-receiver-fails-at-the-first-iteration</c> pin the Lean results, and the
/// inline-step tests below every C# route.</para>
///
/// <para><b>Every spelling (owner decision 2026-12-09, Option 1).</b> The source task deferred only a step whose receiver
/// it classified as runtime (a parameter head, or an alias reached by navigation), so <c>R = G</c> then
/// <c>R.Algorithm(1).repeat(0)</c> gave <c>1</c> while <c>G.Algorithm(1).repeat(0)</c> was still refused at the setup
/// (LocalOnlyProperty, Reviewer 1's witness): its claim that deferring a static receiver had no observable effect was
/// wrong. Now EVERY <c>.Algorithm</c> step leaves its route, with the member's selection and access check, to the
/// iteration that first needs the step, whatever its receiver
/// (<see cref="AlgorithmStep_ChecksItsMember_WhenAnIterationFirstNeedsIt_ForEverySpelling"/>). The setup keeps the checks
/// of the step's shape that read no member and run nothing (<see cref="SetupChecks_ThatReadNoMember_StayAtTheSetup"/>),
/// and the route of every other dotted member step, which decides that step's initial state
/// (<see cref="OtherMemberSteps_GetTheirRouteAtTheSetup"/>).</para>
///
/// <para><b>What did not.</b> A route decision that needs no projection is made at supply time exactly as before
/// (<c>S1</c> stays identity-only), cancellation and terminal results keep their rules, and a callee cell is still
/// published only after a successful transport (4fc09ff5). A cell that is now a runtime projection instead of
/// identity-only (<c>D1</c>, <c>D2</c>, the declared-member route) gives the same demanded outcome.</para>
///
/// <para><b>Static receivers (owner decision 2026-12-09, Option B).</b> A step that reads a local-only member through a
/// STATIC path (<c>G.Algorithm</c>, <c>R.Algorithm</c> with <c>R = G</c>, the callable alias <c>A = G.Algorithm</c>,
/// <c>G2.F</c>) written where no call of its owner can be active can never pass its access check, so the front end
/// refuses the program before it runs, with any count: the public entry points evaluate nothing. When an iteration first
/// needs the step, or the setup decides a route, is still observable through a RUNTIME receiver (the parameter
/// spelling <c>Use(o) = o.Algorithm(1).repeat(…)</c> with <c>Use(G)</c>), and the evaluator keeps that timing on a
/// host-built tree the front end would refuse, which the tests below run directly.</para>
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
    /// InlineStep (<c>loop-step-inline-algorithm-setup-projects-nothing</c>): the written step <c>(R.Algorithm)(1)</c> is
    /// an invocation whose receiver <c>R</c> is the runtime value <c>y</c>, so the loop setup establishes its callee cell
    /// and leaves its route to the first iteration (owner decision 2026-12-09). No iteration runs, so <c>Mark</c>'s
    /// <c>tick()</c> never does (it did before the decision: <c>S[1, 2]</c>).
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

    /// <summary>
    /// The inline-step matrix (owner decision 2026-12-09): InlineStep's program whose row is
    /// <c>repeat(STEP, COUNT), tick()</c>, the step written inline (<c>(R.Algorithm)(1)</c>), in the dot form
    /// (<c>R.Algorithm(1)</c>), on the parameter itself (<c>(y.Algorithm)(1)</c>) or through the alias
    /// <c>A = R.Algorithm</c> (<c>A(1)</c>), and <c>y</c>'s receiver <c>Mark(tick(), Cap(Ref()))</c> or the failing
    /// <c>Boom(tick(), Cap(Ref()))</c>, whose <c>t / 0</c> fails after its <c>tick()</c>.
    /// </summary>
    private static string StepProgram(string form, string count, bool failing = false)
    {
        var step = form switch
        {
            "inline" => "(R.Algorithm)(1)",
            "dot" => "R.Algorithm(1)",
            "parameter" => "(y.Algorithm)(1)",
            "alias" => "A(1)",
            _ => throw new ArgumentOutOfRangeException(nameof(form), form, null),
        };
        var receiver = failing ? "Boom" : "Mark";
        return $$"""
            Cap(meta r) = r
            Mark(t, v) = if(t >= 0, v, v)
            Boom(t, v) = if(t / 0 >= 0, v, v)
            K(x) = x + 1
            Ref = Cap(K(1))
            F(y) = {
              R = y
              A = R.Algorithm
              repeat({{step}}, {{count}}), tick()
            }
            F({{receiver}}(tick(), Cap(Ref())).Algorithm)
            """;
    }

    /// <summary>The four step forms of <see cref="StepProgram"/>.</summary>
    private static readonly string[] StepForms = ["inline", "dot", "parameter", "alias"];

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
        "InlineRun" => StepProgram("inline", "1"),
        "InlineCounted" => StepProgram("inline", "tick()"),
        "DotRun" => StepProgram("dot", "1"),
        "ParameterRun" => StepProgram("parameter", "1"),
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

    // ── The inline .Algorithm step: its route waits for the first iteration (owner decision 2026-12-09) ──

    /// <summary>
    /// Zero, one and two iterations and a counted step, for the step written inline, in the dot form, on the parameter
    /// and through the alias: every form gives the same value, the same <c>tick()</c> and step counts and the same
    /// publications on the generic, optimized, suspending asynchronous and forced-twin routes, and its receiver runs
    /// the same number of times (<see cref="AssertReceiverRuns"/>). With zero iterations the receiver never runs and
    /// nothing is published; the first iteration projects it ONCE, reading <c>Ref</c> once, and the second iteration
    /// reuses that callee; a counted step demands its count first (count 1, receiver 2, row 3). Before the decision the
    /// three inline forms gave <c>S[1, 2]</c> for zero iterations and <c>S[3, 3]</c> for the counted step: the setup ran
    /// the receiver before anything else.
    /// </summary>
    [Theory]
    [MemberData(nameof(StepMatrixRows))]
    public async Task InlineAndAliasSteps_ProjectTheReceiver_AtTheFirstIteration(
        string form, string count, string expected, int ticks, int steps, int refPublications)
    {
        var source = StepProgram(form, count);
        var routes = ZeroArgPublicationObserver.Observe("inline-step", $"{form} {count}", Parse(source));
        foreach (var (route, result, budget) in new[]
        {
            ("generic", routes.Generic, routes.Budgets.Generic),
            ("optimized", routes.Optimized, routes.Budgets.Optimized),
            ("async", routes.Asynchronous, routes.AsynchronousBudget),
        })
        {
            Assert.Equal($"ok {expected} n=1", Outcome(result));
            Assert.True(ticks == budget.TickCount, $"{form} {count} {route}: {budget.TickCount} ticks");
            Assert.True(steps == budget.ConsumedSteps, $"{form} {count} {route}: {budget.ConsumedSteps} steps");
        }

        Assert.Equal(refPublications, routes.Publications.Total);
        Assert.Equal(refPublications, routes.Publications.Published("Ref"));
        var (twin, twinBudget) = await RunTwin(Parse(source));
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.Equal($"ok {expected} n=1", Outcome(twin));
        Assert.Equal(ticks, twinBudget.TickCount);
        Assert.Equal(steps, twinBudget.ConsumedSteps);
        await AssertReceiverRuns(source, expected, ticks, runs: count == "0" ? 0 : 1);
    }

    public static TheoryData<string, string, string, int, int, int> StepMatrixRows()
    {
        var rows = new TheoryData<string, string, string, int, int, int>();
        foreach (var form in StepForms)
        {
            rows.Add(form, "0", "S[1, 1]", 1, 1, 0);
            rows.Add(form, "1", "S[2, 2]", 2, 6, 1);
            rows.Add(form, "2", "S[3, 2]", 2, 7, 1);
            rows.Add(form, "tick()", "S[2, 3]", 3, 6, 1);
        }

        return rows;
    }

    /// <summary>
    /// A FAILING receiver (<c>Boom</c>: its <c>tick()</c>, then <c>t / 0</c>) in every step form: with zero iterations
    /// nothing projects it and the run succeeds (<c>S[1, 1]</c>); with one iteration the run fails with the receiver's
    /// <c>DivisionByZero</c> at the first iteration, inside <c>repeat</c>; a counted step demands its count first, so its
    /// receiver's <c>tick()</c> is the second. Before the decision the three inline forms failed at the setup in all three
    /// programs, the counted one before its count.
    /// </summary>
    [Theory]
    [InlineData("inline")]
    [InlineData("dot")]
    [InlineData("parameter")]
    [InlineData("alias")]
    public async Task FailingReceiver_FailsAtTheFirstIteration_AndNeverWithoutOne(string form)
    {
        await AssertEveryRoute(StepProgram(form, "0", failing: true), "Success S[1, 1]", "ok S[1, 1] n=1");
        foreach (var (count, ticks) in new[] { ("1", 1), ("tick()", 2) })
        {
            var source = StepProgram(form, count, failing: true);
            var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
            var error = Assert.Single(failure.Errors);
            Assert.Equal("DivisionByZero", error.Code.ToString());
            Assert.Equal(FailingReceiverMessage, error.Message);
            Assert.Equal(Public(failure), Public(await KatLangEngine.RunAsync(source)));

            var program = Parse(source);
            var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
            var (optimized, optimizedBudget) = Evaluator.RunCountedObserved(program);
            var (twin, twinBudget) = await RunTwin(program);
            Assert.True(twinBudget.IsAsynchronousRun);
            foreach (var (result, budget) in new[] { (generic, genericBudget), (optimized, optimizedBudget), (twin, twinBudget) })
            {
                Assert.Equal(Outcome(generic), Outcome(result));
                Assert.Equal(ticks, budget.TickCount);
                Assert.Equal(2, budget.ConsumedSteps);
            }
        }
    }

    private const string FailingReceiverMessage =
        "while evaluating call to F: while evaluating call to repeat: while evaluating call to Boom: while evaluating call to if: "
        + "Division by zero";

    // ── Option 1 (owner decision 2026-12-09): the member check of every `.Algorithm` spelling ─────────────────

    /// <summary>
    /// <c>G(x) = { public Algorithm = x; 0 }</c>: outside a call of <c>G</c> its member <c>Algorithm</c> cannot be read,
    /// because it reads <c>G</c>'s parameter <c>x</c>. A loop checks its step's member when an iteration first needs the
    /// step, for EVERY spelling of the step (owner decision 2026-12-09, Option 1): the dotted step on <c>G</c>, through
    /// the alias <c>R = G</c> and through the parameter <c>o</c> supplied <c>G</c>, the grouped step on <c>G</c> and
    /// through <c>R</c>, and the step through the callable alias <c>A = G.Algorithm</c>. With zero iterations every
    /// spelling gives <c>1</c>; with one iteration every spelling is refused (LocalOnlyProperty) at the first iteration;
    /// with a <c>tick()</c> count the count runs first (one tick) and then the member is refused. Every route agrees —
    /// the public synchronous and asynchronous entry points, the generic and optimized evaluators and the forced
    /// asynchronous twin — with the same <c>tick()</c> and step counts (the parameter spelling's call of <c>Use</c> is
    /// its one step). Before the decision (4ed3d112) the three dotted spellings were refused while the loop was set up,
    /// even with zero iterations and before a counted loop's <c>tick()</c>, and the Option 2 candidate deferred only
    /// the alias and parameter spellings. Lean: the <c>loop-step-algorithm-member-check-*</c> conformance cases and the
    /// tick guards of <c>SupplyTimeClassificationGuards.lean</c>.
    /// <para>Since the never-passing read (owner decision 2026-12-09, Option B) the five STATIC spellings are refused
    /// before the program runs, with every count, on both public entry points: their path to <c>Algorithm</c> is written
    /// where no call of <c>G</c> can be active. The parameter spelling keeps the public outcomes above, and the evaluator
    /// routes keep them for every spelling on the elaborated tree, which a host could build itself.</para>
    /// </summary>
    [Theory]
    [MemberData(nameof(MemberCheckRows))]
    public async Task AlgorithmStep_ChecksItsMember_WhenAnIterationFirstNeedsIt_ForEverySpelling(
        string spelling, string count, string expected, int ticks, int steps)
    {
        var source = MemberCheckProgram(spelling, count);
        var run = KatLangEngine.Run(source);
        Expr program;
        if (MemberCheckReadPosition(spelling) is { } position)
        {
            NeverPassingReadTests.AssertRefusedBeforeRunning(run, "Algorithm", position.Line, position.Column);
            program = HostTree(source);
        }
        else if (expected == "refused")
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(run);
            Assert.Equal("LocalOnlyProperty", Assert.Single(failure.Errors).Code.ToString());
            program = Parse(source);
        }
        else
        {
            Assert.Equal("Success " + expected, Public(run));
            program = Parse(source);
        }

        Assert.Equal(Public(run), Public(await KatLangEngine.RunAsync(source)));
        var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        var (optimized, optimizedBudget) = Evaluator.RunCountedObserved(program);
        var (twin, twinBudget) = await RunTwin(program);
        Assert.True(twinBudget.IsAsynchronousRun);
        if (expected == "refused")
        {
            Assert.StartsWith("err LocalOnlyProperty: ", Outcome(generic));
        }
        else
        {
            Assert.Equal($"ok {expected} n=1", Outcome(generic));
        }

        foreach (var (route, result, budget) in new[]
        {
            ("generic", generic, genericBudget),
            ("optimized", optimized, optimizedBudget),
            ("twin", twin, twinBudget),
        })
        {
            Assert.Equal(Outcome(generic), Outcome(result));
            Assert.True(ticks == budget.TickCount, $"{spelling} {count} {route}: {budget.TickCount} ticks");
            Assert.True(steps == budget.ConsumedSteps, $"{spelling} {count} {route}: {budget.ConsumedSteps} steps");
        }
    }

    public static TheoryData<string, string, string, int, int> MemberCheckRows()
    {
        var rows = new TheoryData<string, string, string, int, int>();
        foreach (var spelling in MemberCheckSpellingNames)
        {
            var steps = spelling == "dotted-through-parameter" ? 1 : 0;
            rows.Add(spelling, "0", "1", 0, steps);
            rows.Add(spelling, "1", "refused", 0, steps);
            rows.Add(spelling, "tick()", "refused", 1, steps);
        }

        return rows;
    }

    /// <summary>
    /// The counted loop with its count's <c>tick()</c> passed through <c>Pause</c>: synchronously, through the public
    /// asynchronous entry point with a genuinely asynchronous host operation and on the forced twin, every spelling
    /// demands its count ONCE, and only then is its member refused. Since the never-passing read (Option B) the public
    /// entry points refuse the five static spellings before running, so not even the count's <c>Pause</c> runs there;
    /// the parameter spelling, and the forced twin on every spelling's elaborated tree, keep the order above.
    /// </summary>
    [Theory]
    [MemberData(nameof(MemberCheckSpellings))]
    public async Task AlgorithmStep_CountedLoop_RunsItsCount_BeforeTheMemberIsRefused(string spelling)
    {
        var source = MemberCheckProgram(spelling, "Pause(tick())");
        var position = MemberCheckReadPosition(spelling);

        var synchronous = new PauseHost(asynchronous: false);
        var syncRun = KatLangEngine.Run(source, synchronous.Options());
        var host = new PauseHost();
        var asyncRun = await KatLangEngine.RunAsync(source, host.Options());
        if (position is { } read)
        {
            NeverPassingReadTests.AssertRefusedBeforeRunning(syncRun, "Algorithm", read.Line, read.Column);
            NeverPassingReadTests.AssertRefusedBeforeRunning(asyncRun, "Algorithm", read.Line, read.Column);
            Assert.Equal(0, synchronous.Pauses);
            Assert.Equal(0, host.Pauses);
        }
        else
        {
            Assert.Equal("LocalOnlyProperty", Assert.Single(Assert.IsType<RunResult.EvalFailure>(syncRun).Errors).Code.ToString());
            Assert.Equal(1, synchronous.Pauses);
            Assert.Equal("LocalOnlyProperty", Assert.Single(Assert.IsType<RunResult.EvalFailure>(asyncRun).Errors).Code.ToString());
            Assert.Equal(1, host.Pauses);
        }

        var twin = new PauseHost();
        var program = position is null ? Parse(source, twin.Operations) : HostTree(source, twin.Operations);
        var (result, budget) = await RunTwin(program, twin.Operations);
        Assert.True(budget.IsAsynchronousRun);
        Assert.StartsWith("err LocalOnlyProperty: ", Outcome(result));
        Assert.Equal(1, budget.TickCount);
        Assert.Equal(1, twin.Pauses);
    }

    public static TheoryData<string> MemberCheckSpellings()
    {
        var rows = new TheoryData<string>();
        foreach (var spelling in MemberCheckSpellingNames)
        {
            rows.Add(spelling);
        }

        return rows;
    }

    /// <summary>The six spellings of a loop step over <c>G</c>'s member <c>Algorithm</c>, with <c>count</c> iterations.</summary>
    private static string MemberCheckProgram(string spelling, string count)
    {
        var rows = spelling switch
        {
            "dotted" => $"G.Algorithm(1).repeat({count})",
            "dotted-through-alias" => $"R = G\nR.Algorithm(1).repeat({count})",
            "dotted-through-parameter" => $"Use(o) = o.Algorithm(1).repeat({count})\nUse(G)",
            "grouped" => $"repeat((G.Algorithm)(1), {count})",
            "grouped-through-alias" => $"R = G\nrepeat((R.Algorithm)(1), {count})",
            "callable-alias" => $"A = G.Algorithm\nA(1).repeat({count})",
            _ => throw new ArgumentOutOfRangeException(nameof(spelling), spelling, null),
        };
        return "G(x) = {\n    public Algorithm = x\n    0\n}\n" + rows;
    }

    private static readonly string[] MemberCheckSpellingNames =
        ["dotted", "dotted-through-alias", "dotted-through-parameter", "grouped", "grouped-through-alias", "callable-alias"];

    /// <summary>
    /// Where a spelling of <see cref="MemberCheckProgram"/> writes its static path to <c>G</c>'s local-only
    /// <c>Algorithm</c>, which the front end refuses before running (Option B); <c>null</c> for the parameter spelling,
    /// whose receiver is known only at run time. A grouped path is reported at its written span, which starts at its
    /// opening parenthesis.
    /// </summary>
    private static (int Line, int Column)? MemberCheckReadPosition(string spelling) => spelling switch
    {
        "dotted" => (5, 1),
        "dotted-through-alias" => (6, 1),
        "dotted-through-parameter" => null,
        "grouped" => (5, 8),
        "grouped-through-alias" => (6, 8),
        "callable-alias" => (5, 5),
        _ => throw new ArgumentOutOfRangeException(nameof(spelling), spelling, null),
    };

    /// <summary>
    /// What still happens at the setup (owner decisions 2026-12-09): the checks of the step's SHAPE that read no member
    /// and run nothing. An argument that is no supplied call computation is refused while META binds <c>step</c>
    /// (<c>repeat(5, tick())</c>), and a step whose written form selects a value operation is refused before the count
    /// is demanded (<c>NotAnAlgorithm</c>, D-1A). Neither runs the count's <c>tick()</c>, on any route.
    /// </summary>
    [Fact]
    public async Task SetupChecks_ThatReadNoMember_StayAtTheSetup()
    {
        foreach (var source in new[] { "repeat(5, tick()), tick()", "5.string().repeat(tick()), tick()" })
        {
            var refused = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
            Assert.Equal("NotAnAlgorithm", Assert.Single(refused.Errors).Code.ToString());
            Assert.Equal(Public(refused), Public(await KatLangEngine.RunAsync(source)));
            var program = Parse(source);
            var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
            var (twin, twinBudget) = await RunTwin(program);
            Assert.True(twinBudget.IsAsynchronousRun);
            Assert.Equal(Outcome(generic), Outcome(twin));
            Assert.Equal(0, genericBudget.TickCount);
            Assert.Equal(0, twinBudget.TickCount);
        }
    }

    /// <summary>
    /// An <c>.Algorithm</c> step over a STATIC receiver that declares <c>Algorithm</c> calls that member in every form,
    /// as before, and gets its route at the first iteration like every other <c>.Algorithm</c> step (owner decision
    /// 2026-12-09, Option 1). Only the setup's supply precedes that route: a failing explicit spread written in the
    /// step's arguments (<c>G.Algorithm((1 / 0)*)</c>) is now reported before the member could be refused, as through
    /// the callable alias <c>A((1 / 0)*)</c> (before the decision the dotted step reported LocalOnlyProperty there).
    /// Since the never-passing read (Option B) the two static paths to <c>G</c>'s local-only <c>Algorithm</c> are
    /// refused before the program runs, so the public entry points report neither; a RUNTIME receiver
    /// (<c>Use(o) = o.Algorithm((1 / 0)*).repeat(0)</c> with <c>Use(G)</c>) keeps the supply's failure publicly, and the
    /// evaluator keeps it on the elaborated trees of the static paths.
    /// </summary>
    [Fact]
    public async Task AlgorithmStep_OverAStaticReceiver_GetsItsRouteAtTheFirstIteration()
    {
        const string Obj = "Obj = {\n  public Algorithm(z) = z * 10\n}\n";
        await AssertEveryRoute(Obj + "repeat((Obj.Algorithm)(1), tick()), tick()", "Success S[10, 2]", "ok S[10, 2] n=2");
        await AssertEveryRoute(Obj + "Obj.Algorithm(1).repeat(tick()), tick()", "Success S[10, 2]", "ok S[10, 2] n=2");
        await AssertEveryRoute(Obj + "Obj.Algorithm(1).repeat(2)", "Success 100", "ok 100 n=1");
        await AssertEveryRoute(Obj + "Obj.Algorithm(1).repeat(0)", "Success 1", "ok 1 n=1");

        const string G = "G(x) = {\n    public Algorithm = x\n    0\n}\n";
        foreach (var (rows, read) in new (string Rows, (int Line, int Column)? Read)[]
        {
            ("G.Algorithm((1 / 0)*).repeat(0)", (5, 1)),
            ("A = G.Algorithm\nA((1 / 0)*).repeat(0)", (5, 5)),
            ("Use(o) = o.Algorithm((1 / 0)*).repeat(0)\nUse(G)", null),
        })
        {
            var source = G + rows;
            var run = KatLangEngine.Run(source);
            Expr program;
            if (read is { } position)
            {
                NeverPassingReadTests.AssertRefusedBeforeRunning(run, "Algorithm", position.Line, position.Column);
                program = HostTree(source);
            }
            else
            {
                var failure = Assert.IsType<RunResult.EvalFailure>(run);
                Assert.Equal("DivisionByZero", Assert.Single(failure.Errors).Code.ToString());
                program = Parse(source);
            }

            Assert.Equal(Public(run), Public(await KatLangEngine.RunAsync(source)));
            var generic = Outcome(Evaluator.RunCountedObserved(program, enableOptimizations: false).Result);
            Assert.StartsWith("err DivisionByZero: ", generic);
            Assert.Equal(generic, Outcome(Evaluator.RunCountedObserved(program).Result));
            var (twin, budget) = await RunTwin(program);
            Assert.True(budget.IsAsynchronousRun);
            Assert.Equal(generic, Outcome(twin));
        }
    }

    /// <summary>
    /// The setup decision that REMAINS, unchanged, for every other member step: a dotted step <c>t.N(args)</c> whose
    /// name is not <c>Algorithm</c> gets its route while the loop is set up, because that route decides the loop's
    /// initial state (the member route starts from <c>args</c>, the extension route from the receiver followed by
    /// <c>args</c>, and a value intrinsic is refused, D-1A). Choosing it selects the member and checks its access, so
    /// <c>G2.F(1)</c> is refused before a counted loop's <c>tick()</c> and even with zero iterations, and a runtime
    /// receiver runs while the loop is set up (<c>S[1, 2]</c>). The grouped step <c>(t.N)(args)</c> starts from
    /// <c>args</c> on every route, so its member is read only at the first iteration, after the count, and an unused one
    /// never runs its receiver (<c>S[1, 1]</c>). Lean: <c>loop-step-member-route-is-decided-at-the-setup</c>.
    /// <para>Since the never-passing read (owner decision 2026-12-09, Option B) the STATIC paths <c>G2.F</c> are refused
    /// before the program runs, the unused grouped step <c>repeat((G2.F)(1), 0)</c> included: the evaluator keeps the
    /// timing above on their elaborated trees, and the RUNTIME receiver <c>o</c> supplied <c>G2</c> keeps it publicly.</para>
    /// </summary>
    [Fact]
    public async Task OtherMemberSteps_GetTheirRouteAtTheSetup()
    {
        const string G2 = "G2(x) = {\n    public F = x\n    0\n}\n";
        foreach (var (rows, ticks, read) in new (string Rows, int Ticks, (int Line, int Column)? Read)[]
        {
            ("G2.F(1).repeat(tick())", 0, (5, 1)),
            ("G2.F(1).repeat(0)", 0, (5, 1)),
            ("repeat((G2.F)(1), tick())", 1, (5, 8)),
            ("Use(o) = o.F(1).repeat(tick())\nUse(G2)", 0, null),
            ("Use(o) = o.F(1).repeat(0)\nUse(G2)", 0, null),
            ("Use(o) = repeat((o.F)(1), tick())\nUse(G2)", 1, null),
        })
        {
            var source = G2 + rows;
            var run = KatLangEngine.Run(source);
            Expr program;
            if (read is { } position)
            {
                NeverPassingReadTests.AssertRefusedBeforeRunning(run, "F", position.Line, position.Column);
                program = HostTree(source);
            }
            else
            {
                var failure = Assert.IsType<RunResult.EvalFailure>(run);
                Assert.Equal("LocalOnlyProperty", Assert.Single(failure.Errors).Code.ToString());
                program = Parse(source);
            }

            Assert.Equal(Public(run), Public(await KatLangEngine.RunAsync(source)));
            var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
            var (twin, twinBudget) = await RunTwin(program);
            Assert.True(twinBudget.IsAsynchronousRun);
            Assert.StartsWith("err LocalOnlyProperty: ", Outcome(generic));
            Assert.Equal(Outcome(generic), Outcome(twin));
            Assert.Equal(ticks, genericBudget.TickCount);
            Assert.Equal(ticks, twinBudget.TickCount);
        }

        // The unused grouped step reads no member: a runtime receiver gives 1 publicly, the static path only on its tree.
        await AssertEveryRoute(G2 + "Use(o) = repeat((o.F)(1), 0)\nUse(G2)", "Success 1", "ok 1 n=1");
        const string unused = G2 + "repeat((G2.F)(1), 0)";
        NeverPassingReadTests.AssertRefusedBeforeRunning(KatLangEngine.Run(unused), "F", 5, 8);
        NeverPassingReadTests.AssertRefusedBeforeRunning(await KatLangEngine.RunAsync(unused), "F", 5, 8);
        var unusedTree = HostTree(unused);
        Assert.Equal("ok 1 n=1", Outcome(Evaluator.RunCountedObserved(unusedTree, enableOptimizations: false).Result));
        Assert.Equal("ok 1 n=1", Outcome(Evaluator.RunCountedObserved(unusedTree).Result));
        Assert.Equal("ok 1 n=1", Outcome((await RunTwin(unusedTree)).Result));
        await AssertEveryRoute(MemberStepProgram("R.Step(1)"), "Success S[1, 2]", "ok S[1, 2] n=1");
        await AssertEveryRoute(MemberStepProgram("(R.Step)(1)"), "Success S[1, 1]", "ok S[1, 1] n=1");
    }

    /// <summary>A member step <c>STEP</c> over the runtime receiver <c>y</c>, with zero iterations.</summary>
    private static string MemberStepProgram(string step)
        => $$"""
            Cap(meta r) = r
            Mark(t, v) = if(t >= 0, v, v)
            Box(k) = {
                public Step(z) = z * 10
                k
            }
            F(y) = {
              R = y
              repeat({{step}}, 0), tick()
            }
            F(Mark(tick(), Cap(Box(0))).Algorithm)
            """;

    // A step-matrix program with the receiver's tick() passed through Pause: synchronously, through the public asynchronous
    // entry point and on the forced twin, each running the receiver `runs` times with the same value and tick() count.
    private static async Task AssertReceiverRuns(string plain, string expected, int ticks, int runs)
    {
        var source = plain.Replace("Mark(tick(),", "Mark(Pause(tick()),", StringComparison.Ordinal);
        Assert.NotEqual(plain, source);

        var synchronous = new PauseHost(asynchronous: false);
        Assert.Equal("Success " + expected, Public(KatLangEngine.Run(source, synchronous.Options())));
        Assert.Equal(runs, synchronous.Pauses);

        var host = new PauseHost();
        Assert.Equal("Success " + expected, Public(await KatLangEngine.RunAsync(source, host.Options())));
        Assert.Equal(runs, host.Pauses);

        var twin = new PauseHost();
        var (result, budget) = await RunTwin(Parse(source, twin.Operations), twin.Operations);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal($"ok {expected} n=1", Outcome(result));
        Assert.Equal(ticks, budget.TickCount);
        Assert.Equal(runs, twin.Pauses);
    }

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
    /// control. The other unused sites (2026-12-08) never run it either, nor (2026-12-09) does the unused inline
    /// <c>(R.Algorithm)(1)</c> step, whose setup cancelled the run before the owner decision.
    /// </summary>
    [Theory]
    [InlineData("L1i", "S[1, 1]")]
    [InlineData("L1m", "S[1, 1]")]
    [InlineData("L1p", "S[1, 1]")]
    [InlineData("MapUnused", "S[L[], 2, 1]")]
    [InlineData("ForwardUnused", "S[0, 0, 1]")]
    [InlineData("ExtensionUnused", "S[5, 1]")]
    [InlineData("InlineStep", "S[1, 1]")]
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
    /// when <c>map</c> applies the alias, when <c>Use</c> calls it and in the extension step's first iteration. The
    /// inline steps (2026-12-09) reach it in the DEFERRED projection of their first iteration: written inline, in the
    /// dot form and on the parameter, with one iteration and with a counted step (after the count).
    /// </summary>
    [Theory]
    [InlineData("RS")]
    [InlineData("RSSettled")]
    [InlineData("MapApplied")]
    [InlineData("Forwarded")]
    [InlineData("ExtensionStep")]
    [InlineData("InlineRun")]
    [InlineData("InlineCounted")]
    [InlineData("DotRun")]
    [InlineData("ParameterRun")]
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

    /// <summary>
    /// The elaborated tree of a program the front end refuses only for never-passing reads (Option B): what a host that
    /// builds the program itself hands the evaluator, which keeps its own timing on it.
    /// </summary>
    private static Expr HostTree(string source) => new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(source).Root);

    private static Expr HostTree(string source, HostOperations operations)
    {
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.NotEmpty(parsed.Diagnostics);
        Assert.All(parsed.Diagnostics, static diagnostic => Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message));
        return new Expr.AlgorithmExpr(parsed.Root);
    }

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
        RunResult.ParseFailure failure => "ParseFailure " + string.Join(" | ", failure.Errors.Select(static e => $"{e.Code} @{e.Span}: {e.Message}")),
        _ => run.GetType().Name,
    };
}
