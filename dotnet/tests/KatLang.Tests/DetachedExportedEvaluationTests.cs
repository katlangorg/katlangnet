using System.Globalization;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// EXPOSURE IS STATIC (owner decision 2026-12-12, option B with B1 (ii), replacing EXPORTED-DETACHED): exposure
/// decides who may read a member and how long its value lives, and an exported calculation INHERITS NOTHING FROM
/// ITS READER — no need cell, no value and no binding context (<c>Evaluator.DetachedEvaluation</c>; Lean
/// <c>EvalCtx.enterExportedCalculation</c>). Everything it reads it reaches lexically: a captured parameter read is
/// LEXICAL-ONLY (<c>Evaluator.CapturedParameterActivation</c>) — it goes through its lexical owner's activation or
/// finds no binding, and never falls back to a caller's environment — and a local-only member is read through the
/// one accessibility check. There is no detached evaluation and no reuse judgment of a retained cell.
/// (WHERE a value lives is the inner-property lifetime rule: every actual call of an owner has fresh bindings for
/// its inner properties, exported ones included, and a read from outside every call has the separate run-scoped
/// binding — <c>InnerPropertyLifetimeTests</c>.)
/// <para>The subject is the EVALUATOR law, so the trees are MIS-EXPOSED on purpose and independent
/// of which front-end routes classify correctly: a source program is parsed cleanly, the front end's
/// (correct) local-only verdict on one property is asserted, and that one property is then forced to
/// <c>Exported</c> — the tree a wrong exposure analysis, or a host, would hand the evaluator
/// (<see cref="MisExposed"/>). Every case runs on the optimized synchronous route, the generic
/// synchronous route and the async twin family. A falsely exported property is keyed per owning invocation, so
/// INSIDE its owner's call it computes exactly what the correctly classified program computes, and OUTSIDE every
/// call its captured reads find no activation and are refused.
/// <see cref="ExportedCalculation_InheritsNothingFromItsReader_MutationGuard"/> is the MUTATION GUARD: under
/// <see cref="DetachedEvaluationTestSeam"/> an exported calculation inherits its reader's need cells, values or
/// binding context, and each of the three changes a pinned outcome. The neutrality pins at the end hold correctly
/// classified programs to their exact values.</para>
/// <para>Since the never-passing read (owner decision of 2026-12-09, Option B) the front end refuses some of these
/// sources before they run: a written outside read such as <c>F.P</c> or <c>G.F(1)</c>, or the open target
/// <c>Lib.Inner</c>, can never pass its owner's check. Their trees are elaborated allowing exactly that refusal
/// (<see cref="HostTree"/>): they are what a host, or a wrong exposure analysis, hands the evaluator, and the
/// evaluator's run-time refusal of such a tree is what this class pins. The public surface's refusal of the source
/// is pinned where the class names a correctly classified program
/// (<see cref="RunScopedReader_CorrectlyClassified_IsRefusedAtTheLocalOnlyMember"/>).</para>
/// </summary>
public class DetachedExportedEvaluationTests
{
    public enum Route
    {
        /// <summary>Synchronous, loop and sequence optimizers on (the engine's strategies).</summary>
        Optimized,

        /// <summary>Synchronous, both optimizers off.</summary>
        Generic,

        /// <summary>The async twin family over an async-capable run cache.</summary>
        AsyncTwin,

        /// <summary>
        /// The async twin family over a cache whose every seam access GENUINELY SUSPENDS (yields to the
        /// thread pool before the inner law, <see cref="SuspendingAsyncZeroArgPropertyResultCache"/>), so the
        /// evaluation spine truly suspends and resumes.
        /// </summary>
        Suspending,
    }

    public static TheoryData<Route> Routes() => [Route.Optimized, Route.Generic, Route.AsyncTwin];

    /// <summary>The three routes plus the genuinely suspending one.</summary>
    public static TheoryData<Route> RoutesWithSuspension() => [Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending];

    // ── Mis-exposed programs ───────────────────────────────────────────────────────────────────

    /// <summary><c>P</c> reads the parameter of the call around it.</summary>
    private const string EnclosingRead = """
        F(y) = {
          P = y * 10
          P
        }

        """;

    /// <summary><c>P</c> navigates the local-only member <c>Q</c> of <c>Box</c> through a structural step.</summary>
    private const string StructuralStep = """
        F(y) = {
          Box = { public Q = y * 10 }
          P = Box.Q + 0
          P
        }

        """;

    /// <summary><c>P</c> reaches the same local-only member through an <c>open</c>.</summary>
    private const string OpenedStep = """
        F(y) = {
          open Box
          Box = { public Q = y * 10 }
          P = Q + 0
          P
        }

        """;

    /// <summary>The audit's <c>r2</c> shape: <c>P</c> captures a call that reads <c>y</c> only when invoked later.</summary>
    private const string Closure = """
        Cap(meta r) = r
        Inc(x) = x + 1
        F(y) = {
          P = Cap(Inc(y))
          B = P.Invoke() + 0
          B
        }

        """;

    /// <summary>An explicit zero-supply invocation <c>P()</c> beside a read of the same property.</summary>
    private const string ExplicitCall = """
        F(y) = {
          P = y * 10
          P() + P
        }

        """;

    /// <summary><c>P</c> reads the local-only <c>L</c>, whose entry the row has already established: a HIT.</summary>
    private const string LocalOnlyHit = """
        F(y) = {
          L = y * 10
          P = L + 1
          L + P
        }

        """;

    /// <summary>A loop step whose temp reads the loop state.</summary>
    private const string LoopTemp = """
        Step(s) = {
          T = s + 1
          T
        }

        """;

    /// <summary>A runtime alias whose row depends on the enclosing parameter.</summary>
    private const string RuntimeAlias = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        Sel(k) = if(k > 1, Cap(Dbl(0)), Cap(Inc(0)))
        F(y) = {
          A = Sel(y).Algorithm
          A(5)
        }

        """;

    /// <summary>The audit's <c>d2</c> shape, host-side: a member reached by navigation from outside its owner's call.</summary>
    private const string StaticOwner = """
        G(y) = {
          F(n) = y * n
          0
        }
        H(y) = G.F(1)

        """;

    /// <summary><c>P</c> INVOKES the parameter of the call around it (the review's callee witness).</summary>
    private const string CalleeRead = """
        Inc(n) = n + 1
        F(y) = {
          P = y(5) + 0
          P
        }

        """;

    /// <summary><c>P</c> only TRANSPORTS the parameter: the receiving callee ignores it (the review's transport witness).</summary>
    private const string IgnoredTransport = """
        Ignore(z) = 42
        F(y) = {
          P = Ignore(y) + 0
          P
        }

        """;

    /// <summary>The static-owner shape whose navigated member INVOKES the owner's parameter.</summary>
    private const string StaticOwnerCallee = """
        Inc(n) = n + 1
        G(y) = {
          F(n) = y(n)
          0
        }
        H(y) = G.F(1)

        """;

    /// <summary>The static-owner shape whose navigated member only TRANSPORTS the owner's parameter.</summary>
    private const string StaticOwnerTransport = """
        Ignore(z) = 42
        G(y) = {
          F(n) = Ignore(y) + n
          0
        }
        H(y) = G.F(1)

        """;

    // ── 1. An enclosing-parameter read ─────────────────────────────────────────────────────────

    /// <summary>
    /// Inside its owner's call a falsely exported property reads that call's own input: its exported calculation
    /// reads <c>y</c> through <c>F</c>'s activation, its lexical owner's (formerly <c>UnknownName(y)</c>, refused by
    /// detachment).
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task EnclosingParameterRead_InsideTheOwner_ReadsItsOwnCallsInput(Route route)
        => Assert.Equal("ok raw=10 n=1", await Observe(MisExposed(EnclosingRead + "F(1)\n", "F.P"), route));

    /// <summary>
    /// Every call of the owner has its own binding of the falsely exported property (the inner-property lifetime
    /// rule): never the first call's value twice.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task EnclosingParameterRead_InsideTheOwner_NeverTheFirstCallsValueTwice(Route route)
        => Assert.Equal("ok raw=S[10, 20] n=2", await Observe(MisExposed(EnclosingRead + "F(1), F(2)\n", "F.P"), route));

    // ── 2. A local-only structural step, in both row orders ────────────────────────────────────
    //
    // Inside the owner's call the falsely exported P navigates Box.Q, which the call's activation makes accessible;
    // the read F.P from outside every call is refused at Q by the one accessibility check, whichever row comes first.

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyStructuralStep_IsLocalOnlyProperty_WhenTheOwnersCallComesFirst(Route route)
        => Assert.Equal("err localOnlyProperty", await Observe(MisExposed(StructuralStep + "F(1), F.P\n", "F.P"), route));

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyStructuralStep_IsLocalOnlyProperty_WhenTheOutsideReadComesFirst(Route route)
        => Assert.Equal("err localOnlyProperty", await Observe(MisExposed(StructuralStep + "F.P, F(1)\n", "F.P"), route));

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyOpenedMember_IsLocalOnlyProperty_InBothRowOrders(Route route)
    {
        Assert.Equal("err localOnlyProperty", await Observe(MisExposed(OpenedStep + "F(1), F.P\n", "F.P"), route));
        Assert.Equal("err localOnlyProperty", await Observe(MisExposed(OpenedStep + "F.P, F(1)\n", "F.P"), route));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyStructuralStep_NamesTheRefusedMember(Route route)
    {
        var result = await Run(MisExposed(StructuralStep + "F(1), F.P\n", "F.P"), route);

        var refused = Assert.IsType<EvalError.LocalOnlyProperty>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("Q", refused.PropertyName);
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, refused.Exposure);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyStructuralAndOpenedSteps_InsideTheOwner_ReadTheCallsMember(Route route)
    {
        Assert.Equal("ok raw=S[10, 20] n=2", await Observe(MisExposed(StructuralStep + "F(1), F(2)\n", "F.P"), route));
        Assert.Equal("ok raw=S[10, 20] n=2", await Observe(MisExposed(OpenedStep + "F(1), F(2)\n", "F.P"), route));
    }

    // ── 3. The closure shape, an explicit call, a local-only hit, an alias row ─────────────────

    /// <summary>
    /// <c>P</c>'s own calculation reads nothing (a capture is inert); the later <c>Invoke</c> runs the captured call in
    /// the context it was captured in, whose lexical chain holds the call's activation.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ClosureCreatedInsideTheOwner_KeepsItsCallsInput_WhenItIsInvokedLater(Route route)
        => Assert.Equal("ok raw=S[2, 3] n=2", await Observe(MisExposed(Closure + "F(1), F(2)\n", "F.P"), route));

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExplicitZeroSupplyInvocation_InsideTheOwner_ReadsItsOwnCall(Route route)
        => Assert.Equal("ok raw=S[20, 40] n=2", await Observe(MisExposed(ExplicitCall + "F(1), F(2)\n", "F.P"), route));

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExplicitZeroSupplyInvocation_InsideTheOwner_ReadsItsOwnCall_WithRetainedInvocationPlans(Route route)
    {
        using var plans = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam());

        Assert.Equal("ok raw=S[20, 40] n=2", await Observe(MisExposed(ExplicitCall + "F(1), F(2)\n", "F.P"), route));
    }

    /// <summary>
    /// <c>L + P</c> reads <c>L</c> first, so <c>L</c>'s entry for this call exists when <c>P</c>'s exported calculation
    /// reads it: the local-only read is a HIT of the same call's entry (formerly refused before the cache was consulted).
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyRead_InsideTheOwner_ReusesTheCallsEstablishedEntry(Route route)
        => Assert.Equal("ok raw=S[21, 41] n=2", await Observe(MisExposed(LocalOnlyHit + "F(1), F(2)\n", "F.P"), route));

    /// <summary>The row of an exported runtime alias's binding cell is an exported calculation, keyed per owning call.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExportedRuntimeAliasRow_InsideTheOwner_ReadsItsOwnCall(Route route)
        => Assert.Equal("ok raw=S[6, 10] n=2", await Observe(MisExposed(RuntimeAlias + "F(1), F(2)\n", "F.A"), route));

    // ── 4. Planned and generic loop strategies agree ───────────────────────────────────────────

    /// <summary>
    /// A falsely exported loop temp reads its own step's state through the step's activation: both strategies give
    /// the correctly classified program's value (under EXPORTED-DETACHED both refused <c>s</c>).
    /// </summary>
    [Fact]
    public void PlannedAndGenericLoopStrategies_ReadTheStepsOwnState()
    {
        var program = MisExposed(LoopTemp + "Step(0).repeat(3)\n", "Step.T");

        var planned = Evaluator.RunCountedObserved(program).Result;
        var generic = Evaluator.RunCountedObserved(program, enableOptimizations: false).Result;

        Assert.Equal("ok raw=3 n=1", AsyncEvaluationHarness.NeutralOf(planned));
        Assert.Equal("ok raw=3 n=1", AsyncEvaluationHarness.NeutralOf(generic));
    }

    [Fact]
    public async Task LoopTemp_ReadsTheStepsOwnState_OnTheAsyncTwin()
        => Assert.Equal("ok raw=3 n=1", await Observe(MisExposed(LoopTemp + "Step(0).repeat(3)\n", "Step.T"), Route.AsyncTwin));

    [Fact]
    public void CorrectlyExportedLoopTemp_StaysPlanned()
    {
        var diagnostics = new LoopOptimizationDiagnostics();
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid("""
            Step(s) = {
              T = 5
              s + T
            }
            Step(0).repeat(3)
            """).Root);

        var planned = Evaluator.RunCountedObserved(program, loopDiagnostics: diagnostics).Result;

        Assert.Equal("ok raw=15 n=1", AsyncEvaluationHarness.NeutralOf(planned));
        Assert.False(diagnostics.FallbackReasons.ContainsKey(LoopOptimizer.ExportedTempInputFallbackReason));
        Assert.Equal(1, diagnostics.OptimizedLoopHits);
    }

    // ── 5. Lexical-only reads: a static owner never answers with a caller's binding ────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task StaticOwnerRead_IsUnknownName_NeverTheCallersBindingOfTheSameName(Route route)
    {
        // Formerly 3: G's `y` was read from H's dynamically live `y`. No exported calculation is involved: this
        // refusal is the lexical-only rule alone.
        var result = await Run(MisExposed(StaticOwner + "H(3)\n", "G.F"), route);

        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
    }

    // ── 5b. Every executed operation on an unavailable parameter is refused ────────────────────
    //
    // The VALUE read is not the only operation on a written parameter. A parameter whose lexical
    // owner has no usable activation is refused where it is INVOKED (its CALLABLE projection: the
    // refusal names the parameter, never a missing callable capability) and where it is TRANSPORTED
    // as a supplied argument (while the supply is formed, whether or not the receiver demands it).
    // A falsely exported member read INSIDE its owner's call reaches that call's activation, so its
    // operations give the correctly classified values; read from OUTSIDE every call (`F.P`, which the
    // false flag makes accessible) its owner has no activation, and each operation is refused.

    /// <summary>The correctly classified programs: the supplied callable is invoked, the ignored argument is never demanded.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task CalleeAndTransportWitnesses_CorrectlyClassified_KeepTheirValues(Route route)
    {
        Assert.Equal("ok raw=6 n=1", await Observe(Parsed(CalleeRead + "F(Inc)\n"), route));
        Assert.Equal("ok raw=42 n=1", await Observe(Parsed(IgnoredTransport + "F(7)\n"), route));
        // Available cells transport LAZILY: the transported argument is never demanded, so its
        // failure is never observed.
        Assert.Equal("ok raw=42 n=1", await Observe(Parsed(IgnoredTransport + "F(1 / 0)\n"), route));
    }

    /// <summary>
    /// Inside the owner's call the falsely exported member invokes and transports that call's parameter, and publishes
    /// its entry (under EXPORTED-DETACHED both were <c>UnknownName(y)</c> and published nothing).
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task FalselyExportedMember_InsideTheOwner_InvokesAndTransportsTheCallsParameter(Route route)
    {
        var (callee, calleePublished) = await RunCountingPublications(MisExposed(CalleeRead + "F(Inc)\n", "F.P"), route);
        var (transport, transportPublished) = await RunCountingPublications(MisExposed(IgnoredTransport + "F(7)\n", "F.P"), route);

        Assert.Equal("ok raw=6 n=1", AsyncEvaluationHarness.NeutralOf(callee));
        Assert.Equal("ok raw=42 n=1", AsyncEvaluationHarness.NeutralOf(transport));
        Assert.Equal(1, calleePublished);
        Assert.Equal(1, transportPublished);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task UnavailableParameter_IsUnknownName_WhereItIsInvoked(Route route)
    {
        var (result, published) = await RunCountingPublications(MisExposed(CalleeRead + "F.P\n", "F.P"), route);

        // Never NotAnAlgorithm, with a message claiming the supplied callable was a value.
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
        Assert.Equal(KatLangErrorCode.UnknownName, KatLangError.FromEvalError(result.Error).Code);
        // The refused read publishes nothing.
        Assert.Equal(0, published);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task UnavailableParameter_IsUnknownName_WhereItIsTransported_AlthoughTheCalleeIgnoresIt(Route route)
    {
        var (result, published) = await RunCountingPublications(MisExposed(IgnoredTransport + "F.P\n", "F.P"), route);

        // Not 42: the supply of `Ignore(y)` is formed, and refused, although nothing demands it.
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
        Assert.Equal(0, published);
    }

    /// <summary>The positive controls publish the local-only entry the refused reads never reach.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task CalleeAndTransportWitnesses_CorrectlyClassified_PublishTheirEntry(Route route)
    {
        var (callee, calleePublished) = await RunCountingPublications(Parsed(CalleeRead + "F(Inc)\n"), route);
        var (transport, transportPublished) = await RunCountingPublications(Parsed(IgnoredTransport + "F(7)\n"), route);

        Assert.Equal("ok raw=6 n=1", AsyncEvaluationHarness.NeutralOf(callee));
        Assert.Equal("ok raw=42 n=1", AsyncEvaluationHarness.NeutralOf(transport));
        Assert.Equal(1, calleePublished);
        Assert.Equal(1, transportPublished);
    }

    /// <summary>The refusals keep the WRITTEN occurrence: the span is the parameter's, in the property's row.</summary>
    [Theory]
    [InlineData(CalleeRead + "F.P\n", 3, 7)]
    [InlineData(IgnoredTransport + "F.P\n", 3, 14)]
    public async Task UnavailableParameterRefusal_IsPositionedAtTheWrittenParameter(string source, int line, int column)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            var result = await Run(MisExposed(source, "F.P"), route);

            var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
            var span = Assert.NotNull(unknown.Span);
            Assert.Equal(line, span.Start.Line);
            Assert.Equal(column, span.Start.Column);
        }
    }

    /// <summary>The same two operations with retained invocation plans: the plan's callee cell and its supply behave identically.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ParameterOperations_WithRetainedInvocationPlans_ReadTheCallInside_AndAreRefusedOutside(Route route)
    {
        using var plans = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam());

        Assert.Equal("ok raw=6 n=1", await Observe(MisExposed(CalleeRead + "F(Inc)\n", "F.P"), route));
        Assert.Equal("ok raw=42 n=1", await Observe(MisExposed(IgnoredTransport + "F(7)\n", "F.P"), route));
        Assert.Equal("err unknownName", await Observe(MisExposed(CalleeRead + "F.P\n", "F.P"), route));
        Assert.Equal("err unknownName", await Observe(MisExposed(IgnoredTransport + "F.P\n", "F.P"), route));
        Assert.Equal("ok raw=6 n=1", await Observe(Parsed(CalleeRead + "F(Inc)\n"), route));
        Assert.Equal("ok raw=42 n=1", await Observe(Parsed(IgnoredTransport + "F(7)\n"), route));
    }

    /// <summary>
    /// A STATIC owner (no exported calculation involved): the navigated member's parameter operations
    /// are refused by the lexical-only rule alone, and never answered by the caller's same-named binding.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task StaticOwnerParameter_IsUnknownName_WhereItIsInvokedOrTransported(Route route)
    {
        // Formerly 2 (H's `y`, the callable Inc) and 43 (H's `y` transported to Ignore).
        var invoked = await Run(MisExposed(StaticOwnerCallee + "H(Inc)\n", "G.F"), route);
        var transported = await Run(MisExposed(StaticOwnerTransport + "H(7)\n", "G.F"), route);

        foreach (var result in new[] { invoked, transported })
        {
            var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
            Assert.Equal("y", unknown.Name);
        }
    }

    /// <summary>
    /// The remaining operations on a written parameter occurrence, each through its own route of the
    /// evaluator: the dot-only <c>string</c> intrinsic's receiver, a spread of a collector, a
    /// transparent reference whose row is the parameter, a builtin's argument and callback slot, and
    /// an extension call's injected receiver. Each row: the declarations, the row of a call of the owner,
    /// the falsely exported property, the correctly classified value, and the unavailable parameter the
    /// refusal of the outside read names.
    /// </summary>
    public static TheoryData<string, string, string, string, string> OtherParameterOperations() => new()
    {
        { "F(y) = {\n  P = y.string\n  P\n}\n", "F(7)\n", "F.P", "ok raw='7' n=1", "y" },
        { "G(a, b) = a + b\nF(*ys) = {\n  P = G(ys*)\n  P\n}\n", "F(1, 2)\n", "F.P", "ok raw=3 n=1", "ys" },
        { "F(y) = {\n  P = if(true, 1, y) + 0\n  P\n}\n", "F(7)\n", "F.P", "ok raw=1 n=1", "y" },
        { "Inc(n) = n + 1\nF(y) = {\n  P = [1, 2].map(y)\n  P\n}\n", "F(Inc)\n", "F.P", "ok raw=L[2, 3] n=1", "y" },
        { "Inc(n) = n + 1\nF(y) = {\n  P = y.Inc + 0\n  P\n}\n", "F(7)\n", "F.P", "ok raw=8 n=1", "y" },
        { "F(y) = {\n  P = y[0] + 0\n  P\n}\n", "F([4, 5])\n", "F.P", "ok raw=4 n=1", "y" },
    };

    [Theory]
    [InlineData("[5][99, y]", "err index")]
    [InlineData("[5][y, (1 / 0)*]", "err div0")]
    [InlineData("repeat(y(1), 0)", "ok raw=1 n=1")]
    [InlineData("repeat(y(1), 1 / 0)", "err div0")]
    public async Task SupplyFormsBeforeSelectorDemandOrRepeatCount(string expression, string declaredOutcome)
    {
        var declarations = $"F(y) = {{\n  P = {expression} + 0\n  P\n}}\n";
        var source = declarations + "F(0)\n";
        var declared = Parsed(source);
        var inside = MisExposed(source, "F.P");
        var outside = MisExposed(declarations + "F.P\n", "F.P");

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            Assert.Equal(declaredOutcome, await Observe(declared, route));
            Assert.Equal(declaredOutcome, await Observe(inside, route));
            var result = await Run(outside, route);
            Assert.True(result.IsError);
            var error = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
            Assert.Equal("y", error.Name);
            Assert.Equal(source.Split('\n')[1].IndexOf('y') + 1, error.Span?.Start.Column);
        }
    }

    [Theory]
    [InlineData("[5][(1 / 0)*, y]")]
    [InlineData("repeat(y((1 / 0)*), 0)")]
    public async Task EarlierSpreadFailurePrecedesUnavailableParameterTransport(string expression)
    {
        var source = $"F(y) = {{\n  P = {expression} + 0\n  P\n}}\nF.P\n";
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            var result = await Run(MisExposed(source, "F.P"), route);
            Assert.IsType<EvalError.DivByZero>(EvaluatorTestSupport.Innermost(result.Error));
        }
    }

    [Theory]
    [MemberData(nameof(OtherParameterOperations))]
    public async Task EveryOtherParameterOperation_ReadsTheCallInside_AndIsRefusedOutside(
        string declarations, string row, string misExposed, string declaredValue, string parameter)
    {
        var source = declarations + row;
        var outside = declarations + misExposed + "\n";
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            Assert.True(declaredValue == await Observe(Parsed(source), route),
                $"{route}: expected {declaredValue}, was {await Observe(Parsed(source), route)}\n{source}");
            Assert.True(declaredValue == await Observe(MisExposed(source, misExposed), route),
                $"{route}: the mis-exposed tree gave {await Observe(MisExposed(source, misExposed), route)}\n{source}");

            var result = await Run(MisExposed(outside, misExposed), route);
            Assert.True(result.IsError, $"{route}: the outside read gave {AsyncEvaluationHarness.NeutralOf(result)}\n{outside}");
            var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
            Assert.Equal(parameter, unknown.Name);
        }
    }

    /// <summary>
    /// A TRANSPARENT REFERENCE whose row is the parameter (<c>A = y</c>) owns no entry and no cell of
    /// its own: its binding cell IS the parameter's cell, found from the reading context. Falsely
    /// exported, it therefore shares nothing across calls — a read inside a call is that call's own
    /// parameter — while a read from outside the owner, which the false flag makes accessible, is the
    /// refusal of the unavailable row.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task FalselyExportedParameterRowAlias_ReadsItsOwnCallInside_AndIsRefusedOutside(Route route)
    {
        const string source = "F(y) = {\n  A = y\n  A + 0\n}\n";

        Assert.Equal("ok raw=S[7, 9] n=2", await Observe(Parsed(source + "F(7), F(9)\n"), route));
        Assert.Equal("ok raw=S[7, 9] n=2", await Observe(MisExposed(source + "F(7), F(9)\n", "F.A"), route));

        var outside = await Run(MisExposed(source + "F(7), F.A\n", "F.A"), route);
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(outside.Error));
        Assert.Equal("y", unknown.Name);
    }

    /// <summary>
    /// AN AVAILABLE VALUE-ONLY CELL keeps the ordinary callable-capability error: the refusal of an
    /// unavailable parameter replaces nothing but the unavailable case.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task AvailableValueOnlyParameter_Invoked_IsStillNotAnAlgorithm(Route route)
    {
        var result = await Run(Parsed(CalleeRead + "F(7)\n"), route);

        Assert.IsType<EvalError.NotAnAlgorithm>(EvaluatorTestSupport.Innermost(result.Error));
    }

    /// <summary>
    /// AN ABSENT LEXICAL OWNER keeps the context lookup on every channel: a host-built free parameter,
    /// which no level of the reading chain binds, read by a LOCAL-ONLY member is invoked and transported
    /// through the reader's own tiers exactly as its VALUE is read. (An EXPORTED member's calculation has no
    /// tiers of its reader to look in: <see cref="ExportedHostProperty_ReadingANameNoLevelBinds_IsRefused_InBothRowOrders"/>.)
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task FreeParameter_WithNoLexicalOwner_StillUsesTheReadersTiers_OnEveryChannel(Route route)
    {
        var local = PropertyExposure.LocalOnlyCapturedAncestorParameters;
        var value = FreeParameterTree(local, new Expr.Param("x"), new Expr.Num(7));
        var invoked = FreeParameterTree(local, new Expr.Call(new Expr.Param("x"), new OutputBundle([new Expr.Num(5)])), new Expr.Resolve("Inc"));
        var transported = FreeParameterTree(local, new Expr.Call(new Expr.Resolve("Ignore"), new OutputBundle([new Expr.Param("x")])), new Expr.Num(7));

        Assert.Equal("ok raw=7 n=1", await Observe(value, route));
        Assert.Equal("ok raw=6 n=1", await Observe(invoked, route));
        Assert.Equal("ok raw=42 n=1", await Observe(transported, route));
    }

    // ── 5e. Returned callables read by exported calculations ────────────────────────────────────

    /// <summary>
    /// THE ROOT WITNESS (<c>artifacts/validation/r1-repair/baseline-closure-cases.txt</c>): <c>Build</c> returns
    /// a callable whose body captures <c>Build</c>'s own <c>z</c>, and the front end classifies both <c>B</c> and
    /// <c>Observe</c> exported, correctly — neither reads an input of any call around it. Under EXPORTED-DETACHED
    /// (November 2026) an exported evaluation first detached EVERY activation recorded before it started, which
    /// refused <c>z</c> (<c>UnknownName(z)</c>) with the rows <c>B(2), Observe</c>, and later only the activations of
    /// the levels enclosing its binding. An exported calculation now inherits nothing from its reader, and the
    /// callable reads <c>z</c> through its own activation of <c>Build</c> in either row order.
    /// </summary>
    private const string ReturnedCallableRoot = """
        Cap(meta r) = r
        Build(z) = {
          G(x) = x + z
          Cap(G(0))
        }
        B = Build(5).Algorithm
        Observe = B(1) + 0

        """;

    /// <summary>The inner witness: the same shape inside a call of <c>F</c>, whose activation does enclose <c>B</c> and <c>Observe</c>.</summary>
    private const string ReturnedCallableInner = """
        Cap(meta r) = r
        F(y) = {
          Build(z) = {
            G(x) = x + z
            Cap(G(0))
          }
          B = Build(5).Algorithm
          Observe = B(1) + 0
          ROWS
        }

        """;

    /// <summary>The inner witness's callable ALSO reads <c>F</c>'s <c>y</c>: the input of the call around <c>B</c> and <c>Observe</c>.</summary>
    private const string ReturnedCallableReadingY = """
        Cap(meta r) = r
        F(y) = {
          Build(z) = {
            G(x) = x + z + y
            Cap(G(0))
          }
          B = Build(5).Algorithm
          Observe = B(1) + 0
          ROWS
        }
        F(1)

        """;

    /// <summary>
    /// A local-only alias in the returned callable's own level: its binding cell reads <c>Mk</c>'s <c>y</c> through
    /// <c>Mk</c>'s activation, whichever calculation demands the callable.
    /// </summary>
    private const string ReturnedCallableLevelAlias = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        Mk(y) = {
          C = Sel(y).Algorithm
          G(x) = C(x) + 0
          Cap(G(0))
        }
        B = Mk(1).Algorithm
        Observe = B(5) + 0

        """;

    /// <summary>A binding cell's ROW invokes another cell's returned callable, which reads <c>Build</c>'s <c>z</c>.</summary>
    private const string ReturnedCallableInACellRow = """
        Cap(meta r) = r
        Build(z) = {
          G(x) = x + z
          Cap(G(0))
        }
        B2 = Build(5).Algorithm
        Re(w) = {
          u = B2(w)
          H(x) = x + w
          if(u > 0, Cap(H(0)), Cap(H(1)))
        }
        B = Re(1).Algorithm
        Observe = B(1) + 0

        """;

    private const string ReturnedCallableDeferred = """
            Cap(meta r) = r
            Mk(y) = {
              Z(*xs) = [1, 2].map{ n + y }
              C = Cap(Z()).Algorithm
              G(i) = C[i] + 0
              Cap(G(0))
            }
            B = Mk(1).Algorithm
            Observe = B(1) + 0

            """;

    private static string Inner(string rows, string calls = "F(1)")
        => ReturnedCallableInner.Replace("ROWS", rows, StringComparison.Ordinal) + calls + "\n";

    /// <summary>
    /// Correctly classified returned-callable programs: the source, the declarations the front end must itself
    /// classify exported, and the value every route gives.
    /// </summary>
    public static TheoryData<string, string, string[], string> ReturnedCallableCases() => new()
    {
        { "deferred position in the returned closure, row first", ReturnedCallableDeferred + "B(0), Observe\n", ["B", "Observe"], "ok raw=S[2, 3] n=2" },
        { "deferred position in the returned closure, reader first", ReturnedCallableDeferred + "Observe, B(0)\n", ["B", "Observe"], "ok raw=S[3, 2] n=2" },
        { "root, the row first", ReturnedCallableRoot + "B(2), Observe\n", ["B", "Observe"], "ok raw=S[7, 6] n=2" },
        { "root, the sibling first", ReturnedCallableRoot + "Observe, B(2)\n", ["B", "Observe"], "ok raw=S[6, 7] n=2" },
        { "inner, the row first", Inner("B(2), Observe, y"), ["F.B", "F.Observe"], "ok raw=S[7, 6, 1] n=1" },
        { "inner, the sibling first", Inner("Observe, B(2), y"), ["F.B", "F.Observe"], "ok raw=S[6, 7, 1] n=1" },
        { "inner, fresh calls", Inner("B(2), Observe, y", "F(1), F(2)"), ["F.B", "F.Observe"], "ok raw=S[S[7, 6, 1], S[7, 6, 2]] n=2" },
        { "inner, fresh calls, the sibling first", Inner("Observe, B(2), y", "F(1), F(2)"), ["F.B", "F.Observe"], "ok raw=S[S[6, 7, 1], S[6, 7, 2]] n=2" },
        {
            "reuse: two exported readers, one read twice",
            ReturnedCallableRoot.Replace("Observe = B(1) + 0", "P = B(1) + 0\nQ = B(10) + 0", StringComparison.Ordinal) + "B(2), P, Q, P\n",
            ["B", "P", "Q"], "ok raw=S[7, 6, 15, 6] n=4"
        },
        {
            "the callable of a call-reference value",
            ReturnedCallableRoot.Replace("B = Build(5).Algorithm\nObserve = B(1) + 0", "C = Build(5)\nObserve = C.Algorithm(1) + 0", StringComparison.Ordinal) + "C.Algorithm(2), Observe\n",
            ["C", "Observe"], "ok raw=S[7, 6] n=2"
        },
        {
            "a local-only member of the callable's level",
            ReturnedCallableRoot.Replace("  G(x) = x + z", "  L = z + 1\n  G(x) = x + L", StringComparison.Ordinal) + "B(2), Observe\n",
            ["B", "Observe"], "ok raw=S[8, 7] n=2"
        },
        { "a local-only alias of the callable's level, the row first", ReturnedCallableLevelAlias + "B(5), Observe\n", ["B", "Observe"], "ok raw=S[6, 6] n=2" },
        { "a local-only alias of the callable's level, the sibling first", ReturnedCallableLevelAlias + "Observe, B(5)\n", ["B", "Observe"], "ok raw=S[6, 6] n=2" },
        { "a cell row invoking another cell's callable", ReturnedCallableInACellRow + "B2(1), B(2), Observe\n", ["B2", "B", "Observe"], "ok raw=S[6, 3, 2] n=3" },
        { "a cell row invoking another cell's callable, the sibling first", ReturnedCallableInACellRow + "Observe, B2(1), B(2)\n", ["B2", "B", "Observe"], "ok raw=S[2, 6, 3] n=3" },
        {
            "a reader whose own call is entered after the level's read",
            ReturnedCallableLevelAlias.Replace("Observe = B(5) + 0\n", "K(v) = {\n  Observe = B(5) + 0\n  Observe, v\n}\n", StringComparison.Ordinal) + "B(5), K(3)\n",
            ["B", "K.Observe"], "ok raw=S[6, S[6, 3]] n=2"
        },
    };

    /// <summary>
    /// A CORRECTLY CLASSIFIED RETURNED CALLABLE KEEPS ITS VALUE WHEN AN EXPORTED CALCULATION READS IT, in both row
    /// orders, at the root and inside a call, for fresh calls and for an exported reader that reads the callable
    /// again, on every route including the genuinely suspending one. The front end itself classifies the readers
    /// exported (<see cref="ExportedAlready"/>).
    /// </summary>
    [Theory]
    [MemberData(nameof(ReturnedCallableCases))]
    public async Task ReturnedCallable_KeepsItsValue_InEveryRowOrder_OnEveryRoute(string name, string source, string[] exported, string expected)
    {
        var program = ExportedAlready(source, exported);

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
        {
            var (result, _) = await RunWithBudget(program, route);
            Assert.True(expected == AsyncEvaluationHarness.NeutralOf(result), $"{name} on {route}: {AsyncEvaluationHarness.NeutralOf(result)}");
        }
    }

    /// <summary>
    /// PER-CALL ISOLATION: every call of <c>F</c> has its own <c>B</c>, its own activation of <c>Build</c> and its
    /// own exported <c>T</c> of that activation, which the row and the exported <c>Observe</c> share within the
    /// call: one tick per call, in either row order.
    /// </summary>
    [Theory]
    [InlineData("B(2), Observe, y", "ok raw=S[S[8, 7, 1], S[9, 8, 2]] n=2")]
    [InlineData("Observe, B(2), y", "ok raw=S[S[7, 8, 1], S[8, 9, 2]] n=2")]
    public async Task ReturnedCallable_EveryCallHasItsOwnActivation_SharedWithinTheCall(string rows, string expected)
    {
        var source = Inner(rows, "F(1), F(2)").Replace("    G(x) = x + z", "    T = tick()\n    G(x) = x + z + T", StringComparison.Ordinal);
        var program = ExportedAlready(source, "F.B", "F.Observe", "F.Build.T");

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
        {
            var (result, budget) = await RunWithBudget(program, route);
            Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(result));
            Assert.Equal(2, budget.TickCount);
        }
    }

    /// <summary>
    /// The callable also reads <c>F</c>'s <c>y</c>, so the front end classifies <c>B</c> and <c>Observe</c> local-only.
    /// Forced exported they are read inside <c>F(1)</c>, and the callable reads <c>y</c> through that call's
    /// activation: the correctly classified values in both row orders, with <c>Observe</c> alone forced, too. (Under
    /// EXPORTED-DETACHED the detached evaluation detached <c>F</c>'s activation: <c>UnknownName(y)</c>.)
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task ReturnedCallable_ReadingTheEnclosingCallsInput_ReadsItThroughTheCall(Route route)
    {
        foreach (var (rows, expected) in new[] { ("B(2), Observe", "ok raw=S[8, 7] n=1"), ("Observe, B(2)", "ok raw=S[7, 8] n=1") })
        {
            var source = ReturnedCallableReadingY.Replace("ROWS", rows, StringComparison.Ordinal);
            Assert.Equal(expected, await Observe(Parsed(source), route));
            Assert.Equal(expected, await Observe(MisExposed(source, "F.B", "F.Observe"), route));
            Assert.Equal(expected, await Observe(MisExposed(source, "F.Observe"), route));
        }
    }

    /// <summary>
    /// A falsely exported member DECLARED INSIDE the returned callable's level, read through the callable, reads
    /// <c>z</c> through the callable's activation of <c>Build</c>: the correctly classified values in both row
    /// orders. (Under EXPORTED-DETACHED its own detached evaluation detached that activation: <c>UnknownName(z)</c>.)
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task ReturnedCallable_AMisExposedMemberOfItsLevel_ReadsTheCallablesActivation(Route route)
    {
        var level = ReturnedCallableRoot.Replace("  G(x) = x + z", "  Q = z + 1\n  G(x) = x + Q", StringComparison.Ordinal);
        foreach (var (rows, expected) in new[] { ("B(2), Observe\n", "ok raw=S[8, 7] n=2"), ("Observe, B(2)\n", "ok raw=S[7, 8] n=2") })
        {
            Assert.Equal(expected, await Observe(Parsed(level + rows), route));
            Assert.Equal(expected, await Observe(MisExposed(level + rows, "Build.Q"), route));
        }
    }

    /// <summary>
    /// CLEANUP: each call's exported reader of a returned callable keeps no completed call reachable — the live alias
    /// partitions after a full collection do not grow with the number of calls.
    /// </summary>
    [Fact]
    public void ReturnedCallable_ReadByEveryCall_KeepsNoCompletedCallReachable()
    {
        const int MaxLivePartitions = 4;
        foreach (var calls in new[] { 32, 512 })
        {
            var program = ReturnedCallableInner.Replace("ROWS", "B(2) + Observe - y", StringComparison.Ordinal)
                + "Step(n) = F(n) + n\nrepeat(Step(0), " + calls.ToString(CultureInfo.InvariantCulture) + ")\n";
            var (live, value) = LiveAliasPartitionsAfterRun(program);

            Assert.Equal("13", value);
            Assert.InRange(live, 0, MaxLivePartitions);
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static (int Live, string Value) LiveAliasPartitionsAfterRun(string source)
    {
        var budget = RunForItsBudget(Parsed(source), out var value);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        var live = budget.AliasBindingCells.LivePartitionCount();
        GC.KeepAlive(budget);
        return (live, value);
    }

    // The run in its own frame, so that nothing of it but the budget is reachable from the caller's.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvaluationBudget RunForItsBudget(Expr program, out string value)
    {
        var (result, budget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        value = AsyncEvaluationHarness.NeutralOf(result).Replace("ok raw=", "", StringComparison.Ordinal).Replace(" n=1", "", StringComparison.Ordinal);
        return budget;
    }

    /// <summary>
    /// MEMBER ACCESSIBILITY, which the decision keeps: a local-only member is accessible where the activation of every
    /// owner it requires is on the reading chain, and refused where one is absent.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void LocalOnlyMemberAccess_NeedsEveryRequiredOwnersActivation(bool useDepths)
    {
        var root = Evaluator.EvalCtx.Empty;
        var outer = new ScopeCtx(null, [], [], ["x"]) { Activation = ParameterActivation.Capture(["x"], root, []) };
        var inner = new ScopeCtx(outer, [], [], ["y"]) { Activation = ParameterActivation.Capture(["y"], root, []) };
        var container = new Algorithm.User(null, [], [], [], OutputBundle.Empty);
        var member = new Property("G", container, Exposure: PropertyExposure.LocalOnlyCapturedAncestorParameters)
        {
            RequiredAncestorParameters = ["x", "y"],
            CaptureRequirements = useDepths ? [new("x", 1), new("y", 0)] : null,
        };

        Assert.True(Evaluator.IsAccessibleFrom(member, container, root.Push(container, inner), out var admitted));
        Assert.Equal(0, admitted);
        // An owner that is absent from the site's chain refuses the access: the inner call's, then the outer call's.
        Assert.False(Evaluator.IsAccessibleFrom(member, container, root.Push(container, outer), out var absent));
        Assert.Equal(0, absent);
        var innerAlone = new ScopeCtx(null, [], [], ["y"]) { Activation = inner.Activation };
        Assert.False(Evaluator.IsAccessibleFrom(member, container, root.Push(container, innerAlone), out var outerAbsent));
        Assert.Equal(0, outerAbsent);
    }

    // ── 6. Inside and outside the owner; the new pins; the mutation guard ─────────────────────

    /// <summary>
    /// The retained-alias shape read through a RUN-SCOPED reader: <c>B</c>, declared outside <c>F</c>,
    /// reads <c>F.P</c>, the outside binding of the falsely exported sibling.
    /// </summary>
    private const string RunScopedReader = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          A = Sel(y).Algorithm
          P = A(5) + 0
          A(5), B
        }
        B = F.P + 0

        """;

    /// <summary>The mis-exposed programs read INSIDE their owner's call, with the correctly classified program's value.</summary>
    public static TheoryData<string, string, string> InsideTheOwner() => new()
    {
        { EnclosingRead + "F(1)\n", "F.P", "ok raw=10 n=1" },
        { EnclosingRead + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2" },
        { StructuralStep + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2" },
        { OpenedStep + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2" },
        { Closure + "F(1), F(2)\n", "F.P", "ok raw=S[2, 3] n=2" },
        { ExplicitCall + "F(1), F(2)\n", "F.P", "ok raw=S[20, 40] n=2" },
        { LocalOnlyHit + "F(1), F(2)\n", "F.P", "ok raw=S[21, 41] n=2" },
        { LoopTemp + "Step(0).repeat(3)\n", "Step.T", "ok raw=3 n=1" },
        { RuntimeAlias + "F(1), F(2)\n", "F.A", "ok raw=S[6, 10] n=2" },
    };

    /// <summary>
    /// INSIDE ITS OWNER'S CALL a falsely exported member computes exactly what the correctly classified program
    /// computes: its calculation inherits nothing from its reader, reaches the call's inputs through the lexical
    /// owner's activation, and is keyed per owning invocation (the inner-property lifetime rule). Under
    /// EXPORTED-DETACHED each of these was refused (<c>UnknownName</c> or <c>LocalOnlyProperty</c>).
    /// </summary>
    [Theory]
    [MemberData(nameof(InsideTheOwner))]
    public async Task MisExposedTree_InsideTheOwner_ComputesTheCorrectlyClassifiedValue(string source, string misExposed, string expected)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
            Assert.Equal(expected, await Observe(MisExposed(source, misExposed), route));
    }

    /// <summary>
    /// THE RUN-SCOPED READER, <c>F.P</c> forced exported: <c>B</c>'s calculation reads <c>F.P</c>, whose calculation
    /// starts in no call of <c>F</c>, so <c>A</c>'s row finds no activation of <c>y</c>: <c>UnknownName(y)</c> in both
    /// row orders. Without detachment the second call was served the first call's run-scoped value,
    /// <c>((6, 6), (10, 6))</c> and <c>((10, 10), (6, 10))</c>.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task RunScopedReader_ForcedExported_IsUnknownName_InBothRowOrders(Route route)
    {
        foreach (var rows in new[] { "F(1), F(2)\n", "F(2), F(1)\n" })
        {
            var result = await Run(MisExposed(RunScopedReader + rows, "F.P"), route);
            Assert.True(result.IsError, $"{rows} on {route}: {AsyncEvaluationHarness.NeutralOf(result)}");
            Assert.Equal("y", Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error)).Name);
        }
    }

    /// <summary>
    /// The run-scoped reader's program, correctly classified: the read from outside the owner can never pass
    /// (<c>B</c> is declared at the root, where no call of <c>F</c> is active), so the public surface refuses the
    /// program before it runs, at <c>F.P</c> (Option B, 2026-12-09); its tree, handed to the evaluator as a host
    /// would, is still refused at run time at the local-only member.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task RunScopedReader_CorrectlyClassified_IsRefusedAtTheLocalOnlyMember(Route route)
    {
        NeverPassingReadTests.AssertRefusedBeforeRunning(KatLangEngine.Run(RunScopedReader + "F(1), F(2)\n"), "P", 10, 5);
        Assert.Equal("err localOnlyProperty", await Observe(HostParsed(RunScopedReader + "F(1), F(2)\n"), route));
    }

    /// <summary>
    /// A READ FROM OUTSIDE THE OWNER'S CALL of a falsely exported member is refused: the outside binding is separate
    /// from every call's (the inner-property lifetime rule), and its calculation finds no activation of the owner — a
    /// captured parameter is <c>UnknownName</c>, a local-only member of the owner <c>LocalOnlyProperty</c>.
    /// </summary>
    [Theory]
    [InlineData(EnclosingRead + "F(1), F.P\n", "F.P", "err unknownName")]
    [InlineData(StructuralStep + "F(1), F.P\n", "F.P", "err localOnlyProperty")]
    [InlineData(OpenedStep + "F(1), F.P\n", "F.P", "err localOnlyProperty")]
    [InlineData(RuntimeAlias + "F(1), F.A(5)\n", "F.A", "err unknownName")]
    public async Task OutsideRead_OfAFalselyExportedMember_IsRefused(string source, string misExposed, string refusal)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
            Assert.Equal(refusal, await Observe(MisExposed(source, misExposed), route));
    }

    /// <summary>The intended values of the same programs, correctly classified.</summary>
    [Theory]
    [InlineData(EnclosingRead + "F(1), F(2)\n", "ok raw=S[10, 20] n=2")]
    [InlineData(StructuralStep + "F(1), F(2)\n", "ok raw=S[10, 20] n=2")]
    [InlineData(OpenedStep + "F(1), F(2)\n", "ok raw=S[10, 20] n=2")]
    [InlineData(Closure + "F(1), F(2)\n", "ok raw=S[2, 3] n=2")]
    [InlineData(ExplicitCall + "F(1), F(2)\n", "ok raw=S[20, 40] n=2")]
    [InlineData(LocalOnlyHit + "F(1), F(2)\n", "ok raw=S[21, 41] n=2")]
    [InlineData(LoopTemp + "Step(0).repeat(3)\n", "ok raw=3 n=1")]
    [InlineData(RuntimeAlias + "F(1), F(2)\n", "ok raw=S[6, 10] n=2")]
    public async Task CorrectlyClassified_TheSameProgramsKeepTheirIntendedValues(string source, string expected)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
            Assert.Equal(expected, await Observe(program, route));
    }

    /// <summary>
    /// D2, <c>NestedLocalProperty</c> of the owner-establishment witnesses
    /// (<c>docs/design/experiments/owner-establishment/Witnesses.cs</c>): <c>P</c> invokes, through the root's
    /// <c>X</c>, the callable <c>F(1)</c> returned, whose local-only <c>Q</c> reads <c>F</c>'s <c>y</c>. Ordinary
    /// source, one value in both row orders: <c>(2, 2)</c>. (Under Option K the order <c>B(1), X.Algorithm(0)</c> was
    /// <c>UnknownName(y)</c>.)
    /// </summary>
    private const string NestedLocalProperty = """
        Cap(meta r) = r
        F(y) = {
          P = X.Algorithm(0)
          Sel(k) = {
            Q = y + 1
            Get(j) = Q + j
            if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          }
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        X = B(0)

        """;

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task NestedLocalPropertyOfAReturnedCallable_GivesOneValue_InBothRowOrders(Route route)
    {
        foreach (var rows in new[] { "X.Algorithm(0), B(1)\n", "B(1), X.Algorithm(0)\n" })
            Assert.Equal("ok raw=S[2, 2] n=2", await Observe(Parsed(NestedLocalProperty + rows), route));
    }

    /// <summary>
    /// Option K's case (<c>conformance/features/call-reference-demand.json</c>): <c>P</c> is exported, and <c>B(1)</c>
    /// demands it inside <c>F(1)</c>, where its call <c>B(0)</c> returns into that same invocation and reads <c>y</c>
    /// through it. The case and its two probes — <c>P</c> read from outside every call, and demanded inside the other
    /// invocation <c>F(2)</c> — give the same value, <c>1</c>. (Under Option K the case was <c>UnknownName(y)</c>.)
    /// </summary>
    private const string OptionKCase = """
        Cap(meta r) = r

        F(y) = {
          G(k) = if(k == 0, y, P)
          P = B(0) + 0
          Cap(G(0))
        }

        B = F(1).Algorithm

        """;

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task OptionKCase_AndItsTwoProbes_GiveTheSameValue(Route route)
    {
        foreach (var rows in new[] { "B(1)\n", "F.P\n", "C = F(2).Algorithm\nC(1)\n" })
            Assert.Equal("ok raw=1 n=1", await Observe(Parsed(OptionKCase + rows), route));
    }

    /// <summary>The public engine gives D2's and Option K's sources the same values.</summary>
    [Theory]
    [InlineData(NestedLocalProperty + "X.Algorithm(0), B(1)\n", "ok raw=S[2, 2]")]
    [InlineData(NestedLocalProperty + "B(1), X.Algorithm(0)\n", "ok raw=S[2, 2]")]
    [InlineData(OptionKCase + "B(1)\n", "ok raw=1")]
    [InlineData(OptionKCase + "F.P\n", "ok raw=1")]
    [InlineData(OptionKCase + "C = F(2).Algorithm\nC(1)\n", "ok raw=1")]
    public void TheNewPins_HoldOnThePublicEngine(string source, string expected)
        => Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(KatLangEngineValue(source)));

    /// <summary>
    /// An EXPORTED host property that reads a name no level binds (<c>P = x</c> read by <c>G(x)</c>) is
    /// <c>UnknownName(x)</c> whoever reads it, in both row orders: its calculation has no tiers of its reader to look
    /// in. Without detachment it gave the first reader's <c>(7, 7)</c> or <c>(9, 9)</c>. The same property flagged
    /// LOCAL-ONLY is outside the host contract (a local-only property requires a name no enclosing level declares):
    /// it reads the reader's tiers under the run's one key, the first reader's value by order.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task ExportedHostProperty_ReadingANameNoLevelBinds_IsRefused_InBothRowOrders(Route route)
    {
        foreach (var arguments in new[] { new[] { 7, 9 }, new[] { 9, 7 } })
        {
            var rows = arguments.Select(argument => (Expr)new Expr.Num(argument)).ToArray();
            var result = await Run(FreeParameterTree(PropertyExposure.Exported, new Expr.Param("x"), rows), route);
            Assert.True(result.IsError, $"{route}: {AsyncEvaluationHarness.NeutralOf(result)}");
            Assert.Equal("x", Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error)).Name);

            var local = await Observe(FreeParameterTree(PropertyExposure.LocalOnlyCapturedAncestorParameters, new Expr.Param("x"), rows), route);
            Assert.Equal($"ok raw=S[{arguments[0]}, {arguments[0]}] n=2", local);
        }
    }

    /// <summary>
    /// One HOST-BUILT tree with a false <c>Exported</c> flag, <c>F(y) = { P = y * 10 ⏎ P }</c> with <c>P</c> flagged
    /// exported, built without the front end: inside the owner's calls its value, <c>(10, 20)</c>; read from outside
    /// every call, <c>UnknownName(y)</c>.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task HostTreeWithAFalseExportedFlag_HasItsValueInside_AndIsRefusedOutside(Route route)
    {
        Assert.Equal("ok raw=S[10, 20] n=2", await Observe(FalseFlagTree(CallF(1), CallF(2)), route));

        var outside = await Run(FalseFlagTree(new Expr.DotCall(new Expr.Resolve("F"), "P")), route);
        Assert.True(outside.IsError, $"{route}: {AsyncEvaluationHarness.NeutralOf(outside)}");
        Assert.Equal("y", Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(outside.Error)).Name);
    }

    /// <summary>The host-built <c>F(y) = { P = y * 10 ⏎ P }</c> with <c>P</c> flagged exported, under the given root rows.</summary>
    private static Expr FalseFlagTree(params Expr[] rows)
    {
        var p = new Property("P", new Algorithm.User(null, [], [], [],
            new OutputBundle([new Expr.Binary(BinaryOp.Mul, new Expr.Param("y"), new Expr.Num(10))])), IsPublic: false, PropertyExposure.Exported);
        var f = new Property("F", new Algorithm.User(null, [new CaptureParameterPattern("y")], [], [p],
            new OutputBundle([new Expr.Resolve("P")])), IsPublic: true);
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [f], new OutputBundle(rows)));
    }

    private static Expr CallF(int argument) => new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(argument)]));

    // ── 7. The new pins in Lean (lean/CoreTests/ExportedCalculations.lean) ────────────────────

    private const string LeanPath = "lean/CoreTests/ExportedCalculations.lean";

    /// <summary>
    /// The new pins' programs by their names in the Lean module, with the observation every C# route gives and the
    /// module guards: D2 in both row orders, the Option K case and its two probes, the run-scoped reader with
    /// <c>F.P</c> forced exported in both orders, the exported host property that reads a name no level binds in both
    /// orders, and the host tree with a false <c>Exported</c> flag inside and outside its owner.
    /// </summary>
    public static TheoryData<string, string> LeanWitnesses() => new()
    {
        { "d2MemberFirst", "ok raw=S[2, 2] n=2" },
        { "d2CallFirst", "ok raw=S[2, 2] n=2" },
        { "optionKCase", "ok raw=1 n=1" },
        { "optionKOutside", "ok raw=1 n=1" },
        { "optionKOtherInvocation", "ok raw=1 n=1" },
        { "runScopedReaderOneTwo", "err unknownName" },
        { "runScopedReaderTwoOne", "err unknownName" },
        { "freeNameSevenNine", "err unknownName" },
        { "freeNameNineSeven", "err unknownName" },
        { "falseFlagInside", "ok raw=S[10, 20] n=2" },
        { "falseFlagOutside", "err unknownName" },
    };

    private static Expr LeanWitness(string name) => name switch
    {
        "d2MemberFirst" => Parsed(NestedLocalProperty + "X.Algorithm(0), B(1)\n"),
        "d2CallFirst" => Parsed(NestedLocalProperty + "B(1), X.Algorithm(0)\n"),
        "optionKCase" => Parsed(OptionKCase + "B(1)\n"),
        "optionKOutside" => Parsed(OptionKCase + "F.P\n"),
        "optionKOtherInvocation" => Parsed(OptionKCase + "C = F(2).Algorithm\nC(1)\n"),
        "runScopedReaderOneTwo" => MisExposed(RunScopedReader + "F(1), F(2)\n", "F.P"),
        "runScopedReaderTwoOne" => MisExposed(RunScopedReader + "F(2), F(1)\n", "F.P"),
        "freeNameSevenNine" => FreeParameterTree(PropertyExposure.Exported, new Expr.Param("x"), new Expr.Num(7), new Expr.Num(9)),
        "freeNameNineSeven" => FreeParameterTree(PropertyExposure.Exported, new Expr.Param("x"), new Expr.Num(9), new Expr.Num(7)),
        "falseFlagInside" => FalseFlagTree(CallF(1), CallF(2)),
        "falseFlagOutside" => FalseFlagTree(new Expr.DotCall(new Expr.Resolve("F"), "P")),
        _ => throw new ArgumentOutOfRangeException(nameof(name), name, null),
    };

    /// <summary>
    /// The Lean side of the new pins: each program is the encoding of the tree every C# route runs here, and the
    /// module guards the observation those routes give (an error's name too, in its <c>errorObs</c> guard).
    /// </summary>
    [Theory]
    [MemberData(nameof(LeanWitnesses))]
    public async Task LeanWitness_IsTheSameTree_WithTheSameObservation(string name, string expected)
    {
        var program = LeanWitness(name);
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
            Assert.Equal(expected, await Observe(program, route));

        var lean = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanPath)).ReplaceLineEndings("\n");
        var definition = $"def {name} : Expr :=\n  {LeanAstEncoder.EncodeExpr(program)}\n";
        var guard = $"#guard obs {name} == \"{expected}\"\n";
        Assert.True(lean.Contains(definition, StringComparison.Ordinal), $"{LeanPath} lacks:\n{definition}");
        Assert.True(lean.Contains(guard, StringComparison.Ordinal), $"{LeanPath} lacks:\n{guard}");
    }

    /// <summary><c>lake build CoreTests</c> checks the module's guards: the canonical target imports it.</summary>
    [Fact]
    public void LeanModule_IsImportedByTheCanonicalCoreTestsTarget()
    {
        var root = File.ReadAllText(Path.Combine(RepoRoot.Find(), "lean/CoreTests.lean")).ReplaceLineEndings("\n");
        Assert.Contains("\nimport CoreTests.ExportedCalculations\n", root, StringComparison.Ordinal);
    }

    /// <summary>
    /// THE MUTATION GUARD of the rule: an exported calculation inherits NO NEED CELL, NO VALUE and NO BINDING CONTEXT
    /// from its reader. The entry (<see cref="Evaluator.DetachedEvaluation"/>) is checked directly, and the two
    /// channels a program can observe are checked on every route:
    /// <list type="bullet">
    /// <item>NEED CELLS: the exported <c>P = x</c> of a host tree in which no level binds <c>x</c>, read by
    /// <c>G(7)</c> and <c>G(9)</c>, is <c>UnknownName(x)</c>; with its reader's cells it is the first reader's
    /// <c>(7, 7)</c>.</item>
    /// <item>BINDING CONTEXT: a falsely local-only <c>T = tick()</c> of the unactivated root, read by two exported
    /// calculations of one reader, is keyed by each calculation's own context and ticks twice, <c>(1, 12)</c>; in the
    /// reader's context the second calculation is served the first one's entry, <c>(1, 11)</c>.</item>
    /// <item>VALUES: no production path of either engine binds a named value (a value environment only carries an
    /// identity), so the value channel is checked at the entry only.</item>
    /// </list>
    /// <see cref="TheMutationGuard_FailsWhenAnExportedCalculationInherits"/> makes the entry inherit each of the three
    /// in turn (<see cref="DetachedEvaluationTestSeam.Restore"/>) and requires this guard to fail.
    /// </summary>
    [Fact]
    public async Task ExportedCalculation_InheritsNothingFromItsReader_MutationGuard()
    {
        var failures = await MutationGuardFailures();
        Assert.True(failures.Count == 0, string.Join("\n", failures));
    }

    [Theory]
    [InlineData("need cells")]
    [InlineData("values")]
    [InlineData("binding context")]
    public async Task TheMutationGuard_FailsWhenAnExportedCalculationInherits(string channel)
    {
        var inheritance = channel switch
        {
            "need cells" => DetachedEvaluationTestSeam.Inheritance.NeedCells,
            "values" => DetachedEvaluationTestSeam.Inheritance.Values,
            _ => DetachedEvaluationTestSeam.Inheritance.BindingContext,
        };
        List<string> failures;
        using (DetachedEvaluationTestSeam.Restore(inheritance))
            failures = await MutationGuardFailures();

        Assert.Contains(failures, failure => failure.StartsWith(channel + ":", StringComparison.Ordinal));
        // A program observes the need cells and the binding context on every route; the value channel only at the entry.
        if (channel != "values")
        {
            foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
                Assert.Contains(failures, failure => failure.StartsWith(channel + ":", StringComparison.Ordinal) && failure.EndsWith(" on " + route, StringComparison.Ordinal));
        }
        var restored = await MutationGuardFailures();
        Assert.True(restored.Count == 0, string.Join("\n", restored));
    }

    private static async Task<List<string>> MutationGuardFailures()
    {
        var failures = new List<string>();

        // The entry itself, from a reader with a need cell, a value and a binding context of its own.
        var reader = Evaluator.EvalCtx.Empty with { NeedEnv = [("x", NeedCell.Ready(new Evaluator.CountedResult(new Result.Atom(1), 1)))] };
        IReadOnlyList<(string Name, Result Value)> readerValues = [("v", new Result.Atom(2))];
        var entry = Evaluator.DetachedEvaluation(reader, readerValues, null, out var values);
        var second = Evaluator.DetachedEvaluation(reader, readerValues, null, out var secondValues);
        var readerIdentity = Evaluator.BindingContextIdentity(reader, readerValues);
        var entryIdentity = Evaluator.BindingContextIdentity(entry, values);
        if (entry.NeedEnv.Count != 0)
            failures.Add("need cells: the entry carries its reader's cells");
        if (values.Count != 0)
            failures.Add("values: the entry carries its reader's values");
        if (ReferenceEquals(entryIdentity, readerIdentity))
            failures.Add("binding context: the entry keeps its reader's binding context");
        if (ReferenceEquals(entryIdentity, Evaluator.BindingContextIdentity(second, secondValues)))
            failures.Add("binding context: two entries from one reader share a binding context");

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
        {
            var free = await Observe(FreeParameterTree(PropertyExposure.Exported, new Expr.Param("x"), new Expr.Num(7), new Expr.Num(9)), route);
            if (free != "err unknownName")
                failures.Add($"need cells: the free exported P gave {free} on {route}");
            var shared = await Observe(SharedLocalOnlyTree(), route);
            if (shared != "ok raw=S[1, 12] n=1")
                failures.Add($"binding context: the local-only T read by two exported calculations gave {shared} on {route}");
        }

        return failures;
    }

    // ── 7. Neutrality pins: correctly classified programs, exact values ────────────────────────

    /// <summary>
    /// The audit's neutrality probes, correctly classified programs with their exact values. <c>n1</c>, <c>n2</c>,
    /// <c>b2</c> and <c>l1</c> hold the values <c>main</c> had before EXPORTED-DETACHED. <c>h3</c>, <c>n3</c> and
    /// <c>b1</c> hold the values of the inner-property lifetime rule: every call of <c>F</c> has fresh bindings, so
    /// <c>T</c> ticks in each call (<c>(2, 4)</c>; <c>(3, 5, 4)</c> with the separate outside binding of <c>F.P</c>)
    /// and the exported alias <c>A</c> has one binding cell per call, whose receiver ticks again in the second
    /// (<c>((3, 2, 2), (4, 2, 4))</c>).
    /// </summary>
    public static TheoryData<string, string, string> NeutralityPins() => new()
    {
        { "h3", "F(x) = {\n  T = tick()\n  T + x\n}\nF(1), F(2)\n", "ok raw=S[2, 4] n=2" },
        { "n1", "F(y) = {\n  Box = { public Q = 1\n    y }\n  P = Box.Q + 0\n  P\n}\nF.P\n", "ok raw=1 n=1" },
        { "n2", "F(y) = {\n  Box = { public Q = 1\n    y }\n  P = Box.Q + 0\n  P\n}\nF(1), F.P\n", "ok raw=S[1, 1] n=2" },
        { "n3", "F(y) = {\n  T = tick()\n  P = T + 1\n  P + y\n}\nF(1), F(2), F.P\n", "ok raw=S[3, 5, 4] n=3" },
        {
            "b1",
            "Cap(meta r) = if(tick() > 0, r, r)\nInc(x) = x + 1\nF(y) = {\n  A = Cap(Inc(5)).Algorithm\n  P = A(1) + 0\n  P + y, A(1), tick()\n}\nF(1), F(2)\n",
            "ok raw=S[S[3, 2, 2], S[4, 2, 4]] n=2"
        },
        {
            "b2",
            "Cap(meta r) = if(tick() > 0, r, r)\nInc(x) = x + 1\nF(y) = {\n  A = Cap(Inc(5)).Algorithm\n  P = A(1) + 0\n  P + y\n}\nF.P\n",
            "ok raw=2 n=1"
        },
        { "l1", "Step(a, n) = { { a * 2 }, n + 1 }\nStep(1, 0).repeat(3)\n", "ok raw=S[8, 3] n=1" },
    };

    [Theory]
    [MemberData(nameof(NeutralityPins))]
    public async Task NeutralityPin_KeepsItsExactValue_OnEveryRoute(string name, string source, string expected)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
            Assert.True(expected == await Observe(program, route), $"{name} on {route}: expected {expected}, was {await Observe(program, route)}");

        Assert.Equal(expected.Replace(" n=", "|", StringComparison.Ordinal).Split('|')[0],
            AsyncEvaluationHarness.NeutralOf(KatLangEngineValue(source)));
    }

    // ── Harness ────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Parses <paramref name="source"/> (cleanly but for never-passing reads, <see cref="HostTree"/>) and forces each property named by a dotted declaration
    /// path (<c>"F.P"</c>) to <see cref="PropertyExposure.Exported"/>. The front end's own verdict on it
    /// must be local-only: the test breaks a CORRECT classification, it does not rely on a wrong one.
    /// </summary>
    internal static Expr MisExposed(string source, params string[] paths)
    {
        Algorithm root = HostTree(source);
        foreach (var path in paths)
            root = Export(root, path.Split('.'), 0);
        return new Expr.AlgorithmExpr(root);
    }

    private static Algorithm Export(Algorithm algorithm, string[] path, int depth)
    {
        var owner = Assert.IsType<Algorithm.User>(algorithm);
        var properties = owner.Properties.ToList();
        var index = properties.FindIndex(property => property.Name == path[depth]);
        Assert.True(index >= 0, $"No property '{path[depth]}' on the path {string.Join('.', path)}.");

        var selected = properties[index];
        if (depth < path.Length - 1)
        {
            properties[index] = selected with { Value = Export(selected.Value, path, depth + 1) };
        }
        else
        {
            Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, selected.Exposure);
            properties[index] = selected with
            {
                Exposure = PropertyExposure.Exported,
                RequiredAncestorParameters = [],
                CaptureRequirements = null,
            };
        }

        return owner with { Properties = properties };
    }

    private static Expr Parsed(string source) => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    /// <summary>
    /// The elaborated tree of <paramref name="source"/>, allowing the front end's refusal of a never-passing read and
    /// nothing else (Option B, 2026-12-09): the source may be refused before it runs, but its tree is the one a host
    /// can hand the evaluator, whose run-time checks stay.
    /// </summary>
    internal static Algorithm HostTree(string source) => SourceProvenance.ParseAllowingNeverPassingReads(source).Root;

    /// <summary><see cref="HostTree"/> as a program.</summary>
    private static Expr HostParsed(string source) => new Expr.AlgorithmExpr(HostTree(source));

    /// <summary>
    /// Parses <paramref name="source"/> (cleanly but for never-passing reads, <see cref="HostTree"/>) and asserts that the front end ITSELF classifies the
    /// properties at the dotted declaration <paramref name="paths"/> exported: a correctly classified
    /// tree.
    /// </summary>
    private static Expr ExportedAlready(string source, params string[] paths)
        => ClassifiedWithExposure(source, PropertyExposure.Exported, paths);

    internal static Expr ClassifiedWithExposure(string source, PropertyExposure exposure, params string[] paths)
    {
        Algorithm root = HostTree(source);
        foreach (var path in paths)
        {
            Algorithm current = root;
            Property? property = null;
            foreach (var name in path.Split('.'))
            {
                property = Assert.Single(Assert.IsType<Algorithm.User>(current).Properties, candidate => candidate.Name == name);
                current = property.Value;
            }
            Assert.Equal(exposure, property!.Exposure);
        }

        return new Expr.AlgorithmExpr(root);
    }

    /// <summary>
    /// Runs <paramref name="program"/> on <paramref name="route"/> over a run cache the test owns and
    /// returns the outcome with the number of entries the run PUBLISHED.
    /// </summary>
    private static async Task<(EvalResult<Evaluator.CountedResult> Result, int Published)> RunCountingPublications(Expr program, Route route)
    {
        Assert.NotEqual(Route.Suspending, route);
        if (route == Route.AsyncTwin)
        {
            var asyncCache = new RunScopedAsyncZeroArgPropertyResultCache();
            var asyncResult = (await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
                program, zeroArgPropertyResultCache: asyncCache))).Result;
            return (asyncResult, asyncCache.PublishedCount);
        }

        var cache = new RunScopedZeroArgPropertyResultCache();
        var result = Evaluator.RunCountedObserved(program, enableOptimizations: route == Route.Optimized, zeroArgPropertyResultCache: cache).Result;
        return (result, cache.GetSnapshot().Stores);
    }

    /// <summary>
    /// A HOST-BUILT root whose member <c>P</c>, flagged <paramref name="exposure"/> (a local-only flag requires
    /// <c>x</c>), has the row <paramref name="body"/>, which reads the free parameter <c>x</c> that no level declares.
    /// <c>G(x) = P</c> reads it, and the root has one row <c>G(argument)</c> per argument. <c>Inc(n) = n + 1</c> and
    /// <c>Ignore(z) = 42</c> serve the callable and transport channels.
    /// </summary>
    private static Expr FreeParameterTree(PropertyExposure exposure, Expr body, params Expr[] arguments)
    {
        var member = new Property("P", new Algorithm.User(null, [], [], [], new OutputBundle([body])), IsPublic: false, exposure)
        {
            RequiredAncestorParameters = exposure == PropertyExposure.Exported ? [] : ["x"],
        };
        var reader = new Property("G", new Algorithm.User(null, [new CaptureParameterPattern("x")], [], [],
            new OutputBundle([new Expr.Resolve("P")])), IsPublic: true);
        var inc = new Property("Inc", new Algorithm.User(null, [new CaptureParameterPattern("n")], [], [],
            new OutputBundle([new Expr.Binary(BinaryOp.Add, new Expr.Param("n"), new Expr.Num(1))])), IsPublic: true);
        var ignore = new Property("Ignore", new Algorithm.User(null, [new CaptureParameterPattern("z")], [], [],
            new OutputBundle([new Expr.Num(42)])), IsPublic: true);
        Expr[] rows = [.. arguments.Select(argument => (Expr)new Expr.Call(new Expr.Resolve("G"), new OutputBundle([argument])))];
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [member, reader, inc, ignore], new OutputBundle(rows)));
    }

    /// <summary>
    /// A HOST SCOPE, which no call activates, declaring the falsely local-only <c>T = tick()</c> (it requires no
    /// parameter): a local-only binding on a chain with no activated level is keyed by the binding context at its
    /// access. An opened block under that scope declares two exported calculations reading <c>T</c>,
    /// <c>E1 = T + 0</c> and <c>E2 = T + 10</c>, and <c>G(k)</c>, which reads both; the program is <c>G(0)</c>.
    /// (<c>tick</c> is the builtin itself: a raw host chain has no prelude level.)
    /// </summary>
    private static Expr SharedLocalOnlyTree()
    {
        static Algorithm.User Body(Expr row) => new(null, [], [], [], new OutputBundle([row]));
        static Expr Plus(string name, int value) => new Expr.Binary(BinaryOp.Add, new Expr.Resolve(name), new Expr.Num(value));

        var tick = new Expr.Call(new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick)), new OutputBundle([]));
        var t = new Property("T", Body(tick), IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredAncestorParameters = [] };
        var host = new ScopeCtx(null, [], [t]);
        var e1 = new Property("E1", Body(Plus("T", 0)), IsPublic: false, PropertyExposure.Exported);
        var e2 = new Property("E2", Body(Plus("T", 10)), IsPublic: false, PropertyExposure.Exported);
        var g = new Property("G", new Algorithm.User(null, [new CaptureParameterPattern("k")], [], [],
            new OutputBundle([new Expr.Resolve("E1"), new Expr.Resolve("E2")])), IsPublic: true);
        var run = new Property("Run", Body(new Expr.Call(new Expr.Resolve("G"), new OutputBundle([new Expr.Num(0)]))), IsPublic: true);
        var block = new Expr.AlgorithmExpr(new Algorithm.User(host, [], [], [run, e1, e2, g], OutputBundle.Empty));
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [block], [], new OutputBundle([new Expr.Resolve("Run")])));
    }

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> RunWithBudget(
        Expr program, Route route, EvaluationObservations? observations = null, bool expectCacheAccess = true)
        => route switch
        {
            Route.Optimized => Evaluator.RunCountedObserved(program, observations: observations),
            Route.Generic => Evaluator.RunCountedObserved(program, enableOptimizations: false, observations: observations),
            Route.AsyncTwin => await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(
                program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), observations: observations)),
            Route.Suspending => await RunSuspending(program, observations, expectCacheAccess),
            _ => throw new ArgumentOutOfRangeException(nameof(route)),
        };

    /// <summary>
    /// Every property cache access yields. Assert whether the run reached the cache, including failures
    /// that end before the first access.
    /// </summary>
    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> RunSuspending(
        Expr program, EvaluationObservations? observations, bool expectCacheAccess)
    {
        var cache = new SuspendingAsyncZeroArgPropertyResultCache();
        var run = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache, observations: observations));
        Assert.Equal(expectCacheAccess, cache.AsyncAccesses > 0);
        Assert.Equal(0, cache.SyncAccesses);
        return run;
    }

    private static async Task<string> Observe(Expr program, Route route)
        => AsyncEvaluationHarness.NeutralOf(await Run(program, route));

    private static async Task<EvalResult<Evaluator.CountedResult>> Run(Expr program, Route route)
        => (await RunWithBudget(program, route)).Result;

    // The public engine's value for a source program (the route users run).
    private static EvalResult<Result> KatLangEngineValue(string source)
    {
        var run = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        return EvalResult<Result>.Ok(run.Value);
    }
}
