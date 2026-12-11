using System.Globalization;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// EXPORTED-DETACHED (November 2026): the evaluator ENFORCES the exposure classification it formerly
/// trusted. Every evaluation that can create or own an <see cref="PropertyExposure.Exported"/>
/// zero-argument key runs DETACHED from the activations that exist when it starts
/// (<c>Evaluator.DetachedEvaluation</c>), and a captured parameter read is LEXICAL-ONLY
/// (<c>Evaluator.CapturedParameterActivation</c>): it goes through its lexical owner's activation or
/// finds no binding, and never falls back to a caller's environment. The checked paths refuse
/// a misclassified capture with <see cref="KatLangErrorCode.UnknownName"/> at a parameter use or
/// <see cref="KatLangErrorCode.LocalOnlyProperty"/> at a restricted read, and the reuse of a retained
/// runtime-alias cell known to have read an input of a detached activation is refused before its channel
/// runs, with the alias's own <see cref="KatLangErrorCode.LocalOnlyProperty"/> (ledger R-1,
/// November 2026: sections 5c and 5d).
/// (WHERE a value lives is a separate question since the inner-property
/// lifetime rule of the same month: every actual call of an owner has fresh bindings for its inner
/// properties, exported ones included, and a read from outside every call has the separate
/// run-scoped binding — <c>InnerPropertyLifetimeTests</c>. Exposure still decides accessibility and
/// detachment, which is what this class pins.)
/// <para>The subject is the EVALUATOR law, so the trees are MIS-EXPOSED on purpose and independent
/// of which front-end routes classify correctly: a source program is parsed cleanly, the front end's
/// (correct) local-only verdict on one property is asserted, and that one property is then forced to
/// <c>Exported</c> — the tree a wrong exposure analysis, or a host, would hand the evaluator
/// (<see cref="MisExposed"/>). Every case runs on the optimized synchronous route, the generic
/// synchronous route and the async twin family. <see cref="WithoutDetachment_TheSameTreesAreNotRefused"/>
/// is the MUTATION GUARD: under <see cref="DetachedEvaluationTestSeam"/> none of the same trees is
/// refused, and one of them serves a first call's value to the next, so the refusal tests cannot pass
/// without detachment. The neutrality pins at the end hold correctly classified programs to their
/// exact values.</para>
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

    /// <summary>The three routes plus the genuinely suspending one (ledger R-1, the <c>open</c> route).</summary>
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

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task EnclosingParameterRead_IsUnknownName_ForOneCall(Route route)
    {
        var result = await Run(MisExposed(EnclosingRead + "F(1)\n", "F.P"), route);

        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task EnclosingParameterRead_IsUnknownName_ForTwoCalls_NeverTheFirstCallsValueTwice(Route route)
        => Assert.Equal("err unknownName", await Observe(MisExposed(EnclosingRead + "F(1), F(2)\n", "F.P"), route));

    [Fact]
    public async Task EnclosingParameterRead_SaysThatTheNameIsAnInputOfTheEnclosingCall()
    {
        var result = await Run(MisExposed(EnclosingRead + "F(1)\n", "F.P"), Route.Generic);

        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.UnknownName, KatLangError.FromEvalError(result.Error).Code);
        Assert.Contains(Evaluator.DetachedParameterMessage("y", "F"), KatLangError.FromEvalError(result.Error).Message, StringComparison.Ordinal);
        Assert.Contains(Contexts(result.Error), context
            => context is TextErrorContext text && text.Message == Evaluator.DetachedParameterMessage("y", "F"));
    }

    // ── 2. A local-only structural step, in both row orders ────────────────────────────────────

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

    // ── 3. The closure shape, an explicit call, a local-only hit, an alias row ─────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ClosureCreatedDetached_StaysDetached_WhenItIsInvokedLater(Route route)
    {
        var result = await Run(MisExposed(Closure + "F(1), F(2)\n", "F.P"), route);

        // P's own evaluation reads nothing (a capture is inert); the refusal comes from the later
        // Invoke, which runs the captured call in the context it was captured in.
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExplicitZeroSupplyInvocation_IsRefused(Route route)
        => Assert.Equal("err unknownName", await Observe(MisExposed(ExplicitCall + "F(1), F(2)\n", "F.P"), route));

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExplicitZeroSupplyInvocation_IsRefused_WithRetainedInvocationPlans(Route route)
    {
        using var plans = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam());

        Assert.Equal("err unknownName", await Observe(MisExposed(ExplicitCall + "F(1), F(2)\n", "F.P"), route));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task LocalOnlyRead_IsRefused_EvenWhenItsEntryIsAlreadyEstablished(Route route)
    {
        var result = await Run(MisExposed(LocalOnlyHit + "F(1), F(2)\n", "F.P"), route);

        // `L + P` reads L first, so L's entry for this call exists when P's detached evaluation reads
        // it: the refusal runs before the cache is consulted.
        var refused = Assert.IsType<EvalError.LocalOnlyProperty>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("L", refused.PropertyName);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExportedRuntimeAliasRow_IsSuppliedDetached(Route route)
        => Assert.Equal("err unknownName", await Observe(MisExposed(RuntimeAlias + "F(1), F(2)\n", "F.A"), route));

    // ── 4. Planned and generic loop strategies agree ───────────────────────────────────────────

    [Fact]
    public void PlannedAndGenericLoopStrategies_RefuseTheSameRead()
    {
        var program = MisExposed(LoopTemp + "Step(0).repeat(3)\n", "Step.T");
        var diagnostics = new LoopOptimizationDiagnostics();

        var planned = Evaluator.RunCountedObserved(program, loopDiagnostics: diagnostics).Result;
        var generic = Evaluator.RunCountedObserved(program, enableOptimizations: false).Result;

        Assert.Equal("err unknownName", AsyncEvaluationHarness.NeutralOf(planned));
        Assert.Equal("err unknownName", AsyncEvaluationHarness.NeutralOf(generic));
        Assert.Equal("s", Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(planned.Error)).Name);
        Assert.Equal("s", Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(generic.Error)).Name);
        DifferentialErrors.RequireAgreement("detached-loop", planned.Error, generic.Error);
        // The planner met the temp and left it to the generic strategy, for the stated reason.
        Assert.True(diagnostics.FallbackReasons.ContainsKey(LoopOptimizer.ExportedTempInputFallbackReason));
    }

    [Fact]
    public async Task LoopTemp_IsRefused_OnTheAsyncTwin()
        => Assert.Equal("err unknownName", await Observe(MisExposed(LoopTemp + "Step(0).repeat(3)\n", "Step.T"), Route.AsyncTwin));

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
        // Formerly 3: G's `y` was read from H's dynamically live `y`.
        var result = await Run(MisExposed(StaticOwner + "H(3)\n", "G.F"), route);

        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
        // No exported evaluation is involved: this refusal is the lexical-only rule alone.
        Assert.DoesNotContain(Contexts(result.Error), context => IsDetachedParameterFrame(context, "y"));
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task StaticOwnerRead_IsUnknownName_WithOrWithoutDetachment(Route route)
    {
        using var attached = DetachedEvaluationTestSeam.DisableDetachment();

        Assert.Equal("err unknownName", await Observe(MisExposed(StaticOwner + "H(3)\n", "G.F"), route));
    }

    // ── 5b. Every executed operation on an unavailable parameter is refused ────────────────────
    //
    // The VALUE read is not the only operation on a written parameter. A parameter whose lexical
    // owner has no usable activation is refused where it is INVOKED (its CALLABLE projection: the
    // refusal names the parameter, never a missing callable capability) and where it is TRANSPORTED
    // as a supplied argument (while the supply is formed, whether or not the receiver demands it).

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

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task DetachedParameter_IsUnknownName_WhereItIsInvoked(Route route)
    {
        var (result, published) = await RunCountingPublications(MisExposed(CalleeRead + "F(Inc)\n", "F.P"), route);

        // Formerly NotAnAlgorithm, with a message claiming the supplied callable was a value.
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
        Assert.Equal(KatLangErrorCode.UnknownName, KatLangError.FromEvalError(result.Error).Code);
        Assert.Contains(Contexts(result.Error), context
            => context is TextErrorContext text && text.Message == Evaluator.DetachedParameterMessage("y", "F"));
        // The refused owner publishes nothing.
        Assert.Equal(0, published);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task DetachedParameter_IsUnknownName_WhereItIsTransported_AlthoughTheCalleeIgnoresIt(Route route)
    {
        var (result, published) = await RunCountingPublications(MisExposed(IgnoredTransport + "F(7)\n", "F.P"), route);

        // Formerly 42: the supply of `Ignore(y)` formed a fresh cell nothing ever demanded.
        var unknown = Assert.IsType<EvalError.UnknownName>(EvaluatorTestSupport.Innermost(result.Error));
        Assert.Equal("y", unknown.Name);
        Assert.Contains(Contexts(result.Error), context
            => context is TextErrorContext text && text.Message == Evaluator.DetachedParameterMessage("y", "F"));
        Assert.Equal(0, published);
    }

    /// <summary>The positive controls publish the local-only entry the mutants never reach.</summary>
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
    [InlineData(CalleeRead + "F(Inc)\n", 3, 7)]
    [InlineData(IgnoredTransport + "F(7)\n", 3, 14)]
    public async Task DetachedParameterRefusal_IsPositionedAtTheWrittenParameter(string source, int line, int column)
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

    /// <summary>The same two operations with retained invocation plans: the plan's callee cell and its supply refuse identically.</summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task DetachedParameter_IsRefused_WhereItIsInvokedOrTransported_WithRetainedInvocationPlans(Route route)
    {
        using var plans = InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam());

        Assert.Equal("err unknownName", await Observe(MisExposed(CalleeRead + "F(Inc)\n", "F.P"), route));
        Assert.Equal("err unknownName", await Observe(MisExposed(IgnoredTransport + "F(7)\n", "F.P"), route));
        Assert.Equal("ok raw=6 n=1", await Observe(Parsed(CalleeRead + "F(Inc)\n"), route));
        Assert.Equal("ok raw=42 n=1", await Observe(Parsed(IgnoredTransport + "F(7)\n"), route));
    }

    /// <summary>
    /// A STATIC owner (no exported evaluation involved): the navigated member's parameter operations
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
            Assert.DoesNotContain(Contexts(result.Error), context => IsDetachedParameterFrame(context, "y"));
        }
    }

    /// <summary>
    /// The remaining operations on a written parameter occurrence, each through its own route of the
    /// evaluator: the dot-only <c>string</c> intrinsic's receiver, a spread of a collector, a
    /// transparent reference whose row is the parameter, a builtin's argument and callback slot, and
    /// an extension call's injected receiver. Each row: the source, the falsely exported property,
    /// the correctly classified value, and the unavailable parameter the refusal names.
    /// </summary>
    public static TheoryData<string, string, string, string> OtherParameterOperations() => new()
    {
        { "F(y) = {\n  P = y.string\n  P\n}\nF(7)\n", "F.P", "ok raw='7' n=1", "y" },
        { "G(a, b) = a + b\nF(*ys) = {\n  P = G(ys*)\n  P\n}\nF(1, 2)\n", "F.P", "ok raw=3 n=1", "ys" },
        { "F(y) = {\n  P = if(true, 1, y) + 0\n  P\n}\nF(7)\n", "F.P", "ok raw=1 n=1", "y" },
        { "Inc(n) = n + 1\nF(y) = {\n  P = [1, 2].map(y)\n  P\n}\nF(Inc)\n", "F.P", "ok raw=L[2, 3] n=1", "y" },
        { "Inc(n) = n + 1\nF(y) = {\n  P = y.Inc + 0\n  P\n}\nF(7)\n", "F.P", "ok raw=8 n=1", "y" },
        { "F(y) = {\n  P = y[0] + 0\n  P\n}\nF([4, 5])\n", "F.P", "ok raw=4 n=1", "y" },
    };

    [Theory]
    [InlineData("[5][99, y]", "err index")]
    [InlineData("[5][y, (1 / 0)*]", "err div0")]
    [InlineData("repeat(y(1), 0)", "ok raw=1 n=1")]
    [InlineData("repeat(y(1), 1 / 0)", "err div0")]
    public async Task SupplyFormsBeforeSelectorDemandOrRepeatCount(string expression, string declaredOutcome)
    {
        var source = $"F(y) = {{\n  P = {expression} + 0\n  P\n}}\nF(0)\n";
        var declared = Parsed(source);
        var detached = MisExposed(source, "F.P");

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            Assert.Equal(declaredOutcome, await Observe(declared, route));
            var result = await Run(detached, route);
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
        var source = $"F(y) = {{\n  P = {expression} + 0\n  P\n}}\nF(0)\n";
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            var result = await Run(MisExposed(source, "F.P"), route);
            Assert.IsType<EvalError.DivByZero>(EvaluatorTestSupport.Innermost(result.Error));
        }
    }

    [Theory]
    [MemberData(nameof(OtherParameterOperations))]
    public async Task EveryOtherParameterOperation_IsRefusedWhenUnavailable_AndUnchangedWhenAvailable(
        string source, string misExposed, string declaredValue, string parameter)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            Assert.True(declaredValue == await Observe(Parsed(source), route),
                $"{route}: expected {declaredValue}, was {await Observe(Parsed(source), route)}\n{source}");

            var result = await Run(MisExposed(source, misExposed), route);
            Assert.True(result.IsError, $"{route}: the mis-exposed tree gave {AsyncEvaluationHarness.NeutralOf(result)}\n{source}");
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
    /// The mutation guard of the two operations: without detachment the mis-exposed trees answer with
    /// the reader's own bindings (the callable is invoked, the transported argument is ignored).
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task WithoutDetachment_TheCalleeAndTransportWitnessesAnswerFromTheReader(Route route)
    {
        using var attached = DetachedEvaluationTestSeam.DisableDetachment();

        Assert.Equal("ok raw=6 n=1", await Observe(MisExposed(CalleeRead + "F(Inc)\n", "F.P"), route));
        Assert.Equal("ok raw=42 n=1", await Observe(MisExposed(IgnoredTransport + "F(7)\n", "F.P"), route));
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
    /// which no level of the reading chain binds, is invoked and transported through the reader's own
    /// tiers exactly as its VALUE is read.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task FreeParameter_WithNoLexicalOwner_StillUsesTheReadersTiers_OnEveryChannel(Route route)
    {
        static Expr Free(Expr body, Expr argument)
        {
            // A local-only host property on a level that names no parameter, read by G(x).
            var member = new Property("P", new Algorithm.User(null, [], [], [], new OutputBundle([body])),
                IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredAncestorParameters = ["x"] };
            var reader = new Property("G", new Algorithm.User(null, [new CaptureParameterPattern("x")], [], [],
                new OutputBundle([new Expr.Resolve("P")])), IsPublic: true);
            var inc = new Property("Inc", new Algorithm.User(null, [new CaptureParameterPattern("n")], [], [],
                new OutputBundle([new Expr.Binary(BinaryOp.Add, new Expr.Param("n"), new Expr.Num(1))])), IsPublic: true);
            var ignore = new Property("Ignore", new Algorithm.User(null, [new CaptureParameterPattern("z")], [], [],
                new OutputBundle([new Expr.Num(42)])), IsPublic: true);
            return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [member, reader, inc, ignore],
                new OutputBundle([new Expr.Call(new Expr.Resolve("G"), new OutputBundle([argument]))])));
        }

        var value = Free(new Expr.Param("x"), new Expr.Num(7));
        var invoked = Free(new Expr.Call(new Expr.Param("x"), new OutputBundle([new Expr.Num(5)])), new Expr.Resolve("Inc"));
        var transported = Free(new Expr.Call(new Expr.Resolve("Ignore"), new OutputBundle([new Expr.Param("x")])), new Expr.Num(7));

        Assert.Equal("ok raw=7 n=1", await Observe(value, route));
        Assert.Equal("ok raw=6 n=1", await Observe(invoked, route));
        Assert.Equal("ok raw=42 n=1", await Observe(transported, route));
    }

    // ── 5c. Retained runtime-alias cells (ledger row R-1) ───────────────────────────────────────

    /// <summary>The independent review's retained-alias witness (review-8013526d, finding 6).</summary>
    private const string RetainedAlias = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          A = Sel(y).Algorithm
          P = A(5) + 0
          A(5), P
        }

        """;

    /// <summary>The same sibling read by a callback of the row, after the attached read of the alias.</summary>
    private const string RetainedAliasThroughACallback = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          A = Sel(y).Algorithm
          P = A(5) + 0
          A(5), [0].map{ n + P }[0]
        }

        """;

    /// <summary>The value route: a parameter-rooted path alias, read bare (<c>P</c>) after an attached bare read.</summary>
    private const string RetainedPathValue = """
        G(v) = v + 1
        F(y) = {
          A = y.G
          P = A + 0
          A + 0, P
        }

        """;

    /// <summary>The value view: a zero-supply call of the value-only path alias, after an attached one.</summary>
    private const string RetainedValueView = """
        G(v) = v + 1
        F(y) = {
          A = y.G
          P = A() + 0
          A(), P
        }

        """;

    /// <summary>
    /// One cell, two channels (a callable link over zero-parameter callees): <c>{0}</c> is the attached
    /// row that warms ONE channel, <c>{1}</c> the falsely exported sibling that reads the OTHER — a cold
    /// channel of a warm cell.
    /// </summary>
    private const string RetainedChannels = """
        Cap(meta r) = r
        One(*xs) = 1
        Two(*xs) = 2
        Sel2(k) = if(k == 1, Cap(One()), Cap(Two()))
        F(y) = {{
          A = Sel2(y).Algorithm
          P = {1} + 0
          {0}, P
        }}

        """;

    /// <summary>The cell's receiver is a local-only property whose entry the row established first: the read is a HIT.</summary>
    private const string RetainedLocalOnlyHit = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          L = Sel(y)
          A = L.Algorithm
          P = A(5) + 0
          L.Algorithm(5), A(5), P
        }

        """;

    /// <summary>A cell whose computation REUSES another retained cell (<c>B</c>) — the dependence passes on.</summary>
    private const string RetainedNested = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          B = Sel(y).Algorithm
          A = Cap(B(0)).Algorithm
          P = A(5) + 0
          B(5), A(5), P
        }

        """;

    /// <summary>The falsely exported sibling reaches the cell through a helper's parameter.</summary>
    private const string RetainedThroughAHelper = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        Use(f) = f(5)
        F(y) = {
          A = Sel(y).Algorithm
          P = Use(A) + 0
          A(5), P
        }

        """;

    /// <summary>
    /// CONTROL — an INDEPENDENT local-only alias: its row is local-only (it mentions <c>y</c>) but its
    /// computation never reads <c>y</c>, so the record holds no read and the falsely exported sibling
    /// shares the cell: the same value, the same ticks, the same cells.
    /// </summary>
    private const string IndependentLocalAlias = """
        Cap(meta r) = if(tick() > 0, r, r)
        Inc(n) = n + 1
        Dbl(n) = n * 2
        F(y) = {
          A = if(true, Cap(Inc(0)), Cap(Dbl(y))).Algorithm
          P = A(5) + 0
          A(5), P, tick()
        }

        """;

    /// <summary>
    /// CONTROL — a FRESHLY OWNED binding: the correctly exported <c>P</c> calls <c>G</c>, whose local-only
    /// alias cell reads <c>G</c>'s own parameter. The cell is established inside <c>P</c>'s detached
    /// evaluation and reused there: the activation it read through is <c>P</c>'s own, never detached.
    /// </summary>
    private const string FreshlyOwnedAlias = """
        Cap(meta r) = if(tick() > 0, r, r)
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        G(z) = {
          A = Sel(z).Algorithm
          A(5) + A(5)
        }
        F(y) = {
          P = G(1) + 0
          P + y, tick()
        }

        """;

    /// <summary>
    /// DEFERRED READS: the cell's VALUE (the zero-supply call of the link's callee <c>Z</c>) is a lazy
    /// list built in the cell's own computation, whose positions read <c>y</c> only when they are read.
    /// The attached row establishes the cell and reads its count — no position, so no read of <c>y</c>
    /// yet — and the falsely exported sibling then reads a position.
    /// </summary>
    private const string RetainedLazyValue = """
        Cap(meta r) = r
        F(y) = {
          Mk(v) = {
            Z(*xs) = [1, 2].map{ n + y }
            Cap(Z())
          }
          A = Mk(5).Algorithm
          P = A[0] + 0
          A.count, P
        }

        """;

    /// <summary>The same lazy value carried OUT of the sibling unread (<c>P = A.take(2)</c>) and read by <c>ROWS</c>.</summary>
    private const string RetainedLazyEscaping = """
        Cap(meta r) = r
        F(y) = {
          Mk(v) = {
            Z(*xs) = [1, 2].map{ n + y }
            Cap(Z())
          }
          A = Mk(5).Algorithm
          P = A.take(2)
          Q = P[0] + 0
          ROWS
        }

        """;

    /// <summary>A cell (<c>A</c>) whose VALUE is another retained cell's (<c>B</c>) lazy value: the read happens in <c>B</c>'s computation.</summary>
    private const string RetainedNestedLazy = """
        Cap(meta r) = r
        F(y) = {
          Mk(v) = {
            Z(*xs) = [1, 2].map{ n + y }
            Cap(Z())
          }
          B = Mk(5).Algorithm
          Mk2(v) = {
            W(*xs) = B
            Cap(W())
          }
          A = Mk2(0).Algorithm
          P = A[0] + 0
          B.count, A.count, P
        }

        """;

    /// <summary>The cell's VALUE is a captured call whose argument reads <c>y</c> when the call runs.</summary>
    private const string RetainedCallReference = """
        Cap(meta r) = r
        Inc(n) = n + 1
        F(y) = {
          Mk(v) = {
            Z(*xs) = Cap(Inc(y))
            Cap(Z())
          }
          A = Mk(5).Algorithm
          P = A.Invoke() + 0
          A.Invoke(), P
        }

        """;

    /// <summary>
    /// CONTROL — an INDEPENDENT lazy value: the row is local-only (it mentions <c>y</c>) but the selected
    /// callee's positions read nothing that existed when the cell was established.
    /// </summary>
    private const string LazyIndependentLocalAlias = """
        Cap(meta r) = r
        Dbl(n) = n * 2
        Z0(*xs) = [1, 2].map{ n + 1 }
        F(y) = {
          A = if(true, Cap(Z0()), Cap(Dbl(y))).Algorithm
          P = A[0] + 0
          A.count, P
        }

        """;

    /// <summary>
    /// A CORRECTLY CLASSIFIED program (independent review 050804fe, finding 1): the root alias <c>B</c>
    /// creates a lazy list under <c>Build(5)</c> — the activation supplying <c>z</c> is recorded INSIDE
    /// <c>B</c>'s computation — a second root alias <c>A</c> returns that same list, and the exported
    /// <c>Observe</c> counts it. <c>ROWS</c> are the root's rows.
    /// </summary>
    private const string FreshlyOwnedForwarded = """
        Cap(meta r) = r
        Build(z) = {
          Z(*xs) = [1, 2].map{ n + z }
          Cap(Z())
        }
        B = Build(5).Algorithm
        Build2(v) = {
          W(*xs) = B
          Cap(W())
        }
        A = Build2(0).Algorithm
        Observe = A.count + 0
        ROWS

        """;

    /// <summary>
    /// A local-only MEMBER whose accessibility uses the enclosing activation although the selected branch
    /// never reads its parameter (independent review 050804fe, finding 2): the retained callable is the
    /// member <c>Box.G</c> itself.
    /// </summary>
    private const string SuspendedMemberCallable = """
        Cap(meta r) = r
        F(y) = {
          Box = {
            public G(x) = if(true, x + 1, y + 0)
          }
          A = Cap(Box.G(0)).Algorithm
          P = A(5) + 0
          A(5), P
        }

        """;

    /// <summary>The same access on a second member path: the cell's receiver is a CALL of the local-only member.</summary>
    private const string SuspendedMemberCall = """
        Cap(meta r) = r
        Inc(x) = x + 1
        F(y) = {
          Box = { public Mk(k) = if(true, Cap(Inc(0)), y + 0) }
          A = Box.Mk(0).Algorithm
          P = A(5) + 0
          A(5), P
        }

        """;

    /// <summary>
    /// One cell, two channels, an EFFECT in the VALUE channel (independent review 050804fe, finding 3):
    /// <c>Same(A, A)</c> warms the CALLABLE and runs no tick; <c>EFFECT</c> is the callee's body.
    /// </summary>
    private const string ChannelEffects = """
        Cap(meta r) = r
        Effect(*xs) = EFFECT
        Sel(k) = if(k == 1, Cap(Effect()), Cap(Effect()))
        Same(f, f) = 0
        F(y) = {
          A = Sel(y).Algorithm
          P = A + 0
          Same(A, A), P
        }

        """;

    /// <summary>A program whose calls each read ONE run-scoped retained cell from a cell of their own (finding 4).</summary>
    internal static string RunScopedCellReadByEveryCall(int calls)
        => """
            Cap(meta r) = r
            Use(*xs) = 9
            Seed = Cap(Use()).Algorithm
            F(y) = {
              Mk(v) = {
                G(*xs) = Seed
                Cap(G())
              }
              A = Mk(y).Algorithm
              A + 0
            }
            Step(n) = n + F(n)

            """ + "repeat(Step(0), " + calls.ToString(CultureInfo.InvariantCulture) + ")\n";

    /// <summary>
    /// A DIRECT read of an unavailable captured parameter: <c>UnknownName(y)</c> with the detached-parameter context, which
    /// names <paramref name="enclosingCall"/>, the call whose input <c>y</c> is.
    /// </summary>
    private static async Task AssertRefusedForY(Expr program, Route route, string enclosingCall = "F")
    {
        var result = await Run(program, route);
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var unknown = Assert.IsType<EvalError.UnknownName>(result.Error.UnwrapContext());
        Assert.Equal("y", unknown.Name);
        Assert.Contains(Contexts(result.Error), context =>
            context is TextErrorContext { Message: var message } && message == Evaluator.DetachedParameterMessage("y", enclosingCall));
    }

    /// <summary>
    /// A detached REUSE of a retained cell already known to depend on an inaccessible activation: the
    /// <c>LocalOnlyProperty</c> of the alias itself (audit SPECS §D, step 10), a binding of an enclosing call, with
    /// the named alias's reason (owner decision of 2026-12-07), on every route.
    /// </summary>
    private static async Task AssertReuseRefused(Expr program, Route route, string alias = "A")
    {
        var result = await Run(program, route);
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
        Assert.Equal(alias, refusal.PropertyName);
        Assert.Equal("an enclosing call", refusal.ObjectDesc);
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, refusal.Reason);
    }

    /// <summary>
    /// THE RETAINED CELL IS JUDGED AT REUSE (ledger R-1). A retained runtime-alias binding cell records the
    /// input reads of its computation (<c>Evaluator.AliasCellInputs</c>; Lean <c>CellInputs</c>), and a reuse
    /// is judged against the reader before its channel runs (<c>Evaluator.RetainedCellAdmission</c>; Lean
    /// <c>reuseRetainedCell</c>). Here the row reads the local alias <c>A</c> ATTACHED first, which
    /// establishes the call's cell from <c>Sel(y)</c> and records the read of <c>y</c>; the falsely exported
    /// sibling <c>P</c> then reuses that cell from its detached evaluation, where <c>F</c>'s activation is
    /// detached, and is REFUSED with the alias's own <c>LocalOnlyProperty</c>: the cell is known to depend
    /// on an activation the reader may not use. Until November 2026 it was not refused (the pinned residual
    /// gave the declared <c>((6, 6), (10, 10))</c> under the inner-property lifetime rule, and
    /// <c>((6, 6), (10, 6))</c> before it). The correctly classified program is unchanged.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AFalselyExportedSiblingReusingAnEstablishedLocalAliasCell_IsRefused(Route route)
    {
        foreach (var source in new[] { RetainedAlias, RetainedAliasThroughACallback })
        {
            Assert.Equal("ok raw=S[S[6, 6], S[10, 10]] n=2", await Observe(Parsed(source + "F(1), F(2)\n"), route));
            await AssertReuseRefused(MisExposed(source + "F(1), F(2)\n", "F.P"), route);
        }
    }

    /// <summary>
    /// THE ROW ORDER DOES NOT DECIDE WHETHER THE SIBLING IS REFUSED. With the sibling first its detached
    /// evaluation establishes the cell itself: the row runs at its declaring level's watermark, serving the
    /// sibling, and the read of the written <c>y</c> is refused where it happens — the DIRECT read's
    /// <c>UnknownName(y)</c>, at the occurrence. With the attached read first the cell is already known to
    /// depend on <c>y</c>, and the reuse is its <c>LocalOnlyProperty</c>.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_TheRefusalDoesNotDependOnTheRowOrder(Route route)
    {
        var reversed = MisExposed(RetainedAlias.Replace("A(5), P", "P, A(5)", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P");
        await AssertRefusedForY(reversed, route);
        Assert.Equal(new SourceSpan(6, 11, 6, 12), (await Run(reversed, route)).Error.UnwrapContext().Span);
        await AssertReuseRefused(MisExposed(RetainedAlias + "F(1), F(2)\n", "F.P"), route);
    }

    /// <summary>
    /// The VALUE route and the value view are judged like the CALLABLE route: a bare read of a
    /// parameter-rooted path alias, and a zero-supply call of the value-only alias, each after the attached
    /// row warmed the cell (the reuse refusal), and each in the other order (the direct read's).
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_TheValueRouteAndTheValueView_AreRefusedInBothRowOrders(Route route)
    {
        Assert.Equal("ok raw=S[S[2, 2], S[3, 3]] n=2", await Observe(Parsed(RetainedPathValue + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedPathValue + "F(1), F(2)\n", "F.P"), route);
        await AssertRefusedForY(MisExposed(RetainedPathValue.Replace("A + 0, P", "P, A + 0", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route);

        Assert.Equal("ok raw=S[S[2, 2], S[3, 3]] n=2", await Observe(Parsed(RetainedValueView + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedValueView + "F(1), F(2)\n", "F.P"), route);
        await AssertRefusedForY(MisExposed(RetainedValueView.Replace("A(), P", "P, A()", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route);
    }

    /// <summary>
    /// COLD AND WARM CHANNELS of one cell: the attached row warms the CALLABLE (<c>A()</c>) and the sibling
    /// reads the cold VALUE (<c>A</c>), or the other way round. The record belongs to the cell, so either
    /// reuse is judged by everything its computation read so far.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AColdChannelOfAWarmCell_IsRefused(Route route)
    {
        foreach (var (attached, sibling) in new[] { ("A()", "A"), ("A + 0", "A()") })
        {
            var source = string.Format(CultureInfo.InvariantCulture, RetainedChannels, attached, sibling) + "F(1), F(2)\n";
            Assert.Equal("ok raw=S[S[1, 1], S[2, 2]] n=2", await Observe(Parsed(source), route));
            await AssertReuseRefused(MisExposed(source, "F.P"), route);
        }
    }

    /// <summary>
    /// A KNOWN DEPENDENT CELL IS REFUSED BEFORE ITS CHANNEL RUNS (independent review 050804fe, finding 3).
    /// <c>Same(A, A)</c> warms the CALLABLE — which reads <c>y</c> — and runs no tick; the falsely exported
    /// sibling's VALUE request is then refused with NO tick: the cold channel's effect is not executed for a
    /// reader that may not have the cell. The other row order refuses at the read of <c>y</c>, with no tick
    /// either. The same holds for work instead of an effect: the bounded range the VALUE channel would
    /// materialize is never built, so the refusal is not replaced by the collection limit — which the
    /// correctly classified program, whose channel does run, still reports.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AKnownDependentCell_IsRefusedBeforeItsChannelRuns(Route route)
    {
        var ticking = ChannelEffects.Replace("EFFECT", "tick()", StringComparison.Ordinal);
        var correct = await RunWithBudget(Parsed(ticking + "F(1)\n"), route);
        Assert.Equal("ok raw=S[0, 1] n=1", AsyncEvaluationHarness.NeutralOf(correct.Result));
        Assert.Equal(1, correct.Budget.TickCount);

        var warmedOnly = await RunWithBudget(Parsed(ticking.Replace("Same(A, A), P", "Same(A, A), 0", StringComparison.Ordinal) + "F(1)\n"), route);
        Assert.Equal("ok raw=S[0, 0] n=1", AsyncEvaluationHarness.NeutralOf(warmedOnly.Result));
        Assert.Equal(0, warmedOnly.Budget.TickCount);

        var warm = await RunWithBudget(MisExposed(ticking + "F(1)\n", "F.P"), route);
        Assert.Equal("A", Assert.IsType<EvalError.LocalOnlyProperty>(warm.Result.Error.UnwrapContext()).PropertyName);
        Assert.Equal(0, warm.Budget.TickCount);

        var siblingFirst = await RunWithBudget(
            MisExposed(ticking.Replace("Same(A, A), P", "P, Same(A, A)", StringComparison.Ordinal) + "F(1)\n", "F.P"), route);
        Assert.Equal("y", Assert.IsType<EvalError.UnknownName>(siblingFirst.Result.Error.UnwrapContext()).Name);
        Assert.Equal(0, siblingFirst.Budget.TickCount);

        var bounded = ChannelEffects.Replace("EFFECT", "range(1, 999999999)", StringComparison.Ordinal);
        Assert.IsType<EvalError.CollectionSizeLimitExceeded>((await Run(Parsed(bounded + "F(1)\n"), route)).Error.UnwrapContext());
        await AssertReuseRefused(MisExposed(bounded + "F(1)\n", "F.P"), route);
        await AssertRefusedForY(MisExposed(bounded.Replace("Same(A, A), P", "P, Same(A, A)", StringComparison.Ordinal) + "F(1)\n", "F.P"), route);
    }

    /// <summary>
    /// The record covers every input read of the cell's computation: a local-only property read through
    /// the key's activation (a HIT here), the reuse of another retained cell (its read passes on), and a
    /// reuse reached through a helper's parameter. Each makes the cell known to depend on <c>F</c>'s
    /// activation, so the sibling's reuse is the alias's <c>LocalOnlyProperty</c>.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_LocalOnlyHitsNestedCellsAndHelpers_AreRefused(Route route)
    {
        Assert.Equal("ok raw=S[S[6, 6, 6], S[10, 10, 10]] n=2", await Observe(Parsed(RetainedLocalOnlyHit + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedLocalOnlyHit + "F(1), F(2)\n", "F.P"), route);

        Assert.Equal("ok raw=S[S[6, 6, 6], S[10, 10, 10]] n=2", await Observe(Parsed(RetainedNested + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedNested + "F(1), F(2)\n", "F.P"), route);

        Assert.Equal("ok raw=S[S[6, 6], S[10, 10]] n=2", await Observe(Parsed(RetainedThroughAHelper + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedThroughAHelper + "F(1), F(2)\n", "F.P"), route);
    }

    /// <summary>
    /// AN ADMITTED MEMBER ACCESS IS AN INPUT READ (independent review 050804fe, finding 2). <c>Box.G</c> and
    /// <c>Box.Mk</c> are local-only members: their accessibility uses <c>F</c>'s activation although the
    /// selected branch never reads <c>y</c>. The cell records that admitted access, so the falsely exported
    /// sibling is refused in BOTH row orders — the reuse of the warm cell, or the member access itself when
    /// its own evaluation establishes the cell — and the correctly classified programs keep their value.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AnAdmittedLocalOnlyMemberAccess_IsRefusedInBothRowOrders(Route route)
    {
        foreach (var (source, member) in new[] { (SuspendedMemberCallable, "G"), (SuspendedMemberCall, "Mk") })
        {
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(source + "F(1)\n"), route));
            Assert.Equal("ok raw=S[6, 6] n=1",
                await Observe(Parsed(source.Replace("A(5), P", "P, A(5)", StringComparison.Ordinal) + "F(1)\n"), route));

            await AssertReuseRefused(MisExposed(source + "F(1)\n", "F.P"), route);

            var siblingFirst = await Run(MisExposed(source.Replace("A(5), P", "P, A(5)", StringComparison.Ordinal) + "F(1)\n", "F.P"), route);
            Assert.True(siblingFirst.IsError, AsyncEvaluationHarness.NeutralOf(siblingFirst));
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(siblingFirst.Error.UnwrapContext());
            Assert.Equal(member, refusal.PropertyName);
            Assert.Equal("Box", refusal.ObjectDesc);
        }
    }

    /// <summary>The same local-only member reached through an <c>open</c> of its block: <c>ROWS</c> and <c>P</c>'s body vary.</summary>
    private const string OpenProvidedMember = """
        Cap(meta r) = r
        F(y) = {
          open Box
          Box = {
            public G(x) = if(true, x + 1, y + 0)
          }
          A = Cap(G(0)).Algorithm
          P = BODY + 0
          ROWS
        }

        """;

    /// <summary>
    /// The <c>open</c>-provided member consumed on other routes: <c>DECLS</c> declare how the cell's
    /// computation reaches it, <c>BODY</c> is the sibling's read and <c>ROWS</c> the row order.
    /// </summary>
    private const string OpenProvidedUse = """
        Cap(meta r) = r
        F(y) = {
          open Box
          Box = {
            public G(x) = if(true, x + 1, y + 0)
          }
          DECLS
          P = BODY + 0
          ROWS
        }

        """;

    private static string OpenUse(string decls, string body, string rows, string calls = "F(1)")
        => OpenProvidedUse.Replace("DECLS", decls, StringComparison.Ordinal).Replace("BODY", body, StringComparison.Ordinal)
            .Replace("ROWS", rows, StringComparison.Ordinal) + calls + "\n";

    /// <summary>The refusal an inaccessible <c>open</c>-provided <c>G</c> reports: the open route's own, naming its provider.</summary>
    private static void AssertOpenMemberRefused(EvalResult<Evaluator.CountedResult> result, string member = "G", SourceSpan? at = null)
    {
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
        Assert.Equal(member, refusal.PropertyName);
        Assert.Equal("Box", refusal.ObjectDesc);
        if (at is { } span)
            Assert.Equal(span, refusal.Span);
    }

    /// <summary>
    /// AN ADMITTED ACCESS OF AN <c>open</c>-PROVIDED LOCAL-ONLY MEMBER IS AN INPUT READ (ledger R-1, the
    /// <c>open</c> route, November 26 2026). The lexical lookup selects <c>G</c> through <c>open Box</c> and
    /// checks its access from the reading site, a state-free judgment that only reports the admission; the
    /// evaluation that consumes the selected member — here the projection of the captured call's callee —
    /// records it on the retained cell (Lean <c>noteOpenAccess</c> in <c>lookupLexicalPropertyNoted</c>; C#
    /// <c>Evaluator.AdmitOpenAccess</c>), through <c>F</c>'s activation, although <c>G</c>'s body never reads
    /// <c>y</c>. So the falsely exported sibling is refused in BOTH row orders, exactly as its own use of
    /// <c>G</c> is: the reuse of the warm cell with the alias's refusal before any of it runs, and, when its
    /// own evaluation establishes the cell, the member access in the row with the open route's refusal at
    /// the written <c>G</c>. Until this repair neither order was refused (the pinned open qualification).
    /// The correctly classified program keeps its values on every route, the genuinely suspending one too.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_AnOpenProvidedLocalOnlyMember_IsRefusedInBothRowOrders(Route route)
    {
        static string Program(string body, string rows)
            => OpenProvidedMember.Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal) + "F(1)\n";

        Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(Program("A(5)", "A(5), P")), route));
        Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(Program("A(5)", "P, A(5)")), route));

        var warm = await RunWithBudget(MisExposed(Program("A(5)", "A(5), P"), "F.P"), route);
        var reuse = Assert.IsType<EvalError.LocalOnlyProperty>(warm.Result.Error.UnwrapContext());
        Assert.Equal("A", reuse.PropertyName);
        Assert.Equal("an enclosing call", reuse.ObjectDesc);
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, reuse.Reason);

        AssertOpenMemberRefused(await Run(MisExposed(Program("A(5)", "P, A(5)"), "F.P"), route), at: new SourceSpan(7, 11, 7, 12));

        // The sibling's own use of the member: the same refusal, at its own `G`.
        AssertOpenMemberRefused(await Run(MisExposed(Program("G(5)", "P"), "F.P"), route), at: new SourceSpan(8, 7, 8, 8));
    }

    /// <summary>
    /// THE NOTE IS MADE WHEREVER THE SELECTED MEMBER IS CONSUMED: the cell's computation reaches the
    /// <c>open</c>-provided <c>G</c> through another retained cell it reuses (the record is FORWARDED), a
    /// helper's body, a transparent alias's static step and, for the sibling, as a callback; and each call
    /// of <c>F</c> judges its own cell. The correctly classified programs keep their values; with <c>P</c>
    /// forced exported the warm reuse is the alias's refusal and the cold establishment the member's.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_AnOpenProvidedMember_IsRecordedWhereverItsSelectionIsConsumed(Route route)
    {
        var cases = new (string Decls, string Body, string Warm, string Cold, string WarmValue, string ColdValue, string Calls)[]
        {
            ("B = Cap(G(0)).Algorithm\n  A = Cap(B(0)).Algorithm", "A(5)", "B(5), A(5), P", "P, B(5), A(5)", "ok raw=S[6, 6, 6] n=1", "ok raw=S[6, 6, 6] n=1", "F(1)"),
            ("Mk(k) = Cap(G(k))\n  A = Mk(0).Algorithm", "A(5)", "A(5), P", "P, A(5)", "ok raw=S[6, 6] n=1", "ok raw=S[6, 6] n=1", "F(1)"),
            ("H = G\n  A = Cap(H(0)).Algorithm", "A(5)", "A(5), P", "P, A(5)", "ok raw=S[6, 6] n=1", "ok raw=S[6, 6] n=1", "F(1)"),
            ("A = Cap(G(0)).Algorithm", "[1, 2].map(A)[1]", "[1].map(A)[0], P", "P, [1].map(A)[0]", "ok raw=S[2, 3] n=1", "ok raw=S[3, 2] n=1", "F(1)"),
            ("A = Cap(G(0)).Algorithm", "A(5)", "A(5), P", "P, A(5)", "ok raw=S[S[6, 6], S[6, 6]] n=2", "ok raw=S[S[6, 6], S[6, 6]] n=2", "F(1), F(2)"),
        };
        foreach (var (decls, body, warm, cold, warmValue, coldValue, calls) in cases)
        {
            Assert.Equal(warmValue, await Observe(Parsed(OpenUse(decls, body, warm, calls)), route));
            Assert.Equal(coldValue, await Observe(Parsed(OpenUse(decls, body, cold, calls)), route));
            await AssertReuseRefused(MisExposed(OpenUse(decls, body, warm, calls), "F.P"), route);
            AssertOpenMemberRefused(await Run(MisExposed(OpenUse(decls, body, cold, calls), "F.P"), route));
        }
    }

    /// <summary>
    /// A CELL KNOWN TO DEPEND ON AN <c>open</c> ACCESS IS REFUSED BEFORE ITS CHANNEL RUNS, and the refusal
    /// keeps the order of effects. <c>Same(A, A)</c> warms the CALLABLE, whose computation selects the
    /// <c>open</c>-provided <c>Sel</c>; the sibling's VALUE request is refused before the VALUE channel runs
    /// its tick (zero ticks against one when correctly classified). With a tick BEFORE the access in the
    /// cell's own computation, the sibling that establishes the cell is refused at the access after that
    /// tick, exactly where its own evaluation of the row would be, and the warm reuse after the row's tick
    /// runs nothing more.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_AKnownOpenDependentCell_IsRefusedBeforeItsChannelRuns_InBothEffectOrders(Route route)
    {
        const string channels = """
            Cap(meta r) = r
            Effect(*xs) = tick()
            Same(f, f) = 0
            F(y) = {
              open Box
              Box = {
                public Sel(k) = if(true, Cap(Effect()), y + 0)
              }
              A = Sel(1).Algorithm
              P = A + 0
              Same(A, A), P
            }
            F(1)

            """;
        var correct = await RunWithBudget(Parsed(channels), route);
        Assert.Equal("ok raw=S[0, 1] n=1", AsyncEvaluationHarness.NeutralOf(correct.Result));
        Assert.Equal(1, correct.Budget.TickCount);
        var refused = await RunWithBudget(MisExposed(channels, "F.P"), route);
        var reuse = Assert.IsType<EvalError.LocalOnlyProperty>(refused.Result.Error.UnwrapContext());
        Assert.Equal("A", reuse.PropertyName);
        Assert.Equal(0, refused.Budget.TickCount);

        const string tickFirst = "Mk(k) = if(tick() > 0, Cap(G(k)), Cap(G(k)))\n  A = Mk(0).Algorithm";
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var control = await RunWithBudget(Parsed(OpenUse(tickFirst, "A(5)", rows)), route);
            Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(control.Result));
            Assert.Equal(1, control.Budget.TickCount);
        }

        var warm = await RunWithBudget(MisExposed(OpenUse(tickFirst, "A(5)", "A(5), P"), "F.P"), route);
        Assert.Equal("A", Assert.IsType<EvalError.LocalOnlyProperty>(warm.Result.Error.UnwrapContext()).PropertyName);
        Assert.Equal(1, warm.Budget.TickCount);

        var cold = await RunWithBudget(MisExposed(OpenUse(tickFirst, "A(5)", "P, A(5)"), "F.P"), route);
        AssertOpenMemberRefused(cold.Result);
        Assert.Equal(1, cold.Budget.TickCount);
    }

    /// <summary>
    /// A VALUE ACCESS THROUGH <c>open</c>: a lazy position of the cell reads the <c>open</c>-provided
    /// local-only <c>V</c>. The attached row's read records it, so the sibling's reuse is refused; with
    /// the sibling first, its own demand of the position is refused at the read with the open route's
    /// refusal, before the property read itself. The correctly classified program keeps its values.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_AnOpenProvidedValue_ReadInTheCellsComputation_IsRefusedInBothRowOrders(Route route)
    {
        const string valueRead = """
            Cap(meta r) = r
            F(y) = {
              open Box
              Box = {
                public V = if(true, 5, y + 0)
              }
              Mk(v) = {
                Z(*xs) = [1, 2].map{ n + V }
                Cap(Z())
              }
              A = Mk(5).Algorithm
              P = A[0] + 0
              ROWS
            }
            F(1)

            """;
        Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(valueRead.Replace("ROWS", "A[0], P", StringComparison.Ordinal)), route));
        Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(valueRead.Replace("ROWS", "P, A[0]", StringComparison.Ordinal)), route));
        await AssertReuseRefused(MisExposed(valueRead.Replace("ROWS", "A[0], P", StringComparison.Ordinal), "F.P"), route);
        AssertOpenMemberRefused(await Run(MisExposed(valueRead.Replace("ROWS", "P, A[0]", StringComparison.Ordinal), "F.P"), route), member: "V");
    }

    /// <summary>
    /// CONTROLS of the <c>open</c> route: an access the law admits through NO activation is no input — an
    /// EXPORTED member of a local-only provider (<c>Box</c> is local-only through <c>H</c>, <c>G</c> captures
    /// nothing) is shared with the exported sibling — the front end itself classifies <c>P</c> exported, so it
    /// runs detached — in both row orders, with the values, ticks and cells of the same program run without
    /// detachment; an ATTACHED caller uses its own activation (a correctly classified local-only sibling
    /// <c>Q</c> reads the cell in both orders); and a channel the program never runs consumes nothing — the
    /// cell's VALUE would read the <c>open</c>-provided <c>V</c>, but only its CALLABLE is used, so the falsely
    /// exported sibling is admitted.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenRouteControls_AreAdmitted(Route route)
    {
        const string exportedMember = """
            Cap(meta r) = r
            F(y) = {
              open Box
              Box = {
                public G(x) = x + 1
                public H = y + 0
              }
              A = Cap(G(0)).Algorithm
              P = A(5) + 0
              ROWS
            }
            F(1)

            """;
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var source = exportedMember.Replace("ROWS", rows, StringComparison.Ordinal);
            var program = ExportedAlready(source, "F.P", "F.Box.G");
            var detached = await RunWithBudget(program, route);
            (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) attached;
            using (DetachedEvaluationTestSeam.DisableDetachment())
                attached = await RunWithBudget(program, route);
            Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(detached.Result));
            Assert.Equal(AsyncEvaluationHarness.NeutralOf(attached.Result), AsyncEvaluationHarness.NeutralOf(detached.Result));
            Assert.Equal(attached.Budget.TickCount, detached.Budget.TickCount);
            Assert.Equal(attached.Budget.AliasBindingCells.AddedCount, detached.Budget.AliasBindingCells.AddedCount);

            var exportedProvider = ExportedAlready(source.Replace("public H = y + 0", "public H = 0", StringComparison.Ordinal),
                "F.Box", "F.Box.G", "F.P");
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(exportedProvider, route));
        }

        foreach (var rows in new[] { "A(5), Q", "Q, A(5)" })
            Assert.Equal("ok raw=S[6, 6] n=1",
                await Observe(Parsed(OpenUse("A = Cap(G(0)).Algorithm\n  Q = A(5) + 0", "A(5)", rows)), route));

        const string unusedChannel = """
            Cap(meta r) = r
            Same(f, f) = 0
            F(y) = {
              open Box
              Box = {
                public V = if(true, 5, y + 0)
              }
              Val(*xs) = V + 1
              A = Cap(Val()).Algorithm
              P = Same(A, A) + 0
              ROWS
            }
            F(1)

            """;
        foreach (var rows in new[] { "Same(A, A), P", "P, Same(A, A)" })
        {
            var program = unusedChannel.Replace("ROWS", rows, StringComparison.Ordinal);
            Assert.Equal("ok raw=S[0, 0] n=1", await Observe(Parsed(program), route));
            Assert.Equal("ok raw=S[0, 0] n=1", await Observe(MisExposed(program, "F.P"), route));
        }
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_ClassifyingAnUnusedAliasArgument_DoesNotConsumeItsOpenMember(Route route)
    {
        const string declarations = "H = G\n  Inc(n) = n + 1\n  Mk(f) = Cap(Inc(0))\n  A = Mk(H).Algorithm";
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var program = OpenUse(declarations, "A(5)", rows);
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(program), route));
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(MisExposed(program, "F.P"), route));
        }
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_PreparingAnUnevaluatedLoopRow_DoesNotConsumeItsOpenMember(Route route)
    {
        const string declarations = "Inc(n) = n + 1\n  Mk(n) = if(n == 0, Cap(Inc(0)), Cap(Inc(1)))\n  Step(n) = {\n    if = G\n    if(n), false\n  }\n  A = Mk(Step(0).while).Algorithm";
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var program = OpenUse(declarations, "A(5)", rows);
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(program), route));
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(MisExposed(program, "F.P"), route));
        }
    }

    /// <summary>
    /// THE OPEN-TARGET RULE OF R-1 (owner decision November 2026, Option C of
    /// <c>docs/design/r1-open-target-owner-decision-brief-2026-11.md</c>; formerly the pinned open-target
    /// qualification). The member steps of an <c>open</c> TARGET's path are judged when the level's opens are
    /// resolved, and the resolution keeps each admitted local-only step with the level's providers
    /// (<c>Evaluator.OpenTargetAdmission</c>; Lean <c>OpenAdmission</c>); the evaluation that CONSUMES a selection
    /// made through the level notes them before the provided member (<c>Evaluator.AdmitOpenAccess</c>; Lean
    /// <c>noteOpenAccess</c>). With <c>open Box.Sub</c>, where <c>Sub</c> is local-only through its output row and
    /// the selected <c>G</c> captures nothing, the falsely exported sibling is refused in BOTH row orders, as its own
    /// direct use of <c>G</c> is: the reuse of the warm cell with the alias's refusal, and, when its own evaluation
    /// establishes the cell, the step with the same <c>LocalOnlyProperty</c> its direct use reports — <c>Sub</c> of
    /// <c>Box</c> at the target, in the target's open frame. (Until this rule neither order was refused.) The
    /// correctly classified program keeps its values on every route.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_AnOpenTargetsLocalOnlyPathStep_IsRecordedInBothRowOrders(Route route)
    {
        const string dotted = """
            Cap(meta r) = r
            F(y) = {
              open Box.Sub
              Box = {
                public Sub = {
                  public G(x) = x + 1
                  y
                }
                0
              }
              A = Cap(G(0)).Algorithm
              P = BODY + 0
              ROWS
            }
            F(1)

            """;
        static string Dotted(string body, string rows)
            => dotted.Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);

        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
            Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(Dotted("A(5)", rows)), route));

        var step = new SourceSpan(3, 8, 3, 15);
        // The attached row first: the warm cell is known to depend on F's activation through the step.
        await AssertReuseRefused(MisExposed(Dotted("A(5)", "A(5), P"), "F.P"), route);
        // The sibling first: its detached evaluation establishes the cell, whose consumed selection notes the step.
        var cold = await Run(MisExposed(Dotted("A(5)", "P, A(5)"), "F.P"), route);
        AssertTargetStepRefused(cold, step);

        // The sibling's own use of the name: the same step, the same refusal, the same open frame.
        var direct = await Run(MisExposed(Dotted("G(5)", "P"), "F.P"), route);
        AssertTargetStepRefused(direct, step);
        AssertSameStepRefusal(direct, cold);
    }

    /// <summary>
    /// The cold refusal of an open-target admission is the refusal the reader's own use reports: the same
    /// <see cref="EvalError.LocalOnlyProperty"/> — receiver, member, exposure, required parameters and span — under
    /// the same open frame.
    /// </summary>
    private static void AssertSameStepRefusal(EvalResult<Evaluator.CountedResult> direct, EvalResult<Evaluator.CountedResult> cold)
    {
        var directStep = Assert.IsType<EvalError.LocalOnlyProperty>(direct.Error.UnwrapContext());
        var coldStep = Assert.IsType<EvalError.LocalOnlyProperty>(cold.Error.UnwrapContext());
        Assert.Equal((directStep.ObjectDesc, directStep.PropertyName, directStep.Exposure, directStep.Span),
            (coldStep.ObjectDesc, coldStep.PropertyName, coldStep.Exposure, coldStep.Span));
        Assert.Equal(directStep.RequiredParameters, coldStep.RequiredParameters);
        Assert.Equal(
            Assert.Single(Contexts(direct.Error).OfType<OpenResolutionContext>()),
            Assert.Single(Contexts(cold.Error).OfType<OpenResolutionContext>()));
    }

    // ── 5d. The open-target rule's witnesses (ledger R-1, owner decision November 2026, Option C) ──
    //
    // docs/design/r1-open-target-owner-decision-brief-2026-11.md. Each falsely exported reuse is refused in both
    // row orders — the warm reuse with the alias's refusal, the cold establishment with the target step's own
    // refusal, which equals the sibling's own direct use — and every correctly classified program, failure and
    // control keeps its outcome. HP-20h/i and HP-22a…s compare the same programs with Lean.

    /// <summary>
    /// The open-target family: <c>F</c> opens <c>TARGETS</c>; <c>Sub</c> of <c>Box</c> is local-only through its
    /// output row and offers <c>SUB</c>; <c>Other</c> is a self-contained provider offering <c>OTHER</c>;
    /// <c>DECLS</c> declares a reference to the target or a shadowing <c>G</c>; the alias cell's computation
    /// selects <c>G</c>, <c>P</c>'s body is <c>BODY</c> and the rows are <c>ROWS</c>.
    /// </summary>
    private const string OpenTargetFamily = """
        Cap(meta r) = r
        F(y) = {
          open TARGETS
          Box = {
            public Sub = {
              public SUB(x) = x + 1
              y
            }
            0
          }
          Other = { public OTHER(x) = x + 1 }
          DECLS
          A = Cap(G(0)).Algorithm
          P = BODY + 0
          ROWS
        }
        F(1)

        """;

    private static string OpenTarget(string targets, string sub, string other, string decls, string body, string rows)
        => OpenTargetFamily.Replace("TARGETS", targets, StringComparison.Ordinal).Replace("SUB", sub, StringComparison.Ordinal)
            .Replace("OTHER", other, StringComparison.Ordinal).Replace("DECLS", decls, StringComparison.Ordinal)
            .Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);

    /// <summary>The <c>open Box.Sub</c> member of the family with the cell declarations <paramref name="cell"/> in place of <c>A</c>'s.</summary>
    private static string OpenTargetCell(string cell, string body, string rows)
    {
        var program = OpenTarget("Box.Sub", "G", "K", "", body, rows);
        const string Cell = "  A = Cap(G(0)).Algorithm\n";
        Assert.Contains(Cell, program, StringComparison.Ordinal);
        return program.Replace(Cell, "  " + cell + "\n", StringComparison.Ordinal);
    }

    /// <summary>The refusal of the target's step: <c>Sub</c> of <c>Box</c>, at the written step <paramref name="at"/>.</summary>
    private static void AssertTargetStepRefused(EvalResult<Evaluator.CountedResult> result, SourceSpan at)
    {
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
        Assert.Equal(("Box", "Sub"), (refusal.ObjectDesc, refusal.PropertyName));
        Assert.Equal(at, refusal.Span);
    }

    /// <summary>
    /// The neutral outcome of <paramref name="program"/> on <paramref name="route"/> with the run's open-level
    /// counts: levels RESOLVED (<see cref="EvaluationObservations.OpenProviderLevelCount"/>), level CONSULTATIONS
    /// and consultations served by a level state's memoized providers (<c>Evaluator.ResolvedOpenLevel</c>).
    /// </summary>
    private static async Task<(string Outcome, long Resolved, long Consulted, long Reused)> ObserveOpenLevels(Expr program, Route route)
    {
        var observations = new EvaluationObservations();
        var (result, _) = await RunWithBudget(program, route, observations);
        return (AsyncEvaluationHarness.NeutralOf(result), observations.OpenProviderLevelCount,
            observations.OpenLevelConsultationCount, observations.OpenLevelReuseCount);
    }

    /// <summary>
    /// A correctly classified tree run detached and, for comparison, with detachment disabled: the same
    /// outcome, ticks and established alias cells.
    /// </summary>
    private static async Task<EvalResult<Evaluator.CountedResult>> CompareWithDetachmentDisabled(
        Expr program, Route route, bool expectCacheAccess = true)
    {
        var detached = await RunWithBudget(program, route, expectCacheAccess: expectCacheAccess);
        (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) attached;
        using (DetachedEvaluationTestSeam.DisableDetachment())
            attached = await RunWithBudget(program, route, expectCacheAccess: expectCacheAccess);
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(attached.Result), AsyncEvaluationHarness.NeutralOf(detached.Result));
        Assert.Equal(attached.Budget.TickCount, detached.Budget.TickCount);
        Assert.Equal(attached.Budget.AliasBindingCells.AddedCount, detached.Budget.AliasBindingCells.AddedCount);
        return detached.Result;
    }

    /// <summary>
    /// <paramref name="program"/> on <paramref name="route"/> with the run's open-level observations: the outcome, the
    /// level counts of <see cref="ObserveOpenLevels"/>, the target admissions the run's resolutions kept
    /// (<see cref="EvaluationObservations.OpenTargetAdmissionEntryCount"/>) and those noted on retained cells
    /// (<see cref="EvaluationObservations.OpenTargetAdmissionNoteCount"/>).
    /// </summary>
    private static async Task<(EvalResult<Evaluator.CountedResult> Result, (long Resolved, long Consulted, long Reused) Levels, long Admissions, long Notes)>
        RunObservingOpenLevels(Expr program, Route route, bool expectCacheAccess = true)
    {
        var observations = new EvaluationObservations();
        var (result, _) = await RunWithBudget(program, route, observations, expectCacheAccess);
        return (result, (observations.OpenProviderLevelCount, observations.OpenLevelConsultationCount, observations.OpenLevelReuseCount),
            observations.OpenTargetAdmissionEntryCount, observations.OpenTargetAdmissionNoteCount);
    }

    /// <summary>
    /// THE TARGET'S PATH, FROM A COLD AND A MEMOIZED LEVEL. The selected <c>G</c> captures nothing; the target's
    /// step <c>Sub</c> needs <c>F</c>'s activation, written as <c>open Box.Sub</c> or through the reference
    /// <c>L = Box.Sub</c> (whose path the open structure walks at the consulted level). COLD: no row reads
    /// through <c>F</c>'s opens before the cell is established, so the level is resolved while the cell is
    /// established — by the supply-time classification of the callee <c>G</c>, a raw read with the input record
    /// removed, which notes nothing — and the consuming projection reads the memoized providers WITH their
    /// admission: one resolution, two consultations, one reuse, one admission kept and one noted, on every route.
    /// MEMOIZED: the row reads <c>G(1)</c> first, outside every retained computation (noting nothing), so every
    /// consultation of the cell's computation reuses the level state: one resolution, three consultations, two
    /// reuses, still one admission noted. (Lean resolves the level on every lookup and returns the same admission.)
    /// Either way the falsely exported sibling is refused in both row orders — the warm reuse with the alias's
    /// refusal, the cold establishment at the step with the refusal its own direct use reports.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetDecision_TheTargetsPathStep_IsRecordedFromAColdOrAMemoizedLevel(Route route)
    {
        var shapes = new (string Targets, string Decls, SourceSpan Step)[]
        {
            ("Box.Sub", "", new SourceSpan(3, 8, 3, 15)),
            ("L", "L = Box.Sub", new SourceSpan(12, 7, 12, 14)),
        };
        foreach (var (targets, decls, step) in shapes)
        {
            string Program(string body, string rows) => OpenTarget(targets, "G", "K", decls, body, rows);

            foreach (var (attached, sibling, value, levels) in new[]
            {
                ("A(5), P", "P, A(5)", "ok raw=S[6, 6] n=1", (1L, 2L, 1L)),
                ("G(1), A(5), P", "G(1), P, A(5)", "ok raw=S[2, 6, 6] n=1", (1L, 3L, 2L)),
            })
            {
                foreach (var rows in new[] { attached, sibling })
                {
                    var classified = await RunObservingOpenLevels(Parsed(Program("A(5)", rows)), route);
                    Assert.Equal((value, levels, 1L, 1L),
                        (AsyncEvaluationHarness.NeutralOf(classified.Result), classified.Levels, classified.Admissions, classified.Notes));
                }

                // The attached read first: the reuse is refused before the channel runs.
                var warm = await RunObservingOpenLevels(MisExposed(Program("A(5)", attached), "F.P"), route);
                AssertReuseRefusal(warm.Result);
                Assert.Equal((levels, 1L, 1L), (warm.Levels, warm.Admissions, warm.Notes));

                // The sibling first: its own evaluation establishes the cell, and the noted step is refused there.
                var cold = await RunObservingOpenLevels(MisExposed(Program("A(5)", sibling), "F.P"), route);
                AssertTargetStepRefused(cold.Result, step);
                Assert.Equal((levels, 1L, 1L), (cold.Levels, cold.Admissions, cold.Notes));

                var direct = await RunObservingOpenLevels(MisExposed(Program("G(5)", sibling.Replace("A(5)", "0", StringComparison.Ordinal)), "F.P"), route);
                AssertTargetStepRefused(direct.Result, step);
                AssertSameStepRefusal(direct.Result, cold.Result);
                // A use outside every retained computation notes nothing.
                Assert.Equal(0L, direct.Notes);
            }
        }
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_SpanlessTargetStep_UsesTheSameEnclosingSpanAsDirectResolution(Route route)
    {
        foreach (var target in new[] { "L", "L.Bin", "Box.Sub.Bin" })
        {
            var direct = await Run(Tree("G(5)"), route);
            var cold = await Run(Tree("A(5)"), route);
            // open L positions its reference walk at L. With L.Bin the receiver L does the same.
            // A spanless dotted prefix instead inherits the enclosing Box.Sub.Bin step.
            var expected = new SourceSpan(3, 8, 3, target == "Box.Sub.Bin" ? 19 : 9);
            AssertTargetStepRefused(direct, expected);
            AssertSameStepRefusal(direct, cold);

            Expr Tree(string body)
            {
                var source = OpenTarget(target, "G", "K", "L = Box.Sub", body, "P, A(5)");
                if (target != "L")
                    source = source.Replace("public G(x) = x + 1", "public Bin = { public G(x) = x + 1 }", StringComparison.Ordinal);
                var root = Assert.IsType<Algorithm.User>(Export(SourceProvenance.ParseValid(source).Root, ["F", "P"], 0));
                var f = Assert.IsType<Algorithm.User>(Assert.Single(root.Properties, p => p.Name == "F").Value);
                if (target == "Box.Sub.Bin")
                {
                    var outer = Assert.IsType<Expr.DotCall>(Assert.Single(f.Opens));
                    f = f with { Opens = [outer with { Target = outer.Target with { Span = null } }] };
                }
                else
                {
                    var reference = Assert.IsType<Algorithm.Alias>(Assert.Single(f.Properties, p => p.Name == "L").Value);
                    reference = reference with { Target = reference.Target with { Span = null } };
                    f = f with { Properties = f.Properties.Select(p => p.Name == "L" ? p with { Value = reference } : p).ToArray() };
                }
                return new Expr.AlgorithmExpr(root with
                {
                    Properties = root.Properties.Select(p => p.Name == "F" ? p with { Value = f } : p).ToArray(),
                });
            }
        }
    }

    /// <summary>The detached reuse refusal of the alias <paramref name="alias"/> (<see cref="AssertReuseRefused"/>).</summary>
    private static void AssertReuseRefusal(EvalResult<Evaluator.CountedResult> result, string alias = "A")
    {
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
        Assert.Equal((alias, "an enclosing call", LocalOnlyPropertyReason.NamedAliasReuse),
            (refusal.PropertyName, refusal.ObjectDesc, refusal.Reason));
    }

    /// <summary>
    /// EVERY TARGET OF A CONSULTED LEVEL IS AN INPUT OF THE SELECTION. A level's opens are resolved fail-fast, all
    /// of them, before any name is selected: <c>G</c> comes from the self-contained <c>Other</c>, yet with
    /// <c>open Box.Sub, Other</c> (or <c>open Other, Box.Sub</c>) the sibling's own direct use is refused at
    /// <c>Sub</c>, a target that offers no <c>G</c>; so it is at a level the lookup CONSULTS without deciding
    /// it (<c>F</c>'s <c>open Box.Sub</c>, where the root's <c>open Other</c> provides <c>G</c>: two levels
    /// resolved, and the non-deciding level's admission carried to the selection). So the reuse is refused in both
    /// row orders, the cold establishment at that unrelated step. A target that can NEVER pass — a step capturing a
    /// parameter of <c>Lib(p)</c>, which no chain activates — fails every lookup through its level, so the cell's
    /// computation fails whoever reads it, with no admission noted: the front end charges nothing for it, <c>P</c>
    /// is genuinely exported, and the failure is the same with detachment disabled. (Since Option B, 2026-12-09, the
    /// front end refuses that source before it runs, the open target being a never-passing read; its tree is the
    /// host tree this pin keeps.)
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetDecision_EveryTargetOfAConsultedLevel_IsAnInputOfTheSelection(Route route)
    {
        foreach (var (targets, step) in new[] { ("Box.Sub, Other", new SourceSpan(3, 8, 3, 15)), ("Other, Box.Sub", new SourceSpan(3, 15, 3, 22)) })
        {
            string Program(string body, string rows) => OpenTarget(targets, "H", "G", "", body, rows);
            foreach (var rows in new[] { "A(5), P", "P, A(5)" })
                Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(Program("A(5)", rows)), route));

            await AssertReuseRefused(MisExposed(Program("A(5)", "A(5), P"), "F.P"), route);
            var cold = await Run(MisExposed(Program("A(5)", "P, A(5)"), "F.P"), route);
            AssertTargetStepRefused(cold, step);

            var direct = await Run(MisExposed(Program("G(5)", "P"), "F.P"), route);
            AssertTargetStepRefused(direct, step);
            AssertSameStepRefusal(direct, cold);
        }

        const string enclosing = """
            open Other
            Cap(meta r) = r
            Other = { public G(x) = x + 1 }
            F(y) = {
              open Box.Sub
              Box = {
                public Sub = {
                  public H(x) = x
                  y
                }
                0
              }
              A = Cap(G(0)).Algorithm
              P = BODY + 0
              ROWS
            }
            F(1)

            """;
        static string Enclosing(string body, string rows)
            => enclosing.Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var classified = await RunObservingOpenLevels(Parsed(Enclosing("A(5)", rows)), route);
            Assert.Equal(("ok raw=S[6, 6] n=1", (2L, 4L, 2L), 1L, 1L),
                (AsyncEvaluationHarness.NeutralOf(classified.Result), classified.Levels, classified.Admissions, classified.Notes));
        }

        // The consulted, non-deciding level's admission is carried to the root level's selection.
        var enclosingWarm = await RunObservingOpenLevels(MisExposed(Enclosing("A(5)", "A(5), P"), "F.P"), route);
        AssertReuseRefusal(enclosingWarm.Result);
        Assert.Equal(((2L, 4L, 2L), 1L, 1L), (enclosingWarm.Levels, enclosingWarm.Admissions, enclosingWarm.Notes));
        var enclosingCold = await RunObservingOpenLevels(MisExposed(Enclosing("A(5)", "P, A(5)"), "F.P"), route);
        AssertTargetStepRefused(enclosingCold.Result, new SourceSpan(5, 8, 5, 15));
        Assert.Equal(((2L, 4L, 2L), 1L, 1L), (enclosingCold.Levels, enclosingCold.Admissions, enclosingCold.Notes));

        var enclosingDirect = await Run(MisExposed(Enclosing("G(5)", "P"), "F.P"), route);
        AssertTargetStepRefused(enclosingDirect, new SourceSpan(5, 8, 5, 15));
        AssertSameStepRefusal(enclosingDirect, enclosingCold.Result);

        const string failing = """
            Cap(meta r) = r
            F(y) = {
              open Other, Lib.Inner
              Lib(p) = {
                public Inner = {
                  public Z = 1
                  p
                }
                p
              }
              Other = { public G(x) = x + 1 }
              A = Cap(G(0)).Algorithm
              P = A(5) + 0
              ROWS
            }
            F(1)

            """;
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var program = ExportedAlready(failing.Replace("ROWS", rows, StringComparison.Ordinal), "F.P", "F.A");
            // An A-first failure happens before the first property cache access.
            var result = await CompareWithDetachmentDisabled(program, route, expectCacheAccess: rows == "P, A(5)");
            Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
            Assert.Equal(("Lib", "Inner"), (refusal.ObjectDesc, refusal.PropertyName));

            // A failed resolution keeps no admission, and a failed lookup notes none.
            var observed = await RunObservingOpenLevels(program, route, expectCacheAccess: rows == "P, A(5)");
            Assert.Equal(AsyncEvaluationHarness.NeutralOf(result), AsyncEvaluationHarness.NeutralOf(observed.Result));
            Assert.Equal((0L, 0L), (observed.Admissions, observed.Notes));
        }
    }

    /// <summary>
    /// A HOST TREE in which two providers of <c>F</c>'s level offer <c>G</c>: the clean parse of the family
    /// with <c>Other</c> offering <c>K</c>, renamed <c>G</c> afterwards (the front end refuses the written
    /// ambiguity statically, so only a host hands the evaluators this tree), with each property of
    /// <paramref name="exported"/> forced exported as by <see cref="MisExposed"/>.
    /// </summary>
    private static Expr AmbiguousOpenTree(string body, string rows, params string[] exported)
    {
        Algorithm root = SourceProvenance.ParseValid(OpenTarget("Box.Sub, Other", "G", "K", "", body, rows)).Root;
        root = Renamed(root, ["F", "Other", "K"], 0, "G");
        foreach (var path in exported)
            root = Export(root, path.Split('.'), 0);
        return new Expr.AlgorithmExpr(root);
    }

    private static Algorithm Renamed(Algorithm algorithm, string[] path, int depth, string name)
    {
        var owner = Assert.IsType<Algorithm.User>(algorithm);
        var properties = owner.Properties.ToList();
        var index = properties.FindIndex(property => property.Name == path[depth]);
        Assert.True(index >= 0, $"No property '{path[depth]}' on the path {string.Join('.', path)}.");
        properties[index] = depth < path.Length - 1
            ? properties[index] with { Value = Renamed(properties[index].Value, path, depth + 1, name) }
            : properties[index] with { Name = name };
        return owner with { Properties = properties };
    }

    /// <summary>
    /// LEXICAL SHADOWING AND AMBIGUITY. A name the owner walk finds consults no open: with <c>F</c>'s own
    /// <c>G</c> shadowing the one <c>open Box.Sub</c> offers, no open level is consulted at all, the front end
    /// classifies <c>P</c> exported, and the genuinely detached sibling shares the cell exactly as without
    /// detachment. An AMBIGUITY at the deciding level fails the lookup: on a host tree where <c>Sub</c> and
    /// <c>Other</c> both offer <c>G</c>, every row order gives <c>AmbiguousOpen</c> naming both providers, with
    /// <c>P</c> local-only or falsely exported — the cell's computation resolves both targets and then finds two
    /// offers — while the falsely exported sibling's own direct use is refused at <c>Sub</c>: its detached
    /// resolution fails before any offer is counted (attached, the direct use is the same ambiguity).
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetDecision_ShadowingConsultsNoOpen_AndAnAmbiguityFailsTheLookup(Route route)
    {
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var shadowed = ExportedAlready(OpenTarget("Box.Sub", "G", "K", "G(x) = x + 1", "A(5)", rows), "F.P", "F.A");
            Assert.Equal(("ok raw=S[6, 6] n=1", 0L, 0L, 0L), await ObserveOpenLevels(shadowed, route));
            Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(await CompareWithDetachmentDisabled(shadowed, route)));

            foreach (var program in new[] { AmbiguousOpenTree("A(5)", rows), AmbiguousOpenTree("A(5)", rows, "F.P") })
            {
                var (result, _, admissions, notes) = await RunObservingOpenLevels(program, route, expectCacheAccess: rows == "P, A(5)");
                Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
                var ambiguity = Assert.IsType<EvalError.AmbiguousOpen>(result.Error.UnwrapContext());
                Assert.Equal("G", ambiguity.Name);
                Assert.Equal(new[] { "Box.Sub", "Other" }, ambiguity.Providers);
                // The level resolved and kept its admission, but a failed selection notes none (rule C, not C2).
                Assert.Equal((1L, 0L), (admissions, notes));
            }
        }

        AssertTargetStepRefused(await Run(AmbiguousOpenTree("G(5)", "P", "F.P"), route), new SourceSpan(3, 8, 3, 15));
        var attached = await Run(AmbiguousOpenTree("G(5)", "P"), route);
        Assert.IsType<EvalError.AmbiguousOpen>(attached.Error.UnwrapContext());
    }

    /// <summary>
    /// GENUINE CONTROLS: trees the front end classifies itself, which every candidate rule keeps. DETACHED: an
    /// EXPORTED target step (<c>Sub</c> captures nothing, though <c>Box</c> is local-only through <c>H</c>),
    /// written as <c>open Box.Sub</c> or through <c>L = Box.Sub</c>, is admitted through no activation, so the
    /// front end classifies <c>P</c> exported and the detached sibling shares the cell exactly as without
    /// detachment; so it does when a NEARER level decides the name (<c>Mk</c>'s own <c>open Other</c>) and
    /// <c>F</c>'s local-only target is never consulted (one level resolved). ATTACHED: a correctly classified
    /// local-only sibling <c>Q</c> reads the cell with its own activation in both row orders, through the
    /// target's step, the reference and an unrelated sibling target.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetDecision_GenuineControls_AreAdmitted(Route route)
    {
        const string exportedStep = """
            Cap(meta r) = r
            F(y) = {
              open TARGETS
              Box = {
                public Sub = { public G(x) = x + 1 }
                public H = y + 0
              }
              DECLS
              A = Cap(G(0)).Algorithm
              P = A(5) + 0
              ROWS
            }
            F(1)

            """;
        const string nearer = """
            Cap(meta r) = r
            F(y) = {
              open Box.Sub
              Box = {
                public Sub = {
                  public G(x) = x + 1
                  y
                }
                0
              }
              Other = { public G(x) = x + 1 }
              Mk(k) = {
                open Other
                Cap(G(k))
              }
              A = Mk(0).Algorithm
              P = A(5) + 0
              ROWS
            }
            F(1)

            """;
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var sources = new[]
            {
                exportedStep.Replace("TARGETS", "Box.Sub", StringComparison.Ordinal).Replace("DECLS", "", StringComparison.Ordinal),
                exportedStep.Replace("TARGETS", "L", StringComparison.Ordinal).Replace("DECLS", "L = Box.Sub", StringComparison.Ordinal),
                nearer,
            };
            foreach (var source in sources)
            {
                var program = ExportedAlready(source.Replace("ROWS", rows, StringComparison.Ordinal), "F.P", "F.A");
                // An exported step, or a level never consulted, admits nothing.
                var observed = await RunObservingOpenLevels(program, route);
                Assert.Equal(("ok raw=S[6, 6] n=1", (1L, 2L, 1L), 0L, 0L),
                    (AsyncEvaluationHarness.NeutralOf(observed.Result), observed.Levels, observed.Admissions, observed.Notes));
                Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(await CompareWithDetachmentDisabled(program, route)));
            }
        }

        var attachedShapes = new (string Targets, string Sub, string Other, string Decls)[]
        {
            ("Box.Sub", "G", "K", "Q = A(5) + 0"),
            ("L", "G", "K", "L = Box.Sub\n  Q = A(5) + 0"),
            ("Box.Sub, Other", "H", "G", "Q = A(5) + 0"),
        };
        foreach (var (targets, sub, other, decls) in attachedShapes)
        {
            foreach (var rows in new[] { "A(5), Q", "Q, A(5)" })
            {
                var source = OpenTarget(targets, sub, other, decls, "A(5)", rows);
                var program = ClassifiedWithExposure(source, PropertyExposure.LocalOnlyCapturedAncestorParameters, "F.Q");
                Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(await CompareWithDetachmentDisabled(program, route)));
                // The attached reader's cell records the step it consumed, and its own reuse is admitted.
                var observed = await RunObservingOpenLevels(program, route);
                Assert.Equal(("ok raw=S[6, 6] n=1", 1L, 1L), (AsyncEvaluationHarness.NeutralOf(observed.Result), observed.Admissions, observed.Notes));
            }
        }
    }

    /// <summary>
    /// THE ADMISSIONS ARE NOTED ONLY WHERE A SELECTION IS CONSUMED (negative controls). The cell's computation
    /// CLASSIFIES an unused argument <c>H</c> — a reference to the <c>G</c> that <c>open Box.Sub</c> provides — by a
    /// raw re-read (the supply-time classification), and never consumes it; a loop row a false flag skips is
    /// prepared, not evaluated. Neither notes the step's admission, so the falsely exported sibling shares the cell
    /// in both row orders, and the correctly classified programs keep their values.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetRule_RawReReadsAndSkippedRows_NoteNoAdmission(Route route)
    {
        var shapes = new[]
        {
            "H = G\n  Inc(n) = n + 1\n  Mk(f) = Cap(Inc(0))\n  A = Mk(H).Algorithm",
            "Inc(n) = n + 1\n  Mk(n) = if(n == 0, Cap(Inc(0)), Cap(Inc(1)))\n  Step(n) = {\n    if = G\n    if(n), false\n  }\n  A = Mk(Step(0).while).Algorithm",
        };
        foreach (var decls in shapes)
        {
            foreach (var rows in new[] { "A(5), P", "P, A(5)" })
            {
                var program = OpenTargetCell(decls, "A(5)", rows);
                Assert.Equal("ok raw=S[6, 6] n=1", await Observe(Parsed(program), route));
                var observed = await RunObservingOpenLevels(MisExposed(program, "F.P"), route);
                Assert.Equal(("ok raw=S[6, 6] n=1", 0L), (AsyncEvaluationHarness.NeutralOf(observed.Result), observed.Notes));
            }
        }
    }

    /// <summary>
    /// TWO WRITTEN TARGETS OF ONE PROVIDER KEEP THE ADMISSIONS OF BOTH WALKS. <c>open Box.Sub, L</c> with
    /// <c>L = Box.Sub</c> is one provider (Q-19 D-I), but each target's walk checked the step: the level keeps two
    /// admissions, gathered before the providers are counted (Lean <c>resolveAllOpens</c>). <c>open L, M</c> with
    /// <c>M = L</c> crosses <c>L</c>'s path twice; the second crossing jumps to the walk's remembered end, which adds
    /// the admission that walk collected again. A repeated written key makes one walk. The first admission decides the
    /// cold refusal: the first target's step.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetRule_EveryWalkOfOneProvider_KeepsItsAdmissions(Route route)
    {
        var shapes = new (string Targets, string Decls, long Admissions, SourceSpan Step)[]
        {
            ("Box.Sub, L", "L = Box.Sub", 2, new SourceSpan(3, 8, 3, 15)),
            ("L, Box.Sub", "L = Box.Sub", 2, new SourceSpan(12, 7, 12, 14)),
            ("L, M", "L = Box.Sub\n  M = L", 2, new SourceSpan(12, 7, 12, 14)),
            ("Box.Sub, Box.Sub", "", 1, new SourceSpan(3, 8, 3, 15)),
        };
        foreach (var (targets, decls, admissions, step) in shapes)
        {
            string Program(string rows) => OpenTarget(targets, "G", "K", decls, "A(5)", rows);
            foreach (var rows in new[] { "A(5), P", "P, A(5)" })
            {
                var classified = await RunObservingOpenLevels(Parsed(Program(rows)), route);
                Assert.Equal(("ok raw=S[6, 6] n=1", admissions, admissions),
                    (AsyncEvaluationHarness.NeutralOf(classified.Result), classified.Admissions, classified.Notes));
            }

            await AssertReuseRefused(MisExposed(Program("A(5), P"), "F.P"), route);
            AssertTargetStepRefused(await Run(MisExposed(Program("P, A(5)"), "F.P"), route), step);
        }
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_SharedReferencePaths_KeepOneRangeAndReplayEveryAdmittedStep(Route route)
    {
        var source = OpenTarget("L, M, N", "G", "K", "L = Box.Sub.Bin\n  M = L\n  N = L", "A(5)", "A(5), P")
            .Replace("public G(x) = x + 1", "public Bin = {\n        public G(x) = x + 1\n        y\n      }", StringComparison.Ordinal);
        var observed = await RunObservingOpenLevels(Parsed(source), route);
        Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(observed.Result));
        // Two steps in L, one reference to that range in each remaining target.
        Assert.Equal((4L, 6L), (observed.Admissions, observed.Notes));

        var nested = OpenTarget("L, M, N, Other", "H", "G", "L = Box.Sub.Bin\n  M = L.Next\n  N = M", "A(5)", "A(5), P")
            .Replace("public H(x) = x + 1", "public Bin = {\n        public Next = { y }\n        y\n      }", StringComparison.Ordinal);
        var nestedResult = await RunObservingOpenLevels(Parsed(nested), route);
        Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(nestedResult.Result));
        // M reuses L before admitting Next. N reuses M, including the nested range and its continuation.
        Assert.Equal((5L, 8L), (nestedResult.Admissions, nestedResult.Notes));
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_SelectionsKeepEveryInterveningLevelsAdmissions(Route route)
    {
        const string source = """
            open Other
            Other = { public G(x) = x + 1 }
            Cap(meta r) = r
            Outer(y) = {
              open Box.Sub
              Box = { public Sub = { y } }
              Inner(z) = {
                open Lib.Sub
                Lib = { public Sub = { z } }
                A = Cap(G(0)).Algorithm
                P = A(5) + 0
                A(5), P
              }
              Inner(2)
            }
            Outer(1)
            """;
        var observed = await RunObservingOpenLevels(Parsed(source), route);
        Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(observed.Result));
        Assert.Equal((2L, 2L), (observed.Admissions, observed.Notes));
    }

    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_UnknownNameAfterAConsultedLevel_RecordsNoAdmission(Route route)
    {
        var root = SourceProvenance.ParseValid(OpenTarget("Box.Sub, Other", "H", "G", "", "A(5)", "P, A(5)")).Root;
        var host = Renamed(root, ["F", "Other", "G"], 0, "K");
        var observed = await RunObservingOpenLevels(new Expr.AlgorithmExpr(host), route);
        Assert.Equal("G", Assert.IsType<EvalError.UnknownName>(observed.Result.Error.UnwrapContext()).Name);
        Assert.Equal((1L, 0L), (observed.Admissions, observed.Notes));
    }

    /// <summary>
    /// THE CONSUMED SELECTION'S EVIDENCE, OBSERVED (ledger R-1; <see cref="OpenSelectionObservations"/>, compared with Lean
    /// by the host-parent differential's <c>openConsumptions</c> guards). On every route the consumption of <c>G</c> inside
    /// <c>A</c>'s retained cell — the projection of the supplied name <c>G</c> — carries the same ordered evidence from a
    /// COLD level (the cell's own supply-time classification resolved it) and a MEMOIZED one (the row's <c>G(1)</c> did),
    /// read from the level state either way: no level is resolved by the consuming lookup itself, one is reused. The
    /// three ways a level state hands out its selection agree too — the provider's own (the head level decides), the
    /// combined one (an enclosing level decides after the head level's admissions) and a fresh one (two consulted levels
    /// before the deciding one), each consumed lookup reusing every level it consults. The production replay notes the
    /// whole evidence, in order. A shadowing declaration and a target that can never pass consume nothing, and so does a
    /// use outside every retained cell's computation.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_ConsumedSelections_CarryTheSameOrderedEvidenceFromEveryLevelState(Route route)
    {
        foreach (var (targets, decls, step) in new[] { ("Box.Sub", "", "Box.Sub:Box.Sub"), ("L", "L = Box.Sub", "L:Box.Sub") })
        {
            var cold = Assert.Single(await ObserveConsumedSelections(Parsed(OpenTarget(targets, "G", "K", decls, "A(5)", "A(5), P")), route));
            var memoized = Assert.Single(await ObserveConsumedSelections(Parsed(OpenTarget(targets, "G", "K", decls, "A(5)", "G(1), A(5), P")), route));
            foreach (var consumption in new[] { cold, memoized })
            {
                Assert.Equal((OpenSelectionSite.SuppliedName, "A", "G", targets, (long?)0, (long?)1),
                    (consumption.Site, consumption.Record, consumption.Name, consumption.Provider, consumption.LevelsResolved, consumption.LevelsReused));
                Assert.Equal(new[] { $"{step}[captured(y)]" }, consumption.Steps.Select(s => $"{s.Frame}:{s.Receiver}.{s.Member}[captured({string.Join(",", s.Required)})]"));
                Assert.Equal(consumption.Steps, consumption.Noted);
            }

            Assert.Equal(cold.Steps, memoized.Steps);
        }

        // The head level decides (the provider's own selection), an enclosing level decides after the head level's
        // admission (the combined selection), two consulted levels precede the deciding one (a fresh selection).
        var enclosing = """
            open Other
            Cap(meta r) = r
            Other = { public G(x) = x + 1 }
            F(y) = {
              open Box.Sub
              Box = {
                public Sub = {
                  public H(x) = x
                  y
                }
                0
              }
              A = Cap(G(0)).Algorithm
              P = A(5) + 0
              A(5), P
            }
            F(1)
            """;
        var intervening = """
            open Other
            Other = { public G(x) = x + 1 }
            Cap(meta r) = r
            Outer(y) = {
              open Box.Sub
              Box = { public Sub = { y } }
              Inner(z) = {
                open Lib.Sub
                Lib = { public Sub = { z } }
                A = Cap(G(0)).Algorithm
                P = A(5) + 0
                A(5), P
              }
              Inner(2)
            }
            Outer(1)
            """;
        foreach (var (source, provider, steps, reused) in new[]
        {
            (OpenTarget("Box.Sub", "G", "K", "", "A(5)", "A(5), P"), "Box.Sub", new[] { "Box.Sub:Box.Sub" }, 1L),
            (enclosing, "Other", new[] { "Box.Sub:Box.Sub" }, 2L),
            (intervening, "Other", new[] { "Lib.Sub:Lib.Sub", "Box.Sub:Box.Sub" }, 3L),
        })
        {
            var consumption = Assert.Single(await ObserveConsumedSelections(Parsed(source), route));
            Assert.Equal((provider, (long?)0, (long?)reused), (consumption.Provider, consumption.LevelsResolved, consumption.LevelsReused));
            Assert.Equal(steps, consumption.Steps.Select(s => $"{s.Frame}:{s.Receiver}.{s.Member}"));
            Assert.Equal(consumption.Steps, consumption.Noted);
        }

        // The inner level's step reads the later activation (Inner's z), the outer level's the earlier one (Outer's y).
        var levels = Assert.Single(await ObserveConsumedSelections(Parsed(intervening), route));
        Assert.True(levels.Steps[0].Serials.Single() > levels.Steps[1].Serials.Single());

        // HP-22v puts the deciding level on a host parent. This lookup actually resolves one level while consuming
        // G. Its two memoized levels carry exactly the steps of the all-memoized lookup above.
        var host = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-22v");
        var fresh = Assert.Single(await ObserveConsumedSelections(host.Program, route));
        Assert.Equal(("Other", (long?)1, (long?)2), (fresh.Provider, fresh.LevelsResolved, fresh.LevelsReused));
        Assert.Equal(levels.Steps.Select(step => OpenConsumptionTrace.RenderStep(step, OpenConsumptionTrace.Ranks([levels]))),
            fresh.Noted.Select(step => OpenConsumptionTrace.RenderStep(step, OpenConsumptionTrace.Ranks([fresh]))));

        // Nothing is consumed through an open: F's own G shadows it; the cell's lookup fails at a target that can never
        // pass; the use is no retained cell's computation.
        foreach (var source in new[]
        {
            OpenTarget("Box.Sub", "G", "K", "G(x) = x + 1", "A(5)", "A(5), P"),
            "Cap(meta r) = r\nF(y) = {\n  open Other, Lib.Inner\n  Lib(p) = {\n    public Inner = {\n      public Z = 1\n      p\n    }\n    p\n  }\n  Other = { public G(x) = x + 1 }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n",
            OpenTarget("Box.Sub", "G", "K", "", "G(5)", "P"),
        })
        {
            Assert.Empty(await ObserveConsumedSelections(HostParsed(source), route));
        }
    }

    /// <summary>
    /// THE LINK RECEIVER'S CALLEE ON EVERY ROUTE (ledger R-1, <see cref="OpenSelectionSite.LinkReceiverCallee"/>; compared
    /// with Lean by the host-parent differential's <c>openReceiverConsumptions</c> guards). The receiver <c>Mk(0)</c> of
    /// <c>A = Mk(0).Algorithm</c> (HP-24a/b) selects <c>Mk</c> through <c>open Box.Sub</c> from a COLD level (the receiver's
    /// own lookup resolves it) and a MEMOIZED one (the row's <c>H(1)</c> did): the same evidence, noted whole. HP-24d's
    /// receivers consume in the order their computations began — <c>Mk2</c>'s first, each at a later receiver ordinal —
    /// with their own consulted levels, and HP-24e's receiver selects HP-20f's <c>Sel</c> on the success path.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_LinkReceiverCallees_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute(Route route)
    {
        static Expr Program(string id) => HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id).Program;
        static string Steps(ObservedOpenSelection consumption) => string.Join(";", consumption.Steps.Select(s => $"{s.Frame}:{s.Receiver}.{s.Member}"));
        foreach (var (id, resolved, reused) in new[] { ("HP-24a", 1L, 0L), ("HP-24b", 0L, 1L) })
        {
            var consumption = Assert.Single(await ObserveConsumedSelections(Program(id), route));
            Assert.Equal((OpenSelectionSite.LinkReceiverCallee, "A", "Mk", "Box.Sub", (long?)resolved, (long?)reused, "Box.Sub:Box.Sub"),
                (consumption.Site, consumption.Record, consumption.Name, consumption.Provider, consumption.LevelsResolved,
                    consumption.LevelsReused, Steps(consumption)));
            Assert.Equal(consumption.Steps, consumption.Noted);
        }

        var two = await ObserveConsumedSelections(Program("HP-24d"), route);
        Assert.Equal([("Mk2", "Lib.Inner", "Lib.Inner:Lib.Inner"), ("Mk", "Box.Sub", "Lib.Inner:Lib.Inner;Box.Sub:Box.Sub")],
            two.Select(c => (c.Name, c.Provider, Steps(c))));
        Assert.All(two, c => Assert.Equal(OpenSelectionSite.LinkReceiverCallee, c.Site));
        Assert.All(two, c => Assert.Equal(c.Steps, c.Noted));
        Assert.True(two[0].Receiver < two[1].Receiver);
        Assert.Equal(two[0].Steps[0].Serials, two[1].Steps[0].Serials);
        Assert.True(two[1].Steps[0].Serials.Single() > two[1].Steps[1].Serials.Single());

        var effect = Assert.Single(await ObserveConsumedSelections(Program("HP-24e"), route));
        Assert.Equal((OpenSelectionSite.LinkReceiverCallee, "A", "Sel", "Box", ""), (effect.Site, effect.Record, effect.Name, effect.Provider, Steps(effect)));
    }

    /// <summary>
    /// THE PLANNED INVOCATION'S RECEIVER AND THE DOTTED RECEIVER'S HEAD ON EVERY ROUTE (ledger R-1,
    /// <see cref="OpenSelectionSite.InvocationReceiver"/> and <see cref="OpenSelectionSite.ReceiverHead"/>; compared with Lean
    /// by the host-parent differential's <c>openInvocationReceiverConsumptions</c> and <c>openReceiverHeadConsumptions</c>
    /// guards). A planned invocation's receiver <c>Mk(k)</c> selects <c>Mk</c> through <c>open Box.Sub</c> whichever reader
    /// establishes its one receiver cell — the plan's VALUE in dot and call form (HP-24g/h), its callee link's CALLABLE
    /// (HP-24i), two invocations of one plan (HP-24m) — from a cold level, and from a memoized one (HP-24n). HP-24k's
    /// receivers consume in the order their reads began, <c>Mk2</c>'s first; HP-24l's four receivers keep their four
    /// lookups, two per activation. A dotted receiver's route resolves its head <c>Box</c> through <c>open Lib.Sub</c>
    /// once per receiver, and its member route's execution resolves it again at once (HP-24o; ledger R-1, the held member
    /// call), and HP-24q's heads consume in their receivers' order, <c>Kit</c>'s first. Since December
    /// 2026 the further shapes (HP-26) on every route too: a head reached through argumentless edges (<c>Lib.Box.Mk(0)</c>,
    /// HP-26a/c), a dotted-call receiver looked up once inside its dot carrier (HP-26e/g), a name receiver looked up twice
    /// under one ordinal after its route's own lookup at the plain route-head site (HP-26i/k), and an early route whose late
    /// execution selects the held member again and is refused at its step (HP-25a: the route's lookup, then the
    /// execution's). Since the plain sites (December 2026) also
    /// plain supplied calls in their DEMAND order (HP-24f, HP-27a: H before G; the second G, H, the first G) and three name
    /// receivers' routes interleaved with their receivers' reads, R2 first (HP-27c). Since the invoke site (December 2026) also
    /// each <c>Invoke()</c> execution's callee, one lookup per execution under its own ordinal, whichever thread the execution
    /// resumes on: two executions of one plan (HP-28a), around the plan's memoized VALUE (HP-28b), two plans' executions
    /// interleaved (HP-28c), and an extension route's fallback after its one classification of the head (HP-28e).
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_InvocationReceiversAndReceiverHeads_CarryTheirEvidenceInTheReceiversOrder_OnEveryRoute(Route route)
    {
        static Expr Program(string id) => HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id).Program;
        static string Steps(ObservedOpenSelection consumption) => string.Join(";", consumption.Steps.Select(s => $"{s.Frame}:{s.Receiver}.{s.Member}"));
        foreach (var (id, resolved, reused) in new[] { ("HP-24g", 1L, 0L), ("HP-24h", 1L, 0L), ("HP-24i", 1L, 0L), ("HP-24m", 1L, 0L), ("HP-24n", 0L, 1L) })
        {
            var consumption = Assert.Single(await ObserveConsumedSelections(Program(id), route));
            Assert.Equal((OpenSelectionSite.InvocationReceiver, "A", "Mk", "Box.Sub", (long?)resolved, (long?)reused, "Box.Sub:Box.Sub"),
                (consumption.Site, consumption.Record, consumption.Name, consumption.Provider, consumption.LevelsResolved,
                    consumption.LevelsReused, Steps(consumption)));
            Assert.Equal(consumption.Steps, consumption.Noted);
        }

        var two = await ObserveConsumedSelections(Program("HP-24k"), route);
        Assert.Equal([("Mk2", "Lib.Inner", "Lib.Inner:Lib.Inner"), ("Mk", "Box.Sub", "Lib.Inner:Lib.Inner;Box.Sub:Box.Sub")],
            two.Select(c => (c.Name, c.Provider, Steps(c))));
        Assert.All(two, c => Assert.Equal(OpenSelectionSite.InvocationReceiver, c.Site));
        Assert.True(two[0].Receiver < two[1].Receiver);

        var four = await ObserveConsumedSelections(Program("HP-24l"), route);
        Assert.Equal(4, four.Count);
        Assert.All(four, c => Assert.Equal((OpenSelectionSite.InvocationReceiver, "Mk", "Box.Sub:Box.Sub"), (c.Site, c.Name, Steps(c))));
        Assert.True(four.Zip(four.Skip(1)).All(pair => pair.First.Receiver < pair.Second.Receiver));
        Assert.Equal(four[0].Steps, four[1].Steps);
        Assert.Equal(four[2].Steps, four[3].Steps);
        Assert.True(four[0].Steps[0].Serials.Single() < four[2].Steps[0].Serials.Single());

        // The route's lookup resolves the open level; the member route's execution then selects Box again, reusing it.
        var headAndRepeat = await ObserveConsumedSelections(Program("HP-24o"), route);
        Assert.Equal(2, headAndRepeat.Count);
        var head = headAndRepeat[0];
        Assert.Equal((OpenSelectionSite.ReceiverHead, "A", "Box", "Lib.Sub", (long?)1, (long?)0, "Lib.Sub:Lib.Sub"),
            (head.Site, head.Record, head.Name, head.Provider, head.LevelsResolved, head.LevelsReused, Steps(head)));
        var again = headAndRepeat[1];
        Assert.Equal((OpenSelectionSite.ReceiverHeadRepeat, "A", "Box", "Lib.Sub", head.Receiver, "Lib.Sub:Lib.Sub"),
            (again.Site, again.Record, again.Name, again.Provider, again.Receiver, Steps(again)));
        Assert.All(headAndRepeat, c => Assert.Equal(c.Steps, c.Noted));

        var heads = await ObserveConsumedSelections(Program("HP-24q"), route);
        Assert.Equal([("Kit", "Pkg.Inner", "Pkg.Inner:Pkg.Inner"), ("Kit", "Pkg.Inner", "Pkg.Inner:Pkg.Inner"),
                ("Box", "Lib.Sub", "Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub"), ("Box", "Lib.Sub", "Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub")],
            heads.Select(c => (c.Name, c.Provider, Steps(c))));
        Assert.Equal([OpenSelectionSite.ReceiverHead, OpenSelectionSite.ReceiverHeadRepeat, OpenSelectionSite.ReceiverHead, OpenSelectionSite.ReceiverHeadRepeat],
            heads.Select(c => c.Site));
        Assert.True(heads[0].Receiver == heads[1].Receiver && heads[1].Receiver < heads[2].Receiver && heads[2].Receiver == heads[3].Receiver);

        // HP-26: a prefixed head, dotted-call receivers through their carriers, name receivers (two lookups under one ordinal).
        static string Shape(IReadOnlyList<ObservedOpenSelection> raw)
            => string.Join(" ", raw.Select(c => $"{c.Site}:{c.Name}#{c.Receiver?.ToString(CultureInfo.InvariantCulture) ?? "-"}:{Steps(c)}"));
        foreach (var (id, expected) in new[]
        {
            ("HP-26a", "ReceiverHead:Lib#0:Pkg.Sub:Pkg.Sub ReceiverHeadRepeat:Lib#0:Pkg.Sub:Pkg.Sub"),
            ("HP-26c", "ReceiverHead:Kit#0:Lib2.Inner:Lib2.Inner ReceiverHeadRepeat:Kit#0:Lib2.Inner:Lib2.Inner " +
                "ReceiverHead:Lib#1:Lib2.Inner:Lib2.Inner;Pkg.Sub:Pkg.Sub ReceiverHeadRepeat:Lib#1:Lib2.Inner:Lib2.Inner;Pkg.Sub:Pkg.Sub"),
            ("HP-26e", "InvocationReceiver:Box#0:Lib.Sub:Lib.Sub"),
            ("HP-26g", "InvocationReceiver:Kit#0:Pkg.Inner:Pkg.Inner InvocationReceiver:Box#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub"),
            ("HP-26i", "PlainRouteHead:R#0:Lib.Sub:Lib.Sub InvocationReceiver:R#0:Lib.Sub:Lib.Sub InvocationReceiver:R#0:Lib.Sub:Lib.Sub"),
            ("HP-26k", "PlainRouteHead:R2#0:Pkg.Inner:Pkg.Inner InvocationReceiver:R2#0:Pkg.Inner:Pkg.Inner InvocationReceiver:R2#0:Pkg.Inner:Pkg.Inner " +
                "PlainRouteHead:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub InvocationReceiver:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub " +
                "InvocationReceiver:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub"),
            ("HP-25a", "PlainRouteHead:Box#0:Lib.Sub:Lib.Sub PlainRouteRepeat:Box#0:Lib.Sub:Lib.Sub"),
            // The plain sites (December 2026): plain calls and name receivers' routes in the order they were demanded.
            ("HP-24f", "PlainCallCallee:H#0:Box.Sub:Box.Sub PlainCallCallee:G#1:Box.Sub:Box.Sub"),
            ("HP-27a", "PlainCallCallee:G#0:Box.Sub:Box.Sub PlainCallCallee:H#1:Box.Sub:Box.Sub PlainCallCallee:G#2:Box.Sub:Box.Sub"),
            ("HP-27c", "PlainRouteHead:R2#0:Pkg.Inner:Pkg.Inner InvocationReceiver:R2#0:Pkg.Inner:Pkg.Inner InvocationReceiver:R2#0:Pkg.Inner:Pkg.Inner " +
                "PlainRouteHead:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub InvocationReceiver:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub " +
                "InvocationReceiver:R#1:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub PlainRouteHead:R#2:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub " +
                "InvocationReceiver:R#2:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub InvocationReceiver:R#2:Pkg.Inner:Pkg.Inner;Lib.Sub:Lib.Sub"),
            // The invoke site (December 2026): one lookup per Invoke() execution, in execution order.
            ("HP-28a", "InvokeCallee:G#0:Box.Sub:Box.Sub InvokeCallee:G#1:Box.Sub:Box.Sub"),
            ("HP-28b", "InvokeCallee:G#0:Box.Sub:Box.Sub PlainCallCallee:G#0:Box.Sub:Box.Sub InvokeCallee:G#1:Box.Sub:Box.Sub"),
            ("HP-28c", "InvokeCallee:G#0:Box.Sub:Box.Sub InvokeCallee:H#1:Box.Sub:Box.Sub InvokeCallee:G#2:Box.Sub:Box.Sub"),
            ("HP-28e", "PlainRouteHead:V#0:Box.Sub:Box.Sub InvokeCallee:Ext#0:Box.Sub:Box.Sub InvokeCallee:Ext#1:Box.Sub:Box.Sub"),
        })
        {
            var consumed = await ObserveConsumedSelections(Program(id), route);
            Assert.Equal(expected, Shape(consumed));
            Assert.All(consumed, c => Assert.Equal(c.Steps, c.Noted));
        }
    }

    /// <summary>The consumed <c>open</c> selections one run of <paramref name="program"/> on <paramref name="route"/> records.</summary>
    private static async Task<IReadOnlyList<ObservedOpenSelection>> ObserveConsumedSelections(Expr program, Route route)
    {
        var observer = new OpenSelectionObservations();
        await RunWithBudget(program, route, new EvaluationObservations { OpenSelections = observer });
        Assert.False(observer.Overflowed);
        return observer.Consumptions;
    }

    /// <summary>
    /// EFFECTS BEFORE THE CONSUMING LOOKUP STAY WHERE THEY ARE. With a tick in the cell's computation before it
    /// selects <c>G</c> through <c>open Box.Sub</c>, the correctly classified program runs it once in both row orders;
    /// the warm reuse after the row's tick runs nothing more (refused before the channel), and the falsely exported
    /// sibling that establishes the cell is refused at the step after that one tick — where its own evaluation of the
    /// row would be. The repair neither repeats, suppresses nor moves the effect.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetRule_KeepsTheEffectsBeforeTheConsumingLookup(Route route)
    {
        const string tickFirst = "Mk(k) = if(tick() > 0, Cap(G(k)), Cap(G(k)))\n  A = Mk(0).Algorithm";
        foreach (var rows in new[] { "A(5), P", "P, A(5)" })
        {
            var control = await RunWithBudget(Parsed(OpenTargetCell(tickFirst, "A(5)", rows)), route);
            Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(control.Result));
            Assert.Equal(1, control.Budget.TickCount);
        }

        var warm = await RunWithBudget(MisExposed(OpenTargetCell(tickFirst, "A(5)", "A(5), P"), "F.P"), route);
        AssertReuseRefusal(warm.Result);
        Assert.Equal(1, warm.Budget.TickCount);

        var cold = await RunWithBudget(MisExposed(OpenTargetCell(tickFirst, "A(5)", "P, A(5)"), "F.P"), route);
        AssertTargetStepRefused(cold.Result, new SourceSpan(3, 8, 3, 15));
        Assert.Equal(1, cold.Budget.TickCount);
    }

    /// <summary>
    /// THE ADMISSION PASSES ON THROUGH NESTED RETAINED CELLS. <c>B</c>'s computation consumes the <c>G</c> that
    /// <c>open Box.Sub</c> provides and notes the step; <c>A</c>'s computation reuses <c>B</c>, so <c>B</c>'s read
    /// becomes <c>A</c>'s (the record is forwarded). The falsely exported sibling of <c>A</c> is refused in both row
    /// orders: the warm reuse of <c>A</c>, and, when its own evaluation establishes both cells, the step noted in
    /// <c>B</c>'s computation while the sibling is served.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetRule_AnAdmissionPassesOnThroughANestedCell(Route route)
    {
        const string decls = "B = Cap(G(0)).Algorithm\n  A = Cap(B(0)).Algorithm";
        Assert.Equal("ok raw=S[6, 6, 6] n=1", await Observe(Parsed(OpenTargetCell(decls, "A(5)", "B(5), A(5), P")), route));
        Assert.Equal("ok raw=S[6, 6, 6] n=1", await Observe(Parsed(OpenTargetCell(decls, "A(5)", "P, B(5), A(5)")), route));
        await AssertReuseRefused(MisExposed(OpenTargetCell(decls, "A(5)", "B(5), A(5), P"), "F.P"), route);
        AssertTargetStepRefused(await Run(MisExposed(OpenTargetCell(decls, "A(5)", "P, B(5), A(5)"), "F.P"), route),
            new SourceSpan(3, 8, 3, 15));
    }

    /// <summary>
    /// A RETURNED CALLABLE'S OWN ACTIVATION IS NO INPUT. <c>Build</c> opens its own <c>Box.Sub</c>, whose step needs
    /// <c>Build</c>'s activation; <c>B</c>'s computation consumes the selection, through an activation that computation
    /// created itself, so the step is noted but recorded nowhere. The exported <c>Observe</c>, detached from <c>F</c>,
    /// reads <c>B</c>'s returned callable in both row orders — the values, ticks and cells of the same program with
    /// detachment disabled — while a falsely exported sibling that reads <c>F</c>'s <c>y</c> through the callable is
    /// still refused.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task R1_OpenTargetRule_AReturnedCallablesOwnActivation_IsNoInput(Route route)
    {
        const string source = """
            Cap(meta r) = r
            F(y) = {
              Build(z) = {
                open Box.Sub
                Box = {
                  public Sub = {
                    public G(x) = x + z
                    z
                  }
                  0
                }
                Cap(G(0))
              }
              B = Build(5).Algorithm
              Observe = B(1) + 0
              ROWS
            }
            F(1)

            """;
        foreach (var (rows, value) in new[] { ("B(2), Observe, y", "ok raw=S[7, 6, 1] n=1"), ("Observe, B(2), y", "ok raw=S[6, 7, 1] n=1") })
        {
            var program = ExportedAlready(source.Replace("ROWS", rows, StringComparison.Ordinal), "F.Observe");
            Assert.Equal(value, AsyncEvaluationHarness.NeutralOf(await CompareWithDetachmentDisabled(program, route)));
            var observed = await RunObservingOpenLevels(program, route);
            Assert.Equal((value, 1L), (AsyncEvaluationHarness.NeutralOf(observed.Result), observed.Notes));
        }

        var readingY = source.Replace("public G(x) = x + z", "public G(x) = x + z + y", StringComparison.Ordinal);
        foreach (var rows in new[] { "B(2), Observe", "Observe, B(2)" })
        {
            var result = await Run(MisExposed(readingY.Replace("ROWS", rows, StringComparison.Ordinal), "F.Observe"), route);
            Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        }
    }

    /// <summary>
    /// COMPLEXITY OF THE ADMISSIONS. A level of <c>K</c> local-only targets is resolved ONCE per level state and keeps
    /// <c>K</c> admissions with its providers; every consumed selection inside a retained cell's computation replays
    /// them — <c>N</c> consumptions note <c>N·K</c> — and no target is resolved again to do so (one resolution, every
    /// later consultation a reuse). Outside every retained computation the same reads note nothing.
    /// </summary>
    [Theory]
    [InlineData(1, 1)]
    [InlineData(1, 4)]
    [InlineData(16, 1)]
    [InlineData(16, 4)]
    [InlineData(64, 4)]
    public void R1_OpenTargetRule_ALargeLevel_IsResolvedOnce_AndReplaysItsAdmissionsPerConsumption(int targets, int consumptions)
    {
        var observations = new EvaluationObservations();
        var (result, _) = Evaluator.RunCountedObserved(Parsed(LargeOpenLevel(targets, consumptions, inCell: true)),
            enableOptimizations: false, observations: observations);
        Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(result));
        Assert.Equal(1, observations.OpenProviderLevelCount);
        Assert.Equal(targets, observations.OpenTargetAdmissionEntryCount);
        Assert.Equal((long)targets * consumptions, observations.OpenTargetAdmissionNoteCount);
        Assert.Equal(observations.OpenLevelConsultationCount - 1, observations.OpenLevelReuseCount);

        var outside = new EvaluationObservations();
        var (plain, _) = Evaluator.RunCountedObserved(Parsed(LargeOpenLevel(targets, consumptions, inCell: false)),
            enableOptimizations: false, observations: outside);
        Assert.Equal("ok raw=S[6, 6] n=1", AsyncEvaluationHarness.NeutralOf(plain));
        Assert.Equal((1L, (long)targets, 0L), (outside.OpenProviderLevelCount, outside.OpenTargetAdmissionEntryCount, outside.OpenTargetAdmissionNoteCount));
    }

    /// <summary>
    /// <c>F</c> opens <c>Box.S1 … Box.SK</c>, each local-only through its output row, and <c>Other</c>, which provides
    /// <c>G</c>. With <paramref name="inCell"/> the retained cell <c>A</c>'s computation selects <c>G</c>
    /// <paramref name="consumptions"/> times (the condition of its <c>if</c>); otherwise the row does.
    /// </summary>
    private static string LargeOpenLevel(int targets, int consumptions, bool inCell)
    {
        var steps = string.Join(", ", Enumerable.Range(1, targets).Select(i => $"Box.S{i}"));
        var members = string.Concat(Enumerable.Range(1, targets).Select(i => $"    public S{i} = {{\n      public H{i}(x) = x\n      y\n    }}\n"));
        var reads = string.Join(" + ", Enumerable.Range(1, consumptions).Select(i => $"G({i})"));
        var cell = inCell
            ? $"  A = if({reads} > 0, Cap(Inc(0)), Cap(Inc(1))).Algorithm\n"
            : "  A = Cap(Inc(0)).Algorithm\n";
        var rows = inCell ? "A(5), A(5)" : $"if({reads} > 0, A(5), 0), A(5)";
        return "Cap(meta r) = r\nInc(n) = n + 1\nF(y) = {\n  open " + steps + ", Other\n  Box = {\n" + members + "    0\n  }\n"
            + "  Other = { public G(x) = x + 1 }\n" + cell + "  " + rows + "\n}\nF(1)\n";
    }

    /// <summary>
    /// RETENTION OF THE ADMISSIONS. Each call's retained cell notes an admitted open-target step through the call's own
    /// activation; the admissions hold serials and source nodes only, and live with the level state they belong to, so
    /// a run of many calls keeps no completed call reachable: the live call partitions after a full collection do not
    /// grow with the number of completed calls.
    /// </summary>
    [Fact]
    public void R1_OpenTargetRule_ManyCallsKeepNoCompletedCallReachable()
    {
        const int MaxLivePartitions = 4;
        foreach (var calls in new[] { 32, 512 })
        {
            var source = """
                Cap(meta r) = r
                F(y) = {
                  open Box.Sub
                  Box = {
                    public Sub = {
                      public G(x) = x + 1
                      y
                    }
                    0
                  }
                  A = Cap(G(0)).Algorithm
                  A(5) - 6
                }
                Step(n) = n + F(n)

                """ + "repeat(Step(0), " + calls.ToString(CultureInfo.InvariantCulture) + ")\n";
            var (live, added, value) = LiveOpenTargetPartitionsAfter(source);
            Assert.Equal("0", value);
            Assert.Equal(calls, added);
            Assert.InRange(live, 0, MaxLivePartitions);
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static (int Live, long Added, string Value) LiveOpenTargetPartitionsAfter(string source)
    {
        var budget = RunForItsBudget(Parsed(source), out var value);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        var live = budget.AliasBindingCells.LivePartitionCount();
        var added = budget.AliasBindingCells.AddedCount;
        GC.KeepAlive(budget);
        return (live, added, value);
    }

    /// <summary>
    /// THE LOOP PLANNER CANNOT BYPASS AN ADMISSION. Inside a retained cell's computation the planner recognizes a
    /// written <c>if</c> as the builtin only when its selection needs no input record: an open-provided builtin whose
    /// lookup depended on an admitted local-only target step (<c>open Box.Sub</c>, <c>Sub</c> needing the level's
    /// activation) is declined, so the generic route consumes — and notes — the selection; outside every retained
    /// computation, or through an exported step, the same selection is recognized. (A source program's <c>if</c> is
    /// the prelude's, found by the owner walk, so this needs a host chain without the prelude.)
    /// </summary>
    [Theory]
    [InlineData(PropertyExposure.LocalOnlyCapturedAncestorParameters, false)]
    [InlineData(PropertyExposure.Exported, true)]
    public void R1_OpenTargetRule_ThePlannersIfRecognition_DeclinesASelectionThatCarriesAdmissions(PropertyExposure step, bool recognizedInCell)
    {
        var ctx = Evaluator.EvalCtx.Empty;
        var ifMember = new Property("if", new Algorithm.Builtin(BuiltinId.@if), IsPublic: true);
        var sub = new Property("Sub", new Algorithm.User(null, [], [], [ifMember], new OutputBundle([new Expr.Param("y")])), IsPublic: true, step)
        {
            RequiredAncestorParameters = step == PropertyExposure.Exported ? [] : ["y"],
        };
        var box = new Property("Box", new Algorithm.User(null, [], [], [sub], OutputBundle.Empty));
        var level = new ScopeCtx(null, [], [box], ["y"]) { Activation = ParameterActivation.Capture(["y"], ctx, []) };
        var head = new Algorithm.User(level, [], [new Expr.DotCall(new Expr.Resolve("Box"), "Sub", null)], [], OutputBundle.Empty);
        var reading = ctx.Push(head);

        Assert.True(Evaluator.ResolvesToBuiltinAlgorithm("if", BuiltinId.@if, reading));
        var inCell = reading.MarkInputRecord(new Evaluator.AliasCellInputs(ctx.Budget.ActivationWatermark, ctx.Budget));
        Assert.Equal(recognizedInCell, Evaluator.ResolvesToBuiltinAlgorithm("if", BuiltinId.@if, inCell));
    }

    /// <summary>
    /// CONTROLS: an independent local-only cell is SHARED with the falsely exported sibling — the same
    /// value, the same four ticks (the effect runs once per call), the same established cells, whichever
    /// row establishes it — and a freshly owned binding inside a correctly exported evaluation keeps its
    /// value and its ticks.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_IndependentAndFreshlyOwnedCells_AreShared(Route route)
    {
        var correct = await RunWithBudget(Parsed(IndependentLocalAlias + "F(1), F(2)\n"), route);
        var misExposed = await RunWithBudget(MisExposed(IndependentLocalAlias + "F(1), F(2)\n", "F.P"), route);
        Assert.Equal("ok raw=S[S[6, 6, 2], S[6, 6, 4]] n=2", AsyncEvaluationHarness.NeutralOf(correct.Result));
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(correct.Result), AsyncEvaluationHarness.NeutralOf(misExposed.Result));
        Assert.Equal(4, misExposed.Budget.TickCount);
        Assert.Equal(correct.Budget.TickCount, misExposed.Budget.TickCount);
        Assert.Equal(correct.Budget.AliasBindingCells.AddedCount, misExposed.Budget.AliasBindingCells.AddedCount);

        // The sibling first: it establishes the very cell the row then shares.
        var siblingFirst = IndependentLocalAlias.Replace("A(5), P, tick()", "P, A(5), tick()", StringComparison.Ordinal) + "F(1), F(2)\n";
        var reversedCorrect = await RunWithBudget(Parsed(siblingFirst), route);
        var reversedMisExposed = await RunWithBudget(MisExposed(siblingFirst, "F.P"), route);
        Assert.Equal("ok raw=S[S[6, 6, 2], S[6, 6, 4]] n=2", AsyncEvaluationHarness.NeutralOf(reversedCorrect.Result));
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(reversedCorrect.Result), AsyncEvaluationHarness.NeutralOf(reversedMisExposed.Result));
        Assert.Equal(reversedCorrect.Budget.TickCount, reversedMisExposed.Budget.TickCount);
        Assert.Equal(reversedCorrect.Budget.AliasBindingCells.AddedCount, reversedMisExposed.Budget.AliasBindingCells.AddedCount);

        var owned = await RunWithBudget(Parsed(FreshlyOwnedAlias + "F(1), F(2)\n"), route);
        Assert.Equal("ok raw=S[S[13, 2], S[14, 4]] n=2", AsyncEvaluationHarness.NeutralOf(owned.Result));
        Assert.Equal(4, owned.Budget.TickCount);
    }

    /// <summary>
    /// A CORRECTLY CLASSIFIED PROGRAM KEEPS ITS FRESHLY OWNED INPUTS (independent review 050804fe, finding
    /// 1). <c>Build(5)</c> records the activation supplying <c>z</c> inside <c>B</c>'s own computation, so a
    /// read of <c>z</c> is <c>B</c>'s own work and an input of no cell that reused <c>B</c>: forwarding the
    /// list through <c>A</c>, and the exported <c>Observe</c> counting it, restrict nothing. Every order of
    /// the count reads gives the declared values, with no refusal, on the front end's own classification.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_ACorrectlyClassifiedProgram_KeepsItsFreshlyOwnedInputs(Route route)
    {
        var cases = new (string Rows, string Value)[]
        {
            ("B.count, A.count, Observe, A[0]", "ok raw=S[2, 2, 2, 6] n=4"),
            ("A.count, B.count, Observe, A[0]", "ok raw=S[2, 2, 2, 6] n=4"),
            ("B.count, Observe, A[0]", "ok raw=S[2, 2, 6] n=3"),
            ("B.count, B[0], A.count, Observe, A[0]", "ok raw=S[2, 6, 2, 2, 6] n=5"),
            ("B.count, A[0], Observe", "ok raw=S[2, 6, 2] n=3"),
            ("Observe, A[1], B[0]", "ok raw=S[2, 7, 6] n=3"),
        };
        foreach (var (rows, value) in cases)
        {
            var source = FreshlyOwnedForwarded.Replace("ROWS", rows, StringComparison.Ordinal);
            Assert.Equal(value, await Observe(Parsed(source), route));
            // The judgment decides nothing here: the old reuse path gives the same value.
            string unjudged;
            using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
                unjudged = await Observe(Parsed(source), route);
            Assert.Equal(value, unjudged);
        }
    }

    /// <summary>
    /// DEFERRED READS ARE JUDGED AGAINST THEIR DEMANDER: a lazy position or a captured call's argument
    /// created in the cell's computation runs after the channel answered and reads <c>y</c> then. When the
    /// falsely exported sibling ITSELF demands it — a position of the value, a position two cells deep — the
    /// read is refused where it happens, at the written <c>y</c>, in both row orders: the sibling is being
    /// served, and it detaches <c>F</c>'s activation. The captured call's read is made by the attached row
    /// first, so there the cell is already known to depend on <c>y</c> and the reuse is its
    /// <c>LocalOnlyProperty</c>; with the sibling first it is the direct read's refusal.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_ADeferredReadTheDetachedReaderDemands_IsRefusedInBothRowOrders(Route route)
    {
        var cases = new (string Source, string Correct, string Rows, string Reversed)[]
        {
            (RetainedLazyValue, "ok raw=S[S[2, 2], S[2, 3]] n=2", "A.count, P", "P, A.count"),
            (RetainedNestedLazy, "ok raw=S[S[2, 2, 2], S[2, 2, 3]] n=2", "B.count, A.count, P", "P, B.count, A.count"),
        };
        foreach (var (source, correct, rows, reversed) in cases)
        {
            Assert.Equal(correct, await Observe(Parsed(source + "F(1), F(2)\n"), route));
            await AssertRefusedForY(MisExposed(source + "F(1), F(2)\n", "F.P"), route);
            await AssertRefusedForY(MisExposed(source.Replace(rows, reversed, StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route);
        }

        var lazyRead = new SourceSpan(4, 30, 4, 31);
        Assert.Equal(lazyRead, (await Run(MisExposed(RetainedLazyValue + "F(1), F(2)\n", "F.P"), route)).Error.UnwrapContext().Span);
        Assert.Equal(lazyRead, (await Run(MisExposed(RetainedLazyValue.Replace("A.count, P", "P, A.count", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route)).Error.UnwrapContext().Span);

        Assert.Equal("ok raw=S[S[2, 2], S[3, 3]] n=2", await Observe(Parsed(RetainedCallReference + "F(1), F(2)\n"), route));
        await AssertReuseRefused(MisExposed(RetainedCallReference + "F(1), F(2)\n", "F.P"), route);
        await AssertRefusedForY(MisExposed(RetainedCallReference.Replace("A.Invoke(), P", "P, A.Invoke()", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route);
    }

    /// <summary>
    /// A DETACHED READER MAY COUNT A LAZY LIST WITHOUT RESTRICTING A LATER ATTACHED READER (owner decision,
    /// November 24 2026). The falsely exported sibling <c>P</c> reads only the count — no position, so
    /// nothing that needs <c>y</c> — and the row then reads a position: that read belongs to <c>F</c>, which
    /// uses its own <c>y</c>. The declared values, in both row orders: with the attached read first, and
    /// with the sibling first, whose detached evaluation establishes the cell at <c>F</c>'s own watermark.
    /// A WARM CELL STILL ENFORCES THE READER'S ACCESS: a sibling that itself demands a position is refused —
    /// at the read while the position is cold, and at the reuse once the row has read it.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AnAttachedReadAfterADetachedReuse_UsesItsOwnInputsInBothRowOrders(Route route)
    {
        var counting = RetainedLazyValue.Replace("P = A[0] + 0", "P = A.count + 0", StringComparison.Ordinal);
        var declared = "ok raw=S[S[2, 2, 3], S[2, 2, 4]] n=2";
        foreach (var rows in new[] { "A.count, P, A[1]", "P, A.count, A[1]" })
        {
            var program = counting.Replace("A.count, P", rows, StringComparison.Ordinal) + "F(1), F(2)\n";
            Assert.Equal(declared, await Observe(Parsed(program), route));
            Assert.Equal(declared, await Observe(MisExposed(program, "F.P"), route));
        }

        // The single call of the review's later-attached program.
        Assert.Equal("ok raw=S[2, 2, 3] n=1",
            await Observe(MisExposed(counting.Replace("A.count, P", "A.count, P, A[1]", StringComparison.Ordinal) + "F(1)\n", "F.P"), route));
        Assert.Equal("ok raw=S[2, 2, 3] n=1",
            await Observe(MisExposed(counting.Replace("A.count, P", "P, A.count, A[1]", StringComparison.Ordinal) + "F(1)\n", "F.P"), route));

        // The sibling itself demands a position: refused at the written `y` while the position is cold …
        var demanding = RetainedLazyValue.Replace("P = A[0] + 0", "P = A[1] + 0", StringComparison.Ordinal);
        foreach (var rows in new[] { "A.count, P, A[1]", "P, A.count, A[1]" })
        {
            var program = MisExposed(demanding.Replace("A.count, P", rows, StringComparison.Ordinal) + "F(1), F(2)\n", "F.P");
            await AssertRefusedForY(program, route);
            Assert.Equal(new SourceSpan(4, 30, 4, 31), (await Run(program, route)).Error.UnwrapContext().Span);
        }

        // … and at the reuse once the row has read it: the warm cell is known to depend on `y`.
        await AssertReuseRefused(
            MisExposed(demanding.Replace("A.count, P", "A.count, A[1], P", StringComparison.Ordinal) + "F(1), F(2)\n", "F.P"), route);
    }

    /// <summary>
    /// AN ESCAPED LAZY POSITION IS READ BY ITS DEMANDER. The sibling <c>P</c> carries the cell's lazy value
    /// out unread (<c>P = A.take(2)</c>). The row's own read of a position through it is the row's read —
    /// <c>F</c> uses its own <c>y</c> — in both row orders. A second falsely exported sibling
    /// (<c>Q = P[0] + 0</c>) that demands the position is refused at the written <c>y</c>: it is being
    /// served, and it detaches <c>F</c>'s activation, whichever evaluation took the cell.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AnEscapedLazyPosition_IsJudgedAgainstItsDemander(Route route)
    {
        foreach (var (rows, declared) in new[]
        {
            ("A.count, P[0]", "ok raw=S[S[2, 2], S[2, 3]] n=2"),
            ("P[0], A.count", "ok raw=S[S[2, 2], S[3, 2]] n=2"),
        })
        {
            var program = RetainedLazyEscaping.Replace("ROWS", rows, StringComparison.Ordinal) + "F(1), F(2)\n";
            Assert.Equal(declared, await Observe(Parsed(program), route));
            Assert.Equal(declared, await Observe(MisExposed(program, "F.P"), route));
        }

        foreach (var rows in new[] { "A.count, Q", "Q, A.count" })
        {
            var program = MisExposed(RetainedLazyEscaping.Replace("ROWS", rows, StringComparison.Ordinal) + "F(1), F(2)\n", "F.P", "F.Q");
            await AssertRefusedForY(program, route);
            Assert.Equal(new SourceSpan(4, 30, 4, 31), (await Run(program, route)).Error.UnwrapContext().Span);
        }
    }

    /// <summary>
    /// CONTROL — an independent lazy value is SHARED with the falsely exported sibling: nothing is refused,
    /// because no position reads an input that existed when the cell was established.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AnIndependentLazyValue_IsShared(Route route)
    {
        var correct = await RunWithBudget(Parsed(LazyIndependentLocalAlias + "F(1), F(2)\n"), route);
        var misExposed = await RunWithBudget(MisExposed(LazyIndependentLocalAlias + "F(1), F(2)\n", "F.P"), route);
        Assert.Equal("ok raw=S[S[2, 2], S[2, 2]] n=2", AsyncEvaluationHarness.NeutralOf(correct.Result));
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(correct.Result), AsyncEvaluationHarness.NeutralOf(misExposed.Result));
        Assert.Equal(correct.Budget.AliasBindingCells.AddedCount, misExposed.Budget.AliasBindingCells.AddedCount);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_AnEscapedElementsPendingProjectionKeepsItsWatermark(Route route)
    {
        const string source = HostParentDifferentialCorpus.EscapedAliasCall;
        var control = await RunWithBudget(Parsed(source), route);
        Assert.Equal("ok raw=6 n=1", AsyncEvaluationHarness.NeutralOf(control.Result));
        Assert.Equal(1, control.Budget.TickCount);

        var detached = await RunWithBudget(MisExposed(source, "F.P"), route);
        var error = Assert.IsType<EvalError.UnknownName>(detached.Result.Error.UnwrapContext());
        Assert.Equal("y", error.Name);
        Assert.Equal(new SourceSpan(6, 11, 6, 12), error.Span);
        Assert.Equal(0, detached.Budget.TickCount);
    }

    /// <summary>
    /// THE MUTATION GUARD OF R-1: on the OLD REUSE PATH (detachment still on, no judgment, the row supplied
    /// in the using context) the falsely exported sibling takes the cell the attached read established and
    /// is NOT refused, so the refusals above come from the judgment and nothing else.
    /// </summary>
    [Theory]
    [MemberData(nameof(Routes))]
    public async Task R1_WithoutTheReuseJudgment_TheSiblingTakesTheEstablishedCell(Route route)
    {
        foreach (var source in new[] { RetainedAlias, RetainedAliasThroughACallback })
        {
            string unjudged;
            using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
                unjudged = await Observe(MisExposed(source + "F(1), F(2)\n", "F.P"), route);
            Assert.Equal("ok raw=S[S[6, 6], S[10, 10]] n=2", unjudged);
            await AssertReuseRefused(MisExposed(source + "F(1), F(2)\n", "F.P"), route);
        }

        string unjudgedValue;
        using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
            unjudgedValue = await Observe(MisExposed(RetainedPathValue + "F(1), F(2)\n", "F.P"), route);
        Assert.Equal("ok raw=S[S[2, 2], S[3, 3]] n=2", unjudgedValue);

        // A deferred read: without the judgment no reader is admitted, so nothing refuses the read.
        string unjudgedLazy;
        using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
            unjudgedLazy = await Observe(MisExposed(RetainedLazyValue + "F(1), F(2)\n", "F.P"), route);
        Assert.Equal("ok raw=S[S[2, 2], S[2, 3]] n=2", unjudgedLazy);
        await AssertRefusedForY(MisExposed(RetainedLazyValue + "F(1), F(2)\n", "F.P"), route);

        // An admitted member access and a cold channel's effect: unrecorded and unrefused on the old path.
        string unjudgedMember;
        using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
            unjudgedMember = await Observe(MisExposed(SuspendedMemberCallable + "F(1)\n", "F.P"), route);
        Assert.Equal("ok raw=S[6, 6] n=1", unjudgedMember);
        using (DetachedEvaluationTestSeam.DisableRetainedCellJudgment())
        {
            var effect = await RunWithBudget(MisExposed(ChannelEffects.Replace("EFFECT", "tick()", StringComparison.Ordinal) + "F(1)\n", "F.P"), route);
            Assert.Equal("ok raw=S[0, 1] n=1", AsyncEvaluationHarness.NeutralOf(effect.Result));
            Assert.Equal(1, effect.Budget.TickCount);
        }
    }

    /// <summary>
    /// AN ALIAS WITHOUT AN OWNING PROPERTY (keyed as a local-only one by its declaring binding identity):
    /// its retained cell records the captured read of the activated level's parameter like any other, and
    /// the judgment refuses exactly the readers that detach that activation — not an attached reader, not a
    /// reader whose watermark lies below the activation, and not a reader above it whose declaring chain
    /// does not hold it (a binding that reached the cell through a callable another computation returned:
    /// RETURNED CALLABLES ACROSS DETACHED READS). The refusal carries Lean's placeholders and its own reason,
    /// <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>. Its message claims neither a property name nor
    /// a conditional declaration. Ordinary source reaches the same refusal (<c>RetainedCellReuseMessageTests</c>).
    /// </summary>
    [Fact]
    public void R1_APropertylessAliasCell_IsJudgedLikeAnyRetainedCell()
    {
        var ctx = Evaluator.EvalCtx.Empty;
        var below = ctx.Budget.ActivationWatermark;
        var level = new ScopeCtx(null, [], [], ["p"]) { Activation = ParameterActivation.Capture(["p"], ctx, []) };
        var alias = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Param("p"), "G")) with { Parent = level };

        var cell = Evaluator.AliasBindingCell(alias, ctx);
        _ = cell.Demand();

        Assert.Null(Evaluator.RetainedCellAdmission(cell, ctx));
        Assert.Null(Evaluator.RetainedCellAdmission(cell, ctx.Detach(below, level)));
        Assert.Null(Evaluator.RetainedCellAdmission(cell, ctx.Detach(ctx.Budget.ActivationWatermark, null)));
        var refusal = Evaluator.RetainedCellAdmission(cell, ctx.Detach(ctx.Budget.ActivationWatermark, level));
        var localOnly = Assert.IsType<EvalError.LocalOnlyProperty>(Assert.IsAssignableFrom<EvalError>(refusal).UnwrapContext());
        // Lean's placeholders (`aliasReuseRefusal`): no property, so no name, exposure or required names to report.
        // The reason, set at the refusal, says so.
        Assert.Equal(
            new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm)
            {
                Reason = LocalOnlyPropertyReason.UnnamedAliasReuse,
            },
            localOnly);
        Assert.Null(localOnly.RequiredParameters);
        Assert.Equal(
            "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.",
            KatLangError.FromEvalError(refusal!).Message);

        var terminal = ctx.Budget.RefuseTransientSupply(long.MaxValue);
        Assert.Same(terminal, Evaluator.RetainedCellAdmission(cell, ctx.Detach(ctx.Budget.ActivationWatermark, level)));
    }

    /// <summary>
    /// THE RECORD'S FORWARDS ARE WEAK, AND STILL COMPLETE FOR WHAT CAN BE READ (independent review 050804fe,
    /// finding 4). A cell forwards its later reads to the record of every cell whose computation reused it.
    /// A reader record that is still reachable — its cell, or a lazy value of it, can still be read —
    /// receives a read made afterwards; one that is no longer reachable is not kept alive by the cell it
    /// once reused.
    /// </summary>
    [Fact]
    public void R1_AReusedCellsLaterRead_ReachesEveryReachableReader_AndKeepsNoneAlive()
    {
        var ctx = Evaluator.EvalCtx.Empty;
        var reused = new Evaluator.AliasCellInputs(10, ctx.Budget);
        var reader = new Evaluator.AliasCellInputs(20, ctx.Budget);
        Assert.Null(reused.Admit(0, null, reader));
        var dropped = AdmitADroppedReader(reused, ctx.Budget);

        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();

        Assert.False(dropped.TryGetTarget(out _));
        // A read made now, through an activation both cells' establishment saw: recorded on both.
        Assert.False(reused.Note(5));
        Assert.True(reused.DependsBelow(6));
        Assert.True(reader.DependsBelow(6));
        Assert.False(reader.DependsBelow(5));
        // A read through an activation recorded after the reused cell was established is its own work.
        Assert.False(reused.Note(15));
        Assert.False(reused.DependsBelow(5));
        GC.KeepAlive(reader);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static WeakReference<Evaluator.AliasCellInputs> AdmitADroppedReader(
        Evaluator.AliasCellInputs reused, EvaluationBudget budget)
    {
        var reader = new Evaluator.AliasCellInputs(30, budget);
        Assert.Null(reused.Admit(0, null, reader));
        return new WeakReference<Evaluator.AliasCellInputs>(reader);
    }

    [Fact]
    public void R1_AReachableReaderReceivesLateReadsThroughACollectedIntermediateCell()
    {
        var budget = Evaluator.EvalCtx.Empty.Budget;
        var source = new Evaluator.AliasCellInputs(10, budget);
        var reader = new Evaluator.AliasCellInputs(30, budget);
        var intermediate = ForwardThroughIntermediate(source, reader, budget);

        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.False(intermediate.TryGetTarget(out _));

        Assert.Null(reader.Admit(8, new(5, new(7)), null));
        budget.EnterServing(new(6));
        try
        {
            Assert.False(source.Note(6)); // Served only.
            Assert.False(source.Note(7)); // Admitted only.
        }
        finally { budget.ExitServing(); }
        budget.EnterServing(new(5));
        Assert.True(source.Note(5));
        budget.ExitServing();
        Assert.False(reader.DependsBelow(6));
        Assert.False(source.Note(5));
        Assert.True(reader.DependsBelow(8));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void R1_ACollectedReadersAdmissionStillJudgesALiveSourcesLaterRead(bool admitReaderFirst)
    {
        var budget = Evaluator.EvalCtx.Empty.Budget;
        var source = new Evaluator.AliasCellInputs(10, budget);
        var reader = AdmitTransientReader(source, budget, admitReaderFirst);

        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.False(reader.TryGetTarget(out _));

        budget.EnterServing(new(4, new(6)));
        try
        {
            // Only serials below the reader's establishment watermark (5) are its inputs.
            Assert.False(source.Note(6));
            Assert.True(source.Note(4));
        }
        finally { budget.ExitServing(); }
        Assert.False(source.DependsBelow(5));
        Assert.False(source.Note(4));
        Assert.True(source.DependsBelow(5));
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static WeakReference<Evaluator.AliasCellInputs> AdmitTransientReader(
        Evaluator.AliasCellInputs source, EvaluationBudget budget, bool admitReaderFirst)
    {
        var reader = new Evaluator.AliasCellInputs(5, budget);
        if (admitReaderFirst)
            Assert.Null(reader.Admit(8, new(4, new(6)), null));
        Assert.Null(source.Admit(0, null, reader));
        if (!admitReaderFirst)
            Assert.Null(reader.Admit(8, new(4, new(6)), null));
        return new WeakReference<Evaluator.AliasCellInputs>(reader);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static WeakReference<Evaluator.AliasCellInputs> ForwardThroughIntermediate(
        Evaluator.AliasCellInputs source, Evaluator.AliasCellInputs reader, EvaluationBudget budget)
    {
        var intermediate = new Evaluator.AliasCellInputs(20, budget);
        Assert.Null(source.Admit(0, null, intermediate));
        Assert.Null(intermediate.Admit(0, null, reader));
        return new WeakReference<Evaluator.AliasCellInputs>(intermediate);
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public async Task R1_AThrowingDemandRestoresItsReadersWatermark(bool asynchronous, bool cancel)
    {
        var root = Evaluator.EvalCtx.Empty;
        var level = new ScopeCtx(null, [], [], ["y"]) { Activation = ParameterActivation.Capture(["y"], root, []) };
        var ctx = root.Detach(root.Budget.ActivationWatermark, level);
        var budget = ctx.Budget;
        Exception failure = cancel ? new OperationCanceledException() : new InvalidOperationException("host failure");
        var calls = 0;
        EvalResult<Evaluator.CountedResult> Fail()
        {
            calls++;
            Assert.True(budget.ServingDetached?.Contains(level.Activation!.Serial));
            Assert.True(budget.ServingDetached?.Contains(30));
            throw failure;
        }

        var cell = new NeedCell(Fail, async () => { await Task.Yield(); return Fail(); });
        budget.EnterServing(new(30));
        try
        {
            for (var i = 0; i < 2; i++)
            {
                var thrown = asynchronous
                    ? await Record.ExceptionAsync(async () => await Evaluator.RetainedCellValueAsync(cell, ctx))
                    : Record.Exception(() => Evaluator.RetainedCellValue(cell, ctx));
                Assert.Same(failure, thrown);
                Assert.Equal(30, budget.ServingDetached!.Serial);
                Assert.Null(budget.ServingDetached.Next);
            }
            Assert.Equal(1, calls);
        }
        finally { budget.ExitServing(); }
        Assert.Null(budget.ServingDetached);
    }

    /// <summary>
    /// PER-CALL RECLAMATION (independent review 050804fe, finding 4). Each call reads ONE run-scoped retained
    /// cell from a retained cell of its own. The run-scoped cell's record must keep no completed call
    /// reachable: with the run's stores still held, the live call partitions after a full collection do not
    /// grow with the number of completed calls — the same bound for 32 and for 512 calls, and the bound of
    /// the old reuse path. (The value and the number of cells established are the calls' own.)
    /// </summary>
    [Fact]
    public void R1_ARunScopedCellReadByEveryCall_KeepsNoCompletedCallReachable()
    {
        const int MaxLivePartitions = 4;
        foreach (var calls in new[] { 32, 512 })
        {
            var (judgedLive, judgedAdded, judgedValue) = LiveAliasPartitionsAfter(calls, judged: true);
            var (unjudgedLive, unjudgedAdded, unjudgedValue) = LiveAliasPartitionsAfter(calls, judged: false);

            Assert.Equal((9 * calls).ToString(CultureInfo.InvariantCulture), judgedValue);
            Assert.Equal(judgedValue, unjudgedValue);
            Assert.Equal(calls + 1, judgedAdded);
            Assert.Equal(unjudgedAdded, judgedAdded);
            Assert.InRange(unjudgedLive, 0, MaxLivePartitions);
            Assert.InRange(judgedLive, 0, MaxLivePartitions);
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static (int Live, long Added, string Value) LiveAliasPartitionsAfter(int calls, bool judged)
    {
        using var oldPath = judged ? null : DetachedEvaluationTestSeam.DisableRetainedCellJudgment();
        var budget = RunForItsBudget(Parsed(RunScopedCellReadByEveryCall(calls)), out var value);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        var live = budget.AliasBindingCells.LivePartitionCount();
        var added = budget.AliasBindingCells.AddedCount;
        GC.KeepAlive(budget);
        return (live, added, value);
    }

    // The run in its own frame, so that nothing of it but the budget is reachable from the caller's.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvaluationBudget RunForItsBudget(Expr program, out string value)
    {
        var (result, budget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        value = AsyncEvaluationHarness.NeutralOf(result).Replace("ok raw=", "", StringComparison.Ordinal).Replace(" n=1", "", StringComparison.Ordinal);
        return budget;
    }

    // ── 5e. Returned callables across detached reads ────────────────────────────────────────────

    /// <summary>
    /// THE ROOT WITNESS (<c>artifacts/validation/r1-repair/baseline-closure-cases.txt</c>): <c>Build</c> returns
    /// a callable whose body captures <c>Build</c>'s own <c>z</c>, and the front end classifies both <c>B</c> and
    /// <c>Observe</c> exported, correctly — neither reads an input of any call around it. Until November 2026 an
    /// exported evaluation detached EVERY activation recorded before it started: with the rows <c>B(2), Observe</c>
    /// the row established <c>B</c>'s cell first, recording <c>Build</c>'s activation, and <c>Observe</c>'s detached
    /// evaluation then refused <c>z</c> (<c>UnknownName(z)</c>) although that activation is the returned callable's
    /// own, while <c>Observe, B(2)</c> gave <c>(6, 7)</c>. A detached evaluation now detaches only the activations of
    /// the levels ENCLOSING its binding (<c>EvalCtx.DetachedOwners</c>; Lean <c>EvalCtx.detachedOwners</c>).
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
    /// A local-only alias in the returned callable's own level (ledger R-1): its retained cell records the
    /// read of <c>Mk</c>'s <c>y</c>, an activation recorded before <c>Observe</c> started that encloses no binding
    /// <c>Observe</c> evaluates, so the reuse judgment admits <c>Observe</c> (<c>CellInputs.dependsFor</c>).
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

    /// <summary>A retained cell's ROW invokes another cell's returned callable: the read of <c>Build</c>'s <c>z</c> is recorded on <c>B</c>.</summary>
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
    /// classify exported, and the value every route gives — the value of a run without detachment
    /// (<see cref="ReturnedCallable_KeepsTheValueOfAnAttachedRun"/>).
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
            // The reader's own enclosing call (K's activation) is recorded AFTER the cell's read of Mk's y: the record
            // keeps every read (CellInputs.reads), and the reader detaches none of them.
            "a reader whose own call was recorded after the level's read",
            ReturnedCallableLevelAlias.Replace("Observe = B(5) + 0\n", "K(v) = {\n  Observe = B(5) + 0\n  Observe, v\n}\n", StringComparison.Ordinal) + "B(5), K(3)\n",
            ["B", "K.Observe"], "ok raw=S[6, S[6, 3]] n=2"
        },
    };

    /// <summary>
    /// A CORRECTLY CLASSIFIED RETURNED CALLABLE KEEPS ITS VALUE ACROSS DETACHED READS, in both row orders, at the
    /// root and inside a call, for fresh calls and for an exported reader that reads the callable again, on
    /// every route including the genuinely suspending one. The front end itself classifies the readers exported
    /// (<see cref="ExportedAlready"/>). Every run leaves no detached evaluation served.
    /// </summary>
    [Theory]
    [MemberData(nameof(ReturnedCallableCases))]
    public async Task ReturnedCallable_KeepsItsValue_InEveryRowOrder_OnEveryRoute(string name, string source, string[] exported, string expected)
    {
        var program = ExportedAlready(source, exported);

        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin, Route.Suspending })
        {
            var (result, budget) = await RunWithBudget(program, route);
            Assert.True(expected == AsyncEvaluationHarness.NeutralOf(result), $"{name} on {route}: {AsyncEvaluationHarness.NeutralOf(result)}");
            Assert.Null(budget.ServingDetached);
        }
    }

    /// <summary>
    /// NEUTRALITY: each returned-callable program gives the value, steps, depth, materialized items and ticks of a
    /// run without detachment (<see cref="DetachedEvaluationTestSeam.DisableDetachment"/>), on the generic route
    /// where every read is charged.
    /// </summary>
    [Theory]
    [MemberData(nameof(ReturnedCallableCases))]
    public void ReturnedCallable_KeepsTheValueOfAnAttachedRun(string name, string source, string[] exported, string expected)
    {
        var program = ExportedAlready(source, exported);

        var (detached, detachedBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        EvalResult<Evaluator.CountedResult> attached;
        EvaluationBudget attachedBudget;
        using (DetachedEvaluationTestSeam.DisableDetachment())
            (attached, attachedBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);

        Assert.True(expected == AsyncEvaluationHarness.NeutralOf(detached), name);
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(attached), AsyncEvaluationHarness.NeutralOf(detached));
        Assert.Equal(attachedBudget.ConsumedSteps, detachedBudget.ConsumedSteps);
        Assert.Equal(attachedBudget.PeakDepth, detachedBudget.PeakDepth);
        Assert.Equal(attachedBudget.MaterializedItems, detachedBudget.MaterializedItems);
        Assert.Equal(attachedBudget.TickCount, detachedBudget.TickCount);
    }

    /// <summary>
    /// PER-CALL ISOLATION: every call of <c>F</c> has its own <c>B</c>, its own activation of <c>Build</c> and its
    /// own exported <c>T</c> of that activation, which the row and the detached <c>Observe</c> share within the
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
    /// A GENUINELY UNAVAILABLE ENCLOSING INPUT IS STILL REFUSED. The callable reads <c>F</c>'s <c>y</c> too, so the
    /// front end classifies <c>B</c> and <c>Observe</c> local-only; forced exported, <c>F</c>'s activation encloses
    /// the binding being evaluated detached, and the read of <c>y</c> through the returned callable is
    /// <c>UnknownName(y)</c> in both row orders — with <c>Observe</c> alone forced, too.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task ReturnedCallable_ReadingTheEnclosingCallsInput_IsStillRefused(Route route)
    {
        foreach (var rows in new[] { "B(2), Observe", "Observe, B(2)" })
        {
            var source = ReturnedCallableReadingY.Replace("ROWS", rows, StringComparison.Ordinal);
            await AssertRefusedFor("y", MisExposed(source, "F.B", "F.Observe"), route, "F");
            await AssertRefusedFor("y", MisExposed(source, "F.Observe"), route, "F");
        }
    }

    /// <summary>
    /// A falsely exported member DECLARED INSIDE the returned callable's level, read through the callable, is
    /// still refused: its own detached evaluation detaches <c>Build</c>'s activation, an enclosing call of
    /// <c>Q</c>, so <c>z</c> is <c>UnknownName(z)</c> in both row orders. Only the bindings a detached evaluation
    /// evaluates decide what it detaches, not the activations a callable happens to be wired under.
    /// </summary>
    [Theory]
    [MemberData(nameof(RoutesWithSuspension))]
    public async Task ReturnedCallable_AMisExposedMemberOfItsLevel_IsStillRefused(Route route)
    {
        var level = ReturnedCallableRoot.Replace("  G(x) = x + z", "  Q = z + 1\n  G(x) = x + Q", StringComparison.Ordinal);
        foreach (var rows in new[] { "B(2), Observe\n", "Observe, B(2)\n" })
            await AssertRefusedFor("z", MisExposed(level + rows, "Build.Q"), route, "Build");
    }

    /// <summary>
    /// CLEANUP: each call's detached reader of a returned callable keeps no completed call reachable — the live alias
    /// partitions after a full collection do not grow with the number of calls, as without detachment.
    /// </summary>
    [Fact]
    public void ReturnedCallable_ReadByEveryCall_KeepsNoCompletedCallReachable()
    {
        const int MaxLivePartitions = 4;
        foreach (var calls in new[] { 32, 512 })
        {
            var program = ReturnedCallableInner.Replace("ROWS", "B(2) + Observe - y", StringComparison.Ordinal)
                + "Step(n) = F(n) + n\nrepeat(Step(0), " + calls.ToString(CultureInfo.InvariantCulture) + ")\n";
            var (detachedLive, detachedValue) = LiveAliasPartitionsAfterRun(program, detach: true);
            var (attachedLive, attachedValue) = LiveAliasPartitionsAfterRun(program, detach: false);

            Assert.Equal("13", detachedValue);
            Assert.Equal(attachedValue, detachedValue);
            Assert.InRange(attachedLive, 0, MaxLivePartitions);
            Assert.InRange(detachedLive, 0, MaxLivePartitions);
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static (int Live, string Value) LiveAliasPartitionsAfterRun(string source, bool detach)
    {
        using var attached = detach ? null : DetachedEvaluationTestSeam.DisableDetachment();
        var budget = RunForItsBudget(Parsed(source), out var value);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        var live = budget.AliasBindingCells.LivePartitionCount();
        GC.KeepAlive(budget);
        return (live, value);
    }

    /// <summary>
    /// A DIRECT read of an unavailable captured parameter <paramref name="name"/>: <c>UnknownName</c> with the detached-parameter
    /// context, which names <paramref name="enclosingCall"/>, the call whose input the parameter is.
    /// </summary>
    private static async Task AssertRefusedFor(string name, Expr program, Route route, string enclosingCall)
    {
        var result = await Run(program, route);
        Assert.True(result.IsError, AsyncEvaluationHarness.NeutralOf(result));
        var unknown = Assert.IsType<EvalError.UnknownName>(result.Error.UnwrapContext());
        Assert.Equal(name, unknown.Name);
        Assert.Contains(Contexts(result.Error), context =>
            context is TextErrorContext { Message: var message } && message == Evaluator.DetachedParameterMessage(name, enclosingCall));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void RetainedMemberAccessRecordsBothRequiredOwners(bool useDepths)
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
        var watermark = root.Budget.ActivationWatermark;
        var record = new Evaluator.AliasCellInputs(watermark, root.Budget);
        var ctx = root.Push(container, inner).MarkInputRecord(record);
        Assert.True(Evaluator.IsAccessibleFrom(member, container, ctx, out var admitted));
        Assert.Equal(0, admitted);

        // A site that detaches a required owner is refused through it and reports that owner: the first one in
        // requirement order (x's, the outer call), and the only detached one when the first is usable.
        var site = root.Push(container, inner);
        Assert.False(Evaluator.IsAccessibleFrom(member, container, site.Detach(watermark, inner), out var first));
        Assert.Equal(outer.Activation!.Serial, first);
        var innerAlone = new ScopeCtx(null, [], [], ["y"]) { Activation = inner.Activation };
        Assert.False(Evaluator.IsAccessibleFrom(member, container, site.Detach(watermark, innerAlone), out var only));
        Assert.Equal(inner.Activation!.Serial, only);
        // An owner that is merely absent from the site's chain refuses the access without a detached activation.
        Assert.False(Evaluator.IsAccessibleFrom(member, container, root.Push(container, outer), out var absent));
        Assert.Equal(0, absent);

        // A refused reuse records the detached call it depends on; of several, the innermost (the greatest serial),
        // whatever order the reads were recorded in.
        foreach (var owner in new[] { outer, inner })
        {
            var refused = Assert.IsType<EvalError.LocalOnlyProperty>(record.Admit(watermark, new(owner.Activation!.Serial), null));
            Assert.Equal(owner.Activation!.Serial, refused.DetachedOwnerSerial);
        }
        var both = new Evaluator.DetachedOwnerSet(outer.Activation!.Serial, new(inner.Activation!.Serial));
        Assert.Equal(inner.Activation!.Serial, Assert.IsType<EvalError.LocalOnlyProperty>(record.Admit(watermark, both, null)).DetachedOwnerSerial);
        Assert.Null(record.Admit(watermark, null, null));

        var cold = new Evaluator.AliasCellInputs(watermark, root.Budget);
        var newer = new Evaluator.DetachedOwnerSet(inner.Activation!.Serial);
        Assert.Null(cold.Admit(watermark, newer, null));
        root.Budget.EnterServing(newer);
        try
        {
            // The served detached evaluation refuses the access through the owner it detaches, and reports that owner.
            Assert.False(Evaluator.IsAccessibleFrom(member, container, ctx.MarkInputRecord(cold), out var late));
            Assert.Equal(inner.Activation!.Serial, late);
        }
        finally { root.Budget.ExitServing(); }
        Assert.Null(cold.Admit(watermark, new(outer.Activation!.Serial), null));
    }

    // ── 6. The mutation guard ──────────────────────────────────────────────────────────────────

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

    public static TheoryData<string, string, string, string> AttachedOutcomes() => new()
    {
        { EnclosingRead + "F(1)\n", "F.P", "ok raw=10 n=1", "err unknownName" },
        { EnclosingRead + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2", "err unknownName" },
        { StructuralStep + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2", "err localOnlyProperty" },
        { OpenedStep + "F(1), F(2)\n", "F.P", "ok raw=S[10, 20] n=2", "err localOnlyProperty" },
        { Closure + "F(1), F(2)\n", "F.P", "ok raw=S[2, 3] n=2", "err unknownName" },
        { ExplicitCall + "F(1), F(2)\n", "F.P", "ok raw=S[20, 40] n=2", "err unknownName" },
        { LocalOnlyHit + "F(1), F(2)\n", "F.P", "ok raw=S[21, 41] n=2", "err localOnlyProperty" },
        { LoopTemp + "Step(0).repeat(3)\n", "Step.T", "ok raw=3 n=1", "err unknownName" },
        { RuntimeAlias + "F(1), F(2)\n", "F.A", "ok raw=S[6, 10] n=2", "err unknownName" },
        // THE WRONG SHARED VALUE detachment still prevents: the second call is served the first call's 6.
        { RunScopedReader + "F(1), F(2)\n", "F.P", "ok raw=S[S[6, 6], S[10, 6]] n=2", "err unknownName" },
    };

    /// <summary>
    /// THE MUTATION GUARD. With detachment disabled NONE of the mis-exposed trees is refused: each
    /// evaluates attached to the call that reads it, so this test and the refusal tests above cannot
    /// both pass unless detachment is what produces the refusal.
    /// <para>What the attached trees compute changed with the inner-property lifetime rule. An inner
    /// property's binding now belongs to its owning call, so the first nine rows compute what the
    /// correctly classified program computes (<see cref="CorrectlyClassified_TheSameProgramsKeepTheirIntendedValues"/>;
    /// before that rule each published the first call's value run-wide and served it to the next
    /// call: <c>(10, 10)</c>, <c>(2, 2)</c>, <c>(20, 30)</c>, <c>(21, 31)</c>, <c>1</c>,
    /// <c>(6, 6)</c>). The last row is the wrong shared value that remains reachable without
    /// detachment: the run-scoped reader <c>B</c> establishes the OUTSIDE binding of <c>F.P</c> from
    /// inside the first call, through that call's retained alias cell, and <c>B</c>'s run-scoped
    /// value is served to the second call — <c>(10, 6)</c>. The correctly classified program refuses
    /// that read (<c>B</c> reads a local-only member from outside its owner).</para>
    /// </summary>
    [Theory]
    [MemberData(nameof(AttachedOutcomes))]
    public async Task WithoutDetachment_TheSameTreesAreNotRefused(string source, string misExposed, string attachedValue, string refusal)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            string attached;
            using (DetachedEvaluationTestSeam.DisableDetachment())
                attached = await Observe(MisExposed(source, misExposed), route);

            Assert.Equal(attachedValue, attached);
            Assert.Equal(refusal, await Observe(MisExposed(source, misExposed), route));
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
    /// A READ FROM OUTSIDE THE OWNER'S CALL needs no detachment to be refused: since the
    /// inner-property lifetime rule the outside binding is separate from every call's, so a call's
    /// value is never served to it, and its own evaluation finds no activation of the owner. (Until
    /// that rule, with detachment disabled, the first call's value was published run-wide and the
    /// structural and opened rows returned <c>(10, 10)</c>.)
    /// </summary>
    [Theory]
    [InlineData(EnclosingRead + "F(1), F.P\n", "F.P", "err unknownName")]
    [InlineData(StructuralStep + "F(1), F.P\n", "F.P", "err localOnlyProperty")]
    [InlineData(OpenedStep + "F(1), F.P\n", "F.P", "err localOnlyProperty")]
    [InlineData(RuntimeAlias + "F(1), F.A(5)\n", "F.A", "err unknownName")]
    public async Task OutsideRead_IsRefused_WithAndWithoutDetachment(string source, string misExposed, string refusal)
    {
        foreach (var route in new[] { Route.Optimized, Route.Generic, Route.AsyncTwin })
        {
            string attached;
            using (DetachedEvaluationTestSeam.DisableDetachment())
                attached = await Observe(MisExposed(source, misExposed), route);

            Assert.Equal(refusal, attached);
            Assert.Equal(refusal, await Observe(MisExposed(source, misExposed), route));
        }
    }

    /// <summary>The intended values of the same programs, correctly classified: detachment changes none of them.</summary>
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

    // ── 7. Neutrality pins: correctly classified programs, exact values ────────────────────────

    /// <summary>
    /// The audit's neutrality probes: detachment changes nothing of a correctly classified program
    /// (<see cref="NeutralityPin_ChargesWhatAnAttachedRunCharges"/> compares each with its attached
    /// run). <c>n1</c>, <c>n2</c>, <c>b2</c> and <c>l1</c> hold the values <c>main</c> had before
    /// EXPORTED-DETACHED. <c>h3</c>, <c>n3</c> and <c>b1</c> hold the values of the inner-property
    /// lifetime rule, the second delta of the follow-up: every call of <c>F</c> has fresh bindings,
    /// so <c>T</c> ticks in each call (<c>(2, 4)</c>; <c>(3, 5, 4)</c> with the separate outside
    /// binding of <c>F.P</c>) and the exported alias <c>A</c> has one binding cell per call, whose
    /// receiver ticks again in the second (<c>((3, 2, 2), (4, 2, 4))</c>). At the detachment-only
    /// boundary of that follow-up — one run-wide entry and one run-wide cell — they were
    /// <c>(2, 3)</c>, <c>(3, 4, 2)</c> and <c>((3, 2, 2), (4, 2, 3))</c>, unchanged from <c>main</c>.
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

    /// <summary>
    /// A neutrality pin's charges are the ones a run without detachment makes (I2): the same steps,
    /// depth, materialized items and tick count, on the generic route where every read is charged.
    /// </summary>
    [Theory]
    [MemberData(nameof(NeutralityPins))]
    public void NeutralityPin_ChargesWhatAnAttachedRunCharges(string name, string source, string expected)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

        var (detached, detachedBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        EvalResult<Evaluator.CountedResult> attached;
        EvaluationBudget attachedBudget;
        using (DetachedEvaluationTestSeam.DisableDetachment())
            (attached, attachedBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);

        Assert.True(expected == AsyncEvaluationHarness.NeutralOf(detached), name);
        Assert.Equal(AsyncEvaluationHarness.NeutralOf(attached), AsyncEvaluationHarness.NeutralOf(detached));
        Assert.Equal(attachedBudget.ConsumedSteps, detachedBudget.ConsumedSteps);
        Assert.Equal(attachedBudget.PeakDepth, detachedBudget.PeakDepth);
        Assert.Equal(attachedBudget.MaterializedItems, detachedBudget.MaterializedItems);
        Assert.Equal(attachedBudget.TickCount, detachedBudget.TickCount);
    }

    // ── 8. The watermark carrier ───────────────────────────────────────────────────────────────

    [Fact]
    public void Watermark_IsZeroOutsideEveryExportedEvaluation_AndInheritedByEveryDerivedContext()
    {
        var algorithm = new Algorithm.User(null, [], [], [], OutputBundle.Empty);
        var root = Evaluator.EvalCtx.Empty;

        Assert.Equal(0, root.DetachedBefore);
        Assert.Equal(0, root.Push(algorithm).DetachedBefore);

        var detached = root.Push(algorithm).Detach(7, null);
        Assert.Equal(7, detached.DetachedBefore);
        Assert.Empty(detached.NeedEnv);
        Assert.Same(algorithm, detached.Head);
        Assert.Single(detached.CallStack);

        // A pushed head, and a head pushed above it, carry the watermark.
        var pushed = detached.Push(algorithm).Push(algorithm);
        Assert.Equal(7, pushed.DetachedBefore);
        Assert.Equal(3, pushed.CallStack.Count);
        Assert.All(pushed.CallStack, level => Assert.Same(algorithm, level));

        // A nested detachment never lowers the watermark and may raise it.
        Assert.Equal(7, pushed.Detach(3, null).DetachedBefore);
        Assert.Equal(9, pushed.Detach(9, null).DetachedBefore);
        Assert.Equal(9, detached.Detach(8, null).Detach(9, null).Detach(2, null).DetachedBefore);
        Assert.Single(detached.Detach(8, null).Detach(9, null).CallStack);
    }

    /// <summary>
    /// THE DETACHED OWNERS (RETURNED CALLABLES ACROSS DETACHED READS): below the watermark only an activation of the
    /// detached binding's declaring chain — an enclosing call — is detached. The owners ride on every derived
    /// context: a pushed head, a nested detachment (which adds its own), an input-record marker (sharing one slot
    /// with the record) and a reattached context, where the lowered watermark admits them. A chain with no activated
    /// level adds nothing.
    /// </summary>
    [Fact]
    public void DetachedOwners_AreTheBindingsEnclosingCalls_AndRideOnEveryDerivedContext()
    {
        var root = Evaluator.EvalCtx.Empty;
        var enclosing = new ScopeCtx(null, [], [], ["y"]) { Activation = ParameterActivation.Capture(["y"], root, []) };
        var returned = new ScopeCtx(null, [], [], ["z"]) { Activation = ParameterActivation.Capture(["z"], root, []) };
        var algorithm = new Algorithm.User(null, [], [], [], OutputBundle.Empty);
        var watermark = root.Budget.ActivationWatermark;
        var enclosingActivation = enclosing.Activation!;
        var returnedActivation = returned.Activation!;

        var detached = root.Push(algorithm).Detach(watermark, enclosing);
        Assert.True(Evaluator.IsDetached(enclosingActivation, detached));
        Assert.False(Evaluator.IsDetached(returnedActivation, detached));
        Assert.False(Evaluator.IsDetached(enclosingActivation, root.Push(algorithm).Detach(enclosingActivation.Serial, enclosing)));

        var pushed = detached.Push(algorithm);
        Assert.True(Evaluator.IsDetached(enclosingActivation, pushed));
        Assert.False(Evaluator.IsDetached(returnedActivation, pushed));

        var nested = pushed.Detach(watermark, returned);
        Assert.True(Evaluator.IsDetached(returnedActivation, nested));
        Assert.True(Evaluator.IsDetached(enclosingActivation, nested));

        var record = new Evaluator.AliasCellInputs(watermark, root.Budget);
        var marked = nested.MarkInputRecord(record);
        Assert.Same(record, marked.InputRecord);
        Assert.Same(record, marked.Push(algorithm).InputRecord);
        Assert.True(Evaluator.IsDetached(enclosingActivation, marked.Push(algorithm)));
        Assert.True(Evaluator.IsDetached(returnedActivation, marked.Push(algorithm).Detach(watermark, null)));

        var reattached = marked.Reattach(enclosingActivation.Serial);
        Assert.False(Evaluator.IsDetached(enclosingActivation, reattached));
        Assert.Same(record, reattached.InputRecord);
        Assert.Same(marked.DetachedOwners, reattached.DetachedOwners);

        Assert.Null(root.Detach(watermark, new ScopeCtx(null, [], [], ["w"])).DetachedOwners);
        Assert.Null(root.Detach(watermark, null).DetachedOwners);
    }

    [Fact]
    public void DetachedEvaluation_KeepsTheReadersBindingIdentity_AndItsInputsOnly()
    {
        var root = Evaluator.EvalCtx.Empty;
        IReadOnlyList<(string Name, Result Value)> readerValues = [("x", new Result.Atom(1))];

        var detached = Evaluator.DetachedEvaluation(root, readerValues, null, out var values);

        Assert.Empty(values);
        Assert.NotEqual(0, detached.DetachedBefore);
        Assert.Same(Evaluator.BindingContextIdentity(root, readerValues), Evaluator.BindingContextIdentity(detached, values));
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
    /// tree whose sibling runs detached.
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

    private static IEnumerable<ErrorContext> Contexts(EvalError error)
    {
        for (var current = error; current is EvalError.WithContext wrapped; current = wrapped.Inner)
            yield return wrapped.ErrorContext;
    }

    // Whether a frame is the detached-parameter context of `name`, whichever enclosing call it names (negative pins).
    private static bool IsDetachedParameterFrame(ErrorContext context, string name)
        => context is TextErrorContext { Message: var message }
            && message.StartsWith($"parameter '{name}' is an input of the enclosing call", StringComparison.Ordinal);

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
