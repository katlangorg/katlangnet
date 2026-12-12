using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// K1-08 (September 2026): a <see cref="PropertyExposure.LocalOnlyCapturedAncestorParameters"/>
/// member is LOCAL-CONTEXT-DEPENDENT, never universally hidden. The ONE accessibility law
/// (<c>Evaluator.IsAccessibleFrom</c>, Lean <c>memberAccessible?</c>) admits an access exactly
/// when the site — the algorithm whose body is being evaluated — lies inside the owner of every
/// parameter the member captures (<see cref="Property.RequiredAncestorParameters"/>), the owner
/// retained by semantic identity across shadowing and repeated activations. Structural dot access, dotted <c>open</c> paths, and <c>open</c>-provided names
/// SELECT by declaration/visibility alone and apply the law afterwards, so the front end, the
/// editor, the sync evaluator, and the async twin all agree on what a name selects.
///
    /// <para>The open PROVIDER rule is separate: an algorithm with a nonempty effective parameter
    /// list, or a clause family, cannot be opened at all — a front-end
/// <see cref="DiagnosticCode.IllegalInOpen"/> at the open target, and <c>illegalInOpen</c> at
/// open resolution in both engines.</para>
/// </summary>
public class LocalMemberAccessTests
{
    [Theory]
    [InlineData("n")]
    [InlineData("m")]
    public async Task NavigatedOpenCapture_PreservesOwnerAndCallBoundary(string outerParameter)
    {
        // The opened capture can never pass where it is written: neither the outer call nor a same-named outer parameter
        // owns it, so the program is refused before it runs (Option B, 2026-12-09; formerly refused when the read ran).
        var source = $"Outer({outerParameter}) = {{\n Mid(n) = {{ public Lib = {{ public X = n }}\n 0 }}\n P = if(true, {{ open Mid.Lib\n X }}, 10)\n Read = Outer.P\n Read\n}}\nOuter(5)";
        Assert.Contains("parameter 'n' of `Mid`, and no call of `Mid` can be active", RefusedBeforeRunning(source, "X").Message, StringComparison.Ordinal);
        await AssertSyncAndAsyncAgree(source);
        // In a branch that does not run the read still requires nothing of `P` (E-18 owner decision Q1, 2026-11-14),
        // and it is refused before running all the same (Option B reversed Q1's "an impossible path that does not run
        // fails nothing": formerly 10).
        var untaken = $"Outer({outerParameter}) = {{\n Mid(n) = {{ public Lib = {{ public X = n }}\n 0 }}\n P = if(false, {{ open Mid.Lib\n X }}, 10)\n Read = Outer.P\n Read\n}}\nOuter(5)";
        RefusedBeforeRunning(untaken, "X");
        await AssertSyncAndAsyncAgree(untaken);
        var inside = $"Outer({outerParameter}) = {{\n public Mid(n) = {{ public Lib = {{ public X = n }}\n Read = {{ open Outer.Mid.Lib\n X }}\n Read }}\n Mid(7)\n}}\nOuter(5)";
        Assert.Equal("7", Display(inside));
        await AssertSyncAndAsyncAgree(inside);
    }

    [Theory]
    [InlineData("n")]
    [InlineData("m")]
    public async Task NavigatedCapture_CannotBeReownedByAnUnusedSameNamedParameter(string outerParameter)
    {
        // `Mid.X` read in `Outer` can never pass: `Mid` is no static ancestor of `P`. It therefore charges `P` nothing
        // (E-18 owner decision Q1, 2026-11-14; formerly the fail-closed entry n@-1), and the outer parameter, whatever
        // its name, never owns it: the program is refused before it runs, the untaken read too (Option B, 2026-12-09;
        // formerly the read was refused when it ran, and the untaken one was an ordinary untaken error: 10).
        var source = $"Outer({outerParameter}) = {{\n Mid(n) = {{ public X = n\n 0 }}\n P = if(true, Mid.X, 10)\n Read = Outer.P\n Read\n}}\nOuter(5)";
        var p = NestedProperty(SourceProvenance.ParseAllowingNeverPassingReads(source).Root, "Outer", "P");
        Assert.Equal(PropertyExposure.Exported, p.Exposure);
        Assert.Empty(p.CaptureRequirements!);
        Assert.Contains("parameter 'n' of `Mid`, and no call of `Mid` can be active", RefusedBeforeRunning(source, "X").Message, StringComparison.Ordinal);
        await AssertSyncAndAsyncAgree(source);
        var untaken = $"Outer({outerParameter}) = {{\n Mid(n) = {{ public X = n\n 0 }}\n P = if(false, Mid.X, 10)\n Read = Outer.P\n Read\n}}\nOuter(5)";
        RefusedBeforeRunning(untaken, "X");
        await AssertSyncAndAsyncAgree(untaken);

        var inside = $"Outer({outerParameter}) = {{\n Mid(n) = {{ public X = n\n Read = Outer.Mid.X\n Read }}\n Mid(7)\n}}\nOuter(5)";
        Assert.Equal("7", Display(inside));
        await AssertSyncAndAsyncAgree(inside);
    }

    [Theory]
    [InlineData("n")]
    [InlineData("0")]
    public async Task PrivateDottedOpenMember_IsRejectedByVisibility(string output)
    {
        // Visibility is decided before any capture question: the front end refuses the
        // non-public step statically (audit #8), and the evaluator — handed the recovery tree
        // regardless — refuses the same step with notPublicProperty once a lookup demands it.
        var source = $"open Outer.Lib, Pub\nOuter(n) = {{\n Lib = {{ public X = 1\n {output} }}\n 0\n}}\nPub = {{ public Y = 2 }}\nY";
        var diagnostic = FrontEndRejection(source, DiagnosticCode.UnresolvedOpenTarget);
        Assert.Contains("property 'Lib' of 'Outer' is not public", diagnostic.Message, StringComparison.Ordinal);
        var runtime = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingDiagnostics(source).Root));
        var innermost = runtime.Error;
        while (innermost is EvalError.WithContext context) innermost = context.Inner;
        Assert.IsType<EvalError.NotPublicProperty>(innermost);
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public async Task OpenAndDot_DoNotEvaluateTheNamedProvidersOutput()
    {
        const string source = "Outer(n) = {\n Lib = { public X = 10\n n }\n P = { open Lib\n X }\n Q = Lib.X\n 0\n}\nOuter.P, Outer.Q";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "P").Exposure);
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "Q").Exposure);
        Assert.Equal("10\n10", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public void PropertyValueRewrite_PreservesTransitiveCaptureOwner()
    {
        const string source = "Outer(n) = {\n Q = n\n Mid(n) = { public X = Q\n 0 }\n Mid.X\n}\nOuter(5)";
        static Algorithm Rewrite(Algorithm algorithm) => algorithm is Algorithm.User user
            ? user with { Properties = user.Properties.Select(p => p.WithValue(Rewrite(p.Value))).ToArray() }
            : algorithm;
        var rewritten = Rewrite(SourceProvenance.ParseValid(source).Root);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(rewritten));
        Assert.False(result.IsError);
        Assert.Equal(new Result.Atom(5), result.Value);
    }

    [Theory]
    [InlineData("Outer(n) = {\n Lib = { public X = n }\n Step(n) = Lib.X + n\n repeat(Step(0), 2)\n}\nOuter(5), Outer(7)", "10\n14")]
    [InlineData("Inc(x) = x + 1\nTen(x) = x * 10\nOuter(f) = {\n Lib = { public X = f(2) }\n Read(f) = Lib.X\n Read(Ten)\n}\nOuter(Inc)", "3")]
    public async Task CaptureOwnerBinding_SurvivesLoopsAndAlgorithmChannelShadowing(string source, string expected)
    {
        Assert.Equal(expected, Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Theory]
    [InlineData("Mid.X")]
    [InlineData("Mid(7)")]
    public async Task TransitiveCapture_RetainsOwnerAcrossSameNamedBinder(string access)
    {
        var source = $"Outer(n) = {{\n Q = n\n Mid(n) = {{\n public X = Q\n X\n }}\n {access}\n}}\nOuter(5), Outer(9)";
        Assert.Equal("5\n9", Display(source));
        var member = NestedProperty(SourceProvenance.ParseValid(source).Root, "Outer", "Mid", "X");
        Assert.Equal([new CapturedParameterRequirement("n", 1)], member.CaptureRequirements);
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public async Task CaptureOfTwoSameNamedOwners_RequiresBothActivations()
    {
        const string prefix = "Outer(n) = {\n Q = n\n Mid(n) = {\n public X = Q + n\n X\n }\n";
        Assert.Equal("12", Display(prefix + "Mid(7)\n}\nOuter(5)"));
        var source = prefix + "Mid.X\n}\nOuter(5)";
        // `Mid.X` is written outside `Mid`: refused before running (Option B, 2026-12-09; formerly when it ran).
        RefusedBeforeRunning(source, "X");
        var member = NestedProperty(SourceProvenance.ParseAllowingNeverPassingReads(source).Root, "Outer", "Mid", "X");
        Assert.Equal([new CapturedParameterRequirement("n", 0), new CapturedParameterRequirement("n", 1)], member.CaptureRequirements);
        await AssertSyncAndAsyncAgree(source);
    }

    [Theory]
    [InlineData("Inner.X")]
    [InlineData("{ open Inner\n X }")]
    public async Task ShadowingCallee_CannotReplaceCapturedOwnerBinding(string access)
    {
        var source = $"Outer(n) = {{\n Inner = {{ public X = n }}\n Read(n) = {access}\n Read(7)\n}}\nOuter(5), Outer(9)";
        Assert.Equal("5\n9", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Theory]
    [InlineData("H(f, k) = {\n F(0) = 0\n F(n) = H({ public X = n }, 0)\n G(0) = 0\n G(n) = f.X\n if(k != 0, F(k), G(7))\n}\nH({ public X = 0 }, 5)")]
    [InlineData("H(f, n) = if(n != 0, H({ public X = n }, 0), f.X)\nH({ public X = 0 }, 5)")]
    public async Task CapturedProvider_CannotEnterAnotherOwnerActivation(string source)
    {
        RunFailure(source, KatLangErrorCode.LocalOnlyProperty);
        await AssertSyncAndAsyncAgree(source);
    }

    // ── E-18 anchoring (owner decision 2026-11-13): a container fetched OUTSIDE its owner's call,
    // then read inside a call of that owner, reads that call's binding — never a same-named binding
    // of the reader or of a caller between them. Lean: `anchorChain`, CoreTests `anchored*`. ────────

    private const string StaticContainerOwner = "F(b, y) = {\n    p = {\n        Q = y\n        1\n    }\n";

    [Theory]
    [InlineData("    b.Q\n}\nF(F.p, 5)", "5")]
    // The reader's own parameter of the same name (formerly 99).
    [InlineData("    G(g, y) = g.Q\n    G(b, 99)\n}\nF(F.p, 5)", "5")]
    // A caller's between the owner and the reader (formerly 99).
    [InlineData("    G(g) = g.Q\n    H(h, y) = G(h)\n    H(b, 99)\n}\nF(F.p, 5)", "5")]
    // One static container, each call's own binding.
    [InlineData("    b.Q\n}\nF(F.p, 5), F(F.p, 9)", "S[5, 9]")]
    public async Task StaticContainer_ReadInsideItsOwnersCall_ReadsThatCallsBinding(string tail, string expected)
        => await AssertOnEveryRoute(StaticContainerOwner + tail, expected);

    [Theory]
    // `c` is written inside a call of `p`, but `p` was fetched outside every call of `F`: `c`'s chain
    // holds an activated `p` above a static `F`. An activation's context is never changed, so that
    // `F` stays static and reading `Q` is refused (formerly the reader's 99) …
    [InlineData("    p(k) = {\n        c = {\n            Q = y\n            1\n        }\n        F(c, 5)\n    }\n")]
    // … also through a runtime alias read in two calls of `F`, which must never share the one
    // activation of `p`'s alias cell or cache between them.
    [InlineData("    p(k) = {\n        c = {\n            Q = y.Id\n            1\n        }\n        F(c, 5), F(c, 9)\n    }\n")]
    public async Task StaticOwnerAboveAnActivatedLevel_IsRefused(string member)
    {
        var source = "Id(x) = x\nF(b, y) = {\n" + member + "    G(g, y) = g.Q\n    G(b, 99)\n}\nF.p(0)";
        SourceProvenance.ParseValid(source);
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", observation.Kind);
        Assert.StartsWith("LocalOnlyProperty:", Assert.Single(observation.Errors), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("P.Q")]
    [InlineData("F.p.Q")]
    public async Task RootAliasOfAStaticContainer_IsAnchoredLikeThePathWrittenInsideTheOwner(string read)
    {
        // `P = F.p` is fetched at the root; `F.p.Q` is written inside F. Both read F's 7, never G's 99.
        var source = $"P = F.p\nF(y) = {{\n    p = {{\n        Q = y\n        1\n    }}\n    G(y) = {read}\n    G(99)\n}}\nF(7)";
        await AssertOnEveryRoute(source, "7");
    }

    /// <summary>A clean parse, then one value on all six execution routes (<see cref="SixRouteAgreement"/>).</summary>
    private static async Task AssertOnEveryRoute(string source, string expected)
    {
        SourceProvenance.ParseValid(source);
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", observation.Kind);
        Assert.Equal(expected, observation.Value);
    }

    private static string Display(string source)
        => Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().ReplaceLineEndings("\n");

    private static KatLangError RunFailure(string source, KatLangErrorCode code)
    {
        SourceProvenance.ParseValid(source);
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(code, error.Code);
        return error;
    }

    /// <summary>
    /// The program holds a read that can never pass where it is written, so it is refused before it runs (the
    /// never-passing read, owner decision of 2026-12-09, Option B): every error is that refusal, and one names
    /// <paramref name="member"/>. Returns that one.
    /// </summary>
    private static KatLangError RefusedBeforeRunning(string source, string member)
    {
        var prefix = $"Property '{member}' on ";
        Assert.Contains(SourceProvenance.ParseAllowingNeverPassingReads(source).Diagnostics,
            diagnostic => diagnostic.Message.StartsWith(prefix, StringComparison.Ordinal));
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.All(failure.Errors, static error =>
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.EndsWith("can be active where this read is written.", error.Message, StringComparison.Ordinal);
        });
        return Assert.Single(failure.Errors, error => error.Message.StartsWith(prefix, StringComparison.Ordinal));
    }

    private static Diagnostic FrontEndRejection(string source, DiagnosticCode code)
    {
        var diagnostic = Assert.Single(SourceProvenance.ParseAllowingDiagnostics(source).Diagnostics);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        Assert.Equal(code, diagnostic.Code);
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.Equal(KatLangError.MapDiagnosticCode(code), Assert.Single(failure.Errors).Code);
        return diagnostic;
    }

    private static Property NestedProperty(Algorithm root, params string[] path)
    {
        var current = root;
        Property? property = null;
        foreach (var name in path)
        {
            property = Assert.Single(current.Properties, candidate => candidate.Name == name);
            current = property.Value;
        }

        return property!;
    }

    private static async Task AssertSyncAndAsyncAgree(string source)
    {
        var sync = KatLangEngine.Run(source);
        var asyncResult = await KatLangEngine.RunAsync(source);
        Assert.Equal(sync.GetType(), asyncResult.GetType());
        Assert.Equal(sync.ToDisplayString(), asyncResult.ToDisplayString());
    }

    // ── A/B: the decisive programs ──────────────────────────────────────────

    private const string DirectStructuralCapture = "Outer(n) = {\n    Inner = {\n        public X = n\n    }\n\n    Inner.X\n}\n\nOuter(5)";

    private const string DirectOpenCapture = "Outer(n) = {\n    open Inner\n\n    Inner = {\n        public X = n\n    }\n\n    X + 0\n}\n\nOuter(5)";

    [Fact]
    public async Task DirectLocalStructuralCapture_IsValidInsideTheOwner()
    {
        var root = SourceProvenance.ParseValid(DirectStructuralCapture).Root;
        var x = NestedProperty(root, "Outer", "Inner", "X");
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, x.Exposure);
        Assert.Equal(["n"], x.RequiredAncestorParameters);
        // Inner has no output that reads n: it is a self-contained namespace.
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "Inner").Exposure);

        Assert.Equal("5", Display(DirectStructuralCapture));
        await AssertSyncAndAsyncAgree(DirectStructuralCapture);
    }

    [Fact]
    public async Task DirectLocalOpenCapture_IsValidInsideTheOwner()
    {
        var root = SourceProvenance.ParseValid(DirectOpenCapture).Root;
        Assert.Equal(["n"], NestedProperty(root, "Outer", "Inner", "X").RequiredAncestorParameters);
        // The reference stays an ordinary lexical resolution; nothing is promoted.
        Assert.Equal(["n"], NestedProperty(root, "Outer").Value.Params);

        Assert.Equal("5", Display(DirectOpenCapture));
        await AssertSyncAndAsyncAgree(DirectOpenCapture);
    }

    // ── C: ordinary exported provider is unchanged ───────────────────────────

    [Fact]
    public void OrdinaryExportedProvider_IsUnchanged()
        => Assert.Equal("10", Display("Lib = {\n    public X = 10\n}\n\nA = {\n    open Lib\n    X\n}\n\nA"));

    // ── D/E/F: provider eligibility is distinct from minimum call arity ──────

    [Theory]
    [InlineData("Lib(p) = {\n    public X = p + 101\n    X\n}\n\nA = {\n    open Lib\n    X\n}\n\nA", "'Lib' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    [InlineData("Lib(p, q) = {\n    public X = p + q\n    X\n}\n\nA = {\n    open Lib\n    X\n}\n\nA", "'Lib' cannot be opened because open providers must have an empty effective parameter list (found: p, q)")]
    // An open through a reference opens its TARGET (M4★ OD-C), refused by the target's own rule.
    [InlineData("Lib(p) = p\nAlias = Lib\nA = { open Alias\n 1 }\nA", "'Alias' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    [InlineData("Lib(p) = p\nA(p) = { open Lib\n p }\nA(1)", "'Lib' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    [InlineData("Lib = { public Sub(p) = p }\nA = { open Lib.Sub\n 1 }\nA", "'Lib.Sub' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    // Inferred: Lib's output row makes `p` Lib's own parameter.
    [InlineData("Lib = {\n    public X = 1\n    p + 1\n}\n\nA = {\n    open Lib\n    X\n}\n\nA", "'Lib' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    // A clause family is ineligible by kind, independently of its call arity.
    [InlineData("F(0) = 1\nF(n) = 2\nA = {\n    open F\n    7\n}\nA", "'F' cannot be opened because it is a clause family, not a namespace.")]
    // The rule holds without any member being referenced.
    [InlineData("Lib(p) = {\n    public X = p + 101\n    X\n}\n\nA = {\n    open Lib\n    7\n}\n\nA", "'Lib' cannot be opened because open providers must have an empty effective parameter list (found: p)")]
    public void ParameterizedProvider_IsRefusedAtTheOpenTarget(string source, string fragment)
    {
        var diagnostic = FrontEndRejection(source, DiagnosticCode.IllegalInOpen);
        Assert.Contains(fragment, diagnostic.Message, StringComparison.Ordinal);
        // Reported at the open target's own span, never at a later member.
        Assert.Contains("open ", source.Split('\n')[Assert.NotNull(diagnostic.Span).Start.Line - 1], StringComparison.Ordinal);
    }

    [Fact]
    public void ParameterizedProvider_IsRefusedByTheEvaluatorToo()
    {
        // The unelaborated tree reaches the evaluator's own open resolution.
        var raw = SourceProvenance.ParseSyntaxValidRoot("Lib(p) = {\n    public X = p + 101\n    X\n}\nA = {\n    open Lib\n    X\n}\nA");
        var result = Evaluator.Run(new Expr.AlgorithmExpr(raw));
        Assert.True(result.IsError);
        var error = result.Error;
        while (error is EvalError.WithContext context) error = context.Inner;
        Assert.Contains("cannot be opened because open providers must have an empty effective parameter list", Assert.IsType<EvalError.IllegalInOpen>(error).Reason, StringComparison.Ordinal);
    }

    private const string CollectorOnly = "Only(*xs) = {\n    public V = 3\n    xs.count\n}";

    [Fact]
    public void ZeroArityClauseFamily_IsRefusedAsAnOpenProviderByKind()
    {
        var family = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.SequenceValue([]), new Algorithm.User(null, [], [], [], [new Expr.Num(7)]))]);
        var root = new Algorithm.User(null, [], [], [new Property("F", family)],
            [new Expr.Call(new Expr.Resolve("F"), OutputBundle.Empty)]);

        var call = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.False(call.IsError);
        Assert.Equal(new Result.Atom(7), call.Value);
        var demand = Evaluator.Run(new Expr.AlgorithmExpr(root with { Output = [new Expr.Resolve("F")] }));
        Assert.False(demand.IsError);
        Assert.Equal(new Result.Atom(7), demand.Value);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(root with
        {
            Opens = [new Expr.Resolve("F")],
            // Raw evaluator trees resolve opens when a lookup consults them.
            Output = [new Expr.Resolve("X")],
        }));
        Assert.True(result.IsError);
        var innermost = result.Error;
        while (innermost is EvalError.WithContext context) innermost = context.Inner;
        Assert.Equal("'F' cannot be opened because it is a clause family, not a namespace.",
            Assert.IsType<EvalError.IllegalInOpen>(innermost).Reason);
    }

    /// <summary>
    /// Q-58 confirms the collector refusal. X-27 corrected its diagnostic. A collector-only provider is
    /// still refused — MOD-04 asks for an EMPTY EFFECTIVE parameter list, and `*xs` is a
    /// parameter — but it does not "require arguments": without the open it reads as a value,
    /// binds an empty supply and exposes its member. The message states the rule that failed.
    /// </summary>
    [Fact]
    public void CollectorOnlyProvider_IsRefused_ForItsNonemptyParameterList_NotForArguments()
    {
        // The controls that made the old reason false.
        Assert.Equal("0", Display(CollectorOnly + "\nOnly"));
        Assert.Equal("0", Display(CollectorOnly + "\nOnly()"));
        Assert.Equal("3", Display(CollectorOnly + "\nOnly.V"));

        var source = "open Only\n\n" + CollectorOnly + "\n1";
        var diagnostic = FrontEndRejection(source, DiagnosticCode.IllegalInOpen);
        Assert.Equal(
            "'Only' cannot be opened because open providers must have an empty effective parameter list (found: xs).",
            diagnostic.Message);
        Assert.DoesNotContain("requires arguments", diagnostic.Message, StringComparison.Ordinal);
        Assert.Equal(new SourceSpan(1, 6, 1, 10), diagnostic.Span);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.IllegalInOpen, error.Code);
        Assert.Equal(diagnostic.Span, error.Span);

        // The evaluator's own open resolution (unelaborated tree) gives the same reason.
        var raw = SourceProvenance.ParseSyntaxValidRoot("open Only\n" + CollectorOnly + "\nV");
        var result = Evaluator.Run(new Expr.AlgorithmExpr(raw));
        Assert.True(result.IsError);
        var innermost = result.Error;
        while (innermost is EvalError.WithContext context) innermost = context.Inner;
        Assert.Equal(
            "'Only' cannot be opened because open providers must have an empty effective parameter list (found: xs).",
            Assert.IsType<EvalError.IllegalInOpen>(innermost).Reason);
    }

    /// <summary>
    /// Q-58 (MOD-04): a top-level parameter pattern is one input whatever it binds. A lone
    /// <c>F([])</c> or <c>F(())</c> declares ONE input that captures no name (Q-46, PAT-01), so its
    /// effective parameter list is not empty and <c>open F</c> is refused at <c>F</c> — by the front
    /// end and by the evaluator's own open resolution, with one reason that quotes no name because
    /// there is none. <see cref="Evaluator.RequiresArguments"/> reads the completed pattern list,
    /// never the captured names, which stay empty.
    /// </summary>
    [Theory]
    [InlineData("F([])")]
    [InlineData("F(())")]
    public async Task CaptureFreeStructuralInput_IsAnInput_SoItsProviderIsRefused(string head)
    {
        const string reason = "'F' cannot be opened because open providers must have an empty effective parameter list.";
        var target = new SourceSpan(1, 6, 1, 7);
        var source = $"open F\n{head} = {{ public X = 7\n         0 }}\nX";

        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        Assert.Equal(DiagnosticCode.IllegalInOpen, diagnostic.Code);
        Assert.Equal(reason, diagnostic.Message);
        Assert.Equal(target, diagnostic.Span);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.IllegalInOpen, error.Code);
            Assert.Equal(target, error.Span);
            Assert.Equal(reason, error.Message);
        }

        // The provider has one pattern and no captured name.
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        var provider = Assert.IsType<Algorithm.User>(Assert.Single(raw.Properties, static p => p.Name == "F").Value);
        Assert.Single(provider.ParameterPatterns);
        Assert.Empty(provider.Params);
        Assert.False(provider.HasAnyParameter);
        Assert.True(Evaluator.RequiresArguments(provider));

        // The unelaborated tree reaches the evaluator's own open resolution: same reason, same span.
        var result = Evaluator.Run(new Expr.AlgorithmExpr(raw));
        Assert.True(result.IsError);
        var innermost = result.Error;
        while (innermost is EvalError.WithContext context) innermost = context.Inner;
        Assert.Equal(reason, Assert.IsType<EvalError.IllegalInOpen>(innermost).Reason);
        Assert.Equal(target, innermost.Span);
    }

    /// <summary>
    /// The positive control of <see cref="CaptureFreeStructuralInput_IsAnInput_SoItsProviderIsRefused"/>:
    /// <c>F()</c> declares no input (Q-46), so the same program opens <c>F</c> and reads its <c>X</c>
    /// without calling it, on every route and in the unelaborated tree.
    /// </summary>
    [Fact]
    public async Task ExplicitlyEmptyParameterList_IsAnOpenProvider()
    {
        const string source = "open F\nF() = { public X = 7\n         0 }\nX";
        await AssertOnEveryRoute(source, "7");

        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        var provider = Assert.IsType<Algorithm.User>(Assert.Single(raw.Properties, static p => p.Name == "F").Value);
        Assert.Empty(provider.ParameterPatterns);
        Assert.False(Evaluator.RequiresArguments(provider));
        var result = Evaluator.Run(new Expr.AlgorithmExpr(raw));
        Assert.False(result.IsError);
        Assert.Equal(new Result.Atom(7), result.Value);
    }

    [Fact]
    public void ParameterizedHead_OfADottedTarget_IsNavigatedByIdentity()
    {
        // Only the RESOLVED provider is judged: `Sub` needs no call, so `open Lib.Sub` is legal
        // and its self-contained X is provided...
        const string selfContained = "Lib(p) = {\n    public Sub = {\n        public X = 1\n    }\n    p\n}\n\nA = {\n    open Lib.Sub\n    X\n}\n\nA";
        Assert.Equal("1", Display(selfContained));

        // ...while a member of Sub that captures Lib's p is selected and refused at the access — before the program runs,
        // since no call of Lib can be active where it is written (Option B, 2026-12-09).
        const string capturing = "Lib(p) = {\n    public Sub = {\n        public X = 1\n        public Y = p\n    }\n    p\n}\n\nA = {\n    open Lib.Sub\n    Y\n}\n\nA";
        var error = RefusedBeforeRunning(capturing, "Y");
        Assert.Contains("Property 'Y' on `Lib.Sub` is local-only because it depends on parameter 'p'", error.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Mid(q) =", "q", "Lib.Mid.Sub.X")]
    [InlineData("Mid =", "q", "{ open Lib.Mid.Sub\n X }")]
    [InlineData("Mid(q) =", "q", "{ open Lib.Mid.Sub\n X }")]
    // An intermediate whose one input binds no name is navigated by identity too: only the final provider is judged (Q-58).
    [InlineData("Mid([]) =", "0", "{ open Lib.Mid.Sub\n X }")]
    public async Task NestedParameterizedIntermediates_AreStaticNavigation(string mid, string output, string access)
    {
        var source = $"Lib(p) = {{\n public {mid} {{\n public Sub = {{ public X = 10 }}\n {output}\n }}\n p\n}}\n{access}";
        Assert.Equal("10", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    // ── G: private members stay unavailable through open ────────────────────

    [Fact]
    public void PrivateMember_IsStillNotProvidedByOpen()
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics("Outer(n) = {\n    open Inner\n    Inner = {\n        X = n\n    }\n    X\n}\n\nOuter(5)");
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
    }

    // ── H: the external boundary ─────────────────────────────────────────────

    /// <summary>
    /// A STATIC read outside the owner can never pass where it is written, so the program is refused before it runs (the
    /// never-passing read, owner decision of 2026-12-09, Option B; formerly the same <c>LocalOnlyProperty</c> was raised
    /// when the read ran). The run-time receivers below keep the run-time refusal.
    /// </summary>
    [Theory]
    [InlineData("Outer(n) = {\n    Inner = {\n        public X = n\n    }\n    Inner.X\n}\n\nOuter.Inner.X")]
    // (The open is the root body's preamble, so it precedes the clause definition it names.)
    [InlineData("open Outer.Inner\nOuter(n) = {\n    public Inner = {\n        public X = n\n    }\n    Inner.X\n}\n\nX")]
    // A live binding of the same name in an unrelated algorithm never counts: the rule is lexical.
    [InlineData("Outer(n) = {\n    Inner = {\n        public X = n\n    }\n    G(7)\n}\nG(n) = Outer.Inner.X\n\nOuter(5)")]
    public async Task CapturedMember_ReadOutsideItsOwner_IsRefusedBeforeRunning(string source)
    {
        var error = RefusedBeforeRunning(source, "X");
        Assert.Contains("depends on parameter 'n' of `Outer`, and no call of `Outer` can be active where this read is written.", error.Message, StringComparison.Ordinal);
        await AssertSyncAndAsyncAgree(source);
    }

    [Theory]
    // Handing the container out on the algorithm channel to a body outside Outer.
    [InlineData("Apply(f) = f.X\nOuter(n) = {\n    Inner = { public X = n }\n    Apply(Inner)\n}\nOuter(5)")]
    // Forwarded one hop further out: the reading body is still written outside Outer.
    [InlineData("Apply(f) = Read(f)\nRead(g) = g.X\nOuter(n) = {\n    Inner = { public X = n }\n    Apply(Inner)\n}\nOuter(5)")]
    public async Task CapturedMember_CannotEscapeItsOwner(string source)
    {
        var error = RunFailure(source, KatLangErrorCode.LocalOnlyProperty);
        Assert.Contains("depends on parameter 'n', and a required owner activation is unavailable in this lexical context", error.Message, StringComparison.Ordinal);
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public void CapturedMember_OwnerIsTheNearestBinderOfTheCapturedName()
    {
        // X inside Mid(n) captures MID's n. A site inside Outer but outside Mid is refused even
        // though Outer binds a same-named n — before the program runs (Option B, 2026-12-09); a site inside Mid is admitted.
        const string outsideMid = "Outer(n) = {\n    Mid(n) = {\n        Inner = {\n            public X = n\n        }\n        0\n    }\n    Mid.Inner.X\n}\n\nOuter(5)";
        Assert.Contains("parameter 'n' of `Mid`, and no call of `Mid` can be active", RefusedBeforeRunning(outsideMid, "X").Message, StringComparison.Ordinal);

        const string insideMid = "Outer(n) = {\n    Mid(n) = {\n        Inner = {\n            public X = n\n        }\n        Inner.X\n    }\n    Mid(3)\n}\n\nOuter(5)";
        Assert.Equal("3", Display(insideMid));
    }

    [Fact]
    public async Task CapturedBlockMember_CannotEscapeIntoASameShapedCallee()
    {
        // A block captures its writer's declaration and activation, never a same-shaped callee.
        const string source = "Take(n, m) = n.X\nOuter(n, m) = {\n    Take({ public X = m }, n)\n}\nOuter(5, 7)";
        var error = RunFailure(source, KatLangErrorCode.LocalOnlyProperty);
        Assert.Contains("depends on parameter 'm', and a required owner activation is unavailable", error.Message, StringComparison.Ordinal);
        await AssertSyncAndAsyncAgree(source);

        // The one-parameter twin, where the callee's own binding of the captured name is the
        // container itself.
        RunFailure("Read(n) = n.X\nOuter(n) = {\n    Read({ public X = n })\n}\nOuter(5)", KatLangErrorCode.LocalOnlyProperty);

        // The control: written INSIDE Outer, the same block-captured member is reachable.
        Assert.Equal("7", Display("Outer(n, m) = {\n    Take(f, k) = f.X\n    Take({ public X = m }, n)\n}\nOuter(5, 7)"));
    }

    [Fact]
    public async Task StaticNestedProvider_KeepsItsCapturedAncestorActivation()
    {
        const string source = "Outer(f, k) = {\n    Lib(n) = {\n        public X = n\n        f.X\n    }\n    if(k != 0, Outer(Lib, 0), Lib(7))\n}\nOuter({ public X = 0 }, 1)";
        RunFailure(source, KatLangErrorCode.LocalOnlyProperty);
        await AssertSyncAndAsyncAgree(source);
    }

    // ── I: transitive capture ────────────────────────────────────────────────

    [Fact]
    public async Task TransitiveCapture_KeepsProvenance()
    {
        const string inside = "Outer(n) = {\n    Helper = n + 1\n    Inner = {\n        public X = Helper\n    }\n\n    Inner.X, { open Inner\n        X }\n}\n\nOuter(5)";
        var root = SourceProvenance.ParseValid(inside).Root;
        Assert.Equal(["n"], NestedProperty(root, "Outer", "Inner", "X").RequiredAncestorParameters);
        Assert.Equal("(6, 6)", Display(inside));
        await AssertSyncAndAsyncAgree(inside);

        // Read outside Outer, the transitive capture can never pass: refused before running (Option B, 2026-12-09).
        RefusedBeforeRunning("Outer(n) = {\n    Helper = n + 1\n    Inner = {\n        public X = Helper\n    }\n    Inner.X\n}\nOuter(5), Outer.Inner.X", "X");
    }

    // ── J: sibling scopes under the same activation ──────────────────────────

    [Theory]
    [InlineData("Outer(n) = {\n    Left = {\n        public X = n\n    }\n\n    Right = {\n        open Left\n        X\n    }\n\n    Right\n}\n\nOuter(5)")]
    [InlineData("Outer(n) = {\n    Left = {\n        public X = n\n    }\n\n    Right = {\n        Left.X\n    }\n\n    Right\n}\n\nOuter(5)")]
    // A callee written INSIDE Outer is inside the owner even when handed the container.
    [InlineData("Outer(n) = {\n    Inner = { public X = n }\n    Apply(f) = f.X\n    Apply(Inner)\n}\nOuter(5)")]
    // A block literal and a callback block are wired under the body that writes them.
    [InlineData("Outer(n) = {\n    Inner = { public X = n }\n    { Inner.X }\n}\nOuter(5)")]
    [InlineData("Outer(n) = {\n    Inner = { public X = n }\n    [1].map({ Inner.X * e })* }\nOuter(5)")]
    public async Task SiblingAndNestedScopes_UnderTheSameActivation_ReachTheMember(string source)
    {
        Assert.Equal("5", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public void BranchBinderCapture_IsReachableInsideTheBranch_AndRefusedOutsideIt()
    {
        Assert.Equal("10", Display("F(0) = 0\nF(n) = {\n    Lib = { public X = n }\n    G = {\n        open Lib\n        X\n    }\n    G + Lib.X\n}\nF(5)"));
        // Outside the branch a family exposes no members at all: `F.Lib` selects a member declared only inside clause
        // branches, a read that can never pass, so the program is refused before it runs (owner decision of 2026-12-11,
        // question 1 (a)) with the evaluator's message.
        var refused = Assert.Single(Assert.IsType<RunResult.ParseFailure>(
            KatLangEngine.Run("F(0) = 0\nF(n) = {\n    public Lib = { public X = n }\n    Lib.X\n}\nF.Lib")).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, refused.Code);
        Assert.Equal(new SourceSpan(6, 1, 6, 6), refused.Span);
        Assert.Equal(
            "Property 'Lib' on `F` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            refused.Message);
    }

    // ── K/L: precedence and provider selection are unchanged ─────────────────

    [Fact]
    public void OwnedDeclarations_StillBeatProvidedMembers()
        => Assert.Equal("100", Display("Outer(n) = {\n    open Inner\n    X = 100\n    Inner = { public X = n }\n    X\n}\nOuter(5)"));

    [Fact]
    public void NearerAndFartherProviders_KeepTheirOrder()
        => Assert.Equal("(5, 7)", Display("Far = { public X = 7 }\nOuter(n) = {\n    open Far\n    Inner = { public X = n }\n    Q = { open Inner\n        X }\n    Q, X\n}\nOuter(5)"));

    [Fact]
    public void PublicLocalOnlyMember_IsASecondProvider()
    {
        // Selection is by visibility: the local-only X is provided and makes the name ambiguous —
        // a WRITTEN X is the front end's ambiguity (Q-29 A-U), a fallback the receiver decides is
        // the evaluators'.
        const string written = "Pub = {\n    public X = 101\n}\nOuter(p) = {\n    public Lib = {\n        public X = p + 202\n    }\n    0\n}\nA = {\n    open Pub, Outer.Lib\n    X\n}\nA";
        Assert.Equal(DiagnosticCode.AmbiguousOpen, Assert.Single(SourceProvenance.ExpectFrontEndError(written)).Code);
        RunFailure("Pub = {\n    public X(v) = 101\n}\nOuter(p) = {\n    public Lib = {\n        public X(v) = p + 202\n    }\n    0\n}\nA(q) = {\n    open Pub, Outer.Lib\n    q.X\n}\nA(10)", KatLangErrorCode.AmbiguousOpen);
    }

    // ── Exposure of containers that read captured members ────────────────────

    [Fact]
    public void ContainerReadingACapturedMember_IsLocalOnly_SoActivationsNeverShareIt()
    {
        const string source = "Outer(n) = {\n    Inner = {\n        public X = n\n    }\n    P = Inner.X\n    Q = { open Inner\n        X }\n    P, Q\n}\n\nOuter(1), Outer(2)";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(["n"], NestedProperty(root, "Outer", "P").RequiredAncestorParameters);
        Assert.Equal(["n"], NestedProperty(root, "Outer", "Q").RequiredAncestorParameters);
        Assert.Equal("(1, 1)\n(2, 2)", Display(source));
    }

    [Fact]
    public void BlockLocalProvider_ChargesTheCaptureThroughItsOpen()
    {
        const string source = "Outer(n) = {\n    P = {\n        open Inner\n        Inner = { public X = n }\n        X\n    }\n    P\n}\nOuter(1), Outer(2)";
        Assert.Equal(["n"], NestedProperty(SourceProvenance.ParseValid(source).Root, "Outer", "P").RequiredAncestorParameters);
        Assert.Equal("1\n2", Display(source));
    }

    /// <summary>
    /// Final audit (September 2026): a SIBLING property reading a captured member through an
    /// <c>open</c> declared at the property's own declaring level (or an ancestor level) —
    /// not inside the property's value — was classified Exported, so the run-scoped cache
    /// returned the first activation's value to every later one (`4, 4` instead of `4, 5`).
    /// A bare opened name is settled exactly like a dotted path or an open written inside the
    /// value: the provided member's requirements make the reader local-only.
    /// </summary>
    [Theory]
    [InlineData("Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    Y = X\n    Y\n}\nOuter(4), Outer(5)")]
    [InlineData("Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    Y = X + 0\n    Y\n}\nOuter(4), Outer(5)")]
    [InlineData("Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    Y = { X }\n    Y\n}\nOuter(4), Outer(5)")]
    [InlineData("Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    Y = X\n    Z = Y\n    Z\n}\nOuter(4), Outer(5)")]
    public async Task SiblingReadingAnOpenProvidedCapturedMember_IsLocalOnly(string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var reader = NestedProperty(root, "Outer", "Y");
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, reader.Exposure);
        Assert.Equal(["p"], reader.RequiredAncestorParameters);
        Assert.Equal("4\n5", Display(source));
        await AssertSyncAndAsyncAgree(source);
        await AssertCaptureRepairThroughSuspendingTwin(source);
    }

    /// <summary>
    /// Final hostile pass (September 2026): an <c>open</c> target whose head is declared at a
    /// level BETWEEN the opener and the settling level. The opener (Inner) carries the head
    /// outward unresolved; the level that declares it (Mid) must settle it there — exactly as
    /// the opener would have settled its own head — so the provided member's capture of
    /// <c>p</c> charges Inner and Mid. The candidate used to be carried PAST its declaration,
    /// Mid was classified exported, and the run cache served the first activation's value to
    /// every later call (<c>Outer(1), Outer(2)</c> displayed <c>1 1</c>).
    /// </summary>
    [Theory]
    [InlineData("Outer(p) = {\n    Mid = {\n        Lib = { public X = p }\n        Inner = {\n            open Lib\n            X\n        }\n        Inner\n    }\n    Mid\n}\nOuter(1), Outer(2)")]
    // Dotted target: the head is at Mid, the public step selects the provider.
    [InlineData("Outer(p) = {\n    Mid = {\n        Lib = { public Sub = { public X = p } }\n        Inner = {\n            open Lib.Sub\n            X\n        }\n        Inner\n    }\n    Mid\n}\nOuter(1), Outer(2)")]
    // A sibling reading the opened name inside the opener.
    [InlineData("Outer(p) = {\n    Mid = {\n        Lib = { public X = p }\n        Inner = {\n            open Lib\n            Y = X\n            Y\n        }\n        Inner\n    }\n    Mid\n}\nOuter(1), Outer(2)")]
    // One level deeper between the opener and the head.
    [InlineData("Outer(p) = {\n    Mid = {\n        Lib = { public X = p }\n        Deep = {\n            Inner = {\n                open Lib\n                X\n            }\n            Inner\n        }\n        Deep\n    }\n    Mid\n}\nOuter(1), Outer(2)")]
    // The head is declared AFTER the opener in the same body.
    [InlineData("Outer(p) = {\n    Mid = {\n        Inner = {\n            open Lib\n            X\n        }\n        Lib = { public X = p }\n        Inner\n    }\n    Mid\n}\nOuter(1), Outer(2)")]
    public async Task OpenTargetHeadDeclaredBetweenTheOpenerAndTheSettlingLevel_ChargesTheCapture(string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var mid = NestedProperty(root, "Outer", "Mid");
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, mid.Exposure);
        Assert.Equal(["p"], mid.RequiredAncestorParameters);
        Assert.Equal("1\n2", Display(source));
        await AssertSyncAndAsyncAgree(source);
        await AssertCaptureRepairThroughSuspendingTwin(source);
    }

    /// <summary>
    /// The capture repairs above with CALCULATION readers. Since M4★ the bare-name readers there are
    /// references whose reads make no cache request (OD-E), so only a cache-bearing reader keeps the
    /// end-to-end check — a run-wide entry would display the first activation's value — and exercises the
    /// suspending async seam.
    /// </summary>
    [Theory]
    [InlineData("Outer(p) = {\n    open Lib\n    Lib = { public X = p + 0 }\n    Y = X + 0\n    Y + 0\n}\nOuter(4), Outer(5)", "Y", "4\n5")]
    [InlineData("Outer(p) = {\n    Mid = {\n        Lib = { public X = p + 0 }\n        Inner = {\n            open Lib\n            X + 0\n        }\n        Inner + 0\n    }\n    Mid + 0\n}\nOuter(1), Outer(2)", "Mid", "1\n2")]
    public async Task CapturedCalculationReaders_KeepOneEntryPerActivation_ThroughTheSuspendingTwin(string source, string reader, string display)
    {
        var property = NestedProperty(SourceProvenance.ParseValid(source).Root, "Outer", reader);
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, property.Exposure);
        Assert.Equal(["p"], property.RequiredAncestorParameters);
        Assert.Equal(display, Display(source));
        await AssertSyncAndAsyncAgree(source);
        await AssertCaptureRepairThroughSuspendingTwin(source, requireCacheRequests: true);
    }

    private static async Task AssertCaptureRepairThroughSuspendingTwin(string source, bool requireCacheRequests = false)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var syncCache = new KatLang.Evaluation.Caching.RunScopedZeroArgPropertyResultCache();
        var sync = Evaluator.RunCountedObserved(program, enableOptimizations: false, zeroArgPropertyResultCache: syncCache);
        var cache = new AsyncEvaluation.SuspendingAsyncZeroArgPropertyResultCache();
        var twin = await AsyncEvaluation.AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache));
        Assert.False(sync.Result.IsError);
        Assert.False(twin.Result.IsError);
        Assert.True(Result.ValueComparer.Equals(sync.Result.Value.Value, twin.Result.Value.Value));
        Assert.Equal(sync.Result.Value.EmittedCount, twin.Result.Value.EmittedCount);
        // Every read the sync run makes through the cache the twin makes through the suspending ASYNC
        // seam — none when the reader is a reference whose terminal read is direct (M4★).
        Assert.Equal(syncCache.GetSnapshot().TotalRequests, cache.AsyncAccesses);
        if (requireCacheRequests)
            Assert.True(cache.AsyncAccesses > 0, "a calculation reader must read through the cache");
        Assert.Equal(0, cache.SyncAccesses);
        Assert.Equal(sync.Budget.ConsumedSteps, twin.Budget.ConsumedSteps);
        Assert.Equal(sync.Budget.PeakDepth, twin.Budget.PeakDepth);
        Assert.Equal(sync.Budget.MaterializedItems, twin.Budget.MaterializedItems);
        Assert.Equal(sync.Budget.MaterializedStringChars, twin.Budget.MaterializedStringChars);
        Assert.Equal(0, twin.Budget.CurrentDepth);
    }

    [Fact]
    public async Task OpenTargetHeadDeclaredBetweenTheOpenerAndTheSettlingLevel_NearestDeclarationProvides()
    {
        // The mirror: Mid's own self-contained Lib is the opener's provider (the direct chain
        // reaches it first), never Outer's capturing Lib — so Mid stays exported and is
        // readable from outside the owner.
        const string source = "Outer(p) = {\n    Lib = { public X = p }\n    Mid = {\n        Lib = { public X = 100 }\n        Inner = {\n            open Lib\n            X\n        }\n        Inner\n    }\n    Mid\n}\nOuter.Mid";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "Mid").Exposure);
        Assert.Equal("100", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public async Task NestedSiblingReadingAnAncestorLevelOpenProvidedCapturedMember_IsLocalOnly()
    {
        // The open lives one level ABOVE the reader's declaring level.
        const string source = "Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    Inner = {\n        Y = X\n        Y\n    }\n    Inner\n}\nOuter(4), Outer(5)";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(["p"], NestedProperty(root, "Outer", "Inner", "Y").RequiredAncestorParameters);
        Assert.Equal(["p"], NestedProperty(root, "Outer", "Inner").RequiredAncestorParameters);
        Assert.Equal("4\n5", Display(source));
        await AssertSyncAndAsyncAgree(source);
    }

    [Fact]
    public void SiblingReadingAnOpenProvidedCapturedMember_IsRefusedOutsideTheOwner()
    {
        // The accessibility law applies to the reader exactly as to the provided member:
        // a public sibling that depends on the capture is refused from outside Outer — before the program runs, since
        // the read is written where no call of Outer can be active (Option B, 2026-12-09).
        RefusedBeforeRunning(
            "Outer(p) = {\n    open Lib\n    Lib = { public X = p }\n    public Y = X\n    Y\n}\nOuter(4), Outer.Y",
            "Y");
    }

    [Fact]
    public void SiblingReadingASelfContainedOpenProvidedMember_StaysExported()
    {
        // The inverse: an opened member that captures nothing charges nothing.
        const string source = "Outer(p) = {\n    open Lib\n    Lib = { public X = 7 }\n    Y = X + p\n    Z = X\n    Y, Z\n}\nOuter(4), Outer(5)";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "Z").Exposure);
        Assert.Equal(["p"], NestedProperty(root, "Outer", "Y").RequiredAncestorParameters);
        Assert.Equal("(11, 7)\n(12, 7)", Display(source));
    }

    [Fact]
    public void IdentityNavigation_DoesNotChargeTheReceiversOutput()
    {
        // Inner's OUTPUT captures n, but P only navigates to the self-contained X.
        const string source = "Outer(n) = {\n    Inner = {\n        public X = 1\n        n\n    }\n    P = Inner.X\n    P\n}\nOuter(5)";
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, NestedProperty(root, "Outer", "Inner").Exposure);
        Assert.Equal(PropertyExposure.Exported, NestedProperty(root, "Outer", "P").Exposure);
        Assert.Equal("1", Display(source));
    }

    // ── Editor and front end select the same declaration ─────────────────────

    [Fact]
    public void Editor_ResolvesTheSelectedDeclaration_InsideAndOutsideTheOwner()
    {
        var inside = SourceProvenance.ParseValid(DirectOpenCapture);
        var model = SemanticModelBuilder.Build(inside.Parsed);
        var reference = model.FindResolutionAt(new SourcePosition(8, 5));
        Assert.NotNull(reference);
        Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
        Assert.Equal(new SourceSpan(5, 16, 5, 17), reference.ResolvedDeclaration?.Span);

        // The front end refuses the outside read before running (Option B, 2026-12-09); the editor still resolves it.
        var outside = SourceProvenance.ParseAllowingNeverPassingReads("Outer(n) = {\n    Inner = {\n        public X = n\n    }\n    Inner.X\n}\n\nOuter.Inner.X");
        var outsideModel = SemanticModelBuilder.Build(outside.Parsed);
        var escaped = outsideModel.FindResolutionAt(new SourcePosition(8, 13));
        Assert.NotNull(escaped);
        Assert.Equal(IdentifierClassification.PropertyReference, escaped.Classification);
        Assert.Equal(new SourceSpan(3, 16, 3, 17), escaped.ResolvedDeclaration?.Span);
    }

    // ── Host-built trees ─────────────────────────────────────────────────────

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void FamilyOwnedOpen_ChargesSelectedMembersInsteadOfProviderOutput(bool captures)
    {
        static Algorithm.User Body(params Expr[] output) => new(null, [], [], [], output);
        var lib = Body(captures ? new Expr.Num(0) : new Expr.Param("n")) with
        {
            Properties = [new Property("X", Body(captures ? new Expr.Param("n") : new Expr.Num(10)), true)],
        };
        var family = new Algorithm.Conditional(null, [new Expr.Resolve("Lib")],
            [new CondBranch(new Pattern.LitInt(0), Body(new Expr.Num(10))),
             new CondBranch(new Pattern.Bind("k"), Body(new Expr.Resolve("X")))]);
        var outer = (Algorithm.User)Body(new Expr.Num(0)).WithParams(["n"]) with
        {
            Properties = [new Property("Lib", lib), new Property("F", family)],
        };
        var root = Body(new Expr.DotCall(new Expr.Resolve("Outer"), "F", [new Expr.Num(0)])) with
        {
            Properties = [new Property("Outer", outer)],
        };
        var elaborated = PropertyExposureResolver.Resolve(root);
        Assert.Equal(captures ? PropertyExposure.LocalOnlyCapturedAncestorParameters : PropertyExposure.Exported,
            NestedProperty(elaborated, "Outer", "F").Exposure);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(elaborated));
        if (captures)
        {
            Assert.True(result.IsError);
            var error = result.Error;
            while (error is EvalError.WithContext context) error = context.Inner;
            Assert.Equal("F", Assert.IsType<EvalError.LocalOnlyProperty>(error).PropertyName);
        }
        else
        {
            Assert.False(result.IsError);
            Assert.Equal(new Result.Atom(10), result.Value);
        }
    }

    [Fact]
    public void SharedOpenBody_IsValidatedInEachLexicalContext()
    {
        var span = new SourceSpan(1, 6, 1, 14);
        var shared = new Algorithm.User(null, [], [new Expr.Resolve("Provider") { Span = span }], [], [new Expr.Num(0)]);
        Algorithm Owner(Algorithm provider) => new Algorithm.User(null, [], [],
            [new Property("Provider", provider), new Property("Body", shared)], [new Expr.Num(0)]);
        var zero = new Algorithm.User(null, [], [], [], [new Expr.Num(0)]);
        var parameterized = new Algorithm.User(null, [new CaptureParameterPattern("n")], [], [], [new Expr.Param("n")]);
        var root = new Algorithm.User(null, [], [],
            [new Property("A", Owner(zero)), new Property("B", Owner(parameterized))], [new Expr.Num(0)]);
        var diagnostics = new DiagnosticBag();
        OpenProviderValidator.Validate(root, diagnostics, (HostOperations?)null);
        var diagnostic = Assert.Single(diagnostics);
        Assert.Equal(DiagnosticCode.IllegalInOpen, diagnostic.Code);
        Assert.Equal(span, diagnostic.Span);
    }

    [Fact]
    public void SharedBodyComponents_DoNotMergeDistinctParameterOwners()
    {
        var member = new Property("X", new Algorithm.User(null, [], [], [], [new Expr.Param("n")]), true,
            PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredAncestorParameters = ["n"] };
        IReadOnlyList<Property> properties = [member];
        OutputBundle output = [new Expr.DotCall(new Expr.Resolve("G"), "X")];
        var f = new Algorithm.User(null, [new CaptureParameterPattern("n")], [], properties, output);
        var g = new Algorithm.User(null, [new CaptureParameterPattern("n")], [], properties, output);
        var root = new Algorithm.User(null, [], [], [new Property("F", f), new Property("G", g)],
            [new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(5)])]);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.True(result.IsError);
        var error = result.Error;
        while (error is EvalError.WithContext context) error = context.Inner;
        Assert.IsType<EvalError.LocalOnlyProperty>(error);
    }

    [Fact]
    public void HostBuiltLocalOnlyMember_WithoutRequiredNames_StatesNoRequirement()
    {
        // A host that declares LocalOnly but names nothing keeps the local-only cache scope
        // and is accessible everywhere (vacuous requirement).
        var x = new Property("X", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), IsPublic: true,
            PropertyExposure.LocalOnlyCapturedAncestorParameters);
        var inner = new Property("Inner", new Algorithm.User(null, [], [], [x], []));
        var root = new Algorithm.User(null, [], [], [inner], [new Expr.DotCall(new Expr.Resolve("Inner"), "X")]);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.False(result.IsError);
        Assert.Equal(new Result.Atom(7), result.Value);

        // Naming a parameter nothing binds refuses the access (fail-safe).
        var strict = x with { RequiredAncestorParameters = ["n"] };
        var strictRoot = new Algorithm.User(null, [], [], [new Property("Inner", new Algorithm.User(null, [], [], [strict], []))],
            [new Expr.DotCall(new Expr.Resolve("Inner"), "X")]);
        var refused = Evaluator.Run(new Expr.AlgorithmExpr(strictRoot));
        Assert.True(refused.IsError);
        var error = refused.Error;
        while (error is EvalError.WithContext context) error = context.Inner;
        Assert.Equal(["n"], Assert.IsType<EvalError.LocalOnlyProperty>(error).RequiredParameters);
    }
}
