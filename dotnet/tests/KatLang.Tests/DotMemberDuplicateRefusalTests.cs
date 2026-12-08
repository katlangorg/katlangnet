using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE DUPLICATE REFUSAL OF A DIRECT MEMBER SELECTION (owner decision 2026-12-07, option 2; C#
/// <c>Evaluator.LookupMemberNotingRepeat</c>, Lean <c>memberDuplicate?</c>). The parser refuses a second declaration of a
/// name in one scope and the body admission refuses an entered body that holds one, but a dot edge selects a member of a
/// receiver whose body is never entered: the host-built <c>Mid</c> of <c>Mid.D</c>. When <c>Mid</c> declares <c>D</c>
/// twice, selecting <c>Mid.D</c> is refused with <see cref="EvalError.DuplicateProperty"/> for <c>D</c>, in either
/// declaration order, on every use of the selection — a value read, a member call, a callee, a supplied callable, a
/// receiver navigated on, an alias target or path, a member spelled like an intrinsic — before the access check, before
/// either declaration runs or is published, and before a miss route (the lexical extension fallback, <c>.string</c>,
/// <c>.Algorithm</c>) is taken. Before the rule each of these silently used the first declaration, so each refused
/// scenario also runs with only its first and only its second declaration, whose outcomes differ: the refusal is told
/// apart from both. The check is local to the requested name: a unique <c>E</c> beside two <c>D</c>s, a unique
/// <c>D</c> beside two <c>E</c>s and a miss beside two <c>E</c>s are ordinary selections, and a selection that is never
/// demanded is never refused. Every scenario runs on the synchronous and the asynchronous routes. The Lean half and the
/// matched host-built rows are HP-40 (<see cref="HostParentDifferentialCorpus"/>); the parent walk's refusal is
/// <see cref="StructuralParentLookupTests"/>' (HP-33).
/// </summary>
public sealed class DotMemberDuplicateRefusalTests
{
    // ── Fixtures ─────────────────────────────────────────────────────────────────────────────

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr X(string name) => new Expr.Param(name);
    private static Expr Add(Expr a, Expr b) => new Expr.Binary(BinaryOp.Add, a, b);
    private static Expr Div(Expr a, Expr b) => new Expr.Binary(BinaryOp.Div, a, b);
    private static Expr Tick() => new Expr.Call(R("tick"), OutputBundle.Empty);

    private static Expr Dot(Expr target, string name, params Expr[] args)
        => new Expr.DotCall(target, name, args.Length == 0 ? null : new OutputBundle(args));

    private static Expr Call(Expr callee, params Expr[] args) => new Expr.Call(callee, new OutputBundle(args));
    private static Expr MidD() => Dot(R("Mid"), "D");

    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], new OutputBundle(rows));
    private static Algorithm.User With(Property[] properties, params Expr[] rows) => new(null, [], [], properties, new OutputBundle(rows));

    private static Algorithm.User Fn(string[] parameters, params Expr[] rows)
        => new(null, Algorithm.NormalParameters(parameters), [], [], new OutputBundle(rows)) { HasExplicitParameterList = true };

    private static Algorithm.Alias AliasOf(Expr target) => new(null, [], [], target);
    private static Property Prop(string name, Algorithm value) => new(name, value);
    private static Property Const(string name, int value) => Prop(name, Body(N(value)));

    /// <summary><c>name(x) = x + delta</c>.</summary>
    private static Property Inc(string name, int delta) => Prop(name, Fn(["x"], Add(X("x"), N(delta))));

    /// <summary><c>name = { X = value / 0 }</c>: a receiver navigated on.</summary>
    private static Property Holder(string name, int value) => Prop(name, With([Const("X", value)], N(0)));

    /// <summary>
    /// The root <c>Mid = { members / 0 }</c> beside <paramref name="more"/>, outputting <paramref name="rows"/>: the root's
    /// body is entered and admitted, <c>Mid</c>'s never is, since the dot route reads it through its structure.
    /// </summary>
    private static Expr Program(Property[] mid, Property[] more, params Expr[] rows)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [Prop("Mid", With(mid, N(0))), .. more], new OutputBundle(rows)));

    /// <summary>A receiver list of at least the property index's width: the members, then filler names.</summary>
    private static Property[] Wide(Property[] members)
        => [.. members, .. Enumerable.Range(0, PropertyBindingIndexCache.MinimumIndexedPropertyCount).Select(i => Const($"F{i}", i))];

    /// <summary>How a scenario places its two declarations of one name in <c>Mid</c>.</summary>
    private delegate Property[] Placement(Property first, Property second);

    private static readonly Placement Both = (first, second) => [first, second];
    private static readonly Placement Reversed = (first, second) => [second, first];

    /// <summary>The first declaration alone: what a silent selection of the first gives.</summary>
    private static readonly Placement FirstOnly = (first, _) => [first];

    /// <summary>The second declaration alone: what a silent selection of the second (the first in reversed order) gives.</summary>
    private static readonly Placement SecondOnly = (_, second) => [second];

    /// <param name="Build">The program over a placement of the scenario's two declarations of one name.</param>
    /// <param name="Duplicate">The name the refusal of both placements names; null for a control.</param>
    /// <param name="First">A refused scenario's outcome with only its first declaration.</param>
    /// <param name="Second">A refused scenario's outcome with only its second declaration.</param>
    /// <param name="Value">A control's outcome in both orders.</param>
    private sealed record Scenario(
        Func<Placement, Expr> Build, string? Duplicate = null, string? First = null, string? Second = null, string? Value = null);

    private static readonly Dictionary<string, Func<Scenario>> Scenarios = new()
    {
        // The value read and its operand use (SelectDotEdge, Lean `selectDotEdge` in `evalDotCallCounted`).
        ["value"] = () => new(place => Program([.. place(Const("D", 1), Const("D", 2)), Const("E", 5)], [], MidD()), "D", "ok 1", "ok 2"),
        ["value-operand"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [], Add(MidD(), N(100))), "D", "ok 101", "ok 102"),
        // A receiver at least as wide as the property index: the verdict is read from the index build.
        ["value-indexed"] = () => new(place => Program(Wide(place(Const("D", 1), Const("D", 2))), [], MidD()), "D", "ok 1", "ok 2"),
        // Callable uses: the member call, a callee, a supplied callable and a demanded argument.
        ["member-call"] = () => new(place => Program(place(Inc("D", 10), Inc("D", 20)), [], Dot(R("Mid"), "D", N(3))), "D", "ok 13", "ok 23"),
        ["callee"] = () => new(place => Program(place(Inc("D", 10), Inc("D", 20)), [], Call(MidD(), N(3))), "D", "ok 13", "ok 23"),
        ["supplied-callable"] = () => new(place => Program(place(Inc("D", 10), Inc("D", 20)),
            [Prop("Apply", Fn(["f"], Call(X("f"), N(3))))], Call(R("Apply"), MidD())), "D", "ok 13", "ok 23"),
        ["demanded-argument"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)),
            [Prop("F", Fn(["a", "b"], Add(X("a"), X("b"))))], Call(R("F"), MidD(), N(5))), "D", "ok 6", "ok 7"),
        // Navigation (ResolveDotReceiver, Lean `resolveDotReceiver?`): the duplicate as a receiver, at a second edge, and
        // under a receiver that is an alias or a parameter.
        ["navigation"] = () => new(place => Program(place(Holder("D", 1), Holder("D", 2)), [], Dot(MidD(), "X")), "D", "ok 1", "ok 2"),
        ["second-edge"] = () => new(place => Program([Prop("U", With(place(Const("D", 1), Const("D", 2)), N(0)))], [],
            Dot(Dot(R("Mid"), "U"), "D")), "D", "ok 1", "ok 2"),
        ["alias-receiver"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [Prop("A", AliasOf(R("Mid")))],
            Dot(R("A"), "D")), "D", "ok 1", "ok 2"),
        ["parameter-receiver"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [Prop("G", Fn(["m"], Dot(X("m"), "D")))],
            Call(R("G"), R("Mid"))), "D", "ok 1", "ok 2"),
        // Alias targets (the static path walk and the alias route, Lean `aliasStepNavigateWith`).
        ["alias-target"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [Prop("A", AliasOf(MidD()))], R("A")), "D", "ok 1", "ok 2"),
        ["alias-target-call"] = () => new(place => Program(place(Inc("D", 10), Inc("D", 20)), [Prop("A", AliasOf(MidD()))],
            Call(R("A"), N(3))), "D", "ok 13", "ok 23"),
        ["alias-target-path"] = () => new(place => Program(place(Holder("D", 1), Holder("D", 2)), [Prop("A", AliasOf(Dot(MidD(), "X")))],
            R("A")), "D", "ok 1", "ok 2"),
        // No miss route: a lexical extension D(r) beside Mid is not called, and a member spelled like an intrinsic is
        // refused rather than converted or projected.
        ["no-extension-fallback"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [Prop("D", Fn(["r"], N(999)))], MidD()),
            "D", "ok 1", "ok 2"),
        ["string-member"] = () => new(place => Program(place(Const("string", 1), Const("string", 2)), [], Dot(R("Mid"), "string")),
            "string", "ok 1", "ok 2"),
        ["algorithm-member"] = () => new(place => Program(place(Const("Algorithm", 1), Const("Algorithm", 2)), [], Dot(R("Mid"), "Algorithm")),
            "Algorithm", "ok 1", "ok 2"),
        // Before the access check: a first declaration that is local-only would otherwise be the local-only error.
        ["before-access-check"] = () => new(place => Program(place(new Property("D", Body(N(1)), false, PropertyExposure.LocalOnlyConditionalAlgorithm),
            Const("D", 2)), [], MidD()), "D", "err localOnlyProperty", "ok 2"),
        // Before either declaration runs: each would fail with its own error.
        ["before-either-runs"] = () => new(place => Program(place(Prop("D", Body(Div(N(1), N(0)))), Prop("D", Body(R("Nope")))), [], MidD()),
            "D", "err div0", "err unknownName"),

        // Controls: the verdict is local to the requested name, and an undemanded selection is never made.
        ["unique-E-beside-duplicate-D"] = () => new(place => Program([.. place(Const("D", 1), Const("D", 2)), Const("E", 5)], [],
            Dot(R("Mid"), "E")), Value: "ok 5"),
        ["unique-D-beside-duplicate-E"] = () => new(place => Program([.. place(Const("E", 1), Const("E", 2)), Const("D", 5)], [], MidD()),
            Value: "ok 5"),
        ["unique-D-beside-duplicate-E-indexed"] = () => new(place => Program(Wide([.. place(Const("E", 1), Const("E", 2)), Const("D", 5)]), [],
            MidD()), Value: "ok 5"),
        ["miss-beside-duplicate-E"] = () => new(place => Program(place(Const("E", 1), Const("E", 2)), [Prop("D", Fn(["r"], N(999)))], MidD()),
            Value: "ok 999"),
        // A MISS spelled `string` is the intrinsic, which reads Mid's VALUE: that enters Mid's body, whose admission refuses
        // the duplicate E — the body admission's refusal, as before this rule, not a selection's (one declaration of E
        // gives '0').
        ["string-intrinsic-enters-the-body"] = () => new(place => Program(place(Const("E", 1), Const("E", 2)), [], Dot(R("Mid"), "string")),
            Value: "duplicate E"),
        ["never-demanded"] = () => new(place => Program(place(Const("D", 1), Const("D", 2)), [Prop("F", Fn(["a", "b"], X("b")))],
            Call(R("F"), MidD(), N(5))), Value: "ok 5"),
    };

    // ── Routes ───────────────────────────────────────────────────────────────────────────────

    public enum Route { Plain, Generic, Optimized, Async, ForcedTwin, SuspendingTwin }

    private static readonly Route[] Routes = Enum.GetValues<Route>();

    private static async Task<EvalResult<Result>> Run(Route route, Expr program)
    {
        switch (route)
        {
            case Route.Plain:
                return Evaluator.Run(program);
            case Route.Generic or Route.Optimized:
                return Project(Evaluator.RunCountedObserved(program, enableOptimizations: route is Route.Optimized).Result);
            case Route.Async:
                return await Evaluator.RunAsync(program);
            default:
            {
                // The async cache selects the twin for a host-built tree with no deferred modules.
                IZeroArgPropertyResultCache cache = route is Route.SuspendingTwin
                    ? new SuspendingAsyncZeroArgPropertyResultCache()
                    : new RunScopedAsyncZeroArgPropertyResultCache();
                var (result, _) = await AsyncEvaluationHarness.Complete(
                    Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache));
                return Project(result);
            }
        }
    }

    private static EvalResult<Result> Project(EvalResult<Evaluator.CountedResult> counted)
        => counted.IsOk ? EvalResult<Result>.Ok(counted.Value.Value) : counted.Error;

    /// <summary>A value, the duplicate refusal with the name it names, or another error's differential category.</summary>
    private static string Describe(EvalResult<Result> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value)
            : result.Error.UnwrapContext() is EvalError.DuplicateProperty duplicate ? "duplicate " + duplicate.Name
            : "err " + SemanticExplorerHarness.ErrorCategory(result.Error);

    public static TheoryData<string, Route> ScenarioRoutes()
    {
        var data = new TheoryData<string, Route>();
        foreach (var id in Scenarios.Keys)
        foreach (var route in Routes)
            data.Add(id, route);
        return data;
    }

    // ── The refusal ──────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Each refused scenario: its first declaration alone and its second alone give two different outcomes (a silent
    /// selection of either), and both declarations, in either order, give the duplicate refusal naming the requested
    /// name. Each control gives its value in both orders.
    /// </summary>
    [Theory]
    [MemberData(nameof(ScenarioRoutes))]
    public async Task DirectSelection_OfAMemberDeclaredTwice_IsRefusedInEitherOrder(string id, Route route)
    {
        var scenario = Scenarios[id]();
        if (scenario.Duplicate is not { } name)
        {
            Assert.Equal(scenario.Value, Describe(await Run(route, scenario.Build(Both))));
            Assert.Equal(scenario.Value, Describe(await Run(route, scenario.Build(Reversed))));
            return;
        }

        Assert.NotEqual(scenario.First, scenario.Second);
        Assert.Equal(scenario.First, Describe(await Run(route, scenario.Build(FirstOnly))));
        Assert.Equal(scenario.Second, Describe(await Run(route, scenario.Build(SecondOnly))));
        Assert.Equal("duplicate " + name, Describe(await Run(route, scenario.Build(Both))));
        Assert.Equal("duplicate " + name, Describe(await Run(route, scenario.Build(Reversed))));
    }

    /// <summary>
    /// The refusal is the structured <see cref="EvalError.DuplicateProperty"/> for the requested name, with its public code
    /// and message (in the dot call's evaluation context), at the selection's span, where a local-only member's error is reported too.
    /// </summary>
    [Fact]
    public void Refusal_IsTheStructuredDuplicateDiagnostic_AtTheSelectionsSite()
    {
        var site = new SourceSpan(new SourcePosition(4, 1), new SourcePosition(4, 6));
        Expr Read(Property first, Property second)
            => Program([first, second], [], new Expr.DotCall(R("Mid"), "D") { Span = site });

        var refused = Evaluator.Run(Read(Const("D", 1), Const("D", 2)));
        Assert.True(refused.IsError);
        var duplicate = Assert.IsType<EvalError.DuplicateProperty>(refused.Error.UnwrapContext());
        Assert.Equal("D", duplicate.Name);
        Assert.Equal(KatLangErrorCode.DuplicateProperty, refused.Error.Code);
        Assert.Equal("Property 'D' is already defined", KatLangError.FromEvalError(duplicate).Message);
        var reported = KatLangError.FromEvalError(refused.Error);
        Assert.Equal(KatLangErrorCode.DuplicateProperty, reported.Code);
        Assert.Equal("while evaluating dotCall .D of Mid: Property 'D' is already defined", reported.Message);
        Assert.Equal(site, reported.Span);

        // The local-only member at the same site is reported at the same span.
        var localOnly = Evaluator.Run(Read(new Property("D", Body(N(1)), false, PropertyExposure.LocalOnlyConditionalAlgorithm), Const("E", 2)));
        Assert.IsType<EvalError.LocalOnlyProperty>(localOnly.Error.UnwrapContext());
        Assert.Equal(site, KatLangError.FromEvalError(localOnly.Error).Span);
    }

    /// <summary>
    /// Neither declaration is read through the run cache or published: the refused run makes no cache request under either
    /// binding (synchronously) and publishes nothing (the twin), while a sole declaration is read and published under its
    /// own binding, so the recording is not vacuous. The bodies tick, so a run of either would also be an effect.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task Refusal_ReadsAndPublishesNeitherDeclaration(bool explicitCall)
    {
        var first = Prop("D", Body(Add(Tick(), N(100))));
        var second = Prop("D", Body(Add(Tick(), N(200))));
        var selection = new Expr.DotCall(R("Mid"), "D", explicitCall ? OutputBundle.Empty : null);
        Expr Build(params Property[] members) => Program(members, [], selection);

        var sole = new RecordingCache();
        Assert.Equal("ok 101", Describe(Project(Evaluator.RunCountedObserved(Build(first), zeroArgPropertyResultCache: sole).Result)));
        Assert.Contains(sole.Keys, key => ReferenceEquals(key.BindingIdentity, first));
        var soleTwin = new RunScopedAsyncZeroArgPropertyResultCache();
        Assert.Equal("ok 101", Describe(Project((await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(Build(first), zeroArgPropertyResultCache: soleTwin))).Result)));
        Assert.NotEqual(0, soleTwin.PublishedCount);

        foreach (var members in new[] { new[] { first, second }, [second, first] })
        {
            var cache = new RecordingCache();
            Assert.Equal("duplicate D", Describe(Project(Evaluator.RunCountedObserved(Build(members), zeroArgPropertyResultCache: cache).Result)));
            Assert.DoesNotContain(cache.Keys, key => ReferenceEquals(key.BindingIdentity, first) || ReferenceEquals(key.BindingIdentity, second));

            var twin = new RunScopedAsyncZeroArgPropertyResultCache();
            Assert.Equal("duplicate D", Describe(Project((await AsyncEvaluationHarness.Complete(
                Evaluator.RunCountedObservedAsync(Build(members), zeroArgPropertyResultCache: twin))).Result)));
            Assert.Equal(0, twin.PublishedCount);
        }
    }

    /// <summary>
    /// The refusal happens when the selection is demanded, not before: <c>F(a, b) = b + a</c> over <c>F(Mid.D, trace(5))</c>
    /// demands <c>b</c> first, so the host log holds <c>trace 5</c> and then the run is refused, with neither declaration's
    /// <c>trace</c> logged; <c>F(a, b) = b</c> never demands <c>a</c> and gives 5. With one declaration it is called after
    /// <c>b</c>. Synchronously and on the twin.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task Refusal_HappensAtTheSelectionsDemand_AfterEarlierWork(bool asyncTwin)
    {
        var log = new List<string>();
        var operations = HostOperations.Create(
            HostOperation.Create("trace", (args, _) =>
            {
                lock (log) log.Add("trace " + SemanticExplorerHarness.Neutral(args[0]));
                return args[0];
            }, "x"));
        Expr Traced(int value) => Call(R("trace"), N(value));
        Property[] Declarations(bool both)
            => both ? [Prop("D", Body(Traced(1))), Prop("D", Body(Traced(2)))] : [Prop("D", Body(Traced(1)))];
        Expr Build(bool both, Expr row)
        {
            var prelude = new ScopeCtx(null, [], operations.RuntimePreludeAlgorithm.Properties);
            return new Expr.AlgorithmExpr(new Algorithm.User(prelude, [], [],
                [Prop("Mid", With(Declarations(both), N(0))), Prop("F", Fn(["a", "b"], row))],
                new OutputBundle([Call(R("F"), MidD(), Traced(5))])));
        }

        async Task<string> RunLogged(Expr program)
        {
            log.Clear();
            var result = asyncTwin
                ? (await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), hostOperations: operations))).Result
                : Evaluator.RunCountedObserved(program, hostOperations: operations).Result;
            return Describe(Project(result)) + " | " + string.Join(", ", log);
        }

        Assert.Equal("duplicate D | trace 5", await RunLogged(Build(both: true, Add(X("b"), X("a")))));
        Assert.Equal("ok 5 | trace 5", await RunLogged(Build(both: true, X("b"))));
        Assert.Equal("ok 6 | trace 5, trace 1", await RunLogged(Build(both: false, Add(X("b"), X("a")))));
    }

    /// <summary>
    /// Ordinary source is unchanged: the front end refuses a second declaration of a name in one scope, a clause family
    /// is ONE grouped property (so <c>Mid.F</c> selects it), and unique members, a missing member's extension fallback and
    /// the <c>.string</c> intrinsic read as before.
    /// </summary>
    [Fact]
    public async Task ParsedPrograms_SelectAsBefore()
    {
        var diagnostics = SourceProvenance.ExpectFrontEndError("Mid = {\n  D = 1\n  D = 2\n  0\n}\nMid.D");
        Assert.Contains(diagnostics, diagnostic => diagnostic.Code == DiagnosticCode.DuplicateProperty);

        var family = SourceProvenance.ParseValid("Mid = {\n  F(0) = 1\n  F(n) = n + 10\n  0\n}\nMid.F(0), Mid.F(3)");
        var mid = Assert.IsType<Algorithm.User>(family.Root.Properties.Single(property => property.Name == "Mid").Value);
        Assert.Single(mid.Properties, property => property.Name == "F");

        foreach (var (source, expected) in new[]
        {
            ("Mid = {\n  F(0) = 1\n  F(n) = n + 10\n  0\n}\nMid.F(0), Mid.F(3)", "ok S[1, 13]"),
            ("Mid = {\n  D = 1\n  E = 2\n  0\n}\nMid.D + Mid.E", "ok 3"),
            ("Mid = {\n  E = 2\n  0\n}\nD(r) = 999\nMid.D", "ok 999"),
            ("Mid = {\n  E = 2\n  7\n}\nMid.string", "ok '7'"),
        })
        foreach (var route in Routes)
            Assert.Equal(expected, Describe(await Run(route, new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root))));
    }

    /// <summary>Records every synchronous cache request's key around the ordinary run-scoped law.</summary>
    private sealed class RecordingCache : IZeroArgPropertyResultCache
    {
        private readonly RunScopedZeroArgPropertyResultCache _inner = new();

        internal List<ZeroArgPropertyCacheKey> Keys { get; } = [];

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            Keys.Add(ZeroArgPropertyCacheKey.FromExecution(execution));
            return _inner.GetOrEvaluate(execution, evaluate);
        }

        public EvalResult<ZeroArgPropertyResult> Invoke(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            Keys.Add(ZeroArgPropertyCacheKey.FromExecution(execution));
            return _inner.Invoke(execution, evaluate);
        }
    }
}
