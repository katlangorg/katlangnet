using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE DUPLICATE REFUSAL OF AN <c>open</c> TARGET'S MEMBER STEP (owner decision 2026-12-09, option 1; C#
/// <c>Evaluator.ResolveOpenPropAccess</c> and the member step of <c>Evaluator.OpenStructure</c>, both over the direct
/// selection's <c>Evaluator.LookupMemberNotingRepeat</c>; Lean <c>memberDuplicate?</c> in <c>resolveAlgForOpen</c> and
/// <c>openNavigateWith</c>). The direct selection <c>Mid.D</c> of a member the host-built <c>Mid</c> declares twice is
/// refused (<see cref="DotMemberDuplicateRefusalTests"/>), and so is an <c>open</c> target that steps through the same
/// <c>D</c>, with the same <see cref="EvalError.DuplicateProperty"/> for <c>D</c>, in either declaration order: a written
/// dotted step (<c>open Mid.D</c>) before its builtin, visibility and access checks, and a member step of a crossed
/// transparent reference's static path (<c>A = Mid.D</c>, <c>open A</c>) before its access check. The refusal is made when
/// a lookup consults the opening level's <c>open</c> list, before either declaration's members run or are published and
/// before any fallback: no sibling target's or farther level's provider of the name and no <c>.Algorithm</c> runtime link
/// is selected instead. Before the rule each of these silently used the first declaration, so each refused scenario also runs with
/// only its first and only its second declaration, whose outcomes differ: the refusal is told apart from both. The check
/// is local to the requested name: a unique <c>E</c> beside two <c>D</c>s, a unique <c>D</c> beside two <c>E</c>s and a
/// miss beside two <c>E</c>s resolve as before; the target's head and a reference's name head keep the structural parent
/// search's refusal, which comes first; and a level whose <c>open</c> list is never consulted refuses nothing. Every
/// scenario runs on the synchronous and the asynchronous routes. The Lean half and the matched host-built rows are HP-43
/// (<see cref="HostParentDifferentialCorpus"/>).
/// </summary>
public sealed class OpenTargetStepDuplicateRefusalTests
{
    // ── Fixtures ─────────────────────────────────────────────────────────────────────────────

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr X(string name) => new Expr.Param(name);
    private static Expr Add(Expr a, Expr b) => new Expr.Binary(BinaryOp.Add, a, b);
    private static Expr Div(Expr a, Expr b) => new Expr.Binary(BinaryOp.Div, a, b);
    private static Expr Tick() => new Expr.Call(R("tick"), OutputBundle.Empty);
    private static Expr Call(Expr callee, params Expr[] args) => new Expr.Call(callee, new OutputBundle(args));
    private static Expr Dot(Expr target, string name) => new Expr.DotCall(target, name, null);

    /// <summary>The written path <c>Mid.steps…</c>.</summary>
    private static Expr Path(params string[] steps) => steps.Aggregate(R("Mid"), Dot);

    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], new OutputBundle(rows));
    private static Algorithm.User With(Property[] properties, params Expr[] rows) => new(null, [], [], properties, new OutputBundle(rows));

    private static Algorithm.User Fn(string[] parameters, params Expr[] rows)
        => new(null, Algorithm.NormalParameters(parameters), [], [], new OutputBundle(rows)) { HasExplicitParameterList = true };

    /// <summary><c>{ open opens / rows }</c>: a level with an <c>open</c> list of its own.</summary>
    private static Algorithm.User Opening(Expr[] opens, params Expr[] rows) => new(null, [], opens, [], new OutputBundle(rows));

    private static Algorithm.Alias AliasOf(Expr target) => new(null, [], [], target);
    private static Property Prop(string name, Algorithm value) => new(name, value);
    private static Property Public(string name, Algorithm value) => new(name, value, IsPublic: true);

    /// <summary><c>public name = { public P = value / 0 }</c>: a provider of <c>P</c>.</summary>
    private static Property Provider(string name, int value) => Public(name, With([Public("P", Body(N(value)))], N(0)));

    /// <summary><c>public name = { public Q = { public P = value / 0 } / 0 }</c>: a receiver stepped through to <c>Q</c>.</summary>
    private static Property Holder(string name, int value) => Public(name, With([Provider("Q", value)], N(0)));

    /// <summary>
    /// The root <c>{ open opens / Mid = { mid / 0 } / more / rows }</c>: the root's body is entered and admitted,
    /// <c>Mid</c>'s never is, since an <c>open</c> target reads it through its structure.
    /// </summary>
    private static Expr Program(Expr[] opens, Property[] mid, Property[] more, params Expr[] rows)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], opens, [Prop("Mid", With(mid, N(0))), .. more], new OutputBundle(rows)));

    /// <summary>
    /// The host pattern of <see cref="StructuralParentLookupTests"/>: the root opens a block whose PRE-WIRED parent is a host
    /// level that declares <paramref name="host"/> and outputs the block's <c>Run = { open opens / more / rows }</c>. No
    /// level of the host chain is ever entered.
    /// </summary>
    private static Expr Hosted(Property[] host, Expr[] opens, Property[] more, params Expr[] rows)
    {
        var run = new Algorithm.User(null, [], opens, more, new OutputBundle(rows));
        var block = new Algorithm.User(new ScopeCtx(null, [], host), [], [], [Public("Run", run)], OutputBundle.Empty);
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(block)], [], new OutputBundle([R("Run")])));
    }

    /// <summary>A receiver list of at least the property index's width: the members, then filler names.</summary>
    private static Property[] Wide(Property[] members)
        => [.. members, .. Enumerable.Range(0, PropertyBindingIndexCache.MinimumIndexedPropertyCount).Select(i => Prop($"F{i}", Body(N(i))))];

    /// <summary>How a scenario places its two declarations of one name.</summary>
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
        // A written dotted step (ResolveOpenPropAccess, Lean `resolveAlgForOpen`): the target's last step, an inner step,
        // a step below a unique one, and a receiver at least as wide as the property index (the verdict is read from the
        // index build).
        ["written"] = () => new(place => Program([Path("D")], place(Provider("D", 1), Provider("D", 2)), [], R("P")),
            "D", "ok 1", "ok 2"),
        ["written-inner-step"] = () => new(place => Program([Path("D", "Q")], place(Holder("D", 1), Holder("D", 2)), [], R("P")),
            "D", "ok 1", "ok 2"),
        ["written-below-a-unique-step"] = () => new(place => Program([Path("U", "D")],
            [Public("U", With(place(Provider("D", 1), Provider("D", 2)), N(0)))], [], R("P")), "D", "ok 1", "ok 2"),
        ["written-indexed"] = () => new(place => Program([Path("D")], Wide(place(Provider("D", 1), Provider("D", 2))), [], R("P")),
            "D", "ok 1", "ok 2"),
        // A member spelled like the intrinsic is a member like any other.
        ["written-algorithm-member"] = () => new(place => Program([Path("Algorithm")],
            place(Provider("Algorithm", 1), Provider("Algorithm", 2)), [], R("P")), "Algorithm", "ok 1", "ok 2"),
        // Before the builtin and visibility checks: a builtin or private first declaration would otherwise be that error.
        ["written-before-builtin-check"] = () => new(place => Program([Path("D")],
            place(Public("D", new Algorithm.Builtin(BuiltinId.count)), Provider("D", 2)), [], R("P")), "D", "err illegalInOpen", "ok 2"),
        ["written-before-visibility-check"] = () => new(place => Program([Path("D")],
            place(Prop("D", With([Public("P", Body(N(1)))], N(0))), Provider("D", 2)), [], R("P")), "D", "err notPublicProperty", "ok 2"),

        // A member step of a crossed reference's static path (OpenStructure, Lean `openNavigateWith`): the reference opened
        // itself, an inner step, a reference reached by a name run, and a reference crossed by a written step's receiver.
        ["crossed"] = () => new(place => Program([R("A")], place(Provider("D", 1), Provider("D", 2)), [Prop("A", AliasOf(Path("D")))],
            R("P")), "D", "ok 1", "ok 2"),
        ["crossed-inner-step"] = () => new(place => Program([R("A")], place(Holder("D", 1), Holder("D", 2)),
            [Prop("A", AliasOf(Path("D", "Q")))], R("P")), "D", "ok 1", "ok 2"),
        ["crossed-indexed"] = () => new(place => Program([R("A")], Wide(place(Provider("D", 1), Provider("D", 2))),
            [Prop("A", AliasOf(Path("D")))], R("P")), "D", "ok 1", "ok 2"),
        ["crossed-after-a-name-run"] = () => new(place => Program([R("B")], place(Provider("D", 1), Provider("D", 2)),
            [Prop("A", AliasOf(Path("D"))), Prop("B", AliasOf(R("A")))], R("P")), "D", "ok 1", "ok 2"),
        ["crossed-by-a-written-step"] = () => new(place => Program([Dot(R("A"), "Q")], place(Holder("D", 1), Holder("D", 2)),
            [Prop("A", AliasOf(Path("D")))], R("P")), "D", "ok 1", "ok 2"),
        // A member spelled `Algorithm` that the receiver declares twice is refused, never the runtime link a miss is.
        ["crossed-algorithm-member"] = () => new(place => Program([R("A")], place(Provider("Algorithm", 1), Provider("Algorithm", 2)),
            [Prop("A", AliasOf(Path("Algorithm")))], R("P")), "Algorithm", "ok 1", "ok 2"),
        // Before the access check: a local-only first declaration would otherwise be the local-only error.
        ["crossed-before-access-check"] = () => new(place => Program([R("A")],
            place(new Property("D", With([Public("P", Body(N(1)))], N(0)), true, PropertyExposure.LocalOnlyConditionalAlgorithm),
                Provider("D", 2)), [Prop("A", AliasOf(Path("D")))], R("P")), "D", "err localOnlyProperty", "ok 2"),

        // No fallback: the refused target ends the lookup, so neither a sibling target of the same open list (`open Other,
        // Mid.D`: the second D alone provides no P, so Other alone would provide it) nor a farther level's open provides the
        // name instead. (A declaration of the name anywhere on the owner walk is read before any open list is consulted.)
        ["no-sibling-provider"] = () => new(place => Program([R("Other"), Path("D")],
            place(Provider("D", 1), Public("D", With([Public("Z", Body(N(2)))], N(0)))),
            [Prop("Other", With([Public("P", Body(N(999)))], N(0)))], R("P")), "D", "err ambiguousOpen", "ok 999"),
        ["no-farther-provider"] = () => new(place => Program([R("Other")], place(Provider("D", 1), Provider("D", 2)),
            [Prop("Other", With([Public("P", Body(N(999)))], N(0))), Prop("Inner", Opening([R("A")], R("P"))),
                Prop("A", AliasOf(Path("D")))], R("Inner")), "D", "ok 1", "ok 2"),
        // Before either declaration's members run: each would fail with its own error.
        ["before-either-runs"] = () => new(place => Program([Path("D")],
            place(Public("D", With([Public("P", Body(Div(N(1), N(0))))], N(0))), Public("D", With([Public("P", Body(R("Nope")))], N(0)))),
            [], R("P")), "D", "err div0", "err unknownName"),

        // The target's head and a reference's name head keep the structural parent search's refusal (HP-33).
        ["head-declared-twice"] = () => new(place => Hosted(
            place(Prop("Mid", With([Provider("D", 1)], N(0))), Prop("Mid", With([Provider("D", 2)], N(0)))), [Path("D")], [], R("P")),
            "Mid", "ok 1", "ok 2"),
        ["reference-head-declared-twice"] = () => new(place => Hosted(
            place(Prop("Mid", With([Provider("D", 1)], N(0))), Prop("Mid", With([Provider("D", 2)], N(0)))), [R("A")],
            [Prop("A", AliasOf(Path("D")))], R("P")), "Mid", "ok 1", "ok 2"),

        // Controls: the verdict is local to the requested name, and an unconsulted open list is never resolved.
        ["unique-E-beside-duplicate-D"] = () => new(place => Program([Path("E")], [.. place(Provider("D", 1), Provider("D", 2)), Provider("E", 5)],
            [], R("P")), Value: "ok 5"),
        ["unique-E-beside-duplicate-D-crossed"] = () => new(place => Program([R("A")],
            [.. place(Provider("D", 1), Provider("D", 2)), Provider("E", 5)], [Prop("A", AliasOf(Path("E")))], R("P")), Value: "ok 5"),
        ["unique-D-beside-duplicate-E"] = () => new(place => Program([Path("D")], [.. place(Provider("E", 1), Provider("E", 2)), Provider("D", 5)],
            [], R("P")), Value: "ok 5"),
        ["unique-D-beside-duplicate-E-crossed"] = () => new(place => Program([R("A")],
            [.. place(Provider("E", 1), Provider("E", 2)), Provider("D", 5)], [Prop("A", AliasOf(Path("D")))], R("P")), Value: "ok 5"),
        ["unique-D-beside-duplicate-E-indexed"] = () => new(place => Program([Path("D")],
            Wide([.. place(Provider("E", 1), Provider("E", 2)), Provider("D", 5)]), [], R("P")), Value: "ok 5"),
        ["miss-beside-duplicate-E"] = () => new(place => Program([Path("D")], place(Provider("E", 1), Provider("E", 2)), [], R("P")),
            Value: "err unknownProperty"),
        ["miss-beside-duplicate-E-crossed"] = () => new(place => Program([R("A")], place(Provider("E", 1), Provider("E", 2)),
            [Prop("A", AliasOf(Path("D")))], R("P")), Value: "err illegalInEval"),
        // An `.Algorithm` miss is the runtime link, as before: the walk ends at the reference, which provides no `P`.
        ["algorithm-miss-beside-duplicate-E-crossed"] = () => new(place => Program([R("A")], place(Provider("E", 1), Provider("E", 2)),
            [Prop("A", AliasOf(Path("Algorithm")))], R("P")), Value: "err unknownName"),
        ["never-consulted"] = () => new(place => Program([Path("D")], place(Provider("D", 1), Provider("D", 2)), [], N(5)), Value: "ok 5"),
        ["own-declaration-first"] = () => new(place => Program([Path("D")], place(Provider("D", 1), Provider("D", 2)),
            [Prop("P", Body(N(7)))], R("P")), Value: "ok 7"),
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
    public async Task OpenTargetStep_ThroughAMemberDeclaredTwice_IsRefusedInEitherOrder(string id, Route route)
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
    /// The refusal is the structured <see cref="EvalError.DuplicateProperty"/> for the stepped member, with its public code
    /// and message (in the <c>open</c>'s resolution context), at the step's span — the written step's, or the crossed
    /// reference's member step's — where the step's other refusals are reported too.
    /// </summary>
    [Fact]
    public async Task Refusal_IsTheStructuredDuplicateDiagnostic_AtTheStepsSite()
    {
        var writtenSite = new SourceSpan(new SourcePosition(1, 6), new SourcePosition(1, 11));
        var crossedSite = new SourceSpan(new SourcePosition(2, 5), new SourcePosition(2, 10));
        Expr Written(params Property[] members)
            => Program([new Expr.DotCall(R("Mid"), "D") { Span = writtenSite }], members, [], R("P"));
        Expr Crossed(params Property[] members)
            => Program([R("A")], members, [Prop("A", AliasOf(new Expr.DotCall(R("Mid"), "D") { Span = crossedSite }))], R("P"));

        foreach (var (build, site, context) in new (Func<Property[], Expr>, SourceSpan, string)[]
        {
            (members => Written(members), writtenSite, "while resolving open: Mid.D: "),
            (members => Crossed(members), crossedSite, "while resolving open: A: "),
        })
        foreach (var members in new[] { new[] { Provider("D", 1), Provider("D", 2) }, [Provider("D", 2), Provider("D", 1)] })
        foreach (var route in Routes)
        {
            var refused = await Run(route, build(members));
            Assert.True(refused.IsError);
            var duplicate = Assert.IsType<EvalError.DuplicateProperty>(refused.Error.UnwrapContext());
            Assert.Equal("D", duplicate.Name);
            Assert.Equal(KatLangErrorCode.DuplicateProperty, refused.Error.Code);
            Assert.Equal("Property 'D' is already defined", KatLangError.FromEvalError(duplicate).Message);
            var reported = KatLangError.FromEvalError(refused.Error);
            Assert.Equal(KatLangErrorCode.DuplicateProperty, reported.Code);
            Assert.Equal(context + "Property 'D' is already defined", reported.Message);
            Assert.Equal(site, reported.Span);
        }

        // The written step's visibility refusal and the crossed step's local-only refusal are reported at the same spans.
        var notPublic = Evaluator.Run(Written(Prop("D", With([Public("P", Body(N(1)))], N(0)))));
        Assert.IsType<EvalError.NotPublicProperty>(notPublic.Error.UnwrapContext());
        Assert.Equal(writtenSite, KatLangError.FromEvalError(notPublic.Error).Span);
        var localOnly = Evaluator.Run(Crossed(
            new Property("D", With([Public("P", Body(N(1)))], N(0)), true, PropertyExposure.LocalOnlyConditionalAlgorithm)));
        Assert.IsType<EvalError.LocalOnlyProperty>(localOnly.Error.UnwrapContext());
        Assert.Equal(crossedSite, KatLangError.FromEvalError(localOnly.Error).Span);
    }

    /// <summary>
    /// A head the host level declares twice is refused for the head even when the stepped member is declared twice too:
    /// the head is the target's first step (Lean <c>openTargetHeadDuplicate?</c>, asked before the path; a reference's name
    /// head, <c>openStructure</c>'s <c>parentPropertyDuplicate?</c>, before its member steps).
    /// </summary>
    [Fact]
    public async Task HeadRefusal_ComesBeforeTheStepRefusal()
    {
        Property Mid(int first, int second) => Prop("Mid", With([Provider("D", first), Provider("D", second)], N(0)));
        foreach (var route in Routes)
        {
            Assert.Equal("duplicate Mid", Describe(await Run(route, Hosted([Mid(1, 2), Mid(3, 4)], [Path("D")], [], R("P")))));
            Assert.Equal("duplicate Mid", Describe(await Run(route,
                Hosted([Mid(1, 2), Mid(3, 4)], [R("A")], [Prop("A", AliasOf(Path("D")))], R("P")))));
            // One head: the step's refusal.
            Assert.Equal("duplicate D", Describe(await Run(route, Hosted([Mid(1, 2)], [Path("D")], [], R("P")))));
            Assert.Equal("duplicate D", Describe(await Run(route,
                Hosted([Mid(1, 2)], [R("A")], [Prop("A", AliasOf(Path("D")))], R("P")))));
        }
    }

    /// <summary>
    /// Neither declaration's members are read through the run cache or published: the refused run makes no cache request
    /// under either declaration's <c>P</c> (synchronously) and publishes nothing (the twin), while a sole declaration's
    /// <c>P</c> is read and published under its own binding, so the recording is not vacuous. The members tick, so a run of
    /// either would also be an effect.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task Refusal_ReadsAndPublishesNeitherDeclaration(bool crossed)
    {
        var firstP = Public("P", Body(Add(Tick(), N(100))));
        var secondP = Public("P", Body(Add(Tick(), N(200))));
        var first = Public("D", With([firstP], N(0)));
        var second = Public("D", With([secondP], N(0)));
        Expr Build(params Property[] members) => crossed
            ? Program([R("A")], members, [Prop("A", AliasOf(Path("D")))], R("P"))
            : Program([Path("D")], members, [], R("P"));
        bool Declared(ZeroArgPropertyCacheKey key)
            => ReferenceEquals(key.BindingIdentity, first) || ReferenceEquals(key.BindingIdentity, second)
                || ReferenceEquals(key.BindingIdentity, firstP) || ReferenceEquals(key.BindingIdentity, secondP);

        var sole = new RecordingCache();
        Assert.Equal("ok 101", Describe(Project(Evaluator.RunCountedObserved(Build(first), zeroArgPropertyResultCache: sole).Result)));
        Assert.Contains(sole.Keys, key => ReferenceEquals(key.BindingIdentity, firstP));
        var soleTwin = new RunScopedAsyncZeroArgPropertyResultCache();
        Assert.Equal("ok 101", Describe(Project((await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(Build(first), zeroArgPropertyResultCache: soleTwin))).Result)));
        Assert.NotEqual(0, soleTwin.PublishedCount);

        foreach (var members in new[] { new[] { first, second }, [second, first] })
        {
            var cache = new RecordingCache();
            Assert.Equal("duplicate D", Describe(Project(Evaluator.RunCountedObserved(Build(members), zeroArgPropertyResultCache: cache).Result)));
            Assert.DoesNotContain(cache.Keys, Declared);

            var twin = new RunScopedAsyncZeroArgPropertyResultCache();
            Assert.Equal("duplicate D", Describe(Project((await AsyncEvaluationHarness.Complete(
                Evaluator.RunCountedObservedAsync(Build(members), zeroArgPropertyResultCache: twin))).Result)));
            Assert.Equal(0, twin.PublishedCount);
        }
    }

    /// <summary>
    /// The refusal happens when a lookup consults the opening level's <c>open</c> list, not before: <c>F(a, b) = b + a</c>
    /// over <c>F(P, trace(5))</c> demands <c>b</c> first, so the host log holds <c>trace 5</c> and then the run is refused,
    /// with neither declaration's <c>trace</c> logged; <c>F(a, b) = b</c> never demands <c>a</c> and gives 5. With one
    /// declaration its <c>P</c> is called after <c>b</c>. Synchronously and on the twin, written and crossed.
    /// </summary>
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public async Task Refusal_HappensWhenTheOpensAreConsulted_AfterEarlierWork(bool asyncTwin, bool crossed)
    {
        var log = new List<string>();
        var operations = HostOperations.Create(
            HostOperation.Create("trace", (args, _) =>
            {
                lock (log) log.Add("trace " + SemanticExplorerHarness.Neutral(args[0]));
                return args[0];
            }, "x"));
        Expr Traced(int value) => Call(R("trace"), N(value));
        Property Traces(int value) => Public("D", With([Public("P", Body(Traced(value)))], N(0)));
        Expr Build(bool both, Expr row)
        {
            var prelude = new ScopeCtx(null, [], operations.RuntimePreludeAlgorithm.Properties);
            Property[] more = crossed ? [Prop("A", AliasOf(Path("D")))] : [];
            return new Expr.AlgorithmExpr(new Algorithm.User(prelude, [], [crossed ? R("A") : Path("D")],
                [Prop("Mid", With(both ? [Traces(1), Traces(2)] : [Traces(1)], N(0))), Prop("F", Fn(["a", "b"], row)), .. more],
                new OutputBundle([Call(R("F"), R("P"), Traced(5))])));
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
    /// Ordinary source is unchanged: the front end refuses a second declaration of a name in one scope, and a written
    /// target, a crossed reference and a step below a unique member resolve as before on every route; a missing member is
    /// the front end's unresolved open target.
    /// </summary>
    [Fact]
    public async Task ParsedPrograms_ResolveAsBefore()
    {
        const string Mid = "Mid = {\n  public D = {\n    public P = 1\n    0\n  }\n  public E = {\n    public P = 5\n    0\n  }\n  0\n}\n";
        var duplicated = SourceProvenance.ExpectFrontEndError(
            "open Mid.D\nMid = {\n  public D = {\n    public P = 1\n    0\n  }\n  public D = {\n    public P = 2\n    0\n  }\n  0\n}\nP");
        Assert.Contains(duplicated, diagnostic => diagnostic.Code == DiagnosticCode.DuplicateProperty);

        var missing = SourceProvenance.ExpectFrontEndError("open Mid.Z\n" + Mid + "P");
        Assert.Contains(missing, diagnostic => diagnostic.Code == DiagnosticCode.UnresolvedOpenTarget);

        foreach (var (source, expected) in new[]
        {
            ("open Mid.D\n" + Mid + "P", "ok 1"),
            ("open Mid.E\n" + Mid + "P", "ok 5"),
            ("open A\nA = Mid.D\n" + Mid + "P", "ok 1"),
            ("open A\nA = Mid.E\n" + Mid + "P", "ok 5"),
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
