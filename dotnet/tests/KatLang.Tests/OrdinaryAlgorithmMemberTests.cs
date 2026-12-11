using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Owner decision C2-1 (2026-12-10): <c>Algorithm</c> is an ordinary member name. <c>t.Algorithm</c> selects
/// <c>t</c>'s declared member exactly as <c>t.N</c> does, whatever form the receiver takes, and only on a miss takes
/// its one fallback, the callee of a call reference, where an ordinary name takes the lexical extension. An alias is
/// classified by what its target denotes, not by its spelling: a callable alias whose target's head is known only at
/// run time (a parameter, a runtime alias or an alias of one) decides the edge member-first when it is used, for every
/// member name, so with <c>R = y</c>, <c>A = R.Algorithm</c> behaves like <c>A = y.Algorithm</c> and <c>A = R.Inc</c>
/// like <c>A = y.Inc</c>. One timing rule applies to every spelling: a selection is decided when a supply depends on
/// it, and a member's access is checked when the edge is used, for a loop step at the first iteration that calls it.
///
/// <para>Every program of the decision's brief, with its value or error, its <c>tick()</c> count and its step count
/// on the public synchronous and asynchronous entry points, the generic and optimized evaluators, the suspending
/// asynchronous evaluator and the forced asynchronous twin. <see cref="Pin.Was"/> records the outcome on the code
/// before the decision (7cbc547f) wherever it changed. The Lean pins are the conformance cases named in
/// <see cref="Pin.Case"/> (<c>LanguageSpecCases</c>) and their tick guards in
/// <c>SupplyTimeClassificationGuards.lean</c>; Lean counts no evaluation steps.</para>
/// </summary>
public class OrdinaryAlgorithmMemberTests
{
    /// <summary>One pinned program: <see cref="Expected"/> is <c>ok VALUE</c> (neutral) or <c>err CODE</c>.</summary>
    public sealed record Pin(string Id, string Source, string Expected, int Ticks, long Steps, string? Case = null,
        string? Was = null);

    private const string Box10 = "Box = {\n  public Algorithm(z) = z * 10\n  0\n}\n";
    private const string Box6 = "Box = {\n  public Algorithm(k) = k + 1\n  public Inc(k) = k + 1\n  0\n}\n";
    private const string BoxInc = "Box = {\n  public Inc(k) = k + 1\n  0\n}\n";
    private const string MarkFixture = "Cap(meta r) = r\nMark(t, v) = if(t >= 0, v, v)\n";
    private const string BoxStep = "Box(k) = {\n    public Step(z) = z * 10\n    k\n}\n";
    private const string BoxStepK = "Box(k) = {\n    public Step(z) = z + k\n    k\n}\n";
    private const string MarkReceiver = "F(Mark(tick(), Cap(Box(0))).Algorithm)";
    private const string StepExtension = "Step(t, z) = t + z\n";
    private const string TickReceiver = "Use(if(tick() >= 0, 5, 5))";
    private const string DFixture = "Cap(meta r) = r\nSpy(x) = 0\nMark(t, v) = if(t >= 0, v, v)\nBox(k) = {\n  public Algorithm = 5\n  k\n}\n"
        + "W(v) = if(Spy(v) == 0, Cap(v).Algorithm, 0)\n";

    private static string Body(string rows) => "F(y) = {\n" + rows + "\n}\n";

    private static string RuntimeBody(string row) => "F(y) = {\n  R = y\n  " + row + "\n}\n";

    /// <summary><c>G(x) = { public NAME(z) = z + x; 0 }</c>: outside a call of <c>G</c> its member cannot be called.</summary>
    internal static string GMember(string name) => $"G(x) = {{\n    public {name}(z) = z + x\n    0\n}}\n";

    private static IEnumerable<Pin> LoopTable()
    {
        foreach (var name in new[] { "F", "Algorithm" })
        {
            var prefix = name == "F" ? "loop-step-member-check" : "loop-step-algorithm-member-check";
            foreach (var (count, countId, expected, ticks) in new[]
            {
                ("0", "zero-iterations", "ok 1", 0),
                ("1", "one-iteration", "err LocalOnlyProperty", 0),
                ("tick()", "counted", "err LocalOnlyProperty", 1),
            })
            {
                foreach (var form in new[] { "dotted", "grouped" })
                {
                    var step = form == "dotted" ? $"y.{name}(1)" : $"(y.{name})(1)";
                    var row = $"repeat({step}, {count})" + (count == "tick()" ? ", tick()" : "");
                    var was = (name, form, count) switch
                    {
                        ("F", "dotted", "0") => "err LocalOnlyProperty at the loop's setup",
                        ("F", "dotted", "tick()") => "err LocalOnlyProperty at the loop's setup, before the count (0 ticks)",
                        _ => null,
                    };
                    yield return new Pin($"loop-{name}-{form}-{countId}", GMember(name) + $"Use(y) = {row}\nUse(G)",
                        expected, ticks, 1, $"{prefix}-runtime-receiver-{form}-{countId}", was);
                }
            }
        }
    }

    private static readonly Pin[] Pins =
    [
        // The brief's required outcomes: Box = { public Algorithm(z) = z * 10; 0 }, F(Box), each 10.
        new("box10-grouped-parameter", Box10 + "F(y) = (y.Algorithm)(1)\nF(Box)", "ok 10", 0, 2,
            "runtime-alias-algorithm-member-grouped-on-a-parameter"),
        new("box10-alias-of-parameter", Box10 + Body("  A = y.Algorithm\n  A(1)") + "F(Box)", "ok 10", 0, 2,
            "runtime-alias-algorithm-member-alias-of-a-parameter"),
        new("box10-grouped-runtime-alias", Box10 + RuntimeBody("(R.Algorithm)(1)") + "F(Box)", "ok 10", 0, 2,
            "runtime-alias-algorithm-member-grouped-through-a-runtime-alias"),
        new("box10-dotted-runtime-alias", Box10 + RuntimeBody("R.Algorithm(1)") + "F(Box)", "ok 10", 0, 2,
            "runtime-alias-algorithm-member-dotted-through-a-runtime-alias"),
        new("box10-static-alias", Box10 + "R = Box\nA = R.Algorithm\nA(1)", "ok 10", 0, 1,
            "runtime-alias-algorithm-member-alias-of-a-static-path"),
        new("box10-alias-of-runtime-alias", Box10 + RuntimeBody("A = R.Algorithm\n  A(1)") + "F(Box)", "ok 10", 0, 2,
            "runtime-alias-algorithm-member-alias-of-a-runtime-alias", Was: "err IllegalInEval"),
        new("box10-alias-of-runtime-alias-unused-step", Box10 + RuntimeBody("A = R.Algorithm\n  repeat(A(1), 0)") + "F(Box)",
            "ok 1", 0, 1, "loop-step-alias-of-runtime-alias-calls-the-declared-member (probe)"),
        new("box10-alias-of-runtime-alias-step", Box10 + RuntimeBody("A = R.Algorithm\n  repeat(A(1), 1)") + "F(Box)",
            "ok 10", 0, 2, "loop-step-alias-of-runtime-alias-calls-the-declared-member", Was: "err NotAnAlgorithm"),

        // C-Q1…C-Q6: Box = { public Algorithm(k) = k + 1; public Inc(k) = k + 1; 0 }, F(Box), each 6.
        new("C-Q1", Box6 + RuntimeBody("R.Algorithm(5)") + "F(Box)", "ok 6", 0, 2,
            "runtime-alias-member-dotted-through-a-runtime-alias"),
        new("C-Q2", Box6 + RuntimeBody("A = R.Algorithm\n  A(5)") + "F(Box)", "ok 6", 0, 2,
            "runtime-alias-member-algorithm-alias-of-a-runtime-alias", Was: "err IllegalInEval"),
        new("C-Q3", Box6 + RuntimeBody("A = R.Inc\n  A(5)") + "F(Box)", "ok 6", 0, 2,
            "runtime-alias-member-alias-of-a-runtime-alias", Was: "err ArityMismatch"),
        new("C-Q4", Box6 + Body("  A = y.Algorithm\n  A(5)") + "F(Box)", "ok 6", 0, 2,
            "runtime-alias-member-algorithm-alias-of-a-parameter"),
        new("C-Q5", Box6 + Body("  A = y.Inc\n  A(5)") + "F(Box)", "ok 6", 0, 2,
            "runtime-alias-member-alias-of-a-parameter"),
        new("C-Q6", Box6 + RuntimeBody("A = R.Algorithm\n  repeat(A(5), 1)") + "F(Box)", "ok 6", 0, 2,
            "loop-step-alias-of-runtime-alias-selects-the-declared-member", Was: "err NotAnAlgorithm"),
        new("C-Q6-Inc", Box6 + RuntimeBody("A = R.Inc\n  repeat(A(5), 1)") + "F(Box)", "ok 6", 0, 2,
            "loop-step-alias-of-runtime-alias-selects-the-declared-member (probe)", Was: "err ArityMismatch"),
        new("C-Q3-chain", Box6 + RuntimeBody("S = R\n  A = S.Inc\n  A(5)") + "F(Box)", "ok 6", 0, 2,
            Was: "err ArityMismatch"),
        new("C-Q3-path", Box6 + "Outer = {\n  public Sub = Box\n  0\n}\n" + RuntimeBody("A = R.Sub.Inc\n  A(5)") + "F(Outer)",
            "ok 6", 0, 2, Was: "err ArityMismatch"),
        new("C-Q3-alias-of-alias", BoxInc + RuntimeBody("A = R.Inc\n  C = A\n  C(5), A(6)") + "F(Box)", "ok S[6, 7]", 0, 3,
            "runtime-alias-member-alias-of-a-runtime-alias (probe)", Was: "err ArityMismatch"),
        new("value-member-alias", "Box = {\n  public V = 7\n  0\n}\n" + RuntimeBody("A = R.V\n  A, A()") + "F(Box)",
            "ok S[7, 7]", 0, 3, "runtime-alias-member-value-alias-of-a-runtime-alias", Was: "err ArityMismatch"),
        new("value-member-alias-tick", "Box = {\n  public V = tick()\n  0\n}\n" + RuntimeBody("A = R.V\n  A, A(), A") + "F(Box)",
            "ok S[1, 2, 1]", 2, 3, "runtime-alias-member-value-alias-of-a-runtime-alias (probe)", Was: "err ArityMismatch"),
        // An alias row infers no parameter from its member name (OD-B), through `R = y` as through `y`.
        new("missing-member-inferred-extension", "Dbl(t) = 2\n" + BoxInc + RuntimeBody("A = R.Twice\n  A(Dbl)") + "F(Box)",
            "err ArityMismatch", 0, 2, "runtime-alias-member-path-infers-no-parameter", Was: "ok 2"),
        new("missing-member-inferred-extension-parameter", "Dbl(t) = 2\n" + BoxInc + Body("  A = y.Twice\n  A(Dbl)") + "F(Box)",
            "err ArityMismatch", 0, 2, "runtime-alias-member-path-infers-no-parameter (probe)"),
        new("missing-member-called", BoxInc + RuntimeBody("A = R.Nope\n  A(5)") + "F(Box)", "err ArityMismatch", 0, 2,
            "runtime-alias-member-path-infers-no-parameter (probe)", Was: "err NotAnAlgorithm"),
        new("missing-member-called-parameter", BoxInc + Body("  A = y.Nope\n  A(5)") + "F(Box)", "err ArityMismatch", 0, 2),
        // A static path whose member does not exist denotes no member: the row is no alias (unchanged).
        new("static-missing-member", "Box = {\n  public Algorithm(k) = k + 1\n  0\n}\nR = Box\nA = R.Inc\nA(5)",
            "err NotAnAlgorithm", 0, 1),

        // SupplyTimeClassificationTests D1, D2 and L1mRun: the declared member `Algorithm = 5` of Box(0) through R = y.
        new("D1", DFixture + RuntimeBody("A = R.Algorithm\n  W(A(1))") + MarkReceiver, "ok 5", 1, 7,
            "runtime-alias-declared-member-is-the-captured-callee", Was: "err IllegalInEval"),
        new("D2", DFixture + RuntimeBody("A = R.Algorithm\n  Cap(y(0)).Algorithm(5), repeat(A(0), 0), W(A(1))") + MarkReceiver,
            "ok S[5, 0, 5]", 1, 9, "runtime-alias-declared-member-after-a-projection-and-an-unused-loop", Was: "err IllegalInEval"),
        new("L1mRun", MarkFixture + "Box(k) = {\n  public Algorithm = 5\n  k\n}\n" + RuntimeBody("A = R.Algorithm\n  repeat(A(1), tick()), tick()")
            + MarkReceiver, "err ArityMismatch", 2, 4, "loop-step-runtime-alias-member-route-setup-projects-nothing (probe)",
            Was: "err NotAnAlgorithm"),

        // The unchanged controls: an ordinary name's miss takes the lexical extension, which decides the initial state.
        new("extension-zero-iterations", StepExtension + "Use(y) = repeat(y.Step(1), 0), tick()\n" + TickReceiver,
            "ok S[S[5, 1], 2]", 2, 1, "loop-step-runtime-receiver-extension-zero-iterations"),
        new("extension-one-iteration", StepExtension + "Use(y) = repeat(y.Step(1), 1), tick()\n" + TickReceiver,
            "ok S[6, 2]", 2, 2, "loop-step-runtime-receiver-extension-one-iteration"),
        new("extension-grouped-zero-iterations", StepExtension + "Use(y) = repeat((y.Step)(1), 0), tick()\n" + TickReceiver,
            "ok S[1, 1]", 1, 1, "loop-step-runtime-receiver-grouped-extension-zero-iterations"),
        new("unknown-extension-zero-iterations", "Use(y) = repeat(y.Nope(1), 0), tick()\n" + TickReceiver,
            "ok S[S[5, 1], 2]", 2, 1, "loop-step-runtime-receiver-unknown-name-zero-iterations"),
        new("unknown-extension-one-iteration", "Use(y) = repeat(y.Nope(1), 1), tick()\n" + TickReceiver,
            "err UnknownName", 0, 1, "loop-step-runtime-receiver-unknown-name-one-iteration"),
        new("C-A0", "Foo(x) = 99\n5.Foo", "ok 99", 0, 1, "dot-ordinary-name-miss-takes-the-extension"),
        new("C-A1", "Box = {\n  public Algorithm(k) = k + 1\n  0\n}\nBox.Algorithm(5)", "ok 6", 0, 1,
            "dot-algorithm-selects-the-declared-member"),
        new("C-A2", "Cap(meta r) = r\nInc(k) = k + 1\nR = Cap(Inc(0))\nR.Algorithm(5)", "ok 6", 0, 3,
            "dot-algorithm-miss-takes-the-callee-of-a-call-reference"),
        new("C-A3", "Algorithm(x) = 99\n5.Algorithm", "err TypeMismatch", 0, 0, "dot-algorithm-miss-on-a-value-is-not-the-extension"),
        new("C-A4", "Cap(meta r) = r\nInc(k) = k + 1\nn(f) = f(41)\nR = Cap(Inc(0))\nR.Algorithm.n", "ok 42", 0, 4,
            "dot-algorithm-callee-then-extension"),
        new("C-L8", MarkFixture + BoxStep + RuntimeBody("repeat(R.Step(1), 0), tick()") + MarkReceiver, "ok S[1, 2]", 2, 3,
            "loop-step-member-selection-reads-a-runtime-receiver-at-the-setup"),
        new("C-L8-one-iteration", MarkFixture + BoxStep + RuntimeBody("repeat(R.Step(1), 1), tick()") + MarkReceiver, "ok S[10, 2]", 2, 4,
            "loop-step-member-selection-reads-a-runtime-receiver-at-the-setup (probe)"),
        new("C-L9", MarkFixture + BoxStep + RuntimeBody("repeat((R.Step)(1), 0), tick()") + MarkReceiver, "ok S[1, 1]", 1, 1,
            "loop-step-grouped-member-step-reads-its-receiver-at-the-first-iteration"),
        new("C-L10", MarkFixture + BoxStep + RuntimeBody("repeat((R.Algorithm)(1), 0), tick()") + MarkReceiver, "ok S[1, 1]", 1, 1,
            "loop-step-grouped-algorithm-step-reads-its-receiver-at-the-first-iteration"),
        new("C-L11", "Inc(x) = x + 1\n5.Inc().repeat(0)", "ok 5", 0, 0, "loop-step-extension-route-starts-from-the-receiver-zero-iterations"),
        new("C-L12", "Inc(x) = x + 1\n5.Inc().repeat(2)", "ok 7", 0, 2, "loop-step-extension-route-starts-from-the-receiver-two-iterations"),
        new("Review-C0", MarkFixture + BoxStepK + RuntimeBody("repeat(R.Step(1), 0), tick()") + MarkReceiver, "ok S[1, 2]", 2, 3,
            "loop-step-member-access-is-checked-at-the-first-iteration-zero-iterations", Was: "err LocalOnlyProperty (1 tick)"),
        new("Review-C1", MarkFixture + BoxStepK + RuntimeBody("repeat(R.Step(1), 1), tick()") + MarkReceiver, "err LocalOnlyProperty", 1, 3,
            "loop-step-member-access-is-checked-at-the-first-iteration-one-iteration"),
        new("Review-C-counted", MarkFixture + BoxStepK + RuntimeBody("repeat(R.Step(1), tick()), tick()") + MarkReceiver,
            "err LocalOnlyProperty", 2, 3, "loop-step-member-access-is-checked-at-the-first-iteration-counted",
            Was: "err LocalOnlyProperty (1 tick: refused before the count)"),
        .. LoopTable(),
    ];

    public static TheoryData<string> PinIds()
    {
        var data = new TheoryData<string>();
        foreach (var pin in Pins)
            data.Add(pin.Id);
        return data;
    }

    [Fact]
    public void PinIds_AreUnique() => Assert.Equal(Pins.Length, Pins.Select(static pin => pin.Id).Distinct(StringComparer.Ordinal).Count());

    /// <summary>
    /// Every pinned program gives its value or error on every route: the same public outcome (code, span and message) on
    /// <see cref="KatLangEngine.Run"/> and <see cref="KatLangEngine.RunAsync"/>, and the same outcome, diagnostic, <c>tick()</c>
    /// count and step count on the generic, optimized, suspending asynchronous and forced-twin evaluators.
    /// </summary>
    [Theory]
    [MemberData(nameof(PinIds))]
    public async Task Program_GivesItsPinnedOutcome_OnEveryRoute(string id)
    {
        var pin = Pins.Single(p => p.Id == id);
        var run = KatLangEngine.Run(pin.Source);
        Assert.Equal(pin.Expected, PublicOutcome(run));
        Assert.Equal(PublicDetail(run), PublicDetail(await KatLangEngine.RunAsync(pin.Source)));

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(pin.Source).Root);
        var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        var (optimized, optimizedBudget) = Evaluator.RunCountedObserved(program);
        var (suspending, suspendingBudget) = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program));
        var (twin, twinBudget) = await RunTwin(program);
        Assert.True(twinBudget.IsAsynchronousRun);
        foreach (var (route, result, budget) in new[]
        {
            ("generic", generic, genericBudget),
            ("optimized", optimized, optimizedBudget),
            ("async", suspending, suspendingBudget),
            ("twin", twin, twinBudget),
        })
        {
            Assert.True(pin.Expected == Outcome(result), $"{id} {route}: {Outcome(result)}");
            Assert.True(Detail(generic) == Detail(result), $"{id} {route}: {Detail(result)} vs generic {Detail(generic)}");
            Assert.True(pin.Ticks == budget.TickCount, $"{id} {route}: {budget.TickCount} ticks");
            Assert.True(pin.Steps == budget.ConsumedSteps, $"{id} {route}: {budget.ConsumedSteps} steps");
        }
    }

    /// <summary>
    /// The brief's loop table read through a STATIC path to <c>G</c>'s member (dotted, through the reference <c>R = G</c>,
    /// grouped, grouped through <c>R</c>, and through the callable alias <c>A = G.NAME</c>): written where no call of
    /// <c>G</c> can be active, the read can never pass its access check, so both public entry points refuse the program
    /// before it runs (Option B, 2026-12-09), for both names and every count. The evaluator keeps the C2-1 timing on the
    /// elaborated tree a host could build itself: zero iterations give 1, one iteration refuses the member at the first
    /// iteration, and a counted loop runs its count's <c>tick()</c> first, on every evaluator route.
    /// </summary>
    [Theory]
    [MemberData(nameof(StaticRows))]
    public async Task StaticPath_IsRefusedBeforeRunning_AndItsTreeKeepsTheTiming(string name, string spelling, string count)
    {
        var rows = spelling switch
        {
            "dotted" => $"G.{name}(1).repeat({count})",
            "dotted-through-reference" => $"R = G\nR.{name}(1).repeat({count})",
            "grouped" => $"repeat((G.{name})(1), {count})",
            "grouped-through-reference" => $"R = G\nrepeat((R.{name})(1), {count})",
            "callable-alias" => $"A = G.{name}\nA(1).repeat({count})",
            _ => throw new ArgumentOutOfRangeException(nameof(spelling), spelling, null),
        };
        var (line, column) = spelling switch
        {
            "dotted" => (5, 1),
            "dotted-through-reference" => (6, 1),
            "grouped" => (5, 8),
            "grouped-through-reference" => (6, 8),
            _ => (5, 5),
        };
        var source = GMember(name) + rows;
        NeverPassingReadTests.AssertRefusedBeforeRunning(KatLangEngine.Run(source), name, line, column);
        NeverPassingReadTests.AssertRefusedBeforeRunning(await KatLangEngine.RunAsync(source), name, line, column);

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(source).Root);
        var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        var (optimized, optimizedBudget) = Evaluator.RunCountedObserved(program);
        var (twin, twinBudget) = await RunTwin(program);
        Assert.True(twinBudget.IsAsynchronousRun);
        var expected = count == "0" ? "ok 1" : "err LocalOnlyProperty";
        foreach (var (route, result, budget) in new[]
        {
            ("generic", generic, genericBudget),
            ("optimized", optimized, optimizedBudget),
            ("twin", twin, twinBudget),
        })
        {
            Assert.True(expected == Outcome(result), $"{name} {spelling} {count} {route}: {Outcome(result)}");
            Assert.True(Detail(generic) == Detail(result), $"{name} {spelling} {count} {route}: {Detail(result)}");
            Assert.True((count == "tick()" ? 1 : 0) == budget.TickCount, $"{name} {spelling} {count} {route}: {budget.TickCount} ticks");
            Assert.True(0 == budget.ConsumedSteps, $"{name} {spelling} {count} {route}: {budget.ConsumedSteps} steps");
        }
    }

    public static TheoryData<string, string, string> StaticRows()
    {
        var rows = new TheoryData<string, string, string>();
        foreach (var name in new[] { "F", "Algorithm" })
        foreach (var spelling in new[] { "dotted", "dotted-through-reference", "grouped", "grouped-through-reference", "callable-alias" })
        foreach (var count in new[] { "0", "1", "tick()" })
            rows.Add(name, spelling, count);
        return rows;
    }

    /// <summary>
    /// The refusal at the first iteration has one failure context whatever the spelling and the member name: the dotted
    /// step, which selects its member while the loop is set up, and the grouped step, which selects it at the iteration,
    /// report the same code, span and message on both public entry points.
    /// </summary>
    [Theory]
    [InlineData("F")]
    [InlineData("Algorithm")]
    public async Task RefusalAtTheFirstIteration_HasOneFailureContext(string name)
    {
        var dotted = GMember(name) + $"Use(y) = repeat(y.{name}(1), 1)\nUse(G)";
        var grouped = GMember(name) + $"Use(y) = repeat((y.{name})(1), 1)\nUse(G)";
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(dotted));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(
            $"while evaluating call to Use: Property '{name}' on `y` is local-only because it depends on parameter 'x', and a required owner activation is unavailable in this lexical context.",
            error.Message);
        Assert.Equal(PublicDetail(failure), PublicDetail(await KatLangEngine.RunAsync(dotted)));
        Assert.Equal(error.Message, Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(grouped)).Errors).Message);
    }

    [Theory]
    [InlineData("Seven(t) = 7\nUse(y) = {\n  R = { y }\n  A = R.F\n  A(Seven)\n}\nUse(3)", "7")]
    [InlineData("Cap(meta v) = v\nBox(x) = {\n  public Inc(k) = k + 1\n  x\n}\nR = Cap(Box(0)).Algorithm\nA = R.Inc\nA(5)", "6")]
    public async Task MemberInference_DistinguishesCarriersFromCapturedCallees(string source, string expected)
    {
        SourceProvenance.ParseValid(source);
        var result = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("ok", result.Kind);
        Assert.Equal(expected, result.Value);
    }

    // Both operations observe the same held plan after repeat has supplied its step without publishing a route.
    // Lean NeedPlan.calleeCell returns the recorded callee directly. The argument view still needs the route.
    [Theory]
    [InlineData("Cap(v).Algorithm(4)", "ok S[1, 5]", false)]
    [InlineData("Cap(v).Arguments.count", "ok S[1, 1]", true)]
    public async Task AfterLoopSetup_OnlyTheSupplyReadClassifiesTheHeldMember(string read, string expected, bool routed)
    {
        var source = "Cap(meta r) = r\nBox = {\n  public Step(x) = x + 1\n  0\n}\n"
            + $"Use(v) = repeat(v, 0), {read}\nUse(Box.Step(1))";
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var twin in new[] { false, true })
        {
            var selections = new List<Evaluator.InvocationPlan>();
            var observations = new EvaluationObservations
            {
                PlannedMemberSelected = (plan, _, _) =>
                {
                    if (plan.Source is Expr.DotCall { Name: "Step" }) selections.Add(plan);
                },
            };
            var (result, budget) = twin
                ? await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program,
                    zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), observations: observations))
                : Evaluator.RunCountedObserved(program, observations: observations);
            Assert.Equal(twin, budget.IsAsynchronousRun);
            Assert.Equal(expected, Outcome(result));
            Assert.Equal(routed ? 2 : 1, selections.Count);
            var held = selections[0];
            Assert.All(selections, plan => Assert.Same(held, plan));
            Assert.True(held.HasCalleeCell);
            Assert.Equal(routed, held.RouteState is not null);
            Assert.Equal(1, held.SupplyFormations);
        }
    }

    [Theory]
    [InlineData("", "N.G")]
    [InlineData("Cap(v).Arguments.count,", "G")]
    public async Task HeldExtension_ReportsTheWrittenNameUntilItsRouteIsRecorded(string before, string expectedName)
    {
        var source = "Cap(meta r) = r\nG(x, 0) = x\nN = 5\n"
            + $"Use(v) = repeat(v, 0), {before} Cap(v).Algorithm(1, 1)\nUse(N.G(0))";
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        foreach (var run in new[] { Evaluator.RunCountedObserved(program), await RunTwin(program) })
        {
            Assert.True(run.Item1.IsError);
            Assert.Equal(expectedName, Assert.IsType<EvalError.NoMatchingBranch>(run.Item1.Error.UnwrapContext()).AlgorithmName);
        }
    }

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> RunTwin(Expr program)
        => await AsyncEvaluationHarness.Complete(Evaluator.RunCountedObservedAsync(program,
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
            observations: new EvaluationObservations()));

    private static string Outcome(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk
            ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value)
            : "err " + KatLangError.FromEvalError(result.Error).Code;

    private static string Detail(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk
            ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) + " n=" + result.Value.EmittedCount
            : "err " + KatLangError.FromEvalError(result.Error).Code + ": " + KatLangError.FromEvalError(result.Error).Message
                + " @" + result.Error.Span;

    private static string PublicOutcome(RunResult run) => run switch
    {
        RunResult.Success ok => "ok " + SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => "err " + Assert.Single(failure.Errors).Code,
        _ => run.GetType().Name,
    };

    private static string PublicDetail(RunResult run) => run switch
    {
        RunResult.Success ok => "Success " + SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => "EvalFailure " + string.Join(" | ", failure.Errors.Select(static e => $"{e.Code} @{e.Span}: {e.Message}")),
        RunResult.ParseFailure failure => "ParseFailure " + string.Join(" | ", failure.Errors.Select(static e => $"{e.Code} @{e.Span}: {e.Message}")),
        _ => run.GetType().Name,
    };
}
