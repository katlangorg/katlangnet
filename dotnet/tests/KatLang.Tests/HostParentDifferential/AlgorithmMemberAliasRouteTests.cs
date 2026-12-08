using KatLang.Evaluation;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// A HOST-BUILT RUNTIME-ROW ALIAS WHOSE <c>.Algorithm</c> ROUTE SELECTS A DECLARED MEMBER (HP-35, December 2026): the
/// C# side of the host-parent cases HP-35a to HP-35n, which the generated <c>CoreTests/HostParentDifferential.lean</c>
/// compares with Lean on every outcome and cache entry (<see cref="HostParentDifferentialTests"/>), and whose Lean route
/// decision and origin binding <c>CoreTests/AliasForwarding.lean</c> pins (<c>aliasStepIsRuntime</c> and
/// <c>aliasOriginBinding?</c> over the same shapes).
///
/// <para>In the source controls the front end records its structural verdict on an argumentless
/// <c>Box.Algorithm</c> edge (<see cref="Expr.DotCall.ElaboratedMissSelection"/>), and an edge whose receiver statically
/// declares <c>Algorithm</c> is then the ordinary static path, not a runtime row (<see cref="AliasTargetRows.IsRuntimeRow"/>).
/// A host-built tree carries no verdict, so <c>A = Box.Algorithm</c> is a runtime row whose chase asks the run
/// (<c>NavigateRoute</c> → <c>IsAlgorithmIntrinsicEdge</c>): a declared member is a STATIC step (a settled
/// <see cref="Evaluator.AliasRouteDecision"/> with <c>IsRuntime</c> false), and only a structural miss takes the
/// intrinsic (<c>IsRuntime</c> true). These tests pin that each host case is a runtime row and each source control is
/// not, the run-level decisions on the generic evaluator and the forced async twin, and the value or rejection on both
/// routes.</para>
/// </summary>
public class AlgorithmMemberAliasRouteTests
{
    private static HostParentCase CaseOf(string id) => HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);

    /// <summary>The first alias named <paramref name="name"/> in the program's declared bodies, outermost first.</summary>
    private static Algorithm.Alias? AliasNamed(Algorithm algorithm, string name)
    {
        if (algorithm is not Algorithm.User user)
            return null;
        foreach (var property in user.Properties)
        {
            if (property.Name == name && property.Value is Algorithm.Alias alias)
                return alias;
        }

        foreach (var property in user.Properties)
        {
            if (AliasNamed(property.Value, name) is { } nested)
                return nested;
        }

        return null;
    }

    private static Algorithm.Alias AliasA(HostParentCase hostCase)
        => Assert.IsType<Algorithm.Alias>(AliasNamed(Assert.IsType<Expr.AlgorithmExpr>(hostCase.Program).Algorithm, "A"));

    private static string Decisions(EvaluationBudget budget)
        => string.Join(", ", budget.AliasRouteDecisions.Values.Select(d => d.IsRuntime ? "runtime" : "static"));

    public static TheoryData<string, bool> RuntimeRowCases() => new()
    {
        { "HP-35a", true }, { "HP-35b", true }, { "HP-35c", true }, { "HP-35d", true }, { "HP-35e", true },
        { "HP-35f", true }, { "HP-35g", true }, { "HP-35h", true }, { "HP-35i", true }, { "HP-35j", true }, { "HP-35m", true },
        // The source controls: the front end's verdict makes the declared member's edge a static path.
        { "HP-35k", false }, { "HP-35l", false }, { "HP-35n", false },
    };

    [Theory]
    [MemberData(nameof(RuntimeRowCases))]
    public void HostBuiltEdgesAreRuntimeRows_SourceControlsAreStaticPaths(string id, bool runtimeRow)
    {
        var target = Assert.IsType<Expr.DotCall>(AliasA(CaseOf(id)).Target);
        Assert.Equal("Algorithm", target.Name);
        Assert.True(AliasTargetRows.IsRuntimeRowShape(target));
        Assert.Equal(runtimeRow, AliasTargetRows.IsRuntimeRow(target));
        if (runtimeRow)
            Assert.Null(target.ElaboratedMissSelection);
        else
            Assert.Equal(LexicalFallbackSelection.Never, target.ElaboratedMissSelection);
    }

    /// <summary>
    /// Run-level settled decisions and outcomes, identical on the generic evaluator and the forced async twin.
    /// <c>static</c> is the member-first static step <c>NavigateRoute</c> takes when <c>IsAlgorithmIntrinsicEdge</c>
    /// selects the declared member; <c>runtime</c> is the intrinsic over a structural miss (HP-35j). HP-35g and HP-35h
    /// settle no run-level decision: their alias and its local-only member live in <c>F(1)</c>'s activation, whose
    /// non-exported member keeps the decision from being settled. A source control's static path asks no route at all.
    /// </summary>
    public static TheoryData<string, string, string> RouteCases() => new()
    {
        { "HP-35a", "static", "ok raw=6 n=1" },
        { "HP-35b", "static", "ok raw=7 n=1" },
        { "HP-35c", "static", "ok raw=1 n=1" },
        { "HP-35d", "static", "ok raw=S[1, 1, 1] n=3" },
        { "HP-35e", "static", "ok raw=7 n=1" },
        { "HP-35f", "static", "ok raw=6 n=1" },
        { "HP-35g", "", "ok raw=1 n=1" },
        { "HP-35h", "", "err localOnlyProperty" },
        { "HP-35i", "static", "err localOnlyProperty" },
        { "HP-35j", "runtime", "err type" },
        { "HP-35k", "", "ok raw=6 n=1" },
        { "HP-35l", "", "ok raw=S[1, 1, 1] n=3" },
        { "HP-35m", "static", "ok raw=S[1, 2, 1] n=3" },
        { "HP-35n", "", "ok raw=S[1, 2, 1] n=3" },
    };

    [Theory]
    [MemberData(nameof(RouteCases))]
    public async Task RouteDecisionAndOutcome_AgreeOnTheGenericEvaluatorAndTheForcedAsyncTwin(string id, string decisions, string outcome)
    {
        var program = CaseOf(id).Program;
        var (generic, genericBudget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        Assert.False(genericBudget.IsAsynchronousRun);
        Assert.Equal(outcome, AsyncEvaluationHarness.NeutralOf(generic));
        Assert.Equal(decisions, Decisions(genericBudget));

        // The async property cache selects the async evaluator even for a program with no deferred regions.
        var (twin, twinBudget) = await Evaluator.RunCountedObservedAsync(program,
            zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.Equal(outcome, AsyncEvaluationHarness.NeutralOf(twin));
        Assert.Equal(decisions, Decisions(twinBudget));
    }

    /// <summary>
    /// The rejections name the selected MEMBER, never the intrinsic: HP-35h's member is local-only and detached by
    /// the exported <c>P = A</c> (captured ancestor parameter <c>y</c>), HP-35i's is declared only in a clause
    /// family's branch; HP-35j's receiver declares no <c>Algorithm</c>, so the intrinsic's own type check refuses
    /// Box's numeric value.
    /// </summary>
    [Fact]
    public void Rejections_NameTheSelectedMemberOrTheIntrinsicTypeCheck()
    {
        var detached = Evaluator.RunCountedObserved(CaseOf("HP-35h").Program, enableOptimizations: false).Result;
        var captured = Assert.IsType<EvalError.LocalOnlyProperty>(Unwrap(detached.Error));
        Assert.Equal(("Box", "Algorithm", PropertyExposure.LocalOnlyCapturedAncestorParameters),
            (captured.ObjectDesc, captured.PropertyName, captured.Exposure));
        Assert.Equal(["y"], captured.RequiredParameters!);

        var branch = Evaluator.RunCountedObserved(CaseOf("HP-35i").Program, enableOptimizations: false).Result;
        var conditional = Assert.IsType<EvalError.LocalOnlyProperty>(Unwrap(branch.Error));
        Assert.Equal(("Box", "Algorithm", PropertyExposure.LocalOnlyConditionalAlgorithm),
            (conditional.ObjectDesc, conditional.PropertyName, conditional.Exposure));

        var miss = Evaluator.RunCountedObserved(CaseOf("HP-35j").Program, enableOptimizations: false).Result;
        var type = Assert.IsType<EvalError.TypeMismatch>(Unwrap(miss.Error));
        Assert.Equal("`Algorithm` requires a call reference, got numeric value 5", type.Message);
    }

    /// <summary>
    /// CACHE-PUB-1 / OD-E through the selected member: the alias owns no entry, so <c>A()</c> publishes under Box's
    /// <c>Algorithm</c> (the origin binding <c>AliasOriginBinding</c> resolves), and <c>Box.Algorithm</c> and the bare
    /// <c>A</c> reuse it — one tick, one entry, as in the ordinary-source control.
    /// </summary>
    [Theory]
    [InlineData("HP-35c")]
    [InlineData("HP-35d")]
    [InlineData("HP-35l")]
    public void TickingMember_PublishesUnderTheMemberNeverUnderTheAlias(string id)
    {
        var observation = HostParentDifferentialHarness.Observe(CaseOf(id));
        Assert.Equal(1, observation.Published("Algorithm"));
        Assert.Equal(0, observation.Published("A"));
        Assert.Equal(1, observation.PublishedTotal);
        var (_, budget) = Evaluator.RunCountedObserved(CaseOf(id).Program, enableOptimizations: false);
        Assert.Equal(1, budget.TickCount);
    }

    /// <summary>
    /// The same rows bare first (HP-35m, 2026-12-08; HP-35n is its source control): the bare <c>A</c> is the first to
    /// decide the host-built row's route, through the VALUE chase, and publishes under Box's <c>Algorithm</c> (1). The
    /// explicit <c>A()</c> after it is a FRESH call (2, OD-E) that leaves that entry in place, so <c>Box.Algorithm</c>
    /// reads 1: <c>(1, 2, 1)</c> with two ticks and one entry, none under <c>A</c>, on the generic evaluator and the
    /// forced async twin alike. In the call-first order (HP-35d) the call establishes the entry and both reads reuse it.
    /// </summary>
    [Theory]
    [InlineData("HP-35m")]
    [InlineData("HP-35n")]
    public async Task BareReadFirst_PublishesUnderTheMember_AndTheCallAfterItIsFresh(string id)
    {
        var observation = HostParentDifferentialHarness.Observe(CaseOf(id));
        Assert.Equal("ok raw=S[1, 2, 1] n=3", observation.Neutral);
        Assert.Equal(1, observation.Published("Algorithm"));
        Assert.Equal(0, observation.Published("A"));
        Assert.Equal(1, observation.PublishedTotal);

        var (_, budget) = Evaluator.RunCountedObserved(CaseOf(id).Program, enableOptimizations: false);
        Assert.Equal(2, budget.TickCount);
        var (_, twinBudget) = await Evaluator.RunCountedObservedAsync(CaseOf(id).Program,
            zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.Equal(2, twinBudget.TickCount);
    }

    private static EvalError Unwrap(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }
}
