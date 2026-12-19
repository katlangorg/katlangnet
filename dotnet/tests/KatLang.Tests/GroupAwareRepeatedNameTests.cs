namespace KatLang.Tests;

/// <summary>
/// NEED-04 and PAT-09, Option C (owner decision of 2026-12-16; Lean <c>NeedBinder.bindName</c>, C#
/// <c>Evaluator.BindAcceptedNeedPatterns</c>). At EVERY occurrence of a repeated parameter name the
/// binder projects the occurrence's CALLABLE first. The group's FIRST occurrence chooses the one
/// comparison: a callable-bearing one keeps its structural identity and demands no VALUE, and every
/// later occurrence must carry that identity; a value-only one demands its own counted VALUE at its
/// turn, and every later occurrence must be value-only with an equal one. An occurrence of the
/// other kind is refused as soon as its projection shows it, before any VALUE demand of its own —
/// a callable is never compared with a value, whatever the callable would compute. The binding is
/// the first occurrence's own original cell.
/// <para>Every case runs on the six routes of <see cref="SixRouteAgreement"/>, which must agree on
/// the outcome, every error's code, message and position, and the exact host-call log — the
/// evaluation schedule.</para>
/// </summary>
public class GroupAwareRepeatedNameTests
{
    private static async Task<SixRouteAgreement.Observation> RunAsync(string source)
    {
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.NotEqual("parse", observation.Kind);
        return observation;
    }

    private static void AssertValue(SixRouteAgreement.Observation observation, string value, params string[] hostCalls)
    {
        Assert.True(observation.Kind == "ok", observation.ToString());
        Assert.Equal(value, observation.Value);
        Assert.Equal(hostCalls, observation.HostCalls);
    }

    private static void AssertError(SixRouteAgreement.Observation observation, string code, params string[] hostCalls)
    {
        Assert.True(observation.Kind == "err", observation.ToString());
        Assert.StartsWith(code + ":", observation.Errors[0]);
        Assert.Equal(hostCalls, observation.HostCalls);
    }

    /// <summary>The mixture of a callable identity and a value: the type mismatch with its own message.</summary>
    private static void AssertMixture(SixRouteAgreement.Observation observation, params string[] hostCalls)
    {
        AssertError(observation, "TypeMismatch", hostCalls);
        Assert.Contains(MixtureMessage, observation.Errors[0]);
    }

    /// <summary>Two different callable identities: the type mismatch with its own message.</summary>
    private static void AssertIdentityConflict(SixRouteAgreement.Observation observation, params string[] hostCalls)
    {
        AssertError(observation, "TypeMismatch", hostCalls);
        Assert.Contains(IdentityMessage, observation.Errors[0]);
    }

    private const string RepeatedValueMessage = "repeated parameter 'x' requires equal arguments";
    private const string IdentityMessage = "Repeated bind equality requires the same callable identity";
    private const string MixtureMessage = "Repeated bind equality cannot mix a callable identity with a value";

    // ── The decided program ───────────────────────────────────────────────────────────

    /// <summary>The owner's program of 2026-12-16, row for row.</summary>
    private const string DecidedProgram = """
        A = 7
        B = 7
        Alias = A
        Carrier = { A }

        Same(x, x) = true
        Same(x, y) = false
        IsSeven(7) = true
        IsSeven(x) = false
        Equal(x, y) = x == y
        Add(x, y) = x + y

        """;

    [Fact]
    public async Task TheDecidedProgram_GivesItsFourteenRows()
    {
        var calls = string.Join('\n',
            "Same(A, 7)", "Same(7, A)", "Same(A, A())", "Same(A(), 7)", "Same(A, A)", "Same(A, B)",
            "Same(A, Alias)", "Same(A, Carrier)", "Same(7, 7)", "Same(7, 8)", "IsSeven(A)", "Equal(A, B)",
            "Add(1, 1)", "Add(A, A)");
        AssertValue(
            await RunAsync(DecidedProgram + calls),
            "S[false, false, false, true, true, false, true, false, true, false, true, true, 2, 14]");
    }

    [Theory]
    [InlineData("Same(A, 7)", "false")]
    [InlineData("Same(7, A)", "false")]
    [InlineData("Same(A, A())", "false")]
    [InlineData("Same(A(), A)", "false")]
    [InlineData("Same(A(), 7)", "true")]
    [InlineData("Same(7, A())", "true")]
    [InlineData("Same(A(), B())", "true")]
    [InlineData("Same(A, A)", "true")]
    [InlineData("Same(A, B)", "false")]
    [InlineData("Same(A, Alias)", "true")]
    [InlineData("Same(Alias, A)", "true")]
    [InlineData("Same(A, Carrier)", "false")]
    [InlineData("Same(Carrier, A)", "false")]
    [InlineData("Same(Carrier, Carrier)", "true")]
    [InlineData("Same(Carrier, 7)", "false")]
    [InlineData("Same(7, 7)", "true")]
    [InlineData("Same(7, 8)", "false")]
    [InlineData("IsSeven(A)", "true")]
    [InlineData("IsSeven(B)", "true")]
    [InlineData("Equal(A, B)", "true")]
    [InlineData("Equal(A, 7)", "true")]
    [InlineData("Add(1, 1)", "2")]
    [InlineData("Add(A, A)", "14")]
    [InlineData("Add(A, B)", "14")]
    public async Task EachRowOfTheDecidedProgram_StandsAlone(string call, string value)
        => AssertValue(await RunAsync(DecidedProgram + call), value);

    [Fact]
    public async Task AStructuralPatternInspectsTheValue_OfADefinition()
        => AssertValue(await RunAsync("Numbers = [10, 20]\nSum([a, b]) = a + b\nSum(Numbers)"), "30");

    // ── The core outcomes of an ordinary algorithm ────────────────────────────────────

    [Fact]
    public async Task EqualValueOnlyArguments_Bind()
        => AssertValue(await RunAsync("Same(x, x) = 0\nSame(7, 7)"), "0");

    [Fact]
    public async Task UnequalValueOnlyArguments_AreTheRepeatedValueIncompatibility()
    {
        var observation = await RunAsync("Same(x, x) = 0\nSame(7, 8)");
        AssertError(observation, "ArityMismatch");
        Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
    }

    [Theory]
    [InlineData("P(A, 7)")]
    [InlineData("P(7, A)")]
    [InlineData("P(A, A())")]
    [InlineData("P(A(), A)")]
    public async Task ADefinitionBesideAValue_IsAMixture_AlthoughItComputesThatValue(string call)
        => AssertMixture(await RunAsync("A = 7\nP(x, x) = x\n" + call));

    [Fact]
    public async Task TwoPropertiesWithEqualValues_AreDifferentIdentities()
        => AssertIdentityConflict(await RunAsync("A = 7\nB = 7\nP(x, x) = x\nP(A, B)"));

    [Fact]
    public async Task UnequalValues_AreTheArityMismatch()
    {
        var observation = await RunAsync("P(x, x) = x\nP(7, 8)");
        AssertError(observation, "ArityMismatch");
        Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
    }

    [Theory]
    [InlineData("Same(A(), D())")]
    [InlineData("Same(A(), 7)")]
    [InlineData("Same(7, D())")]
    public async Task CallResults_AreValueOnlyContributions(string call)
        => AssertValue(await RunAsync("A = 7\nD = 7\nSame(x, x) = 0\n" + call), "0");

    // ── `Bad = 1 / 0`: what is demanded, and what never runs ─────────────────────────

    [Fact]
    public async Task OneFailingReferenceTwice_MatchesWithoutDemandingItsOutput()
        => AssertValue(await RunAsync("Bad = trace(1) / 0\nSame(x, x) = true\nSame(x, y) = false\nSame(Bad, Bad)"), "true");

    [Theory]
    [InlineData("Same(Bad, 7)")]
    [InlineData("Same(7, Bad)")]
    public async Task AFailingDefinitionBesideAValue_FallsThroughWithoutRunningIt(string call)
        => AssertValue(await RunAsync("Bad = trace(1) / 0\nSame(x, x) = true\nSame(x, y) = false\n" + call), "false");

    [Fact]
    public async Task FailingCallResults_AreDemanded()
        => AssertError(
            await RunAsync("Bad = trace(1) / 0\nSame(x, x) = true\nSame(x, y) = false\nSame(Bad(), Bad())"),
            "DivisionByZero", "trace(1)");

    [Fact]
    public async Task ALiteralPattern_DemandsAFailingDefinition()
        => AssertError(
            await RunAsync("Bad = trace(1) / 0\nIsSeven(7) = true\nIsSeven(x) = false\nIsSeven(Bad)"),
            "DivisionByZero", "trace(1)");

    [Fact]
    public async Task ACallAfterADefinition_IsRefusedBeforeItRuns()
        => AssertValue(
            await RunAsync("A = 7\nBad = trace(1) / 0\nSame(x, x) = true\nSame(x, y) = false\nSame(A, Bad())"),
            "false");

    [Fact]
    public async Task ACallBeforeADefinition_IsDemandedAtItsTurn()
        => AssertError(
            await RunAsync("A = 7\nBad = trace(1) / 0\nSame(x, x) = true\nSame(x, y) = false\nSame(Bad(), A)"),
            "DivisionByZero", "trace(1)");

    [Theory]
    [InlineData("P(Bad, 7)")]
    [InlineData("P(7, Bad)")]
    public async Task InAnOrdinaryAlgorithm_AFailingDefinitionBesideAValue_IsTheMixture(string call)
        => AssertMixture(await RunAsync("Bad = trace(1) / 0\nP(x, x) = 0\n" + call));

    [Fact]
    public async Task AMatchedReference_IsDemandedOnlyByItsLaterValueRead()
        // The repeated reference matches by identity; the body's own VALUE read then demands it.
        => AssertError(await RunAsync("Bad = trace(1) / 0\nUse(f, f) = f + 1\nUse(Bad, Bad)"), "DivisionByZero", "trace(1)");

    [Fact]
    public async Task AMatchedReference_KeepsItsCallable()
        => AssertValue(await RunAsync("Inc(y) = y + 1\nApplySame(f, f) = f(1)\nApplySame(Inc, Inc)"), "2");

    [Theory]
    [InlineData("ApplySame(Inc, 1)")]
    [InlineData("ApplySame(1, Inc)")]
    public async Task ACallableOnlyDefinitionBesideAValue_IsTheMixture_NotItsOwnValueDemand(string call)
        => AssertMixture(await RunAsync("Inc(y) = y + 1\nApplySame(f, f) = f(1)\n" + call));

    // ── Identity: references, carriers, holders and activations ──────────────────────

    [Theory]
    // A transparent reference IS its target's identity (M4★), so the repeated reference matches
    // without demanding the failing output.
    [InlineData("Same(Alias, Bad)")]
    [InlineData("Same(Bad, Alias)")]
    public async Task AReferenceAndItsTarget_AreOneIdentity(string call)
        => AssertValue(await RunAsync("Bad = trace(1) / 0\nAlias = Bad\nSame(x, x) = 0\n" + call), "0");

    [Theory]
    // A braced carrier is a structure of its own (M4★): it never matches its forwarding target.
    [InlineData("Same(C, A)")]
    [InlineData("Same(A, C)")]
    public async Task ACarrierAndItsTarget_AreDifferentIdentities(string call)
        => AssertIdentityConflict(await RunAsync("A = 7\nC = { A }\nSame(x, x) = 0\n" + call));

    [Fact]
    public async Task AWholeHolderMatched_FailsOnlyAtTheBodysLaterValueRead()
    {
        // R1's holder: matching B against B succeeds by identity; the body's own VALUE read of B is the
        // forwarded F's zero-supply arity rejection.
        var observation = await RunAsync("B = {\n    public F(x) = x * x\n    public Q = 99\n    F\n}\nUse(f, f) = f + 1\nUse(B, B)");
        AssertError(observation, "ArityMismatch");
    }

    [Fact]
    public async Task AStructuralMember_IsACallableIdentity()
    {
        // A declared structural member supplies its own identity without a value demand: the member
        // twice matches and never runs, and the member beside a value is a mixture and never runs.
        const string program = "Obj = {\n    public V = trace(7)\n}\nSame(x, x) = 0\n";
        AssertValue(await RunAsync(program + "Same(Obj.V, Obj.V)"), "0");
        AssertMixture(await RunAsync(program + "Same(Obj.V, 7)"));
        AssertMixture(await RunAsync(program + "Same(7, Obj.V)"));
    }

    [Theory]
    // One declaration in two activations is two identities; in one activation, one.
    [InlineData("if(k == 0, Same(g, G), F(k - 1, G))", "err")]
    [InlineData("if(k == 0, Same(G, G), F(k - 1, G))", "ok")]
    public async Task OneDeclarationInDifferentActivations_IsTwoIdentities(string row, string kind)
    {
        var observation = await RunAsync($"Same(x, x) = 0\nF(k, g) = {{\n    G(y) = y + k\n    {row}\n}}\nF(1, 0)");
        Assert.True(observation.Kind == kind, observation.ToString());
        if (kind == "err")
        {
            Assert.StartsWith("TypeMismatch:", observation.Errors[0]);
            Assert.Contains(IdentityMessage, observation.Errors[0]);
        }
        else
        {
            Assert.Equal("0", observation.Value);
        }
    }

    [Fact]
    public async Task EvenWithoutCaptures_TheDeclaringActivationIsPartOfCallableIdentity()
    {
        const string prefix = "P(x, x) = 0\nF(k, h) = {\n    G(y) = y + 1\n    ";
        const string suffix = "\n}\nF(1, 0)";
        AssertIdentityConflict(await RunAsync(prefix + "if(k == 0, P(h, G), F(k - 1, G))" + suffix));
        AssertValue(await RunAsync(prefix + "if(k == 0, P(G, G), F(k - 1, G))" + suffix), "0");
    }

    [Fact]
    public async Task DifferentIdentities_AreRejectedWithoutAnyValueDemand()
        => AssertIdentityConflict(
            await RunAsync("Bad = trace(1) / 0\nMissing = [trace(2)][5]\nSame(x, x) = 0\nSame(Bad, Missing)"));

    [Theory]
    // Forwarding transports the supplied cell, so a forwarded definition keeps its identity ...
    [InlineData("Fwd(A, A)", "ok")]
    [InlineData("Fwd(A, Alias)", "ok")]
    [InlineData("Fwd(A, B)", "identity")]
    // ... and a forwarded value stays a value.
    [InlineData("Fwd(7, 7)", "ok")]
    [InlineData("Fwd(A(), 7)", "ok")]
    [InlineData("Fwd(A, 7)", "mixture")]
    [InlineData("Fwd(7, A)", "mixture")]
    public async Task ForwardedParameters_KeepWhatTheyWereGiven(string call, string outcome)
    {
        var observation = await RunAsync("A = 7\nB = 7\nAlias = A\nP(x, x) = x\nFwd(p, q) = P(p, q)\n" + call);
        switch (outcome)
        {
            case "ok": AssertValue(observation, "7"); break;
            case "identity": AssertIdentityConflict(observation); break;
            default: AssertMixture(observation); break;
        }
    }

    // ── Same identity, different completed VALUEs (Q-37 re-entrant reads) ─────────────

    // Inside A's owning evaluation every read of A is RE-ENTRANT (Q-37): it evaluates afresh, so the
    // two cells p and q carry the SAME callable identity A but the completed values 3 and 5. The
    // value `p + 0` beside them is a mixture wherever it stands: no order compares a callable's
    // value with it. (Until Option C the value-only 3 was compared with both cells' own values.)
    [Theory]
    [InlineData("Agree(p, q, p + 0)")]
    [InlineData("Agree(q, p, p + 0)")]
    [InlineData("Agree(p, p + 0, q)")]
    [InlineData("Agree(q, p + 0, p)")]
    [InlineData("Agree(p + 0, p, q)")]
    [InlineData("Agree(p + 0, q, p)")]
    public async Task SameIdentityWithDifferentValues_BesideAValue_IsAMixtureInEveryOrder(string agree)
    {
        var source = $"""
            Agree(x, x, x) = 0
            Probe(p, q) = p + 0, q + 0, {agree}
            A = if(tock() == 1, Probe(A, A), tock())
            A
            """;
        AssertMixture(await RunAsync(source), "tock#1", "tock#2", "tock#3", "tock#4", "tock#5");
    }

    [Fact]
    public async Task SameIdentityWithDifferentValues_MatchesByIdentityAlone_AndKeepsTheFirstCell()
    {
        // The group matches by identity: the binding is the FIRST original cell, whose own completed
        // VALUE (3, then 5 in the swapped order) the body reads.
        var source = """
            Pick(x, x) = x
            Probe(p, q) = p + 0, q + 0, Pick(p, q), Pick(q, p)
            A = if(tock() == 1, Probe(A, A), tock())
            A
            """;
        AssertValue(await RunAsync(source), "S[3, 5, 3, 5]", "tock#1", "tock#2", "tock#3", "tock#4", "tock#5");
    }

    [Fact]
    public async Task OneHostOperationReadTwice_IsOneIdentity_AndOneCachedValue()
    {
        // A bare `tock` is a zero-argument read of the host operation's prelude property, cached per
        // run (the ordinary `A` vs `A()` rule), so both cells hold the same identity and complete
        // with 1. The equal plain value 1 beside them is a mixture all the same. (Until Option C the
        // value 1 agreed with each cell's own value.)
        const string program = "Pick(x, x) = x\nAgree(x, x, x) = 0\n";
        AssertValue(
            await RunAsync(program + "Probe(p, q) = p + 0, q + 0, Pick(p, q)\nProbe(tock, tock)"),
            "S[1, 1, 1]", "tock#1");
        AssertMixture(
            await RunAsync(program + "Probe(p, q) = p + 0, q + 0, Agree(p, q, 1)\nProbe(tock, tock)"),
            "tock#1");
    }

    // ── Loop steps: only the first round can hold a callable ──────────────────────────

    private const string LoopSteps = """
        A = trace(10) - 9
        B = trace(20) - 19
        Dup(x, x) = x + 1, x + 1
        Far(x, x) = x + 1, x + 2
        Until(x, x) = x + 1, x + 1, x < 3
        Pick(x, x) = 0, 1
        Pick(x, y) = 5, 6

        """;

    [Theory]
    // The first round binds the captured call's own argument cells, so a definition keeps its
    // identity there: beside a value it is a mixture, and neither argument runs.
    [InlineData("Dup(A, 1).repeat(1)", "mixture")]
    [InlineData("Dup(1, A).repeat(1)", "mixture")]
    [InlineData("repeat(Dup(A, 1), 2)", "mixture")]
    [InlineData("Until(A, 1).while", "mixture")]
    [InlineData("while(Until(1, A))", "mixture")]
    [InlineData("Dup(A, B).repeat(1)", "identity")]
    [InlineData("Until(A, B).while", "identity")]
    // One definition twice binds by identity in the first round, and the next rounds compare the
    // values the rows produced.
    [InlineData("Dup(A, A).repeat(2)", "S[3, 3]", "trace(10)")]
    [InlineData("Until(A, A).while", "S[3, 3]", "trace(10)")]
    [InlineData("Far(A, A).repeat(2)", "unequal", "trace(10)")]
    // Call results are values from the first round on.
    [InlineData("Dup(A(), 1).repeat(2)", "S[3, 3]", "trace(10)")]
    [InlineData("Dup(A(), B()).repeat(1)", "S[2, 2]", "trace(10)", "trace(20)")]
    // A family step rejects only that clause, and zero rounds bind nothing.
    [InlineData("Pick(A, 1).repeat(1)", "S[5, 6]")]
    [InlineData("Pick(A, A).repeat(1)", "S[0, 1]")]
    [InlineData("Dup(A, 1).repeat(0)", "S[1, 1]", "trace(10)")]
    public async Task ALoopStep_BindsARepeatedNameAsTheDirectCallDoes(string loop, string outcome, params string[] hostCalls)
    {
        var observation = await RunAsync(LoopSteps + loop);
        switch (outcome)
        {
            case "mixture": AssertMixture(observation, hostCalls); break;
            case "identity": AssertIdentityConflict(observation, hostCalls); break;
            case "unequal":
                AssertError(observation, "ArityMismatch", hostCalls);
                Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
                break;
            default: AssertValue(observation, outcome, hostCalls); break;
        }
    }

    // ── The demand schedule: the first occurrence decides, with no look-ahead ─────────

    [Fact]
    public async Task AValueAfterADefinition_IsRefusedBeforeItIsDemanded()
        => AssertMixture(await RunAsync("A = trace(10) - 3\nSame(x, x) = 0\nSame(A, trace(7))"));

    [Fact]
    public async Task AValueBeforeADefinition_IsDemandedAtItsTurn_AndTheDefinitionNeverRuns()
        => AssertMixture(await RunAsync("A = trace(10) - 3\nSame(x, x) = 0\nSame(trace(7), A)"), "trace(7)");

    [Theory]
    // Three occurrences in every arrangement of two references and one value: the mixture is
    // reported where the other kind is first reached, and only the values before it were demanded.
    [InlineData("Same3(A, A, trace(7))")]
    [InlineData("Same3(A, trace(7), A)")]
    public async Task ACallableGroup_RefusesALaterValueUndemanded(string call)
        => AssertMixture(await RunAsync("A = trace(10) - 3\nSame3(x, x, x) = 0\n" + call));

    [Fact]
    public async Task AValueGroup_RefusesALaterDefinition_AfterItsOwnDemand()
        => AssertMixture(await RunAsync("A = trace(10) - 3\nSame3(x, x, x) = 0\nSame3(trace(7), A, A)"), "trace(7)");

    [Fact]
    public async Task AValueGroup_ComparesItsValuesBeforeALaterDefinitionIsReached()
        => AssertMixture(
            await RunAsync("A = trace(10) - 3\nSame3(x, x, x) = 0\nSame3(trace(7), trace(7), A)"),
            "trace(7)", "trace(7)");

    [Fact]
    public async Task UnequalValues_AreReportedBeforeALaterDefinitionIsReached()
    {
        var observation = await RunAsync("A = trace(10) - 3\nSame3(x, x, x) = 0\nSame3(trace(7), trace(8), A)");
        AssertError(observation, "ArityMismatch", "trace(7)", "trace(8)");
        Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
    }

    [Fact]
    public async Task AnIdentityConflict_IsReportedBeforeALaterValueIsReached()
        => AssertIdentityConflict(await RunAsync("A = trace(10) - 3\nD = 7\nSame3(x, x, x) = 0\nSame3(A, D, trace(7))"));

    [Fact]
    public async Task AMixture_IsReportedBeforeALaterIdentityConflictIsReached()
        => AssertMixture(await RunAsync("A = trace(10) - 3\nD = 7\nSame3(x, x, x) = 0\nSame3(A, trace(7), D)"));

    [Theory]
    // Each repeated name keeps its own group: `x` by identity, `y` by value, and the reverse.
    [InlineData("Two(A, trace(1), A, trace(1))", "trace(1)", "trace(1)")]
    [InlineData("Two(trace(7), B, trace(7), B)", "trace(7)", "trace(7)")]
    public async Task InterleavedRepeatedNames_KeepTheirOwnGroups(string call, params string[] hostCalls)
        => AssertValue(
            await RunAsync("A = trace(10) - 3\nB = trace(20) - 12\nTwo(x, y, x, y) = 0\n" + call),
            "0", hostCalls);

    [Fact]
    public async Task InterleavedRepeatedNames_ReportTheFirstIncompatibleOccurrence()
        // `x` mixes at the third position, before `y`'s second occurrence is looked at.
        => AssertMixture(
            await RunAsync("A = trace(10) - 3\nB = trace(20) - 12\nTwo(x, y, x, y) = 0\nTwo(A, B, trace(7), trace(8))"));

    [Fact]
    public async Task InAHeadLikeXYX_OnlyTheOuterPositionsMustAgree()
        => AssertValue(await RunAsync("A = 7\nG(x, y, x) = y\nG(A, A, A), G(7, A, 7), G(A, 9, A)"), "S[7, 7, 9]");

    [Fact]
    public async Task AnInterveningLiteral_IsInspectedBetweenTheOccurrences()
        => AssertValue(
            await RunAsync("A = trace(10) - 3\nLit(x, 0, x) = 1\nLit(A, trace(0), A), Lit(trace(7), trace(0), trace(7))"),
            "S[1, 1]", "trace(0)", "trace(7)", "trace(0)", "trace(7)");

    [Fact]
    public async Task AMixtureAfterAnInterveningLiteral_IsTheClausesNonMatch()
    {
        // The literal makes `Lit` a clause family: the mixture is its one clause's non-match, and the
        // value after the definition is never demanded.
        var observation = await RunAsync("A = trace(10) - 3\nLit(x, 0, x) = 1\nLit(A, trace(0), trace(7))");
        AssertError(observation, "NoMatchingBranch", "trace(0)");
    }

    [Fact]
    public async Task ANonMatchingLiteral_EndsTheAttemptBeforeTheLaterOccurrenceIsProjected()
    {
        var observation = await RunAsync("A = trace(10) - 3\nLit(x, 0, x) = 1\nLit(A, trace(1), trace(7))");
        AssertError(observation, "NoMatchingBranch", "trace(1)");
    }

    [Fact]
    public async Task TheFirstValueDisagreement_StopsTheBinding()
        => AssertError(
            await RunAsync("Same3(x, x, x) = 0\nSame3(trace(1), trace(2), trace(3))"),
            "ArityMismatch", "trace(1)", "trace(2)");

    // ── Nested patterns, collectors, families and representatives ────────────────────

    [Theory]
    // A structural pattern opens VALUES, so its nested occurrence is value-only.
    [InlineData("Cross(A(), (7, 9))")]
    [InlineData("Cross((7, 9)[0], (7, 9))")]
    [InlineData("Cross(7, (7, 9))")]
    public async Task AValueAndAnOpenedChild_FormAValueGroup(string call)
        => AssertValue(await RunAsync("A = 7\nCross(x, (x, y)) = y\n" + call), "9");

    [Theory]
    [InlineData("Cross(A, (7, 9))")]
    [InlineData("Cross(A, (8, 9))")]
    public async Task ADefinitionAndAnOpenedChild_AreAMixture(string call)
        => AssertMixture(await RunAsync("A = 7\nCross(x, (x, y)) = y\n" + call));

    [Fact]
    public async Task AValueAndAnUnequalOpenedChild_Disagree()
        => AssertError(await RunAsync("A = 7\nCross(x, (x, y)) = y\nCross(A(), (8, 9))"), "ArityMismatch");

    [Theory]
    // Nested value-only fields at different depths, in lists and sequences.
    [InlineData("Deep((1, (1, 2)), [1, 3])", "5")]
    [InlineData("Deep((1, (1, 2)), [4, 3])", null)]
    [InlineData("Deep((1, (4, 2)), [1, 3])", null)]
    public async Task NestedValueOnlyFields_AgreeAcrossDepths(string call, string? value)
    {
        var observation = await RunAsync("Deep((x, (x, a)), [x, b]) = a + b\n" + call);
        if (value is null) AssertError(observation, "ArityMismatch");
        else AssertValue(observation, value);
    }

    [Theory]
    // Fixed repeats around a collector use the same group; the collector's slice is never inspected.
    [InlineData("Around(A, Bad, Bad, A)", "ok")]
    [InlineData("Around(7, Bad, 7)", "ok")]
    [InlineData("Around(A, A)", "ok")]
    [InlineData("Around(A, Bad, 7)", "mixture")]
    [InlineData("Around(7, Bad, A)", "mixture")]
    [InlineData("Around(A, Bad, B)", "identity")]
    [InlineData("Around(7, Bad, 8)", "arity")]
    public async Task FixedRepeatsAroundACollector_UseTheSameGroup(string call, string outcome)
    {
        var observation = await RunAsync("A = 7\nB = 7\nBad = trace(1) / 0\nAround(x, *rest, x) = x\n" + call);
        switch (outcome)
        {
            case "ok": AssertValue(observation, "7"); break;
            case "mixture": AssertMixture(observation); break;
            case "identity": AssertIdentityConflict(observation); break;
            default:
                AssertError(observation, "ArityMismatch");
                Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
                break;
        }
    }

    [Theory]
    [InlineData("F(Bad, Bad)", "1")]
    [InlineData("F(A, D)", "2")]
    [InlineData("F(A, 7)", "2")]
    [InlineData("F(7, A)", "2")]
    [InlineData("F(Bad, 7)", "2")]
    [InlineData("F(7, Bad)", "2")]
    [InlineData("F(A, Bad())", "2")]
    [InlineData("F(A(), 7)", "1")]
    [InlineData("F(A(), D())", "1")]
    public async Task AFamilyAttempt_MatchesOrFallsThrough_WithoutRunningADefinition(string call, string value)
        => AssertValue(await RunAsync("Bad = trace(1) / 0\nA = 7\nD = 7\nF(x, x) = 1\nF(x, y) = 2\n" + call), value);

    [Theory]
    // An executed VALUE demand's failure is the dispatch's failure, never a non-match that would let
    // the second clause run.
    [InlineData("F(Bad(), 7)")]
    [InlineData("F(7, Bad())")]
    [InlineData("F(Bad(), A)")]
    public async Task AFamilyAttempt_PropagatesAnExecutedValueFailure(string call)
        => AssertError(
            await RunAsync("Bad = trace(1) / 0\nA = 7\nF(x, x) = 1\nF(x, y) = 2\n" + call),
            "DivisionByZero", "trace(1)");

    [Fact]
    public async Task AFamilyWithoutAFallback_IsNoMatchingBranch_ForEveryIncompatibility()
    {
        const string program = "A = 7\nD = 7\nOnly(x, x, 0) = 1\n";
        AssertError(await RunAsync(program + "Only(A, 7, 0)"), "NoMatchingBranch");
        AssertError(await RunAsync(program + "Only(A, D, 0)"), "NoMatchingBranch");
        AssertError(await RunAsync(program + "Only(7, 8, 0)"), "NoMatchingBranch");
        AssertValue(await RunAsync(program + "Only(A, A, 0)"), "1");
    }

    [Fact]
    public async Task TheRepresentative_IsTheFirstOccurrence_AmongEqualPlainValues()
        // 1.50 == 1.5, and the first written occurrence keeps its own Decimal128 representation.
        => AssertValue(await RunAsync("P(x, x) = x.string\nP(1.50, 1.5), P(1.5, 1.50)"), "S['1.50', '1.5']");

    [Fact]
    public async Task TheRepresentative_OfACallableGroup_IsItsFirstCell()
        => AssertValue(
            await RunAsync("A = 1.50\nAlias = A\nP(x, x) = x.string, x().string\nP(A, Alias), P(Alias, A)"),
            "S[S['1.50', '1.50'], S['1.50', '1.50']]");

    [Theory]
    [InlineData("P(1.5, A)")]
    [InlineData("P(A, 1.5)")]
    public async Task AnEqualNumberBesideADefinition_IsAMixture_OnTheDecimalTierToo(string call)
        => AssertMixture(await RunAsync("A = 1.50\nP(x, x) = x.string\n" + call));

    [Theory]
    // Lists and sequences stay distinct values, and a value group compares whole values.
    [InlineData("Same([1, 2], [1, 2])", "ok")]
    [InlineData("Same((1, 2), (1, 2))", "ok")]
    [InlineData("Same([1, 2], (1, 2))", "arity")]
    [InlineData("Same([1], 1)", "arity")]
    [InlineData("Same([1, [2, 3]], [1, [2, 3]])", "ok")]
    [InlineData("Same([1, [2, 3]], [1, [2, 4]])", "arity")]
    public async Task ListsAndSequences_AreComparedAsWholeValues(string call, string outcome)
    {
        var observation = await RunAsync("Same(x, x) = 0\n" + call);
        if (outcome == "ok")
        {
            AssertValue(observation, "0");
        }
        else
        {
            AssertError(observation, "ArityMismatch");
            Assert.Contains(RepeatedValueMessage, observation.Errors[0]);
        }
    }

    [Theory]
    [InlineData("W = 1, 2\nSame(x, x) = 0\nSame(W(), (1, 2))")]
    [InlineData("E = ()\nSame(x, x) = 0\nSame(E(), ())")]
    public async Task CountsAreNormalizedAtValueBoundaries_SoEqualValuesAgree(string source)
        // The comparison is of COUNTED values (value AND emitted count), but every source-level
        // contribution reaches the binder through a value boundary (`Result.valueCount`), so a
        // two-row property's call result and a capture of the same items agree. Unequal counts with
        // equal values exist only for hand-built cells: the Lean binder guards pin that case on the
        // production binder (`BinderGuards.differentCounts`, `RepeatedNameGuards`).
        => AssertValue(await RunAsync(source), "0");

    [Theory]
    // A definition or an inline block beside the value it computes is still a mixture.
    [InlineData("W = 1, 2\nSame(x, x) = 0\nSame(W, (1, 2))")]
    [InlineData("Same(x, x) = 0\nSame({ 1, 2 }, (1, 2))")]
    [InlineData("E = ()\nSame(x, x) = 0\nSame(E, ())")]
    public async Task ADefinitionOrABlock_BesideItsOwnValue_IsAMixture(string source)
        => AssertMixture(await RunAsync(source));

    // ── What the decision keeps: restrictions and clause heads ───────────────────

    [Theory]
    // A collector cannot share its name with a fixed parameter, and a `meta` binder cannot repeat
    // (VAR-02, CR-1): neither is a repeated-name group.
    [InlineData("P(x, *x) = x\nP(1, 1)", DiagnosticCode.InvalidCollectingBinding)]
    [InlineData("P(*x, x) = x\nP(1, 1)", DiagnosticCode.InvalidCollectingBinding)]
    [InlineData("P(x, *r, x, *r) = x\nP(1, 1)", DiagnosticCode.InvalidCollectingBinding)]
    [InlineData("F(meta x, x) = 1\nF(1, 1)", DiagnosticCode.InvalidMetaParameter)]
    public void ARepeatedCollectingOrMetaName_StaysInvalid(string source, DiagnosticCode code)
    {
        var parsed = Parser.Parse(source);

        Assert.True(parsed.HasErrors);
        Assert.Contains(parsed.Diagnostics, diagnostic => diagnostic.Code == code);
        Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
    }

    [Fact]
    public void ConsistentlyRenamedRepeatedHeads_AreDuplicates()
    {
        // PAT-02: a consistent renaming keeps which positions repeat, so `F(x, x)` and `F(y, y)`
        // are one head written twice.
        var parsed = Parser.Parse("F(x, x) = 1\nF(y, y) = 2\nF(1, 1)");

        Assert.Contains(parsed.Diagnostics, static diagnostic => diagnostic.Code == DiagnosticCode.DuplicateBranchPattern);
    }

    [Fact]
    public async Task ARepeatedHeadAndAnIndependentHead_AreDifferentClauses()
    {
        // `F(x, x)` relates its two positions and `F(x, y)` does not, so they are distinct heads
        // and the second stays reachable: a repeated name is no catch-all (PAT-02).
        const string source = "F(x, x) = 1\nF(x, y) = 2\nF(1, 1), F(1, 2)";

        Assert.Empty(Parser.Parse(source).Diagnostics);
        AssertValue(await RunAsync(source), "S[1, 2]");
    }

    [Fact]
    public void ARepeatedHeadAfterACatchAll_IsUnreachable()
    {
        // The catch-all rule is unchanged: independent names accept every pair, equal or not, so a
        // later clause can never be selected.
        var parsed = Parser.Parse("F(a, b) = 1\nF(x, x) = 2\nF(1, 1)");

        var warning = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UnreachableClauseAfterCatchAll, warning.Code);
        Assert.False(parsed.HasErrors);
    }

    // ── A tree built by a host, apart from the source cases above ───────────────

    /// <summary>
    /// The head <c>Same(x, x)</c> over the properties <c>A = 7</c> and <c>B = 7</c>, built by hand with
    /// no source text and run by the evaluator alone. The rule reads the supplied cells, so it is the
    /// same for a tree no parser produced.
    /// </summary>
    [Theory]
    [InlineData("A", "A", "ok")]
    [InlineData("7", "7", "ok")]
    [InlineData("A", "B", "identity")]
    [InlineData("A", "7", "mixture")]
    [InlineData("7", "A", "mixture")]
    [InlineData("7", "8", "unequal")]
    public void AHostBuiltTree_FollowsTheSameRule(string first, string second, string outcome)
    {
        static Algorithm.User Constant(int value)
            => new(Parent: null, ParameterPatterns: [], Opens: [], Properties: [], Output: [new Expr.Num(value)]);
        static Expr Argument(string text)
            => int.TryParse(text, out var number) ? new Expr.Num(number) : new Expr.Resolve(text);

        var same = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [new CaptureParameterPattern("x"), new CaptureParameterPattern("x")],
            Opens: [],
            Properties: [],
            Output: [new Expr.Num(0)]);
        var root = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [],
            Opens: [],
            Properties: [new Property("A", Constant(7)), new Property("B", Constant(7)), new Property("Same", same)],
            Output: [new Expr.Call(new Expr.Resolve("Same"), [Argument(first), Argument(second)])]);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));

        if (outcome == "ok")
        {
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.True(Result.ValueComparer.Equals(result.Value, new Result.Atom(0)));
            return;
        }

        var error = result.Error;
        while (error is EvalError.WithContext context)
            error = context.Inner;
        switch (outcome)
        {
            case "identity":
                Assert.Equal(IdentityMessage, Assert.IsType<EvalError.TypeMismatch>(error).Message);
                break;
            case "mixture":
                Assert.Equal(MixtureMessage, Assert.IsType<EvalError.TypeMismatch>(error).Message);
                break;
            default:
                Assert.IsType<EvalError.BadArity>(error);
                break;
        }
    }
}
