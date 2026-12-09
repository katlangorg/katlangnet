using static KatLang.Tests.AliasDeclarationConflictAdmissionTests;

namespace KatLang.Tests;

/// <summary>
/// THE OPEN WALK'S ADMITTED VIEWS, REPLAYED (owner decision of 2026-12-09 on list storage, option A). FWD-03 compares an
/// alias's own <c>open</c> and declaration lists by their WRITTEN CONTENTS (<see cref="AliasDeclarationTargets.FieldDifference"/>):
/// a host may rebuild an equivalent ordered list while copying an alias, and allocating a list is no alias declaration
/// conflict. Rebuilding a nonempty list creates another view. If the views reach providers in distinct declaring scopes,
/// opening both is ambiguous even when their values agree (HP-38c/d). Views that reach the same provider count once (HP-38h).
/// <para>The replay runs the host-parent corpus trees HP-38a…m themselves, the trees <see cref="LeanAstEncoder"/> writes
/// into <c>CoreTests/HostParentDifferential.lean</c>, on the prebuilt-AST routes
/// (<see cref="AliasDeclarationConflictAdmissionTests.Route"/>), and names the rule that decides each: the alias field rule
/// admits the rebuilt lists of HP-38c/d; the algorithm body rule (owner decision of 2026-12-08 on declaration structure,
/// option 4) admits the view changes of HP-38a/b/e and refuses HP-38k's added output row; HP-38m's member constructed anew
/// is an alias field conflict, not a body conflict; HP-38l's fresh declarations are admitted with distinct bodies. The
/// owner view rule is Lean-only, and no encoded C# graph breaks it. Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c>
/// § 5, whose fixtures <see cref="LeanFixtures_AreTheEncodersOutputOfHp38"/> checks.</para>
/// </summary>
public sealed class AdmittedAliasViewReplayTests
{
    private const string OutputRowsMessage =
        "algorithms that share one declaration identity differ in their output rows; one algorithm declaration must denote one "
        + "written body: give the changed copy a fresh declaration identity (construct a new algorithm instead of copying one "
        + "and changing its output rows)";

    private const string OwnDeclarationsMessage =
        "callable aliases with target H.N share one declaration identity in one declaring scope but differ in their own "
        + "declarations; give the changed copy a fresh declaration identity (construct a new alias instead of copying one and "
        + "changing its declarations)";

    private static HostParentCase Case(string id) => HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);

    private static Algorithm.User Root(string id) => (Algorithm.User)((Expr.AlgorithmExpr)Case(id).Program).Algorithm;

    private static Algorithm Declared(string id, string name) => Root(id).Properties.Single(p => p.Name == name).Value;

    private static Algorithm.Alias View(string id, string name) => (Algorithm.Alias)Declared(id, name);

    /// <summary>The block <c>U</c> of a view <c>A = { U }.N</c>.</summary>
    private static Algorithm.User TargetBlock(Algorithm.Alias view)
        => (Algorithm.User)((Expr.AlgorithmExpr)((Expr.DotCall)view.Target).Target).Algorithm;

    /// <summary>The own member <c>H</c> of a view <c>A = H.N</c>.</summary>
    private static Algorithm.User OwnHolder(Algorithm.Alias view) => (Algorithm.User)view.Properties.Single(p => p.Name == "H").Value;

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext withContext)
            error = withContext.Inner;
        return error;
    }

    /// <summary>
    /// Every HP-38 case: its first diagnostic or value (the outcome of <see cref="AliasDeclarationConflictAdmissionTests.Run"/>).
    /// </summary>
    private static readonly Dictionary<string, string> FirstOutcome = new()
    {
        ["HP-38a"] = "err ambiguousOpen",
        ["HP-38b"] = "err ambiguousOpen",
        ["HP-38c"] = "err ambiguousOpen",
        ["HP-38d"] = "err ambiguousOpen",
        ["HP-38e"] = "ok S[1, 2]",
        ["HP-38f"] = "ok 1",
        ["HP-38g"] = "ok 7",
        ["HP-38h"] = "ok 7",
        ["HP-38i"] = "ok S[1, 1]",
        ["HP-38j"] = "ok S[1, 1]",
        ["HP-38k"] = "illegal " + OutputRowsMessage,
        ["HP-38l"] = "ok S[1, 2]",
        ["HP-38m"] = "illegal " + OwnDeclarationsMessage,
    };

    public static TheoryData<string> CaseIds => new(FirstOutcome.Keys);

    [Fact]
    public void TheReplayCoversEveryHp38Case()
        => Assert.Equal(
            HostParentDifferentialCorpus.AllCases().Where(c => c.Id.StartsWith("HP-38", StringComparison.Ordinal)).Select(c => c.Id),
            FirstOutcome.Keys);

    [Theory]
    [MemberData(nameof(CaseIds))]
    public async Task CorpusTree_HasItsExpectedOutcomeOnApplicableRoutes(string id)
    {
        var program = Case(id).Program;
        var expected = FirstOutcome[id];
        var refused = expected.StartsWith("illegal ", StringComparison.Ordinal);
        foreach (var route in AllRoutes)
        {
            // Route.TopLevel also demands the root's property A, here an alias of a namespace without output rows, which
            // an admitted program reports as missingOutput: it replays only the refusals, decided before any demand.
            if (route is Route.TopLevel && !refused)
                continue;
            var (outcome, steps) = await Run(route, program);
            Assert.True(Expected(route, expected) == outcome, $"{id} on {route}: {outcome}");
            // A refusal is decided before evaluation: nothing was charged, evaluated or published.
            if (refused && steps is { } charged)
                Assert.True(charged == 0, $"{id} on {route} charged {charged} steps");
        }
    }

    [Theory]
    [InlineData("HP-38a")]
    [InlineData("HP-38b")]
    [InlineData("HP-38c")]
    [InlineData("HP-38d")]
    public async Task OpeningBothAdmittedViews_IsAmbiguousForX_FromTheTwoProviders(string id)
    {
        var program = Case(id).Program;
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
        foreach (var result in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
        {
            Assert.True(result.IsError, result.IsError ? null : result.Value.ToString());
            var error = Assert.IsType<EvalError.AmbiguousOpen>(Innermost(result.Error));
            Assert.Equal("X", error.Name);
            Assert.Equal(["A", "B"], error.Providers);
        }
    }

    [Fact]
    public void RebuiltLists_AreAdmittedThroughTheFieldRule_ByTheirWrittenContents()
    {
        // HP-38c: another own-declaration list object, holding another Property record of the same U.
        var (a, b) = (View("HP-38c", "A"), View("HP-38c", "B"));
        Assert.Same(a.Declaration, b.Declaration);
        Assert.Same(a.Target, b.Target);
        Assert.NotSame(a.Properties, b.Properties);
        Assert.NotSame(a.Properties[0], b.Properties[0]);
        Assert.Same(a.Properties[0].Value, b.Properties[0].Value);
        Assert.Null(AliasDeclarationTargets.FieldDifference(a, b));

        // HP-38d: another opens list object, holding another Resolve("Lib"); the own-declaration list is one object.
        var (c, d) = (View("HP-38d", "A"), View("HP-38d", "B"));
        Assert.Same(c.Declaration, d.Declaration);
        Assert.NotSame(c.Opens, d.Opens);
        Assert.NotSame(c.Opens[0], d.Opens[0]);
        Assert.Same(c.Properties, d.Properties);
        Assert.Null(AliasDeclarationTargets.FieldDifference(c, d));

        // Distinct list objects take the scan past the admission walk's reference test (AliasDeclarationGate), and the
        // scan admits them; so does every other rule before the walk.
        foreach (var id in new[] { "HP-38c", "HP-38d", "HP-38h" })
        {
            Assert.Null(AliasDeclarationTargets.FindFirstConflict(Case(id).Program, null));
            Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Case(id).Program));
        }

        // HP-38h: the opens list rebuilt alike with no own declarations is another view too, but its reached member is
        // declared in the root's Lib through either view: one provider (7).
        var (g, h) = (View("HP-38h", "A"), View("HP-38h", "B"));
        Assert.NotSame(g.Opens, h.Opens);
        Assert.Empty(g.Properties);
        Assert.Null(AliasDeclarationTargets.FieldDifference(g, h));
    }

    /// <summary>
    /// The admission walk's reference tests (<see cref="AliasDeclarationGate"/>, <see cref="AlgorithmBodyGate"/>) prove
    /// agreement only from the same objects, and otherwise send the run to the exact comparisons: list storage decides
    /// how much work admission does, never its verdict.
    /// </summary>
    [Fact]
    public void TheAdmissionWalksReferenceTests_SendRebuiltListsToTheExactComparisons()
    {
        static AstStructuralPreflight.AdmittedProgramFacts Facts(string id)
        {
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(Case(id).Program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts));
            return facts;
        }

        // A rebuilt list is never taken for the same list: the walk proves nothing, and the field comparison admits the
        // views by their written contents (RebuiltLists_AreAdmittedThroughTheFieldRule_ByTheirWrittenContents).
        Assert.False(Facts("HP-38c").AliasDeclarationsAgree);
        Assert.False(Facts("HP-38d").AliasDeclarationsAgree);
        // One view object held under two names is proved at once.
        Assert.True(Facts("HP-38f").AliasDeclarationsAgree);
        // U' keeps U's parameter and row list objects, so the walk proves one body (HP-38a); U'' writes another row list,
        // so the exact body comparison runs and refuses it (HP-38k).
        Assert.True(Facts("HP-38a").AlgorithmBodiesAgree);
        Assert.False(Facts("HP-38k").AlgorithmBodiesAgree);
    }

    [Fact]
    public void TheAlgorithmBodyRule_AdmitsViewChanges_AndRefusesAnOutputRowAddedUnderTheDeclaration()
    {
        // HP-38a and HP-38e: U' = U with { Properties } keeps U's declaration, parameters and rows: one written body.
        foreach (var id in new[] { "HP-38a", "HP-38e" })
        {
            var (u, copy) = (TargetBlock(View(id, "A")), TargetBlock(View(id, "B")));
            Assert.Same(u.Declaration, copy.Declaration);
            Assert.NotSame(u.Properties, copy.Properties);
            Assert.Same(u.ParameterPatterns, copy.ParameterPatterns);
            Assert.Same(u.Output, copy.Output);
            Assert.Null(AlgorithmDeclarationBodies.BodyDifference(u, copy));
            Assert.Null(AlgorithmDeclarationBodies.FindFirstConflict(Case(id).Program, null));
        }

        // HP-38b: the same body copy as the alias's own member H.
        var (own, ownCopy) = (OwnHolder(View("HP-38b", "A")), OwnHolder(View("HP-38b", "B")));
        Assert.Same(own.Declaration, ownCopy.Declaration);
        Assert.Null(AlgorithmDeclarationBodies.BodyDifference(own, ownCopy));
        Assert.Null(AlgorithmDeclarationBodies.FindFirstConflict(Case("HP-38b").Program, null));

        // HP-38k: U'' also writes the row 0. FWD-03 compares the target block by its declaration and admits it; the body
        // rule reports the output rows first, before the walk.
        var (first, rowAdded) = (TargetBlock(View("HP-38k", "A")), TargetBlock(View("HP-38k", "B")));
        Assert.Same(first.Declaration, rowAdded.Declaration);
        Assert.Equal(AlgorithmBodyField.Output, AlgorithmDeclarationBodies.BodyDifference(first, rowAdded));
        Assert.Null(AliasDeclarationTargets.FindFirstConflict(Case("HP-38k").Program, null));
        var violation = Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38k").Program));
        Assert.Equal(AlgorithmBodyField.Output, violation.Field);
        Assert.False(violation.FirstIsFamily);

        // HP-38l: the block and the alias constructed anew are fresh declarations; their distinct bodies are admitted.
        var (kept, fresh) = (View("HP-38l", "A"), View("HP-38l", "B"));
        Assert.NotSame(kept.Declaration, fresh.Declaration);
        Assert.NotSame(TargetBlock(kept).Declaration, TargetBlock(fresh).Declaration);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38l").Program));
    }

    [Fact]
    public void AMemberConstructedAnew_IsAnAliasFieldConflict_NotABodyConflict()
    {
        // HP-38m: the copy's rebuilt list holds H = a holder with U's contents under another declaration.
        var (a, b) = (View("HP-38m", "A"), View("HP-38m", "B"));
        Assert.Same(a.Declaration, b.Declaration);
        Assert.NotSame(OwnHolder(a).Declaration, OwnHolder(b).Declaration);
        Assert.Equal(AliasDeclarationField.Declarations, AliasDeclarationTargets.FieldDifference(a, b));
        Assert.Null(AlgorithmDeclarationBodies.FindFirstConflict(Case("HP-38m").Program, null));
        var violation = Assert.IsType<PreEvaluationAstViolation.AliasDeclarationFieldConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38m").Program));
        Assert.Equal(AliasDeclarationField.Declarations, violation.Field);
        Assert.Same(b.Target, violation.Target);
    }

    /// <summary>
    /// The fixtures of <c>CoreTests/AliasDeclarationIdentity.lean</c> § 5 are the encoder's output for the corpus trees,
    /// HP-38b's with the view token of its copy <c>U'</c> as the parameter <c>u</c>, and the Lean-only owner view guard
    /// replaces only that token.
    /// </summary>
    [Fact]
    public void LeanFixtures_AreTheEncodersOutputOfHp38()
    {
        var fixtures = File.ReadAllText(Path.Combine(FindLeanDirectory(), "CoreTests", "AliasDeclarationIdentity.lean"))
            .ReplaceLineEndings("\n");
        static string Definition(string text, string header)
        {
            var start = text.IndexOf(header + "\n  ", StringComparison.Ordinal);
            Assert.True(start >= 0, header);
            start += header.Length + 3;
            return text[start..text.IndexOf('\n', start)];
        }

        static string Encoded(string id) => LeanAstEncoder.EncodeExpr(Case(id).Program);

        Assert.Equal(Encoded("HP-38a"), Definition(fixtures, "def targetBlockCopyViews : Expr :="));
        Assert.Equal(Encoded("HP-38e"), Definition(fixtures, "def targetBlockCopyViewsReadAlone : Expr :="));
        Assert.Equal(Encoded("HP-38c"), Definition(fixtures, "def rebuiltMemberList : Expr :="));
        Assert.Equal(Encoded("HP-38d"), Definition(fixtures, "def rebuiltOpenList : Expr :="));
        Assert.Equal(Encoded("HP-38h"), Definition(fixtures, "def rebuiltOpensNoMembers : Expr :="));
        Assert.Equal(Encoded("HP-38k"), Definition(fixtures, "def rowAddedCopy : Expr :="));
        Assert.Equal(Encoded("HP-38m"), Definition(fixtures, "def freshMemberCopy : Expr :="));
        var bodyCopy = Definition(fixtures, "def bodyCopyViews (u : PropertyIdentity) : Expr :=");
        // The parameter stands for exactly one identity: the view token of U'.
        Assert.Equal(2, bodyCopy.Split("(some u)").Length);
        Assert.Equal(Encoded("HP-38b"), bodyCopy.Replace("(some u)", "(some (.sharedView 2 5))", StringComparison.Ordinal));
        Assert.Contains("(some (.sharedView 2 2))", Encoded("HP-38b"), StringComparison.Ordinal);
        Assert.Contains("#guard verdict (bodyCopyViews (.sharedView 2 2)) == some (.ownerViewConflict \"sharedView 2 2\")", fixtures,
            StringComparison.Ordinal);
    }

    private static string FindLeanDirectory()
    {
        for (var current = new DirectoryInfo(AppContext.BaseDirectory); current is not null; current = current.Parent)
        {
            var candidate = Path.Combine(current.FullName, "lean");
            if (File.Exists(Path.Combine(candidate, "CoreTests.lean")))
                return candidate;
        }

        throw new InvalidOperationException("lean/CoreTests.lean was not found above the test output directory.");
    }
}
