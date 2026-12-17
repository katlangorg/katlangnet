using KatLang.Evaluation.Caching;
using static KatLang.Tests.DeclarationAdmissionTests;

namespace KatLang.Tests;

/// <summary>
/// COPIES OF ONE DECLARATION UNDER THE OPEN WALK, REPLAYED (THE ONE DECLARATION RULE, owner decision of 2026-12-10,
/// option B-2; <see cref="WrittenDeclarations"/>). A host may rebuild an equivalent ordered list while copying an
/// algorithm: the copy is the same written declaration, for admission and for the open walk's providers alike, so
/// opening a declaration and such a copy of it opens ONE provider (HP-38c/d/h). A copy that changes anything written,
/// an own declaration included, is refused before evaluation wherever it stands (HP-38a/b/e/k/m).
/// <para>The replay runs the host-parent corpus trees HP-38a…m themselves, the trees <see cref="LeanAstEncoder"/> writes
/// into <c>CoreTests/HostParentDifferential.lean</c>, on the prebuilt-AST entries
/// (<see cref="DeclarationAdmissionTests.Route"/>), and names the part that decides each. Lean:
/// <c>CoreTests/AliasDeclarationIdentity.lean</c> § 5, whose fixtures
/// <see cref="LeanFixtures_AreTheEncodersOutputOfHp38"/> checks.</para>
/// </summary>
public sealed class AdmittedAliasViewReplayTests
{
    private static HostParentCase Case(string id) => HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);

    private static Algorithm.User Root(string id) => (Algorithm.User)((Expr.AlgorithmExpr)Case(id).Program).Algorithm;

    private static Algorithm Declared(string id, string name) => Root(id).Properties.Single(p => p.Name == name).Value;

    private static Algorithm.Alias View(string id, string name) => (Algorithm.Alias)Declared(id, name);

    /// <summary>The block <c>U</c> of an alias <c>A = { U }.N</c>.</summary>
    private static Algorithm.User TargetBlock(Algorithm.Alias view)
        => (Algorithm.User)((Expr.AlgorithmExpr)((Expr.DotCall)view.Target).Target).Algorithm;

    /// <summary>The own member <c>H</c> of an alias <c>A = H.N</c>.</summary>
    private static Algorithm.User OwnHolder(Algorithm.Alias view) => (Algorithm.User)view.Properties.Single(p => p.Name == "H").Value;

    /// <summary>
    /// Every HP-38 case: its first diagnostic or value (the outcome of <see cref="DeclarationAdmissionTests.Run"/>).
    /// </summary>
    private static readonly Dictionary<string, string> FirstOutcome = new()
    {
        ["HP-38a"] = "illegal " + DeclarationsMessage,
        ["HP-38b"] = "illegal " + DeclarationsMessage,
        ["HP-38c"] = "ok 1",
        ["HP-38d"] = "ok 1",
        ["HP-38e"] = "illegal " + DeclarationsMessage,
        ["HP-38f"] = "ok 1",
        ["HP-38g"] = "ok 7",
        ["HP-38h"] = "ok 7",
        ["HP-38i"] = "ok S[1, 1]",
        ["HP-38j"] = "ok S[1, 1]",
        ["HP-38k"] = "illegal " + DeclarationsMessage,
        ["HP-38l"] = "ok S[1, 2]",
        ["HP-38m"] = "illegal " + AliasDeclarationsMessage("H.N"),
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
    [InlineData("HP-38c")]
    [InlineData("HP-38d")]
    [InlineData("HP-38h")]
    public async Task OpeningADeclarationAndItsEqualCopy_OpensOneProvider(string id)
    {
        var program = Case(id).Program;
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
        foreach (var result in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
            Assert.Equal(FirstOutcome[id], Describe(result));
    }

    [Fact]
    public void RebuiltLists_AreOneWrittenDeclaration_AndOneKey()
    {
        // HP-38c: another own-declaration list object, holding another Property record of the same U.
        var (a, b) = (View("HP-38c", "A"), View("HP-38c", "B"));
        Assert.Same(a.Declaration, b.Declaration);
        Assert.Same(a.Target, b.Target);
        Assert.NotSame(a.Properties, b.Properties);
        Assert.NotSame(a.Properties[0], b.Properties[0]);
        Assert.Same(a.Properties[0].Value, b.Properties[0].Value);
        Assert.Null(WrittenDeclarations.Difference(a, b));

        // HP-38d: another opens list object, holding another Resolve("Lib"); the own-declaration list is one object.
        var (c, d) = (View("HP-38d", "A"), View("HP-38d", "B"));
        Assert.Same(c.Declaration, d.Declaration);
        Assert.NotSame(c.Opens, d.Opens);
        Assert.NotSame(c.Opens[0], d.Opens[0]);
        Assert.Same(c.Properties, d.Properties);
        Assert.Null(WrittenDeclarations.Difference(c, d));

        // HP-38h: the opens list rebuilt alike with no own declarations.
        var (g, h) = (View("HP-38h", "A"), View("HP-38h", "B"));
        Assert.NotSame(g.Opens, h.Opens);
        Assert.Empty(g.Properties);
        Assert.Null(WrittenDeclarations.Difference(g, h));

        // Distinct list objects take the run past the admission walk's reference test to the scan, which admits them by
        // their written contents. The evaluator's providers and caches key a level by its declaration and a member by its
        // name under it, never by a list or a property record: each copy is the same owner level and the same member.
        Assert.Equal(StructuralOwnerIdentity.FromOwner(a), StructuralOwnerIdentity.FromOwner(b));
        Assert.True(PropertyBindingIdentity.Equal(PropertyBindingIdentity.Of(a.Properties[0]), PropertyBindingIdentity.Of(b.Properties[0])));
        Assert.Equal(StructuralOwnerIdentity.FromOwner(c), StructuralOwnerIdentity.FromOwner(d));
        Assert.Equal(StructuralOwnerIdentity.FromOwner(g), StructuralOwnerIdentity.FromOwner(h));
        // Another declaration identity over the very same lists is another owner level: lists take no part in the key.
        var other = a.WithElaborationIdentity(a.Declaration!.NewElaboration());
        Assert.Same(a.Properties, other.Properties);
        Assert.NotEqual(StructuralOwnerIdentity.FromOwner(a), StructuralOwnerIdentity.FromOwner(other));
        foreach (var id in new[] { "HP-38c", "HP-38d", "HP-38h" })
            Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Case(id).Program));
    }

    /// <summary>
    /// The admission walk's reference test (<see cref="DeclarationGate"/>) proves agreement only from the same objects,
    /// and otherwise sends the run to the exact comparison: list storage decides how much work admission does, never
    /// its verdict.
    /// </summary>
    [Fact]
    public void TheAdmissionWalksReferenceTest_SendsRebuiltListsToTheExactComparison()
    {
        static AstStructuralPreflight.AdmittedProgramFacts Facts(string id)
        {
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(Case(id).Program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeSpreadChains, out var facts));
            return facts;
        }

        // A rebuilt list is never taken for the same list: the walk proves nothing, and the comparison admits the copies
        // by their written contents (RebuiltLists_AreOneWrittenDeclaration_AndOneKey).
        Assert.False(Facts("HP-38c").DeclarationsAgree);
        Assert.False(Facts("HP-38d").DeclarationsAgree);
        // One object held under two names is proved at once.
        Assert.True(Facts("HP-38f").DeclarationsAgree);
        // U' holds another own-declaration list (HP-38a) and U'' another row list too (HP-38k): the exact comparison
        // runs and refuses both.
        Assert.False(Facts("HP-38a").DeclarationsAgree);
        Assert.False(Facts("HP-38k").DeclarationsAgree);
    }

    [Fact]
    public void ACopyWithOtherOwnDeclarations_IsRefused_BeforeAnAddedOutputRow()
    {
        // HP-38a and HP-38e: U' = U with { Properties } keeps U's declaration, parameters and rows and declares another
        // N. The aliases that hold them agree (a block in a target is its declaration); U and U' do not.
        foreach (var id in new[] { "HP-38a", "HP-38e" })
        {
            var (a, b) = (View(id, "A"), View(id, "B"));
            var (u, copy) = (TargetBlock(a), TargetBlock(b));
            Assert.Same(u.Declaration, copy.Declaration);
            Assert.NotSame(u.Properties, copy.Properties);
            Assert.Same(u.ParameterPatterns, copy.ParameterPatterns);
            Assert.Same(u.Output, copy.Output);
            Assert.Null(WrittenDeclarations.Difference(a, b));
            Assert.Equal(DeclarationField.Declarations, WrittenDeclarations.Difference(u, copy));
            var violation = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
                AlgorithmValidation.FindFirstPreEvaluationViolation(Case(id).Program));
            Assert.Equal(DeclarationField.Declarations, violation.Field);
            Assert.Same(u, violation.First);
            Assert.Same(copy, violation.Conflicting);
        }

        // HP-38b: the same copy as the alias's own member H. The member is one declaration, so the aliases agree.
        var (own, ownCopy) = (OwnHolder(View("HP-38b", "A")), OwnHolder(View("HP-38b", "B")));
        Assert.Same(own.Declaration, ownCopy.Declaration);
        Assert.Null(WrittenDeclarations.Difference(View("HP-38b", "A"), View("HP-38b", "B")));
        Assert.Equal(DeclarationField.Declarations, WrittenDeclarations.Difference(own, ownCopy));
        Assert.Equal(DeclarationField.Declarations, Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38b").Program)).Field);

        // HP-38k: U'' also writes the row 0. The own declarations are compared before the rows (rank 3 before rank 5), and
        // the rows alone are the difference once the declarations agree.
        var (first, rowAdded) = (TargetBlock(View("HP-38k", "A")), TargetBlock(View("HP-38k", "B")));
        Assert.Same(first.Declaration, rowAdded.Declaration);
        Assert.Equal(DeclarationField.Declarations, WrittenDeclarations.Difference(first, rowAdded));
        Assert.Equal(DeclarationField.Output, WrittenDeclarations.Difference(first, rowAdded with { Properties = first.Properties }));
        Assert.Equal(DeclarationField.Declarations, Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38k").Program)).Field);

        // HP-38l: the block and the alias constructed anew are fresh declarations; their distinct bodies are admitted.
        var (kept, fresh) = (View("HP-38l", "A"), View("HP-38l", "B"));
        Assert.NotSame(kept.Declaration, fresh.Declaration);
        Assert.NotSame(TargetBlock(kept).Declaration, TargetBlock(fresh).Declaration);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38l").Program));
    }

    [Fact]
    public void AMemberConstructedAnew_IsAnotherDeclaration_AndTheAliasesDifferInTheirDeclarations()
    {
        // HP-38m: the copy's rebuilt list holds H = a holder with U's contents under another declaration.
        var (a, b) = (View("HP-38m", "A"), View("HP-38m", "B"));
        Assert.Same(a.Declaration, b.Declaration);
        Assert.NotSame(OwnHolder(a).Declaration, OwnHolder(b).Declaration);
        Assert.Equal(DeclarationField.AliasDeclarations, WrittenDeclarations.Difference(a, b));
        var violation = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Case("HP-38m").Program));
        Assert.Equal(DeclarationField.AliasDeclarations, violation.Field);
        Assert.Same(b, violation.Conflicting);
    }

    /// <summary>
    /// The fixtures of <c>CoreTests/AliasDeclarationIdentity.lean</c> § 5 are the encoder's output for the corpus trees,
    /// and that module pins the part of the one declaration rule that decides each.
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

        Assert.Equal(Encoded("HP-38a"), Definition(fixtures, "def targetBlockCopy : Expr :="));
        Assert.Equal(Encoded("HP-38e"), Definition(fixtures, "def targetBlockCopyReadAlone : Expr :="));
        Assert.Equal(Encoded("HP-38c"), Definition(fixtures, "def rebuiltMemberList : Expr :="));
        Assert.Equal(Encoded("HP-38d"), Definition(fixtures, "def rebuiltOpenList : Expr :="));
        Assert.Equal(Encoded("HP-38h"), Definition(fixtures, "def rebuiltOpensNoMembers : Expr :="));
        Assert.Equal(Encoded("HP-38k"), Definition(fixtures, "def rowAddedCopy : Expr :="));
        Assert.Equal(Encoded("HP-38m"), Definition(fixtures, "def freshMemberCopy : Expr :="));
        Assert.Equal(Encoded("HP-38b"), Definition(fixtures, "def bodyCopy : Expr :="));
        // The deciding parts the Lean module pins are the ones the C# replay names.
        Assert.Contains("#guard verdict targetBlockCopy == some (.declarationConflict .declarations)", fixtures, StringComparison.Ordinal);
        Assert.Contains("#guard verdict bodyCopy == some (.declarationConflict .declarations)", fixtures, StringComparison.Ordinal);
        Assert.Contains("#guard verdict rowAddedCopy == some (.declarationConflict .declarations)", fixtures, StringComparison.Ordinal);
        Assert.Contains("#guard verdict freshMemberCopy == some (.declarationConflict (.aliasDeclarations \"H.N\"))", fixtures,
            StringComparison.Ordinal);
        Assert.Contains("#guard verdict rebuiltMemberList == none", fixtures, StringComparison.Ordinal);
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
