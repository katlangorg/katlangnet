namespace KatLang.Tests;

/// <summary>
/// THE EXPOSURE JUDGMENT (Q-59, owner decision of 2026-12-01). Lean specifies exactly which enclosing parameter or
/// clause-binder bindings each declared member of elaborated source requires (<c>KatLang.deriveExposure</c>,
/// <c>lean/KatLang.lean</c>), and the C# front end (<see cref="PropertyExposureResolver"/>) must publish the same
/// classification and bindings: a member with no requirements is exported. A locally captured member identifies its required bindings by name and
/// owner depth. These are the decision's acceptance examples and its controls, on the C# side of the comparison: for
/// each source, the classification C# publishes for EVERY declaration and the public result or structured error of
/// every alternate final row (each a separate run of the same declarations). The Lean side,
/// <c>lean/CoreTests/ExposureJudgment.lean</c>, derives the classification from the same trees with their metadata
/// erased, states it explicitly and requires that the trees carry it (<c>exposureAgrees</c>);
/// <see cref="LeanWitness_IsTheActualElaboratedSource"/> pins each of its programs to the real elaboration, so the
/// metadata those guards compare is the one C# published. The corpus-wide comparison is
/// <c>lean/KatLangArityLaws/ExposureJudgmentCorpus.lean</c>.
/// </summary>
public sealed class ExposureJudgmentTests
{
    private const string LeanPath = "lean/CoreTests/ExposureJudgment.lean";

    private const string UntakenBranch = "Outer(p) = {\n    public B = if(false, p + 1, 5)\n    B\n}\n";
    private const string Sibling = "Quote(amount) = {\n    Fee = 2\n    public Net = amount + Fee\n    public Gross = Net + Fee\n    Gross\n}\n";
    private const string NeverHere = "Outer(p) = {\n    public A = p + 1\n    A\n}\nBox = {\n    public Read(take) = if(take, Outer.A, 5)\n}\n";
    private const string Shadowed = "Outer(x) = {\n    public A = x + 1\n    Mid(x) = {\n        public B = A + x\n        public C = A + 1\n        B + C\n    }\n    Mid(2)\n}\n";
    private const string EagerOwnOpen = "F(y) = {\n    {0}A = {\n        open Lib.Sub\n        1\n    }\n    Lib = {\n        public Sub = {\n            public Q = 1\n            y\n        }\n        0\n    }\n    A\n}\n";
    private const string ClauseBinder = "F(n) = {\n    G(0) = 0\n    G(k) = {\n        public H = k + n\n        H\n    }\n    G(1)\n}\n";
    private const string SiblingReordered = "Quote(amount) = {\n    public Gross = Net + Fee\n    public Net = amount + Fee\n    Fee = 2\n    Gross\n}\n";

    /// <summary>The witness programs of the Lean module, by their Lean names.</summary>
    public static TheoryData<string, string> Witnesses => new()
    {
        { "inlineOpen", "Outer(p) = {\n count = p + 1\n public B = {\n open { public N = count([0]) }\n N\n }\n B\n}\nOuter.B" },
        { "preludeMath", "Outer(p) = {\n Abs = p + 7\n public B = Math.Abs(7)\n B\n}\nOuter.B" },
        { "untakenBranchOutside", UntakenBranch + "Outer.B\n" },
        { "untakenBranchInside", UntakenBranch + "Outer(10)\n" },
        { "siblingRows", Sibling + "Quote.Fee\nQuote(10)\n" },
        { "siblingOutside", Sibling + "Quote.Gross\n" },
        { "neverHereFalse", NeverHere + "Box.Read(false)\n" },
        { "neverHereTrue", NeverHere + "Box.Read(true)\n" },
        { "shadowedOwners", Shadowed + "Outer(10)\n" },
        { "shadowedOutside", Shadowed + "Outer.Mid(2)\n" },
        { "eagerOwnOpen", EagerOwnOpen.Replace("{0}", "") + "F(5)\n" },
        { "eagerOwnOpenOutside", EagerOwnOpen.Replace("{0}", "public ") + "F.A\n" },
        { "clauseBinder", ClauseBinder + "F(5)\n" },
        { "siblingRowsReordered", SiblingReordered + "Quote.Fee\nQuote(10)\n" },
        { "siblingRowsUnrelatedReader", Sibling + "R = Quote.Net\nQuote.Fee\nQuote(10)\n" },
    };

    private static string Source(string name) => (string)Witnesses.Single(row => (string)row[0] == name)[1];

    /// <summary>
    /// The elaborated witness. The witnesses read outside their owners are refused before they run (the never-passing
    /// read, owner decision of 2026-12-09, Option B), so the tree is taken allowing that refusal: its classification is
    /// published either way.
    /// </summary>
    private static Algorithm.User Root(string name) => SourceProvenance.ParseAllowingNeverPassingReads(Source(name)).Root;

    private static Property Member(Algorithm root, params string[] path) => ExposureOpenChainComplexityTests.Member(root, path);

    /// <summary>
    /// The published classification of <paramref name="property"/> is exactly <paramref name="requirements"/>: exported
    /// when there are none, otherwise local-only with the distinct sorted names and every owner position (as a set:
    /// same-named requirements of different owners stay apart).
    /// </summary>
    private static void AssertRequires(Property property, params (string Name, int Depth)[] requirements)
    {
        Assert.Equal(
            requirements.Length == 0 ? PropertyExposure.Exported : PropertyExposure.LocalOnlyCapturedAncestorParameters,
            property.Exposure);
        Assert.Equal(requirements.Select(r => r.Name).Distinct().Order(StringComparer.Ordinal), property.RequiredAncestorParameters);
        Assert.Equal(
            requirements.Select(r => (r.Name, r.Depth)).OrderBy(r => r.Name, StringComparer.Ordinal).ThenBy(r => r.Depth),
            (property.CaptureRequirements ?? []).Select(r => (r.Name, Depth: r.OwnerDepth))
                .OrderBy(r => r.Name, StringComparer.Ordinal).ThenBy(r => r.Depth));
    }

    private static string Value(string name) => OffChainExposureDecisionTests.Value(Source(name)).ReplaceLineEndings("\n");

    private static void AssertRefusedBeforeRunning(string name, string member, int line, int column)
        => OffChainExposureDecisionTests.AssertRefusedBeforeRunning(Source(name), member, line, column);

    [Theory]
    [MemberData(nameof(Witnesses))]
    public void LeanWitness_IsTheActualElaboratedSource(string name, string source)
    {
        var encoded = LeanAstEncoder.EncodeProgram(SourceProvenance.ParseAllowingNeverPassingReads(source).Root);
        AssertLeanContains($"def {name} : Expr :=\n  {encoded}\n");
    }

    private static void AssertLeanContains(string text)
    {
        var lean = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanPath)).ReplaceLineEndings("\n");
        Assert.Contains(text, lean, StringComparison.Ordinal);
    }

    /// <summary>
    /// A GENUINE CAPTURE IN AN UNCHOSEN BRANCH: <c>B</c> requires exactly <c>Outer</c>'s <c>p</c>, which the literal
    /// <c>false</c> does not remove. <c>Outer.B</c> selects <c>B</c> and is refused before running, naming it; inside the
    /// owning call the branch that runs gives <c>5</c>.
    /// </summary>
    [Fact]
    public void AGenuineCaptureInAnUnchosenBranch_StaysARequirement()
    {
        foreach (var name in new[] { "untakenBranchOutside", "untakenBranchInside" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "Outer"));
            AssertRequires(Member(root, "Outer", "B"), ("p", 0));
        }

        AssertRefusedBeforeRunning("untakenBranchOutside", "B", 5, 1);
        Assert.Equal("5", Value("untakenBranchInside"));
    }

    /// <summary>
    /// A DEPENDENCY INHERITED THROUGH A SIBLING: <c>Fee</c> is exported; <c>Net</c> and <c>Gross</c> each require
    /// exactly <c>Quote</c>'s <c>amount</c>, although <c>Gross</c> names only siblings. The rows are <c>2</c> and
    /// <c>14</c>, and <c>Quote.Gross</c> is refused before running, naming <c>Gross</c>. Visibility is no part of the decision: the
    /// private <c>Fee</c> and the public <c>Net</c> and <c>Gross</c> are classified by what they read.
    /// </summary>
    [Fact]
    public void ADependencyInheritedThroughASibling_IsLocalOnly()
    {
        foreach (var name in new[] { "siblingRows", "siblingOutside" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "Quote"));
            AssertRequires(Member(root, "Quote", "Fee"));
            AssertRequires(Member(root, "Quote", "Net"), ("amount", 0));
            AssertRequires(Member(root, "Quote", "Gross"), ("amount", 0));
            Assert.False(Member(root, "Quote", "Fee").IsPublic);
            Assert.True(Member(root, "Quote", "Gross").IsPublic);
        }

        Assert.Equal("2\n14", Value("siblingRows"));
        AssertRefusedBeforeRunning("siblingOutside", "Gross", 7, 1);
    }

    /// <summary>
    /// AN ACCESS THAT CAN NEVER SUCCEED WHERE IT IS WRITTEN: <c>A</c> requires exactly <c>Outer</c>'s <c>p</c>, and
    /// <c>Read</c> is exported — its own <c>take</c> is supplied at its call, and <c>Outer.A</c> written inside
    /// <c>Box.Read</c> is checked there, where no activation of <c>Outer</c> can exist. Since the never-passing read
    /// (Option B, 2026-12-09) both programs are refused before they run, at the inner access (line 6, column 34),
    /// naming <c>A</c> — formerly <c>Box.Read(false)</c> was <c>5</c> and only <c>Box.Read(true)</c> was refused, when
    /// it ran. The classification is unchanged: charging <c>Read</c> would place the refusal at the wrong member.
    /// </summary>
    [Fact]
    public void AnAccessThatCanNeverSucceedWhereItIsWritten_IsNoRequirementOfItsReader()
    {
        foreach (var name in new[] { "neverHereFalse", "neverHereTrue" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "Outer"));
            AssertRequires(Member(root, "Outer", "A"), ("p", 0));
            AssertRequires(Member(root, "Box"));
            AssertRequires(Member(root, "Box", "Read"));
        }

        AssertRefusedBeforeRunning("neverHereFalse", "A", 6, 34);
        AssertRefusedBeforeRunning("neverHereTrue", "A", 6, 34);
    }

    /// <summary>
    /// SAME-NAMED PARAMETERS OF DIFFERENT OWNERS: <c>B</c> requires <c>Mid</c>'s <c>x</c> (owner depth 0) and, through
    /// <c>A</c>, <c>Outer</c>'s <c>x</c> (owner depth 1); <c>C</c> requires only <c>Outer</c>'s <c>x</c>. Every member's
    /// names are <c>[x]</c>, so only the owner positions tell <c>B</c> and <c>C</c> apart (the Lean module's controls
    /// change exactly that). <c>Outer(10)</c> is <c>13 + 12</c>; <c>Outer.Mid(2)</c> is refused before running, naming <c>Mid</c>.
    /// </summary>
    [Fact]
    public void SameNamedParametersOfDifferentOwners_AreDifferentRequirements()
    {
        foreach (var name in new[] { "shadowedOwners", "shadowedOutside" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "Outer"));
            AssertRequires(Member(root, "Outer", "A"), ("x", 0));
            AssertRequires(Member(root, "Outer", "Mid"), ("x", 0));
            AssertRequires(Member(root, "Outer", "Mid", "B"), ("x", 0), ("x", 1));
            AssertRequires(Member(root, "Outer", "Mid", "C"), ("x", 1));
        }

        Assert.Equal("25", Value("shadowedOwners"));
        AssertRefusedBeforeRunning("shadowedOutside", "Mid", 10, 1);
    }

    /// <summary>
    /// A CLAUSE BINDER: <c>H</c>, declared in the body of the clause <c>G(k)</c>, requires the binder <c>k</c> of that
    /// clause (the family scope, owner depth 1) and <c>F</c>'s <c>n</c> (owner depth 2); the family requires <c>n</c>.
    /// </summary>
    [Fact]
    public void AClauseBinder_IsRequiredAtTheFamilyScope()
    {
        var root = Root("clauseBinder");
        AssertRequires(Member(root, "F"));
        AssertRequires(Member(root, "F", "G"), ("n", 0));
        var family = Assert.IsType<Algorithm.Conditional>(Member(root, "F", "G").Value);
        var body = family.Branches[1].Body;
        AssertRequires(Member(body, "H"), ("k", 1), ("n", 2));
        Assert.Equal("6", Value("clauseBinder"));
    }

    /// <summary>
    /// THE EAGER OWN-OPEN CHARGE (E-18 I25, a documented exception the judgment keeps): no lookup of
    /// <c>A = { open Lib.Sub ⏎ 1 }</c> reaches its open, yet the walk of its dotted target is charged, so <c>A</c>
    /// requires <c>F</c>'s <c>y</c>; <c>F(5)</c> is <c>1</c> and <c>F.A</c> is refused before running, naming <c>A</c>.
    /// </summary>
    [Fact]
    public void TheEagerOwnOpenCharge_IsPartOfTheJudgment()
    {
        foreach (var name in new[] { "eagerOwnOpen", "eagerOwnOpenOutside" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "F", "A"), ("y", 0));
            AssertRequires(Member(root, "F", "Lib"));
            AssertRequires(Member(root, "F", "Lib", "Sub"), ("y", 1));
        }

        Assert.Equal("1", Value("eagerOwnOpen"));
        AssertRefusedBeforeRunning("eagerOwnOpenOutside", "A", 15, 1);
    }

    /// <summary>
    /// DECLARATION ORDER AND AN UNRELATED READER CHANGE NOTHING: the same <c>Quote</c> with its declarations reversed,
    /// and with a root declaration <c>R = Quote.Net</c> whose read of <c>Net</c> is checked at the root (where it can
    /// never pass, so <c>R</c> requires nothing): every member keeps its classification. The reordered rows are
    /// unchanged; the unrelated reader's read refuses its program before it runs (Option B, 2026-12-09; formerly its
    /// rows were the same <c>2</c> and <c>14</c>).
    /// </summary>
    [Fact]
    public void DeclarationOrderAndAnUnrelatedReader_ChangeNoClassification()
    {
        foreach (var name in new[] { "siblingRowsReordered", "siblingRowsUnrelatedReader" })
        {
            var root = Root(name);
            AssertRequires(Member(root, "Quote"));
            AssertRequires(Member(root, "Quote", "Fee"));
            AssertRequires(Member(root, "Quote", "Net"), ("amount", 0));
            AssertRequires(Member(root, "Quote", "Gross"), ("amount", 0));
        }

        Assert.Equal("2\n14", Value("siblingRowsReordered"));
        AssertRefusedBeforeRunning("siblingRowsUnrelatedReader", "Net", 7, 5);
        AssertRequires(Member(Root("siblingRowsUnrelatedReader"), "R"));
    }

    [Fact]
    public void OpenTargetsAndMathMembersUseTheirOwnNamespace()
    {
        var holder = Member(Root("inlineOpen"), "Outer", "B");
        var target = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(holder.Value.Opens));
        AssertRequires(Member(target.Algorithm, "N"));
        AssertRequires(holder);
        Assert.Equal("1", Value("inlineOpen"));
        AssertRequires(Member(Root("preludeMath"), "Outer", "B"));
        Assert.Equal("7", Value("preludeMath"));
        var prelude = LeanAstEncoder.EncodeExposurePrelude(BuiltinRegistry.SharedSemanticPreludeAlgorithm);
        AssertLeanContains($"def csharpPrelude : List PropDef :=\n  {prelude}\n");
    }

    [Fact]
    public void HostOperationShadowsAnOpenedCapturingMember()
    {
        const string source = """
            F(p) = {
                Lib = { public HostValue = p + 1 }
                public R = {
                    open Lib
                    HostValue + 0
                }
                R
            }
            F.R
            """;
        var operations = HostOperations.Create(HostOperation.Create("HostValue", (_, _) => new Result.Atom(6)));
        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, new RunOptions { HostOperations = operations }));
        Assert.Equal("6", success.ToDisplayString());
        AssertRequires(Member(success.Root, "F", "R"));
        AssertRequires(Member(success.Root, "F", "Lib", "HostValue"), ("p", 1));
        AssertLeanContains($"def hostShadow : Expr :=\n  {LeanAstEncoder.EncodeProgram(success.Root)}\n");
        var wrapper = Member(operations.SemanticPreludeAlgorithm, "HostValue");
        AssertLeanContains($"def hostPrelude := ({LeanAstEncoder.EncodeProperty(wrapper)}) :: csharpPrelude\n");
    }

    [Fact]
    public async Task MaterializedBranchIsComparedInsideItsDeclaringFamily()
    {
        const string source = """
            F(0) = 0
            F(n) = {
                M = load('https://modules.example/value.kat')
                public H = M.V + n
                H
            }
            F(3)
            """;
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => ValueTask.FromResult("public V = 4\n"),
        };
        await SourceProvenance.ParseValidAsync(source, options);
        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        Assert.Equal("7", success.ToDisplayString());
        var property = Assert.Single(success.Root.Properties);
        var family = Assert.IsType<Algorithm.Conditional>(property.Value);
        var branch = family.Branches[1];
        var region = Assert.IsType<DeferredModuleRegion>(branch.Body.DeferredRegion);
        Assert.True(region.TryGetMaterialized(out var published));
        AssertRequires(Member(published, "H"), ("n", 1));
        AssertRequires(Member(published, "M", "V"));
        // Substitute only the published body. Preserve the declaring levels, the other clause,
        // the loaded module identity, and all of the front end's published annotations.
        var resolved = family with { Branches = [family.Branches[0], branch with { Body = published }] };
        var program = success.Root with { Properties = [property with { Value = resolved }] };
        AssertLeanContains($"def materializedBranch : Expr :=\n  {LeanAstEncoder.EncodeProgram(program)}\n");
    }

    [Fact]
    public async Task PublishedFamilyKeepsItsProvisionalCaptureWhenItsModuleShadowsTheOpenProvider()
    {
        const string source = """
            G(y) = {
                open L
                L = { public X = y * 7 }
                F(0) = 0
                F(n) = {
                    open 'https://modules.example/value.kat'
                    public H = if(false, R, 0)
                    X + H
                }
                R = F(1) + 0
                R
            }
            G(2)
            """;
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => ValueTask.FromResult("public X = 3\n"),
        };
        var initial = (await SourceProvenance.ParseValidAsync(source, options)).Root;
        var provisional = LeanAstEncoder.EncodeProvisionalExposureUnit(initial);
        AssertLeanContains($"def stagedRoot : ExposureUnit :=\n  {provisional}\n");
        AssertRequires(Member(initial, "G", "F"), ("y", 0));
        AssertRequires(Member(initial, "G", "R"), ("y", 0));

        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        Assert.Equal("3", success.ToDisplayString());
        var family = Assert.IsType<Algorithm.Conditional>(Member(success.Root, "G", "F").Value);
        var region = Assert.IsType<DeferredModuleRegion>(family.Branches[1].Body.DeferredRegion);
        Assert.True(region.TryGetMaterialized(out var published));
        AssertRequires(Member(published, "H"), ("y", 2));
        AssertLeanContains($"def stagedBody : Algorithm :=\n  {LeanAstEncoder.EncodeAlgorithm(published)}\n");
    }

    [Fact]
    public void DecimalLiteralPatternsAndValuesParticipateInTheStaticComparison()
    {
        const string source = """
            F(0.5) = 7
            F(x) = {
                H = x + 1.25
                H
            }
            F(2.0)
            """;
        var root = SourceProvenance.ParseValid(source).Root;
        var family = Assert.IsType<Algorithm.Conditional>(Member(root, "F").Value);
        AssertRequires(Member(family.Branches[1].Body, "H"), ("x", 1));
        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeProgram(root));
        AssertLeanContains($"#guard {LeanAstEncoder.EncodeExposureAgreement(root, "csharpPrelude")}\n");
    }
}
