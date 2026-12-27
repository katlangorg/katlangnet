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

    // The dot edges of RES-08 (owner decision of 2026-12-24, extended 2026-12-26). `R` is a retained call of `Id`.
    private const string RetainedCall = "Id(x) = x\nCapture(meta op) = op\nR = Capture(Id(7))\n";

    private static string IntrinsicRead(string name, string read) => $"F({name}) = {{\n    public V = {read}\n    0\n}}\nF.V\n";

    private static string FamilyRead(string branchMember, string read)
        => $"G(x) = {{\n    Fam(1) = {{\n        {branchMember} = 1\n        0\n    }}\n    Q = x + 1\n    public P = {read} + 0\n    0\n}}\nG.P\n";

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
        { "intrinsicString", IntrinsicRead("string", "1.string") },
        { "intrinsicInvoke", RetainedCall + IntrinsicRead("Invoke", "R.Invoke()") },
        { "intrinsicArguments", RetainedCall + IntrinsicRead("Arguments", "R.Arguments[0]") },
        { "intrinsicAlgorithm", RetainedCall + IntrinsicRead("Algorithm", "R.Algorithm(9)") },
        { "branchOnlyMember", FamilyRead("Q", "Fam.Q") },
        { "failedReceiver", FamilyRead("Hidden", "Fam.Hidden.Q") },
        { "genuineExtension", FamilyRead("Hidden", "1.Q") },
        { "numericReceivers", "F(string, Invoke, Arguments, Algorithm, ext) = {\n    public OnString = 1.string\n    public OnInvoke = 1.Invoke\n    public OnArguments = 1.Arguments\n    public OnAlgorithm = 1.Algorithm\n    public OnExt = 1.ext\n    public InString = [1.string]\n    public InInvoke = [1.Invoke]\n    public InArguments = [1.Arguments]\n    public InAlgorithm = [1.Algorithm]\n    public InExt = [1.ext]\n    0\n}\nF(1, 2, 3, 4, 5)\n" },
        { "receiverAndArgument", RetainedCall + "F(string, Algorithm, y) = {\n    public Receiver = string.string\n    public Argument = R.Algorithm(y)\n    Receiver, Argument\n}\nF(3, 8, 9)\n" },
        { "stoppedPathArguments", "G(x, y) = {\n    Fam(1) = {\n        Q = 1\n        Hidden = 2\n        0\n    }\n    Q = x + 1\n    public Absent = Fam.Q + 0\n    public Empty = Fam.Q() + 0\n    public Written = Fam.Q(y) + 0\n    public Above = Fam.Hidden.Q + 0\n    public AboveEmpty = Fam.Hidden.Q() + 0\n    public AboveWritten = Fam.Hidden.Q(y) + 0\n    0\n}\nG.Absent, G.Written\n" },
        { "extensionReceivers", "Inc(a) = a + 10\nF(g, string, obj) = {\n    public Certain = 1.g\n    public Possible = obj.g\n    public Text = obj.string\n    Certain, Possible, Text\n}\nF(Inc, Inc, 5)\n" },
        { "declaredIntrinsicNames", "Box = {\n    public string = 5\n    public Invoke = 6\n    public Arguments = 7\n    public Algorithm = 8\n    0\n}\nF(string, Invoke, Arguments, Algorithm) = {\n    public S = Box.string + 0\n    public I = Box.Invoke + 0\n    public R = Box.Arguments + 0\n    public L = Box.Algorithm + 0\n    0\n}\nF.S, F.I, F.R, F.L\n" },
        { "inaccessibleMember", "Outer(p) = {\n    public A = p + 1\n    0\n}\nF(A) = {\n    public V = Outer.A + 0\n    0\n}\nF.V\n" },
        { "impossibleCheck", "Outer(p) = {\n    public A = p + 1\n    0\n}\nG(x) = {\n    Q = x + 1\n    public P = Outer.A.Q + 0\n    0\n}\nG.P\n" },
        { "intrinsicTypeError", IntrinsicRead("Algorithm", "5.Algorithm") },
        { "preludeReceivers", "F(Q, string) = {\n    public Extension = count.Q\n    public Intrinsic = count.string\n    public Missing = Math.Q\n    public Text = Math.string\n    0\n}\nF(1, 2)\n" },
        { "lexicalRoutes", "Inc(a) = a + 10\nF(string) = {\n    public Call = string(1)\n    public Fluent = [1]*.string\n    Call, Fluent\n}\nF(Inc)\n" },
        { "propagatedRoutes", "G(x) = {\n    Fam(1) = {\n        Q = 1\n        0\n    }\n    Q = x + 1\n    Box = {\n        public Stopped = Blocked + 2\n        public Taken = Reached + 2\n        0\n    }\n    public Blocked = Fam.Q + 0\n    public Reached = 1.Q + 0\n    public BlockedSibling = Blocked + 1\n    public ReachedSibling = Reached + 1\n    public BlockedFar = Box.Stopped + 3\n    public ReachedFar = Box.Taken + 3\n    0\n}\nG.BlockedFar, G.ReachedFar\n" },
        { "chargedPrefixes", "G(x, y) = {\n    Lib = {\n        public Sub = {\n            public Fam(1) = {\n                Q = 1\n                Hidden = 2\n                0\n            }\n            y\n        }\n        0\n    }\n    Q = x + 1\n    public Path = Lib.Sub.Fam.Q + 0\n    public PathAbove = Lib.Sub.Fam.Hidden.Q + 0\n    public Opened = {\n        open Lib.Sub\n        Fam.Q + 0\n    }\n    public OpenedAbove = {\n        open Lib.Sub\n        Fam.Hidden.Q + 0\n    }\n    0\n}\nG(1, 2)\n" },
        { "untakenRoutes", "F(x, string, ext) = {\n    Fam(1) = {\n        Q = 1\n        0\n    }\n    Q = x + 1\n    public Extension = if(false, 1.ext, 5)\n    public Intrinsic = if(false, 1.string, 5)\n    public BranchOnly = if(false, Fam.Q, 5)\n    0\n}\nF(1, 2, 3)\n" },
        { "referenceBoundary", "G(x) = {\n    Fam(1) = {\n        Hidden = 1\n        0\n    }\n    Q = x + 1\n    T = Fam\n    R = Fam.Hidden\n    L = Fam.Hidden.Algorithm\n    public Through = T.Hidden.Q + 0\n    public Boundary = R.Q + 0\n    public Link = L.Q + 0\n    0\n}\nG(1)\n" },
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

    // ── A stored lexical fallback counts exactly when its edge can dispatch to it (RES-08) ──────────────────────────
    // Owner decision of 2026-12-24, extended to branch-only members and failed receivers on 2026-12-26. Each fallback
    // stays stored on its edge. Only what it contributes to the classification depends on the route (DOT-01).

    /// <summary>The dot edge a member's only row is written around.</summary>
    private static Expr.DotCall Edge(Property member)
    {
        return Find(Assert.Single(member.Value.Output));

        static Expr.DotCall Find(Expr row) => row switch
        {
            Expr.Binary sum => Find(sum.Left),
            Expr.Index index => Find(index.Target),
            Expr.ListLiteral list => Find(Assert.Single(list.Items)),
            _ => Assert.IsType<Expr.DotCall>(row),
        };
    }

    /// <summary>
    /// What the front end wrote on <paramref name="edge"/>: its member name, the stored fallback (<c>param x</c> or
    /// <c>resolve x</c>), its written argument count (<c>null</c> without an argument list) and its miss verdict.
    /// </summary>
    private static void AssertEdge(Expr.DotCall edge, string member, string fallback, int? arguments, LexicalFallbackSelection miss)
    {
        Assert.Equal(member, edge.Name);
        Assert.Equal(fallback, edge.LexicalFallback switch
        {
            Expr.Param(var name) => $"param {name}",
            Expr.Resolve(var name) => $"resolve {name}",
            var other => $"unexpected {other}",
        });
        Assert.Equal(arguments, edge.Args?.Count);
        Assert.Equal(miss, edge.ElaboratedMissSelection);
    }

    private static Result RunValue(string name) => Assert.IsType<RunResult.Success>(KatLangEngine.Run(Source(name))).Value;

    /// <summary>The program is refused before it runs for exactly these reads, in source order.</summary>
    private static void AssertRefusals(string name, params (SourceSpan Span, string Message)[] reads)
    {
        var errors = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Source(name))).Errors;
        Assert.All(errors, static error => Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code));
        Assert.Equal(reads, errors.Select(static error => (error.Span!.Value, error.Message)));
    }

    private static (SourceSpan, string) BranchOnly(int line, int column, int endColumn, string member, string receiver)
        => (new SourceSpan(line, column, line, endColumn),
            $"Property '{member}' on `{receiver}` is local-only because properties defined inside conditional algorithms are not publicly visible.");

    private static (SourceSpan, string) Needs(int line, int column, int endColumn, string member, string owner, string parameter)
        => (new SourceSpan(line, column, line, endColumn),
            $"Property '{member}' on `{owner}` is local-only because it depends on parameter '{parameter}' of `{owner}`, "
            + $"and no call of `{owner}` can be active where this read is written.");

    /// <summary>
    /// A MISS THAT AN INTRINSIC HANDLES. The edge stores the same-named outer parameter, but its miss runs the intrinsic,
    /// so <c>V</c> requires nothing and <c>F.V</c> is accepted outside any call of <c>F</c>.
    /// </summary>
    [Theory]
    [InlineData("intrinsicString", "string", null)]
    [InlineData("intrinsicInvoke", "Invoke", 0)]
    [InlineData("intrinsicArguments", "Arguments", null)]
    [InlineData("intrinsicAlgorithm", "Algorithm", 1)]
    public void AMissAnIntrinsicHandles_StoresItsFallbackAndCountsNothing(string name, string member, int? arguments)
    {
        var root = SourceProvenance.ParseValid(Source(name)).Root;
        var edge = Edge(Member(root, "F", "V"));
        AssertEdge(edge, member, $"param {member}", arguments, LexicalFallbackSelection.Always);
        Assert.False(edge.LexicalFallbackMayBeSelected());
        AssertRequires(Member(root, "F", "V"));
        AssertRequires(Member(root, "F"));
    }

    /// <summary>
    /// The public results of the same four programs, types included. The last one's <c>9</c> is its written argument, not
    /// the <c>7</c> that <c>R</c> retained.
    /// </summary>
    [Fact]
    public void AMissAnIntrinsicHandles_RunsOutsideTheOwner()
    {
        Assert.Equal(new Result.Str("1"), RunValue("intrinsicString"));
        Assert.Equal(new Result.Atom(7), RunValue("intrinsicInvoke"));
        Assert.Equal(new Result.Atom(7), RunValue("intrinsicArguments"));
        Assert.Equal(new Result.Atom(9), RunValue("intrinsicAlgorithm"));
    }

    /// <summary>
    /// A PATH THAT STOPS BEFORE ANY EXTENSION. <c>Fam</c> declares the member only inside its clause, so the step is
    /// refused there: neither that edge nor the one above it can reach the outer <c>Q</c>, which reads <c>x</c>. <c>P</c>
    /// requires nothing, the one refusal is the branch-only step, and both edges of the chain keep their bindings.
    /// </summary>
    [Fact]
    public void ABranchOnlyStep_AndAnEdgeAboveIt_CountNoFallback()
    {
        var branchOnly = Root("branchOnlyMember");
        AssertEdge(Edge(Member(branchOnly, "G", "P")), "Q", "resolve Q", null, LexicalFallbackSelection.Never);

        var failed = Root("failedReceiver");
        var above = Edge(Member(failed, "G", "P"));
        AssertEdge(above, "Q", "resolve Q", null, LexicalFallbackSelection.Never);
        AssertEdge(Assert.IsType<Expr.DotCall>(above.Target), "Hidden", "resolve Hidden", null, LexicalFallbackSelection.Never);

        foreach (var root in new[] { branchOnly, failed })
        {
            AssertRequires(Member(root, "G"));
            AssertRequires(Member(root, "G", "Q"), ("x", 0));
            AssertRequires(Member(root, "G", "P"));
        }

        AssertRefusals("branchOnlyMember", BranchOnly(7, 16, 21, "Q", "Fam"));
        AssertRefusals("failedReceiver", BranchOnly(7, 16, 26, "Hidden", "Fam"));
    }

    /// <summary>
    /// THE CONTROL: <c>1.Q</c> is the call <c>Q(1)</c>, so <c>P</c> requires what <c>Q</c> requires and the one refusal is
    /// the read of <c>G.P</c>.
    /// </summary>
    [Fact]
    public void AReachableExtension_CountsItsFallback()
    {
        var root = Root("genuineExtension");
        var edge = Edge(Member(root, "G", "P"));
        AssertEdge(edge, "Q", "resolve Q", null, LexicalFallbackSelection.Always);
        Assert.True(edge.LexicalFallbackMayBeSelected());
        AssertRequires(Member(root, "G", "Q"), ("x", 0));
        AssertRequires(Member(root, "G", "P"), ("x", 0));
        AssertRefusals("genuineExtension", Needs(10, 1, 4, "P", "G", "x"));
    }

    /// <summary>
    /// ONE RECEIVER, FIVE NAMES. A number misses every member. Of the five stored outer parameters only the ordinary
    /// name <c>ext</c> is reachable, written directly or inside a list. Whether a number can execute the intrinsic is a
    /// different question: <c>5.Algorithm</c> fails when it runs and still requires nothing.
    /// </summary>
    [Fact]
    public void ANumericReceiver_CountsOnlyAnOrdinaryExtension()
    {
        var root = SourceProvenance.ParseValid(Source("numericReceivers")).Root;
        (string Suffix, string Member)[] names =
            [("String", "string"), ("Invoke", "Invoke"), ("Arguments", "Arguments"), ("Algorithm", "Algorithm"), ("Ext", "ext")];
        foreach (var (suffix, member) in names)
        {
            foreach (var place in new[] { "On", "In" })
            {
                var property = Member(root, "F", place + suffix);
                AssertEdge(Edge(property), member, $"param {member}", null, LexicalFallbackSelection.Always);
                AssertRequires(property, member == "ext" ? [("ext", 0)] : []);
            }
        }

        Assert.Equal(new Result.Atom(0), RunValue("numericReceivers"));

        AssertRequires(Member(SourceProvenance.ParseValid(Source("intrinsicTypeError")).Root, "F", "V"));
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(Source("intrinsicTypeError"))).Errors);
        Assert.Equal(KatLangErrorCode.TypeMismatch, error.Code);
        Assert.Equal(new SourceSpan(2, 16, 2, 27), error.Span);
    }

    /// <summary>
    /// RECEIVERS THE PRELUDE DECLARES. Neither the builtin <c>count</c> nor the namespace <c>Math</c> declares <c>Q</c> or
    /// <c>string</c>, so every edge misses: the extension counts <c>Q</c>, and the intrinsic counts nothing.
    /// </summary>
    [Fact]
    public void AReceiverThePreludeDeclares_CountsOnlyAnOrdinaryExtension()
    {
        var root = SourceProvenance.ParseValid(Source("preludeReceivers")).Root;
        foreach (var (reader, member) in new[] { ("Extension", "Q"), ("Intrinsic", "string"), ("Missing", "Q"), ("Text", "string") })
        {
            var property = Member(root, "F", reader);
            AssertEdge(Edge(property), member, $"param {member}", null, LexicalFallbackSelection.Always);
            AssertRequires(property, member == "Q" ? [("Q", 0)] : []);
        }

        Assert.Equal(new Result.Atom(0), RunValue("preludeReceivers"));
    }

    /// <summary>
    /// THE RECEIVER AND THE WRITTEN ARGUMENTS COUNT ON EVERY ROUTE. <c>string.string</c> reads its receiver, the parameter
    /// <c>string</c>, and <c>R.Algorithm(y)</c> its argument <c>y</c> alone. On a stopped path the written argument still
    /// counts, and an absent or empty argument list adds nothing.
    /// </summary>
    [Fact]
    public void TheReceiverAndTheWrittenArguments_AlwaysCount()
    {
        var kept = SourceProvenance.ParseValid(Source("receiverAndArgument")).Root;
        AssertRequires(Member(kept, "F", "Receiver"), ("string", 0));
        AssertRequires(Member(kept, "F", "Argument"), ("y", 0));
        Assert.Equal("S['3', 9]", SemanticExplorerHarness.Neutral(RunValue("receiverAndArgument")));

        var stopped = Root("stoppedPathArguments");
        (string Member, int? Arguments)[] rows =
            [("Absent", null), ("Empty", 0), ("Written", 1), ("Above", null), ("AboveEmpty", 0), ("AboveWritten", 1)];
        foreach (var (member, arguments) in rows)
        {
            var property = Member(stopped, "G", member);
            AssertEdge(Edge(property), "Q", "resolve Q", arguments, LexicalFallbackSelection.Never);
            AssertRequires(property, arguments == 1 ? [("y", 0)] : []);
        }

        // `G.Absent` is accepted and `G.Written` is not: the argument is the only requirement.
        AssertRefusals("stoppedPathArguments", BranchOnly(8, 21, 26, "Q", "Fam"), BranchOnly(9, 20, 27, "Q", "Fam"),
            BranchOnly(10, 22, 30, "Q", "Fam"), BranchOnly(11, 20, 30, "Hidden", "Fam"), BranchOnly(12, 25, 35, "Hidden", "Fam"),
            BranchOnly(13, 27, 37, "Hidden", "Fam"), Needs(16, 11, 20, "Written", "G", "y"));
    }

    /// <summary>
    /// CERTAIN AND POSSIBLE EXTENSIONS. The number <c>1</c> certainly misses <c>g</c> and the parameter <c>obj</c> may:
    /// both count <c>g</c>. The same undecided receiver never reaches a lexical <c>string</c>: that miss is the intrinsic's.
    /// An ordinary call and the fluent spread form (DOT-07) are no dot edges and count the name they call.
    /// </summary>
    [Fact]
    public void CertainAndPossibleExtensions_CountTheirFallback()
    {
        var root = SourceProvenance.ParseValid(Source("extensionReceivers")).Root;
        AssertEdge(Edge(Member(root, "F", "Certain")), "g", "param g", null, LexicalFallbackSelection.Always);
        AssertEdge(Edge(Member(root, "F", "Possible")), "g", "param g", null, LexicalFallbackSelection.Conditional);
        AssertEdge(Edge(Member(root, "F", "Text")), "string", "param string", null, LexicalFallbackSelection.Conditional);
        AssertRequires(Member(root, "F", "Certain"), ("g", 0));
        AssertRequires(Member(root, "F", "Possible"), ("g", 0), ("obj", 0));
        AssertRequires(Member(root, "F", "Text"), ("obj", 0));
        Assert.Equal("S[11, 15, '5']", SemanticExplorerHarness.Neutral(RunValue("extensionReceivers")));

        var lexical = SourceProvenance.ParseValid(Source("lexicalRoutes")).Root;
        AssertRequires(Member(lexical, "F", "Call"), ("string", 0));
        AssertRequires(Member(lexical, "F", "Fluent"), ("string", 0));
        Assert.Equal("S[11, 11]", SemanticExplorerHarness.Neutral(RunValue("lexicalRoutes")));
    }

    /// <summary>
    /// A DECLARED MEMBER WINS WHATEVER ITS NAME, and is the whole selection: the four intrinsic spellings read
    /// <c>Box</c>'s members, and <c>Outer.A</c>, which can never be read from <c>F</c>, is refused there without trying the
    /// parameter <c>A</c>.
    /// </summary>
    [Fact]
    public void ADeclaredMember_CountsNoFallback_EvenWhenItsAccessCheckFails()
    {
        var declared = SourceProvenance.ParseValid(Source("declaredIntrinsicNames")).Root;
        foreach (var (reader, member) in new[] { ("S", "string"), ("I", "Invoke"), ("R", "Arguments"), ("L", "Algorithm") })
        {
            var property = Member(declared, "F", reader);
            AssertEdge(Edge(property), member, $"param {member}", null, LexicalFallbackSelection.Never);
            AssertRequires(property);
        }

        Assert.Equal("S[5, 6, 7, 8]", SemanticExplorerHarness.Neutral(RunValue("declaredIntrinsicNames")));

        var inaccessible = Root("inaccessibleMember");
        AssertEdge(Edge(Member(inaccessible, "F", "V")), "A", "param A", null, LexicalFallbackSelection.Never);
        AssertRequires(Member(inaccessible, "Outer", "A"), ("p", 0));
        AssertRequires(Member(inaccessible, "F", "V"));
        AssertRefusals("inaccessibleMember", Needs(6, 16, 23, "A", "Outer", "p"));
    }

    /// <summary>
    /// AN ACCESS CHECK CHANGES NO ROUTE. <c>Outer.A</c> can never be read from <c>G</c>, but the check is made after
    /// selection (K1-08). The edge above it therefore still counts <c>Q</c>, unlike an edge above a branch-only step, and
    /// both reads are refused. The Lean judgment gives the same answer.
    /// </summary>
    [Fact]
    public void AnAccessCheckThatCanNeverPass_ChangesNoRouteAboveIt()
    {
        var root = Root("impossibleCheck");
        var above = Edge(Member(root, "G", "P"));
        AssertEdge(above, "Q", "resolve Q", null, LexicalFallbackSelection.Always);
        AssertEdge(Assert.IsType<Expr.DotCall>(above.Target), "A", "resolve A", null, LexicalFallbackSelection.Never);
        AssertRequires(Member(root, "Outer", "A"), ("p", 0));
        AssertRequires(Member(root, "G", "P"), ("x", 0));
        AssertRefusals("impossibleCheck", Needs(7, 16, 23, "A", "Outer", "p"), Needs(10, 1, 4, "P", "G", "x"));
    }

    /// <summary>
    /// THE ROUTE DECIDES ONCE, AND READERS INHERIT THE RESULT. <c>Blocked</c> and <c>Reached</c> name the same outer
    /// <c>Q</c>. Through a sibling and through a member of <c>Box</c>, only the readers of <c>Reached</c> require <c>x</c>,
    /// each at its own depth.
    /// </summary>
    [Fact]
    public void ReadersOfAnEdge_InheritExactlyWhatItsRouteCounts()
    {
        var root = Root("propagatedRoutes");
        foreach (var member in new[] { "Blocked", "BlockedSibling", "BlockedFar" })
            AssertRequires(Member(root, "G", member));
        foreach (var member in new[] { "Q", "Reached", "ReachedSibling", "ReachedFar" })
            AssertRequires(Member(root, "G", member), ("x", 0));
        AssertRequires(Member(root, "G", "Box", "Stopped"));
        AssertRequires(Member(root, "G", "Box", "Taken"), ("x", 1));
        AssertRequires(Member(root, "G", "Box"));
        AssertRefusals("propagatedRoutes", BranchOnly(12, 22, 27, "Q", "Fam"), Needs(20, 15, 27, "ReachedFar", "G", "x"));
    }

    /// <summary>
    /// WHAT WAS ALREADY COUNTED STAYS. A path checks <c>Lib.Sub</c>, which requires <c>y</c>, before it stops, and an open
    /// of <c>Lib.Sub</c> is walked to find <c>Fam</c>: every reader requires <c>y</c> and never <c>x</c>. A reachable
    /// fallback counts in a branch no run takes, an unreachable one does not. A reference keeps its target's stop, while
    /// a property whose value is the stopped read (<c>R</c>, <c>L</c>) is an ordinary receiver with a reachable extension.
    /// </summary>
    [Fact]
    public void EarlierChecks_UntakenBranches_AndReferences_KeepTheirRequirements()
    {
        var prefixes = Root("chargedPrefixes");
        AssertRequires(Member(prefixes, "G", "Lib", "Sub"), ("y", 1));
        foreach (var member in new[] { "Path", "PathAbove", "Opened", "OpenedAbove" })
            AssertRequires(Member(prefixes, "G", member), ("y", 0));

        var untaken = Root("untakenRoutes");
        AssertRequires(Member(untaken, "F", "Extension"), ("ext", 0));
        AssertRequires(Member(untaken, "F", "Intrinsic"));
        AssertRequires(Member(untaken, "F", "BranchOnly"));

        var references = Root("referenceBoundary");
        AssertRequires(Member(references, "G", "Through"));
        AssertRequires(Member(references, "G", "Boundary"), ("x", 0));
        AssertRequires(Member(references, "G", "Link"), ("x", 0));
    }

    /// <summary>
    /// THE OTHER STATIC FAILURE OF A RECEIVER: two providers of one open level offer the head <c>X</c>. The program is
    /// refused at each written <c>X</c>, and no edge above it counts a fallback. The written argument <c>y</c> still counts.
    /// </summary>
    [Fact]
    public void AnAmbiguousOpenedHead_CountsNoFallbackAboveIt()
    {
        const string source = """
            A = {
                public X = 1
                0
            }
            B = {
                public X = 2
                0
            }
            G(Q, string, y) = {
                open A, B
                public Above = X.Q + 0
                public Text = X.string
                public Argument = X.Q(y) + 0
                0
            }
            G(1, 2, 3)
            """;
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        Assert.Equal([DiagnosticCode.AmbiguousOpen, DiagnosticCode.AmbiguousOpen, DiagnosticCode.AmbiguousOpen],
            parsed.Diagnostics.Select(static diagnostic => diagnostic.Code));
        AssertEdge(Edge(Member(parsed.Root, "G", "Above")), "Q", "param Q", null, LexicalFallbackSelection.Never);
        AssertRequires(Member(parsed.Root, "G", "Above"));
        AssertRequires(Member(parsed.Root, "G", "Text"));
        AssertRequires(Member(parsed.Root, "G", "Argument"), ("y", 0));
        AssertLeanContains($"def ambiguousHead : Expr :=\n  {LeanAstEncoder.EncodeProgram(parsed.Root)}\n");
    }

    /// <summary>
    /// A LOADED CLAUSE, provisional and published. While the module is pending, <c>M.V</c> misses, and either way the
    /// <c>string</c> edge above it is the intrinsic's: <c>H</c> requires nothing and <c>E</c> requires <c>G</c>'s <c>ext</c>.
    /// </summary>
    [Fact]
    public async Task AMaterializedClause_CountsOnlyItsReachableFallback()
    {
        const string source = """
            G(string, ext) = {
                F(0) = 0
                F(n) = {
                    M = load('https://modules.example/value.kat')
                    public H = M.V.string
                    public E = M.V.ext
                    H
                }
                F(1)
            }
            G(2, 3)
            """;
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => ValueTask.FromResult("public V = 4\n"),
        };
        var initial = (await SourceProvenance.ParseValidAsync(source, options)).Root;
        AssertRequires(Member(initial, "G", "F"));
        AssertLeanContains($"def loadedRoutesRoot : ExposureUnit :=\n  {LeanAstEncoder.EncodeProvisionalExposureUnit(initial)}\n");

        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        Assert.Equal(new Result.Str("4"), success.Value);
        var family = Assert.IsType<Algorithm.Conditional>(Member(success.Root, "G", "F").Value);
        var region = Assert.IsType<DeferredModuleRegion>(family.Branches[1].Body.DeferredRegion);
        Assert.True(region.TryGetMaterialized(out var published));
        AssertRequires(Member(published, "H"));
        AssertRequires(Member(published, "E"), ("ext", 2));
        AssertLeanContains($"def loadedRoutesBody : Algorithm :=\n  {LeanAstEncoder.EncodeAlgorithm(published)}\n");
    }
}
