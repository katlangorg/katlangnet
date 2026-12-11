using System.Globalization;
using System.Numerics;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// Direct golden tests of <see cref="LeanAstEncoder"/>. Both differential
/// corpora now DERIVE their Lean programs through the encoder, so the encoder
/// itself is the fidelity-bearing artifact: every expected string here is a
/// manually reviewed constant (never produced by the encoder at authoring
/// time), organized around the semantics-bearing metadata whose silent loss
/// was the Track 9 failure mode — parameter shape, exposure, opens, patterns,
/// elaboration-produced structure — plus the fail-loud contract for
/// everything the encoder deliberately does not model.
/// </summary>
public class LeanAstEncoderTests
{
    // Q-47: a collecting clause binder is Lean's `.bind name true` wherever it stands. The encoder
    // never drops the kind (the fixed `.bind "xs"` would be a different pattern) and never decides
    // validity: Lean's own validation refuses a collector directly among a family's arguments.
    [Theory]
    [InlineData("bare", ".bind \"xs\" true")]
    [InlineData("sequence", ".sequenceValue [.bind \"x\", .bind \"xs\" true]")]
    [InlineData("list", ".listValue [.bind \"xs\" true]")]
    [InlineData("nested", ".sequenceValue [.listValue [.bind \"x\", .sequenceValue [.litInt 0, .bind \"xs\" true]]]")]
    public void CollectingClauseBinder_KeepsItsKind(string shape, string expected)
    {
        var collecting = new Pattern.Bind("xs") { ParameterKind = ParameterKind.Collecting };
        Pattern pattern = shape switch
        {
            "bare" => collecting,
            "sequence" => new Pattern.SequenceValue([new Pattern.Bind("x"), collecting]),
            "list" => new Pattern.ListValue([collecting]),
            "nested" => new Pattern.SequenceValue([new Pattern.ListValue(
                [new Pattern.Bind("x"), new Pattern.SequenceValue([new Pattern.LitInt(0), collecting])])]),
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        Assert.Equal(expected, LeanAstEncoder.EncodePattern(pattern));
        Assert.NotEqual(
            LeanAstEncoder.EncodePattern(new Pattern.ListValue([new Pattern.Bind("xs")])),
            LeanAstEncoder.EncodePattern(new Pattern.ListValue([collecting])));
    }

    private static string EncodeSource(string source)
        => LeanAstEncoder.EncodeProgram(SourceProvenance.ParseValid(source).Root);

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void SharedDeclarations_CopyViewsUseTheDeclarationToken(bool conditional)
    {
        Algorithm first = conditional
            ? new Algorithm.Conditional(null, [], [])
            : new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var copy = first with { };
        Algorithm fresh = conditional
            ? new Algorithm.Conditional(null, first.Opens, first.Branches)
            : new Algorithm.User(null, first.ParameterPatterns, first.Opens, first.Properties, first.Output);
        static Expr Pair(Algorithm a, Algorithm b) => new Expr.Capture([new Expr.AlgorithmExpr(a), new Expr.AlgorithmExpr(b)]);
        var body = conditional ? "(.conditional none [] [])" : "(alg [] [] [] [.num 1])";
        var shared = $"(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) {body}))";
        var distinct = $"(.algorithmExpr {body})";

        Assert.NotSame(first, copy);
        Assert.Same(first.Declaration, copy.Declaration);
        Assert.Equal($"(.capture [{shared}, {shared}])", LeanAstEncoder.EncodeExpr(Pair(first, copy)));
        Assert.Equal($"(.capture [{distinct}, {distinct}])", LeanAstEncoder.EncodeExpr(Pair(first, fresh)));
    }

    [Fact]
    public void SharedDeclarations_PreserveIdentityWithoutMergingDistinctOwners()
    {
        var member = new Property("A", new Algorithm.User(null, [], [], [], [new Expr.Num(4)]));
        var box = new Algorithm.User(null, [], [], [member], []);
        var otherBox = new Algorithm.User(null, [], [], [member], []);
        static Expr Pair(Algorithm first, Algorithm second) => new Expr.Capture(
            [new Expr.AlgorithmExpr(first), new Expr.AlgorithmExpr(second)]);

        const string value = "(Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 4]))";
        const string box0 = "(.algorithmExpr (alg [] [] [{ (privateProp \"A\" " + value + ") with identity := some (.shared 0) }] []))";
        const string box1 = "(.algorithmExpr (alg [] [] [{ (privateProp \"A\" " + value + ") with identity := some (.shared 1) }] []))";
        const string sharedBox = "(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 1)) (alg [] [] [{ (privateProp \"A\" " + value + ") with identity := some (.shared 0) }] [])))";
        Assert.Equal($"(.capture [{sharedBox}, {sharedBox}])", LeanAstEncoder.EncodeExpr(Pair(box, box)));
        Assert.Equal($"(.capture [{box0}, {box1}])", LeanAstEncoder.EncodeExpr(Pair(box, otherBox)));
    }

    [Fact]
    public void LoadedModuleRoot_IsOneModuleDeclaration_WiredWithoutAnEnclosingScope()
    {
        // Q-31 H-P + Q-32 I-U: a loaded module root carries the `.module` mark (Lean wires it at the
        // chain's root level), its members are encoded under NO enclosing scope wherever it is held,
        // so two holders of the one module encode the same member identities.
        var member = new Property("X", new Algorithm.User(null, [], [], [], [new Expr.Num(5)]), IsPublic: true);
        var module = new Algorithm.User(null, [], [], [member], []) { IsModuleElaborated = true };
        var root = new Algorithm.User(
            null, [], [],
            [new Property("A", module), new Property("B", module)],
            [new Expr.DotCall(new Expr.Resolve("A"), "X", null)]);

        const string value = "(Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 5]))";
        const string moduleEncoding = "(Algorithm.withDeclarationId (some (.module 1)) (alg [] [] [{ (publicProp \"X\" " + value + ") with identity := some (.shared 0) }] []))";
        Assert.Equal(
            ".algorithmExpr (alg [] [] [privateProp \"A\" " + moduleEncoding + ", privateProp \"B\" " + moduleEncoding + "] [(.dotCall (.resolve \"A\") \"X\" none)])",
            LeanAstEncoder.EncodeProgram(root));

        // The same body as an ordinary (written) declaration shared by two holders is `.shared`.
        var written = module with { IsModuleElaborated = false };
        Assert.DoesNotContain("(.module ", LeanAstEncoder.EncodeProgram(root with
        {
            Properties = [new Property("A", written), new Property("B", written)],
        }), StringComparison.Ordinal);
    }

    // ----- parameter channel: the three constructor spellings -----------------

    // THE ONE DECLARATION RULE: two declarations are two declaring scopes whatever lists they share, and a copy of one
    // declaration whose opens list is built again alike is that declaration. The shared block's member P is one binding
    // under each declaring scope, so Lean receives one property identity for P per scope C# keys apart.
    [Theory]
    [InlineData("fresh list", false)]
    [InlineData("shared list", false)]
    [InlineData("copy", true)]
    public void SharedDeclarations_IncludeAncestorDeclarationIdentity(string right, bool oneDeclaration)
    {
        var member = new Property("P", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]));
        var shared = new Algorithm.User(null, [], [], [member], [new Expr.Resolve("P")]);
        IReadOnlyList<Expr> opens = [new Expr.Resolve("Lib")];
        var left = new Algorithm.User(null, [], opens, [], [new Expr.AlgorithmExpr(shared)]);
        var other = right switch
        {
            "fresh list" => new Algorithm.User(null, [], [new Expr.Resolve("Lib")], [], [new Expr.AlgorithmExpr(shared)]),
            "shared list" => new Algorithm.User(null, [], opens, [], [new Expr.AlgorithmExpr(shared)]),
            _ => left with { Opens = [new Expr.Resolve("Lib")] },
        };
        var root = new Algorithm.User(null, [], [],
            [new Property("Lib", new Algorithm.User(null, [], [], [], []))],
            [new Expr.AlgorithmExpr(left), new Expr.AlgorithmExpr(other)]);

        var encoded = LeanAstEncoder.EncodeProgram(root);
        var memberIdentities = System.Text.RegularExpressions.Regex
            .Matches(encoded, @"\{ \(privateProp ""P"" .*?\) with identity := some \(\.shared (\d+)\) \}")
            .Select(static match => match.Groups[1].Value)
            .ToArray();
        Assert.Equal(2, memberIdentities.Length);
        Assert.Equal(oneDeclaration ? 1 : 2, memberIdentities.Distinct().Count());

        var cache = new RunScopedZeroArgPropertyResultCache();
        Assert.False(Evaluator.Run(new Expr.AlgorithmExpr(root), cache).IsError);
        Assert.Equal(oneDeclaration ? 1 : 2, cache.GetSnapshot().Stores);
    }

    [Fact]
    public void SharedInlineOpenProvider_UsesGlobalScopeIdentity()
    {
        var shared = new Algorithm.User(null, [], [],
            [new Property("P", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), IsPublic: true)], []);
        Algorithm Owner(int number) => new Algorithm.User(null, [], [new Expr.AlgorithmExpr(shared)],
            [new Property("Other", new Algorithm.User(null, [], [], [], [new Expr.Num(number)]))], [new Expr.Resolve("P")]);
        var root = new Algorithm.User(null, [], [], [], [new Expr.AlgorithmExpr(Owner(1)), new Expr.AlgorithmExpr(Owner(2))]);
        var encoded = LeanAstEncoder.EncodeProgram(root);
        Assert.Equal(2, encoded.Split("identity := some (.shared 0)").Length - 1);
        Assert.DoesNotContain("identity := some (.shared 1)", encoded);
        var cache = new RunScopedZeroArgPropertyResultCache();
        Assert.False(Evaluator.Run(new Expr.AlgorithmExpr(root), cache).IsError);
        Assert.Equal(1, cache.GetSnapshot().Stores);
    }

    [Fact]
    public void FixedParameters_EncodeAsPlainAlg()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"F\" (alg [\"a\", \"b\"] [] [] [(.binary .add (.param \"a\") (.param \"b\"))])] "
            + "[(.call (.resolve \"F\") [.num 1, .num 2])])",
            EncodeSource("F(a, b) = a + b\nF(1, 2)"));
    }

    [Fact]
    public void CollectingParameter_EncodesAsAlgWithParameters()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"F\" (algWithParameters [{ name := \"a\", kind := .collecting }] [] [] [.param \"a\"])] "
            + "[(.call (.resolve \"F\") [.num 1, .num 2])])",
            EncodeSource("F(*a) = a\nF(1, 2)"));
    }

    [Fact]
    public void MixedCollectingParameterList_PreservesPositionAndKinds()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"F\" (algWithParameters [{ name := \"h\" }, { name := \"t\", kind := .collecting }, "
            + "{ name := \"z\" }] [] [] [.param \"t\"])] "
            + "[(.call (.resolve \"F\") [.num 1, .num 2, .num 3])])",
            EncodeSource("F(h, *t, z) = t\nF(1, 2, 3)"));
    }

    [Fact]
    public void CollectingParameter_PreservesFrontAndEndPositions()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] [privateProp \"F\" (algWithParameters "
            + "[{ name := \"head\", kind := .collecting }, { name := \"last\" }] [] [] [.param \"head\"])] "
            + "[(.call (.resolve \"F\") [.num 1, .num 2])])",
            EncodeSource("F(*head, last) = head\nF(1, 2)"));

        Assert.Equal(
            ".algorithmExpr (alg [] [] [privateProp \"F\" (algWithParameters "
            + "[{ name := \"first\" }, { name := \"tail\", kind := .collecting }] [] [] [.param \"tail\"])] "
            + "[(.call (.resolve \"F\") [.num 1, .num 2])])",
            EncodeSource("F(first, *tail) = tail\nF(1, 2)"));
    }

    /// <summary>
    /// Pattern SHAPE is load-bearing: <c>F((x, y))</c> takes ONE sequence
    /// argument, a DIFFERENT program from flat <c>F(x, y)</c>, and the flattened
    /// parameter list cannot distinguish the two — the original Track 9
    /// erase-the-pattern failure mode.
    /// </summary>
    [Fact]
    public void SequenceValueParameterPattern_EncodesAsAlgWithParameterPatterns()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"PairSum\" (algWithParameterPatterns [.sequenceValue [.capture { name := \"x\" }, "
            + ".capture { name := \"y\" }]] [] [] [(.binary .add (.param \"x\") (.param \"y\"))])] "
            + "[(.call (.resolve \"PairSum\") [(.capture [.num 1, .num 2])])])",
            EncodeSource("PairSum((x, y)) = x + y\nPairSum((1, 2))"));
    }

    [Fact]
    public void NestedCollectingPattern_KeepsKindInsideThePattern()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"Collect\" (algWithParameterPatterns [.sequenceValue [.capture { name := \"h\" }, "
            + ".capture { name := \"t\", kind := .collecting }]] [] [] [.param \"t\"])] "
            + "[(.call (.resolve \"Collect\") [(.capture [.num 1, .num 2, .num 3])])])",
            EncodeSource("Collect((h, *t)) = t\nCollect((1, 2, 3))"));
    }

    [Fact]
    public void ParameterPatternShape_PreservesSingletonNestedMixedAndDuplicateCaptures()
    {
        static Algorithm.User AlgorithmWith(params ParameterPattern[] patterns) => new(
            Parent: null,
            ParameterPatterns: patterns,
            Opens: [],
            Properties: [],
            Output: [new Expr.Num(1)]);

        // A host-built one-item SEQUENCE pattern is encoded faithfully (both evaluators reject
        // it before evaluation: there is no one-item sequence value); the one-element LIST
        // pattern is the valid one-element structural shape.
        Assert.Equal(
            "(algWithParameterPatterns [.sequenceValue [.capture { name := \"x\" }]] [] [] [.num 1])",
            LeanAstEncoder.EncodeAlgorithm(AlgorithmWith(
                new SequenceValueParameterPattern([new CaptureParameterPattern("x")]))));
        Assert.Equal(
            "(algWithParameterPatterns [.listValue [.capture { name := \"x\" }]] [] [] [.num 1])",
            LeanAstEncoder.EncodeAlgorithm(AlgorithmWith(
                new ListValueParameterPattern([new CaptureParameterPattern("x")]))));
        Assert.Equal(
            "(algWithParameterPatterns [.sequenceValue [.listValue [.capture { name := \"x\" }, "
            + ".capture { name := \"r\", kind := .collecting }], .capture { name := \"y\" }]] [] [] [.num 1])",
            LeanAstEncoder.EncodeAlgorithm(AlgorithmWith(
                new SequenceValueParameterPattern(
                [
                    new ListValueParameterPattern(
                    [
                        new CaptureParameterPattern("x"),
                        new CaptureParameterPattern("r", Kind: ParameterKind.Collecting),
                    ]),
                    new CaptureParameterPattern("y"),
                ]))));

        Assert.Equal(
            "(algWithParameterPatterns [.capture { name := \"head\" }, .sequenceValue "
            + "[.sequenceValue [.capture { name := \"x\" }, .capture { name := \"middle\", kind := .collecting }], "
            + ".capture { name := \"tail\" }]] [] [] [.num 1])",
            LeanAstEncoder.EncodeAlgorithm(AlgorithmWith(
                new CaptureParameterPattern("head"),
                new SequenceValueParameterPattern(
                [
                    new SequenceValueParameterPattern(
                    [
                        new CaptureParameterPattern("x"),
                        new CaptureParameterPattern("middle", Kind: ParameterKind.Collecting),
                    ]),
                    new CaptureParameterPattern("tail"),
                ]))));

        Assert.Equal(
            "(alg [\"x\", \"x\"] [] [] [.num 1])",
            LeanAstEncoder.EncodeAlgorithm(AlgorithmWith(
                new CaptureParameterPattern("x"),
                new CaptureParameterPattern("x"))));
    }

    /// <summary>
    /// Assignment deconstruction encodes the REAL parser elaboration: the RHS
    /// hoisted into one synthesized shared property (<c>$deconstruct$N</c>) and
    /// one helper-call property per WRITTEN target — never a hand-simplified
    /// shape with invented names or omitted sibling targets.
    /// </summary>
    [Fact]
    public void AssignmentDeconstruction_EncodesTheRealElaboration()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] ["
            + "privateProp \"$deconstruct$0\" (alg [] [] [] [(.capture [.num 1, .num 2])]), "
            + "privateProp \"x\" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns "
            + "[.unpacking [.capture { name := \"x\" }, .capture { name := \"y\" }]] [] [] [.param \"x\"])) "
            + "[.resolve \"$deconstruct$0\"])]), "
            + "privateProp \"y\" (alg [] [] [] [(.call (.algorithmExpr (algWithParameterPatterns "
            + "[.unpacking [.capture { name := \"x\" }, .capture { name := \"y\" }]] [] [] [.param \"y\"])) "
            + "[.resolve \"$deconstruct$0\"])])"
            + "] [.resolve \"x\"])",
            EncodeSource("x, y = (1, 2)\nx"));
    }

    [Fact]
    public void MultipleDeconstructions_UseDeterministicDistinctGeneratedNames()
    {
        var encoded = EncodeSource("a, b = 1, 2\nc, d = 3, 4\na, d");

        Assert.Contains("privateProp \"$deconstruct$0\"", encoded, StringComparison.Ordinal);
        Assert.Contains("privateProp \"$deconstruct$1\"", encoded, StringComparison.Ordinal);
        Assert.Equal(1, encoded.Split("privateProp \"a\"", StringSplitOptions.None).Length - 1);
        Assert.Equal(1, encoded.Split("privateProp \"b\"", StringSplitOptions.None).Length - 1);
        Assert.Equal(1, encoded.Split("privateProp \"c\"", StringSplitOptions.None).Length - 1);
        Assert.Equal(1, encoded.Split("privateProp \"d\"", StringSplitOptions.None).Length - 1);
    }

    // ----- property metadata: visibility and exposure -------------------------

    [Fact]
    public void PropertyVisibilityAndExposure_AreEncodedDistinctly()
    {
        // `A = { X = 1 }` elaborates X as PRIVATE; `public` flips only the
        // visibility bit; a public member capturing an ancestor parameter is
        // public but NOT exported. All three must stay distinguishable.
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"A\" (alg [] [] [privateProp \"X\" (alg [] [] [] [.num 1])] [])] "
            + "[(.dotCall (.resolve \"A\") \"X\" none)])",
            EncodeSource("A = {\n    X = 1\n}\nA.X"));

        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"A\" (alg [] [] [publicProp \"X\" (alg [] [] [] [.num 1])] [])] "
            + "[(.dotCall (.resolve \"A\") \"X\" none)])",
            EncodeSource("A = {\n    public X = 1\n}\nA.X"));

        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"Lib\" (alg [\"p\"] [] [{ (publicLocalProp \"X\" (.localCapturedAncestorParams [\"p\"]) "
            + "(alg [] [] [] [(.binary .add (.param \"p\") (.num 1))])) with requiredOwnerDepths := some [(\"p\", some 0)] }] [.resolve \"X\"])] "
            + "[(.call (.resolve \"Lib\") [.num 7])])",
            EncodeSource("Lib(p) = {\n    public X = p + 1\n    X\n}\nLib(7)"));
    }

    // ----- conditional algorithms ---------------------------------------------

    [Fact]
    public void MultiClauseFamily_EncodesAsConditionalWithOrderedBranches()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] "
            + "[privateProp \"F\" (.conditional none [] "
            + "[⟨.litInt 0, (alg [] [] [] [.num 100])⟩, ⟨.bind \"n\", (alg [] [] [] [.param \"n\"])⟩])] "
            + "[(.call (.resolve \"F\") [.num 7])])",
            EncodeSource("F(0) = 100\nF(n) = n\nF(7)"));
    }

    [Fact]
    public void ElaboratedPropertyCollectionOrder_IsEncodedWithoutReconstruction()
    {
        // Clause-family properties are appended after plain properties by the
        // authoritative parser even when written first.
        Assert.Equal(
            ".algorithmExpr (alg [] [] [privateProp \"x\" (alg [] [] [] [.num 1]), "
            + "privateProp \"I\" (alg [\"a\"] [] [] [.param \"a\"])] "
            + "[(.call (.resolve \"I\") [.resolve \"x\"])])",
            EncodeSource("I(a) = a\nx = 1\nI(x)"));
    }

    // ----- expression forms added for corpus coverage -------------------------

    [Fact]
    public void IndexAndStringAndList_EncodeCanonically()
    {
        Assert.Equal(
            ".algorithmExpr (alg [] [] [privateProp \"x\" (alg [] [] [] [(.listLiteral [.num 1, .num 2])])] "
            + "[(.index (.resolve \"x\") [.num 0])])",
            EncodeSource("x = [1, 2]\nx[0]"));

        Assert.Equal(
            ".algorithmExpr (alg [] [] [] [(.comparison (.stringLiteral \"ab\") [{ op := .eq, operand := (.stringLiteral \"ab\") }])])",
            EncodeSource("'ab' == 'ab'"));
    }

    [Fact]
    public void InternalSequenceConstruct_EncodesFromTheConstructedAst()
    {
        // Internal node: no source form exists; the internal-node differential
        // cases derive their Lean text from the same hand-built AST.
        var node = new Expr.SequenceConstruct(new Expr.EmptySequence(0), new Expr.Num(1));
        Assert.Equal("(.sequenceConstruct (.emptySequence 0) (.num 1))", LeanAstEncoder.EncodeExpr(node));
    }

    [Fact]
    public void OpensEncodeInDeclaredOrder_IncludingDuplicates()
    {
        // Dedup is an EVALUATION rule (Lean resolveAllOpens), not an encoding
        // rule: the written duplicate target must survive encoding so both
        // sides decide dedup themselves — in an ordinary body ...
        Assert.Equal(
            ".algorithmExpr (alg [] [] ["
            + "privateProp \"Lib\" (alg [] [] [publicProp \"X\" (alg [] [] [] [.num 1])] []), "
            + "privateProp \"A\" (alg [] [.resolve \"Lib\", .resolve \"Lib\"] [] [(.binary .add (.resolve \"X\") (.num 0))])"
            + "] [.resolve \"A\"])",
            EncodeSource("Lib = {\n    public X = 1\n}\nA = {\n    open Lib, Lib\n    X + 0\n}\nA"));

        // ... and in a structural forwarding carrier (M4★: a lone reference row beside the body's own
        // open), which keeps its opens as written.
        Assert.Equal(
            ".algorithmExpr (alg [] [] ["
            + "privateProp \"Lib\" (alg [] [] [publicProp \"X\" (alg [] [] [] [.num 1])] []), "
            + "privateProp \"A\" (.alias none [.resolve \"Lib\", .resolve \"Lib\"] [] (.resolve \"X\") none false)"
            + "] [.resolve \"A\"])",
            EncodeSource("Lib = {\n    public X = 1\n}\nA = {\n    open Lib, Lib\n    X\n}\nA"));
    }

    // ----- fail-loud contract -------------------------------------------------

    [Fact]
    public void IntegerNumbers_WithPlainRendering_AreEncodedByValue_NotBySourceSpelling()
    {
        Assert.Equal(".algorithmExpr (alg [] [] [] [.num 1000])", EncodeSource("1e3"));
        Assert.Equal(
            ".num " + "1" + new string('0', 100),
            LeanAstEncoder.EncodeExpr(new Expr.Num(
                Decimal128.Parse("1e100", CultureInfo.InvariantCulture))));
        Assert.Equal(
            ".num (-42)",
            LeanAstEncoder.EncodeExpr(new Expr.Num(
                Decimal128.Parse("-42", CultureInfo.InvariantCulture))));
    }

    [Fact]
    public void InlineTickBuiltin_IsTheLeanBuiltinItself_AndEveryOtherBuiltinIsRefused()
    {
        // The ONE builtin the encoder admits (EXPORTED-DETACHED, November 2026): a host-built tree under a
        // raw host chain calls `tick()` as the builtin itself, the effect that counts evaluations of a
        // self-contained property. Manually reviewed golden: Lean `Algorithm.builtin .tickBuiltin`.
        var tick = new Expr.Call(new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick)), new OutputBundle([]));
        Assert.Equal("(.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) [])", LeanAstEncoder.EncodeExpr(tick));

        // One builtin OBJECT reached twice is still the constant term: a builtin carries no identity to share.
        var shared = new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.tick));
        var twice = new Expr.Binary(BinaryOp.Add, new Expr.Call(shared, new OutputBundle([])), new Expr.Call(shared, new OutputBundle([])));
        Assert.Equal(
            "(.binary .add (.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) []) (.call (.algorithmExpr (Algorithm.builtin .tickBuiltin)) []))",
            LeanAstEncoder.EncodeExpr(twice));

        var other = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(
            new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.@if))));
        Assert.Contains("'tick' only", other.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(LeanEncodingDomain.EvaluatorEvidence)]
    [InlineData(LeanEncodingDomain.SyntaxOnly)]
    public void UndefinedHostBuiltin_KeepsTheEncoderDiagnostic(LeanEncodingDomain domain)
    {
        var builtin = new Algorithm.Builtin((BuiltinId)(-1));
        var error = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(builtin, domain));
        Assert.Contains("'tick' only, not '-1'", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void NonIntegerNonFiniteAndNegativeZeroNumbers_AreRefusedNotApproximated()
    {
        // The Lean core models Int; a fractional literal must not silently
        // print as invalid (or rounded) Lean.
        var fractional = new Expr.Num(SourceProvenance.ParseValid("0.5").Root.Output[0] is Expr.Num n
            ? n.Value
            : throw new InvalidOperationException("expected a numeric literal"));
        var ex = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(fractional));
        Assert.Contains("0.5", ex.Message);

        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(
            new Expr.Num(Decimal128.Parse("0.1", CultureInfo.InvariantCulture))));
        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.PositiveInfinity)));
        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.NegativeInfinity)));
        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.NaN)));

        var negativeZero = Decimal128.Parse("-0", CultureInfo.InvariantCulture);
        var zero = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(negativeZero)));
        Assert.Contains("negative zero", zero.Message, StringComparison.OrdinalIgnoreCase);
    }

    [Fact]
    public void QuantumBearingIntegralNumbers_AreRefusedNotNormalizedToInt()
    {
        // K5-R6. `1.0` is integral (Decimal128.IsInteger is true), so the
        // integrality guard alone lets it through, but the runtime keeps its
        // quantum: `1.0 + 2.0` displays `3.0` in C# while the Lean Int program
        // `1 + 2` observes `3`. Encoding it as `.num 1` would turn a derived
        // differential case into a divergence fabricated by this encoder, so
        // the quantum-bearing value is refused exactly like negative zero,
        // and a corpus case that needs it must carry a LeanExclusionReason
        // (the Decimal128-only numeric tier).
        var ex = Assert.Throws<NotSupportedException>(() => EncodeSource("1.0 + 2.0"));
        Assert.Contains("'1.0'", ex.Message);
        Assert.Contains("quantum", ex.Message, StringComparison.OrdinalIgnoreCase);
        Assert.Contains("LeanExclusionReason", ex.Message);

        foreach (var spelling in new[] { "1.0", "10.0", "1.00", "0.0", "100e-2", "1.50e1" })
        {
            var value = Decimal128.Parse(spelling, NumberStyles.Float, CultureInfo.InvariantCulture);
            Assert.True(Decimal128.IsInteger(value), $"{spelling} is integral by value; only its quantum differs");
            var refused = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(value)));
            Assert.Contains($"'{value.ToString(CultureInfo.InvariantCulture)}'", refused.Message);
        }

        // A clause-head literal takes the same path.
        Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodePattern(
            new Pattern.LitInt(Decimal128.Parse("1.0", CultureInfo.InvariantCulture))));

        // Control: values with plain integer rendering keep encoding by value
        // whatever their source spelling.
        Assert.Equal(".algorithmExpr (alg [] [] [] [(.binary .add (.num 1) (.num 2))])", EncodeSource("1 + 2"));
        Assert.Equal(
            ".num 1000",
            LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.Parse("1e3", CultureInfo.InvariantCulture))));
        Assert.Equal(
            ".num 15",
            LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.Parse("1.5e1", CultureInfo.InvariantCulture))));
        Assert.Equal(".num 0", LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.Zero)));
    }

    [Theory]
    [InlineData("-1.0", "-1.0")]
    [InlineData("-10.00", "-10.00")]
    [InlineData("100e-2", "1.00")]
    [InlineData("1.50e1", "15.0")]
    [InlineData("0e-4", "0.0000")]
    [InlineData("999999999999999999999999999999999.0", "999999999999999999999999999999999.0")]
    [InlineData("1.0000000000000000000000000000000000", "1.000000000000000000000000000000000")]
    public void IntegralQuantumRefusal_UsesTheRepresentedValue_InExpressionsAndClauseHeads(string source, string display)
    {
        var value = Decimal128.Parse(source, CultureInfo.InvariantCulture);
        Assert.True(Decimal128.IsInteger(value));
        Assert.Equal(display, SemanticExplorerHarness.Neutral(new Result.Atom(value)));
        foreach (var encode in new Func<string>[]
        {
            () => LeanAstEncoder.EncodeExpr(new Expr.Num(value)),
            () => LeanAstEncoder.EncodePattern(new Pattern.LitInt(value)),
            () => EncodeSource(source),
            () => EncodeSource($"F({source}) = 7\nF(x) = 9\nF(1)"),
        })
        {
            var ex = Assert.Throws<NotSupportedException>(encode);
            Assert.Contains("quantum", ex.Message, StringComparison.OrdinalIgnoreCase);
            Assert.Contains("LeanExclusionReason", ex.Message);
        }
    }

    [Theory]
    [InlineData("-0")]
    [InlineData("-0.0")]
    [InlineData("-0e3")]
    [InlineData("-0e-6176")]
    public void NegativeZeroRefusal_PrecedesQuantumRefusal(string spelling)
    {
        var value = Decimal128.Parse(spelling, CultureInfo.InvariantCulture);
        Assert.True(value == Decimal128.Zero && Decimal128.IsNegative(value));
        var ex = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(value)));
        Assert.Contains("negative zero", ex.Message, StringComparison.OrdinalIgnoreCase);
        Assert.DoesNotContain("quantum-bearing", ex.Message);
    }

    // The one declaration rule compares a number written in an alias target or in an alias's own open target by its stored Decimal128
    // representation (owner decision of 2026-12-08, option 2); Lean compares the printed Int, which has one representation
    // per value. In those positions only the representation a number's digits parse to is encoded. Another representation
    // of an encodable value is refused, never normalized, and keeps its by-value encoding everywhere else.
    [Fact]
    public void AliasPositionNumbers_AreEncodedOnlyInTheRepresentationTheirDigitsParseTo()
    {
        static Decimal128 Literal(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);
        static string Bits(Decimal128 value)
            => System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(value).ToString("X32", CultureInfo.InvariantCulture);
        static Algorithm.User Level(Algorithm.Alias alias) => new(null, [], [], [new Property("A", alias)], [new Expr.Num(0)]);
        static Algorithm.Alias To(Expr target) => new(null, [], [], target);
        static Expr Fallback(Decimal128 value) => new Expr.DotCall(new Expr.Resolve("R"), "m") { LexicalFallback = new Expr.Num(value) };
        // A literal target, a static target's fallback, a runtime target's receiver, a nested call argument, and an own open target.
        static Algorithm.Alias[] Positions(Decimal128 value) =>
        [
            To(new Expr.Num(value)),
            To(Fallback(value)),
            To(new Expr.DotCall(new Expr.Num(value), "Algorithm")),
            To(new Expr.Call(new Expr.Resolve("F"), [new Expr.Binary(BinaryOp.Add, new Expr.Resolve("x"), new Expr.Num(value))])),
            new(null, [new Expr.Index(new Expr.Resolve("L"), [new Expr.Num(value)])], [], new Expr.Resolve("G")),
        ];

        // The representation the digits parse to: encoded by value in every position.
        foreach (var (text, encoded) in new[]
        {
            ("1", "1"), ("1000", "1000"), ("-42", "(-42)"), ("0", "0"), ("0001", "1"), ("1.5e1", "15"), ("1.000e3", "1000"),
        })
        {
            Assert.True(Bits(Literal(text)) == Bits(Literal(encoded.Trim('(', ')'))), text);
            foreach (var alias in Positions(Literal(text)))
                Assert.Contains($".num {encoded}", LeanAstEncoder.EncodeAlgorithm(Level(alias)), StringComparison.Ordinal);
        }

        // Another representation of an Int value: encoded by value outside alias positions, refused in each of them in
        // both domains, and encoded by value again inside a block written in the target, which is its declaration.
        foreach (var (text, encoded) in new[]
        {
            ("1e3", "1000"), ("10e2", "1000"), ("0e5", "0"), ("-1e1", "(-10)"), ("1.0e34", "1" + new string('0', 34)),
        })
        {
            var value = Literal(text);
            Assert.Equal($".num {encoded}", LeanAstEncoder.EncodeExpr(new Expr.Num(value)));
            foreach (var alias in Positions(value))
            {
                foreach (var domain in new[] { LeanEncodingDomain.EvaluatorEvidence, LeanEncodingDomain.SyntaxOnly })
                {
                    var refusal = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(Level(alias), domain));
                    Assert.Contains($"stored as 0x{Bits(value)} in an alias target", refusal.Message, StringComparison.Ordinal);
                    Assert.Contains("the one declaration rule", refusal.Message, StringComparison.Ordinal);
                }
            }
            var block = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [], [new Expr.Num(value)]));
            Assert.Contains($".num {encoded}", LeanAstEncoder.EncodeAlgorithm(Level(To(new Expr.DotCall(block, "m")))), StringComparison.Ordinal);
        }

        // Outside the Lean Int model the ordinary refusal applies in these positions too.
        foreach (var value in new[] { Literal("1.0"), Decimal128.NegativeZero, Decimal128.NaN, Decimal128.PositiveInfinity, Literal("0.5") })
        {
            foreach (var alias in Positions(value))
            {
                var refusal = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(Level(alias)));
                Assert.DoesNotContain("the one declaration rule", refusal.Message, StringComparison.Ordinal);
            }
        }

        // The exposure encoding prints all 128 bits, so it keeps the representations apart and refuses none of them.
        var exposure = LeanAstEncoder.EncodeExposureAgreement(Level(To(Fallback(Literal("1e3")))), "[]");
        Assert.Contains(System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(Literal("1e3")).ToString(CultureInfo.InvariantCulture),
            exposure, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(LeanEncodingDomain.EvaluatorEvidence)]
    [InlineData(LeanEncodingDomain.SyntaxOnly)]
    public void CopiedDeclarationRows_RequireParsedLiteralRepresentations(LeanEncodingDomain domain)
    {
        static OutputBundle Rows(string literal) =>
            [new Expr.Num(7), new Expr.ListLiteral([new Expr.Num(Decimal128.Parse(literal, CultureInfo.InvariantCulture))])];
        static Algorithm.User Root(Algorithm.User first, Algorithm.User second) =>
            new(null, [], [], [new Property("A", first), new Property("B", second)], [new Expr.Num(0)]);

        var first = new Algorithm.User(null, [], [], [], Rows("1000"));
        var different = first with { Output = Rows("1e3") };
        var refusal = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeProgram(Root(first, different), domain));
        Assert.Contains("in a copied declaration's output row", refusal.Message, StringComparison.Ordinal);

        Assert.Contains(".num 1000", LeanAstEncoder.EncodeProgram(Root(first, first with { Output = Rows("1.000e3") }), domain));
        Assert.Contains(".num 1000", LeanAstEncoder.EncodeProgram(Root(different, different), domain));
    }

    // The one declaration rule compares a clause family's branch patterns, and so their literal numbers, by stored Decimal128
    // representation (owner decision of 2026-12-08, option 4); Lean compares the printed patterns, where an Int has one
    // representation per value. In a branch pattern, at any depth, only the representation a number's digits parse to is
    // encoded: another representation is refused, never normalized. The static pattern encoding, which prints a head
    // outside any algorithm, keeps encoding it by value, and so does the exposure encoding.
    [Fact]
    public void ClauseLiteralPatterns_AreEncodedOnlyInTheRepresentationTheirDigitsParseTo()
    {
        static Decimal128 Literal(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);
        static string Bits(Decimal128 value)
            => System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(value).ToString("X32", CultureInfo.InvariantCulture);
        static Algorithm.User Row(Decimal128 value) => new(null, [], [], [], [new Expr.Num(value)]);
        static Algorithm.User Level(Pattern pattern) => new(null, [], [],
            [new Property("F", new Algorithm.Conditional(null, [], [new CondBranch(pattern, Row(1)), new CondBranch(new Pattern.Bind("n"), Row(0))]))],
            [new Expr.Num(0)]);
        // A literal head, and the same literal inside a sequence pattern and a list pattern.
        static Pattern[] Positions(Decimal128 value) =>
        [
            new Pattern.LitInt(value),
            new Pattern.SequenceValue([new Pattern.Bind("x"), new Pattern.LitInt(value)]),
            new Pattern.ListValue([new Pattern.LitInt(value), new Pattern.Bind("y")]),
        ];

        // The accepted control: the representation the digits parse to, encoded by value in every position.
        foreach (var (text, encoded) in new[] { ("1000", "1000"), ("-42", "(-42)"), ("0", "0"), ("0001", "1"), ("1.000e3", "1000") })
        {
            Assert.True(Bits(Literal(text)) == Bits(Literal(encoded.Trim('(', ')'))), text);
            foreach (var pattern in Positions(Literal(text)))
                Assert.Contains($".litInt {encoded}", LeanAstEncoder.EncodeAlgorithm(Level(pattern)), StringComparison.Ordinal);
        }

        // Another representation of an Int value: refused in each branch-pattern position in both domains, and still
        // encoded by value by the static pattern encoding.
        foreach (var (text, encoded) in new[]
        {
            ("1e3", "1000"), ("10e2", "1000"), ("0e5", "0"), ("-1e1", "(-10)"), ("1.0e34", "1" + new string('0', 34)),
        })
        {
            var value = Literal(text);
            Assert.Equal($".litInt {encoded}", LeanAstEncoder.EncodePattern(new Pattern.LitInt(value)));
            foreach (var pattern in Positions(value))
            {
                foreach (var domain in new[] { LeanEncodingDomain.EvaluatorEvidence, LeanEncodingDomain.SyntaxOnly })
                {
                    var refusal = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(Level(pattern), domain));
                    Assert.Contains($"stored as 0x{Bits(value)} in a clause family's literal pattern", refusal.Message, StringComparison.Ordinal);
                    Assert.Contains("the one declaration rule", refusal.Message, StringComparison.Ordinal);
                }
            }
        }

        // Outside the Lean Int model the ordinary refusal applies first.
        foreach (var value in new[] { Literal("1.0"), Decimal128.NegativeZero, Literal("0.5") })
        {
            var refusal = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(Level(new Pattern.LitInt(value))));
            Assert.DoesNotContain("one declaration rule", refusal.Message, StringComparison.Ordinal);
        }

        // The exposure encoding prints all 128 bits, so it keeps the representations apart and refuses none of them.
        var exposure = LeanAstEncoder.EncodeExposureAgreement(Level(new Pattern.LitInt(Literal("1e3"))), "[]");
        Assert.Contains(System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(Literal("1e3")).ToString(CultureInfo.InvariantCulture),
            exposure, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("fr-FR")]
    [InlineData("ar-SA")]
    public void NumericEncoding_IsInvariant_AndDoesNotRejectUnobservableSourceSpelling(string culture)
    {
        var original = CultureInfo.CurrentCulture;
        try
        {
            CultureInfo.CurrentCulture = CultureInfo.GetCultureInfo(culture);
            foreach (var (source, expected) in new[]
            {
                ("0001", "1"), ("0e3", "0"), ("1.000e3", "1000"),
                ("1.5e1", "15"), ("1.0e34", "1" + new string('0', 34)),
            })
            {
                var value = Decimal128.Parse(source, CultureInfo.InvariantCulture);
                Assert.Equal(expected, SemanticExplorerHarness.Neutral(new Result.Atom(value)));
                Assert.Equal($".num {expected}", LeanAstEncoder.EncodeExpr(new Expr.Num(value)));
                Assert.Equal($".litInt {expected}", LeanAstEncoder.EncodePattern(new Pattern.LitInt(value)));
                Assert.Equal($".algorithmExpr (alg [] [] [] [.num {expected}])", EncodeSource(source));
            }
            var ex = Assert.Throws<NotSupportedException>(() => EncodeSource("1.0"));
            Assert.Contains("'1.0'", ex.Message);
        }
        finally { CultureInfo.CurrentCulture = original; }
    }

    [Fact]
    public void NumericEncoding_CoversRangeBoundariesAndEvaluatedValues()
    {
        // Exact integral values at the precision and exponent boundaries still
        // render as digits on the pinned runtime; F0 must not round or truncate.
        foreach (var (value, digits) in new[]
        {
            (Decimal128.Parse("1e33", CultureInfo.InvariantCulture), "1" + new string('0', 33)),
            (Decimal128.Parse("1e34", CultureInfo.InvariantCulture), "1" + new string('0', 34)),
            (Decimal128.Parse("1e6144", CultureInfo.InvariantCulture), "1" + new string('0', 6144)),
            (Decimal128.MaxValue, new string('9', 34) + new string('0', 6111)),
        })
        {
            Assert.Equal(digits, SemanticExplorerHarness.Neutral(new Result.Atom(value)));
            Assert.Equal($".num {digits}", LeanAstEncoder.EncodeExpr(new Expr.Num(value)));
            Assert.Equal($".num (-{digits})", LeanAstEncoder.EncodeExpr(new Expr.Num(-value)));
        }

        // Subnormals are refused BEFORE F0 could round them to zero. Positive
        // underflowed zero is instead an integral value with visible quantum.
        var tiny = Assert.Throws<NotSupportedException>(() =>
            LeanAstEncoder.EncodeExpr(new Expr.Num(Decimal128.Epsilon)));
        Assert.Contains("non-integer or non-finite", tiny.Message);
        foreach (var source in new[] { "1e-6176 / 10", "0e-6176", "0.5 + 0.5", "-0.5 + -0.5" })
        {
            var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
            Assert.False(result.IsError);
            var atom = Assert.IsType<Result.Atom>(result.Value);
            Assert.True(Decimal128.IsInteger(atom.Value));
            var ex = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(new Expr.Num(atom.Value)));
            Assert.Contains("quantum", ex.Message);
        }
    }

    [Fact]
    public void StringEscaping_IsLeanFaithful_AndControlCharactersAreRefused()
    {
        Assert.Equal(
            ".stringLiteral \"say \\\"hi\\\" and a back\\\\slash\"",
            LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("say \"hi\" and a back\\slash")));
        // A line feed and a tab take Lean's own escapes (a written literal can hold a raw tab, a
        // host-built value either); every other control character — the carriage return
        // included — stays refused.
        Assert.Equal(".stringLiteral \"line\\nbreak\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("line\nbreak")));
        Assert.Equal(".stringLiteral \"a\\tb\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("a\tb")));

        Assert.Equal(".stringLiteral \"\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("")));
        Assert.Equal(".stringLiteral \"café\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("café")));
        Assert.Equal(".stringLiteral \"e\u0301\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("e\u0301")));
        Assert.Equal(".stringLiteral \"😺\"", LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("😺")));

        foreach (var control in new[] { '\r', '\u0000', '\u001f', '\u007f' })
        {
            var ex = Assert.Throws<NotSupportedException>(
                () => LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("a" + control + "b")));
            Assert.Contains($"U+{(int)control:X4}", ex.Message);
        }

        Assert.Throws<NotSupportedException>(
            () => LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("\uD800")));
        Assert.Throws<NotSupportedException>(
            () => LeanAstEncoder.EncodeExpr(new Expr.StringLiteral("\uDC00")));
    }

    [Fact]
    public void UnicodeAstNames_EncodeAsLeanStrings_IndependentlyOfCallableValidation()
    {
        var value = new Algorithm.User(null, [], [], [], [new Expr.Num(3)]);
        var root = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [],
            Opens: [],
            Properties: [new Property("π", value)],
            Output: [new Expr.Resolve("π")]);

        var encodedRoot = LeanAstEncoder.EncodeProgram(root);
        Assert.Contains("privateProp \"π\"", encodedRoot, StringComparison.Ordinal);
        Assert.Contains(".resolve \"π\"", encodedRoot, StringComparison.Ordinal);

        // Parameter names are representable by the same string field too. Lean's
        // ASCII-only callableParameterNameIsIdentifierLike becomes observable
        // only if evaluation reaches that validator; encoding itself is faithful.
        var callable = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [new CaptureParameterPattern("π")],
            Opens: [],
            Properties: [],
            Output: [new Expr.Param("π")]);
        Assert.Contains("(alg [\"π\"]", LeanAstEncoder.EncodeAlgorithm(callable), StringComparison.Ordinal);
    }

    /// <summary>
    /// Host-only state with no faithful Lean value is refused, each with its own precise reason. A
    /// representable pre-wired parent scope is NOT such state (HOST-DIFF-1; the goldens below).
    /// </summary>
    [Fact]
    public void HostOnlyFieldsWithoutAFaithfulLeanValue_AreRefused()
    {
        Assert.Contains("Nat", Assert.Throws<NotSupportedException>(() =>
            LeanAstEncoder.EncodeExpr(new Expr.EmptySequence(-1))).Message);

        static Algorithm.User WiredTo(ScopeCtx scope) => new(scope, [], [], [], [new Expr.Num(1)]);

        // An evaluator-created scope (internal owner, or an activation) is runtime state.
        var owner = new Algorithm.User(null, [], [], [], []);
        var owned = new ScopeCtx(null, [], []) { Owner = owner };
        Assert.Contains("evaluator-created ScopeCtx (owner User, activation none)",
            Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(WiredTo(owned))).Message);
        var activated = new ScopeCtx(null, [], [])
        {
            Activation = ParameterActivation.Capture(["n"], Evaluator.EvalCtx.Empty, [("n", new Result.Atom(1))]),
        };
        Assert.Contains("evaluator-created ScopeCtx (owner none, activation present)",
            Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(WiredTo(activated))).Message);
        // … at any depth of the chain, never encoded as an ownerless level.
        Assert.Contains("evaluator-created",
            Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(WiredTo(new ScopeCtx(owned, [], [])))).Message);

        // Native nodes and builtins stay outside the Lean model inside a host scope too.
        var native = new ScopeCtx(null, [], [new Property("N", new Algorithm.User(null, [], [], [], [new Expr.NativeCall("host:x", [])]))]);
        Assert.Contains("NativeCall", Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(WiredTo(native))).Message);
        var builtin = new ScopeCtx(null, [], [new Property("B", new Algorithm.Builtin(BuiltinId.@count))]);
        Assert.Contains("encodes the inline builtin 'tick' only, not 'count'", Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(WiredTo(builtin))).Message);
    }

    /// <summary>
    /// A cyclic host parent graph (through a caller-owned property list: the scope's property is
    /// pre-wired back to the scope) and an over-deep parent chain are refused by the evaluator's own
    /// structural preflight with a bounded error, before any recursive walk could overflow.
    /// </summary>
    [Fact]
    public void CyclicAndOverDeepHostParentGraphs_AreRefusedBoundedly()
    {
        var properties = new List<Property>();
        var scope = new ScopeCtx(null, [], properties);
        properties.Add(new Property("P", new Algorithm.User(scope, [], [], [], [new Expr.Num(1)])));
        var cyclic = new Algorithm.User(scope, [], [], [], [new Expr.Resolve("P")]);
        Assert.Contains("CycleDetected", Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(cyclic)).Message);

        ScopeCtx? chain = null;
        for (var i = 0; i < EvaluationLimits.MaxSupportedAstDepth + 10; i++)
            chain = new ScopeCtx(chain, [], []);
        var deep = new Algorithm.User(chain, [], [], [], [new Expr.Num(1)]);
        Assert.Contains("DepthExceeded", Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(deep)).Message);

        // The evaluator refuses both graphs too: the encoder admits exactly what it admits.
        Assert.True(Evaluator.Run(new Expr.AlgorithmExpr(cyclic)).IsError);
        Assert.True(Evaluator.Run(new Expr.AlgorithmExpr(deep)).IsError);
    }

    // ── The modeled domain: deferred module regions (LeanEncodingDomain) ────────────────────────

    /// <summary>The module differential corpus's own fixture with the given id, parsed cleanly through its library.</summary>
    private static async Task<Algorithm.User> ParseModuleFixture(string id)
    {
        var fixture = ModuleDifferentialCorpus.Cases.Single(c => c.Id == id);
        return (await SourceProvenance.ParseValidAsync(fixture.Source, ModuleDifferentialCorpus.Server().Options())).Root;
    }

    private static AstStructuralPreflight.AdmittedProgramFacts AdmissionFacts(object root)
    {
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(root, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts));
        return facts;
    }

    private static void AssertRefusedAsEvaluatorEvidence(Func<string> encode)
        => Assert.Equal(LeanAstEncoding.DeferredRegionRefusal, Assert.Throws<NotSupportedException>(encode).Message);

    /// <summary>
    /// The admitted deferred-module fixture of the module differential corpus (<c>selected_branch</c>): the
    /// load-bearing clause of <c>F</c> is a placeholder whose provisional body still holds the written
    /// <c>load</c>, BELOW the root. The evaluator's admission walk accepts the tree and reports the region, and the
    /// structural text of the tree is a plausible Lean term — what the encoder printed as evidence before its
    /// modeled-domain boundary. Every tree entry point now refuses it as evaluator evidence with one constant
    /// message, wherever the encoding starts: the program, its root, its expression, the property, the family, the
    /// placeholder itself, and a host-built program that reaches the family only through a wired parent scope.
    /// </summary>
    [Fact]
    public async Task AdmittedDeferredModuleRegion_IsRefusedAsEvaluatorEvidence_AtEveryTreeEntryPoint()
    {
        var root = await ParseModuleFixture("selected_branch");
        Assert.True(AdmissionFacts(new Expr.AlgorithmExpr(root)).HasDeferredModuleRegion);
        Assert.Null(root.DeferredRegion);
        var property = root.Properties.Single(p => p.Name == "F");
        var family = Assert.IsType<Algorithm.Conditional>(property.Value);
        Assert.Null(family.DeferredRegion);
        Assert.Null(family.Branches[0].Body.DeferredRegion);
        var placeholder = family.Branches[1].Body;
        Assert.NotNull(placeholder.DeferredRegion);

        // Syntax-only text keeps printing the placeholder's provisional body: the written load, no elaborated module.
        var syntaxOnly = LeanAstEncoder.EncodeProgram(root, LeanEncodingDomain.SyntaxOnly);
        Assert.Contains("(.call (.resolve \"load\") [.stringLiteral \"https://mods.test/t.kat\"])", syntaxOnly, StringComparison.Ordinal);
        Assert.DoesNotContain("(.module ", syntaxOnly, StringComparison.Ordinal);
        Assert.Equal($"({syntaxOnly})", LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(root), LeanEncodingDomain.SyntaxOnly));

        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeProgram(root));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeAlgorithm(root));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(root)));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeProperty(property));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeAlgorithm(family));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeAlgorithm(placeholder));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(placeholder),
            LeanEncodingDomain.EvaluatorEvidence));

        // Below a host-built root, reached only through its wired parent scope.
        var hosted = new Algorithm.User(new ScopeCtx(null, [], [new Property("F", family)]), [], [], [],
            [new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(1)]))]);
        Assert.True(AdmissionFacts(new Expr.AlgorithmExpr(hosted)).HasDeferredModuleRegion);
        Assert.StartsWith("(Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp \"F\" (.conditional none [] [",
            LeanAstEncoder.EncodeAlgorithm(hosted, LeanEncodingDomain.SyntaxOnly), StringComparison.Ordinal);
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeAlgorithm(hosted));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(hosted)));
        AssertRefusedAsEvaluatorEvidence(() => LeanAstEncoder.EncodeProgram(hosted));
    }

    /// <summary>
    /// The boundary changes no in-domain text. Every comparable program of the module differential corpus (fully
    /// elaborated modules, <c>.module</c> marks included) and every host-parent case (admitted host-built graphs with
    /// wired parent scopes) is admitted with no deferred region and encodes identically in both domains, to exactly the
    /// definition its checked-in generated Lean module holds.
    /// </summary>
    [Fact]
    public async Task ElaboratedModulesAndAdmittedHostParentTrees_EncodeIdenticallyInBothDomains_AsTheirLeanDefinitions()
    {
        var directory = Path.Combine(RepoRoot.Find(), "lean", "CoreTests");
        var modules = File.ReadAllText(Path.Combine(directory, "ModuleDifferential.lean")).ReplaceLineEndings("\n");
        var hasElaboratedModule = false;
        foreach (var fixture in ModuleDifferentialCorpus.Cases.Where(c => c.Exclusion is null))
        {
            var root = await ParseModuleFixture(fixture.Id);
            Assert.False(AdmissionFacts(new Expr.AlgorithmExpr(root)).HasDeferredModuleRegion, fixture.Id);
            var evidence = LeanAstEncoder.EncodeProgram(root);
            Assert.Equal(evidence, LeanAstEncoder.EncodeProgram(root, LeanEncodingDomain.SyntaxOnly));
            AssertDefinition(modules, fixture.Id, evidence);
            hasElaboratedModule |= evidence.Contains("(some (.module ", StringComparison.Ordinal);
        }
        Assert.True(hasElaboratedModule, "No compared module program contains an elaborated module.");

        var hostParent = File.ReadAllText(Path.Combine(directory, "HostParentDifferential.lean")).ReplaceLineEndings("\n");
        var hasWiredParent = false;
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
        {
            Assert.False(AdmissionFacts(hostCase.Program).HasDeferredModuleRegion, hostCase.Id);
            var evidence = LeanAstEncoder.EncodeExpr(hostCase.Program);
            Assert.Equal(evidence, LeanAstEncoder.EncodeExpr(hostCase.Program, LeanEncodingDomain.SyntaxOnly));
            AssertDefinition(hostParent, hostCase.LeanName, evidence);
            hasWiredParent |= evidence.Contains("Algorithm.withParent (some ", StringComparison.Ordinal);
        }
        Assert.True(hasWiredParent, "No compared host-parent program wires a parent scope.");

        static void AssertDefinition(string module, string name, string evidence)
            => Assert.True(module.Contains($"\ndef {name} : Expr :=\n  {evidence}\n#guard ", StringComparison.Ordinal),
                $"The encoding of {name} differs from its checked-in Lean definition.");
    }

    [Fact]
    public void UnknownEncodingDomain_IsRefusedBeforeAnyWalk()
    {
        Assert.Equal("domain", Assert.Throws<ArgumentOutOfRangeException>(
            () => LeanAstEncoder.EncodeProgram(Body(new Expr.Num(1)), (LeanEncodingDomain)2)).ParamName);

        // Even a graph the walk would refuse as cyclic is refused for its domain first.
        var properties = new List<Property>();
        var scope = new ScopeCtx(null, [], properties);
        properties.Add(new Property("P", new Algorithm.User(scope, [], [], [], [new Expr.Num(1)])));
        var cyclic = new Algorithm.User(scope, [], [], [], [new Expr.Resolve("P")]);
        Assert.Equal("domain", Assert.Throws<ArgumentOutOfRangeException>(
            () => LeanAstEncoder.EncodeAlgorithm(cyclic, (LeanEncodingDomain)(-1))).ParamName);
        Assert.Contains("CycleDetected", Assert.Throws<NotSupportedException>(
            () => LeanAstEncoder.EncodeAlgorithm(cyclic, LeanEncodingDomain.SyntaxOnly)).Message);
    }

    // ── HOST-DIFF-1: pre-wired parent scopes (manually reviewed goldens) ─────────────────────────

    // HOST-LEAN-O6: a host level carries its object's host-scope token; tokens are allocated per encoding,
    // ancestors before the level and the level before anything nested in it.
    private const string EmptyHostLevel = "(ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))";

    // THE ONE DECLARATION RULE: a copy whose list is built again with the same contents is the same declaration: the
    // encoder gives every occurrence of one written content of a declaration one class (SharedDeclarations.ContentClass),
    // so the copy gets the declaration's one identity and no view token. A copy that changes a list is two written
    // declarations under one identity, which both engines refuse by comparing the written contents; its lists keep one
    // view each, which Lean's keys read as the one declaration.
    [Fact]
    public void EqualRebuiltLists_AreOneDeclaration_AndChangedListsKeepTheirComponentTokens()
    {
        var first = Body(new Expr.Num(7)) with { Opens = new Expr[] { new Expr.Resolve("Unused") } };
        var rebuilt = first with { Opens = first.Opens.ToArray() };
        Assert.Equal(
            "(.capture [(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [.resolve \"Unused\"] [] [.num 7]))), " +
            "(.algorithmExpr (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [.resolve \"Unused\"] [] [.num 7])))])",
            LeanAstEncoder.EncodeExpr(new Expr.Capture(new OutputBundle([new Expr.AlgorithmExpr(first), new Expr.AlgorithmExpr(rebuilt)]))));

        var changed = first with { Opens = new Expr[] { new Expr.Resolve("Other") } };
        Assert.Equal(
            "(.capture [(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 0 1)) (alg [] [.resolve \"Unused\"] [] [.num 7]))), " +
            "(.algorithmExpr (Algorithm.withDeclarationId (some (.sharedView 0 2)) (alg [] [.resolve \"Other\"] [] [.num 7])))])",
            LeanAstEncoder.EncodeExpr(new Expr.Capture(new OutputBundle([new Expr.AlgorithmExpr(first), new Expr.AlgorithmExpr(changed)]))));
    }

    // One record held by copies of TWO declarations (B copies X and D copies Y, each with the one record q): a copy's
    // member is its declaration's member, so q joins X's member and Y's into one written record, and each declaration's
    // two occurrences write its member under one slot. Joining q to Y's member must not undo its link to X's: B's member
    // would then have a slot of its own beside A's in one scope, which Lean refuses while C# admits the program.
    [Fact]
    public void ARecordHeldByCopiesOfTwoDeclarations_KeepsEachDeclarationsSlot()
    {
        var member = Body(new Expr.Num(7));
        var (p, q, r) = (new Property("P", member), new Property("P", member), new Property("P", member));
        var x = Body(new Expr.Num(1)) with { Properties = new[] { p } };
        var y = Body(new Expr.Num(2)) with { Properties = new[] { r } };
        var root = new Algorithm.User(null, [], [],
            [new Property("A", x), new Property("B", x with { Properties = new[] { q } }),
             new Property("C", y), new Property("D", y with { Properties = new[] { q } })],
            new OutputBundle([new Expr.Resolve("A"), new Expr.Resolve("B"), new Expr.Resolve("C"), new Expr.Resolve("D")]));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(new Expr.AlgorithmExpr(root)));

        var slots = System.Text.RegularExpressions.Regex.Matches(LeanAstEncoder.EncodeProgram(root),
                @"privateProp ""P"" [^{}]*?\)\) with identity := some \(\.shared (\d+)\)")
            .Select(match => match.Groups[1].Value).ToArray();
        Assert.Equal(4, slots.Length);
        Assert.Equal(slots[0], slots[1]);
        Assert.Equal(slots[2], slots[3]);
        Assert.NotEqual(slots[0], slots[2]);
    }

    [Theory]
    [InlineData("program")]
    [InlineData("algorithm")]
    [InlineData("expression")]
    [InlineData("property")]
    public void ComponentProvenance_IsSharedAcrossEveryEncoderEntryPoint(string entry)
    {
        var first = Body(new Expr.Num(7)) with { Opens = new Expr[] { new Expr.Resolve("Unused") } };
        var second = first with { Opens = new Expr[] { new Expr.Resolve("Other") } };
        var root = Body(new Expr.Capture(new OutputBundle([new Expr.AlgorithmExpr(first), new Expr.AlgorithmExpr(second)])));
        var encoded = entry switch
        {
            "program" => LeanAstEncoder.EncodeProgram(root),
            "algorithm" => LeanAstEncoder.EncodeAlgorithm(root),
            "expression" => LeanAstEncoder.EncodeExpr(new Expr.AlgorithmExpr(root)),
            "property" => LeanAstEncoder.EncodeProperty(new Property("P", root)),
            _ => throw new ArgumentOutOfRangeException(nameof(entry)),
        };
        Assert.Contains("(some (.sharedView 0 1))", encoded, StringComparison.Ordinal);
        Assert.Contains("(some (.sharedView 0 2))", encoded, StringComparison.Ordinal);
    }

    // A runtime alias literal shared by two parents is keyed under each parent's declaration: two declarations are two
    // components whether or not they share an opens list, and a copy of one declaration is that declaration's component.
    [Theory]
    [InlineData("fresh list", false)]
    [InlineData("shared list", false)]
    [InlineData("copy", true)]
    public void SharedAliasLiteral_RetainsGlobalParentComponentIdentity(string second, bool oneDeclaration)
    {
        var literal = new Algorithm.Alias(null, [], [], new Expr.Num(1)) { HasRuntimeTarget = true };
        Expr[] opens = [new Expr.Resolve("Unused")];
        var first = Body(new Expr.AlgorithmExpr(literal)) with { Opens = opens };
        var other = second switch
        {
            "fresh list" => Body(new Expr.AlgorithmExpr(literal)) with { Opens = opens.ToArray() },
            "shared list" => Body(new Expr.AlgorithmExpr(literal)) with { Opens = opens },
            _ => first with { Opens = opens.ToArray() },
        };
        var left = StructuralOwnerIdentity.FromScope(new ScopeCtx(null, first.Opens, first.Properties) { Owner = first });
        var right = StructuralOwnerIdentity.FromScope(new ScopeCtx(null, other.Opens, other.Properties) { Owner = other });
        Assert.Equal(oneDeclaration, left.Equals(right));
        var encoded = LeanAstEncoder.EncodeExpr(new Expr.Capture(new OutputBundle([new Expr.AlgorithmExpr(first), new Expr.AlgorithmExpr(other)])));
        var parents = System.Text.RegularExpressions.Regex.Matches(encoded, @"\(some \(\.sharedView ([1-9]\d*) (\d+)\)\)")
            .Select(static match => (Declaration: match.Groups[1].Value, View: match.Groups[2].Value))
            .ToArray();
        Assert.Equal(2, parents.Length);
        Assert.All(parents, static parent => Assert.NotEqual("0", parent.View));
        Assert.Equal(oneDeclaration ? 1 : 2, parents.Select(static parent => parent.Declaration).Distinct().Count());
        Assert.Equal(oneDeclaration ? 1 : 2, parents.Distinct().Count());
        Assert.Equal(2, System.Text.RegularExpressions.Regex.Matches(encoded, @"\(some \(\.sharedView 0 0\)\)").Count);
    }

    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], new OutputBundle(rows));

    [Fact]
    public void PreWiredParent_EmptyHostLevel_EncodesThroughWithParent()
    {
        var wired = new Algorithm.User(new ScopeCtx(null, [], []), [], [], [], [new Expr.Num(1)]);
        Assert.Equal(
            $"(Algorithm.withParent (some {EmptyHostLevel}) (alg [] [] [] [.num 1]))",
            LeanAstEncoder.EncodeAlgorithm(wired));
        // The unwired twin keeps its exact former text.
        Assert.Equal("(alg [] [] [] [.num 1])", LeanAstEncoder.EncodeAlgorithm(wired with { Parent = null }));
    }

    [Fact]
    public void PreWiredParent_TwoLevelChain_KeepsOrderParametersOpensPropertiesAndExposure()
    {
        var outer = new ScopeCtx(null, [], [new Property("M", new Algorithm.User(null, [], [], [new Property("K", Body(new Expr.Num(3)), IsPublic: true)], []), IsPublic: true)]);
        var inner = new ScopeCtx(outer, [new Expr.Resolve("M")],
            [
                new Property("V", Body(new Expr.Num(2))),
                new Property("L", Body(new Expr.Param("x")), IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters)
                    { RequiredAncestorParameters = ["x"], CaptureRequirements = [new CapturedParameterRequirement("x", 0)] },
                new Property("C", Body(new Expr.Num(4)), IsPublic: true, PropertyExposure.LocalOnlyConditionalAlgorithm),
            ],
            ["x"]);
        var wired = new Algorithm.User(inner, [], [], [], [new Expr.Resolve("V")]);
        Assert.Equal(
            "(Algorithm.withParent (some (ScopeCtx.mk (some (ScopeCtx.mk none [] [] " +
            "[publicProp \"M\" (alg [] [] [publicProp \"K\" (alg [] [] [] [.num 3])] [])] [] [] none (some (.host 0)))) " +
            "[\"x\"] [.resolve \"M\"] " +
            "[privateProp \"V\" (alg [] [] [] [.num 2]), " +
            "{ (privateLocalProp \"L\" (.localCapturedAncestorParams [\"x\"]) (alg [] [] [] [.param \"x\"])) with requiredOwnerDepths := some [(\"x\", some 0)] }, " +
            "publicLocalProp \"C\" .localConditional (alg [] [] [] [.num 4])] " +
            "[] [] none (some (.host 1)))) (alg [] [] [] [.resolve \"V\"]))",
            LeanAstEncoder.EncodeAlgorithm(wired));
    }

    /// <summary>
    /// KL-04: an EXPLICITLY EMPTY exact-owner list and an ABSENT one are different members exactly
    /// when the member is captured local-only AND names required inputs. Lean's
    /// <c>memberAccessible?</c> and C#'s <c>Evaluator.IsAccessibleFrom</c> accept an empty list at
    /// every site with a lexical head, while absence falls back to each name's nearest owner. An
    /// exported or conditional member never consults the list, and with no names both branches
    /// accept, so an empty list there is elided. Each row also evaluates <c>Box.L</c> in C# and
    /// requires the two metadata forms to have different outcomes exactly when their encodings differ.
    /// </summary>
    [Theory]
    [InlineData(PropertyExposure.LocalOnlyCapturedAncestorParameters, "absent",
        "publicLocalProp \"L\" (.localCapturedAncestorParams [\"absent\"]) (alg [] [] [] [.num 7])",
        "{ (publicLocalProp \"L\" (.localCapturedAncestorParams [\"absent\"]) (alg [] [] [] [.num 7])) with requiredOwnerDepths := some [] }",
        "LocalOnlyProperty", "7")]
    [InlineData(PropertyExposure.LocalOnlyCapturedAncestorParameters, null,
        "publicLocalProp \"L\" (.localCapturedAncestorParams []) (alg [] [] [] [.num 7])",
        "publicLocalProp \"L\" (.localCapturedAncestorParams []) (alg [] [] [] [.num 7])",
        "7", "7")]
    [InlineData(PropertyExposure.Exported, "absent",
        "publicProp \"L\" (alg [] [] [] [.num 7])",
        "publicProp \"L\" (alg [] [] [] [.num 7])",
        "7", "7")]
    [InlineData(PropertyExposure.LocalOnlyConditionalAlgorithm, "absent",
        "publicLocalProp \"L\" .localConditional (alg [] [] [] [.num 7])",
        "publicLocalProp \"L\" .localConditional (alg [] [] [] [.num 7])",
        "LocalOnlyProperty", "LocalOnlyProperty")]
    public void ExactOwnerDepths_EmptyListIsEncodedExactlyWhereItChangesAccess(
        PropertyExposure exposure, string? required, string expectedAbsent, string expectedEmpty, string absentOutcome, string emptyOutcome)
    {
        Property Member(IReadOnlyList<CapturedParameterRequirement>? owners)
            => new("L", Body(new Expr.Num(7)), IsPublic: true, exposure)
                { RequiredAncestorParameters = required is null ? [] : [required], CaptureRequirements = owners };
        var absent = Member(null);
        var empty = Member([]);

        static string Outcome(Property member)
        {
            var box = new Property("Box", new Algorithm.User(null, [], [], [member], []));
            var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [box], [new Expr.DotCall(new Expr.Resolve("Box"), "L", null)]));
            var result = Evaluator.Run(program);
            return result.IsError
                ? EvaluatorTestSupport.Innermost(result.Error).GetType().Name
                : SemanticExplorerHarness.Neutral(result.Value);
        }
        Assert.Equal(absentOutcome, Outcome(absent));
        Assert.Equal(emptyOutcome, Outcome(empty));
        Assert.Equal(absentOutcome != emptyOutcome, expectedAbsent != expectedEmpty);

        Assert.Equal(expectedAbsent, LeanAstEncoder.EncodeProperty(absent));
        Assert.Equal(expectedEmpty, LeanAstEncoder.EncodeProperty(empty));
    }

    /// <summary>KL-04: nonempty exact-owner lists keep their text, an unreachable owner (C# depth -1) as Lean <c>none</c>.</summary>
    [Fact]
    public void ExactOwnerDepths_NonemptyListsKeepEveryOwnerPosition()
    {
        var member = new Property("L", Body(new Expr.Num(7)), IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters)
        {
            RequiredAncestorParameters = ["absent", "x"],
            CaptureRequirements = [new CapturedParameterRequirement("absent", -1), new CapturedParameterRequirement("x", 2)],
        };
        Assert.Equal(
            "{ (privateLocalProp \"L\" (.localCapturedAncestorParams [\"absent\", \"x\"]) (alg [] [] [] [.num 7])) "
            + "with requiredOwnerDepths := some [(\"absent\", none), (\"x\", some 2)] }",
            LeanAstEncoder.EncodeProperty(member));
    }

    [Fact]
    public void PreWiredParent_ConditionalAndAliasVariants_EncodeTheirOwnContent()
    {
        var scope = new ScopeCtx(null, [], []);
        var family = new Algorithm.Conditional(scope, [new Expr.Resolve("M")],
            [new CondBranch(new Pattern.LitInt(0), Body(new Expr.Num(1))), new CondBranch(new Pattern.Bind("n"), Body(new Expr.Param("n")))]);
        Assert.Equal(
            $"(Algorithm.withParent (some {EmptyHostLevel}) (.conditional none [.resolve \"M\"] " +
            "[⟨.litInt 0, (alg [] [] [] [.num 1])⟩, ⟨.bind \"n\", (alg [] [] [] [.param \"n\"])⟩]))",
            LeanAstEncoder.EncodeAlgorithm(family));

        var alias = new Algorithm.Alias(scope, [], [new Property("Own", Body(new Expr.Num(5)))], new Expr.Resolve("F"));
        Assert.Equal(
            $"(Algorithm.withParent (some {EmptyHostLevel}) (.alias none [] [privateProp \"Own\" (alg [] [] [] [.num 5])] (.resolve \"F\")))",
            LeanAstEncoder.EncodeAlgorithm(alias));
    }

    /// <summary>
    /// A pre-wired child keeps ITS parent; an unwired child inside it stays unwired (the evaluators
    /// wire it), and a host level's property may itself carry a pre-wired parent.
    /// </summary>
    [Fact]
    public void PreWiredParent_NestedWiredAndUnwiredChildren_AreEncodedIndependently()
    {
        var decoy = new ScopeCtx(null, [], [new Property("D", Body(new Expr.Num(9)))]);
        var host = new ScopeCtx(null, [], [new Property("Q", new Algorithm.User(decoy, [], [], [], [new Expr.Resolve("D")]))]);
        var wired = new Algorithm.User(host, [], [], [new Property("U", Body(new Expr.Num(1)))], []);
        Assert.Equal(
            "(Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp \"Q\" " +
            "(Algorithm.withParent (some (ScopeCtx.mk none [] [] [privateProp \"D\" (alg [] [] [] [.num 9])] [] [] none (some (.host 1)))) (alg [] [] [] [.resolve \"D\"]))" +
            "] [] [] none (some (.host 0)))) (alg [] [] [privateProp \"U\" (alg [] [] [] [.num 1])] []))",
            LeanAstEncoder.EncodeAlgorithm(wired));
    }

    private static Expr TwoOpenedBlocks(ScopeCtx first, ScopeCtx second)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [],
            [new Expr.AlgorithmExpr(new Algorithm.User(first, [], [], [], [])),
             new Expr.AlgorithmExpr(new Algorithm.User(second, [], [], [], []))],
            [], [new Expr.Num(0)]));

    private static string HostLevelWith(string property, int token) => $"(ScopeCtx.mk none [] [] [{property}] [] [] none (some (.host {token})))";

    /// <summary>
    /// Sharing is decided by OBJECT identity in parent scopes too, in two separate dimensions
    /// (HOST-LEAN-O6): the property OBJECT is one declaration — one shared identity, and its value one
    /// shared declaration — wherever it is declared, while the scope OBJECT is the host token. One
    /// host level object reached twice is one token; two distinct objects sharing one property
    /// object, or one property list, or a record <c>with</c> copy, are two tokens over ONE
    /// declaration; two equal objects with their own properties declare nothing shared.
    /// </summary>
    [Theory]
    [InlineData("same object", 0, 0)]
    [InlineData("shared property", 0, 0)]
    [InlineData("shared list", 0, 0)]
    [InlineData("with copy", 0, 0)]
    public void HostScopeSharing_FollowsScopeAndPropertyObjectIdentity(string shape, int firstId, int secondId)
    {
        var p = new Property("P", Body(new Expr.Num(7)));
        IReadOnlyList<Property> list = [p];
        var first = new ScopeCtx(null, [], list);
        var second = shape switch
        {
            "same object" => first,
            "shared property" => new ScopeCtx(null, [], [p]),
            "shared list" => new ScopeCtx(null, [], list),
            "with copy" => first with { },
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        Assert.Equal(shape == "same object", ReferenceEquals(first, second));
        // Record-equal unless the lists are distinct objects (record equality compares lists by reference).
        Assert.Equal(shape != "shared property", first.Equals(second));

        // HOST-LEAN-O6: one scope OBJECT is one host token, whatever it shares with another.
        var secondToken = shape == "same object" ? 0 : 1;
        static string Shared(int id) =>
            $"{{ (privateProp \"P\" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 7]))) with identity := some (.shared {id}) }}";
        Assert.Equal(
            "(.algorithmExpr (alg [] " +
            $"[(.algorithmExpr (Algorithm.withParent (some {HostLevelWith(Shared(firstId), 0)}) (alg [] [] [] []))), " +
            $"(.algorithmExpr (Algorithm.withParent (some {HostLevelWith(Shared(secondId), secondToken)}) (alg [] [] [] [])))] " +
            "[] [.num 0]))",
            LeanAstEncoder.EncodeExpr(TwoOpenedBlocks(first, second)));
    }

    /// <summary>
    /// HOST-LEAN-O6: the host-scope token follows the SCOPE OBJECT even when the level has nothing to
    /// declare — an empty level reached twice is one token, two fresh empty levels and a record
    /// <c>with</c> copy are two (C# compares ownerless levels by reference, HP-14a/HP-14b) — and an
    /// evaluator-owned traversal scope never receives one.
    /// </summary>
    [Theory]
    [InlineData("same object", 0)]
    [InlineData("fresh object", 1)]
    [InlineData("with copy", 1)]
    public void HostTokens_FollowScopeObjectIdentity_EmptyLevelsIncluded(string shape, int secondToken)
    {
        var first = new ScopeCtx(null, [], []);
        var second = shape switch
        {
            "same object" => first,
            "fresh object" => new ScopeCtx(null, [], []),
            "with copy" => first with { },
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        Assert.True(first.Equals(second));
        Assert.Equal(
            "(.algorithmExpr (alg [] " +
            "[(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host 0)))) (alg [] [] [] []))), " +
            $"(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk none [] [] [] [] [] none (some (.host {secondToken})))) (alg [] [] [] [])))] " +
            "[] [.num 0]))",
            LeanAstEncoder.EncodeExpr(TwoOpenedBlocks(first, second)));
    }

    [Fact]
    public void HostScopeSharing_EqualButSeparateScopesAndProperties_ShareNothing()
    {
        ScopeCtx Fresh() => new(null, [], [new Property("P", Body(new Expr.Num(7)))]);
        const string Plain = "privateProp \"P\" (alg [] [] [] [.num 7])";
        Assert.Equal(
            "(.algorithmExpr (alg [] " +
            $"[(.algorithmExpr (Algorithm.withParent (some {HostLevelWith(Plain, 0)}) (alg [] [] [] []))), " +
            $"(.algorithmExpr (Algorithm.withParent (some {HostLevelWith(Plain, 1)}) (alg [] [] [] [])))] " +
            "[] [.num 0]))",
            LeanAstEncoder.EncodeExpr(TwoOpenedBlocks(Fresh(), Fresh())));
    }

    /// <summary>
    /// The sharing pre-pass reaches declarations that exist ONLY in parent scopes: a grandparent
    /// object reached through two distinct children is one shared declaring level, although no
    /// executable child of either block mentions it.
    /// </summary>
    [Fact]
    public void HostScopeSharing_IsDiscoveredInGrandparentLevels()
    {
        var grand = new ScopeCtx(null, [], [new Property("G", Body(new Expr.Num(1)))]);
        var encoded = LeanAstEncoder.EncodeExpr(TwoOpenedBlocks(new ScopeCtx(grand, [], []), new ScopeCtx(grand, [], [])));
        var grandLevel = HostLevelWith(
            "{ (privateProp \"G\" (Algorithm.withDeclarationId (some (.shared 0)) (alg [] [] [] [.num 1]))) with identity := some (.shared 0) }", 0);
        Assert.Equal(
            "(.algorithmExpr (alg [] " +
            $"[(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some {grandLevel}) [] [] [] [] [] none (some (.host 1)))) (alg [] [] [] []))), " +
            $"(.algorithmExpr (Algorithm.withParent (some (ScopeCtx.mk (some {grandLevel}) [] [] [] [] [] none (some (.host 2)))) (alg [] [] [] [])))] " +
            "[] [.num 0]))",
            encoded);
    }

    /// <summary>
    /// A host level's own open targets are encoded like every open target (inline providers rooted at
    /// the prelude), and a property declared in a host level is never given the encoder's synthetic
    /// owner identity: two host levels with one shared property differ only in the per-object ids.
    /// </summary>
    [Fact]
    public void HostLevelOpens_AreEncodedInDeclaredOrder()
    {
        var provider = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("Q", Body(new Expr.Num(8)), IsPublic: true)], []));
        var wired = new Algorithm.User(new ScopeCtx(null, [new Expr.Resolve("A"), provider], []), [], [], [], []);
        Assert.Equal(
            "(Algorithm.withParent (some (ScopeCtx.mk none [] [.resolve \"A\", (.algorithmExpr (alg [] [] [publicProp \"Q\" (alg [] [] [] [.num 8])] []))] [] [] [] none (some (.host 0)))) (alg [] [] [] []))",
            LeanAstEncoder.EncodeAlgorithm(wired));
    }

    /// <summary>
    /// The Lean model derives the flattened parameter list from the pattern list, and so
    /// does the C# tree: a user algorithm stores ONE parameter channel
    /// (<see cref="Algorithm.User.ParameterPatterns"/>), its <c>Parameters</c> are a projection
    /// of it, and the two channels cannot diverge — the former "channels disagree" refusal
    /// has no reachable input. The encoder therefore reads the stored patterns alone, and a
    /// later replacement of the channel (Lean <c>withParameterPatterns</c>) is what it encodes.
    /// </summary>
    [Fact]
    public void ParameterChannel_IsEncodedFromTheStoredPatterns()
    {
        var algorithm = new Algorithm.User(
            Parent: null,
            ParameterPatterns: [new CaptureParameterPattern("a")],
            Opens: [],
            Properties: [],
            Output: [new Expr.Param("a")]);
        Assert.Equal("(alg [\"a\"] [] [] [.param \"a\"])", LeanAstEncoder.EncodeAlgorithm(algorithm));

        var replaced = algorithm with { ParameterPatterns = [new CaptureParameterPattern("b", Kind: ParameterKind.Collecting)] };
        Assert.Equal(["b"], replaced.Params);
        Assert.Equal(
            "(algWithParameters [{ name := \"b\", kind := .collecting }] [] [] [.param \"a\"])",
            LeanAstEncoder.EncodeAlgorithm(replaced));
    }

    /// <summary>
    /// The complete deliberate-exclusion inventory: every <see cref="Expr"/>
    /// variant is either encodable or refused with a diagnostic, and the
    /// refused set is exactly {Grace, NativeCall} — Grace because elaboration
    /// consumes and strips it, NativeCall because it exists only inside
    /// prelude/host wrapper bodies and the Lean core deliberately does not
    /// model natives. The encoder is a compiler-exhaustive switch over the closed
    /// Expr hierarchy, so a NEW variant fails the build until it is encoded or
    /// refused there; this sweep pins the refused set and keeps one sample per
    /// variant so each encoding is exercised.
    /// </summary>
    [Fact]
    public void EveryExprVariant_IsEitherEncodableOrDeliberatelyRefused()
    {
        string[] deliberatelyUnsupported = [nameof(Expr.Grace), nameof(Expr.NativeCall)];
        var variants = ExprVariantCatalog.DeclaredVariantNames;

        // One constructible instance per variant (completeness checked against the catalog below).
        var samples = new Dictionary<string, Expr>(StringComparer.Ordinal)
        {
            [nameof(Expr.Param)] = new Expr.Param("a"),
            [nameof(Expr.Num)] = new Expr.Num(1),
            [nameof(Expr.StringLiteral)] = new Expr.StringLiteral("s"),
            [nameof(Expr.BoolLiteral)] = new Expr.BoolLiteral(true),
            [nameof(Expr.Unary)] = new Expr.Unary(UnaryOp.Minus, new Expr.Num(1)),
            [nameof(Expr.Binary)] = new Expr.Binary(BinaryOp.Add, new Expr.Num(1), new Expr.Num(2)),
            [nameof(Expr.Comparison)] = new Expr.Comparison(new Expr.Num(1), [new ComparisonLink(ComparisonOp.Lt, new Expr.Num(2))]),
            [nameof(Expr.Index)] = new Expr.Index(new Expr.Resolve("x"), [new Expr.Num(0)]),
            [nameof(Expr.SequenceConstruct)] = new Expr.SequenceConstruct(new Expr.Num(1), new Expr.Num(2)),
            [nameof(Expr.EmptySequence)] = new Expr.EmptySequence(0),
            [nameof(Expr.SequenceSpread)] = new Expr.SequenceSpread(new Expr.Resolve("x")),
            [nameof(Expr.ListLiteral)] = new Expr.ListLiteral([new Expr.Num(1)]),
            [nameof(Expr.Resolve)] = new Expr.Resolve("x"),
            [nameof(Expr.DotCall)] = new Expr.DotCall(new Expr.Resolve("x"), "m"),
            [nameof(Expr.Grace)] = new Expr.Grace(new Expr.Resolve("x"), -1),
            [nameof(Expr.AlgorithmExpr)] = new Expr.AlgorithmExpr(
                new Algorithm.User(Parent: null, ParameterPatterns: [], Opens: [], Properties: [], Output: [new Expr.Num(1)])),
            [nameof(Expr.Capture)] = new Expr.Capture(new OutputBundle([new Expr.Num(1)])),
            [nameof(Expr.Call)] = new Expr.Call(new Expr.Resolve("f"), [new Expr.Num(1)]),
            [nameof(Expr.NativeCall)] = new Expr.NativeCall("abs", ["value"]),
        };

        foreach (var variant in variants)
        {
            Assert.True(samples.ContainsKey(variant),
                $"Expr variant '{variant}' has no sample here; classify it as encodable or deliberately unsupported.");

            if (deliberatelyUnsupported.Contains(variant))
            {
                var ex = Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(samples[variant]));
                Assert.Contains(variant, ex.Message);
            }
            else
            {
                var encoded = LeanAstEncoder.EncodeExpr(samples[variant]);
                Assert.False(string.IsNullOrWhiteSpace(encoded), $"'{variant}' encoded to empty text.");
            }
        }

        // No stale sample rows for variants that no longer exist.
        Assert.Equal(variants.Count, samples.Count);
    }

    [Fact]
    public void EveryAlgorithmVariant_IsEitherEncodableOrDeliberatelyRefused()
    {
        var variants = typeof(Algorithm).GetNestedTypes()
            .Where(t => t.IsAssignableTo(typeof(Algorithm)) && !t.IsAbstract)
            .Select(t => t.Name)
            .OrderBy(n => n, StringComparer.Ordinal)
            .ToList();
        var samples = new Dictionary<string, Algorithm>(StringComparer.Ordinal)
        {
            [nameof(Algorithm.User)] = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]),
            [nameof(Algorithm.Conditional)] = new Algorithm.Conditional(null, [], []),
            [nameof(Algorithm.Builtin)] = new Algorithm.Builtin(BuiltinId.count),
            [nameof(Algorithm.Alias)] = new Algorithm.Alias(null, [], [], new Expr.Resolve("count")),
        };

        Assert.Equal(variants.OrderBy(n => n, StringComparer.Ordinal), samples.Keys.OrderBy(n => n, StringComparer.Ordinal));
        foreach (var variant in variants)
        {
            if (variant == nameof(Algorithm.Builtin))
                Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeAlgorithm(samples[variant]));
            else
                Assert.False(string.IsNullOrWhiteSpace(LeanAstEncoder.EncodeAlgorithm(samples[variant])));
        }
    }

    [Fact]
    public void EveryPatternAndParameterPatternVariant_HasAnIndependentConstructorPin()
    {
        var patternVariants = typeof(Pattern).GetNestedTypes()
            .Where(t => t.IsAssignableTo(typeof(Pattern)) && !t.IsAbstract)
            .Select(t => t.Name)
            .OrderBy(n => n, StringComparer.Ordinal)
            .ToList();
        var patterns = new Dictionary<string, (Pattern Value, string Expected)>(StringComparer.Ordinal)
        {
            [nameof(Pattern.Bind)] = (new Pattern.Bind("x"), ".bind \"x\""),
            [nameof(Pattern.LitBool)] = (new Pattern.LitBool(true), ".litBool true"),
            [nameof(Pattern.LitInt)] = (new Pattern.LitInt(7), ".litInt 7"),
            [nameof(Pattern.LitString)] = (new Pattern.LitString("s"), ".litString \"s\""),
            [nameof(Pattern.SequenceValue)] = (
                new Pattern.SequenceValue([new Pattern.Bind("x"), new Pattern.LitInt(2)]),
                ".sequenceValue [.bind \"x\", .litInt 2]"),
            [nameof(Pattern.ListValue)] = (
                new Pattern.ListValue([new Pattern.Bind("x"), new Pattern.LitInt(2)]),
                ".listValue [.bind \"x\", .litInt 2]"),
        };
        Assert.Equal(patternVariants.OrderBy(n => n, StringComparer.Ordinal), patterns.Keys.OrderBy(n => n, StringComparer.Ordinal));
        foreach (var variant in patternVariants)
            Assert.Equal(patterns[variant].Expected, LeanAstEncoder.EncodePattern(patterns[variant].Value));

        var parameterPatternVariants = typeof(ParameterPattern).Assembly.GetTypes()
            .Where(t => t.IsAssignableTo(typeof(ParameterPattern)) && !t.IsAbstract)
            .Select(t => t.Name)
            .OrderBy(n => n, StringComparer.Ordinal)
            .ToList();
        Assert.Equal(
            new[] { nameof(CaptureParameterPattern), nameof(ListValueParameterPattern), nameof(SequenceValueParameterPattern), nameof(UnpackingParameterPattern) }.OrderBy(n => n, StringComparer.Ordinal),
            parameterPatternVariants);
    }

    [Fact]
    public void EveryOperatorParameterKindAndExposureValue_IsMappedFailLoud()
    {
        var binaryNames = new Dictionary<BinaryOp, string>
        {
            [BinaryOp.Add] = "add", [BinaryOp.Sub] = "sub", [BinaryOp.Mul] = "mul",
            [BinaryOp.Div] = "div", [BinaryOp.IDiv] = "idiv", [BinaryOp.Mod] = "mod",
            [BinaryOp.Pow] = "pow", [BinaryOp.And] = "and", [BinaryOp.Or] = "or",
            [BinaryOp.Xor] = "xor",
        };
        Assert.Equal(Enum.GetValues<BinaryOp>(), binaryNames.Keys.OrderBy(v => (int)v));
        foreach (var (op, leanName) in binaryNames)
        {
            Assert.Equal(
                $"(.binary .{leanName} (.num 1) (.num 2))",
                LeanAstEncoder.EncodeExpr(new Expr.Binary(op, new Expr.Num(1), new Expr.Num(2))));
        }

        // The six comparison operators are chain links, never binary operators: a
        // one-link chain and a longer mixed chain encode as the flat `.comparison`.
        var comparisonNames = new Dictionary<ComparisonOp, string>
        {
            [ComparisonOp.Lt] = "lt", [ComparisonOp.Gt] = "gt", [ComparisonOp.Le] = "le",
            [ComparisonOp.Ge] = "ge", [ComparisonOp.Eq] = "eq", [ComparisonOp.Ne] = "ne",
        };
        Assert.Equal(Enum.GetValues<ComparisonOp>(), comparisonNames.Keys.OrderBy(v => (int)v));
        foreach (var (op, leanName) in comparisonNames)
        {
            Assert.Equal(
                $"(.comparison (.num 1) [{{ op := .{leanName}, operand := (.num 2) }}])",
                LeanAstEncoder.EncodeExpr(EvaluatorTestSupport.Compare(op, new Expr.Num(1), new Expr.Num(2))));
        }

        Assert.Equal(
            "(.comparison (.num 1) [{ op := .lt, operand := (.num 2) }, { op := .eq, operand := (.num 2) }, { op := .ne, operand := (.num 3) }])",
            LeanAstEncoder.EncodeExpr(EvaluatorTestSupport.Chain(
                new Expr.Num(1), ComparisonOp.Lt, new Expr.Num(2), ComparisonOp.Eq, new Expr.Num(2), ComparisonOp.Ne, new Expr.Num(3))));

        var unaryNames = new Dictionary<UnaryOp, string>
        {
            [UnaryOp.Minus] = "minus",
            [UnaryOp.Not] = "not",
        };
        Assert.Equal(Enum.GetValues<UnaryOp>(), unaryNames.Keys.OrderBy(v => (int)v));
        foreach (var (op, leanName) in unaryNames)
        {
            Assert.Equal(
                $"(.unary .{leanName} (.num 1))",
                LeanAstEncoder.EncodeExpr(new Expr.Unary(op, new Expr.Num(1))));
        }

        Assert.Equal(new[] { ParameterKind.Normal, ParameterKind.Collecting, ParameterKind.Meta }, Enum.GetValues<ParameterKind>());

        var value = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var exposures = new Dictionary<PropertyExposure, string>
        {
            [PropertyExposure.Exported] = "publicProp \"X\" (alg [] [] [] [.num 1])",
            [PropertyExposure.LocalOnlyCapturedAncestorParameters] =
                "publicLocalProp \"X\" (.localCapturedAncestorParams []) (alg [] [] [] [.num 1])",
            [PropertyExposure.LocalOnlyConditionalAlgorithm] =
                "publicLocalProp \"X\" .localConditional (alg [] [] [] [.num 1])",
        };
        Assert.Equal(Enum.GetValues<PropertyExposure>(), exposures.Keys.OrderBy(v => (int)v));
        foreach (var (exposure, expected) in exposures)
            Assert.Equal(expected, LeanAstEncoder.EncodeProperty(
                new Property("X", value, IsPublic: true, Exposure: exposure)));
    }
}
