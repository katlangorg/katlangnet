namespace KatLang.Tests;

public sealed partial class DeclarationAdmissionTests
{
    // ----- ONE IDENTITY PER DISTINCT ELABORATION ------------------------------------------------------------------------
    //
    // A front-end pass gives a changed elaboration the identity of the earlier changed elaboration of its declaration it
    // agrees with, whichever one that is (FrontEndElaborations; owner decision of 2026-12-11). It finds that one through
    // an index by fingerprint (ElaborationClasses, WrittenDeclarations.Fingerprints), and the index is sound only if a
    // fingerprint never separates two algorithms the comparison calls one written declaration. These tests pin that
    // constraint field by field and over generated declarations, then the table itself.

    private static int Fingerprint(Algorithm algorithm) => new WrittenDeclarations.Fingerprints(work: null).Of(algorithm);

    private static readonly Algorithm.User BlockA = Body(N(41));
    private static readonly Algorithm.User BlockB = Body(N(42));
    private static readonly ScopeCtx FormHost = new(null, [], []);
    private static readonly SourceSpan FormSpan = new(new SourcePosition(3, 1), new SourcePosition(3, 4));

    private static Algorithm.User WithParameters(params ParameterPattern[] patterns) => new(null, patterns, [], [], OutputBundle.From([N(1)]));
    private static ParameterPattern Capture(string name, ParameterKind kind = ParameterKind.Normal)
        => new CaptureParameterPattern(new ParameterDeclaration(name, Kind: kind));
    private static Algorithm.User WithMember(Property member) => Level([member], N(1));
    private static Property Captured(IReadOnlyList<string> names, IReadOnlyList<CapturedParameterRequirement>? owners)
        => new("X", BlockA, Exposure: PropertyExposure.LocalOnlyCapturedAncestorParameters)
        {
            RequiredAncestorParameters = names,
            CaptureRequirements = owners,
        };
    private static Algorithm.Conditional Family(params CondBranch[] branches) => new(null, [], branches);
    private static Algorithm.Conditional Clause(Pattern pattern) => Family(new CondBranch(pattern, BlockA));

    /// <summary>
    /// Written declarations by CLASS: forms under one label are one written declaration however they are built, and forms
    /// under two labels differ in exactly the part the label names. Each call builds its form anew.
    /// </summary>
    private static (string Class, Func<Algorithm> Build)[] FingerprintForms()
    {
        static Expr A() => R("a");
        static Expr B() => R("b");
        static Expr C() => R("c");
        static (string, Func<Algorithm>) Row(string label, Func<Expr> row) => (label, () => Body(row()));
        return
        [
            // ── expressions, variant by variant: the variant, its own fields, its parts, their order and their count ──
            Row("num 1", () => N(1)),
            Row("num 1", () => new Expr.Num(Literal("1"))),
            Row("num 2", () => N(2)),
            Row("num 1.0", () => new Expr.Num(Literal("1.0"))),
            Row("num -0", () => new Expr.Num(Literal("-0"))),
            Row("num 0", () => N(0)),
            Row("string s", () => new Expr.StringLiteral("s")),
            Row("string t", () => new Expr.StringLiteral("t")),
            Row("string 1", () => new Expr.StringLiteral("1")),
            Row("bool true", () => new Expr.BoolLiteral(true)),
            Row("bool false", () => new Expr.BoolLiteral(false)),
            Row("empty 0", () => new Expr.EmptySequence(0)),
            Row("empty 1", () => new Expr.EmptySequence(1)),
            Row("resolve a", A),
            Row("resolve a", () => new Expr.Resolve("a") { Span = FormSpan }),
            Row("resolve b", B),
            Row("param a", () => new Expr.Param("a")),
            Row("param b", () => new Expr.Param("b")),
            Row("block A", () => new Expr.AlgorithmExpr(BlockA)),
            // A block is its declaration and its wiring: what it holds is compared in its own right.
            Row("block A", () => new Expr.AlgorithmExpr(BlockA with { Output = OutputBundle.From([N(9)]) })),
            Row("block A under a host", () => new Expr.AlgorithmExpr(BlockA with { Parent = FormHost })),
            Row("block B", () => new Expr.AlgorithmExpr(BlockB)),
            Row("builtin count", () => new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count))),
            Row("builtin sum", () => new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.sum))),
            Row("capture a b", () => new Expr.Capture([A(), B()])),
            Row("capture b a", () => new Expr.Capture([B(), A()])),
            Row("capture a b c", () => new Expr.Capture([A(), B(), C()])),
            Row("list a b", () => new Expr.ListLiteral([A(), B()])),
            Row("list b a", () => new Expr.ListLiteral([B(), A()])),
            Row("list a", () => new Expr.ListLiteral([A()])),
            Row("spread a", () => new Expr.SequenceSpread(A())),
            Row("spread b", () => new Expr.SequenceSpread(B())),
            Row("minus a", () => new Expr.Unary(UnaryOp.Minus, A())),
            Row("not a", () => new Expr.Unary(UnaryOp.Not, A())),
            Row("minus b", () => new Expr.Unary(UnaryOp.Minus, B())),
            Row("a + b", () => Add(A(), B())),
            Row("a - b", () => new Expr.Binary(BinaryOp.Sub, A(), B())),
            Row("b + a", () => Add(B(), A())),
            Row("a + a", () => Add(A(), A())),
            // One node reached twice is the two equal nodes it stands for.
            Row("a + a", () =>
            {
                var shared = A();
                return Add(shared, shared);
            }),
            Row("a < b", () => new Expr.Comparison(A(), [new ComparisonLink(ComparisonOp.Lt, B())])),
            Row("a > b", () => new Expr.Comparison(A(), [new ComparisonLink(ComparisonOp.Gt, B())])),
            Row("a < c", () => new Expr.Comparison(A(), [new ComparisonLink(ComparisonOp.Lt, C())])),
            Row("c < b", () => new Expr.Comparison(C(), [new ComparisonLink(ComparisonOp.Lt, B())])),
            Row("a < b < c", () => new Expr.Comparison(A(), [new ComparisonLink(ComparisonOp.Lt, B()), new ComparisonLink(ComparisonOp.Lt, C())])),
            Row("a < b > c", () => new Expr.Comparison(A(), [new ComparisonLink(ComparisonOp.Lt, B()), new ComparisonLink(ComparisonOp.Gt, C())])),
            Row("a[0]", () => new Expr.Index(A(), [N(0)])),
            Row("b[0]", () => new Expr.Index(B(), [N(0)])),
            Row("a[1]", () => new Expr.Index(A(), [N(1)])),
            Row("a[0, 1]", () => new Expr.Index(A(), [N(0), N(1)])),
            Row("a[]", () => new Expr.Index(A(), [])),
            Row("join a b", () => new Expr.SequenceConstruct(A(), B())),
            Row("join b a", () => new Expr.SequenceConstruct(B(), A())),
            Row("a.m", () => Dot(A(), "m")),
            // The unelaborated default fallback is the name itself, wherever its member is spanned.
            Row("a.m", () => new Expr.DotCall(A(), "m") { LexicalFallback = R("m") }),
            Row("a.m", () => new Expr.DotCall(A(), "m") { MemberSpan = FormSpan }),
            Row("a.m falling back to a parameter", () => new Expr.DotCall(A(), "m") { LexicalFallback = new Expr.Param("m") }),
            Row("a.m falling back to n", () => new Expr.DotCall(A(), "m") { LexicalFallback = R("n") }),
            Row("b.m", () => Dot(B(), "m")),
            Row("a.n", () => Dot(A(), "n")),
            Row("a.m()", () => new Expr.DotCall(A(), "m", [])),
            Row("a.m(b)", () => new Expr.DotCall(A(), "m", [B()])),
            Row("a.m(c)", () => new Expr.DotCall(A(), "m", [C()])),
            Row("a.m(b, c)", () => new Expr.DotCall(A(), "m", [B(), C()])),
            Row("F(a)", () => Call("F", A())),
            Row("G(a)", () => Call("G", A())),
            Row("F(b)", () => Call("F", B())),
            Row("F(a, a)", () => Call("F", A(), A())),
            Row("F()", () => Call("F")),
            Row("grace a 1", () => new Expr.Grace(A(), 1)),
            Row("grace a 2", () => new Expr.Grace(A(), 2)),
            Row("grace b 1", () => new Expr.Grace(B(), 1)),
            Row("native Abs x", () => new Expr.NativeCall("Abs", ["x"])),
            Row("native Sin x", () => new Expr.NativeCall("Sin", ["x"])),
            Row("native Abs y", () => new Expr.NativeCall("Abs", ["y"])),
            Row("native Abs x y", () => new Expr.NativeCall("Abs", ["x", "y"])),
            Row("native Abs", () => new Expr.NativeCall("Abs", [])),
            // ── rows: their order and their count ──
            ("rows a b", () => Body(A(), B())),
            ("rows b a", () => Body(B(), A())),
            ("rows a b c", () => Body(A(), B(), C())),
            ("no rows", () => Body()),
            // ── what is not the written declaration: the occurrence's own identity, wiring and front-end marks ──
            ("resolve a", () => Body(A()) with { Parent = FormHost }),
            ("resolve a", () => Body(A()) with { HasExplicitParameterList = true }),
            ("resolve a", () =>
            {
                var written = Body(A());
                return written.WithElaborationIdentity(written.Declaration!.NewElaboration());
            }),
            // ── parameters: shapes, names and kinds ──
            ("parameter x", () => WithParameters(Capture("x"))),
            ("parameter x", () => WithParameters(new CaptureParameterPattern(new ParameterDeclaration("x", FormSpan)))),
            ("parameter y", () => WithParameters(Capture("y"))),
            ("parameters x y", () => WithParameters(Capture("x"), Capture("y"))),
            ("parameters y x", () => WithParameters(Capture("y"), Capture("x"))),
            ("collecting parameter x", () => WithParameters(Capture("x", ParameterKind.Collecting))),
            ("meta parameter x", () => WithParameters(Capture("x", ParameterKind.Meta))),
            ("sequence parameter (x)", () => WithParameters(new SequenceValueParameterPattern([Capture("x")]))),
            ("list parameter [x]", () => WithParameters(new ListValueParameterPattern([Capture("x")]))),
            ("unpacking parameter x", () => WithParameters(new UnpackingParameterPattern([Capture("x")]))),
            ("list parameter [x, y]", () => WithParameters(new ListValueParameterPattern([Capture("x"), Capture("y")]))),
            ("list parameter [[x], y]", () => WithParameters(new ListValueParameterPattern([new ListValueParameterPattern([Capture("x")]), Capture("y")]))),
            ("list parameter [(x), y]", () => WithParameters(new ListValueParameterPattern([new SequenceValueParameterPattern([Capture("x")]), Capture("y")]))),
            // ── own open targets ──
            ("opens a", () => Opening([A()], [], N(1))),
            ("opens b", () => Opening([B()], [], N(1))),
            ("opens a b", () => Opening([A(), B()], [], N(1))),
            ("opens b a", () => Opening([B(), A()], [], N(1))),
            // ── own declarations: name, visibility, exposure, the captured requirements, the declared algorithm ──
            ("member X", () => WithMember(new("X", BlockA))),
            ("member X", () => WithMember(new("X", BlockA) { DeclarationSpans = [FormSpan] })),
            ("member X", () => WithMember(new("X", BlockA with { Output = OutputBundle.From([N(9)]) }))),
            // Only a captured member's requirements are part of it.
            ("member X", () => WithMember(new("X", BlockA) { RequiredAncestorParameters = ["p"], CaptureRequirements = [new("p", 2)] })),
            ("member Y", () => WithMember(new("Y", BlockA))),
            ("public member X", () => WithMember(Public("X", BlockA))),
            ("conditional member X", () => WithMember(new("X", BlockA, Exposure: PropertyExposure.LocalOnlyConditionalAlgorithm))),
            ("member X of block B", () => WithMember(new("X", BlockB))),
            ("member X under a host", () => WithMember(new("X", BlockA with { Parent = FormHost }))),
            ("member X of count", () => WithMember(new("X", new Algorithm.Builtin(BuiltinId.count)))),
            ("members X Y", () => Level([new("X", BlockA), new("Y", BlockA)], N(1))),
            ("members Y X", () => Level([new("Y", BlockA), new("X", BlockA)], N(1))),
            // With no required names, absent and empty requirements both demand no owners.
            ("captured member X", () => WithMember(Captured([], null))),
            ("captured member X", () => WithMember(Captured([], []))),
            ("captured member X requiring p", () => WithMember(Captured(["p"], null))),
            ("captured member X requiring q", () => WithMember(Captured(["q"], null))),
            ("captured member X requiring p with no owners", () => WithMember(Captured(["p"], []))),
            ("captured member X requiring p at 0", () => WithMember(Captured(["p"], [new("p", 0)]))),
            ("captured member X requiring p at 1", () => WithMember(Captured(["p"], [new("p", 1)]))),
            // Every depth below the nearest owner is the nearest owner.
            ("captured member X requiring p at the nearest owner", () => WithMember(Captured(["p"], [new("p", -1)]))),
            ("captured member X requiring p at the nearest owner", () => WithMember(Captured(["p"], [new("p", -5)]))),
            ("captured member X requiring p, owned as q", () => WithMember(Captured(["p"], [new("q", 0)]))),
            ("captured member X requiring p q", () => WithMember(Captured(["p", "q"], [new("p", 0), new("q", 0)]))),
            // ── clause families: each pattern and the declaration of its body ──
            ("clause x", () => Clause(new Pattern.Bind("x"))),
            ("clause y", () => Clause(new Pattern.Bind("y"))),
            ("clause collecting x", () => Clause(new Pattern.Bind("x") { ParameterKind = ParameterKind.Collecting })),
            ("clause 1", () => Clause(new Pattern.LitInt(1))),
            ("clause 1.0", () => Clause(new Pattern.LitInt(Literal("1.0")))),
            ("clause 2", () => Clause(new Pattern.LitInt(2))),
            ("clause 's'", () => Clause(new Pattern.LitString("s"))),
            ("clause 't'", () => Clause(new Pattern.LitString("t"))),
            ("clause true", () => Clause(new Pattern.LitBool(true))),
            ("clause false", () => Clause(new Pattern.LitBool(false))),
            ("clause (x)", () => Clause(new Pattern.SequenceValue([new Pattern.Bind("x")]))),
            ("clause [x]", () => Clause(new Pattern.ListValue([new Pattern.Bind("x")]))),
            ("clause [x, y]", () => Clause(new Pattern.ListValue([new Pattern.Bind("x"), new Pattern.Bind("y")]))),
            ("clause [y, x]", () => Clause(new Pattern.ListValue([new Pattern.Bind("y"), new Pattern.Bind("x")]))),
            ("clause x of block B", () => Family(new CondBranch(new Pattern.Bind("x"), BlockB))),
            ("clause x under a host", () => Family(new CondBranch(new Pattern.Bind("x"), BlockA with { Parent = FormHost }))),
            ("clauses 1, x", () => Family(new CondBranch(new Pattern.LitInt(1), BlockA), new CondBranch(new Pattern.Bind("x"), BlockA))),
            ("clauses x, 1", () => Family(new CondBranch(new Pattern.Bind("x"), BlockA), new CondBranch(new Pattern.LitInt(1), BlockA))),
            ("clause x opening a", () => new Algorithm.Conditional(null, [A()], [new CondBranch(new Pattern.Bind("x"), BlockA)])),
            // ── callable aliases: the target, the kind, the own open targets and the own declarations ──
            ("alias of a", () => AliasTo(A())),
            ("alias of b", () => AliasTo(B())),
            ("alias of a.m", () => AliasTo(Dot(A(), "m"))),
            ("carrier of a", () => AliasTo(A()) with { IsReference = false }),
            ("alias of a opening b", () => new Algorithm.Alias(null, [B()], [], A())),
            ("alias of a declaring X", () => new Algorithm.Alias(null, [], [new("X", BlockA)], A())),
        ];
    }

    /// <summary>
    /// THE ONE CONSTRAINT OF A FINGERPRINT, FIELD BY FIELD: two algorithms the comparison calls one written declaration
    /// share a fingerprint, whichever field holds the same content in another object and whatever the comparison
    /// ignores differs (a span, a front-end mark, the occurrence's own identity and wiring, a member's requirements
    /// when it is not captured, an owner depth below the nearest owner). The table's classes are themselves checked
    /// against the comparison, so a wrong expectation here fails as loudly as a wrong fingerprint. Forms that differ get
    /// different fingerprints too, which is what makes the index a search of one comparison; that half is a matter of
    /// work, so one accidental collision among the pairs is allowed.
    /// </summary>
    [Fact]
    public void Fingerprints_AgreeWhereverTheComparisonDoes_FieldByField()
    {
        var forms = FingerprintForms();
        ExprVariantCatalog.AssertCoversEveryVariant(
            forms.Select(form => form.Build()).OfType<Algorithm.User>().SelectMany(user => user.Output).Select(row => row.GetType().Name),
            "The written forms of the fingerprint test");

        var shared = new WrittenDeclarations.Fingerprints(work: null);
        var collisions = new List<string>();
        var agreeing = 0;
        for (var i = 0; i < forms.Length; i++)
        {
            for (var j = i; j < forms.Length; j++)
            {
                var (left, right) = (forms[i].Build(), forms[j].Build());
                var pair = $"'{forms[i].Class}' (form {i}) and '{forms[j].Class}' (form {j})";
                var same = WrittenDeclarations.Same(left, right);
                Assert.True(same == (forms[i].Class == forms[j].Class), "The comparison's answer for " + pair + " is " + same);
                Assert.Equal(same, WrittenDeclarations.Same(right, left));
                // The numbers mean the same to every instance, whatever each has read before.
                Assert.Equal(Fingerprint(left), shared.Of(left));
                Assert.Equal(Fingerprint(right), shared.Of(right));
                if (same)
                {
                    agreeing++;
                    Assert.True(Fingerprint(left) == Fingerprint(right), "One written declaration has two fingerprints: " + pair);
                }
                else if (Fingerprint(left) == Fingerprint(right))
                {
                    collisions.Add(pair);
                }
            }
        }

        Assert.InRange(agreeing, forms.Length + 20, int.MaxValue);
        Assert.True(collisions.Count <= 1, "Different written declarations share a fingerprint: " + string.Join("; ", collisions));
    }

    /// <summary>
    /// THE ONE CONSTRAINT OVER GENERATED DECLARATIONS: expressions drawn from a small alphabet, nested and sharing nodes,
    /// each generated twice (two graphs of other objects) and held against every other. Wherever the comparison calls
    /// two of them one written declaration their fingerprints are equal, and enough pairs agree for that to be a test.
    /// </summary>
    [Fact]
    public void Fingerprints_NeverSeparateWhatTheComparisonCallsOne_OverGeneratedDeclarations()
    {
        const int Seeds = 160;
        var generated = new List<Algorithm.User>();
        for (var seed = 0; seed < Seeds; seed++)
        {
            // The same seed twice: one written declaration in two graphs.
            generated.Add(Body(GeneratedRow(new Random(seed), depth: 4, [])));
            generated.Add(Body(GeneratedRow(new Random(seed), depth: 4, [])));
        }

        var fingerprints = generated.Select(Fingerprint).ToArray();
        var (agreeing, differing, collisions) = (0, 0, 0);
        for (var i = 0; i < generated.Count; i++)
        {
            for (var j = i + 1; j < generated.Count; j++)
            {
                if (WrittenDeclarations.Same(generated[i], generated[j]))
                {
                    agreeing++;
                    Assert.True(fingerprints[i] == fingerprints[j], $"One written declaration has two fingerprints: generated {i} and {j}");
                }
                else
                {
                    differing++;
                    if (fingerprints[i] == fingerprints[j])
                        collisions++;
                }
            }
        }

        Assert.InRange(agreeing, Seeds, int.MaxValue);
        Assert.InRange(differing, Seeds * Seeds, int.MaxValue);
        Assert.InRange(collisions, 0, 1);
    }

    // One expression over a small alphabet. `made` holds the nodes built so far for this graph: a part is sometimes
    // one of them again, so the graph shares nodes where a tree would repeat them.
    private static Expr GeneratedRow(Random random, int depth, List<Expr> made)
    {
        Expr Part()
            => made.Count > 0 && random.Next(4) == 0 ? made[random.Next(made.Count)] : GeneratedRow(random, depth - 1, made);
        string Name() => random.Next(2) == 0 ? "a" : "b";
        var choice = depth <= 0 ? random.Next(7) : random.Next(18);
        Expr node = choice switch
        {
            0 => N(random.Next(2)),
            1 => new Expr.Num(Literal(random.Next(2) == 0 ? "1.0" : "1")),
            2 => new Expr.StringLiteral(Name()),
            3 => new Expr.BoolLiteral(random.Next(2) == 0),
            4 => R(Name()),
            5 => new Expr.Param(Name()),
            6 => new Expr.EmptySequence(random.Next(2)),
            7 => new Expr.Unary(random.Next(2) == 0 ? UnaryOp.Minus : UnaryOp.Not, Part()),
            8 => new Expr.Binary(random.Next(2) == 0 ? BinaryOp.Add : BinaryOp.Mul, Part(), Part()),
            9 => new Expr.Comparison(Part(), [new ComparisonLink(random.Next(2) == 0 ? ComparisonOp.Lt : ComparisonOp.Eq, Part())]),
            10 => new Expr.Index(Part(), [.. Enumerable.Range(0, random.Next(3)).Select(_ => Part())]),
            11 => new Expr.Capture([.. Enumerable.Range(0, random.Next(3)).Select(_ => Part())]),
            12 => new Expr.ListLiteral([.. Enumerable.Range(0, random.Next(3)).Select(_ => Part())]),
            13 => new Expr.SequenceSpread(Part()),
            14 => random.Next(2) == 0
                ? new Expr.DotCall(Part(), Name())
                : new Expr.DotCall(Part(), Name(), [.. Enumerable.Range(0, random.Next(2)).Select(_ => Part())]),
            15 => new Expr.Call(R(Name()), [.. Enumerable.Range(0, random.Next(3)).Select(_ => Part())]),
            16 => new Expr.SequenceConstruct(Part(), Part()),
            _ => new Expr.AlgorithmExpr(random.Next(2) == 0 ? BlockA : BlockB),
        };
        made.Add(node);
        return node;
    }

    private static readonly Algorithm.User ElaboratedSource = Body(N(0));

    /// <summary>A changed elaboration of <see cref="ElaboratedSource"/>: its row is <paramref name="form"/>.</summary>
    private static Algorithm.User Elaboration(int form) => ElaboratedSource with { Output = OutputBundle.From([N(form)]) };

    /// <summary>
    /// ONE IDENTITY PER DISTINCT ELABORATION, WHATEVER THE ORDER. A pass elaborates one declaration in three ways, each
    /// more than once, in several orders. Two elaborations hold one identity exactly when they agree: the second
    /// elaboration of a form shares the identity of the first even when the pass's first changed elaboration was another
    /// form. Each identity is an elaboration identity of the written declaration, an elaboration that is its source's
    /// written declaration keeps the source's, and the table keeps one elaboration per identity.
    /// </summary>
    [Fact]
    public void AChangedElaboration_SharesTheIdentityOfTheOneItAgreesWith_WhateverTheOrder()
    {
        int[][] orders = [[1, 2, 3, 2, 3, 1], [2, 1, 2, 3, 3, 1], [3, 3, 2, 2, 1, 1], [1, 1, 1, 2, 2, 3], [3, 2, 1, 1, 2, 3], [1, 2, 2, 2, 3, 3]];
        foreach (var order in orders)
        {
            var table = new FrontEndElaborations(conflicting: null);
            var identified = order.Select(form => table.Identify(ElaboratedSource, Elaboration(form))).ToArray();
            for (var i = 0; i < order.Length; i++)
            {
                Assert.True(identified[i].Declaration!.IsElaboration);
                Assert.Same(ElaboratedSource.Declaration, identified[i].Declaration!.Written);
                for (var j = 0; j < order.Length; j++)
                {
                    Assert.True(ReferenceEquals(identified[i].Declaration, identified[j].Declaration) == (order[i] == order[j]),
                        $"[{string.Join(", ", order)}]: elaborations {i} and {j}");
                }
            }

            Assert.Equal(3, table.Own.Count);
            var unchanged = ElaboratedSource with { Output = OutputBundle.From([N(0)]) };
            Assert.Same(unchanged, table.Identify(ElaboratedSource, unchanged));
            Assert.Equal(3, table.Own.Count);
        }
    }

    /// <summary>
    /// The host's own change keeps its identity (<see cref="StaticStructureOperation.ConflictingDeclarations"/>): the
    /// table gives no identity to an elaboration of a declaration the input already holds in two written forms, and
    /// keeps none.
    /// </summary>
    [Fact]
    public void AnElaborationOfADeclarationTheInputHoldsInTwoForms_KeepsItsIdentity()
    {
        var table = new FrontEndElaborations(new HashSet<DeclarationIdentity> { ElaboratedSource.Declaration! });
        var elaboration = Elaboration(1);
        Assert.Same(elaboration, table.Identify(ElaboratedSource, elaboration));
        Assert.Equal(0, table.Own.Count);
    }

    /// <summary>
    /// A DECLARATION WITH MANY DISTINCT ELABORATIONS IS SEARCHED BY FINGERPRINT. A pass elaborates one declaration in
    /// <c>k</c> ways and then each way once more. Every second elaboration shares the identity of its first, and the
    /// comparison's reads of the parameter lists grow in step with <c>k</c>: doubling <c>k</c> doubles what is read. A
    /// search that held each elaboration against every kept one would read four times as much.
    /// </summary>
    [Fact]
    public void ADeclarationWithManyDistinctElaborations_IsSearchedByFingerprint()
    {
        static int Reads(int forms)
        {
            var watched = new List<ComparisonWatched<ParameterPattern>>();
            Algorithm.User Form(int form)
            {
                var parameters = new ComparisonWatched<ParameterPattern>([Capture("p" + form)]);
                watched.Add(parameters);
                return ElaboratedSource with { ParameterPatterns = parameters };
            }

            var table = new FrontEndElaborations(conflicting: null);
            var first = Enumerable.Range(0, forms).Select(form => table.Identify(ElaboratedSource, Form(form))).ToArray();
            Assert.Equal(forms, first.Select(identified => identified.Declaration).Distinct().Count());
            for (var form = forms - 1; form >= 0; form--)
                Assert.Same(first[form].Declaration, table.Identify(ElaboratedSource, Form(form)).Declaration);
            Assert.Equal(forms, table.Own.Count);
            return watched.Sum(parameters => parameters.Reads);
        }

        var (small, medium, large) = (Reads(16), Reads(32), Reads(64));
        // Linear growth, with room for the few fingerprints that may collide: each costs one more comparison.
        Assert.InRange(medium - small, 16 * 8, 16 * 40);
        Assert.InRange(large - medium, 2 * (medium - small) - 40, 2 * (medium - small) + 40);
    }

    /// <summary>
    /// A PROGRAM'S MATERIALIZATIONS READ WHAT ITS PASSES KEPT, AND PUBLISH THEIR OWN. A materialization's table shares
    /// the identity of the program's agreeing elaboration, whichever of the program's it is, keeps what agrees with none
    /// for itself until its operation publishes, and an attempt that publishes nothing leaves the program's table as it
    /// was. Each pass has its own table.
    /// </summary>
    [Fact]
    public void AMaterializationsTable_ReadsWhatTheProgramKept_AndPublishesItsOwn()
    {
        var program = new MaterializedElaborations(conflicting: null);
        var pass = program.BeginProgramPass(ModuleUnitPass.Resolution, default);
        var first = pass.Identify(ElaboratedSource, Elaboration(1));
        var second = pass.Identify(ElaboratedSource, Elaboration(2));
        var third = pass.Identify(ElaboratedSource, Elaboration(3));
        Assert.Same(second.Declaration, pass.Identify(ElaboratedSource, Elaboration(2)).Declaration);
        Assert.Equal(3, program.RetainedEntries);

        var attempt = program.BeginPass(ModuleUnitPass.Resolution, default);
        Assert.Same(third.Declaration, attempt.Identify(ElaboratedSource, Elaboration(3)).Declaration);
        Assert.Same(first.Declaration, attempt.Identify(ElaboratedSource, Elaboration(1)).Declaration);
        var own = attempt.Identify(ElaboratedSource, Elaboration(4));
        var another = attempt.Identify(ElaboratedSource, Elaboration(5));
        Assert.Same(own.Declaration, attempt.Identify(ElaboratedSource, Elaboration(4)).Declaration);
        Assert.NotSame(own.Declaration, another.Declaration);
        Assert.Equal(3, program.RetainedEntries);

        // An attempt that publishes nothing: the next one meets what the program kept and nothing else.
        var unpublished = program.BeginPass(ModuleUnitPass.Resolution, default);
        Assert.NotSame(own.Declaration, unpublished.Identify(ElaboratedSource, Elaboration(4)).Declaration);
        Assert.Same(second.Declaration, unpublished.Identify(ElaboratedSource, Elaboration(2)).Declaration);

        program.Publish(ModuleUnitPass.Resolution, attempt);
        Assert.Equal(5, program.RetainedEntries);
        var later = program.BeginPass(ModuleUnitPass.Resolution, default);
        Assert.Same(own.Declaration, later.Identify(ElaboratedSource, Elaboration(4)).Declaration);
        Assert.Same(another.Declaration, later.Identify(ElaboratedSource, Elaboration(5)).Declaration);
        Assert.Same(first.Declaration, later.Identify(ElaboratedSource, Elaboration(1)).Declaration);
        Assert.Equal(0, later.Own.Count);

        var detection = program.BeginPass(ModuleUnitPass.Detection, default);
        var detected = detection.Identify(ElaboratedSource, Elaboration(1));
        Assert.NotSame(first.Declaration, detected.Declaration);
        Assert.Equal(1, detection.Own.Count);
        Assert.Equal(5, program.RetainedEntries);
    }

    /// <summary>
    /// A SEARCH THAT CANCELLATION STOPS LEAVES THE TABLE AS IT WAS. The program kept three large elaborations of one
    /// declaration; a materialization whose token is cancelled asks for one of them and is stopped while the kept ones
    /// are read. It kept nothing, and the next materialization finds every kept elaboration.
    /// </summary>
    [Fact]
    public void ASearchThatCancellationStops_LeavesTheTableAsItWas()
    {
        static Algorithm.User Large(int form)
            => ElaboratedSource with { Output = OutputBundle.From([.. Enumerable.Range(0, 8 * AstStructuralPreflight.CancellationCheckpointEdges).Select(row => N(row == 7 ? form : 1))]) };
        var program = new MaterializedElaborations(conflicting: null);
        var pass = program.BeginProgramPass(ModuleUnitPass.Exposure, default);
        var kept = Enumerable.Range(1, 3).Select(form => pass.Identify(ElaboratedSource, Large(form))).ToArray();
        Assert.Equal(3, kept.Select(identified => identified.Declaration).Distinct().Count());

        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();
        var stopped = program.BeginPass(ModuleUnitPass.Exposure, cancelled.Token);
        foreach (var form in new[] { 3, 1, 4 })
            Assert.Throws<OperationCanceledException>(() => stopped.Identify(ElaboratedSource, Large(form)));
        Assert.Equal(0, stopped.Own.Count);
        Assert.Equal(3, program.RetainedEntries);

        var next = program.BeginPass(ModuleUnitPass.Exposure, default);
        for (var form = 3; form >= 1; form--)
            Assert.Same(kept[form - 1].Declaration, next.Identify(ElaboratedSource, Large(form)).Declaration);
        Assert.True(next.Identify(ElaboratedSource, Large(4)).Declaration!.IsElaboration);
        Assert.Equal(1, next.Own.Count);
    }
}
