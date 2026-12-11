using System.Globalization;
using System.Numerics;

namespace KatLang.Tests;

/// <summary>
/// WHAT IS WRITTEN IN AN EXPRESSION (THE ONE DECLARATION RULE, <see cref="WrittenDeclarations"/>; FWD-03): the
/// comparison of two written expressions that decides whether two algorithms of one declaration identity are one
/// written declaration (<see cref="WrittenDeclarations.SameWritten"/>): an alias's target, a row, an <c>open</c> target.
/// It is structural and blind to source positions and front-end metadata, compares a written block by its declaration
/// identity and a numeric literal by its stored representation, and agrees with the comparison Lean makes of the
/// encoded expressions. The refusals and controls of whole programs, on every entry, are the rows of
/// <see cref="DeclarationAdmissionTests"/>. Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c>,
/// <c>KatLangArityLaws/AliasDeclarationConverse.lean</c>; the differential rows are HP-34 and HP-36.
/// </summary>
public sealed class AliasDeclarationConflictAdmissionTests
{
    // ----- witnesses ---------------------------------------------------------------------------

    private static Algorithm.User Block(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));

    /// <summary><c>{ public q = 7 ⏎ 5 }</c>.</summary>
    private static Algorithm.User Five()
        => new(null, [], [], [new Property("q", Block(new Expr.Num(7)), IsPublic: true)], [new Expr.Num(5)]);

    /// <summary><c>C = { public m = … ⏎ 0 }</c>.</summary>
    private static Algorithm.User Holder(Algorithm member, params Property[] more)
        => new(null, [], [], [new Property("m", member, IsPublic: true), .. more], [new Expr.Num(0)]);

    private static Algorithm.User FiveHolder() => Holder(Five());

    /// <summary><c>A = R.m</c>, its SYN_W copy <c>R = C</c> (same declaration) and SYN_C1's fresh <c>R = C</c>.</summary>
    private sealed record Witness(Algorithm.Alias A, Algorithm.Alias Copied, Algorithm.Alias Fresh)
    {
        public static Witness Create()
        {
            var a = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("R"), "m"));
            return new(a, a with { Target = new Expr.Resolve("C") }, new Algorithm.Alias(null, [], [], new Expr.Resolve("C")));
        }
    }

    private static Expr Root(Algorithm.Alias a, Algorithm r, Algorithm c, params Expr[] rows)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", a), new Property("R", r), new Property("C", c)], OutputBundle.From(rows)));

    private static Expr ReadA() => new Expr.Resolve("A");

    private static string Describe(EvalResult<Result> result) => DeclarationAdmissionTests.Describe(result);

    // ----- the comparison ------------------------------------------------------------------------

    [Fact]
    public void SharedTargetSubexpressionsCompareByTheirWrittenContents()
    {
        static Expr Shared(Expr leaf)
        {
            for (var level = 0; level < 8; level++)
                leaf = new Expr.Binary(BinaryOp.Add, leaf, leaf);
            return leaf;
        }
        Assert.True(WrittenDeclarations.SameWritten(Shared(new Expr.Resolve("n")), Shared(new Expr.Resolve("n"))));
        Assert.False(WrittenDeclarations.SameWritten(Shared(new Expr.Resolve("n")), Shared(new Expr.Resolve("m"))));
    }

    [Fact]
    public void ReachingOneOwnerThroughSharedBranchesDoesNotRepeatItsWholeScan()
    {
        var w = Witness.Create();
        Algorithm shared = Block(new Expr.AlgorithmExpr(w.A));
        for (var level = 0; level < 9; level++)
        {
            var left = Block(new Expr.AlgorithmExpr(shared));
            var right = Block(new Expr.AlgorithmExpr(shared));
            shared = Block(new Expr.AlgorithmExpr(left), new Expr.AlgorithmExpr(right));
        }
        // A second occurrence of the alias, an unchanged copy: the scan compares it once and holds.
        var program = Block(new Expr.AlgorithmExpr(shared),
            new Expr.AlgorithmExpr(Block(new Expr.AlgorithmExpr(w.A with { }))));
        using var source = new CancellationTokenSource();
        var observations = new FrontEndTraversalObservations();
        Assert.Null(WrittenDeclarations.FindConflict(new Expr.AlgorithmExpr(program),
            new ValidationWork(observations, source.Token)));
        // Fewer than five 1,024-edge blocks suffice for the distinct bodies and their edges.
        Assert.InRange(observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock), 0, 4);
    }

    [Fact]
    public void RuntimeTargetDiagnosticUsesTheSameCoreKindsAsLean()
    {
        var first = new Algorithm.Alias(null, [], [], new Expr.Num(1));
        var second = first with { Target = new Expr.StringLiteral("two") };
        var error = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(Root(first, second, Five(), new Expr.Num(0))).Error);
        Assert.Equal(DeclarationAdmissionTests.AliasTargetMessage("(num)", "(stringLiteral)"), error.Reason);
    }

    [Fact]
    public void BlocksInTargets_AreComparedByDeclaration()
    {
        var holder = FiveHolder();
        Algorithm.Alias Through(Algorithm block) => new(null, [], [], new Expr.DotCall(new Expr.AlgorithmExpr(block), "m"));
        var reused = Through(holder);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", reused), new Property("B", reused with { Target = new Expr.DotCall(new Expr.AlgorithmExpr(holder with { }), "m") })],
            [new Expr.Num(0)]))));
        var conflict = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(
            new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("A", reused), new Property("B", reused with { Target = new Expr.DotCall(new Expr.AlgorithmExpr(FiveHolder()), "m") })],
                [new Expr.Num(0)]))));
        Assert.Equal(DeclarationField.AliasTarget, conflict.Field);
    }

    [Fact]
    public void SameWrittenTarget_IsStructuralAndPositionBlind()
    {
        var span = new SourceSpan(new SourcePosition(2, 1), new SourcePosition(2, 4));
        Assert.True(WrittenDeclarations.SameWritten(
            new Expr.DotCall(new Expr.Resolve("R"), "m") { Span = span }, new Expr.DotCall(new Expr.Resolve("R"), "m")));
        Assert.False(WrittenDeclarations.SameWritten(new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.Resolve("C")));
        Assert.False(WrittenDeclarations.SameWritten(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "n")));
        Assert.False(WrittenDeclarations.SameWritten(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "m") { LexicalFallback = new Expr.Param("m") }));
        Assert.False(WrittenDeclarations.SameWritten(
            new Expr.DotCall(new Expr.Resolve("R"), "m"), new Expr.DotCall(new Expr.Resolve("R"), "m", [])));
        Assert.True(WrittenDeclarations.SameWritten(
            new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.@tick)), new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.@tick))));
    }

    // ----- the written-target representation against Lean's ---------------------------------------
    //
    // Lean compares PRINTED written target views (`aliasTargetsAgree`, `Expr.writtenTargetView`) of the ENCODED targets.
    // Three classes of evidence, kept apart: the kernel theorems and interpreter guards of
    // `KatLangArityLaws/AliasDeclarationConverse.lean` (Lean alone), the end-to-end rows HP-36 of the host-parent
    // differential (both engines on one host tree), and the C#-only checks below. Equal Lean encodings make equal views,
    // so Lean agrees with itself on them (`agree_refl`). Block identities are allocated within one encoding,
    // so a block comparison has to encode the two occurrences together (HP-36f/g/h).

    private static SourceSpan Line(int line) => new(new SourcePosition(line, 1), new SourcePosition(line, 2));

    private static void AssertSameWrittenTarget(Expr left, Expr right, bool expected, string label)
    {
        Assert.True(expected == WrittenDeclarations.SameWritten(left, right), $"{label}: left/right");
        Assert.True(expected == WrittenDeclarations.SameWritten(right, left), $"{label}: right/left");
    }

    [Fact]
    public void SameWrittenTarget_IgnoresTheMetadataTheLeanEncodingOmits()
    {
        // Spans everywhere, the member span, an explicit default fallback, the spread marker's span and a recovery
        // literal's provenance: one written target in C#, one encoded Lean target (so one view).
        var pairs = new (string Label, Expr Left, Expr Right)[]
        {
            ("name span", new Expr.Resolve("C") { Span = Line(1) }, new Expr.Resolve("C")),
            ("dot edge spans and default fallback", new Expr.DotCall(new Expr.Resolve("R") { Span = Line(2) }, "m")
                { Span = Line(3), MemberSpan = Line(4), LexicalFallback = new Expr.Resolve("m") { Span = Line(5) } },
                new Expr.DotCall(new Expr.Resolve("R"), "m")),
            ("spread marker", new Expr.SequenceSpread(new Expr.Resolve("X")) { SpreadMarkerSpan = Line(6) },
                new Expr.SequenceSpread(new Expr.Resolve("X"))),
            ("inserted spread", new Expr.SequenceSpread(new Expr.Resolve("X")) { InsertedFor = new("A", Line(6)) },
                new Expr.SequenceSpread(new Expr.Resolve("X"))),
            ("elaborated miss selection", new Expr.DotCall(new Expr.Resolve("R"), "m")
                { ElaboratedMissSelection = LexicalFallbackSelection.Always }, new Expr.DotCall(new Expr.Resolve("R"), "m")),
            ("recovery literal", new Expr.StringLiteral("a") { IsRecoveryLiteral = true }, new Expr.StringLiteral("a")),
            ("operator and call spans", new Expr.Binary(BinaryOp.Add, new Expr.Call(new Expr.Resolve("F") { Span = Line(7) },
                    [new Expr.Num(1) { Span = Line(8) }]) { Span = Line(9) }, new Expr.Param("x")) { Span = Line(10) },
                new Expr.Binary(BinaryOp.Add, new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(1)]), new Expr.Param("x"))),
        };
        foreach (var (label, left, right) in pairs)
        {
            AssertSameWrittenTarget(left, right, expected: true, label);
            Assert.True(LeanAstEncoder.EncodeExpr(left) == LeanAstEncoder.EncodeExpr(right), $"{label}: the Lean encodings differ");
        }
    }

    [Fact]
    public void SameWrittenTarget_ComparesEncodedExpressionFields()
    {
        static Expr R(string name) => new Expr.Resolve(name);
        static Expr N(int value) => new Expr.Num(value);
        static Expr Compare(ComparisonOp op, params Expr[] operands)
            => new Expr.Comparison(operands[0], [.. operands.Skip(1).Select(operand => new ComparisonLink(op, operand))]);

        // Change the constructor, a scalar field, a child or the length of a list. The differences here are in
        // encoder text. AliasDeclarationConverse § 9 and HP-36 exercise the Lean comparison on concrete examples.
        var differing = new (string Label, Expr Left, Expr Right)[]
        {
            ("name", R("C"), R("D")),
            ("name against parameter", R("C"), new Expr.Param("C")),
            ("parameter name", new Expr.Param("x"), new Expr.Param("y")),
            ("number", N(1), N(2)),
            ("literal kind", N(1), new Expr.StringLiteral("1")),
            ("string", new Expr.StringLiteral("a"), new Expr.StringLiteral("b")),
            ("boolean", new Expr.BoolLiteral(true), new Expr.BoolLiteral(false)),
            ("empty sequence depth", new Expr.EmptySequence(0), new Expr.EmptySequence(1)),
            ("unary operator", new Expr.Unary(UnaryOp.Minus, N(1)), new Expr.Unary(UnaryOp.Not, N(1))),
            ("unary operand", new Expr.Unary(UnaryOp.Minus, N(1)), new Expr.Unary(UnaryOp.Minus, N(2))),
            ("binary operator", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Sub, N(1), N(2))),
            ("binary left", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Add, N(3), N(2))),
            ("binary right", new Expr.Binary(BinaryOp.Add, N(1), N(2)), new Expr.Binary(BinaryOp.Add, N(1), N(3))),
            ("comparison first", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(3), N(2))),
            ("comparison operator", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Le, N(1), N(2))),
            ("comparison operand", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(1), N(3))),
            ("comparison links", Compare(ComparisonOp.Lt, N(1), N(2)), Compare(ComparisonOp.Lt, N(1), N(2), N(3))),
            ("index selector", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("X"), [N(1)])),
            ("index target", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("Y"), [N(0)])),
            ("index selector count", new Expr.Index(R("X"), [N(0)]), new Expr.Index(R("X"), [N(0), N(1)])),
            ("join left", new Expr.SequenceConstruct(N(1), N(2)), new Expr.SequenceConstruct(N(3), N(2))),
            ("join right", new Expr.SequenceConstruct(N(1), N(2)), new Expr.SequenceConstruct(N(1), N(3))),
            ("spread against operand", new Expr.SequenceSpread(R("X")), R("X")),
            ("spread operand", new Expr.SequenceSpread(R("X")), new Expr.SequenceSpread(R("Y"))),
            ("list against capture", new Expr.ListLiteral([N(1), N(2)]), new Expr.Capture([N(1), N(2)])),
            ("list order", new Expr.ListLiteral([N(1), N(2)]), new Expr.ListLiteral([N(2), N(1)])),
            ("list length", new Expr.ListLiteral([N(1)]), new Expr.ListLiteral([N(1), N(2)])),
            ("capture order", new Expr.Capture([N(1), N(2)]), new Expr.Capture([N(2), N(1)])),
            ("capture length", new Expr.Capture([N(1)]), new Expr.Capture([N(1), N(2)])),
            ("call argument", new Expr.Call(R("F"), [N(1)]), new Expr.Call(R("F"), [N(2)])),
            ("argument count", new Expr.Call(R("F"), []), new Expr.Call(R("F"), [N(1)])),
            ("callee", new Expr.Call(R("F"), [N(1)]), new Expr.Call(R("G"), [N(1)])),
            ("dot member", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "n")),
            ("dot target", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("S"), "m")),
            ("dot fallback", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "m") { LexicalFallback = new Expr.Param("m") }),
            ("dot argument bundle", new Expr.DotCall(R("R"), "m"), new Expr.DotCall(R("R"), "m", OutputBundle.Empty)),
            ("dot arguments", new Expr.DotCall(R("R"), "m", [N(1)]), new Expr.DotCall(R("R"), "m", [N(2)])),
            ("dot argument count", new Expr.DotCall(R("R"), "m", []), new Expr.DotCall(R("R"), "m", [N(1)])),
        };
        foreach (var (label, left, right) in differing)
        {
            AssertSameWrittenTarget(left, right, expected: false, label);
            Assert.True(LeanAstEncoder.EncodeExpr(left) != LeanAstEncoder.EncodeExpr(right), $"{label}: the Lean encodings agree");
            // A rebuilt copy of either side is the same written target and the same encoding.
            AssertSameWrittenTarget(left, left with { }, expected: true, label + " (copy)");
            Assert.Equal(LeanAstEncoder.EncodeExpr(left), LeanAstEncoder.EncodeExpr(left with { }));
        }
    }

    [Fact]
    public void SameWrittenTarget_ModuleMarkOnACopy()
    {
        // Only internal code can change the module mark. C# keeps the block declaration on this deliberately
        // inconsistent copy. The encoder emits the tags compared by the module/shared guard in Lean.
        var body = Block(new Expr.Num(1));
        var first = new Expr.AlgorithmExpr(body);
        var copy = new Expr.AlgorithmExpr(body with { IsModuleElaborated = true });
        AssertSameWrittenTarget(first, copy, expected: true, "one declaration");
        var encoding = LeanAstEncoder.EncodeExpr(new Expr.Capture([first, copy]));
        Assert.Contains("(.shared 0)", encoding, StringComparison.Ordinal);
        Assert.Contains("(.module 0)", encoding, StringComparison.Ordinal);
    }

    [Fact]
    public void SameWrittenTarget_DecidesHostInputsThatTheLeanEncoderRefuses()
    {
        // Exercise the standalone C# comparison. Each right-hand input is outside the evaluator encoder's domain.
        // Numbers outside the Lean Int model are the next section's rows.
        var cases = new (string Label, Expr Left, Expr Right, bool Same)[]
        {
            ("grace", new Expr.Grace(new Expr.Resolve("x"), 1), new Expr.Grace(new Expr.Resolve("x"), 1), true),
            ("grace weight", new Expr.Grace(new Expr.Resolve("x"), 1), new Expr.Grace(new Expr.Resolve("x"), 2), false),
            ("native", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("f", ["a"]), true),
            ("native argument names", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("f", ["b"]), false),
            ("native name", new Expr.NativeCall("f", ["a"]), new Expr.NativeCall("g", ["a"]), false),
            ("builtin", new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)),
                new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)), true),
            ("builtin id", new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.count)),
                new Expr.AlgorithmExpr(new Algorithm.Builtin(BuiltinId.sum)), false),
            ("negative depth", new Expr.EmptySequence(-1), new Expr.EmptySequence(-1), true),
            ("invalid unary tag", new Expr.Unary(UnaryOp.Minus, new Expr.Num(1)),
                new Expr.Unary((UnaryOp)(-1), new Expr.Num(1)), false),
            ("lone surrogate", new Expr.StringLiteral("\uD800"), new Expr.StringLiteral("\uD801"), false),
            ("control in a name", new Expr.Resolve("x\0"), new Expr.Resolve("x\0"), true),
        };
        foreach (var (label, left, right, same) in cases)
        {
            AssertSameWrittenTarget(left, right, same, label);
            Assert.Throws<NotSupportedException>(() => LeanAstEncoder.EncodeExpr(right));
        }
    }

    // ----- numeric literals: the stored representation ---------------------------------------------------------------
    //
    // A number written in an expression, at any depth outside a written block, is ONE literal exactly when it stores the
    // same Decimal128 representation, all 128 bits
    // (WrittenDeclarations.SameLiteralRepresentation), whatever spelling or rendered text produced it. The rule
    // decides admission only: `==` still evaluates value equality. Lean's literal is an Int, so the encoder prints a
    // number in these positions only in the representation its digits parse to
    // (LeanAstEncoderTests.AliasPositionNumbers_AreEncodedOnlyInTheRepresentationTheirDigitsParseTo). Every row here that
    // tells two representations of one value apart, or holds a NaN, an infinity, a negative zero or a quantum, is
    // C#-only coverage; HP-36u/v run the encodable surface, a number inside a static target, on both engines.

    private static Decimal128 Literal(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);

    private static Decimal128 FromBits(ulong upper, ulong lower = 0)
        => System.Runtime.CompilerServices.Unsafe.BitCast<UInt128, Decimal128>(new UInt128(upper, lower));

    // BID NaNs: the combination field 11111, then the signaling bit; the payload is the trailing significand.
    private static Decimal128 QuietNaN() => FromBits(0x7C00_0000_0000_0000);

    private static Decimal128 NegativeQuietNaN() => FromBits(0xFC00_0000_0000_0000);

    private static Decimal128 QuietNaNWithPayload() => FromBits(0x7C00_0000_0000_0000, 1);

    private static Decimal128 SignalingNaN() => FromBits(0x7E00_0000_0000_0000);

    /// <summary><c>R.m</c> whose dot edge falls back to the literal <paramref name="fallback"/> instead of <c>m</c>: a
    /// static target, so the walk admits it, holding a number.</summary>
    private static Expr.DotCall MemberOr(Decimal128 fallback)
        => new(new Expr.Resolve("R"), "m") { LexicalFallback = new Expr.Num(fallback) };

    private static Algorithm.Alias AliasTo(Expr target) => new(null, [], [], target);

    [Fact]
    public void SameWrittenTarget_ComparesNumbersByTheirStoredRepresentation()
    {
        // OneLiteral is the written-target verdict; ValueEqual is Decimal128 value equality, which it does not follow.
        var rows = new (string Label, Decimal128 Left, Decimal128 Right, bool OneLiteral, bool ValueEqual)[]
        {
            // One representation is one literal, whatever produced it.
            ("one value parsed twice", Literal("1"), Literal("1"), true, true),
            ("an integer conversion and its parsed digits", 1, Literal("1"), true, true),
            ("two spellings of one representation", Literal("1e3"), Literal("1E+3"), true, true),
            ("one quantum", Literal("1.0"), Literal("1.0"), true, true),
            ("negative zero, by constant and by parse", Decimal128.NegativeZero, Literal("-0"), true, true),
            ("identical NaNs", Decimal128.NaN, NegativeQuietNaN(), true, true),
            ("identical NaN payloads", QuietNaNWithPayload(), QuietNaNWithPayload(), true, true),
            ("identical signaling NaNs", SignalingNaN(), SignalingNaN(), true, true),
            ("identical infinities", Decimal128.PositiveInfinity, Decimal128.PositiveInfinity, true, true),
            // One value in two representations is two literals.
            ("quantum", Literal("1"), Literal("1.0"), false, true),
            ("rendered alike: 1000 and 1e3", Literal("1000"), Literal("1e3"), false, true),
            ("rendered alike: 10e2 and 1e3", Literal("10e2"), Literal("1e3"), false, true),
            ("zero and 0.0", Decimal128.Zero, Literal("0.0"), false, true),
            ("zero and 0e5", Decimal128.Zero, Literal("0e5"), false, true),
            ("signed zero", Decimal128.Zero, Decimal128.NegativeZero, false, true),
            ("NaN sign", QuietNaN(), NegativeQuietNaN(), false, true),
            ("NaN payload", QuietNaN(), QuietNaNWithPayload(), false, true),
            ("quiet and signaling NaN", QuietNaN(), SignalingNaN(), false, true),
            // Two values: two literals.
            ("two values", Literal("1"), Literal("2"), false, false),
            ("two fractions", Literal("1.5"), Literal("2.5"), false, false),
            ("two infinities", Decimal128.PositiveInfinity, Decimal128.NegativeInfinity, false, false),
        };
        foreach (var (label, left, right, oneLiteral, valueEqual) in rows)
        {
            AssertSameWrittenTarget(new Expr.Num(left), new Expr.Num(right), oneLiteral, label);
            Assert.True(valueEqual == left.Equals(right), $"{label}: Decimal128 value equality");
        }
    }

    [Fact]
    public void SameWrittenTarget_ComparesRepresentationsAnywhereInTheTargetButInABlock()
    {
        Expr Call(Decimal128 value) => new Expr.Call(new Expr.Resolve("F"), [new Expr.Num(value)]);
        var rows = new (string Label, Expr Left, Expr Right, bool Same)[]
        {
            ("dot edge fallback", MemberOr(1), MemberOr(Literal("1.0")), false),
            ("dot edge fallback rebuilt", MemberOr(1), MemberOr(Literal("1")), true),
            ("dot edge arguments", new Expr.DotCall(new Expr.Resolve("R"), "m", [new Expr.Num(Literal("1000"))]),
                new Expr.DotCall(new Expr.Resolve("R"), "m", [new Expr.Num(Literal("1e3"))]), false),
            ("call argument", Call(Decimal128.Zero), Call(Decimal128.NegativeZero), false),
            ("call argument NaN", Call(QuietNaN()), Call(QuietNaN()), true),
            ("index selector", new Expr.Index(new Expr.Resolve("X"), [new Expr.Num(Literal("1"))]),
                new Expr.Index(new Expr.Resolve("X"), [new Expr.Num(Literal("1.0"))]), false),
            ("nested list", new Expr.ListLiteral([new Expr.Num(1), new Expr.ListLiteral([new Expr.Num(QuietNaN())])]),
                new Expr.ListLiteral([new Expr.Num(1), new Expr.ListLiteral([new Expr.Num(NegativeQuietNaN())])]), false),
        };
        foreach (var (label, left, right, same) in rows)
            AssertSameWrittenTarget(left, right, same, label);

        // A block in a target is its declaration: a copy whose row holds another representation is the same block here.
        // (The copy is an occurrence of the block's declaration in its own right, and its rows are compared there.)
        var block = Block(new Expr.Num(1));
        AssertSameWrittenTarget(new Expr.DotCall(new Expr.AlgorithmExpr(block), "m"),
            new Expr.DotCall(new Expr.AlgorithmExpr(block with { Output = OutputBundle.From([new Expr.Num(Literal("1.0"))]) }), "m"),
            expected: true, "block row");

        // An alias's own open targets are compared the same way.
        var opening = new Algorithm.Alias(null, [Call(1)], [], new Expr.Resolve("G"));
        Assert.Equal(DeclarationField.AliasOpens, WrittenDeclarations.Difference(opening, opening with { Opens = [Call(Literal("1.0"))] }));
        Assert.Null(WrittenDeclarations.Difference(opening, opening with { Opens = [Call(Literal("1"))] }));
    }

    /// <summary>The level holding <c>A</c>, <c>B</c> (a copy of <c>A</c> or a fresh alias) and <c>R = { public m = … }</c>,
    /// reading <c>A + B</c>.</summary>
    private static Expr LiteralLevel(Algorithm.Alias a, Algorithm.Alias b)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", a), new Property("B", b), new Property("R", FiveHolder())],
            [new Expr.Binary(BinaryOp.Add, ReadA(), new Expr.Resolve("B"))]));

    [Fact]
    public void LiteralRepresentationRefusals_AreTheConflictOrTheWalksTargetRefusal()
    {
        // The observed diagnostics, pinned as text: the conflict names both targets by their short names, so two
        // representations of one literal print alike in it; the walk names the refused target.
        var a = AliasTo(new Expr.Num(1));
        var conflict = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(LiteralLevel(a, a with { Target = new Expr.Num(Literal("1.0")) })));
        Assert.Same(a, conflict.First);
        Assert.Equal(DeclarationField.AliasTarget, conflict.Field);
        Assert.Equal(
            "callable aliases with targets (num) and (num) share one declaration identity; "
            + "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)",
            Evaluator.DeclarationConflictMessage(conflict.Field, conflict.First, conflict.Conflicting));
        Assert.IsType<PreEvaluationAstViolation.AliasTargetNotStaticPath>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(LiteralLevel(a, a with { Target = new Expr.Num(Literal("1")) })));
        Assert.Equal("callable alias target 1 is not a name or a declared member path",
            Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1)));
    }

    [Fact]
    public void RuntimeAliasReceiver_UsesStoredLiteralRepresentation()
    {
        // The walk accepts this runtime target shape. The output leaves both aliases unused.
        static Expr Target(Decimal128 value) => new Expr.DotCall(new Expr.Num(value), "Algorithm");
        var alias = AliasTo(Target(1));
        var copy = alias with { Target = Target(Literal("1.0")) };
        var conflict = Evaluator.Run(Root(alias, copy, FiveHolder(), new Expr.Num(7)));
        var error = Assert.IsType<EvalError.IllegalInEval>(conflict.Error);
        Assert.Equal(Evaluator.DeclarationConflictMessage(DeclarationField.AliasTarget, alias, copy), error.Reason);

        var matching = Evaluator.Run(Root(alias, alias with { Target = Target(Literal("1")) }, FiveHolder(), new Expr.Num(7)));
        Assert.Equal("ok 7", Describe(matching));
    }

    [Fact]
    public void NumericEquality_IsUnchanged()
    {
        // `==` compares values, not written representations: the written-target rule changes no evaluation.
        var source = Assert.IsType<RunResult.Success>(KatLangEngine.Run("1 == 1.0, 1000 == 1e3, 1 != 1.0, 1.0 + 2.0"));
        Assert.Equal("S[true, true, false, 3.0]", SemanticExplorerHarness.Neutral(source.Value));
        static Expr Equal(Decimal128 left, Decimal128 right)
            => new Expr.Comparison(new Expr.Num(left), [new ComparisonLink(ComparisonOp.Eq, new Expr.Num(right))]);
        var host = Evaluator.Run(new Expr.ListLiteral([Equal(Decimal128.Zero, Decimal128.NegativeZero), Equal(Literal("0"), Literal("0e5"))]));
        Assert.Equal("ok L[true, true]", Describe(host));
    }

    [Fact]
    public void SourcePrograms_AreAdmittedUnchanged()
    {
        var result = KatLangEngine.Run("F() = {\n    public m = 5\n    R = F\n    A = R.m\n    P = A + 0\n    P\n}\nF()");
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal("5", SemanticExplorerHarness.Neutral(success.Value));
    }

    // ----- the admission walk's gate --------------------------------------------------------------

    [Fact]
    public void AdmissionWalk_ProvesAgreementOrSendsTheRunToTheExactScan()
    {
        static bool Agree(Expr program)
        {
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts));
            return facts.DeclarationsAgree;
        }

        var witness = Witness.Create();
        Assert.False(Agree(Root(witness.A, witness.Copied, FiveHolder(), ReadA())));
        Assert.True(Agree(Root(witness.A, witness.Fresh, FiveHolder(), ReadA())));
        var b = new Algorithm.Alias(null, [], [], new Expr.Resolve("C"));
        Assert.True(Agree(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("B", b with { }), new Property("C", Five())], [new Expr.Num(0)]))));
        // A fresh Resolve node with the same spelling triggers preflight. The candidate
        // comparison establishes written agreement before a context comparison is needed.
        var rebuilt = Root(b, b with { Target = new Expr.Resolve("C") }, FiveHolder(), ReadA());
        Assert.False(Agree(rebuilt));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(rebuilt));

        // Two objects of one declaration in two levels: the exact scan decides, and refuses a changed target wherever it stands.
        Expr AcrossLevels(Algorithm.Alias nested) => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", b), new Property("L", new Algorithm.User(null, [], [], [new Property("A", nested)], [new Expr.Num(0)]))],
            [new Expr.Num(0)]));
        Assert.False(Agree(AcrossLevels(b with { Target = new Expr.Resolve("C") })));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(AcrossLevels(b with { Target = new Expr.Resolve("C") })));
        Assert.False(Agree(AcrossLevels(b with { Target = new Expr.Resolve("D") })));
        Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(AcrossLevels(b with { Target = new Expr.Resolve("D") })));
    }
}
