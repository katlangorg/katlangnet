using static KatLang.Tests.AliasDeclarationConflictAdmissionTests;

namespace KatLang.Tests;

/// <summary>
/// FWD-03 alias declaration FIELDS (owner decision of 2026-12-07, option 2): within one declaring level, two aliases of
/// ONE declaration (<see cref="Algorithm.Declaration"/>) with ONE written target must also agree on their kind
/// (<see cref="Algorithm.Alias.IsReference"/>), their own <c>open</c> targets and their own declarations
/// (<see cref="AliasDeclarationTargets.FieldDifference"/>). A host that copies an alias (<c>with</c>, which keeps the
/// declaration) and changes one of them is refused before evaluation with a message naming the field and the correction
/// (<see cref="PreEvaluationAstViolation.AliasDeclarationFieldConflict"/>); a newly constructed alias (a fresh identity)
/// runs and shows what the changed field decides. The matched witnesses share the written target <c>G</c>: a transparent
/// reference switched into a carrier (where <c>A.X</c> looks for <c>X</c>), a lookup-relevant <c>open</c>, and an exposed
/// member. Every case runs on every prebuilt-AST route, synchronous and asynchronous
/// (<see cref="AliasDeclarationConflictAdmissionTests.Route"/>). Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c> § 4,
/// <c>KatLangArityLaws/ValidationFrameGuards.lean</c>; the differential rows are HP-37.
/// </summary>
public sealed class AliasDeclarationFieldAdmissionTests
{
    private static string Message(string target, string difference, string change)
        => $"callable aliases with target {target} share one declaration identity in one declaring scope but differ in "
            + $"{difference}; give the changed copy a fresh declaration identity "
            + $"(construct a new alias instead of copying one and changing {change})";

    private static readonly string KindMessage = Message("G",
        "kind (the first is a transparent reference, the other a structural forwarding carrier)", "its kind");

    private static readonly string CarrierFirstKindMessage = Message("G",
        "kind (the first is a structural forwarding carrier, the other a transparent reference)", "its kind");

    private static readonly string OpensMessage = Message("G", "their open targets", "its open targets");

    private static readonly string DeclarationsMessage = Message("G", "their own declarations", "its declarations");

    // ----- witnesses ---------------------------------------------------------------------------

    private static Algorithm.User Block(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));

    /// <summary><c>{ public X = v ⏎ 0 }</c>.</summary>
    private static Algorithm.User GWith(int v)
        => new(null, [], [], [new Property("X", Block(new Expr.Num(v)), IsPublic: true)], [new Expr.Num(0)]);

    /// <summary><c>{ public G = { public X = v ⏎ 0 } ⏎ 0 }</c>, a library an alias can open.</summary>
    private static Algorithm.User Library(int v)
        => new(null, [], [], [new Property("G", GWith(v), IsPublic: true)], [new Expr.Num(0)]);

    private static Expr ReadX(string alias) => new Expr.DotCall(new Expr.Resolve(alias), "X");

    private static Expr Tick() => new Expr.Call(new Expr.Resolve("tick"), []);

    /// <summary>A reference <c>A = G</c>.</summary>
    private static Algorithm.Alias Reference(params Expr[] opens) => new(null, opens, [], new Expr.Resolve("G"));

    /// <summary>A carrier <c>A = { G }</c> with the own declarations <paramref name="members"/>.</summary>
    private static Algorithm.Alias Carrier(params Property[] members)
        => new(null, [], members, new Expr.Resolve("G")) { IsReference = false };

    private static Property PublicX(int v) => new("X", Block(new Expr.Num(v)), IsPublic: true);

    /// <summary>The level holding <c>G = { public X = 1 }</c>, <c>A</c> and <c>B</c>, reading <c>A.X</c> and <c>B.X</c>.</summary>
    private static Expr KindLevel(Algorithm a, Algorithm b, params Expr[] firstRows)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("G", GWith(1)), new Property("A", a), new Property("B", b)],
            OutputBundle.From([.. firstRows, ReadX("A"), ReadX("B")])));

    /// <summary>The level holding the libraries <c>L1</c> and <c>L2</c>, <c>A</c> and <c>B</c>, but no <c>G</c>.</summary>
    private static Expr OpenLevel(Algorithm a, Algorithm b)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("L1", Library(1)), new Property("L2", Library(2)), new Property("A", a), new Property("B", b)],
            OutputBundle.From([ReadX("A"), ReadX("B")])));

    /// <summary>The refused copies: a program and the message of its first diagnostic.</summary>
    public static TheoryData<string> RefusedCases => new(RefusedTable.Keys);

    private static readonly Dictionary<string, (Func<Expr> Program, string Message)> RefusedTable = new()
    {
        // The kind decides where A.X looks for X: the copy switched into a carrier would read its own declarations.
        ["reference copied into a carrier"] = (() =>
        {
            var a = Reference();
            return KindLevel(a, a with { IsReference = false });
        }, KindMessage),
        ["carrier copied into a reference"] = (() =>
        {
            var a = Carrier();
            return KindLevel(a, a with { IsReference = true });
        }, CarrierFirstKindMessage),
        // A lookup-relevant open: the alias's own open decides which G its target names.
        ["open changed"] = (() =>
        {
            var a = Reference(new Expr.Resolve("L1"));
            return OpenLevel(a, a with { Opens = [new Expr.Resolve("L2")] });
        }, OpensMessage),
        ["open added"] = (() =>
        {
            var a = Reference(new Expr.Resolve("L1"));
            return OpenLevel(a, a with { Opens = [new Expr.Resolve("L1"), new Expr.Resolve("L2")] });
        }, OpensMessage),
        // An exposed member: a carrier's own declarations are its members.
        ["member replaced"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [PublicX(2)] });
        }, DeclarationsMessage),
        ["member made private"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { IsPublic = false }] });
        }, DeclarationsMessage),
        ["member renamed"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { Name = "Y" }] });
        }, DeclarationsMessage),
        ["member added"] = (() =>
        {
            var a = Carrier();
            return KindLevel(a, a with { Properties = [PublicX(2)] });
        }, DeclarationsMessage),
        // Refused before evaluation and publication although a row would tick first.
        ["kind behind a tick"] = (() =>
        {
            var a = Reference();
            return KindLevel(a, a with { IsReference = false }, Tick());
        }, KindMessage),
    };

    /// <summary>The admitted controls: a program and its outcome.</summary>
    public static TheoryData<string> AdmittedCases => new(AdmittedTable.Keys);

    private static readonly Dictionary<string, (Func<Expr> Program, string Outcome)> AdmittedTable = new()
    {
        // Fresh identities show what each field decides.
        ["fresh carrier without X"] = (() => KindLevel(Reference(), Carrier()), "err unknownName"),
        ["fresh carrier with its own X"] = (() => KindLevel(Reference(), Carrier(PublicX(2))), "ok S[1, 2]"),
        ["fresh alias opening L2"] = (() => OpenLevel(Reference(new Expr.Resolve("L1")), Reference(new Expr.Resolve("L2"))), "ok S[1, 2]"),
        ["fresh carrier with another member"] = (() => KindLevel(Carrier(PublicX(1)), Carrier(PublicX(2))), "ok S[1, 2]"),
        // Unchanged and structurally equivalent copies.
        ["one reference twice"] = (() =>
        {
            var a = Reference();
            return KindLevel(a, a);
        }, "ok S[1, 1]"),
        ["unchanged reference copy"] = (() =>
        {
            var a = Reference();
            return KindLevel(a, a with { });
        }, "ok S[1, 1]"),
        ["kind set to its own value"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { IsReference = false });
        }, "ok S[1, 1]"),
        ["open list rebuilt alike"] = (() =>
        {
            var a = Reference(new Expr.Resolve("L1"));
            return OpenLevel(a, a with { Opens = [new Expr.Resolve("L1")] });
        }, "ok S[1, 1]"),
        ["member list rebuilt from record copies"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { }] });
        }, "ok S[1, 1]"),
        ["member algorithm copied with its declaration"] = (() =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { Value = (Algorithm.User)a.Properties[0].Value with { } }] });
        }, "ok S[1, 1]"),
        ["unused capture requirements on an exported member"] = (() =>
        {
            var a = Carrier(PublicX(1));
            var moved = a.Properties[0] with { CaptureRequirements = [new CapturedParameterRequirement("unused", 3)] };
            return KindLevel(a, a with { Properties = [moved] });
        }, "ok S[1, 1]"),
        // Differences confined to source locations.
        ["positions only"] = (() =>
        {
            var span = new SourceSpan(new SourcePosition(4, 1), new SourcePosition(4, 2));
            var a = Carrier(PublicX(1)) with { Opens = [new Expr.Resolve("L1")] };
            var moved = a with
            {
                Target = new Expr.Resolve("G") { Span = span },
                Opens = [new Expr.Resolve("L1") { Span = span }],
                Properties = [a.Properties[0] with { DeclarationSpans = [span] }],
            };
            return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("G", GWith(1)), new Property("L1", Library(1)), new Property("A", a), new Property("B", moved)],
                OutputBundle.From([ReadX("A"), ReadX("B")])));
        }, "ok S[1, 1]"),
        // Distinct declaring levels: the carrier copy in a nested level is another binding.
        ["copy in a nested level"] = (() =>
        {
            var a = Reference();
            var nested = new Algorithm.User(null, [], [],
                [new Property("G", GWith(1)), new Property("B", a with { IsReference = false, Properties = [PublicX(2)] })],
                [ReadX("B")]);
            return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("G", GWith(1)), new Property("A", a), new Property("L", nested)],
                OutputBundle.From([ReadX("A"), new Expr.Resolve("L")])));
        }, "ok S[1, 2]"),
    };

    // ----- refusals and controls on every route --------------------------------------------------

    [Theory]
    [MemberData(nameof(RefusedCases))]
    public async Task ChangedFieldCopy_IsRefusedAtAdmissionOnEveryRoute(string name)
    {
        var (program, message) = RefusedTable[name];
        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await Run(route, program());
            Assert.True("illegal " + message == outcome, $"{name} on {route}: {outcome}");
            // Refused before evaluation: nothing was charged, so nothing was evaluated or published.
            if (steps is { } charged)
                Assert.True(charged == 0, $"{name} on {route} charged {charged} steps");
        }
    }

    [Theory]
    [MemberData(nameof(AdmittedCases))]
    public async Task FreshIdentityEquivalentCopyLocationAndLevelControls_AreAdmittedOnEveryRoute(string name)
    {
        var (program, outcome) = AdmittedTable[name];
        foreach (var route in AllRoutes)
        {
            var (actual, _) = await Run(route, program());
            Assert.True(Expected(route, outcome) == actual, $"{name} on {route}: {actual}");
        }
    }

    // ----- the violation, its order and its span ----------------------------------------------------

    [Fact]
    public void Refusal_IsTheFieldViolationOfTheConflictingCopy()
    {
        var a = Reference();
        var copy = a with { IsReference = false };
        var violation = Assert.IsType<PreEvaluationAstViolation.AliasDeclarationFieldConflict>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(KindLevel(a, copy)));
        Assert.Same(copy.Target, violation.Target);
        Assert.Equal(AliasDeclarationField.Kind, violation.Field);
        Assert.True(violation.FirstIsReference);
    }

    [Fact]
    public void Refusal_CarriesTheConflictingTargetsSpan()
    {
        var span = new SourceSpan(new SourcePosition(3, 5), new SourcePosition(3, 6));
        var a = Reference();
        var copy = a with { IsReference = false, Target = new Expr.Resolve("G") { Span = span } };
        var error = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(KindLevel(a, copy)).Error);
        Assert.Equal(KindMessage, error.Reason);
        Assert.Equal(span, error.Span);
        Assert.Equal("Illegal in eval: " + KindMessage, KatLangError.FromEvalError(Evaluator.Run(KindLevel(a, copy)).Error).Message);
    }

    [Fact]
    public void FieldsAreComparedInOrder_KindThenOpensThenDeclarations()
    {
        var a = new Algorithm.Alias(null, [new Expr.Resolve("L1")], [PublicX(1)], new Expr.Resolve("G"));
        Assert.Equal(AliasDeclarationField.Kind, AliasDeclarationTargets.FieldDifference(a,
            a with { IsReference = false, Opens = [new Expr.Resolve("L2")], Properties = [PublicX(2)] }));
        Assert.Equal(AliasDeclarationField.Opens, AliasDeclarationTargets.FieldDifference(a,
            a with { Opens = [new Expr.Resolve("L2")], Properties = [PublicX(2)] }));
        Assert.Equal(AliasDeclarationField.Declarations, AliasDeclarationTargets.FieldDifference(a, a with { Properties = [PublicX(2)] }));
        Assert.Null(AliasDeclarationTargets.FieldDifference(a, a with { Opens = [new Expr.Resolve("L1")] }));
        // The order of two opens is part of the field.
        var two = a with { Opens = [new Expr.Resolve("L1"), new Expr.Resolve("L2")] };
        Assert.Equal(AliasDeclarationField.Opens, AliasDeclarationTargets.FieldDifference(two,
            two with { Opens = [new Expr.Resolve("L2"), new Expr.Resolve("L1")] }));
    }

    [Fact]
    public void WrittenTargetConflicts_OutrankFieldConflicts_WhichOutrankTheWalk()
    {
        // A copy that changes its target and its kind reports the target.
        var a = Reference();
        var both = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("G", GWith(1)), new Property("H", GWith(2)), new Property("A", a),
             new Property("B", a with { IsReference = false, Target = new Expr.Resolve("H") })],
            OutputBundle.From([ReadX("A")])));
        Assert.StartsWith("callable aliases with targets G and H ",
            Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(both).Error).Reason);

        // A target conflict in a LATER level outranks an earlier field conflict.
        var target = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        var targetLevel = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("F", Block(new Expr.Num(1))), new Property("K", Block(new Expr.Num(2))),
             new Property("A", target), new Property("B", target with { Target = new Expr.Resolve("K") })], [new Expr.Num(0)]));
        var fieldFirst = new Expr.ListLiteral([KindLevel(a, a with { IsReference = false }), targetLevel]);
        Assert.IsType<PreEvaluationAstViolation.AliasDeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(fieldFirst));

        // An earlier explicit-parameter violation does not outrank the field conflict.
        var noOutput = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], []) { HasExplicitParameterList = true };
        var walkFirst = new Expr.ListLiteral([new Expr.AlgorithmExpr(noOutput), KindLevel(a, a with { IsReference = false })]);
        Assert.Equal(KindMessage, Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(walkFirst).Error).Reason);

        // Between field conflicts, the first in preorder.
        var o = Reference(new Expr.Resolve("L1"));
        var opensFirst = new Expr.ListLiteral([OpenLevel(o, o with { Opens = [new Expr.Resolve("L2")] }),
            KindLevel(a, a with { IsReference = false })]);
        Assert.Equal(OpensMessage, Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(opensFirst).Error).Reason);
    }

    // ----- what a member is ---------------------------------------------------------------------

    [Fact]
    public void SameMember_ComparesTheEncodedDeclarationNotItsSpansOrSharingIdentity()
    {
        var x = PublicX(1);
        Assert.True(AliasDeclarationTargets.SameMember(x, x with { }));
        Assert.True(AliasDeclarationTargets.SameMember(x, x with
        {
            DeclarationSpans = [new SourceSpan(new SourcePosition(1, 1), new SourcePosition(1, 2))],
        }));
        Assert.True(AliasDeclarationTargets.SameMember(x, x with { Value = (Algorithm.User)x.Value with { } }));
        Assert.False(AliasDeclarationTargets.SameMember(x, PublicX(1)));
        Assert.False(AliasDeclarationTargets.SameMember(x, x with { Exposure = PropertyExposure.LocalOnlyConditionalAlgorithm }));

        // A captured local-only member: its required names and, where the encoding carries them, its owner depths.
        var local = x with
        {
            Exposure = PropertyExposure.LocalOnlyCapturedAncestorParameters,
            RequiredAncestorParameters = ["n"],
            CaptureRequirements = [new CapturedParameterRequirement("n", 1)],
        };
        Assert.False(AliasDeclarationTargets.SameMember(local, local with { RequiredAncestorParameters = ["m"] }));
        Assert.False(AliasDeclarationTargets.SameMember(local, local with { CaptureRequirements = [new CapturedParameterRequirement("n", 2)] }));
        Assert.False(AliasDeclarationTargets.SameMember(local, local with { CaptureRequirements = null }));
        // A negative depth is the encoding's `none`, and an exported member's empty requirements are its absence.
        Assert.True(AliasDeclarationTargets.SameMember(
            local with { CaptureRequirements = [new CapturedParameterRequirement("n", -1)] },
            local with { CaptureRequirements = [new CapturedParameterRequirement("n", -5)] }));
        Assert.True(AliasDeclarationTargets.SameMember(x with { CaptureRequirements = [] }, x));
        var conditional = x with { Exposure = PropertyExposure.LocalOnlyConditionalAlgorithm };
        Assert.True(AliasDeclarationTargets.SameMember(conditional, conditional with { CaptureRequirements = local.CaptureRequirements }));
        var emptyCapture = local with { RequiredAncestorParameters = [], CaptureRequirements = [] };
        Assert.True(AliasDeclarationTargets.SameMember(emptyCapture, emptyCapture with { CaptureRequirements = null }));
        // Builtins are their builtin.
        Assert.True(AliasDeclarationTargets.SameMember(new Property("T", new Algorithm.Builtin(BuiltinId.@tick)),
            new Property("T", new Algorithm.Builtin(BuiltinId.@tick))));
    }
}
