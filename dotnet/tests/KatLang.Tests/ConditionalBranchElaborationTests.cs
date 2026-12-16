namespace KatLang.Tests;

public class ConditionalBranchElaborationTests
{
    private static Algorithm.User Body(params Expr[] output)
        => new(null, [], [], [], output);

    [Theory]
    [InlineData("flat", false)]
    [InlineData("flat", true)]
    [InlineData("literal-flat", false)]
    [InlineData("literal-flat", true)]
    [InlineData("literal-group", false)]
    [InlineData("literal-group", true)]
    [InlineData("literal-empty-group", false)]
    [InlineData("literal-empty-group", true)]
    [InlineData("named-flat", false)]
    [InlineData("named-flat", true)]
    [InlineData("named-group", false)]
    [InlineData("named-group", true)]
    [InlineData("repeated", false)]
    [InlineData("repeated", true)]
    [InlineData("deep", false)]
    [InlineData("deep", true)]
    public void HostBranch_MixedBinderProjection_MatchesExplicitForwarding(string shape, bool strict)
    {
        var rest = new Pattern.Bind("rest") { ParameterKind = ParameterKind.Collecting };
        var items = new Pattern.Bind("items");
        var collectedItems = items with { ParameterKind = ParameterKind.Collecting };
        Pattern.SequenceValue Group(params Pattern[] patterns) => new(patterns);
        Pattern.ListValue List(params Pattern[] patterns) => new(patterns);
        // In a FORMULA position (strict: `Math.Abs(Target)`) the branch body is lifted like an
        // ordinary body whose closed list is the branch's binder projection. The callee's one
        // parameter is a GROUP holding the collector, so it REQUIRES its one supplied slot and is
        // lifted/forwarded; a lone top-level collector (`Target(*items)`) accepts zero supplied
        // arguments and is never lifted (Q-03), so it could not exercise the branch-binder
        // forwarding source at all. Each input is selected by its binding NAME (PAR-07): a branch
        // that binds `items` supplies it, and a branch that binds only a differently named
        // collector (`rest`) supplies nothing — its reference stays bare, never fed by shape. The
        // synthesized argument is the callee's SEQUENCE
        // group rebuilt, as a sequence, from exactly the items the forwarded binding stands for
        // (FWD-02): a collecting binder's collected items re-spread into a capture, or a fixed
        // binder as ONE item — which IS that binding, since there is no one-item sequence value.
        // A LONE bare row (non-strict) is instead BARE FORWARDING by name (FWD-02): Target's one
        // parameter is the group `(*items)`, which no head below declares with that pattern — a
        // same-named leaf never reshapes an argument — so each is rejected at the bare reference.
        var (branchPattern, ordinaryPattern, argument) = shape switch
        {
            "flat" => ((Pattern)rest, (Pattern)rest, (string?)null),
            "literal-flat" => (Group(new Pattern.LitInt(0), rest), rest, null),
            "named-flat" => (Group(new Pattern.LitInt(0), collectedItems), collectedItems,
                "(.capture [(.sequenceSpread (.param \"items\"))])"),
            "literal-group" => (Group(new Pattern.LitInt(0), Group(new Pattern.LitString("tag"), rest)), Group(Group(rest)), null),
            "literal-empty-group" => (Group(List(new Pattern.LitInt(0)), rest), Group(List(), rest), null),
            "named-group" => (Group(new Pattern.LitInt(0), Group(new Pattern.LitString("tag"), collectedItems)),
                Group(Group(collectedItems)), "(.capture [(.sequenceSpread (.param \"items\"))])"),
            "repeated" => (Group(new Pattern.LitInt(0), items, items), Group(items, items), ".param \"items\""),
            "deep" => (Group(new Pattern.LitInt(0), List(List(items))), Group(List(List(items))), ".param \"items\""),
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        var body = Body(SourceProvenance.ParseSyntaxValidRoot(strict ? "Math.Abs(Target)" : "Target").Output.ToArray());
        var root = SourceProvenance.ParseSyntaxValidRoot("Target((*items)) = items");
        root = root with
        {
            Properties =
            [
                .. root.Properties,
                new Property("Ordinary", Algorithm.ElaborateClauseGroup([new CondBranch(ordinaryPattern, body)])),
                new Property("Branch", new Algorithm.Conditional(null, [], [new CondBranch(branchPattern, body)])),
            ],
        };
        var detectedInput = ParameterDetector.Detect(root);
        var (detected, detectorDiagnostics) = detectedInput;
        Assert.Empty(detectorDiagnostics);
        var diagnostics = new DiagnosticBag();

        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detectedInput, diagnostics: diagnostics);

        var ordinary = resolved.Properties.Single(property => property.Name == "Ordinary").Value;
        var branch = Assert.Single(resolved.Properties.Single(property => property.Name == "Branch").Value.Branches).Body;
        Assert.Empty(branch.Params);
        if (!strict)
        {
            Assert.Equal("Target", Assert.IsType<Expr.Resolve>(Assert.Single(branch.Output)).Name);
            Assert.All(diagnostics, diagnostic =>
            {
                Assert.Equal(DiagnosticCode.UnforwardableParameter, diagnostic.Code);
                Assert.Contains("'(*items)'", diagnostic.Message, StringComparison.Ordinal);
            });
            Assert.NotEmpty(diagnostics);
            return;
        }

        Assert.Equal(LeanAstEncoder.EncodeExpr(Assert.Single(ordinary.Output)), LeanAstEncoder.EncodeExpr(Assert.Single(branch.Output)));
        var reference = strict
            ? Assert.Single(Assert.IsType<Expr.DotCall>(Assert.Single(branch.Output)).Args!)
            : Assert.Single(branch.Output);
        if (argument is null)
            Assert.IsType<Expr.Resolve>(reference);
        else
            Assert.Equal(argument, LeanAstEncoder.EncodeExpr(Assert.Single(Assert.IsType<Expr.Call>(reference).Args)));
        Assert.Empty(diagnostics);
        Assert.All(diagnostics, diagnostic =>
        {
            Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
            Assert.Contains("'items'", diagnostic.Message, StringComparison.Ordinal);
        });
    }

    /// <summary>
    /// A clause head that DOES declare the callee's pattern forwards it by name: the head item
    /// `(*items)` is Target's own `(*items)`, rebuilt as the sequence it matched, while the literal
    /// beside it is never forwarded.
    /// </summary>
    [Fact]
    public void HostBranch_SamePatternHead_ForwardsByName()
    {
        var items = new Pattern.Bind("items") { ParameterKind = ParameterKind.Collecting };
        var body = Body(SourceProvenance.ParseSyntaxValidRoot("Target").Output.ToArray());
        var root = SourceProvenance.ParseSyntaxValidRoot("Target((*items)) = items");
        var head = new Pattern.SequenceValue([new Pattern.LitInt(0), new Pattern.SequenceValue([items])]);
        root = root with
        {
            Properties = [.. root.Properties, new Property("Branch", new Algorithm.Conditional(null, [], [new CondBranch(head, body)]))],
        };
        var detectedInput = ParameterDetector.Detect(root);
        var (detected, detectorDiagnostics) = detectedInput;
        Assert.Empty(detectorDiagnostics);
        var diagnostics = new DiagnosticBag();

        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detectedInput, diagnostics: diagnostics);

        var branch = Assert.Single(resolved.Properties.Single(property => property.Name == "Branch").Value.Branches).Body;
        var call = Assert.IsType<Expr.Call>(Assert.Single(branch.Output));
        Assert.Equal("Target", Assert.IsType<Expr.Resolve>(call.Function).Name);
        Assert.Equal("(.capture [(.sequenceSpread (.param \"items\"))])", LeanAstEncoder.EncodeExpr(Assert.Single(call.Args)));
        Assert.Empty(diagnostics);
    }

    // ── An inline open written in a branch body exposes its public members to that branch ──
    //
    // Exposure is a fact about a property's VALUE, never about where the declaration is
    // written (PropertyExposureResolver.ClassifyDeclaredProperty): an inline block in a branch
    // body's open list has no name, so only the branch's own lookup chain can reach it, and its
    // self-contained public members are Exported and visible to the branch exactly like the
    // members of an equivalent named open of an outer library. The branch pattern stays a
    // closed input specification throughout.

    [Fact]
    public void Source_InlineBranchOpen_ExposesMembersToTheOpeningBranch()
    {
        var root = SourceProvenance.ParseValid("F(0) = { open { public Helper = q }\nHelper(5) }\nF(n) = n\nF(0)").Root;
        var family = root.Properties.Single(property => property.Name == "F").Value;
        var library = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(family.Branches[0].Body.Opens)).Algorithm;
        Assert.Equal(PropertyExposure.Exported, Assert.Single(library.Properties).Exposure);
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(root));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([5m], result.Value);
    }

    [Theory]
    // Basic same-branch visibility.
    [InlineData("F(0) = {\n    open {\n        public Helper = 5\n    }\n\n    Helper\n}\n\nF(0)", "5")]
    // A parameterized helper: detection, implicit resolution, and exposure cooperate.
    [InlineData("F(0) = {\n    open {\n        public Helper(x) = x\n    }\n\n    Helper(5)\n}\nF(n) = n\n\nF(0)", "5")]
    // A branch binder reaches an opened helper the way the language already allows: as an
    // explicit argument. The block is isolated from the opener like every open target, so a
    // bare `x` inside it is the helper's own implicit parameter, never a capture of the branch.
    [InlineData("F(0) = 0\nF(n) = {\n    open {\n        public Helper(x) = x\n    }\n\n    Helper(n)\n}\n\nF(5)", "5")]
    [InlineData("F(0) = 0\nF(n) = {\n    open {\n        public Helper = x\n    }\n\n    Helper(n)\n}\n\nF(5)", "5")]
    // The helper's own binder and the branch's binder share a spelling without conflating.
    [InlineData("F(0) = 0\nF(n) = {\n    open {\n        public Helper(n) = n + 1\n    }\n\n    Helper(n * 2)\n}\n\nF(5)", "11")]
    // An inline open inside a nested brace block within the branch exposes to THAT block:
    // an output row, a call argument, a list element, a capture row, a property body.
    [InlineData("F(0) = {\n    { open { public H = 3 }\n      H }\n}\nF(n) = n\n\nF(0)", "3")]
    [InlineData("Apply(f) = f\nF(0) = Apply({ open { public H = 4 }\n  H })\nF(n) = n\n\nF(0)", "4")]
    [InlineData("F(0) = [{ open { public H = 6 }\n  H }][0]\nF(n) = n\n\nF(0)", "6")]
    [InlineData("F(0) = ({ open { public H = 8 }\n  H }, 1)\nF(n) = (n, n)\n\nF(0)", "(8, 1)")]
    [InlineData("F(0) = {\n    G = {\n        open { public H = 1 }\n        H\n    }\n    G\n}\nF(n) = n\n\nF(0)", "1")]
    // An inner clause family's branch opening its own inline block.
    [InlineData("F(0) = {\n  G(0) = {\n    open { public H = 1 }\n    H\n  }\n  G(k) = k\n  G(0)\n}\nF(n) = n\n\nF(0)", "1")]
    // An opened library is exported like an outer library's member, so the branch may hand it
    // out on the algorithm channel exactly as it could hand out an outer library's member.
    [InlineData("Apply(f) = f.Y\nF(0) = {\n    open {\n        public Lib = { public Y = 7 }\n    }\n\n    Apply(Lib)\n}\nF(n) = n\n\nF(0)", "7")]
    public void Source_InlineBranchOpen_ExposesMembersWithinTheOpeningBody(string source, string expected)
    {
        SourceProvenance.ParseValid(source);
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().ReplaceLineEndings("\n"));
    }

    [Theory]
    // A sibling branch never acquires the first branch's opened names.
    [InlineData("F(0) = {\n    open {\n        public Helper = 5\n    }\n\n    Helper\n}\nF(1) = Helper\nF(n) = n\n\nF(1)", "Helper", "F")]
    // An inner branch's inline open reaches neither its sibling branch nor the outer branch
    // after the nested family.
    [InlineData("F(0) = {\n  G(0) = {\n    open { public H = 1 }\n    H\n  }\n  G(k) = H\n  G(0)\n}\nF(n) = n\n\nF(0)", "H", "G")]
    [InlineData("F(0) = {\n  G(0) = {\n    open { public H = 1 }\n    H\n  }\n  G(k) = k\n  G(0), H\n}\nF(n) = n, n\n\nF(0)", "H", "F")]
    // A private member of the opened block is not exposed merely because the block is opened.
    [InlineData("F(0) = {\n    open {\n        Secret = 5\n        public Helper = 6\n    }\n\n    Secret\n}\nF(n) = n\n\nF(0)", "Secret", "F")]
    // Visibility of the helper does not reopen the closed branch pattern: an input the pattern
    // does not bind is still diagnosed in the branch's own terms.
    [InlineData("F(0) = {\n    open {\n        public Helper(x) = x\n    }\n\n    Helper(n)\n}\nF(k) = k\n\nF(0)", "n", "F")]
    public void Source_InlineBranchOpen_DoesNotEscapeItsBranch(string source, string identifier, string branchName)
    {
        var parsed = Parser.Parse(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Contains($"Identifier '{identifier}' is used in conditional branch '{branchName}'", diagnostic.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Source_InlineBranchOpen_DoesNotEscapeToTheEnclosingAlgorithm(bool nested)
    {
        // Outside the branch the opened name resolves to nothing, so the enclosing body (the
        // root, or a brace algorithm) treats it as its OWN implicit parameter — the branch's
        // open never leaks outward, and the branch body still acquires no parameter of its own.
        //
        // That enclosing parameter is then an owned declaration of a scope the branch is nested
        // in, and the owner walk reaches it before any open is consulted, so the branch's own
        // reference reads it: an inner open loses to an enclosing owner's parameter exactly as
        // it loses to an enclosing owner's property.
        var body = "F(0) = {\n    open {\n        public Helper = 5\n    }\n\n    Helper\n}\nF(n) = n\nF(0), Helper";
        var source = nested ? $"Outer = {{\n{body}\n}}\nOuter(7)" : body;
        var root = SourceProvenance.ParseValid(source).Root;
        var owner = nested ? root.Properties.Single(property => property.Name == "Outer").Value : root;
        Assert.Equal(["Helper"], owner.Params);
        var branch = owner.Properties.Single(property => property.Name == "F").Value.Branches[0].Body;
        Assert.Empty(branch.Params);
        Assert.Equal("Helper", Assert.IsType<Expr.Param>(Assert.Single(branch.Output)).Name);
        if (nested)
            Assert.Equal("(7, 7)", Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());

        // Control: with no outward reference nothing owns the name, so the branch's own open
        // provides it and the reference stays an ordinary lexical resolve.
        var ownedByNothing = nested
            ? "Outer = {\nF(0) = {\n    open {\n        public Helper = 5\n    }\n\n    Helper\n}\nF(n) = n\nF(0)\n}\nOuter"
            : "F(0) = {\n    open {\n        public Helper = 5\n    }\n\n    Helper\n}\nF(n) = n\nF(0)";
        var unownedRoot = SourceProvenance.ParseValid(ownedByNothing).Root;
        var unownedOwner = nested
            ? unownedRoot.Properties.Single(property => property.Name == "Outer").Value
            : unownedRoot;
        Assert.Empty(unownedOwner.Params);
        var unownedBranch = unownedOwner.Properties.Single(property => property.Name == "F").Value.Branches[0].Body;
        Assert.Equal("Helper", Assert.IsType<Expr.Resolve>(Assert.Single(unownedBranch.Output)).Name);
        Assert.Equal("5", Assert.IsType<RunResult.Success>(KatLangEngine.Run(ownedByNothing)).ToDisplayString());
    }

    [Theory]
    [InlineData("public Helper = 5", "Helper", 5)]
    [InlineData("public Helper(x) = x", "Helper(5)", 5)]
    [InlineData("public Helper = x", "Helper(5)", 5)]
    [InlineData("public Helper = x", "Helper", null)]
    public void Source_InlineBranchOpen_MatchesNamedOuterOpen(string member, string reference, int? expected)
    {
        // The inline block and an equivalent outer library make the SAME decisions inside the
        // branch: the same elaborated branch output and the same outcome, a value or the same
        // rejection. A bare opened helper row in the branch is BARE FORWARDING (FWD-02, keyed by
        // the helper's identity, whichever route reaches it): a helper that takes the parameter
        // `x`, which the head `0` does not bind, is the same front-end error in either form. Only
        // the provider's lifetime differs: the inline block exists for this branch alone.
        var named = $"Helpers = {{\n    {member}\n}}\nF(0) = {{\n    open Helpers\n    {reference}\n}}\nF(n) = n\n\nF(0)";
        var inline = $"F(0) = {{\n    open {{\n        {member}\n    }}\n\n    {reference}\n}}\nF(n) = n\n\nF(0)";
        if (expected is null)
        {
            Assert.Equal(DiagnosticCode.UnforwardableParameter, Assert.Single(SourceProvenance.ExpectFrontEndError(named)).Code);
            Assert.Equal(DiagnosticCode.UnforwardableParameter, Assert.Single(SourceProvenance.ExpectFrontEndError(inline)).Code);
            return;
        }

        var namedRoot = SourceProvenance.ParseValid(named).Root;
        var inlineRoot = SourceProvenance.ParseValid(inline).Root;
        static Expr BranchOutput(Algorithm root)
            => Assert.Single(root.Properties.Single(property => property.Name == "F").Value.Branches[0].Body.Output);
        Assert.Equal(LeanAstEncoder.EncodeExpr(BranchOutput(namedRoot)), LeanAstEncoder.EncodeExpr(BranchOutput(inlineRoot)));

        var namedResult = Evaluator.RunFlat(new Expr.AlgorithmExpr(namedRoot));
        var inlineResult = Evaluator.RunFlat(new Expr.AlgorithmExpr(inlineRoot));
        if (expected is { } value)
        {
            Assert.Equal([(decimal)value], namedResult.Value);
            Assert.Equal([(decimal)value], inlineResult.Value);
        }
        else
        {
            Assert.True(namedResult.IsError);
            Assert.True(inlineResult.IsError);
            Assert.IsType<EvalError.ArityMismatch>(EvaluatorTestSupport.Innermost(namedResult.Error));
            Assert.IsType<EvalError.ArityMismatch>(EvaluatorTestSupport.Innermost(inlineResult.Error));
        }
    }

    [Fact]
    public void Source_InlineBranchOpen_ValueDemand_IsRejectedLikeNamedOuterOpen()
    {
        const string Member = "public Helper = x";
        const string Reference = "Math.Abs(Helper)";
        var named = $"Helpers = {{\n    {Member}\n}}\nF(0) = {{\n    open Helpers\n    {Reference}\n}}\nF(n) = n\n\nF(0)";
        var inline = $"F(0) = {{\n    open {{\n        {Member}\n    }}\n\n    {Reference}\n}}\nF(n) = n\n\nF(0)";
        foreach (var source in new[] { named, inline })
        {
            var root = SourceProvenance.ParseValid(source).Root;
            var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
            Assert.True(result.IsError);
            var arity = Assert.IsType<EvalError.ArityMismatch>(EvaluatorTestSupport.Innermost(result.Error));
            Assert.Equal((1, 0), (arity.Expected, arity.Actual));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void HostBranch_InlineOpen_ExposesMembersThroughTheCompletePipeline(bool familyOwned)
    {
        // Host-built: the branch-owned form a parser would produce, and the family-owned form
        // (Conditional.Opens) only host trees can build, both through the complete internal
        // pipeline INCLUDING exposure resolution — the pass HostConditional_OwnedOpen_IsDetected
        // deliberately stops short of, and the one that used to hide the members.
        var library = Body() with
        {
            Properties = [new Property("Helper", Body(new Expr.Num(5))) { IsPublic = true }],
        };
        var open = new Expr.AlgorithmExpr(library);
        var branchBody = Body(new Expr.Resolve("Helper"));
        var conditional = new Algorithm.Conditional(
            null,
            familyOwned ? [open] : [],
            [
                new CondBranch(new Pattern.LitInt(0), familyOwned ? branchBody : branchBody with { Opens = [open] }),
                new CondBranch(new Pattern.Bind("n"), Body(new Expr.Resolve("n"))),
            ]);
        var call = new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(0)]));
        var root = Body(call) with { Properties = [new Property("F", conditional)] };

        var detectedInput = ParameterDetector.Detect(root);
        var (detected, diagnostics) = detectedInput;
        Assert.Empty(diagnostics);
        var exposed = PropertyExposureResolver.Resolve(ImplicitArgumentResolver.Resolve(detectedInput));

        var family = Assert.IsType<Algorithm.Conditional>(Assert.Single(exposed.Properties).Value);
        var opens = familyOwned ? family.Opens : family.Branches[0].Body.Opens;
        var helper = Assert.Single(Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(opens)).Algorithm.Properties);
        Assert.Equal(PropertyExposure.Exported, helper.Exposure);
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(exposed));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([5m], result.Value);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void HostBranch_SharedInlineOpenBlock_ClassifiesOnceAndPreservesSharingInAnyOrder(bool reverse)
    {
        // ONE block node is the open target of two distinct branch regions, a call argument of a
        // third, and the leaf of a binary diamond in a fourth. Its self-contained member
        // classifies Exported at every reach — classification is a pure function of the value,
        // so no region, context, or traversal order can change it — every reach is usable
        // (opened, and handed out on the algorithm channel), and the diamond expands once per
        // distinct node with its sharing preserved.
        var root = SourceProvenance.ParseValid("Apply(f) = f.Helper").Root;
        var library = Body() with
        {
            Properties = [new Property("Helper", Body(new Expr.Num(5))) { IsPublic = true }],
        };
        var shared = new Expr.AlgorithmExpr(library);
        Expr diamond = shared;
        for (var depth = 0; depth < 40; depth++)
            diamond = new Expr.Binary(BinaryOp.Add, diamond, diamond);
        CondBranch[] branches =
        [
            new(new Pattern.LitInt(0), Body(new Expr.Resolve("Helper")) with { Opens = [shared] }),
            new(new Pattern.LitInt(1), Body(new Expr.Resolve("Helper")) with { Opens = [shared] }),
            new(new Pattern.LitInt(2), Body(new Expr.Call(new Expr.Resolve("Apply"), new OutputBundle([shared])))),
            new(new Pattern.LitInt(3), Body(diamond)),
        ];
        if (reverse)
            Array.Reverse(branches);
        root = root with
        {
            Properties = [.. root.Properties, new Property("F", new Algorithm.Conditional(null, [], branches))],
        };
        var observations = new FrontEndTraversalObservations();

        var exposed = PropertyExposureResolver.Resolve(root, observations);

        var family = Assert.IsType<Algorithm.Conditional>(exposed.Properties.Single(property => property.Name == "F").Value);
        Algorithm Branch(int literal) => family.Branches[reverse ? 3 - literal : literal].Body;
        foreach (var literal in new[] { 0, 1 })
        {
            var opened = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(Branch(literal).Opens)).Algorithm;
            Assert.Equal(PropertyExposure.Exported, Assert.Single(opened.Properties).Exposure);
        }
        var argument = Assert.IsType<Expr.AlgorithmExpr>(
            Assert.Single(Assert.IsType<Expr.Call>(Assert.Single(Branch(2).Output)).Args)).Algorithm;
        Assert.Equal(PropertyExposure.Exported, Assert.Single(argument.Properties).Exposure);
        var current = Assert.Single(Branch(3).Output);
        for (var depth = 0; depth < 40; depth++)
        {
            var binary = Assert.IsType<Expr.Binary>(current);
            Assert.Same(binary.Left, binary.Right);
            current = binary.Left;
        }
        var leaf = Assert.IsType<Expr.AlgorithmExpr>(current).Algorithm;
        Assert.Equal(PropertyExposure.Exported, Assert.Single(leaf.Properties).Exposure);
        Assert.InRange(observations.ExposureRewriteExpansions, 40, 60);

        Algorithm Program(int literal) => Assert.IsType<Algorithm.User>(exposed) with
        {
            Output = new OutputBundle([new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(literal)]))]),
        };
        Assert.Equal([5m], Evaluator.RunFlat(new Expr.AlgorithmExpr(Program(0))).Value);
        Assert.Equal([5m], Evaluator.RunFlat(new Expr.AlgorithmExpr(Program(1))).Value);
        Assert.Equal([5m], Evaluator.RunFlat(new Expr.AlgorithmExpr(Program(2))).Value);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void HostConditional_RootOrExpression_UsesBranchDetection(bool expressionPosition)
    {
        var conditional = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.Bind("n"), Body(new Expr.Resolve("n")))]);
        Algorithm root = expressionPosition
            ? Body(new Expr.AlgorithmExpr(conditional)) with
            {
                Properties = [new Property("n", Body(new Expr.Num(99)))],
            }
            : conditional;

        var detectedInput = ParameterDetector.Detect(root);
        var (detected, diagnostics) = detectedInput;

        Assert.Empty(diagnostics);
        var family = expressionPosition
            ? Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(detected.Output)).Algorithm
            : detected;
        Assert.IsType<Expr.Param>(Assert.Single(Assert.Single(family.Branches).Body.Output));
    }

    [Fact]
    public void HostConditional_Expression_UsesClosedBranchResolution()
    {
        var root = SourceProvenance.ParseValid("A = n + 1").Root;
        var conditional = new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.Bind("n"), Body(new Expr.Resolve("A")))]);
        root = root with { Output = new OutputBundle([new Expr.AlgorithmExpr(conditional)]) };

        var resolved = ImplicitArgumentResolver.ResolveNameResolved(root);

        var family = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(resolved.Output)).Algorithm;
        var branch = Assert.Single(family.Branches).Body;
        Assert.Empty(branch.Params);
        var call = Assert.IsType<Expr.Call>(Assert.Single(branch.Output));
        Assert.Equal("n", Assert.IsType<Expr.Param>(Assert.Single(call.Args)).Name);
    }

    [Theory]
    [InlineData("Host(4)")]
    [InlineData("{ G(x) = Host(x)\nG(4) }")]
    [InlineData("(Host(4))")]
    [InlineData("[Host(4)][0]")]
    public void Source_ClosedBranch_ResolvesConfiguredHostOperations(string expression)
    {
        var calls = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("Host", (arguments, _) =>
            {
                calls++;
                return arguments[0];
            }, "value")),
        };

        var result = KatLangEngine.Run($"F(0) = {expression}\nF(n) = n\nF(0)", options);

        Assert.Equal("4", Assert.IsType<RunResult.Success>(result).ToDisplayString());
        Assert.Equal(1, calls);
    }

    [Theory]
    [InlineData("n = 99\nF(0) = { G(0) = { H(0) = 0\nH(n) = n\nH(5) }\nG(k) = k\nG(0) }\nF(k) = k\nF(0)", "5")]
    [InlineData("n = 99\nF(0) = { 1, { G(0) = 0\nG(n) = n\nG(5) } }\nF(k) = k, k\nF(0)", "(1, 5)")]
    [InlineData("Outer(y) = { F(0) = { 1, { G(x) = x + y\nG(2) } }\nF(k) = k, k\nF(0) }\nOuter(3)", "(1, 5)")]
    [InlineData("Outer = { y, { F(0) = { G(x) = x + y\nG(2) }\nF(k) = k\nF(0) } }\nOuter(3)", "(3, 5)")]
    [InlineData("Outer(y) = { F(0) = y\nF(k) = k\nF(0) }\nOuter(5)", "5")]
    [InlineData("Lib = { public Inc(x) = x + 1 }\nF(0) = { open Lib\nG(0) = Inc(4)\nG(n) = n\nG(0) }\nF(n) = n\nF(0)", "5")]
    [InlineData("F(0) = Math.Abs(-5)\nF(n) = count([n])\nF(0), F(3)", "5\n1")]
    [InlineData("A = x + y\nF(0, ((x, y), x)) = Math.Abs(A)\nF(k, rest) = 0\nF(0, ((2, 3), 2))", "5")]
    [InlineData("A = x + 1\nF(0, ('tag', x)) = A + 0\nF(k, rest) = 0\nF(0, ('tag', 4))", "5")]
    [InlineData("Apply(f) = f(4)\nF(0) = Apply({ x + 1 })\nF(n) = n\nF(0)", "5")]
    public void Source_NestedBodies_RespectScopeAndClosedInputs(string source, string expected)
    {
        SourceProvenance.ParseValid(source);
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().ReplaceLineEndings("\n"));
    }

    [Theory]
    [InlineData("Apply(f) = f\nF(0) = Apply({ G(x) = missing\nG(1) })\nF(n) = n")]
    [InlineData("F(0) = (1, { G(x) = missing\nG(1) })\nF(n) = (n, n)")]
    [InlineData("F(0) = [{ G(x) = missing\nG(1) }]\nF(n) = [n]")]
    [InlineData("F(0) = { 1, { G(0) = missing\nG(n) = n\nG(1) } }\nF(n) = n, n")]
    public void Source_NestedClosedBody_DiagnosticSurvivesExpressionContainers(string source)
    {
        var parsed = Parser.Parse(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Contains("'missing'", diagnostic.Message, StringComparison.Ordinal);
        Assert.True(Assert.NotNull(diagnostic.Span).Start.Line > 0);
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void Detector_SharedBlock_DiagnosesOnceAcrossParents(bool branchBody, bool reverse)
    {
        var block = SourceProvenance.ParseSyntaxValidRoot("Bad(x) = missing\nBad(1)");
        var shared = new Expr.AlgorithmExpr(block);
        Expr diamond = shared;
        for (var depth = 0; depth < 40; depth++)
            diamond = new Expr.Binary(BinaryOp.Add, diamond, diamond);
        Expr[] output =
        [
            new Expr.ListLiteral(new OutputBundle([shared])),
            new Expr.Capture(new OutputBundle([shared])),
            new Expr.Call(new Expr.Resolve("count"), new OutputBundle([shared])),
            new Expr.AlgorithmExpr(block),
            diamond,
        ];
        if (reverse)
            Array.Reverse(output);
        Algorithm root = Body(output);
        if (branchBody)
            root = Body() with
            {
                Properties = [new Property("Branch", new Algorithm.Conditional(null, [],
                    [new CondBranch(new Pattern.LitInt(0), root)]))],
            };
        var observations = new FrontEndTraversalObservations();

        var detectedInput = ParameterDetector.DetectPrevalidated(root, observations: observations);
        var (detected, diagnostics) = detectedInput;

        var diagnostic = Assert.Single(diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Contains("'missing'", diagnostic.Message, StringComparison.Ordinal);
        Assert.InRange(observations.DetectorRewriteExpansions, 40, 60);
        var rewritten = (branchBody
            ? Assert.Single(Assert.Single(detected.Properties).Value.Branches).Body.Output
            : detected.Output).ToArray();
        if (reverse)
            Array.Reverse(rewritten);
        var listBlock = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(Assert.IsType<Expr.ListLiteral>(rewritten[0]).Items));
        var captureBlock = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(Assert.IsType<Expr.Capture>(rewritten[1]).Body));
        var argumentBlock = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(Assert.IsType<Expr.Call>(rewritten[2]).Args));
        Assert.Same(listBlock, captureBlock);
        Assert.Same(listBlock, argumentBlock);
        Assert.Same(listBlock.Algorithm, Assert.IsType<Expr.AlgorithmExpr>(rewritten[3]).Algorithm);
        var current = rewritten[4];
        for (var depth = 0; depth < 40; depth++)
        {
            var binary = Assert.IsType<Expr.Binary>(current);
            Assert.Same(binary.Left, binary.Right);
            current = binary.Left;
        }
        Assert.Same(listBlock, current);
    }

    [Theory]
    [InlineData(false, false, false)]
    [InlineData(false, true, false)]
    [InlineData(true, false, false)]
    [InlineData(true, true, false)]
    [InlineData(false, false, true)]
    [InlineData(false, true, true)]
    [InlineData(true, false, true)]
    [InlineData(true, true, true)]
    public void Detector_SharedBlock_SeparatesBindingRegions(bool branches, bool reverse, bool bothInvalid)
    {
        var block = new Expr.AlgorithmExpr(SourceProvenance.ParseSyntaxValidRoot("Inner(x) = y\nInner(1)"));
        var firstPattern = new Pattern.Bind(bothInvalid ? "other" : "y");
        var secondPattern = new Pattern.Bind("z");
        Algorithm CreateRegion(Pattern pattern) => branches
            ? new Algorithm.Conditional(null, [], [new CondBranch(pattern, Body(block))])
            : Algorithm.ElaborateClauseGroup([new CondBranch(pattern, Body(block))]);
        Property[] properties =
        [
            new Property("First", CreateRegion(firstPattern)),
            new Property("Second", CreateRegion(secondPattern)),
        ];
        if (reverse)
            Array.Reverse(properties);

        var detectedInput = ParameterDetector.Detect(Body() with { Properties = properties });
        var (detected, diagnostics) = detectedInput;

        Assert.Equal(bothInvalid ? 2 : 1, diagnostics.Count);
        Assert.All(diagnostics, diagnostic => Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code));
        Algorithm Nested(string name)
        {
            var region = detected.Properties.Single(property => property.Name == name).Value;
            if (branches)
                region = Assert.Single(region.Branches).Body;
            return Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(region.Output)).Algorithm;
        }
        var first = Nested("First");
        var second = Nested("Second");
        Assert.NotSame(first, second);
        var firstReference = Assert.Single(Assert.Single(first.Properties).Value.Output);
        if (bothInvalid)
            Assert.IsType<Expr.Resolve>(firstReference);
        else
            Assert.IsType<Expr.Param>(firstReference);
        Assert.IsType<Expr.Resolve>(Assert.Single(Assert.Single(second.Properties).Value.Output));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void HostBranch_EmptyGroup_PreservesExplicitListForwarding(bool strict)
    {
        var expression = strict ? "Math.Abs(Target)" : "Target";
        // A grouped collector REQUIRES its one slot, so the reference is a forwarding candidate
        // the closed branch pattern must block; a lone top-level collector would accept zero
        // supplied arguments and never be lifted at all (Q-03).
        var root = SourceProvenance.ParseSyntaxValidRoot("Target((*items)) = items");
        var pattern = new Pattern.SequenceValue(
        [
            new Pattern.SequenceValue([]),
            new Pattern.Bind("rest") { ParameterKind = ParameterKind.Collecting },
        ]);
        var body = Body(SourceProvenance.ParseSyntaxValidRoot(expression).Output.ToArray());
        var ordinary = Algorithm.ElaborateClauseGroup([new CondBranch(pattern, body)]);
        var conditional = new Algorithm.Conditional(null, [],
            [new CondBranch(pattern, body)]);
        root = root with
        {
            Properties = [.. root.Properties, new Property("Ordinary", ordinary), new Property("Branch", conditional)],
        };
        var detectedInput = ParameterDetector.Detect(root);
        var (detected, detectorDiagnostics) = detectedInput;
        Assert.Empty(detectorDiagnostics);
        var diagnostics = new DiagnosticBag();

        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detectedInput, diagnostics: diagnostics);

        var ordinaryOutput = resolved.Properties.Single(property => property.Name == "Ordinary").Value.Output;
        var branch = Assert.IsType<Algorithm.Conditional>(
            resolved.Properties.Single(property => property.Name == "Branch").Value).Branches[0].Body;
        Assert.Empty(branch.Parameters);
        Expr Reference(Expr output) => strict
            ? Assert.Single(Assert.IsType<Expr.DotCall>(output).Args!)
            : output;
        // Either way the closed head supplies nothing Target can take: in a formula the lift is
        // blocked (the strict position reports it), and a LONE bare row is bare forwarding by name,
        // which finds no parameter of `((), *rest)` declared as Target's `(*items)` — so both
        // spellings are rejected at the bare reference and the row stays as written.
        Assert.IsType<Expr.Resolve>(Reference(Assert.Single(ordinaryOutput)));
        Assert.IsType<Expr.Resolve>(Reference(Assert.Single(branch.Output)));
        Assert.Equal(strict ? 0 : 2, diagnostics.Count);
        Assert.All(diagnostics, diagnostic => Assert.Equal(
            strict ? DiagnosticCode.UndeclaredIdentifier : DiagnosticCode.UnforwardableParameter,
            diagnostic.Code));
    }

    [Fact]
    public void HostConditional_OwnedOpen_IsDetected()
    {
        var library = Body() with
        {
            Properties =
            [
                new Property("Helper", Body(new Expr.Resolve("q"))) { IsPublic = true },
                new Property("Forward", Body(new Expr.Resolve("Helper"))) { IsPublic = true },
            ],
        };
        var conditional = new Algorithm.Conditional(null, [new Expr.AlgorithmExpr(library)],
            [new CondBranch(new Pattern.LitInt(0), Body(
                new Expr.Call(new Expr.Resolve("Forward"), new OutputBundle([new Expr.Num(5)]))))]);
        var root = Body() with { Properties = [new Property("Branch", conditional)] };

        var detectedInput = ParameterDetector.Detect(root);
        var (detected, diagnostics) = detectedInput;

        Assert.Empty(diagnostics);
        var family = Assert.IsType<Algorithm.Conditional>(Assert.Single(detected.Properties).Value);
        var opened = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(family.Opens)).Algorithm;
        var helper = opened.Properties.Single(property => property.Name == "Helper").Value;
        Assert.Equal(["q"], helper.Params);
        Assert.IsType<Expr.Param>(Assert.Single(helper.Output));

        var resolved = ImplicitArgumentResolver.Resolve(detectedInput);
        family = Assert.IsType<Algorithm.Conditional>(Assert.Single(resolved.Properties).Value);
        opened = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(family.Opens)).Algorithm;
        // `Forward`'s one row names Helper(q): a callable alias of Helper (binding indirection), whose
        // callable — not a signature of its own — takes Helper's parameter.
        var forward = Assert.IsType<Algorithm.Alias>(opened.Properties.Single(property => property.Name == "Forward").Value);
        Assert.Empty(forward.Params);
        Assert.Equal("Helper", Assert.IsType<Expr.Resolve>(forward.Target).Name);
        Assert.Equal(["q"], forward.ResolvedTarget!.Signature.Signature!.ParameterNames);
        var call = new Expr.Call(new Expr.Resolve("Branch"), new OutputBundle([new Expr.Num(0)]));
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(Assert.IsType<Algorithm.User>(resolved) with { Output = new OutputBundle([call]) }));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([5m], result.Value);
    }

    // ── Declarations inside a branch body classify under the ONE self-containment rule ──
    //
    // A conditional family exposes no structural members, so nothing DECLARED in a branch body
    // is reachable by name from outside the conditional (the family-level rule, unchanged).
    // Inside the branch a declaration behaves exactly like the same declaration in a
    // parameterized body: a self-contained branch-local library is Exported — openable,
    // dot-accessible, and hand-out-able by the branch and the bodies nested in it — while a
    // member that captures the branch's pattern binder is local-only for the same reason a
    // parameter-capturing member is.

    [Theory]
    // Same-branch nested open, and the parameterized-member form.
    [InlineData("F(0) = {\n    Lib = {\n        public X = 1\n    }\n    G = {\n        open Lib\n        X\n    }\n    G\n}\nF(n) = n\nF(0)", "1")]
    [InlineData("F(0) = {\n    Lib = {\n        public X(n) = n\n    }\n    G = {\n        open Lib\n        X(5)\n    }\n    G\n}\nF(n) = n\nF(0)", "5")]
    // The branch body opening its own declaration, and structural dot access inside the branch.
    [InlineData("F(0) = {\n    open Lib\n    Lib = { public X = 1 }\n    X\n}\nF(n) = n\nF(0)", "1")]
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    Lib.X\n}\nF(n) = n\nF(0)", "1")]
    // Nested descendants: two brace levels, an inner clause family's branch, an output-position
    // block, and a call-argument block.
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    G = {\n        H = {\n            open Lib\n            X\n        }\n        H\n    }\n    G\n}\nF(n) = n\nF(0)", "1")]
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    G(0) = {\n        open Lib\n        X\n    }\n    G(k) = k\n    G(0)\n}\nF(n) = n\nF(0)", "1")]
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    { open Lib\n      X }\n}\nF(n) = n\nF(0)", "1")]
    [InlineData("Apply(f) = f\nF(0) = {\n    Lib = { public X = 1 }\n    Apply({ open Lib\n      X })\n}\nF(n) = n\nF(0)", "1")]
    // Handing the library out on the algorithm channel is the branch's own act, exactly as it
    // is for a parameterized body or an inline-open library: a self-contained member stays
    // usable there.
    [InlineData("Apply(f) = f.X\nF(0) = {\n    Lib = { public X = 1 }\n    Apply(Lib)\n}\nF(n) = n\nF(0)", "1")]
    // Branch binders: a binder reaches a branch-local member as an explicit argument, and a
    // binder-capturing declaration is still usable BY NAME inside the branch (lexical capture
    // is ownership-first lookup, which never consults exposure).
    [InlineData("F(0) = 0\nF(n) = {\n    Lib = { public X(k) = k }\n    G = {\n        open Lib\n        X(n)\n    }\n    G\n}\nF(5)", "5")]
    [InlineData("F(0) = 0\nF(n) = {\n    Helper = n + 1\n    G = { Helper }\n    G\n}\nF(4)", "5")]
    // A binder-capturing member is local-only, and — exactly like a parameter-capturing
    // member — it is provided by `open` and reachable by dot access from every body inside
    // the branch that binds the binder (K1-08, September 2026: these were pinned as hidden
    // when local-only meant universally inaccessible).
    [InlineData("F(0) = 0\nF(n) = {\n    Lib = { public X = n }\n    G = {\n        open Lib\n        X\n    }\n    G\n}\nF(5)", "5")]
    [InlineData("F(0) = 0\nF(n) = {\n    Lib = { public X = n }\n    Lib.X\n}\nF(5)", "5")]
    public void Source_BranchLocalLibrary_IsUsableWithinTheBranch(string source, string expected)
    {
        SourceProvenance.ParseValid(source);
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().ReplaceLineEndings("\n"));
    }

    [Theory]
    // A sibling branch never sees the first branch's library or its members.
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    G = {\n        open Lib\n        X\n    }\n    G\n}\nF(1) = X\nF(n) = n\nF(1)", "X", "F")]
    // Declaring Lib does not implicitly open it: a bare member name stays unbound.
    [InlineData("F(0) = {\n    Lib = { public X = 1 }\n    X\n}\nF(n) = n\nF(0)", "X", "F")]
    // Opening a branch-local library does not reopen the closed branch pattern.
    [InlineData("F(0) = {\n    open Lib\n    Lib = { public X(k) = k }\n    X(n)\n}\nF(k) = k\nF(0)", "n", "F")]
    public void Source_BranchLocalLibrary_DoesNotEscapeItsBranch(string source, string identifier, string branchName)
    {
        var parsed = Parser.Parse(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Contains($"Identifier '{identifier}' is used in conditional branch '{branchName}'", diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Source_BranchLocalLibrary_IsUnreachableByNameFromOutsideTheBranch()
    {
        // After the branch, neither the library nor its member is visible: the enclosing
        // algorithm treats the names as its own implicit parameters (the root's phantom
        // parameters are not declaration conflicts with the branch-local declarations), and a
        // structural or dotted-open path through the family is refused AT THE FAMILY with the
        // family-level reason — the declaration's own (Exported) classification never enters
        // into it.
        var body = "F(0) = {\n    Lib = { public X = 1 }\n    G = {\n        open Lib\n        X\n    }\n    G\n}\nF(n) = n\n";
        var parsed = SourceProvenance.ParseValid(body + "F(0), X, Lib");
        var root = parsed.Root;
        Assert.Equal(["X", "Lib"], root.Params);
        var declared = root.Properties.Single(property => property.Name == "F").Value.Branches[0].Body
            .Properties.Single(property => property.Name == "Lib");
        Assert.Equal(PropertyExposure.Exported, declared.Exposure);
        Assert.Equal(PropertyExposure.Exported, Assert.Single(declared.Value.Properties).Exposure);

        // Written through the statically known family, the read can never pass, so the front end refuses the program before
        // it runs (owner decision of 2026-12-11, question 1 (a)) with the evaluator's message; the tree, as a host hands
        // it to the evaluator, keeps the run-time refusal.
        var refused = Assert.Single(SourceProvenance.ParseAllowingNeverPassingReads(body + "F.Lib").Diagnostics);
        Assert.Equal(DiagnosticCode.LocalOnlyProperty, refused.Code);
        Assert.Equal(new SourceSpan(10, 1, 10, 6), refused.Span);
        var structural = Evaluator.RunFlat(new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(body + "F.Lib").Root));
        Assert.True(structural.IsError);
        var structuralError = Assert.IsType<EvalError.LocalOnlyProperty>(EvaluatorTestSupport.Innermost(structural.Error));
        Assert.Equal("Lib", structuralError.PropertyName);
        Assert.Equal(PropertyExposure.LocalOnlyConditionalAlgorithm, structuralError.Exposure);
        Assert.Equal(KatLangError.FromEvalError(structural.Error).Message, refused.Message);

        // A dotted open through the family names no algorithm, so the front end refuses it
        // statically with the same family-level reason (every open target must resolve,
        // whether or not a lookup consults it), and the runtime refuses the open at the
        // family. Opens resolve lazily, on the first name lookup that consults them, so the
        // runtime side is pinned on the raw syntax tree, where X is still a bare resolve that
        // forces open resolution.
        const string dottedOpen = "G = {\n    open F.Lib\n    X\n}\nG";
        // Supplying G's input keeps the rejection the only diagnostic.
        var rejected = Assert.Single(SourceProvenance.ParseAllowingDiagnostics(body + dottedOpen + "(7)").Diagnostics);
        Assert.Equal(DiagnosticCode.UnresolvedOpenTarget, rejected.Code);
        Assert.Contains("'Lib' is declared only inside a conditional branch of 'F'", rejected.Message, StringComparison.Ordinal);
        var dotted = Evaluator.RunFlat(new Expr.AlgorithmExpr(SourceProvenance.ParseSyntaxValidRoot(body + dottedOpen)));
        Assert.True(dotted.IsError);
        var dottedError = Assert.IsType<EvalError.LocalOnlyProperty>(EvaluatorTestSupport.Innermost(dotted.Error));
        Assert.Equal("Lib", dottedError.PropertyName);
        Assert.Equal(PropertyExposure.LocalOnlyConditionalAlgorithm, dottedError.Exposure);
    }

    [Theory]
    // A member capturing the branch binder is local-only exactly like a parameter-capturing
    // member: handed out on the algorithm channel to a body OUTSIDE the branch (`Apply` is a
    // root property, not inside `F`), it is refused at the access with the captured-parameter
    // reason even though the binder is dynamically live in that call.
    [InlineData("Apply(f) = f.X\nF(0) = 0\nF(n) = {\n    Lib = { public X = n }\n    Apply(Lib)\n}\nF(5)", typeof(EvalError.LocalOnlyProperty))]
    // A private member is not provided by `open` merely because the library is branch-local:
    // the nested body's X is unresolved, so it becomes that body's implicit parameter and `G`
    // read in a formula fails the ordinary zero-argument arity check. (A LONE row `G` would be
    // bare forwarding, which the head `0` cannot supply: a front-end rejection, FWD-02.)
    [InlineData("F(0) = {\n    Lib = { X = 1 }\n    G = {\n        open Lib\n        X\n    }\n    G + 0\n}\nF(n) = n\nF(0)", typeof(EvalError.ArityMismatch))]
    // An opened callable is never implicitly forwarded by a FORMULA under a closed head: `G` (an
    // alias of the opened X) read in a formula is X's zero-argument demand, which needs `k`. (A
    // LONE row `G` would be bare forwarding, which the head `n` cannot supply: FWD-02.)
    [InlineData("F(0) = 0\nF(n) = {\n    Lib = { public X = k }\n    G = {\n        open Lib\n        X\n    }\n    G + 0\n}\nF(5)", typeof(EvalError.ArityMismatch))]
    // A nested brace body keeps its own open implicit-parameter list: an unbound `n` in a
    // nested consumer becomes THAT body's implicit parameter (the branch acquires none), so
    // `G` read in a formula fails the zero-argument arity check exactly as an unforwarded
    // helper does.
    [InlineData("F(0) = {\n    Lib = { public X(k) = k }\n    G = {\n        open Lib\n        X(n)\n    }\n    G + 0\n}\nF(k) = k\nF(0)", typeof(EvalError.ArityMismatch))]
    public void Source_BranchLocalLibrary_KeepsCaptureAndPrivacyRules(string source, Type innermostError)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(root));
        Assert.True(result.IsError);
        var error = EvaluatorTestSupport.Innermost(result.Error);
        Assert.IsType(innermostError, error);
        if (error is EvalError.LocalOnlyProperty localOnly)
            Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, localOnly.Exposure);
    }

    [Fact]
    public void HostBranch_DeclaredLibraryOpenedByNestedBody_IsExportedThroughTheCompletePipeline()
    {
        // Host-built branch body declaring a library and a nested body opening it — the shape a
        // parser would produce — through the complete internal pipeline including exposure.
        var library = Body() with
        {
            Properties = [new Property("X", Body(new Expr.Num(1))) { IsPublic = true }],
        };
        var nested = Body(new Expr.Resolve("X")) with { Opens = [new Expr.Resolve("Lib")] };
        var branchBody = Body(new Expr.Resolve("G")) with
        {
            Properties = [new Property("Lib", library), new Property("G", nested)],
        };
        var conditional = new Algorithm.Conditional(null, [],
        [
            new CondBranch(new Pattern.LitInt(0), branchBody),
            new CondBranch(new Pattern.Bind("n"), Body(new Expr.Resolve("n"))),
        ]);
        var call = new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(0)]));
        var root = Body(call) with { Properties = [new Property("F", conditional)] };

        var detectedInput = ParameterDetector.Detect(root);
        var (detected, diagnostics) = detectedInput;
        Assert.Empty(diagnostics);
        var exposed = PropertyExposureResolver.Resolve(ImplicitArgumentResolver.Resolve(detectedInput));

        var family = Assert.IsType<Algorithm.Conditional>(Assert.Single(exposed.Properties).Value);
        var declared = family.Branches[0].Body.Properties.Single(property => property.Name == "Lib");
        Assert.Equal(PropertyExposure.Exported, declared.Exposure);
        Assert.Equal(PropertyExposure.Exported, Assert.Single(declared.Value.Properties).Exposure);
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(exposed));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([1m], result.Value);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void HostBranch_SharedDeclaredLibrary_ClassifiesOnceAndIsUsableInEveryRegion(bool reverse)
    {
        // ONE library node is declared by two branches (each opening it from a shared nested
        // consumer) and by the root (which dot-accesses it). Classification is a pure function
        // of the value: every region sees the same Exported verdict in either order, nothing
        // crosses a region boundary (the branch bodies stay independent rewrites), and the
        // rewrite work stays bounded by distinct nodes.
        var library = Body() with
        {
            Properties = [new Property("X", Body(new Expr.Num(1))) { IsPublic = true }],
        };
        var consumer = Body(new Expr.Resolve("X")) with { Opens = [new Expr.Resolve("Lib")] };
        Algorithm.User BranchBody() => Body(new Expr.Resolve("G")) with
        {
            Properties = [new Property("Lib", library), new Property("G", consumer)],
        };
        CondBranch[] branches = [new(new Pattern.LitInt(0), BranchBody()), new(new Pattern.LitInt(1), BranchBody())];
        if (reverse)
            Array.Reverse(branches);
        Property[] properties =
        [
            new Property("Lib", library),
            new Property("F", new Algorithm.Conditional(null, [], branches)),
        ];
        if (reverse)
            Array.Reverse(properties);
        var root = Body(
            new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(0)])),
            new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Num(1)])),
            new Expr.DotCall(new Expr.Resolve("Lib"), "X")) with { Properties = properties };
        var observations = new FrontEndTraversalObservations();

        var exposed = PropertyExposureResolver.Resolve(root, observations);

        var family = Assert.IsType<Algorithm.Conditional>(exposed.Properties.Single(property => property.Name == "F").Value);
        foreach (var branch in family.Branches)
        {
            var declared = branch.Body.Properties.Single(property => property.Name == "Lib");
            Assert.Equal(PropertyExposure.Exported, declared.Exposure);
            Assert.Equal(PropertyExposure.Exported, Assert.Single(declared.Value.Properties).Exposure);
        }
        Assert.NotSame(family.Branches[0].Body, family.Branches[1].Body);
        var rootLibrary = exposed.Properties.Single(property => property.Name == "Lib");
        Assert.Equal(PropertyExposure.Exported, Assert.Single(rootLibrary.Value.Properties).Exposure);
        Assert.InRange(observations.ExposureRewriteExpansions, 1, 12);
        var result = Evaluator.RunFlat(new Expr.AlgorithmExpr(exposed));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal([1m, 1m, 1m], result.Value);
    }
}
