using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// F10 — the Grace ELIGIBILITY boundary (Q-16 G-O, decided 2026-10-07: "effective" means
/// eligible, never "moved"). Grace `~` is valid on exactly one kind of occurrence: a FREE
/// bare name that its owner's implicit-signature collection promotes to one of the owner's
/// OWN inferred parameters — that is the one place its weight is consumed (Q7,
/// <c>StaticStructureQueries.Inputs</c>, which sums it and applies <c>GraceMovement.Apply</c>), whether
/// or not the weight then moves the name. Every other occurrence has no inferred parameter for
/// the weight to attach to and is the front-end error
/// <see cref="DiagnosticCode.InvalidGraceMarker"/> naming what fixed the binding: an explicit
/// parameter, a parameter of an enclosing algorithm, a visible property, a builtin, an opened
/// property, a dot member that always resolves structurally, or any occurrence on a closed
/// level (an explicit parameter list, a clause branch's own rows). Valid Grace is unchanged
/// (the positive controls at the end); the owner-local law in full is
/// <see cref="GraceOwnershipSemanticsTests"/>.
/// </summary>
public class GraceEffectivenessTests
{
    private static Diagnostic AssertIneffective(string source, string name, string reasonFragment, SourceSpan? span = null)
    {
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        Assert.StartsWith(
            $"Grace cannot reorder '{name}' because {reasonFragment}",
            diagnostic.Message,
            StringComparison.Ordinal);
        Assert.EndsWith("remove the marker.", diagnostic.Message, StringComparison.Ordinal);
        if (span is { } expected)
            Assert.Equal(expected, diagnostic.Span);
        return diagnostic;
    }

    private static IReadOnlyList<string> ParamsOf(string source, string propertyName = "K")
    {
        var root = SourceProvenance.ParseValid(source).Root;
        return Assert.Single(root.Properties, p => p.Name == propertyName).Value.Params;
    }

    private static string Display(string source)
    {
        var result = KatLangEngine.Run(source);
        Assert.True(result is RunResult.Success, $"Expected success but got: {result.ToDisplayString()}");
        return result.ToDisplayString().Replace("\r\n", "\n");
    }

    // ── Rejected: the occurrence's binding is already fixed ─────────────────

    [Theory]
    [InlineData("K(b, a) = b, ~a\nK(1, 2)", 1, 14, 1, 16)]
    [InlineData("K(b, a) = b, a~\nK(1, 2)", 1, 14, 1, 16)]
    [InlineData("K(b, a) = b, ~~a\nK(1, 2)", 1, 14, 1, 17)]
    [InlineData("K(b, a) = (b, ~a)\nK(1, 2)", 1, 15, 1, 17)]
    [InlineData("F(v) = v\nK(b, a) = F(~a)\nK(1, 2)", 2, 13, 2, 15)]
    [InlineData("K(b, a) = b, [~a]\nK(1, 2)", 1, 15, 1, 17)]
    public void GraceOnAnExplicitParameter_IsRejected(string source, int line, int column, int endLine, int endColumn)
        => AssertIneffective(
            source, "a", "it already resolves to an explicit parameter", new SourceSpan(line, column, endLine, endColumn));

    [Fact]
    public void GraceOnAnExplicitParameter_InsideARedundantGroup_IsRejectedAtTheOccurrence()
    {
        // Parentheses group syntax: `(~a)` IS the graced name `~a` (a redundant group is
        // erased), and a graced name keeps its own exact span, so the report locates the
        // marked occurrence inside the group, exactly as in `(b, ~a)`.
        AssertIneffective(
            "K(b, a) = b, (~a)\nK(1, 2)", "a", "it already resolves to an explicit parameter", new SourceSpan(1, 15, 1, 17));
    }

    [Theory]
    [InlineData("X = 1\nK = ~X + 2\nK", "X")]
    [InlineData("X = 1\nK = X~ + 2\nK", "X")]
    [InlineData("X = 1\nK = ~X(2)\nK", "X")]
    [InlineData("Outer = {\n    X = 1\n    Inner = ~X + y\n    Inner(1)\n}\nOuter", "X")]
    [InlineData("Obj = {\n    public V = 42\n    0\n}\nObj~.V", "Obj")]
    public void GraceOnAVisibleProperty_IsRejected(string source, string name)
        => AssertIneffective(source, name, "it already resolves to a property");

    [Fact]
    public void GraceOnABuiltin_IsRejected()
    {
        AssertIneffective("K = ~count((1, 2)) + x\nK(1)", "count", "it already resolves to the builtin 'count'");
        AssertIneffective("S = 1, 2, 3\nS.~count", "count", "it already resolves to the builtin 'count'");
        AssertIneffective("K = ~pi * r\nK(2)", "pi", "it already resolves to the builtin 'pi'");
    }

    [Fact]
    public void GraceOnAnOpenedProperty_IsRejected()
        => AssertIneffective(
            "Lib = { public V = 1 }\nK = {\n    open Lib\n    ~V + x\n}\nK(1)",
            "V",
            "it already resolves to an opened property");

    [Theory]
    [InlineData("F(x) = {\n    Inner = ~x + y\n    Inner(1)\n}\nF(2)", "x")]
    [InlineData("F(x) = {\n    Inner = x~ + y\n    Inner(1)\n}\nF(2)", "x")]
    [InlineData("Outer(a, t) = {\n    P = a~.t\n    P\n}\nOuter(1, {x+1})", "a")]
    [InlineData("Outer(a, t) = {\n    P = a.~t\n    P\n}\nOuter(1, {x+1})", "t")]
    [InlineData("F(x) = {\n    Inner = {\n        Deep = ~x + y\n        Deep(1)\n    }\n    Inner\n}\nF(2)", "x")]
    public void GraceOnAParameterOfAnEnclosingAlgorithm_IsRejected(string source, string name)
        => AssertIneffective(source, name, "it already resolves to a parameter of an enclosing algorithm");

    [Theory]
    [InlineData("K(a, t) = a~.t\nK(7, {a+1})", "a")]
    [InlineData("K(a, t) = a.~t\nK(7, {a+1})", "t")]
    [InlineData("K(a, t) = a~.t.string\nK(7, {a+1})", "a")]
    public void GraceUnderAClosedExplicitList_IsRejectedForBothDotForms(string source, string name)
        => AssertIneffective(source, name, "it already resolves to an explicit parameter");

    [Fact]
    public void GraceOnAnUndeclaredNameUnderAClosedList_ReportsBothProblems()
    {
        // The name is undeclared (the closed-list rule) AND the marker has no inferred
        // parameter to weight (nothing is inferred under an explicit list): both facts are
        // reported, once each.
        var diagnostics = SourceProvenance.ExpectFrontEndError("K(b) = b + ~a\nK(1)");
        Assert.Equal(2, diagnostics.Count);
        Assert.Contains(diagnostics, d => d.Code == DiagnosticCode.UndeclaredIdentifier);
        var grace = Assert.Single(diagnostics, d => d.Code == DiagnosticCode.InvalidGraceMarker);
        Assert.Contains(
            "because this algorithm's explicit parameter list fixes its parameters, so nothing is inferred at this level",
            grace.Message,
            StringComparison.Ordinal);
    }

    [Fact]
    public void GraceOnAStructurallyResolvedMember_IsRejected()
    {
        // The receiver's statically known algorithm declares `V`, so the member never
        // joins the implicit parameters and the marker is meaningless — while an
        // OPAQUE receiver keeps the member occurrence effective (positive controls).
        AssertIneffective(
            "Obj = {\n    public V = 42\n    0\n}\nObj.~V",
            "V",
            "the member 'V' always resolves structurally on its receiver");
        // Q-17 S-C: `.string` never consults a lexical `string`, so its occurrence never joins
        // the implicit parameters on any receiver — the reason names what the edge CAN select.
        // An opaque receiver may declare a `string` member (which then wins), a receiver known
        // to lack one is the intrinsic, and a receiver known to declare one is that member.
        AssertIneffective(
            "K = x.~string\nK(5)",
            "string",
            "'.string' is the dot-only intrinsic unless its receiver declares a member named 'string'");
        AssertIneffective("v = 5\nK = v.~string\nK", "string", "'.string' is the dot-only intrinsic on this receiver");
        AssertIneffective(
            "Obj = {\n    public string = 42\n    0\n}\nObj.~string",
            "string",
            "the member 'string' always resolves structurally on its receiver");
    }

    [Fact]
    public void EachIneffectiveOccurrence_IsReportedAtItsOwnSpan()
    {
        var diagnostics = SourceProvenance.ExpectFrontEndError("X = 1\nK = ~X + X~\nK");
        Assert.Equal(2, diagnostics.Count);
        Assert.All(diagnostics, d => Assert.Equal(DiagnosticCode.InvalidGraceMarker, d.Code));
        Assert.Equal(new SourceSpan(2, 5, 2, 7), diagnostics[0].Span);
        Assert.Equal(new SourceSpan(2, 10, 2, 12), diagnostics[1].Span);
    }

    [Fact]
    public void LiftingOwner_ReportsEachOccurrenceExactlyOnce()
    {
        // `Need = v` gives Need an implicit parameter that Q's bare `Need` read lifts
        // into Q's own signature as a forwarded parameter. Forwarding re-runs no name
        // resolution (Q-04: the former ownership-completion replay is gone), so the
        // report lives in the detector's rewrite pass — and is issued exactly once.
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError("Need = v\nQ = {\n    X = 1\n    ~X + Need\n}\nQ(1)"));
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, diagnostic.Code);
        Assert.StartsWith("Grace cannot reorder 'X' because it already resolves to a property", diagnostic.Message, StringComparison.Ordinal);
        Assert.Equal(new SourceSpan(4, 5, 4, 7), diagnostic.Span);
    }

    [Fact]
    public void CompletionRun_KeepsAnEffectiveMarkerSilent()
    {
        // The same lifting shape with an EFFECTIVE marker: `b` is a free name of Q,
        // so the completion run — which keeps Q's inferred (not explicit) signature —
        // must report nothing and keep the reordered signature.
        var parsed = Parser.Parse("Need = v\nQ = {\n    a + ~b + Need\n}\nQ(1, 2, 3)");
        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(d => d.Message)));
        var q = Assert.Single(parsed.Root.Properties, p => p.Name == "Q").Value;
        Assert.Equal("b", q.Params[0]);
        Assert.Equal("a", q.Params[1]);
        Assert.Contains("v", q.Params);
    }

    [Theory]
    [InlineData("K(a) = ~a~", "a", "it already resolves to an explicit parameter")]
    [InlineData("X = 1\nK = ~~X~~", "X", "it already resolves to a property")]
    [InlineData("K = ~count~(1)", "count", "it already resolves to the builtin 'count'")]
    public void CancellingMarkers_StillValidateTheirBinding(string source, string name, string reason)
        => AssertIneffective(source, name, reason);

    [Fact]
    public void ForwardedEnclosingParameter_LeavesTheGracedBindingAndItsReason()
    {
        // Q-04: Outer receives a forwarded `v` for Need, but Inner's graced `v` keeps the
        // opened-property binding name resolution gave it — forwarding never re-selects a binding
        // (formerly the ownership-completion pass rebound it and re-worded the reason).
        const string source = "Lib = { public v = 99 }\nOuter = {\nInner = { open Lib\n~v }\nNeed = v\nInner + Need\n}\nOuter(7)";
        AssertIneffective(source, "v", "it already resolves to an opened property",
            new SourceSpan(4, 1, 4, 3));
        var model = SemanticModelBuilder.Build(Parser.Parse(source));
        Assert.Equal(IdentifierClassification.PropertyReference,
            model.FindResolutionAt(new SourcePosition(4, 2))!.Classification);
    }

    [Theory]
    [InlineData("Other(w) = ~w", "explicit parameter")]
    [InlineData("Other(w) = 1.~w", "explicit parameter")]
    [InlineData("~count(1)", "builtin 'count'")]
    [InlineData("Obj.~V", "always resolves structurally")]
    public void UnrelatedOwnershipChange_CannotEraseAnotherGraceError(string occurrence, string reason)
    {
        const string prefix = "Lib = { public v = 99 }\nObj = { V = 1 }\nOuter = {\nInner = { open Lib\nv }\nNeed = v\n";
        var parsed = Parser.Parse(prefix + occurrence + "\nInner + Need\n}\nOuter(7)");
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, diagnostic.Code);
        Assert.Contains(reason, diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void SharedMemberMarker_IsReportedOnceAndKeepsRewriteSharing()
    {
        var name = new Expr.Resolve("V") { Span = new SourceSpan(2, 4, 2, 5) };
        var grace = new Expr.Grace(name, -1) { Span = new SourceSpan(2, 3, 2, 5) };
        var first = new Expr.DotCall(new Expr.Num(1), "V", null) { LexicalFallback = grace };
        var second = new Expr.DotCall(new Expr.Num(2), "V", null) { LexicalFallback = grace };
        var syntax = Parser.ParseSyntax("V(x) = x");
        Assert.False(syntax.HasErrors);
        var root = syntax.Root with { Output = [first, second, grace, name] };
        var detected = ParameterDetector.Detect(root);
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, Assert.Single(detected.Diagnostics).Code);
        Assert.Same(Assert.IsType<Expr.DotCall>(detected.Root.Output[0]).LexicalFallback,
            Assert.IsType<Expr.DotCall>(detected.Root.Output[1]).LexicalFallback);
    }

    [Fact]
    public async Task LoadedModule_GraceValidationUsesTheNameResolutionBinding()
    {
        const string module = "Lib = { public v = 99 }\nOuter = {\nInner = { open Lib\n~v }\nNeed = v\nInner + Need\n}\nOuter(7)";
        var options = new RunOptions { DownloadCode = (_, _) => ValueTask.FromResult(module) };
        var parsed = await Parser.ParseAsync("M = load('https://katlang.org/grace.kat')\nM", options);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, diagnostic.Code);
        Assert.Contains("an opened property", diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task DeferredLoadedModule_RevalidatesGraceOnlyWhenSelected()
    {
        const string module = "Lib = { public v = 99 }\nOuter = {\nInner = { open Lib\n~v }\nNeed = v\nInner + Need\n}\nOuter(7)";
        const string source = "F(0) = 0\nF(n) = { M = load('https://katlang.org/grace.kat')\nM }\n";
        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (_, _) => { fetches++; return ValueTask.FromResult(module); },
        };
        Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source + "F(0)", options));
        Assert.Equal(0, fetches);
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source + "F(1)", options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.InvalidGraceMarker, error.Code);
        Assert.Contains("an opened property", error.Message, StringComparison.Ordinal);
        // The marker sits on the module's line 4, which is no position in this document:
        // the report is positioned at the import site, the declaring `M` of the branch body.
        Assert.Equal(new SourceSpan(2, 10, 2, 11), error.Span);
        Assert.Equal(1, fetches);
    }

    [Theory]
    [InlineData("")]
    [InlineData("Lib = { public V = 1 }\n")]
    public void ParameterOwnedOpen_AndGraceAgreeWithoutSearchingFarther(string prefix)
    {
        var parsed = Parser.Parse(prefix + "F(Lib) = {\nopen Lib\n~Lib\n}");
        Assert.Equal(2, parsed.Diagnostics.Count);
        Assert.Single(parsed.Diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
        var grace = Assert.Single(parsed.Diagnostics, d => d.Code == DiagnosticCode.InvalidGraceMarker);
        Assert.Contains("explicit parameter", grace.Message, StringComparison.Ordinal);
        var model = SemanticModelBuilder.Build(parsed);
        var line = prefix.Length == 0 ? 3 : 4;
        Assert.Equal(IdentifierClassification.ExplicitParameterReference,
            model.FindResolutionAt(new SourcePosition(line, 2))!.Classification);
    }

    [Fact]
    public void GraceNextToASplitDeclarationHead_HasOnlyItsOwnBindingError()
    {
        var free = Parser.Parse("~q\n= 1\nKeep = 2\nKeep");
        Assert.Equal(DiagnosticCode.UnexpectedToken, Assert.Single(free.Diagnostics).Code);
        var bound = Parser.Parse("q = 0\n~q\n= 1\nKeep = 2\nKeep");
        Assert.Equal(2, bound.Diagnostics.Count);
        Assert.Single(bound.Diagnostics, d => d.Code == DiagnosticCode.UnexpectedToken);
        var grace = Assert.Single(bound.Diagnostics, d => d.Code == DiagnosticCode.InvalidGraceMarker);
        Assert.Equal(new SourceSpan(2, 1, 2, 3), grace.Span);
    }

    [Theory]
    [InlineData("K = y, ~x~", "(2, 1)")]
    [InlineData("K = y, (~x~)", "(2, 1)")]
    public void CancellingFreeMarkers_PreserveOrderAndGrouping(string declaration, string expected)
    {
        Assert.Equal(["y", "x"], ParamsOf(declaration));
        Assert.Equal(expected, Display(declaration + "\nK(2, 1)"));
        // The cancelling run survives parsing as a weight-0 Grace node (so the
        // eligibility check still sees it); redundant parentheses around it are
        // erased, so `(~x~)` is the very node `~x~` is.
        var syntax = Parser.ParseSyntax("(~x~)");
        Assert.False(syntax.HasErrors);
        Assert.Equal(0, Assert.IsType<Expr.Grace>(Assert.Single(syntax.Root.Output)).Weight);
    }

    [Fact]
    public void Engine_ReportsTheStructuredFrontEndCode()
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("K(b, a) = b, ~a\nK(1, 2)"));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.InvalidGraceMarker, error.Code);
        Assert.Equal(new SourceSpan(1, 14, 1, 16), error.Span);
    }

    [Fact]
    public void RecoveryTree_StripsTheMarkerLikeEveryOtherGrace()
    {
        // The rejected program still elaborates for tooling: the marker is stripped and
        // the occurrence classifies as the explicit parameter it already was, so the
        // recovery tree is exactly the ungraced program's tree.
        var graced = Parser.Parse("K(b, a) = b, ~a");
        Assert.True(graced.HasErrors);
        var k = Assert.Single(graced.Root.Properties).Value;
        Assert.Equal(["b", "a"], k.Params);
        Assert.Equal("a", Assert.IsType<Expr.Param>(k.Output[1]).Name);
        Assert.Null(DotCallElaborationInvariant.CheckElaborated(graced.Root));
    }

    [Theory]
    [InlineData("K(b, a) = b, ~a", 1, 15, IdentifierClassification.ExplicitParameterReference, "explicit parameter")]
    [InlineData("X = 1\nK = ~X + 2", 2, 6, IdentifierClassification.PropertyReference, "a property")]
    [InlineData("K = ~count((1, 2)) + x", 1, 6, IdentifierClassification.Builtin, "the builtin 'count'")]
    public void Diagnostic_AgreesWithTheSemanticModelsResolution(
        string source, int line, int column, IdentifierClassification classification, string reasonFragment)
    {
        // The report's reason comes from the SAME owner walk the editor resolves with,
        // so the graced occurrence classifies exactly as the reason says.
        var parsed = Parser.Parse(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Contains(reasonFragment, diagnostic.Message, StringComparison.Ordinal);

        var model = SemanticModelBuilder.Build(parsed);
        var resolution = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(line, column)));
        Assert.Equal(classification, resolution.Classification);
    }

    // ── Recovery: a marked reference stays the reference it is ──────────────

    private const string AProperty = "it already resolves to a property";
    private const string AnOpenedProperty = "it already resolves to an opened property";
    private const string AnEnclosingParameter = "it already resolves to a parameter of an enclosing algorithm";

    /// <summary>
    /// Name, reason and source of programs refused for ONE ineffective marker, on the name whose lone row makes a body a
    /// reference or a carrier.
    /// </summary>
    public static TheoryData<string, string, string> MarkedReferences
    {
        get
        {
            var programs = new TheoryData<string, string, string>
            {
                { "v", AnOpenedProperty, "Lib = { public v = 99 }\nOuter = {\nInner = { open Lib\n~v }\nNeed = v\nInner + Need\n}\nOuter(7)" },
            };
            // An opened name in a body of its own, beside a sibling that infers the same name or another one.
            foreach (var row in new[] { "~v", "v~" })
            {
                foreach (var need in new[] { "v", "z" })
                    programs.Add("v", AnOpenedProperty, $"Lib={{public v=99}}\nOuter={{\nInner={{open Lib\n{row}}}\nNeed={need}\nInner + Need\n}}\nOuter(7)");
            }

            // A chain of references to a callable, to a value and to another reference, read together in a formula.
            foreach (var row in new[] { "~P", "{~P}", "P~", "{P~}" })
            {
                foreach (var declarations in new[] { "P(x)=x", "P=1", "P(x)=x\nop=1", "P=F\nF(x)=x" })
                    programs.Add("P", AProperty, $"{declarations}\nA={row}\nB=A\nC=B+A+1\n0");
            }

            return programs;
        }
    }

    /// <summary>The same for the other references a lone row can be, and for the places that read one.</summary>
    public static TheoryData<string, string, string> OtherMarkedReferences => new()
    {
        // The target: a member path, an `.Algorithm` link, a clause family, a builtin, an opened callable.
        { "Lib", AProperty, "Lib={public Sub={public X=5}}\nA=~Lib.Sub\nB=A\nB.X" },
        { "Lib", AProperty, "Lib={public Sub={public X=5}}\nA=Lib~.Sub\nB=A\nB.X" },
        { "Sub", "the member 'Sub' always resolves structurally on its receiver", "Lib={public Sub={public X=5}}\nA=Lib.~Sub\nB=A\nB.X" },
        { "P", AProperty, "P(x)=x\nA=~P.Algorithm\nB=A\nC=B+A+1\n0" },
        { "P", AProperty, "P(0)=1\nP(n)=n\nA=~P\nB=A\nC=B+A+1\n0" },
        { "P", AProperty, "P(x,y)=x+y\nA=~P\nB=A\nC=B+A+1\n0" },
        { "count", "it already resolves to the builtin 'count'", "A=~count\nB=A\nC=B+A+1\n0" },
        { "P", AnOpenedProperty, "Lib={public P(x)=x}\nO={open Lib\nA=~P\nB=A\nC=B+A+1\nC}\nO(1)" },
        // The body that holds the row: a closed list, a clause, a public member, a nested owner.
        { "P", AProperty, "P(x)=x\nA(x)=~P\nB=A\nC=B+A+1\n0" },
        { "P", AProperty, "P(x)=x\nA(0)=1\nA(x)=~P\nB=A\nC=B+A+1\n0" },
        { "P", AProperty, "P(x)=x\nM={public A=~P}\nB=M.A\nC=B+M.A+1\n0" },
        { "P", AProperty, "P(x)=x\nO={A=~P\nB=A\nC=B+A+1\nC}\nO(1)" },
        // The reader: an open target, a step through the reference, a step inside an open target.
        { "Lib", AProperty, "Lib={public X=5}\nA=~Lib\nUse()={open A\nX}\nUse()" },
        { "Lib", AProperty, "Lib={public X=5}\nA=Lib~\nB=A\nB.X + A.X" },
        { "Lib", AProperty, "Lib={public Sub={public X=5}}\nA=~Lib\nUse()={open A.Sub\nX}\nUse()" },
        { "Lib", AProperty, "Lib={public Sub={public X=5}}\nA=Lib~.Sub\nUse()={open A\nX}\nUse()" },
        // A reference to an enclosing parameter, and to an input of the root, stays a runtime one.
        { "p", AnEnclosingParameter, "F(p)={R=~p\nUse()={open R\n0}\nUse()}\nF(1)" },
        { "p", AnEnclosingParameter, "F(p)={R=~p.M\nS=R\n1}\nF(1)" },
        { "p", AnEnclosingParameter, "R=~p\nUse()={open R\n0}\n1, p" },
        { "p", AnEnclosingParameter, "R=~p.M\nUse()={open R\n0}\n1, p" },
        // References that return to themselves.
        { "A", AProperty, "A=~A\n0" },
        { "B", AProperty, "A=~B\nB=A\n0" },
        // A marked callee, argument and operand are no lone reference row: their body stays a calculation.
        { "P", AProperty, "P(x)=x\nA=~P(1)\nA" },
        { "P", AProperty, "P(x)=x\nG(f)=f(1)\nA=G(~P)\nA" },
        { "P", AProperty, "P(x)=x\nA=~P+1\nB=A\nC=B+A+1\n0" },
    };

    [Theory]
    [MemberData(nameof(MarkedReferences))]
    [MemberData(nameof(OtherMarkedReferences))]
    public async Task IneffectiveMarkerOnAReference_LeavesTheTreeOfItsUnmarkedTwin(string name, string reason, string source)
    {
        // The twin has a blank where the marker stands, so every identifier keeps its coordinates and no error remains.
        var index = source.IndexOf('~');
        Assert.Equal(index, source.LastIndexOf('~'));
        var twin = SourceProvenance.ParseValid(source.Remove(index, 1).Insert(index, " "));
        var line = source[..index].Count(static c => c == '\n') + 1;
        var marker = new SourcePosition(line, index - source.LastIndexOf('\n', index));

        // One refusal, at the marked occurrence, and nothing is evaluated.
        var afterTheName = string.CompareOrdinal(source, index + 1, name, 0, name.Length) != 0;
        var column = afterTheName ? marker.Column - name.Length : marker.Column;
        AssertIneffective(source, name, reason, new SourceSpan(line, column, line, column + name.Length + 1));
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            Assert.Equal(KatLangErrorCode.InvalidGraceMarker, Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors).Code);

        var recovered = SourceProvenance.ParseAllowingDiagnostics(source);
        ElaboratedTreeCorrespondence.AssertSame(twin.Root, recovered.Root, marker);
        ElaboratedTreeCorrespondence.AssertSameEditorView(twin.Parsed, recovered.Parsed);
    }

    [Theory]
    [InlineData("P(x)=x", "P", true)]
    [InlineData("P(x)=x\nop=1", "P", true)]
    [InlineData("P=F\nF(x)=x", "F", true)]
    [InlineData("P=1", "P", false)]
    public void MarkedReference_KeepsItsKind_AndTheFormulaLiftsItsInputOnce(string declarations, string target, bool lifts)
    {
        foreach (var (row, carrier) in new[]
        {
            ("~P", false), ("P~", false), ("~~P", false), ("~P~", false), ("(~P)", false),
            ("{~P}", true), ("{P~}", true), ("{~~P}", true), ("{~P~}", true),
        })
        {
            var root = SourceProvenance.ParseAllowingDiagnostics($"{declarations}\nA={row}\nB=A\nC=B+A+1\n0").Root;
            Algorithm Body(string name) => Assert.Single(root.Properties, property => property.Name == name).Value;
            var (a, b) = (Assert.IsType<Algorithm.Alias>(Body("A")), Assert.IsType<Algorithm.Alias>(Body("B")));

            // The braces give `A` an identity of its own; without them it is its target. One target and signature either way.
            Assert.Equal((!carrier, true), (a.IsReference, b.IsReference));
            Assert.Same(Body(target).Declaration!.Written, a.ResolvedTarget!.Algorithm.Declaration!.Written);
            Assert.Same(Body(target).Declaration!.Written, b.ResolvedTarget!.Algorithm.Declaration!.Written);
            Assert.Same(Body(carrier ? "A" : target).Declaration!.Written, b.ResolvedStructure!.Declaration!.Written);

            // `C = B + A + 1` infers the one input both references need and passes it to each.
            var c = Assert.IsType<Algorithm.User>(Body("C"));
            Assert.Equal(lifts ? ["x"] : [], c.Params);
            var references = Assert.IsType<Expr.Binary>(Assert.IsType<Expr.Binary>(Assert.Single(c.Output)).Left);
            foreach (var (operand, name) in new[] { (references.Left, "B"), (references.Right, "A") })
            {
                var reference = operand;
                if (lifts)
                {
                    var call = Assert.IsType<Expr.Call>(operand);
                    var argument = Assert.IsType<Expr.Param>(Assert.Single(call.Args));
                    Assert.Equal("x", argument.Name);
                    Assert.Null(argument.Span);
                    reference = call.Function;
                }

                Assert.Equal(name, Assert.IsType<Expr.Resolve>(reference).Name);
            }
        }
    }

    /// <summary>
    /// The marker decides nothing before its eligibility is checked: on a free name of the body itself it stays valid and
    /// orders the signature, whether or not the name is the body's lone row.
    /// </summary>
    [Theory]
    [InlineData("A=~x\nB=A(4)\nB", "x", "4")]
    [InlineData("A={~x}\nA(4)", "x", "4")]
    [InlineData("A=x - ~y\nA(1, 10)", "y,x", "9")]
    [InlineData("A=x~ - y\nA(1, 10)", "y,x", "9")]
    [InlineData("O={A=~x\nA(3)}\nO", null, "3")]
    public void MarkerOnAFreeNameOfItsOwnBody_StaysValid(string source, string? signature, string expected)
    {
        if (signature is not null)
            Assert.Equal(signature.Split(','), ParamsOf(source, "A"));
        Assert.Equal(expected, Display(source));
    }

    /// <summary>
    /// A valid marker's row is never read as the reference it would be without the marker. Here the name on that row is
    /// what the reference would decide: whether an outer level supplies `b` depends on where the chain through `Cb` leads.
    /// Without the marker that question has no answer (A1); with it `Cb` is a calculation with its own input `b`.
    /// </summary>
    [Theory]
    [InlineData("R = C1\nC1 = {\n    b = 1\n    Cb\n}\nCb = ~b\nR.b")]
    [InlineData("{\n    R = C1\n    C1 = {\n        b = 1\n        Cb\n    }\n    Cb = ~b\n    R.b\n}")]
    [InlineData("Lib2 = { y = 1 }\n{\n    R = C\n    C = {\n        T = Lib2\n        ~y\n    }\n    R.T.y\n}")]
    public async Task ValidMarkerThatEndsACircularChain_KeepsItsProgram(string source)
    {
        Assert.All(SourceProvenance.ExpectFrontEndError(source.Replace('~', ' ')),
            static error => Assert.Equal(DiagnosticCode.SelfDependentInferredParameters, error.Code));

        Assert.Empty(SourceProvenance.ParseValid(source).Parsed.Diagnostics);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            Assert.Equal("1", Assert.IsType<RunResult.Success>(run).ToDisplayString());
    }

    // ── The text of a clause that loads a module ────────────────────────────

    private static RunOptions Loading(List<string> fetched, string module = "public Q = 1", bool forceAsyncTwin = false) => new()
    {
        AllowedHosts = ["modules.example"],
        DownloadCode = (url, _) =>
        {
            fetched.Add(url);
            return ValueTask.FromResult(module);
        },
        // An asynchronous host operation the program never calls: it forces the run onto the async twin.
        HostOperations = forceAsyncTwin
            ? HostOperations.Create(HostOperation.CreateAsync("unused", (_, _) => throw new InvalidOperationException("never called")))
            : null,
    };

    /// <summary>
    /// The same twins where a module takes part: a marker in the module's own text, which is reported at its import; one on a
    /// name a module provides; and one of a program whose loading clause nobody selects, read there or not.
    /// </summary>
    [Theory]
    [InlineData("M = load('https://modules.example/m.kat')\nM.C(3)", "P(x) = x\nA = ~P\nB = A\npublic C = B + A + 1", 1, 1, 2, "7")]
    [InlineData("open 'https://modules.example/m.kat'\nC(3)", "P(x) = x\nA = ~P\nB = A\npublic C = B + A + 1", 1, 6, 37, "7")]
    [InlineData("open 'https://modules.example/m.kat'\nA = ~X\nB = A\nC = B + A + 1\nC(3)", "public X = y * 10", 2, 5, 7, "61")]
    [InlineData("M = load('https://modules.example/m.kat')\nA = ~M.X\nB = A\nC = B + A + 1\nC(3)", "public X = y * 10", 2, 5, 7, "61")]
    [InlineData("P(x) = x\nA = ~P\nB = A\nC = B + A + 1\nF(0) = 0\nF(n) = { open 'https://modules.example/m.kat'\nX(n) }\nC(3) + F(0)", "public X = y * 10", 2, 5, 7, "7")]
    [InlineData("P(x) = x\nA = ~P\nF(0) = 7\nF(n) = { open 'https://modules.example/m.kat'\nC = A + 1\nX(n) + C(1) }\nF(0)", "public X = y * 10", 2, 5, 7, "7")]
    // The block belongs to the eager program. Its opened P is already known even though an unrelated clause waits.
    [InlineData("open {\n    open L\n    L = { public P(x) = x }\n    A = ~P\n    B = A\n    public C = B + A + 1\n}\nF(0) = 0\nF(n) = { open 'https://modules.example/m.kat'\nX(n) }\nC(3) + F(0)", "public X = y * 10", 4, 9, 11, "7")]
    public async Task IneffectiveMarkerWhereAModuleTakesPart_LeavesTheTreeOfItsUnmarkedTwin(string source, string module, int line, int column, int end, string value)
    {
        var fetched = new List<string>();
        var (twin, twinModule) = (source.Replace('~', ' '), module.Replace('~', ' '));
        var unmarked = await SourceProvenance.ParseValidAsync(twin, Loading(fetched, twinModule));
        var recovered = await Parser.ParseAsync(source, Loading(fetched, module));
        var refusal = Assert.Single(recovered.Diagnostics);
        Assert.Equal((DiagnosticCode.InvalidGraceMarker, new SourceSpan(line, column, line, end)), (refusal.Code, refusal.Span));
        // A marker in module text has no place in this document, so no extent here holds it.
        var marker = source.Contains('~', StringComparison.Ordinal) ? new SourcePosition(line, column) : new SourcePosition(1_000, 1);
        ElaboratedTreeCorrespondence.AssertSame(unmarked.Root, recovered.Root, marker);
        ElaboratedTreeCorrespondence.AssertSameEditorView(unmarked.Parsed, recovered);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, Loading(fetched, module)));
        Assert.Equal(KatLangErrorCode.InvalidGraceMarker, Assert.Single(failure.Errors).Code);
        Assert.Equal(value, Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(twin, Loading(fetched, twinModule))).ToDisplayString());
    }

    /// <summary>
    /// Before such a clause is selected its text is refused only for what no module can change (MOD-10): a marker on a
    /// name the text itself declares or binds is. The provisional tree is then the twin's, with no other error, and
    /// nothing is fetched for either text.
    /// </summary>
    [Theory]
    [InlineData("P", AProperty, "G(0) = 1\nG(n) = {\n    open 'https://modules.example/m.kat'\n    P(x) = x\n    A = ~P\n    B = A\n    C = B + A + 1\n    C(1)\n}\nG(0)")]
    [InlineData("Lib", AProperty, "G(0) = 1\nG(n) = {\n    M = load('https://modules.example/m.kat')\n    Lib = { public X = 5 }\n    A = ~Lib\n    Use() = { open A\n        X }\n    Use()\n}\nG(0)")]
    [InlineData("P", AProperty, "G(0) = 1\nG(n) = {\n    open 'https://modules.example/m.kat'\n    H = { open { P(x) = x\n            public A = ~P }\n        A(4) }\n    H\n}\nG(0)")]
    [InlineData("P", AProperty, "G(0) = 1\nG(n) = {\n    open 'https://modules.example/m.kat'\n    P(x) = x\n    K(0) = 2\n    K(m) = { open 'https://modules.example/m.kat'\n        A = ~P\n        A(m) }\n    K(n)\n}\nG(0)")]
    [InlineData("n", AnEnclosingParameter, "G(0) = 1\nG(n) = {\n    M = load('https://modules.example/m.kat')\n    A = ~n\n    H() = A.w\n    H()\n}\nG(0)")]
    [InlineData("p", AnEnclosingParameter, "F(p) = {\n    G(0) = 1\n    G(n) = {\n        M = load('https://modules.example/m.kat')\n        A = ~p\n        H() = A.w\n        H()\n    }\n    G(0)\n}\nF(4)")]
    public async Task FixedMarkerOfAnUnselectedClause_LeavesTheProvisionalTreeOfItsTwin(string name, string reason, string source)
    {
        var index = source.IndexOf('~');
        var twin = source.Remove(index, 1).Insert(index, " ");
        var marker = new SourcePosition(source[..index].Count(static c => c == '\n') + 1, index - source.LastIndexOf('\n', index));
        var fetched = new List<string>();

        var unmarked = await SourceProvenance.ParseValidAsync(twin, Loading(fetched));
        var recovered = await Parser.ParseAsync(source, Loading(fetched));
        var refusal = Assert.Single(recovered.Diagnostics);
        Assert.Equal((DiagnosticCode.InvalidGraceMarker, new SourceSpan(marker.Line, marker.Column, marker.Line, marker.Column + name.Length + 1)),
            (refusal.Code, refusal.Span));
        Assert.StartsWith($"Grace cannot reorder '{name}' because {reason}", refusal.Message, StringComparison.Ordinal);
        ElaboratedTreeCorrespondence.AssertSame(unmarked.Root, recovered.Root, marker);
        ElaboratedTreeCorrespondence.AssertSameEditorView(unmarked.Parsed, recovered);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, Loading(fetched)));
        Assert.Equal(KatLangErrorCode.InvalidGraceMarker, Assert.Single(failure.Errors).Code);
        Assert.Equal("1", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(twin, Loading(fetched))).ToDisplayString());
        Assert.Empty(fetched);
    }

    // `Lib` supplies `Z`, and the module opened nearer may supply its own first.
    private const string ModuleNearerThanTheProvider = "Lib = { public Z(p) = p * 2 }\nF(p) = {\n    open Lib\n    public G(0) = 1\n    public G(n) = {\n        open 'https://modules.example/m.kat'\n        A = ~Z\n        A + 1\n    }\n    0\n}\nF.G(0)";

    // `L` supplies `Z`, and the module opened beside it may supply another.
    private const string ModuleBesideTheProvider = "F(p) = {\n    public G(0) = 1\n    public G(n) = {\n        H = { open { open L, 'https://modules.example/m.kat'\n                L = { public Z(p) = p * 2 }\n                public A = ~Z }\n            A + 1 }\n        H\n    }\n    0\n}\nF.G(0)";

    /// <summary>Whether the module stands beside the provider, the marked name, the clause called, and the module's text.</summary>
    public static TheoryData<bool, string, int, string> ProvidersAModuleMayChange
    {
        get
        {
            var cases = new TheoryData<bool, string, int, string>();
            foreach (var beside in new[] { false, true })
                foreach (var marked in new[] { "~Z", "Z~" })
                    foreach (var call in new[] { 0, 1 })
                        foreach (var module in new[] { "public Q = 1", "public Z(p) = p * 3" })
                            cases.Add(beside, marked, call, module);
            return cases;
        }
    }

    /// <summary>
    /// A CHANGE OF PROVIDER ALONE DOES NOT KEEP A MARKER WAITING (MOD-10, the second owner decision of 2026-12-29). A module opened
    /// nearer than the provider of `Z` may supply `Z` first, and one opened beside it may make the name ambiguous. Some `open`
    /// supplies `Z` either way, and that is the whole reason. So the marker is refused before the selection, whichever clause
    /// is called and whatever the module holds, and nothing is fetched, charged or materialized. The ambiguity stays open: only
    /// the eager twin, whose module text is in place, can report it. The marked row stays the calculation it is written as. Read as
    /// a reference it would forward the parameter of `Z`, and `G` would be a member only the inside of `F` can read.
    /// </summary>
    [Theory]
    [MemberData(nameof(ProvidersAModuleMayChange))]
    public async Task MarkerWhoseProviderAModuleMayChange_IsRefusedBeforeTheSelection(bool beside, string marked, int call, string module)
    {
        var source = (beside ? ModuleBesideTheProvider : ModuleNearerThanTheProvider)
            .Replace("~Z", marked, StringComparison.Ordinal).Replace("F.G(0)", $"F.G({call})", StringComparison.Ordinal);
        var eager = source.Replace("'https://modules.example/m.kat'", "{ " + module + " }", StringComparison.Ordinal);
        Assert.Empty(Parser.ParseSyntax(source).Diagnostics);
        Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
        var (line, column) = beside ? (6, 28) : (7, 13);

        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(source, Loading(fetched, module));
        var refusal = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.InvalidGraceMarker, DiagnosticSeverity.Error, new SourceSpan(line, column, line, column + 2)),
            (refusal.Code, refusal.Severity, refusal.Span));
        Assert.Equal($"Grace cannot reorder 'Z' because {AnOpenedProperty}. Grace `~` only reorders the parameters an algorithm infers from its own free names; remove the marker.",
            refusal.Message);
        var family = FamilyG(parsed);
        Assert.Equal(PropertyExposure.Exported, family.Exposure);
        var region = Assert.IsType<DeferredModuleRegion>(Assert.IsType<Algorithm.Conditional>(family.Value).Branches[1].Body.DeferredRegion);
        Assert.Equal((0, source.Length), (region.Loader.SourceBudget.ModuleCount, region.Loader.SourceBudget.AggregateSource));
        Assert.False(region.TryGetMaterialized(out _));

        foreach (var force in new[] { false, true })
        {
            var run = await KatLangEngine.RunAsync(source, Loading(fetched, module, force));
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal((KatLangErrorCode.InvalidGraceMarker, refusal.Span, refusal.Message), (error.Code, error.Span, error.Message));
        }
        Assert.Empty(fetched);

        // Written in place, each module leaves the same refusal, and one that exports `Z` beside `L` makes the read ambiguous too.
        var twin = Parser.Parse(eager).Diagnostics;
        Assert.Equal(refusal, twin[0]);
        if (beside && module.Contains('Z', StringComparison.Ordinal))
        {
            var name = marked.IndexOf('Z') + column;
            Assert.Equal((DiagnosticCode.AmbiguousOpen, new SourceSpan(line, name, line, name + 1)), (twin[1].Code, twin[1].Span));
            Assert.Equal(2, twin.Count);
        }
        else Assert.Single(twin);
    }

    /// <summary>
    /// The same programs without the marker. `A` is a reference there and forwards the parameter of `Z`, which makes `G` such a member.
    /// </summary>
    [Theory]
    [InlineData(ModuleNearerThanTheProvider)]
    [InlineData(ModuleBesideTheProvider)]
    public async Task UnmarkedTwinOfARefusedMarker_ReadsItsRowAsAReference(string source)
    {
        var fetched = new List<string>();
        var twin = await Parser.ParseAsync(source.Replace('~', ' '), Loading(fetched));
        var error = Assert.Single(twin.Diagnostics);
        Assert.Equal((DiagnosticCode.LocalOnlyProperty, new SourceSpan(12, 1, 12, 7)), (error.Code, error.Span));
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, FamilyG(twin).Exposure);
        Assert.Empty(fetched);
    }

    private static Property FamilyG(ParseResult parsed)
        => Assert.Single(Assert.Single(parsed.Root.Properties, static property => property.Name == "F").Value.Properties, static property => property.Name == "G");

    /// <summary>The same valid chain as text of a loading clause: accepted before the selection, and at it.</summary>
    [Theory]
    [InlineData(0, 0)]
    [InlineData(1, 1)]
    public async Task ValidMarkerThatEndsACircularChain_KeepsItsLoadingClause(int selected, int fetches)
    {
        var fetched = new List<string>();
        var run = await KatLangEngine.RunAsync("G(0) = 1\nG(n) = {\n    open 'https://modules.example/m.kat'\n    H = {\n        R = C1\n        C1 = {\n"
            + "            b = 1\n            Cb\n        }\n        Cb = ~b\n        R.b\n    }\n    H\n}\nG(" + selected + ")", Loading(fetched));
        Assert.Equal("1", Assert.IsType<RunResult.Success>(run).ToDisplayString());
        Assert.Equal(fetches, fetched.Count);
    }

    // ── Positive controls: eligible Grace is unchanged (some saturate) ──────

    [Theory]
    [InlineData("Divide = y / ~x\nDivide(2, 10)", "5")]
    [InlineData("Divide = y~ / x\nDivide(2, 10)", "5")]
    [InlineData("Divide = y / ~~x\nDivide(2, 10)", "5")]
    [InlineData("K = a~.t\nK({a+1}, 7)", "8")]
    [InlineData("K = a.~t\nK({a+1}, 7)", "8")]
    [InlineData("K = a~.~t\nK({a+1}, 7)", "8")]
    [InlineData("Fib = b~, a + b\nFib(0, 1).repeat(10)[0]", "55")]
    [InlineData("K = {\n  a\n  ~b\n}\nK(10, 20)", "(20, 10)")]
    [InlineData("F(v, w) = w\nK = F(y, ~x)\nK(1, 2)", "1")]
    [InlineData("K = (y, ~x)\nK(1, 2)", "(2, 1)")]
    [InlineData("K = [y, ~x]\nK(1, 2)", "[2, 1]")]
    // With a lexical `V` the member is bound and only the free receiver `o` is
    // graced; without one the member occurrence itself is free and participates.
    [InlineData("V(x) = 99\nObj = { public V = 42 }\nRead = o~.V\nRead(Obj)", "42")]
    [InlineData("Obj = { public V = 42 }\nRead = o.~V\nRead({x}, Obj)", "42")]
    [InlineData("t(x) = x + 1\nK = a~.t\nK(7)", "8")]
    [InlineData("S = 1, 2, 3\nK = S.~t\nK({a[0] + 100})", "101")]
    [InlineData("Outer = {\n    t(a) = a + 1\n    K = a~.t\n    K(41)\n}\nOuter", "42")]
    public void EffectiveGrace_StaysValidAndUnchanged(string source, string expected)
    {
        Assert.False(Parser.Parse(source).HasErrors);
        Assert.Equal(expected, Display(source));
    }

    [Fact]
    public void EffectiveGrace_ReordersExactlyAsBefore()
    {
        Assert.Equal(["x", "y"], ParamsOf("K = y / ~x"));
        Assert.Equal(["t", "a"], ParamsOf("K = a~.t"));
        Assert.Equal(["t", "a"], ParamsOf("K = a.~t"));
        Assert.Equal(["x", "c", "b"], ParamsOf("K = c + b + ~~x"));
        Assert.Equal(["o"], ParamsOf("V(x) = 99\nObj = { public V = 42 }\nK = o~.V"));
        Assert.Equal(["V", "o"], ParamsOf("Obj = { public V = 42 }\nK = o.~V"));
        Assert.Equal(["t"], ParamsOf("S = 1, 2, 3\nK = S.~t"));
        Assert.Equal(["v"], ParamsOf("K = v~.string"));
    }

    [Fact]
    public void GraceAtTheProgramRoot_OrdersTheRootsPhantomSignature()
    {
        // The root infers its own (never-called) signature like any body, so a free
        // graced name at the root is effective — no diagnostic, reordered signature.
        var parsed = Parser.Parse("y / ~x");
        Assert.False(parsed.HasErrors);
        Assert.Equal(["x", "y"], parsed.Root.Params);
    }

    [Fact]
    public void GraceOnAClauseBinder_IsTheDetectorsOneReport()
    {
        // Q-16 G-O: a clause branch's own level is a closed owner, judged by the detector's
        // branch region (the parser's former lexical branch scan is gone): ONE report, at the
        // marker, naming the binder — the raw syntax tree carries no Grace verdict at all.
        Assert.False(Parser.ParseSyntax("F(0) = 0\nF(x) = ~x + 1\nF(2)").HasErrors);
        AssertIneffective(
            "F(0) = 0\nF(x) = ~x + 1\nF(2)",
            "x",
            "it is a binder of this clause's head",
            new SourceSpan(2, 8, 2, 10));
    }
}
