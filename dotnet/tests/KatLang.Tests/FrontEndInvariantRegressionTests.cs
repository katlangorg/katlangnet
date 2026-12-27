using KatLang.ParserFuzz;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// Four sources on which one front-end decision contradicted another, so an internal check threw an
/// <see cref="InvalidOperationException"/> out of every public entry point. Each keeps its own section here, with the
/// controls that isolate its cause:
/// <list type="number">
///   <item>Q7 published an order of inferred names while two marked-receiver verdicts were open. It compared only
///   "no such edge is lowered" with "every one is" and missed the mixed readings
///   (<c>StaticStructureQueries.OccurrenceOrder</c>). The programs whose settled reading is a mixed one, and the family of
///   chains, are in <see cref="DeclarationOutputSpreadingTests"/>, the published orders in
///   <see cref="StaticStructureBranchAgreementTests"/> and the demand orders in <see cref="StaticStructurePermutationTests"/>;</item>
///   <item>and 3. Q3's walks along a written path stopped at a Grace marker that its receiver reading looks through, so
///   a reference cycle through a marked head was never decided (<c>StaticStructureQueries.StepReceiver</c>). The facts
///   themselves are in <see cref="StaticStructureQueryTests"/>;</item>
///   <item value="4">the output-spreading prediction read the first declaration of a repeated name and the rewrite the
///   last (<c>ImplicitArgumentResolver.PotentialLiftSink</c>).</item>
/// </list>
/// The checks themselves stay: an answer that is no refinement, an undecided target, structure or order in an admitted
/// program and a lift the prediction excluded still fail loudly.
/// </summary>
public sealed class FrontEndInvariantRegressionTests
{
    /// <summary>One expected front-end error: its stable code and its exact location.</summary>
    private readonly record struct Refusal(DiagnosticCode Code, KatLangErrorCode PublicCode, SourceSpan? Span);

    private static Refusal Grace(int line, int column, int endColumn)
        => new(DiagnosticCode.InvalidGraceMarker, KatLangErrorCode.InvalidGraceMarker, new SourceSpan(line, column, line, endColumn));

    private static Refusal MarkerOnAlias(int line, int column)
        => new(DiagnosticCode.OutputSpreadMarkerOnAlias, KatLangErrorCode.OutputSpreadMarkerOnAlias, new SourceSpan(line, column, line, column + 1));

    private static Refusal NeedsCall(int line, int column, int endColumn)
        => new(DiagnosticCode.OutputSpreadReferenceNeedsCall, KatLangErrorCode.OutputSpreadReferenceNeedsCall, new SourceSpan(line, column, line, endColumn));

    private static Refusal Duplicate(int line, int column, int endColumn)
        => new(DiagnosticCode.DuplicateProperty, KatLangErrorCode.DuplicateProperty, new SourceSpan(line, column, line, endColumn));

    private static readonly Refusal LimitReached =
        new(DiagnosticCode.DiagnosticCountExceeded, KatLangErrorCode.DiagnosticCountExceeded, null);

    private static RunOptions? Limited(int? maxDiagnostics)
        => maxDiagnostics is { } limit ? new RunOptions { SourceProcessingLimits = new() { MaxDiagnosticCount = limit } } : null;

    private static IEnumerable<(DiagnosticCode, SourceSpan?)> Reported(IEnumerable<Diagnostic> diagnostics)
        => diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span));

    /// <summary>
    /// Every public entry refuses <paramref name="source"/> before evaluation with exactly <paramref name="expected"/>, in
    /// this order: both parser entries, and both engine entries as a parse failure.
    /// </summary>
    private static async Task AssertRefusedEverywhere(string source, int? maxDiagnostics, params Refusal[] expected)
    {
        var codes = expected.Select(static refusal => (refusal.Code, refusal.Span)).ToArray();
        var options = Limited(maxDiagnostics);
        foreach (var diagnostics in new[]
        {
            maxDiagnostics is null ? SourceProvenance.ExpectFrontEndError(source) : Parser.Parse(source, options).Diagnostics,
            (await Parser.ParseAsync(source, options)).Diagnostics,
        })
        {
            Assert.Equal(codes, Reported(diagnostics));
            Assert.All(diagnostics, static diagnostic => Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity));
        }

        var publicCodes = expected.Select(static refusal => (refusal.PublicCode, refusal.Span)).ToArray();
        foreach (var run in new[] { KatLangEngine.Run(source, options), await KatLangEngine.RunAsync(source, options) })
        {
            var failure = Assert.IsType<RunResult.ParseFailure>(run);
            Assert.Equal(publicCodes, failure.Errors.Select(static error => (error.Code, error.Span)));
        }
    }

    /// <summary>Both parser entries accept <paramref name="source"/> without a diagnostic. Returns the synchronous parse.</summary>
    private static async Task<ParseResult> AssertAdmitted(string source)
    {
        Assert.Empty((await SourceProvenance.ParseValidAsync(source)).Diagnostics);
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Empty(parsed.Diagnostics);
        return parsed.Parsed;
    }

    /// <summary>The source is admitted, and both engine entries then report one error of its evaluation.</summary>
    private static async Task AssertFailsOnlyWhenItRuns(string source, KatLangErrorCode code, SourceSpan span)
    {
        await AssertAdmitted(source);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal((code, (SourceSpan?)span), (error.Code, error.Span));
        }
    }

    /// <summary>The program text of a tree without its positions: every signature, binding, alias, exposure and requirement.</summary>
    private static string Tree(ParseResult parsed) => LeanAstEncoder.EncodeProgram(parsed.Root, LeanEncodingDomain.SyntaxOnly);

    /// <summary>What the editor shows at each written name: its classification and the declaration it resolves to.</summary>
    private static IEnumerable<(string, SourceSpan, IdentifierClassification, SourceSpan?)> Sites(ParseResult parsed)
        => SemanticModelBuilder.Build(parsed).IdentifierResolutions.Select(static site =>
            (site.Occurrence.Name, site.Occurrence.Span, site.Classification, site.ResolvedDeclaration?.Span));

    /// <summary>The signature the editor shows for the one declaration of <paramref name="name"/>.</summary>
    private static string Signature(ParseResult parsed, string name)
        => Assert.Single(SemanticModelBuilder.Build(parsed).FindProperties(name)).DisplaySignature;

    // ── 1. Q7 and two open marked-receiver verdicts ──

    private const string QueryRefinement = "open Lib\nLib = { public q = B.M\n1 }\nB* = q.M\nB.M.item(1, 2).Algorithm.M";

    /// <summary>
    /// The witness, a consistent rename of every name in it, and its two declarations exchanged (<c>open</c> stays first):
    /// the source, the root's inferred names, the marked declaration's name and the end of the row.
    /// </summary>
    public static TheoryData<string, string, string, int> QueryRefinementForms => new()
    {
        { QueryRefinement, "M,item", "B", 27 },
        {
            "open Pack\nPack = { public seed = Node.Tail\n1 }\nNode* = seed.Tail\nNode.Tail.pick(1, 2).Algorithm.Tail",
            "Tail,pick", "Node", 36
        },
        { "open Lib\nB* = q.M\nLib = { public q = B.M\n1 }\nB.M.item(1, 2).Algorithm.M", "M,item", "B", 27 },
    };

    [Theory]
    [MemberData(nameof(QueryRefinementForms))]
    public async Task QueryRefinementForm_IsAdmitted_AsTheProgramWithoutTheMarker(
        string marked, string inferred, string declaration, int rowEnd)
    {
        // `B.M` calls the inferred `M` and `….item(1, 2)` the inferred `item`, so no edge of the row has a receiver that
        // is a call to a marked declaration, and the marker changes nothing. A blank in its column keeps every span.
        var unmarked = marked.Replace("* =", "  =", StringComparison.Ordinal);
        Assert.NotEqual(marked, unmarked);

        var with = await AssertAdmitted(marked);
        var without = await AssertAdmitted(unmarked);
        // The root's own row uses `M`, so `M` is the root's parameter (PAR-03): `B = q.M` reads it and infers nothing.
        Assert.Equal(inferred.Split(','), with.Root.Params);
        Assert.Equal(declaration + "*", Signature(with, declaration));
        Assert.Equal(declaration, Signature(without, declaration));
        Assert.Equal(Tree(without), Tree(with));
        Assert.Equal(
            FrontEndFingerprint.ComputeParseResult(without.Root, without.Diagnostics),
            FrontEndFingerprint.ComputeParseResult(with.Root, with.Diagnostics));
        Assert.Equal(Sites(without), Sites(with));

        // The root is never called, so nothing supplies its inferred names: an ordinary evaluation error on both forms.
        foreach (var source in new[] { marked, unmarked })
            await AssertFailsOnlyWhenItRuns(source, KatLangErrorCode.UnresolvedImplicitParams, new SourceSpan(5, 1, 5, rowEnd));
    }

    [Fact]
    public async Task QueryRefinementDeclarations_StillSpreadAnEligibleCall()
    {
        // The witness's two declarations, `B` called with a callable that ignores its argument: `M` is `B`'s own parameter
        // now, for no row of the root uses it. The marker is the written `*`.
        static string Program(string head, string row) => $"open Lib\nLib = {{ public q = B.M\n1 }}\n{head} = q.M\nK(v) = 7, 8\n{row}";
        var marked = Program("B*", "[B(K)]");
        var written = Program("B", "[B(K)*]");
        var unmarked = Program("B", "[B(K)]");

        Assert.Equal("B(M)*", Signature(await AssertAdmitted(marked), "B"));
        Assert.Equal(Tree(await AssertAdmitted(written)), Tree(await AssertAdmitted(marked)));
        foreach (var (source, expected) in new[] { (marked, "[7, 8]"), (written, "[7, 8]"), (unmarked, "[(7, 8)]") })
        {
            await AssertAdmitted(source);
            Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());
            Assert.Equal(expected, Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source)).ToDisplayString());
        }
    }

    // ── 2. An ineffective Grace marker at the head of a path in a reference cycle ──

    private const string GraceInACycle = "B = ~A.Algorithm\nA = B\nA";

    [Theory]
    [InlineData(GraceInACycle, 1, 5, 7)]
    // The other declaration order, a longer cycle and a cycle of one.
    [InlineData("A = B\nB = ~A.Algorithm\nA", 2, 5, 7)]
    [InlineData("B = ~A.Algorithm\nA = C\nC = B\nA", 1, 5, 7)]
    [InlineData("A = ~A.Algorithm\nA", 1, 5, 7)]
    // Every spelling of the marker.
    [InlineData("B = (~A).Algorithm\nA = B\nA", 1, 6, 8)]
    [InlineData("B = A~.Algorithm\nA = B\nA", 1, 5, 7)]
    [InlineData("B = ~~A.Algorithm\nA = B\nA", 1, 5, 8)]
    [InlineData("B = ~A~.Algorithm\nA = B\nA", 1, 5, 8)]
    // An ordinary member instead of the link, in a program without a row.
    [InlineData("A = ~A.B\nB = A", 1, 5, 7)]
    // Controls that were always refused: no member step after the marked name, and a marked head outside any cycle.
    [InlineData("B = ~A\nA = B\nA", 1, 5, 7)]
    [InlineData("B = ~A.Algorithm\nA = 1\nB", 1, 5, 7)]
    [InlineData("B = ~A.Algorithm\nA(x) = x + 1\nB", 1, 5, 7)]
    public async Task IneffectiveGraceOnAPathHead_IsRefusedAtTheMarkedOccurrence(string source, int line, int column, int endColumn)
    {
        await AssertRefusedEverywhere(source, null, Grace(line, column, endColumn));
        // One error fits a limit of one: nothing is omitted.
        await AssertRefusedEverywhere(source, 1, Grace(line, column, endColumn));
    }

    [Fact]
    public Task CycleWithoutTheMarker_IsAdmitted_AndFailsOnlyWhenItRuns()
        => AssertFailsOnlyWhenItRuns("B = A.Algorithm\nA = B\nA", KatLangErrorCode.DemandCycle, new SourceSpan(1, 5, 1, 16));

    /// <summary>The refused marker beside the parser's report of a repeated name: the undecided structure of a reference.</summary>
    [Theory]
    [InlineData("A = ~A.B\nA = 1\nB = A", 2, 1, 1, 5)]
    [InlineData("P() = 1\nA = P\nP = ~A.Algorithm", 3, 1, 3, 5)]
    public Task IneffectiveGraceBesideARepeatedName_ReportsBothInPassOrder(
        string source, int repeatedLine, int repeatedColumn, int markedLine, int markedColumn)
        => AssertRefusedEverywhere(source, null,
            Duplicate(repeatedLine, repeatedColumn, repeatedColumn + 1), Grace(markedLine, markedColumn, markedColumn + 2));

    /// <summary>
    /// A refused marker never changes what the marked name binds to: the recovery tree, what the editor shows and every
    /// other diagnostic are those of the source with a blank in the marker's place.
    /// </summary>
    [Theory]
    [InlineData(GraceInACycle)]
    [InlineData("A = ~A.B\nB = A")]
    [InlineData("A = ~A.B\nA = 1\nB = A")]
    [InlineData(GraceAndSpreadMarker)]
    // The path's head is a declared reference to a parameter, so `Inc` is selected at run time and `A` infers nothing.
    [InlineData("H(y) = {\nR = y\nA = ~R.Inc\nA\n}\nH(1)")]
    public void RefusedMarkerOnAPathHead_LeavesTheRecoveryTreeOfTheUnmarkedSource(string marked)
    {
        var with = SourceProvenance.ParseAllowingDiagnostics(marked).Parsed;
        var without = SourceProvenance.ParseAllowingDiagnostics(marked.Replace('~', ' ')).Parsed;

        Assert.Single(with.Diagnostics, static diagnostic => diagnostic.Code == DiagnosticCode.InvalidGraceMarker);
        Assert.Equal(Reported(without.Diagnostics),
            Reported(with.Diagnostics.Where(static diagnostic => diagnostic.Code != DiagnosticCode.InvalidGraceMarker)));
        Assert.Equal(Tree(without), Tree(with));
        Assert.Equal(Sites(without), Sites(with));
        Assert.Equal(Properties(without), Properties(with));

        static IEnumerable<(string, string, SourceSpan?)> Properties(ParseResult parsed)
            => SemanticModelBuilder.Build(parsed).PropertyInfos.Select(static property =>
                (property.Name, property.DisplaySignature, property.Declaration?.Span));
    }

    [Fact]
    public void EditorResolvesTheMarkedNameToTheCyclesDeclaration()
    {
        // `A` of `~A.Algorithm` is the declaration on line 2, whose own `B` is the one on line 1.
        var model = SemanticModelBuilder.Build(SourceProvenance.ParseAllowingDiagnostics(GraceInACycle).Parsed);
        foreach (var (position, declaration) in new[]
        {
            (new SourcePosition(1, 6), new SourceSpan(2, 1, 2, 2)),
            (new SourcePosition(2, 5), new SourceSpan(1, 1, 1, 2)),
            (new SourcePosition(3, 1), new SourceSpan(2, 1, 2, 2)),
        })
        {
            var site = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(position));
            Assert.Equal((IdentifierClassification.PropertyReference, (SourceSpan?)declaration), (site.Classification, site.ResolvedDeclaration?.Span));
        }
    }

    /// <summary>An effective marker at the head of a path still orders the names its body infers, beside such a cycle too.</summary>
    [Theory]
    [InlineData("")]
    [InlineData("B = A.Algorithm\nA = B\n")]
    public async Task EffectiveGraceOnAPathHead_StillReorders(string declarations)
    {
        var source = declarations + "K = a~.t\nK({v + 1}, 7)";
        Assert.Equal("K(t, a)", Signature(await AssertAdmitted(source), "K"));
        Assert.Equal("8", Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());
        Assert.Equal("8", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source)).ToDisplayString());
    }

    // ── 3. The same marker beside an output-spreading marker ──

    private const string GraceAndSpreadMarker = "A* = ~A.Algorithm\nz, A.M.item(1).A(z)";

    [Theory]
    [InlineData(GraceAndSpreadMarker)]
    // Smaller rows: one extension edge, and none.
    [InlineData("A* = ~A.Algorithm\nz, item(1).A(z)")]
    [InlineData("A* = ~A.Algorithm\nA")]
    public async Task GraceAndSpreadMarker_AreBothRefused_InPassOrder(string source)
    {
        // Detection judges the Grace marker, implicit-argument resolution the declaration marker.
        await AssertRefusedEverywhere(source, null, Grace(1, 6, 8), MarkerOnAlias(1, 2));
        await AssertRefusedEverywhere(source, 2, Grace(1, 6, 8), MarkerOnAlias(1, 2));
        await AssertRefusedEverywhere(source, 1, Grace(1, 6, 8), LimitReached);
    }

    [Fact]
    public async Task GraceAndSpreadMarker_EachRefusalStandsAlone()
    {
        await AssertRefusedEverywhere("A = ~A.Algorithm\nz, A.M.item(1).A(z)", null, Grace(1, 5, 7));
        await AssertRefusedEverywhere("A* = A.Algorithm\nz, A.M.item(1).A(z)", null, MarkerOnAlias(1, 2));

        // Without either marker the program is admitted, its names in reading order, and `z` has no value when it runs.
        const string neither = "A = A.Algorithm\nz, A.M.item(1).A(z)";
        Assert.Equal(["z", "M", "item"], (await AssertAdmitted(neither)).Root.Params);
        await AssertFailsOnlyWhenItRuns(neither, KatLangErrorCode.UnresolvedImplicitParams, new SourceSpan(2, 1, 2, 2));
    }

    /// <summary>
    /// A self-dependent inference is still refused as one, in a program that also declares a marker: no other report, and
    /// no check that takes the undecided facts it leaves for a defect.
    /// </summary>
    [Theory]
    [InlineData("A.3.1")]
    [InlineData("A.3.2")]
    [InlineData("A.3.3a")]
    [InlineData("A.3.3b")]
    public async Task SelfDependentInference_IsStillRefused_BesideAMarkedDeclaration(string witness)
    {
        var source = "Twice(v)* = v, v\n" + StaticStructureWitnessSources.Cases[witness];
        foreach (var parsed in new[] { Parser.Parse(source), await Parser.ParseAsync(source) })
        {
            Assert.NotEmpty(parsed.Diagnostics);
            Assert.All(parsed.Diagnostics, static diagnostic => Assert.Equal(DiagnosticCode.SelfDependentInferredParameters, diagnostic.Code));
        }
    }

    // ── 4. A repeated declaration under a marked reader ──

    private const string RepeatedDeclaration = "P* = G*\nG = 0\nG(b) = sum(P)";

    [Theory]
    [InlineData(RepeatedDeclaration)]
    // The other order (the parser keeps a clause after the ordinary declarations either way), and the lift in a row.
    [InlineData("P* = G*\nG(b) = sum(P)\nG = 0")]
    [InlineData("P* = G*\nG = 0\nG(b) = b\nsum(P)")]
    // Two ordinary declarations, in both orders: one makes `P` a read, the other a lifted call.
    [InlineData("P* = G*\nG = 0\nG = x + 1\nR = sum(P)")]
    [InlineData("P* = G*\nG = x + 1\nG = 0\nR = sum(P)")]
    // The repeated name as a callee: a constant calls nothing, `sum` lifts its argument `H`.
    [InlineData("P* = G(H)\nG = 1\nG = sum\nH(c) = c\nR = sum(P)")]
    [InlineData("P* = H.G\nG = 1\nG = sum\nH(c) = c\nR = sum(P)")]
    // The name repeated in the marked body itself.
    [InlineData("P* = {\nG = 0\nG(b) = b\nG + 0\n}\nR = sum(P)")]
    // Without the declaration's marker nothing is predicted.
    [InlineData("P = G*\nG = 0\nG(b) = sum(P)")]
    public async Task RepeatedDeclaration_IsRefusedAtTheRepeatedName(string source)
    {
        await AssertRefusedEverywhere(source, null, Duplicate(3, 1, 2));
        await AssertRefusedEverywhere(source, 1, Duplicate(3, 1, 2));
    }

    /// <summary>
    /// A name declared three times: the static queries read the first declaration, the resolver's names keep the last, and
    /// nothing reads the middle one. Each further declaration is reported.
    /// </summary>
    [Theory]
    [InlineData("0", "1", "x + 1")]
    [InlineData("0", "x + 1", "1")]
    [InlineData("x + 1", "0", "1")]
    public Task RepeatedDeclaration_IsRefusedAtEveryFurtherDeclaration(string first, string second, string third)
        => AssertRefusedEverywhere($"P* = G*\nG = {first}\nG = {second}\nG = {third}\nR = sum(P)", null, Duplicate(3, 1, 2), Duplicate(4, 1, 2));

    /// <summary>Each declaration alone is admitted, and shows the reading it gives <c>P</c>: a value, or a call lifted for its parameter.</summary>
    [Theory]
    [InlineData("P* = G*\nG = 0", "P*")]
    [InlineData("P* = G*\nG(b) = sum(P)", "P(b)*")]
    public async Task EachDeclarationAlone_IsAdmitted(string source, string signature)
    {
        Assert.Equal(signature, Signature(await AssertAdmitted(source), "P"));
        Assert.IsType<RunResult.NoProgramOutput>(KatLangEngine.Run(source));
        Assert.IsType<RunResult.NoProgramOutput>(await KatLangEngine.RunAsync(source));
    }

    [Fact]
    public async Task WithoutTheWrittenSpread_TheMarkedDeclarationIsAnAlias()
    {
        // The `*` of `G*` is the row's spread, the `*` of `P*` the declaration's marker: `P = G` is a reference to `G`,
        // which cannot carry a marker, whatever the parser reported before.
        const string source = "P* = G\nG = 0\nG(b) = sum(P)";
        await AssertRefusedEverywhere(source, null, Duplicate(3, 1, 2), MarkerOnAlias(1, 2));
        await AssertRefusedEverywhere(source, 1, Duplicate(3, 1, 2), LimitReached);
        await AssertRefusedEverywhere("P* = G\nG = 0", null, MarkerOnAlias(1, 2));
    }

    [Fact]
    public async Task ReportOfAReferenceToTheMarkedReader_DoesNotDependOnTheOrderOfTheRepeat()
    {
        // `Init` has a value role only while the position of `P` is known. With `G = x + 1` alone `P` is a selection
        // result, so the reference is reported; with `G = 0` alone it is a read. The resolver's names keep the last
        // declaration and the static queries the first, so a program with both is reported in either order.
        static string Program(params string[] declarations)
            => string.Join('\n', ["P* = G*", .. declarations, "Add(a, b) = a + b", "Init(y) = y + 1", "R = reduce(P, Add, Init)"]);

        await AssertAdmitted(Program("G = 0"));
        await AssertRefusedEverywhere(Program("G = x + 1"), null, NeedsCall(5, 12, 13));
        foreach (var repeated in new[] { Program("G = 0", "G = x + 1"), Program("G = x + 1", "G = 0") })
        {
            await AssertRefusedEverywhere(repeated, null, Duplicate(3, 1, 2), NeedsCall(6, 12, 13));
            await AssertRefusedEverywhere(repeated, 1, Duplicate(3, 1, 2), LimitReached);
        }
    }

    [Theory]
    [InlineData("G([1], H)")]
    [InlineData("[1].G(H)")]
    [InlineData("G([1]*, H)")]
    public async Task RepeatedCallee_OnlyAValueRoleCanMakeTheMarkedReaderLift(string call)
    {
        // Both map and filter keep H callable, even after a written spread. Neither can make P lift.
        // sum gives H a value role, so P's lift can affect the role of Init in reduce.
        string Program(params string[] declarations) => string.Join('\n', [
            $"P* = {call}", .. declarations, "H(x) = x", "Add(a, b) = a + b", "Init(y) = y + 1", "R = reduce(P, Add, Init)"]);

        await AssertAdmitted(Program("G = map"));
        await AssertAdmitted(Program("G = filter"));
        await AssertRefusedEverywhere(Program("G = sum"), null, NeedsCall(6, 12, 13));
        foreach (var source in new[] { Program("G = map", "G = filter"), Program("G = filter", "G = map") })
        {
            await AssertRefusedEverywhere(source, null, Duplicate(3, 1, 2));
            await AssertRefusedEverywhere(source, 1, Duplicate(3, 1, 2));
        }
        foreach (var source in new[] { Program("G = map", "G = sum"), Program("G = sum", "G = map") })
            await AssertRefusedEverywhere(source, null, Duplicate(3, 1, 2), NeedsCall(7, 12, 13));
    }

    [Fact]
    public void EditorModelsTheRepeatedDeclaration()
    {
        // The editor lists both declarations and resolves the reference to the first, as Q1 does.
        var model = SemanticModelBuilder.Build(SourceProvenance.ParseAllowingDiagnostics(RepeatedDeclaration).Parsed);
        Assert.Equal([new SourceSpan(2, 1, 2, 2), new SourceSpan(3, 1, 3, 2)],
            model.FindProperties("G").Select(static property => property.Declaration!.Span));
        var site = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(1, 6)));
        Assert.Equal((IdentifierClassification.PropertyReference, (SourceSpan?)new SourceSpan(2, 1, 2, 2)), (site.Classification, site.ResolvedDeclaration?.Span));
    }
}
