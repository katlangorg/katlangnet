using KatLang.Semantics;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Static-open ownership (SYN-03 / F2). <c>open</c> is resolved statically — there is no
/// dynamic <c>open</c> — but lexical ownership still applies to the target's HEAD name: when
/// the nearest established binding of <c>Lib</c> in <c>open Lib</c> / <c>open Lib.Sub</c> is a
/// parameter, that parameter owns the name, a parameter cannot be opened, and the front end
/// reports <see cref="DiagnosticCode.OpenTargetIsParameter"/> instead of searching farther
/// outward for a same-named property. The head elaborates to <see cref="Expr.Param"/> — not an
/// open form in either engine — so no evaluation of the elaborated tree can bypass the
/// parameter either.
///
/// <para>The regression law behind the fix: adding or removing a farther declaration of the
/// same name must not alter the ownership of a nearer parameter
/// (<see cref="FartherDeclaration_DoesNotChangeTheVerdictTheDiagnosticOrTheElaboration"/>).
/// Before the fix, <c>F(Lib) = { open Lib  X, Lib.X }</c> called with <c>Other</c> produced
/// <c>(7, 8)</c>: the open opened the farther root <c>Lib</c> while <c>Lib.X</c> read the
/// parameter.</para>
/// </summary>
public class StaticOpenOwnershipTests
{
    private const string LibSeven = "Lib = {\n    public X = 7\n}\n";
    private const string OtherEight = "Other = {\n    public X = 8\n}\n";

    // ── the rejection matrix ──────────────────────────────────────────────────

    /// <summary>
    /// Columns: label, source, head name, head line/column (the reported span), the owning
    /// parameter's declaration line/column (0 for an inferred parameter, which has no
    /// declaration site), and the editor classification of the head.
    /// </summary>
    public static TheoryData<string, string, string, int, int, int, int, IdentifierClassification> ParameterOwnedOpenHeads => new()
    {
        // A. a direct explicit parameter beside a farther root declaration of the same name
        { "explicit", LibSeven + OtherEight + "F(Lib) = {\n    open Lib\n    X, Lib.X\n}\nF(Other)", "Lib", 8, 10, 7, 3, IdentifierClassification.ExplicitParameterReference },
        // B. the same program without any farther declaration
        { "explicit-without-farther-declaration", OtherEight + "F(Lib) = {\n    open Lib\n    X\n}\nF(Other)", "Lib", 5, 10, 4, 3, IdentifierClassification.ExplicitParameterReference },
        // E. an enclosing owner's parameter, referenced from a nested body
        { "enclosing", LibSeven + "Outer(Lib) = {\n    Inner = {\n        open Lib\n        X\n    }\n    Inner\n}\nOuter(3)", "Lib", 6, 14, 4, 7, IdentifierClassification.ExplicitParameterReference },
        // with several enclosing parameters of one name, the NEAREST owns the head
        { "nearest-enclosing", LibSeven + "Outer(Lib) = {\n    Mid(Lib) = {\n        open Lib\n        X\n    }\n    Mid(2)\n}\nOuter(3)", "Lib", 6, 14, 5, 9, IdentifierClassification.ExplicitParameterReference },
        // F. a qualified target whose first segment is parameter-owned
        { "qualified", "Root = {\n    public Sub = {\n        public X = 7\n    }\n}\nF(Root) = {\n    open Root.Sub\n    X\n}\nF(Root)", "Root", 7, 10, 6, 3, IdentifierClassification.ExplicitParameterReference },
        // H. parameter varieties: collecting, grouped, clause binder, inferred, lifted
        { "collecting", LibSeven + "F(*Lib) = {\n    open Lib\n    X\n}\nF(1, 2)", "Lib", 5, 10, 4, 4, IdentifierClassification.ExplicitParameterReference },
        { "grouped", LibSeven + "F((Lib, w)) = {\n    open Lib\n    X\n}\nF((1, 2))", "Lib", 5, 10, 4, 4, IdentifierClassification.ExplicitParameterReference },
        { "branch-binder", LibSeven + "F(0) = 0\nF(Lib) = {\n    open Lib\n    X\n}\nF(5)", "Lib", 6, 10, 5, 3, IdentifierClassification.ConditionalBinderReference },
        { "inferred", "F = {\n    open Lib\n    Lib.X\n}\nF(3)", "Lib", 2, 10, 0, 0, IdentifierClassification.ImplicitParameterReference },
        // (A parameter automatic forwarding adds — `G = Lib.X` / `F = { open Lib  G }` — owns no
        // head: see ForwardedParameter_NeverOwnsAnOpenHead.)
        // G. farther same-named declarations of other kinds: an OPENED member, an ENCLOSING property
        { "opened-farther-declaration", "Libs = {\n    public Lib = {\n        public X = 7\n    }\n}\nF(Lib) = {\n    open Libs, Lib\n    X\n}\nF(3)", "Lib", 7, 16, 6, 3, IdentifierClassification.ExplicitParameterReference },
        { "enclosing-farther-property", "Outer = {\n    Lib = {\n        public X = 7\n    }\n    F(Lib) = {\n        open Lib\n        X\n    }\n    F(3)\n}\nOuter", "Lib", 6, 14, 5, 7, IdentifierClassification.ExplicitParameterReference },
    };

    [Theory]
    [MemberData(nameof(ParameterOwnedOpenHeads))]
    public async Task ParameterOwnedOpenHead_IsRejectedStaticallyAtTheHead_AndNeverBypassed(
        string label,
        string source,
        string head,
        int line,
        int column,
        int declarationLine,
        int declarationColumn,
        IdentifierClassification classification)
    {
        _ = label;
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostics = parsed.Diagnostics;

        // K. exactly one dedicated diagnostic, reported FIRST, at the head's own span, stating both facts.
        var rejection = Assert.Single(diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
        Assert.Same(rejection, diagnostics[0]);
        Assert.Equal(DiagnosticSeverity.Error, rejection.Severity);
        Assert.Equal(new SourceSpan(line, column, line, column + head.Length), rejection.Span);
        Assert.Contains($"'{head}' refers to a parameter", rejection.Message);
        Assert.Contains("a parameter cannot be used as an open target", rejection.Message);
        Assert.DoesNotContain("lookup", rejection.Message, StringComparison.OrdinalIgnoreCase);

        // No misleading secondary verdict: nothing collides, nothing resolves to the farther
        // declaration, and the only other reports possible are the closed-list consequences of a
        // target that provides nothing (the same recovery rule as a rejected capture target): an
        // undeclared name in a closed body, or — when the unprovided name makes a nested body
        // infer it — a closed body's lone bare row that cannot forward it (FWD-02).
        Assert.All(diagnostics, d => Assert.Contains(
            d.Code, new[] { DiagnosticCode.OpenTargetIsParameter, DiagnosticCode.UndeclaredIdentifier, DiagnosticCode.UnforwardableParameter }));

        // The elaborated head IS the parameter binding — Expr.Param at the reported span — and
        // it is the only rewritten head in the whole program.
        var heads = OpenLists(parsed.Root).SelectMany(entry => entry.Opens).Select(OpenHead).ToList();
        var parameterHead = Assert.IsType<Expr.Param>(Assert.Single(heads, h => h is Expr.Param));
        Assert.Equal(head, parameterHead.Name);
        Assert.Equal(rejection.Span, parameterHead.Span);

        // K. the front-end gate stops evaluation in both engines, and no evaluation-phase code
        // (unknown name/property, bad open form, arity, unresolved implicit parameters) leaks.
        foreach (var result in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var failure = Assert.IsType<RunResult.ParseFailure>(result);
            Assert.Equal(KatLangErrorCode.OpenTargetIsParameter, failure.Errors[0].Code);
            Assert.All(failure.Errors, e => Assert.Contains(
                e.Code, new[] { KatLangErrorCode.OpenTargetIsParameter, KatLangErrorCode.UndeclaredIdentifier, KatLangErrorCode.UnforwardableParameter }));
        }

        // J. the editor agrees: the open head resolves to the PARAMETER — never to a farther
        // property — classified as the parameter reference it is, and it provides no property.
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var resolution = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(line, column)));
        Assert.Equal(head, resolution.Occurrence.Name);
        Assert.Equal(OccurrenceKind.OpenTargetReference, resolution.Occurrence.Kind);
        Assert.Equal(classification, resolution.Classification);
        Assert.Null(resolution.ResolvedProperty);
        if (declarationLine == 0)
        {
            Assert.Null(resolution.ResolvedDeclaration);
        }
        else
        {
            var declaration = Assert.IsType<DeclarationOccurrence>(resolution.ResolvedDeclaration);
            Assert.Equal((declarationLine, declarationColumn), (declaration.Span.Start.Line, declaration.Span.Start.Column));
            Assert.NotEqual(OccurrenceKind.PropertyDefinition, declaration.Kind);
        }

        // Completion at the site already listed the head as that parameter; resolution now agrees.
        var visible = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(line, column)), symbol => symbol.Name == head);
        Assert.Equal(classification, visible.Classification);
        Assert.Null(visible.Property);
        Assert.Equal(resolution.ResolvedDeclaration?.Span, visible.Declaration?.Span);
    }

    // ── the law: farther declarations are irrelevant ─────────────────────────

    /// <summary>Columns: a program whose open head a parameter owns, and a farther declaration of that name to prepend.</summary>
    public static TheoryData<string, string> FartherDeclarations => new()
    {
        { OtherEight + "F(Lib) = {\n    open Lib\n    X\n}\nF(Other)", LibSeven },
        { "Outer(Lib) = {\n    Inner = {\n        open Lib\n        X\n    }\n    Inner\n}\nOuter(3)", LibSeven },
        { "F(Root) = {\n    open Root.Sub\n    X\n}\nF(3)", "Root = {\n    public Sub = {\n        public X = 7\n    }\n}\n" },
        { "F(0) = 0\nF(Lib) = {\n    open Lib\n    X\n}\nF(5)", LibSeven },
        { "F(*Lib) = {\n    open Lib\n    X\n}\nF(1, 2)", LibSeven },
        { "F((Lib, w)) = {\n    open Lib\n    X\n}\nF((1, 2))", LibSeven },
        // the farther declaration may itself be an OPENED member of the same name (an
        // enclosing open providing `Lib`; every open target resolves in both variants)
        { "F(Lib) = {\n    open Lib\n    X\n}\nF(3)", "open Libs\nLibs = {\n    public Lib = {\n        public X = 7\n    }\n}\n" },
    };

    [Theory]
    [MemberData(nameof(FartherDeclarations))]
    public void FartherDeclaration_DoesNotChangeTheVerdictTheDiagnosticOrTheElaboration(string program, string fartherDeclaration)
    {
        var without = SourceProvenance.ParseAllowingDiagnostics(program);
        var with = SourceProvenance.ParseAllowingDiagnostics(fartherDeclaration + program);
        var shift = fartherDeclaration.Count(c => c == '\n');

        // Same diagnostics: codes, messages, and spans modulo the prepended lines; the
        // rejection first in both.
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, without.Diagnostics[0].Code);
        Assert.Equal(
            without.Diagnostics.Select(d => (d.Code, d.Message, d.Span)),
            with.Diagnostics.Select(d => (d.Code, d.Message, Shift(d.Span, -shift)!)));

        // Same elaborated open heads of the PROGRAM (a prepended declaration may carry an open
        // of its own): the parameter head is a Param at the same (shifted) span.
        var headsWithout = OpenLists(without.Root).SelectMany(e => e.Opens).Select(OpenHead).ToList();
        var headsWith = OpenLists(with.Root).SelectMany(e => e.Opens).Select(OpenHead)
            .Where(h => h.Span is not { } span || span.Start.Line > shift)
            .ToList();
        Assert.Contains(headsWithout, h => h is Expr.Param);
        Assert.Equal(
            headsWithout.Select(h => (h.GetType(), HeadName(h), h.Span)),
            headsWith.Select(h => (h.GetType(), HeadName(h), Shift(h.Span, -shift))));

        // Same editor verdict at the head: the parameter, never the prepended declaration.
        var (line, column) = (Assert.NotNull(without.Diagnostics[0].Span).Start.Line, Assert.NotNull(without.Diagnostics[0].Span).Start.Column);
        var resolutionWithout = Assert.IsType<IdentifierResolution>(
            SemanticModelBuilder.Build(without.Parsed).FindResolutionAt(new SourcePosition(line, column)));
        var resolutionWith = Assert.IsType<IdentifierResolution>(
            SemanticModelBuilder.Build(with.Parsed).FindResolutionAt(new SourcePosition(line + shift, column)));
        Assert.Equal(OccurrenceKind.OpenTargetReference, resolutionWith.Occurrence.Kind);
        Assert.Equal(resolutionWithout.Classification, resolutionWith.Classification);
        Assert.Equal(resolutionWithout.ResolvedDeclaration?.Span, Shift(resolutionWith.ResolvedDeclaration?.Span, -shift));
        Assert.Null(resolutionWith.ResolvedProperty);
    }

    // ── controls: static opens are unchanged ─────────────────────────────────

    public static TheoryData<string, string> StaticOpensStillWork => new()
    {
        // C. ordinary parameter use keeps its meaning
        { OtherEight + "F(Lib) = Lib.X\nF(Other)", "8" },
        // D. a static open of a declared algorithm, from a body that binds no such name
        { LibSeven + "F = {\n    open Lib\n    X\n}\nF", "7" },
        // a static qualified target
        { "Root = {\n    public Sub = {\n        public X = 7\n    }\n}\nF = {\n    open Root.Sub\n    X\n}\nF", "7" },
        // a parameterized body may still open a declared algorithm whose name it does not bind
        { LibSeven + "F(y) = {\n    open Lib\n    X + y\n}\nF(1)", "8" },
        // an owned parameter beating an OPENED member is the other, unchanged rule
        { "Lib = {\n    public v = 99\n}\nOuter(v) = {\n    open Lib\n    v + 1\n}\nOuter(7)", "8" },
        // the head may be declared later in the same body
        { "F = {\n    open Lib\n    Lib = {\n        public X = 9\n    }\n    X\n}\nF", "9" },
        // an ancestor property head, opened from a parameterized nested body
        { "Outer = {\n    Lib = {\n        public X = 7\n    }\n    F(q) = {\n        open Lib\n        X + q\n    }\n    F(1)\n}\nOuter", "8" },
        // inline-block and builtin-namespace targets inside parameterized bodies
        { "Outer(v) = {\n    open { public v = 99 }\n    v + 1\n}\nOuter(7)", "8" },
        { "F(x) = {\n    open Math\n    Abs(x)\n}\nF(-3)", "3" },
        // a clause body may open a declared algorithm it does not bind
        { LibSeven + "F(0) = 0\nF(n) = {\n    open Lib\n    X + n\n}\nF(1)", "8" },
    };

    [Theory]
    [MemberData(nameof(StaticOpensStillWork))]
    public void StaticOpen_OfADeclaredAlgorithm_IsUnchanged(string source, string expected)
    {
        var parsed = SourceProvenance.ParseValid(source);
        Assert.DoesNotContain(OpenLists(parsed.Root).SelectMany(e => e.Opens).Select(OpenHead), h => h is Expr.Param);
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());
    }

    // ── I. root phantom contrast (F1) ─────────────────────────────────────────

    /// <summary>
    /// The program root is never called, so a name the root could not resolve — or a name
    /// forwarding lifted into it — is a phantom input, not a callable parameter. It must keep
    /// its <c>UnresolvedImplicitParams</c> evaluation report and never become a "parameter that
    /// cannot be opened": a nested <c>open</c> of the same name reaches that body's own
    /// declaration, whatever the root could not resolve.
    /// </summary>
    public static TheoryData<string, string> RootPhantomOpens => new()
    {
        { "Q.X\nM = {\n    open Q\n    Q = {\n        public Z = 1\n    }\n    Z\n}\nM", "Q" },
        // the F1 shape itself — a nested property of the phantom's name — plus a nested open
        { "Lib = {\n    public Q = 1\n}\nQ + 1\nM = {\n    open Q\n    Q = {\n        public Z = 1\n    }\n    Z\n}\nM", "Q" },
        // a name forwarding lifted into the root
        { "Need(v) = v\nM = {\n    open v\n    v = {\n        public Z = 1\n    }\n    Z\n}\nNeed + M", "v" },
    };

    [Theory]
    [MemberData(nameof(RootPhantomOpens))]
    public void RootPhantomParameter_IsNotACallableOwnerOfAnOpenHead(string source, string name)
    {
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Contains(name, parsed.Root.Params);
        Assert.DoesNotContain(OpenLists(parsed.Root).SelectMany(e => e.Opens).Select(OpenHead), h => h is Expr.Param);

        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.UnresolvedImplicitParams, error.Code);
        Assert.Contains($"'{name}'", error.Message);
    }

    /// <summary>
    /// ... and when the phantom's name is ALL an <c>open</c> could name, the target resolves to
    /// nothing: the static open-validity rule reports it as the unresolvable target it is
    /// (<see cref="DiagnosticCode.UnresolvedOpenTarget"/>) — still never a parameter-owned head.
    /// </summary>
    [Theory]
    [InlineData("Q.X\nM = {\n    open Q\n    1\n}\nM", "Q")]
    [InlineData("open Q\nQ.X", "Q")]
    [InlineData("Need(v) = v\nM = {\n    open v\n    1\n}\nNeed + M", "v")]
    public void RootPhantomParameter_OpenOfNothingElse_IsAnUnresolvedTargetNeverAParameter(string source, string name)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UnresolvedOpenTarget, diagnostic.Code);
        Assert.StartsWith($"'{name}' cannot be opened because no property named '{name}' is visible here", diagnostic.Message, StringComparison.Ordinal);
        Assert.Contains(name, parsed.Root.Params);
        Assert.DoesNotContain(OpenLists(parsed.Root).SelectMany(e => e.Opens).Select(OpenHead), h => h is Expr.Param);
        Assert.Equal(KatLangErrorCode.UnresolvedOpenTarget,
            Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors).Code);
    }

    // ── A reference to a root input is an open target of its own (OD-C) ───────

    /// <summary>
    /// The rule above is about the head a program WRITES. <c>R = p</c> is another matter: an output row of the root makes
    /// <c>p</c> a root input, so <c>R</c> is a reference to a runtime row, and opening it opens <c>R</c>'s OWN namespace,
    /// which declares nothing (MOD-04, FWD-04). It is exactly what the reference is below a parameter <c>p</c> of an
    /// enclosing algorithm (<see cref="ReferenceToAnEnclosingParameter_IsTheSameOpenTarget"/>).
    /// Columns: the program, whose <c>§</c> is the opener's row; the written head and its line and column; and the
    /// reference whose namespace is opened. In every program the first output row reads the opener and the last one is the
    /// input.
    /// </summary>
    public static TheoryData<string, string, int, int, string> ReferencesToRootInputs => new()
    {
        { "R = p\nUse() = { open R\n§ }\nUse()\np", "R", 2, 16, "R" },
        // Declared after its opener.
        { "Use() = { open R\n§ }\nR = p\nUse()\np", "R", 1, 16, "R" },
        // A member path and an `.Algorithm` link from the input.
        { "R = p.M\nUse() = { open R\n§ }\nUse()\np", "R", 2, 16, "R" },
        { "R = p.Algorithm\nUse() = { open R\n§ }\nUse()\np", "R", 2, 16, "R" },
        // A reference to the reference IS that reference, in every declaration order.
        { "R = p\nS = R\nUse() = { open S\n§ }\nUse()\np", "S", 3, 16, "R" },
        { "S = R\nR = p\nUse() = { open S\n§ }\nUse()\np", "S", 3, 16, "R" },
        { "Use() = { open S\n§ }\nS = R\nR = p\nUse()\np", "S", 1, 16, "R" },
        { "R = p.M\nS = R\nUse() = { open S\n§ }\nUse()\np", "S", 3, 16, "R" },
        { "S = R\nR = p.M\nUse() = { open S\n§ }\nUse()\np", "S", 3, 16, "R" },
        // A reference to such a member, and a member path that starts at a reference.
        { "Lib = { public R = p\n0 }\nS = Lib.R\nUse() = { open S\n§ }\nUse()\np", "S", 4, 16, "R" },
        { "R = p\nS = R.M\nUse() = { open S\n§ }\nUse()\np", "S", 3, 16, "S" },
        // A carrier declares nothing either, and is a namespace of its own.
        { "R = p\nC = { R }\nUse() = { open C\n§ }\nUse()\np", "C", 3, 16, "C" },
        // The reference declared below the root, and the opener a clause.
        { "Use() = { R = p\nInner() = { open R\n§ }\nInner() }\nUse()\np", "R", 2, 18, "R" },
        { "R = p\nUse(0) = 1\nUse(n) = { open R\n§ }\nUse(2)\np", "R", 3, 17, "R" },
    };

    [Theory]
    [MemberData(nameof(ReferencesToRootInputs))]
    public async Task ReferenceToARootInput_OpensItsOwnEmptyNamespace_AndDemandsNothing(string program, string head, int line, int column, string opened)
    {
        var source = program.Replace("§", "0", StringComparison.Ordinal);
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Empty(parsed.Diagnostics);
        Assert.Contains("p", parsed.Root.Params);

        // The written head stays the property reference it is, and selects the reference's own declaration, which offers no name.
        var (scope, open) = Assert.Single(OpeningScopes(parsed.Root));
        Assert.Equal((head, new SourceSpan(line, column, line, column + 1)), (Assert.IsType<Expr.Resolve>(open).Name, open.Span));
        var target = Assert.IsType<Algorithm.Alias>(ElaboratedScopeLookup.ResolveOpenTarget(scope, open));
        Assert.Same(DeclarationOf(parsed.Root, opened), target.Declaration!.Written);
        Assert.Equal((opened != "C", true), (target.IsReference, target.HasRuntimeTarget));
        Assert.Empty(target.Properties);
        Assert.Single(scope.GetResolvedOpenProviders());
        foreach (var name in new[] { "p", "M", head })
            Assert.Empty(ElaboratedScopeLookup.LookupOpenPropertyMatches(scope, name));

        // The editor resolves the head to the declaration it names.
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var resolution = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(line, column)));
        Assert.Equal((OccurrenceKind.OpenTargetReference, IdentifierClassification.OpenTarget), (resolution.Occurrence.Kind, resolution.Classification));
        Assert.Equal(Assert.Single(model.FindProperties(head)).Declaration, resolution.ResolvedDeclaration);

        // Opening demands neither the target nor the input: the opener's row requires nothing and runs, and the run stops
        // at the row that reads `p`.
        var rows = parsed.Root.RootRowInputs!;
        Assert.Equal([[], ["p"]], Enumerable.Range(0, rows.RowCount).Select(row => rows.NamesOf(row).ToArray()));
        var observation = await SixRouteAgreement.OnEveryRouteAsync(program.Replace("§", "trace(0)", StringComparison.Ordinal));
        Assert.Equal("err", observation.Kind);
        Assert.Equal(["trace(0)"], observation.HostCalls);
        var error = Assert.Single(observation.Errors);
        Assert.StartsWith("UnresolvedImplicitParams: Identifier 'p' does not resolve", error, StringComparison.Ordinal);
        var last = source.Count(static c => c == '\n') + 1;
        Assert.EndsWith($"@ [{last}:1, {last}:2)", error, StringComparison.Ordinal);
    }

    [Fact]
    public async Task UnreadOpenerOfARootInputReference_LeavesTheOrdinaryMissingInput()
    {
        const string source = "R = p\nUse() = { open R\n0 }\n1, p";
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Empty(parsed.Diagnostics);
        var rows = parsed.Root.RootRowInputs!;
        Assert.Equal([[], ["p"]], Enumerable.Range(0, rows.RowCount).Select(row => rows.NamesOf(row).ToArray()));
        var observation = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", observation.Kind);
        Assert.StartsWith("UnresolvedImplicitParams: Identifier 'p'", Assert.Single(observation.Errors), StringComparison.Ordinal);
        Assert.EndsWith("@ [4:4, 4:5)", observation.Errors[0], StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("F(p) = { R = p\nUse() = { open R\n0 }\nUse() }\nF(1)", "0")]
    [InlineData("F(p) = { R = p.M\nS = R\nUse() = { open S\n0 }\nUse() }\nF(1)", "0")]
    [InlineData("F(p) = { S = R\nR = p\nUse() = { open S\n0 }\nUse() }\nF(1)", "0")]
    [InlineData("F = { R = p\nUse() = { open R\n0 }\nUse() + p }\nF(1)", "1")]
    public async Task ReferenceToAnEnclosingParameter_IsTheSameOpenTarget(string source, string expected)
    {
        var (scope, open) = Assert.Single(OpeningScopes(SourceProvenance.ParseValid(source).Root));
        var target = Assert.IsType<Algorithm.Alias>(ElaboratedScopeLookup.ResolveOpenTarget(scope, open));
        Assert.True(target.HasRuntimeTarget);
        Assert.Empty(target.Properties);
        Assert.Equal(expected, (await SixRouteAgreement.OnEveryRouteAsync(source)).Value);
    }

    /// <summary>
    /// A DOTTED target that ends at such a reference opens the same empty namespace. Its walk checks the member it selects,
    /// and a level is charged for the walk of its own dotted targets whether or not a lookup reaches them, never for a lone
    /// name (RES-08). So the opener requires the input here, as it requires the parameter of an enclosing algorithm, and the
    /// run stops at the opener's row.
    /// </summary>
    [Theory]
    [InlineData("Lib = { public R = p\n0 }\nUse() = { open Lib.R\n§ }\n", 5)]
    [InlineData("Lib = { public R = p.M\n0 }\nT = Lib\nUse() = { open T.R\n§ }\n", 6)]
    public async Task DottedTargetAtAReferenceToARootInput_IsOpened_AndRequiresTheInput(string body, int row)
    {
        var rootInput = body + "Use()\np";
        var enclosingParameter = "F(p) = { " + body + "Use() }\nF(1)";
        foreach (var program in new[] { rootInput, enclosingParameter })
        {
            var root = SourceProvenance.ParseValid(program.Replace("§", "0", StringComparison.Ordinal)).Root;
            var (scope, open) = Assert.Single(OpeningScopes(root));
            var target = Assert.IsType<Algorithm.Alias>(ElaboratedScopeLookup.ResolveOpenTarget(scope, open));
            Assert.Same(DeclarationOf(root, "R"), target.Declaration!.Written);
            Assert.Empty(target.Properties);
            var owner = ReferenceEquals(program, rootInput) ? root : root.Properties.Single(static property => property.Name == "F").Value;
            var requirement = Assert.Single(owner.Properties.Single(static property => property.Name == "Use").CaptureRequirements!);
            Assert.Equal(("p", 0), (requirement.Name, requirement.OwnerDepth));
            if (ReferenceEquals(program, rootInput))
                Assert.Equal([["p"], ["p"]], Enumerable.Range(0, root.RootRowInputs!.RowCount).Select(index => root.RootRowInputs.NamesOf(index).ToArray()));
        }

        var stopped = await SixRouteAgreement.OnEveryRouteAsync(rootInput.Replace("§", "trace(0)", StringComparison.Ordinal));
        Assert.Equal(("err", 0), (stopped.Kind, stopped.HostCalls.Count));
        var error = Assert.Single(stopped.Errors);
        Assert.StartsWith("UnresolvedImplicitParams: Identifier 'p' does not resolve", error, StringComparison.Ordinal);
        Assert.EndsWith($"@ [{row}:1, {row}:6)", error, StringComparison.Ordinal);
        Assert.Equal("0", (await SixRouteAgreement.OnEveryRouteAsync(enclosingParameter.Replace("§", "0", StringComparison.Ordinal))).Value);
    }

    /// <summary>
    /// A clause that loads a module is judged when a call selects it, from the finished program's facts, and gives the same
    /// answers: a reference to a root input opens beside the module, which still supplies its name, and the run stops at the
    /// row that reads the input. The input itself still cannot be opened. An unselected clause loads and reports nothing.
    /// </summary>
    [Theory]
    [InlineData("R = p\nF(0) = 0\nF(n) = { open 'https://modules.example/m.kat', R\ntrace(X(n)) }\nF(§)\np", null)]
    [InlineData("F(0) = 0\nF(n) = { open S, 'https://modules.example/m.kat'\ntrace(X(n)) }\nS = R\nR = p.M\nF(§)\np", null)]
    [InlineData("R = p\nF(0) = 0\nF(n) = { M = load('https://modules.example/m.kat')\nS = R\nUse() = { open S\ntrace(M.X(n)) }\nUse() }\nF(§)\np", null)]
    [InlineData("R = p\nF(0) = 0\nF(n) = { open 'https://modules.example/m.kat', p\ntrace(X(n)) }\nF(§)\np", 48)]
    public async Task ClauseThatLoadsAModule_OpensTheReference_AndStillNotTheInput(string program, int? refusedColumn)
    {
        foreach (var selected in new[] { false, true })
        {
            var (fetches, traced) = (0, new List<Result>());
            var options = new RunOptions
            {
                AllowedHosts = ["modules.example"],
                DownloadCode = (_, _) =>
                {
                    fetches++;
                    return ValueTask.FromResult("public X = y * 10");
                },
                HostOperations = HostOperations.Create(HostOperation.Create("trace", (arguments, _) =>
                {
                    traced.Add(arguments[0]);
                    return arguments[0];
                }, "x")),
            };
            var source = program.Replace("§", selected ? "1" : "0", StringComparison.Ordinal);
            Assert.Empty((await SourceProvenance.ParseValidAsync(source, options)).Diagnostics);
            Assert.Equal(0, fetches);

            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source, options)).Errors);
            var last = source.Count(static c => c == '\n') + 1;
            var expected = selected && refusedColumn is { } column
                ? (KatLangErrorCode.UnresolvedOpenTarget, new SourceSpan(3, column, 3, column + 1))
                : (KatLangErrorCode.UnresolvedImplicitParams, new SourceSpan(last, 1, last, 2));
            Assert.Equal(expected, (error.Code, error.Span));
            Assert.Equal<Result>(selected && refusedColumn is null ? [new Result.Atom(10)] : [], traced);
            Assert.Equal(selected ? 1 : 0, fetches);
        }
    }

    /// <summary>
    /// What such a reference does not change: a head that names the input itself, a real parameter's head, a step the
    /// reference has no member for, a reference to its own body's inferred input, and one whose target only another
    /// <c>open</c> provides. Each is refused once, at the written target.
    /// </summary>
    [Theory]
    [InlineData("R = p\nUse() = { open p\n0 }\n1, p", DiagnosticCode.UnresolvedOpenTarget, "'p' cannot be opened because no property named 'p' is visible here", 2, 16, 17)]
    [InlineData("R = p\nUse() = { open p.M\n0 }\n1, p", DiagnosticCode.UnresolvedOpenTarget, "'p.M' cannot be opened because no property named 'p' is visible here", 2, 16, 19)]
    [InlineData("F(p) = { R = p\nUse() = { open p\n0 }\nUse() }\nF(1)", DiagnosticCode.OpenTargetIsParameter, "Cannot open 'p': 'p' refers to a parameter", 2, 16, 17)]
    [InlineData("F(p) = { R = p\nUse() = { open p.M\n0 }\nUse() }\nF(1)", DiagnosticCode.OpenTargetIsParameter, "Cannot open 'p.M': its first name 'p' refers to a parameter", 2, 16, 17)]
    [InlineData("R = p\nUse() = { open R.X\n0 }\n1, p", DiagnosticCode.UnresolvedOpenTarget, "'R.X' cannot be opened because 'R' has no property named 'X'", 2, 16, 19)]
    [InlineData("F(p) = { R = p\nUse() = { open R.X\n0 }\nUse() }\nF(1)", DiagnosticCode.UnresolvedOpenTarget, "'R.X' cannot be opened because 'R' has no property named 'X'", 2, 16, 19)]
    [InlineData("R = p\nUse() = { open R\n0 }\nUse()", DiagnosticCode.IllegalInOpen, "'R' cannot be opened because open providers must have an empty effective parameter list (found: p)", 2, 16, 17)]
    [InlineData("Need(p) = p\nR = p\nUse() = { open R\n0 }\nNeed + 1", DiagnosticCode.IllegalInOpen, "'R' cannot be opened because open providers must have an empty effective parameter list (found: p)", 3, 16, 17)]
    [InlineData("Base = { public Found = { public X = 1 } }\nUse() = { open Base, A\nA = Found\n0 }\nUse()", DiagnosticCode.UnresolvedOpenTarget, "'A' cannot be opened because 'A' refers to an algorithm that no enclosing declaration or prelude member provides", 2, 22, 23)]
    public void EveryOtherRefusal_IsUnchanged(string source, DiagnosticCode code, string message, int line, int column, int endColumn)
    {
        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal((code, DiagnosticSeverity.Error, new SourceSpan(line, column, line, endColumn)), (diagnostic.Code, diagnostic.Severity, diagnostic.Span));
        Assert.StartsWith(message, diagnostic.Message, StringComparison.Ordinal);
    }

    // ── reporting discipline ──────────────────────────────────────────────────

    [Fact]
    public void Rejection_IsReportedExactlyOnce_WhicheverPassProducesIt()
    {
        // The written parameter list (explicit) and the post-inference pass (inferred): one report each.
        foreach (var source in new[]
        {
            OtherEight + "F(Lib) = {\n    open Lib\n    X\n}\nF(Other)",
            "F = {\n    open Lib\n    Lib.X\n}\nF(3)",
        })
        {
            var diagnostics = SourceProvenance.ExpectFrontEndError(source);
            Assert.Equal(DiagnosticCode.OpenTargetIsParameter, diagnostics[0].Code);
            Assert.Single(diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
            Assert.Equal(diagnostics, Parser.Parse(source).Diagnostics);
        }
    }

    [Theory]
    [InlineData("G = Lib.X\nF = {\n    open Lib\n    G + 0\n}\nF(3)", DiagnosticCode.UnresolvedOpenTarget)]
    [InlineData("Lib = { public X = 7 }\nG(Lib) = 0\nF = {\n    open Lib\n    X + G\n}\nF(3)", null)]
    public void ForwardedParameter_NeverOwnsAnOpenHead(string source, DiagnosticCode? expected)
    {
        // Q-04: F receives a forwarded `Lib` only so that it can hand it on to G. A written open
        // head is name resolution's, decided before forwarding: an unresolved head stays unresolved
        // (never "a parameter cannot be opened"), and a head that named the root `Lib` keeps it.
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var f = Assert.IsType<Algorithm.User>(parsed.Root.Properties.Single(p => p.Name == "F").Value);
        Assert.Contains("Lib", f.Params);
        Assert.IsType<Expr.Resolve>(Assert.Single(f.Opens));
        Assert.DoesNotContain(parsed.Diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
        if (expected is { } code)
        {
            Assert.Contains(parsed.Diagnostics, d => d.Code == code);
        }
        else
        {
            Assert.Empty(parsed.Diagnostics);
            Assert.Equal("7", KatLangEngine.Run(source).ToDisplayString());
        }
    }

    [Fact]
    public void AliasBody_KeepsItsOwnOpen_WhoseHeadIsDecidedByNameResolution()
    {
        // A body whose one row names a parameterized callable is a callable alias: it gains no
        // parameter at all (binding indirection), so its written open head can never be one — an
        // unresolved head stays the unresolved open target it is.
        const string source = "G = Lib.X\nF = {\n    open Lib\n    G\n}\nF(3)";
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var f = Assert.IsType<Algorithm.Alias>(parsed.Root.Properties.Single(p => p.Name == "F").Value);
        Assert.Empty(f.Params);
        Assert.IsType<Expr.Resolve>(Assert.Single(f.Opens));
        Assert.Contains(parsed.Diagnostics, d => d.Code == DiagnosticCode.UnresolvedOpenTarget);
        Assert.DoesNotContain(parsed.Diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
    }

    [Fact]
    public void QualifiedTarget_MemberSiteProvidesNothing_AndEachWrittenHeadIsReportedOnce()
    {
        const string source = "F(Root) = {\n    open Root.Sub, Root\n    1\n}\nF(3)";
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        Assert.Equal(
            [(2, 10), (2, 20)],
            parsed.Diagnostics.Select(d => (Assert.NotNull(d.Span).Start.Line, Assert.NotNull(d.Span).Start.Column)));
        Assert.All(parsed.Diagnostics, d => Assert.Equal(DiagnosticCode.OpenTargetIsParameter, d.Code));
        Assert.Contains("Cannot open 'Root.Sub': its first name 'Root' refers to a parameter", parsed.Diagnostics[0].Message);
        Assert.Contains("Cannot open 'Root': 'Root' refers to a parameter", parsed.Diagnostics[1].Message);

        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var member = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(2, 15)));
        Assert.Equal(OccurrenceKind.OpenTargetMemberReference, member.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Unresolved, member.Classification);
        Assert.Null(member.ResolvedDeclaration);
        Assert.Null(member.ResolvedProperty);
    }

    [Fact]
    public async Task Rejection_PreventsEvaluationInSyncAndAsyncEngines()
    {
        var calls = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("Touch", (_, _) =>
            {
                calls++;
                return new Result.Atom(1);
            })),
        };
        const string source = LibSeven + "F(Lib) = {\n    open Lib\n    X\n}\nTouch()\nF({ public X = 8 })";
        foreach (var result in new[] { KatLangEngine.Run(source, options), await KatLangEngine.RunAsync(source, options) })
        {
            var failure = Assert.IsType<RunResult.ParseFailure>(result);
            Assert.Equal(KatLangErrorCode.OpenTargetIsParameter, failure.Errors[0].Code);
        }

        Assert.Equal(0, calls);
    }

    /// <summary>
    /// B2c: a branch body owning a module open is elaborated provisionally and in full when the
    /// branch is selected. An open head the owner walk finds as the clause's binder is a written parameter whatever the
    /// module holds, so the rejection is a verdict no module of the clause can change (MOD-10): it is reported before the
    /// branch is selected, with the same code, and nothing is fetched or opened.
    /// </summary>
    [Fact]
    public async Task DeferredBranch_ReportsTheRejectionBeforeTheBranchIsSelected()
    {
        var downloads = 0;
        var options = new RunOptions
        {
            DownloadCode = (_, _) =>
            {
                downloads++;
                return ValueTask.FromResult("public Loaded = 1");
            },
        };
        const string source = LibSeven + "F(0) = 0\nF(Lib) = {\n    open 'https://katlang.org/lib.kat', Lib\n    Loaded\n}\nF(5)";

        var parsed = await Parser.ParseAsync(source, options);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, Assert.Single(parsed.Diagnostics).Code);
        Assert.Equal(0, downloads);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.OpenTargetIsParameter, error.Code);
        Assert.StartsWith("Cannot open 'Lib': 'Lib' refers to a parameter", error.Message, StringComparison.Ordinal);
        Assert.Equal(parsed.Diagnostics[0].Span, error.Span);
        Assert.Equal(0, downloads);
    }

    /// <summary>
    /// G. a loaded-module alias is one more kind of farther declaration: once a nearer
    /// parameter owns the name, the alias is never the open target; without the parameter,
    /// the static alias open is unchanged.
    /// </summary>
    [Fact]
    public async Task LoadedModuleAlias_IsNeverOpenedThroughAParameterOwnedHead_AndStaysOpenableStatically()
    {
        var options = new RunOptions { DownloadCode = (_, _) => ValueTask.FromResult("public Total = 7") };

        const string rejected = "M = load('https://katlang.org/lib.kat')\nF(M) = {\n    open M\n    Total\n}\nF(3)";
        var parsed = await Parser.ParseAsync(rejected, options);
        var rejection = Assert.Single(parsed.Diagnostics, d => d.Code == DiagnosticCode.OpenTargetIsParameter);
        Assert.Equal(new SourceSpan(3, 10, 3, 11), rejection.Span);
        Assert.All(parsed.Diagnostics, d => Assert.Contains(
            d.Code, new[] { DiagnosticCode.OpenTargetIsParameter, DiagnosticCode.UndeclaredIdentifier }));
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(rejected, options));
        Assert.Equal(KatLangErrorCode.OpenTargetIsParameter, failure.Errors[0].Code);

        const string accepted = "M = load('https://katlang.org/lib.kat')\nF(q) = {\n    open M\n    Total + q\n}\nF(1)";
        _ = await SourceProvenance.ParseValidAsync(accepted, options);
        Assert.Equal("8", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(accepted, options)).ToDisplayString());
    }

    // ── the evaluator half: a Param head is not an open form, in both engines ─

    /// <summary>
    /// The elaborated shape of <c>Lib = { public X = 7 }</c> / <c>Other = { public X = 8 }</c> /
    /// <c>F(Lib) = { open Lib  X }</c> / <c>F(Other)</c>, built by hand with the
    /// <see cref="Expr.Param"/> head the front end produces: neither engine opens the farther
    /// root <c>Lib</c> (7) nor the argument (8) — the head is rejected as a bad open form, so
    /// a recovery tree or a host-built AST cannot bypass the parameter either. Bare and
    /// qualified heads alike.
    /// </summary>
    [Fact]
    public async Task Evaluator_RejectsAParameterHead_EvenBesideAFartherSameNamedProperty()
    {
        static Algorithm.User Value(decimal n) => new(null, [], [], [], [new Expr.Num(n)]);
        static Algorithm.User Library(string member, Algorithm value)
            => new(null, [], [], [new Property(member, value, IsPublic: true)], []);

        var bare = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [
                new Property("Lib", Library("X", Value(7))),
                new Property("Other", Library("X", Value(8))),
                new Property("F", new Algorithm.User(
                    null, [new CaptureParameterPattern("Lib")], [new Expr.Param("Lib")], [], [new Expr.Resolve("X")])),
            ],
            [new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Resolve("Other")]))]));

        var qualified = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [
                new Property("Root", Library("Sub", Library("X", Value(7)))),
                new Property("F", new Algorithm.User(
                    null, [new CaptureParameterPattern("Root")],
                    [new Expr.DotCall(new Expr.Param("Root"), "Sub")], [], [new Expr.Resolve("X")])),
            ],
            [new Expr.Call(new Expr.Resolve("F"), new OutputBundle([new Expr.Resolve("Root")]))]));

        foreach (var program in new[] { bare, qualified })
        {
            Assert.Equal("err badOpenForm", AsyncEvaluationHarness.NeutralOf(Evaluator.RunCounted(program)));
            Assert.Equal("err badOpenForm", AsyncEvaluationHarness.NeutralOf(
                await AsyncEvaluationHarness.Complete(
                    Evaluator.RunCountedAsync(program, new PassThroughAsyncZeroArgPropertyResultCache()))));
        }
    }

    // ── helpers ───────────────────────────────────────────────────────────────

    private static Expr OpenHead(Expr open)
    {
        while (open is Expr.DotCall { Args: null } dotCall)
            open = dotCall.Target;
        return open;
    }

    private static string? HeadName(Expr head) => head switch
    {
        Expr.Resolve resolve => resolve.Name,
        Expr.Param parameter => parameter.Name,
        _ => null,
    };

    private static IEnumerable<(Algorithm Owner, IReadOnlyList<Expr> Opens)> OpenLists(Algorithm algorithm)
    {
        if (algorithm.Opens.Count > 0)
            yield return (algorithm, algorithm.Opens);

        foreach (var property in algorithm.Properties)
        {
            foreach (var entry in OpenLists(property.Value))
                yield return entry;
        }

        foreach (var branch in algorithm.Branches)
        {
            foreach (var entry in OpenLists(branch.Body))
                yield return entry;
        }
    }

    /// <summary>The scope and the one target of every body that writes an <c>open</c>, over the facts elaboration published.</summary>
    private static IEnumerable<(ElaboratedPropertyScope Scope, Expr Open)> OpeningScopes(Algorithm root)
    {
        var completed = AnalyzedStaticStructures.ForBoundAst(root).Facts;
        var prelude = ElaboratedScopeLookup.CreateScope(completed.Prelude, memberIndexes: new OpenMemberIndexCache(null), completedContext: completed.Context(completed.PreludeKey));
        var pending = new Stack<(Algorithm Body, ElaboratedPropertyScope Outer, Pattern? Clause)>();
        pending.Push((root, prelude, null));
        while (pending.TryPop(out var entry))
        {
            // A clause body is a level of the family's own declaring scope.
            foreach (var branch in entry.Body.Branches)
                pending.Push((branch.Body, entry.Outer, branch.Pattern));
            if (entry.Body is Algorithm.Conditional or Algorithm.Builtin)
                continue;
            var scope = ElaboratedScopeLookup.CreateScope(entry.Body, entry.Outer, completedContext: CompletedStructureContext.For(entry.Body, entry.Outer, entry.Clause));
            if (entry.Body.Opens.Count > 0)
                yield return (scope, Assert.Single(entry.Body.Opens));
            foreach (var property in entry.Body.Properties)
                pending.Push((property.Value, scope, null));
        }
    }

    /// <summary>The written declaration of the one property named <paramref name="name"/>, wherever it is declared.</summary>
    private static object DeclarationOf(Algorithm root, string name)
    {
        var found = new List<object>();
        var pending = new Stack<Algorithm>([root]);
        while (pending.TryPop(out var body))
        {
            foreach (var property in body.Properties)
            {
                if (property.Name == name)
                    found.Add(property.Value.Declaration!.Written);
                pending.Push(property.Value);
            }
        }

        return Assert.Single(found);
    }

    private static SourceSpan? Shift(SourceSpan? span, int lines)
        => span is { } located
            ? new SourceSpan(
                new SourcePosition(located.Start.Line + lines, located.Start.Column),
                new SourcePosition(located.End.Line + lines, located.End.Column))
            : null;
}
