namespace KatLang.Tests;

/// <summary>
/// X-36 / Q-62 (2026-10-31): a written bare reference to <c>load</c> is the front-end error
/// <see cref="DiagnosticCode.UnboundLoadReference"/>, never a run-time <c>UnknownName</c>, and a
/// written call <c>load(...)</c> stays the spelling-recognized static module directive (MOD-07).
/// Since Q-62 was decided (November 2026) source cannot declare the name
/// (<see cref="DiagnosticCode.ReservedLoadBinding"/>, pinned by <see cref="ReservedLoadBindingTests"/>):
/// the cases here that once accepted a real binding now pin the declaration error, that recovery
/// keeps the declaration so its uses add no second diagnostic, and that a host-built tree is not
/// judged. Module acquisition uses deterministic in-memory downloaders — no network.
/// </summary>
public class UnboundLoadReferenceTests
{
    private const string ModuleA = "https://katlang.org/bare-load/a.kat";
    private const string LoadProvider = "https://katlang.org/bare-load/provider.kat";
    private const string InvalidModule = "https://katlang.org/bare-load/invalid.kat";

    private sealed class CountingModules
    {
        private readonly Dictionary<string, string> _files = new(StringComparer.Ordinal)
        {
            [ModuleA] = "public A = 1",
            [LoadProvider] = "public load = 5",
            [InvalidModule] = "public X = load",
        };

        public Dictionary<string, int> Fetches { get; } = new(StringComparer.Ordinal);

        public int this[string url] => Fetches.GetValueOrDefault(url);

        public int Total => Fetches.Values.Sum();

        public ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            Fetches[url] = this[url] + 1;
            return _files.TryGetValue(url, out var source)
                ? ValueTask.FromResult(source)
                : throw new Exception($"404: {url}");
        }

        public RunOptions Options => new() { DownloadCode = Download };
    }

    private static string Display(RunResult result) => result.ToDisplayString().ReplaceLineEndings("\n");

    private static KatLangError AssertUnboundLoad(RunResult result, int line, int column)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        var error = Assert.Single(failure.Errors);
        AssertUnboundLoad(error, line, column);
        return error;
    }

    private static void AssertUnboundLoad(KatLangError error, int line, int column)
    {
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, error.Code);
        Assert.Equal(ParameterDetector.UnboundLoadReferenceMessage, error.Message);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((line, column), (span.Start.Line, span.Start.Column));
    }

    private static void AssertReservedDeclaration(KatLangError error, int line, int column)
    {
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.Equal(Parser.ReservedBindingNameDiagnostic, error.Message);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((line, column, line, column + 4), (span.Start.Line, span.Start.Column, span.End.Line, span.End.Column));
    }

    // ── Unbound bare references are front-end errors ────────────────────────

    [Fact]
    public void HistoricalWitness_IsRejectedBeforeEvaluation_AtTheBareReference()
    {
        // Formerly: source processing passed and evaluation failed with `Unknown name: load` at [1:5].
        var result = KatLangEngine.Run("X = load\nX");
        var error = AssertUnboundLoad(result, line: 1, column: 5);
        Assert.Contains("load('url')", error.Message, StringComparison.Ordinal);
        // The name cannot be declared (Q-62), so the message offers no binding to write.
        Assert.Contains("reserved for module imports", error.Message, StringComparison.Ordinal);
        Assert.DoesNotContain("names no property", error.Message, StringComparison.Ordinal);

        var parsed = Parser.Parse("X = load\nX");
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UnboundLoadReference, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
    }

    [Theory]
    [InlineData("load", 1, 1)]
    [InlineData("load + 1", 1, 1)]
    [InlineData("X = (load)\nX", 1, 6)]
    [InlineData("X = ((load))\nX", 1, 7)]
    [InlineData("Unused = load\n1", 1, 10)]
    [InlineData("F(a) = 1\nF(load)", 2, 3)]
    [InlineData("Ignore(x) = 42\nIgnore(load)", 2, 8)]
    [InlineData("F(x) = load\n1", 1, 8)]
    [InlineData("F(x) = x + load\n1", 1, 12)]
    [InlineData("Y = [load, 1]\n1", 1, 6)]
    [InlineData("F = {\n  G(y) = y\n  G(load)\n}\n1", 3, 5)]
    [InlineData("F(0) = 1\nF(n) = load\nF(0)", 2, 8)]
    [InlineData("Y = 5.load\n1", 1, 7)]
    public void UnboundBareUse_IsRejectedInSourceProcessing(string source, int line, int column)
    {
        AssertUnboundLoad(KatLangEngine.Run(source), line, column);
    }

    [Fact]
    public void UnboundBareUse_NeverBecomesAnInferredParameter()
    {
        // The directive placeholder keeps `load` out of inference: rejecting the reference must not
        // turn it into a parameter of F (or of the root) or change F's other parameters.
        var parsed = Parser.Parse("F = x + load\nF(1)");
        Assert.Equal(DiagnosticCode.UnboundLoadReference, Assert.Single(parsed.Diagnostics).Code);
        var f = Assert.Single(parsed.Root.Properties, property => property.Name == "F");
        Assert.Equal(["x"], f.Value.Params);
        Assert.Empty(parsed.Root.Params);
    }

    [Fact]
    public void EveryOccurrenceIsReported_InSourceOrder()
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("X = load\nY = load + load\n1"));
        Assert.Equal(3, failure.Errors.Count);
        AssertUnboundLoad(failure.Errors[0], 1, 5);
        AssertUnboundLoad(failure.Errors[1], 2, 5);
        AssertUnboundLoad(failure.Errors[2], 2, 12);
    }

    [Theory]
    [InlineData("directive", true)]
    [InlineData("directive", false)]
    [InlineData("member", true)]
    [InlineData("member", false)]
    [InlineData("runtime-receiver", true)]
    [InlineData("runtime-receiver", false)]
    public void SharedReference_InSpecialAndValuePositions_IsReportedOnce(string specialPosition, bool specialFirst)
    {
        // A suppressed occurrence cannot hide a later value use of the same host-DAG node.
        var reference = new Expr.Resolve("load") { Span = new SourceSpan(1, 1, 1, 5) };
        var member = new Algorithm.User(null, [], [],
            [new Property("load", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), IsPublic: true)], []);
        Expr special = specialPosition switch
        {
            "directive" => new Expr.Call(reference, new OutputBundle([])),
            "member" => new Expr.DotCall(new Expr.AlgorithmExpr(member), "load", null) { LexicalFallback = reference },
            _ => new Expr.DotCall(new Expr.Resolve("receiver"), "load", null) { LexicalFallback = reference },
        };
        var root = new Algorithm.User(null, [], [], [],
            specialFirst ? [special, reference, reference] : [reference, reference, special]);

        var (_, diagnostics) = ParameterDetector.Detect(root);

        var diagnostic = Assert.Single(diagnostics);
        Assert.Equal(DiagnosticCode.UnboundLoadReference, diagnostic.Code);
        Assert.Equal(reference.Span, diagnostic.Span);
    }

    [Fact]
    public void SharedBody_UnderBoundAndUnboundOwners_KeepsDistinctVerdicts()
    {
        var reference = new Expr.Resolve("load") { Span = new SourceSpan(1, 1, 1, 5) };
        var shared = new Algorithm.User(null, [], [], [], [reference]);
        var bound = new Algorithm.User(null, [], [], [], [new Expr.AlgorithmExpr(shared)]).WithParams(["load"]);
        var unbound = new Algorithm.User(null, [], [], [], [new Expr.AlgorithmExpr(shared)]);
        var root = new Algorithm.User(null, [], [],
            [new Property("Bound", bound), new Property("Unbound", unbound)], []);

        var (detected, diagnostics) = ParameterDetector.Detect(root);

        Assert.Equal(DiagnosticCode.UnboundLoadReference, Assert.Single(diagnostics).Code);
        var boundBody = Assert.IsType<Expr.AlgorithmExpr>(detected.Properties[0].Value.Output[0]).Algorithm;
        Assert.IsType<Expr.Param>(Assert.Single(boundBody.Output));
        var unboundBody = Assert.IsType<Expr.AlgorithmExpr>(detected.Properties[1].Value.Output[0]).Algorithm;
        Assert.IsType<Expr.Resolve>(Assert.Single(unboundBody.Output));
    }

    [Fact]
    public void GraceDiagnostic_PrecedesTheUnboundNameDiagnostic()
    {
        var parsed = Parser.Parse("~load");
        Assert.Equal([DiagnosticCode.InvalidGraceMarker, DiagnosticCode.UnboundLoadReference],
            parsed.Diagnostics.Select(diagnostic => diagnostic.Code));
    }

    [Fact]
    public void SharedGrace_FirstUsedAsAMember_StillReportsItsBareName()
    {
        var reference = new Expr.Resolve("load");
        var grace = new Expr.Grace(reference, 1);
        var member = new Algorithm.User(null, [], [],
            [new Property("load", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), IsPublic: true)], []);
        var dot = new Expr.DotCall(new Expr.AlgorithmExpr(member), "load", null) { LexicalFallback = grace };
        var root = new Algorithm.User(null, [], [], [], [dot, grace, grace]);

        var (_, diagnostics) = ParameterDetector.Detect(root);

        Assert.Single(diagnostics, diagnostic => diagnostic.Code == DiagnosticCode.UnboundLoadReference);
    }

    [Fact]
    public void DiagnosticCapacity_KeepsTheSameOrderedPrefix()
    {
        const string source = "load, load, load, load";
        var complete = Parser.Parse(source);
        var bounded = Parser.Parse(source, new RunOptions
        {
            SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = 2 },
        });

        Assert.Equal(4, complete.Diagnostics.Count);
        Assert.All(complete.Diagnostics, diagnostic => Assert.Equal(DiagnosticCode.UnboundLoadReference, diagnostic.Code));
        Assert.Equal(complete.Diagnostics.Take(2), bounded.Diagnostics.Take(2));
        Assert.Equal(3, bounded.Diagnostics.Count);
        Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, bounded.Diagnostics[2].Code);
    }

    [Theory]
    [InlineData("Mk(x).Algorithm")]
    [InlineData("Mk.Algorithm")]
    public void FallbackThatBecomesCertainAfterLifting_IsValidated(string receiver)
    {
        // R keeps the input lifted from Mk, so it is a calculation, not a runtime link.
        AssertUnboundLoad(KatLangEngine.Run($"Mk(n) = n + 1\nR = {receiver}\nUnused = R.load\n1"), 3, 12);
    }

    [Fact]
    public void LateCertainFallback_KeepsDiagnosticOrderAndCapacity()
    {
        const string source = "Mk(n) = n + 1\nR = Mk.Algorithm\nUnused = R.load + load\n1";
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.Equal(2, failure.Errors.Count);
        AssertUnboundLoad(failure.Errors[0], 3, 12);
        AssertUnboundLoad(failure.Errors[1], 3, 19);

        var bounded = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source, new RunOptions
        {
            SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = 1 },
        }));
        Assert.Equal(2, bounded.Errors.Count);
        AssertUnboundLoad(bounded.Errors[0], 3, 12);
        Assert.Equal(KatLangErrorCode.DiagnosticCountExceeded, bounded.Errors[1].Code);
    }

    [Fact]
    public void ARejectedDeclaration_KeepsItsOwnBodyError_AndBindsItsUse()
    {
        // The declaration is reported and kept: its closed body is still checked, and the bare
        // use it binds is no unbound reference.
        var parsed = Parser.Parse("load(x) = missing + x\nload");
        Assert.Equal([DiagnosticCode.ReservedLoadBinding, DiagnosticCode.UndeclaredIdentifier],
            parsed.Diagnostics.Select(diagnostic => diagnostic.Code));
    }

    [Fact]
    public void ARejectedDeclarationInAnUnrelatedScope_DoesNotBindTheReference()
    {
        // `A`'s own `load` is rejected where it is declared and binds A's reference only; the
        // root's reference is unbound.
        var failure = Assert.IsType<RunResult.ParseFailure>(
            KatLangEngine.Run("A = {\n  load = 1\n  X = load\n}\nB = load\nA.X"));
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], line: 2, column: 3);
        AssertUnboundLoad(failure.Errors[1], line: 5, column: 5);
    }

    [Fact]
    public void InvalidEagerSource_HasNoRuntimeEffects()
    {
        // Rejected before evaluator entry: no output, no random draw, no evaluation charges.
        var result = KatLangEngine.Run(
            "Unused = load\nP = randomInt(0, 1000)\nP",
            new RunOptions { RandomSeed = 7, ObservePropertyValues = true });
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, Assert.Single(failure.Errors).Code);
        Assert.Null(result.PropertyObservations);
    }

    // ── A source declaration of the name is rejected, and binds its uses ────

    // Each program ran before Q-62 was decided (its former result is in the comment). The
    // declaration is now the ONE error: recovery keeps it, so the uses it binds — a bare read,
    // a callback, an alias, a dot member, a forward reference — report nothing of their own.
    [Theory]
    [InlineData("load(x) = x + 1\nmap([1, 2], load)", 1, 1)]                                 // [2, 3]
    [InlineData("load(x) = x + 1\nF(f) = f(5)\nF(load)", 1, 1)]                            // 6
    [InlineData("load = 3\nload + 1", 1, 1)]                                                 // 4
    [InlineData("F(load) = load + 1\nF(2)", 1, 3)]                                           // 3
    [InlineData("F(load) = 1\nF(2)", 1, 3)]                                                  // 1
    [InlineData("X = load\nload = 4\nX", 2, 1)]                                            // 4
    [InlineData("A = { X = load }\nload = 4\nA.X", 2, 1)]                                  // 4
    [InlineData("load(x) = x * 2\nA = load\nA(4)", 1, 1)]                                  // 8
    [InlineData("M = { public load = 7 }\nM.load", 1, 14)]                                   // 7
    [InlineData("M = { public load(x) = x * 3 }\nM.load(3)", 1, 14)]                         // 9
    [InlineData("M = { public load = 7 }\nY = M.load\n1", 1, 14)]                          // 1
    public async Task SourceDeclaration_IsTheOneError_WithAndWithoutLoadingCapability(string source, int line, int column)
    {
        AssertReservedDeclaration(Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors), line, column);

        var modules = new CountingModules();
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, modules.Options));
        AssertReservedDeclaration(Assert.Single(failure.Errors), line, column);
        Assert.Equal(0, modules.Total);
    }

    [Fact]
    public void NestedAndOuterDeclarations_AreEachRejected()
    {
        // Formerly 3: the inner `load` shadowed the outer one.
        var failure = Assert.IsType<RunResult.ParseFailure>(
            KatLangEngine.Run("load = 1\nA = {\n  load = 2\n  X = load\n}\nA.X + load"));
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], line: 1, column: 1);
        AssertReservedDeclaration(failure.Errors[1], line: 3, column: 3);
    }

    // The uses of the spelling that declare nothing stay ordinary: a dot member whose receiver
    // decides at run time, a fallback that stays a run-time question, and literal text.
    [Theory]
    [InlineData("G(x) = x.load\n1", "1")]
    [InlineData("Cap(meta op) = op\nInc(x) = x + 1\nR = Cap(Inc(1)).Algorithm\nUnused = R.load\n1", "1")]
    [InlineData("X = 'load'\n# load\nX", "load")]
    public async Task UseThatDeclaresNothing_KeepsOrdinaryBehavior_WithAndWithoutLoadingCapability(string source, string expected)
    {
        Assert.Equal(expected, Display(Assert.IsType<RunResult.Success>(KatLangEngine.Run(source))));

        var modules = new CountingModules();
        Assert.Equal(expected, Display(Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options))));
        Assert.Equal(0, modules.Total);
    }

    // An opened public member named `load` is a declaration too. It is rejected where it is
    // written, and the bare name it would provide is judged by run-time visibility as before
    // (Q1's opened binding, never hidden by the placeholder): no unbound-reference report follows.
    [Theory]
    [InlineData("open M\nM = { public load = 5 }\nload + 1", 2, 14)]                                // 6
    [InlineData("open M\nM = { public load(x) = x * 10 }\nG(f) = f(2)\nG(load)", 2, 14)]          // 20
    [InlineData("open M, M\nM = { public load = 5 }\nload", 2, 14)]                                 // 5
    [InlineData("open { public load = 5 }\nload", 1, 15)]                                             // 5
    [InlineData("M = { public load = 5 }\nF = {\n  open M\n  load + 1\n}\nF", 1, 14)]         // 6
    public void OpenedDeclaration_IsTheOneError_AndStillProvidesTheBareName(string source, int line, int column)
    {
        AssertReservedDeclaration(Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors), line, column);
    }

    [Fact]
    public void OpenedAndOwnedDeclarations_AreEachRejected()
    {
        // Formerly 1: F's own `load` won over the opened member.
        var failure = Assert.IsType<RunResult.ParseFailure>(
            KatLangEngine.Run("open M\nM = { public load = 5 }\nF = {\n  load = 1\n  load\n}\nF"));
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], line: 2, column: 14);
        AssertReservedDeclaration(failure.Errors[1], line: 4, column: 3);
    }

    [Fact]
    public void TwoOpenedDeclarations_AreEachRejected_BeforeAnyRunTimeAmbiguity()
    {
        // Formerly an evaluation-time AmbiguousOpen: both declarations are now source errors, so
        // nothing is evaluated and the bare name adds no static report of its own.
        var result = KatLangEngine.Run("open M, N\nM = { public load = 5 }\nN = { public load = 6 }\nload");
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], line: 2, column: 14);
        AssertReservedDeclaration(failure.Errors[1], line: 3, column: 14);
    }

    // ── The written directive stays spelling-recognized ─────────────────────

    [Theory]
    [InlineData("X = load(1 + 1)\n1", 1, 5)]
    [InlineData("X = (load)('https://katlang.org/a.kat')\n1", 1, 6)]
    // A missing module makes the elaboration provisional: its pass diagnostics, this one
    // included, are withheld behind the directive's own report.
    [InlineData("X = load\nY = load('https://katlang.org/a.kat')\n1", 2, 5)]
    public void DirectlySpelledDirective_IsIntercepted_WithoutLoading(string source, int line, int column)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.LoadElaborationUnavailable, error.Code);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((line, column), (span.Start.Line, span.Start.Column));
    }

    // The call stays the directive whatever the source declares, which is why the declaration is
    // rejected: it is reported first, at the name, and is never withheld behind the directive's
    // own report (a syntax diagnostic, not a pass diagnostic of the provisional elaboration).
    [Theory]
    [InlineData("load(x) = x + 1\nload(2)", 1, 1, 2, 1)]
    [InlineData("F(load) = load(2)\nF(1)", 1, 3, 1, 11)]
    [InlineData("load(x) = x\nX = (load)(2)\n1", 1, 1, 2, 6)]
    public void DirectlySpelledDirective_UnderADeclaration_ReportsTheDeclarationFirst_WithoutLoading(
        string source, int declarationLine, int declarationColumn, int directiveLine, int directiveColumn)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], declarationLine, declarationColumn);
        Assert.Equal(KatLangErrorCode.LoadElaborationUnavailable, failure.Errors[1].Code);
        var span = Assert.NotNull(failure.Errors[1].Span);
        Assert.Equal((directiveLine, directiveColumn), (span.Start.Line, span.Start.Column));
    }

    [Theory]
    [InlineData("X = load(1 + 1)\n1")]
    [InlineData("X = 1 + load('https://katlang.org/bare-load/a.kat')\nX")]
    [InlineData("X = load('https://katlang.org/bare-load/a.kat', 2)\n1")]
    public async Task DirectlySpelledDirective_KeepsItsDirectiveDiagnostic_WithLoading(string source)
    {
        var modules = new CountingModules();
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, modules.Options));
        Assert.Equal(KatLangErrorCode.InvalidLoadDirective, Assert.Single(failure.Errors).Code);
        Assert.Equal(0, modules.Total);
    }

    [Theory]
    [InlineData("load(x) = x + 1\nload(2)", 1, 1)]
    [InlineData("F(load) = load(2)\nF(1)", 1, 3)]
    public async Task DirectlySpelledDirective_UnderADeclaration_ReportsTheDeclarationFirst_WithLoading(
        string source, int declarationLine, int declarationColumn)
    {
        var modules = new CountingModules();
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, modules.Options));
        Assert.Equal(2, failure.Errors.Count);
        AssertReservedDeclaration(failure.Errors[0], declarationLine, declarationColumn);
        Assert.Equal(KatLangErrorCode.InvalidLoadDirective, failure.Errors[1].Code);
        Assert.Equal(0, modules.Total);
    }

    // ── Loading capability and loaded units ─────────────────────────────────

    [Fact]
    public async Task UnboundBareUse_WithADownloader_IsRejectedWithoutAcquisition()
    {
        var modules = new CountingModules();
        AssertUnboundLoad(await KatLangEngine.RunAsync("X = load\nX", modules.Options), line: 1, column: 5);
        Assert.Equal(0, modules.Total);
    }

    [Fact]
    public async Task ValidLoading_StillMaterializesTheModule()
    {
        var modules = new CountingModules();
        Assert.Equal("2", Display(Assert.IsType<RunResult.Success>(
            await KatLangEngine.RunAsync($"M = load('{ModuleA}')\nM.A + 1", modules.Options))));
        Assert.Equal(1, modules[ModuleA]);

        modules = new CountingModules();
        Assert.Equal("1", Display(Assert.IsType<RunResult.Success>(
            await KatLangEngine.RunAsync($"open '{ModuleA}'\nM = load('{ModuleA}')\nA * M.A", modules.Options))));
        Assert.Equal(1, modules[ModuleA]);
    }

    [Fact]
    public async Task ImportedDeclaration_RefusesTheModule_AtTheLoadSite()
    {
        // Formerly 6: the module's public `load` bound the bare name. The module's declaration is
        // now reported when its source is processed, at the load site (module content carries no
        // locations of this document), and the module is refused.
        var modules = new CountingModules();
        var failure = Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync($"open '{LoadProvider}'\nload + 1", modules.Options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.StartsWith($"load: cannot load '{LoadProvider}'", error.Message, StringComparison.Ordinal);
        Assert.Contains("declares `load` at line 1, column 8", error.Message, StringComparison.Ordinal);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((1, 6), (span.Start.Line, span.Start.Column));
        Assert.Equal(1, modules[LoadProvider]);
    }

    [Fact]
    public async Task RequiredLoadedModule_WithAnUnboundBareUse_CannotRun()
    {
        // The module's `X = load` is reported for the module even though nothing reads X. Module
        // content carries no locations, so it is positioned at the import site: the declaration of
        // the property whose value holds the load (ImportSite.OfProperty).
        var modules = new CountingModules();
        var source = $"M = load('{InvalidModule}')\n1";
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, modules.Options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, error.Code);
        Assert.Equal(new SourceSpan(1, 1, 1, 2), error.Span);
        Assert.Equal(new RelatedModuleLocation(InvalidModule, null, null), error.RelatedModule);
        Assert.Equal($"[while loading {InvalidModule}] " + ParameterDetector.UnboundLoadReferenceMessage, error.Message);
        Assert.Equal(1, modules[InvalidModule]);

        modules = new CountingModules();
        var opened = Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync($"open '{InvalidModule}'\n1", modules.Options));
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, Assert.Single(opened.Errors).Code);
        Assert.Equal(error.RelatedModule, Assert.Single(opened.Errors).RelatedModule);
        Assert.Equal(1, modules[InvalidModule]);
    }

    [Fact]
    public async Task DeferredUnit_ReportsItsUnreadBareLoadBeforeSelection()
    {
        var branch = $"F(0) = 42\nF(n) = {{\n  open '{ModuleA}'\n  Unread = load\n  A\n}}\n";

        // No source declares `load`, so no module of the unit can supply it: the unread invalid sibling is a verdict no
        // module can change (MOD-10), reported at its written span before the unit is selected, whichever clause the
        // program selects, with nothing fetched.
        foreach (var call in new[] { "F(0)", "F(1)" })
        {
            var modules = new CountingModules();
            var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(branch + call, modules.Options));
            var error = Assert.Single(failure.Errors);
            Assert.Equal(KatLangErrorCode.UnboundLoadReference, error.Code);
            Assert.Equal(ParameterDetector.UnboundLoadReferenceMessage, error.Message);
            var span = Assert.NotNull(error.Span);
            Assert.Equal((4, 12), (span.Start.Line, span.Start.Column));
            Assert.Equal(0, modules.Total);
        }
    }

    [Fact]
    public async Task DeferredUnit_WithAnImportedDeclaration_IsJudgedOnlyWhenSelected()
    {
        var branch = $"F(0) = 42\nF(n) = {{\n  open '{LoadProvider}'\n  n\n}}\n";

        // Never selected: the module is never fetched, so its declarations are never inspected.
        var modules = new CountingModules();
        Assert.Equal("42", Display(Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(branch + "F(0)", modules.Options))));
        Assert.Equal(0, modules.Total);

        // Selected (formerly 6): the module is fetched once and refused for its declaration,
        // through the deferred unit's EvalFailure provenance, at the branch's load site.
        modules = new CountingModules();
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(branch + "F(1)", modules.Options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.ReservedLoadBinding, error.Code);
        Assert.StartsWith($"while evaluating call to F: load: cannot load '{LoadProvider}'", error.Message, StringComparison.Ordinal);
        Assert.Contains("declares `load` at line 1, column 8", error.Message, StringComparison.Ordinal);
        var span = Assert.NotNull(error.Span);
        Assert.Equal((3, 8), (span.Start.Line, span.Start.Column));
        Assert.Equal(1, modules[LoadProvider]);

        // A bare `load` in the unit is reported before selection, with nothing fetched (MOD-10): a module that declares
        // `load` is refused when it is loaded, so it supplies nothing (selected, the unit used to report that refusal).
        modules = new CountingModules();
        var bare = $"F(0) = 42\nF(n) = {{\n  open '{LoadProvider}'\n  load + n\n}}\nF(1)";
        var early = Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(bare, modules.Options)).Errors);
        Assert.Equal(KatLangErrorCode.UnboundLoadReference, early.Code);
        var earlySpan = Assert.NotNull(early.Span);
        Assert.Equal((4, 3), (earlySpan.Start.Line, earlySpan.Start.Column));
        Assert.Equal(0, modules.Total);
    }

    // ── The low-level evaluator keeps its defensive runtime behavior ────────

    [Fact]
    public void HostBuiltAst_KeepsTheRuntimeUnknownName()
    {
        var root = new Algorithm.User(null, [], [], [], [new Expr.Resolve("load")]);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
        Assert.True(result.IsError);
        Assert.Equal("load", Assert.IsType<EvalError.UnknownName>(result.Error).Name);
    }

    [Fact]
    public void HostBuiltAst_WithABindingNamedLoad_IsNotJudged()
    {
        // The reservation is a rule about WRITTEN source, enforced where source becomes a tree.
        // A tree no parser saw keeps an ordinary binding of the spelling: the evaluator reads it,
        // and detection reports neither a declaration error nor an unbound reference.
        Algorithm.User Program() => new(null, [], [],
            [new Property("load", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]))],
            [new Expr.Binary(BinaryOp.Add, new Expr.Resolve("load"), new Expr.Num(1))]);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(Program()));
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(8), result.Value));

        var (_, diagnostics) = ParameterDetector.Detect(Program());
        Assert.Empty(diagnostics);
    }
}
