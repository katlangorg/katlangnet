using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// THE FIXED VERDICT (MOD-10; owner decision of 2026-12-12, option (b)). Before a clause that loads a module is selected,
/// the front end reports every verdict that no module of the clause can change: one that reads only written text no module
/// of the clause can change. It acquires, fetches and elaborates nothing for this, and the report is the diagnostic
/// selection gives (code, message, severity, position). Every other verdict waits for selection. C# only: Lean has no
/// deferred module form.
/// <para>Each kind's witness, beside <c>H(0) = 42</c>, is refused before anything runs and with nothing fetched by
/// <see cref="Parser.ParseAsync(string, RunOptions?)"/>, by <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>,
/// and by the asynchronous run a host operation forces onto the async twin; the forced twin evaluates a parsed tree and
/// starts only from a parse without errors, so it never starts either. The synchronous entries cannot load a module and
/// refuse a downloader before processing anything, so their witness is the EAGER TWIN, the same text with the module's
/// content written in place, which reports the same diagnostics. Each kind's control, in a form a module can change,
/// still runs to 42 unselected with nothing fetched, and is refused at selection after one fetch, differently under a
/// module that decides it.</para>
/// </summary>
public sealed class FixedVerdictTests
{
    private const string ModuleUrl = "https://katlang.org/fixed-verdicts/a.kat";
    private const string HeldUrl = "https://katlang.org/fixed-verdicts/held.kat";
    private const string NeutralModule = "public A = 1";
    private const string HeldModule = "public G(x) = {\n    public F(z) = z + x\n    0\n}";

    private sealed record Witness(string Program, DiagnosticCode Code, SourceSpan Span);

    /// <summary>
    /// The kinds, numbered as the owner decision of 2026-12-12 lists them. <c>$OPEN</c> is the clause's <c>open</c> of the
    /// module, <c>$MODULE</c> the module as one target of an <c>open</c> list, <c>$LOAD</c> a plain-value load of it, and
    /// <c>$HELD</c> a load the program itself performs (written last, so the eager twin keeps every position).
    /// </summary>
    private static readonly Dictionary<string, Witness> Witnesses = new()
    {
        ["1: a bare load"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n + load\n}\nH(0)",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(4, 9, 4, 13)),
        ["1: a bare load on the edge of a written block"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B = { public V = 1 }\n    B.load\n}\nH(0)",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(5, 7, 5, 11)),
        // The decision's example: a load value supplies no bare name.
        ["2: an undeclared name beside a value load"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp + Missing\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 11, 4, 18)),
        ["2: an undeclared name in a written list"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    F(x) = x + Missing\n    F(n)\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 16, 4, 23)),
        ["3: a property beside a written parameter"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F(x) = {\n        x = 1\n        x\n    }\n    F(n)\n}\nH(0)",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(5, 9, 5, 10)),
        ["3: a property beside the clause's binder"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n = 5\n    n\n}\nH(0)",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(4, 5, 4, 6)),
        ["4: an open of the clause's binder"] = new("H(0) = 42\nH(n) = {\n    open n, $MODULE\n    n\n}\nH(0)",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(3, 10, 3, 11)),
        ["4: an open of a written parameter"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F(x) = {\n        open x\n        1\n    }\n    F(n)\n}\nH(0)",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(5, 14, 5, 15)),
        ["4: an open of an outside declaration that needs a call"] = new("F(x) = x\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open F\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(6, 14, 6, 15)),
        ["5: a step into a private member"] = new("L = {\n    P = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open L.P\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(9, 14, 9, 17)),
        ["5: a step into a branch-only member"] = new("F(0) = 0\nF(n) = {\n    public Box = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open F.Box\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(10, 14, 10, 19)),
        ["6: two written providers"] = new("A1 = { public X = 1 }\nB1 = { public X = 2 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    C = {\n        open A1, B1\n        X\n    }\n    C\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(8, 9, 8, 10)),
        ["7: a callee forwarded as a row"] = new("F(x) = x * 2\nH(0) = 42\nH(n) = {\n    $OPEN\n    F\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6)),
        ["7: a callee forwarded into a written list"] = new("F(x) = x * 2\nH(0) = 42\nH(n) = {\n    $OPEN\n    G(y) = F\n    G(n)\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 12, 5, 13)),
        ["7: a clause family forwarded by name"] = new("S(1) = 1\nS(-1) = -1\nH(0) = 42\nH(n) = {\n    $OPEN\n    G(y) = S\n    G(n)\n}\nH(0)",
            DiagnosticCode.UnforwardableCallable, new SourceSpan(6, 12, 6, 13)),
        ["7: a clause family lifted into a formula"] = new("S(1) = 1\nS(-1) = -1\nH(0) = 42\nH(n) = {\n    $OPEN\n    T = S + 1\n    T(n)\n}\nH(0)",
            DiagnosticCode.UnliftableClauseFamily, new SourceSpan(6, 9, 6, 10)),
        ["8: a never-passing path through a module the program loads"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    E.G.F(n)\n}\nH(0)\nE = $HELD",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 13)),
        ["8: through a reference to a module the program loads"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    R.F(n)\n}\nH(0)\nR = E.G\nE = $HELD",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 11)),
    };

    public static TheoryData<string> WitnessNames => [.. Witnesses.Keys];

    private sealed record Control(string Program, DiagnosticCode Code, SourceSpan Span, string DecidingModule, string Decided, string RefusingModule = NeutralModule);

    /// <summary>
    /// The same kinds in forms a module of the clause can change. Each is refused at selection under its refusing module
    /// (<see cref="NeutralModule"/> unless it names another) with the kind's code at the given position, and gives
    /// <c>Decided</c> (a value, or another refusal's code) under the module that decides it. <c>$CALL</c> is the last row.
    /// </summary>
    private static readonly Dictionary<string, Control> Controls = new()
    {
        // `M.load` falls back to a bare load only if the module supplies M.
        ["1: a load fallback whose head the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    M.load\n}\n$CALL",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(4, 7, 4, 11), NeutralModule, nameof(KatLangErrorCode.UndeclaredIdentifier), "public M = { public B = 1 }"),
        ["2: an undeclared name the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n + Missing\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 16), "public Missing = 1", "2"),
        ["3: a property beside an inferred parameter the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F = {\n        B = {\n            y = 1\n            y\n        }\n        y + B\n    }\n    n\n}\n$CALL",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(6, 13, 6, 14), "public y = 1", "1"),
        ["4: an open of a declaration whose inferred list the module may empty"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    T = {\n        public V = y\n        y\n    }\n    B = {\n        open T\n        V\n    }\n    B\n}\n$CALL",
            DiagnosticCode.IllegalInOpen, new SourceSpan(9, 14, 9, 15), "public y = 1", "1"),
        ["4: the module may remove an inferred binding of the open head"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B = { open X\n        X }\n    n\n}\n$CALL",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(4, 16, 4, 17), "public X = 2", nameof(KatLangErrorCode.UnresolvedOpenTarget)),
        ["5: a step through a load value"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    B = {\n        open Tmp.P\n        1\n    }\n    B\n}\n$CALL",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(5, 14, 5, 19), "public P = { public V = 5 }", "1"),
        // The module's open level is nearer than the written one, so it may provide X first.
        ["6: two written providers farther out than the module"] = new("A1 = { public X = 1 }\nB1 = { public X = 2 }\nH(0) = 42\nH(n) = {\n    C = {\n        open A1, B1\n        D = {\n            $OPEN\n            X\n        }\n        D\n    }\n    C\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(9, 13, 9, 14), "public X = 3", "3"),
        ["7: a callee whose inferred list the module may empty"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    G = y * 2\n    G\n}\n$CALL",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6), "public y = 3", "6"),
        ["8: a path through the clause's own load value"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp.G.F(n)\n}\n$CALL",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 15), "public G = {\n    public F(z) = z + 1\n    0\n}", "2", HeldModule),
    };

    public static TheoryData<string> ControlNames => [.. Controls.Keys];

    /// <summary>The program with a module reference, and its eager twin with <paramref name="module"/> written in place.</summary>
    private static (string Deferred, string Eager) Forms(string program, string module = NeutralModule) => (
        program.Replace("$OPEN", "open '" + ModuleUrl + "'", StringComparison.Ordinal)
            .Replace("$MODULE", "'" + ModuleUrl + "'", StringComparison.Ordinal)
            .Replace("$LOAD", "load('" + ModuleUrl + "')", StringComparison.Ordinal)
            .Replace("$HELD", "load('" + HeldUrl + "')", StringComparison.Ordinal),
        program.Replace("$OPEN", "open { " + module + " }", StringComparison.Ordinal)
            .Replace("$MODULE", "{ " + module + " }", StringComparison.Ordinal)
            .Replace("$LOAD", "{ " + module + " }", StringComparison.Ordinal)
            .Replace("$HELD", "{\n" + HeldModule + "\n}", StringComparison.Ordinal));

    /// <summary>A downloader that serves <paramref name="module"/> for the clause's module and records every fetch.</summary>
    private static RunOptions Serving(List<string> fetched, string module = NeutralModule, bool forceAsyncTwin = false) => new()
    {
        DownloadCode = (url, _) =>
        {
            lock (fetched) fetched.Add(url);
            return ValueTask.FromResult(url == HeldUrl ? HeldModule : module);
        },
        // An asynchronous host operation the program never calls: it forces the run onto the async twin.
        HostOperations = forceAsyncTwin
            ? HostOperations.Create(HostOperation.CreateAsync("unused", (_, _) => throw new InvalidOperationException("never called")))
            : null,
    };

    private static (KatLangErrorCode Code, SourceSpan? Span, string Message)[] Reports(IEnumerable<Diagnostic> diagnostics)
        => [.. diagnostics.Select(static diagnostic => (Enum.Parse<KatLangErrorCode>(diagnostic.Code.ToString()), diagnostic.Span, diagnostic.Message))];

    private static (KatLangErrorCode Code, SourceSpan? Span, string Message)[] Reports(IEnumerable<KatLangError> errors)
        => [.. errors.Select(static error => (error.Code, error.Span, error.Message))];

    [Theory]
    [MemberData(nameof(WitnessNames))]
    public async Task Witness_IsRefusedBeforeSelection_WithWhatTheEagerTwinReports(string name)
    {
        var witness = Witnesses[name];
        var (deferred, eager) = Forms(witness.Program);
        var held = witness.Program.Contains("$HELD", StringComparison.Ordinal) ? 1 : 0;
        var fetched = new List<string>();

        var twin = Parser.Parse(eager);
        var first = Assert.Single(twin.Diagnostics);
        Assert.Equal((witness.Code, witness.Span, DiagnosticSeverity.Error), (first.Code, first.Span, first.Severity));

        var parsed = await Parser.ParseAsync(deferred, Serving(fetched));
        Assert.Equal(twin.Diagnostics, parsed.Diagnostics);
        Assert.NotNull(SemanticModelBuilder.Build(parsed));
        var expected = Reports(twin.Diagnostics);
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, Serving(fetched))).Errors));
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync(deferred, Serving(fetched, forceAsyncTwin: true))).Errors));
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors));

        Assert.Throws<InvalidOperationException>(() => KatLangEngine.Run(deferred, Serving(fetched)));
        Assert.Throws<InvalidOperationException>(() => Parser.Parse(deferred, Serving(fetched)));
        // Nothing is fetched for the clause; a module the program loads itself is fetched once per parse, as always.
        Assert.Equal(Enumerable.Repeat(HeldUrl, 3 * held), fetched);
    }

    [Theory]
    [MemberData(nameof(ControlNames))]
    public async Task Control_AModuleCanChange_WaitsForSelection(string name)
    {
        var control = Controls[name];
        var (unselected, _) = Forms(control.Program.Replace("$CALL", "H(0)", StringComparison.Ordinal));
        var (selected, _) = Forms(control.Program.Replace("$CALL", "H(1)", StringComparison.Ordinal));
        var fetched = new List<string>();

        var parsed = await Parser.ParseAsync(unselected, Serving(fetched));
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(unselected, Serving(fetched))).ToDisplayString());
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(unselected, Serving(fetched, forceAsyncTwin: true))).ToDisplayString());
        var (twin, budget) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(parsed.Root),
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal("42", SixRouteAgreement.Neutral(twin.Value.Value));
        Assert.Empty(fetched);

        var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(selected, Serving(fetched, control.RefusingModule))).Errors);
        Assert.Equal((Enum.Parse<KatLangErrorCode>(control.Code.ToString()), control.Span), (refusal.Code, refusal.Span));
        Assert.StartsWith("while evaluating call to H: ", refusal.Message, StringComparison.Ordinal);
        Assert.Equal([ModuleUrl], fetched);

        fetched.Clear();
        var selectedTree = await Parser.ParseAsync(selected, Serving(fetched, control.RefusingModule));
        Assert.Empty(selectedTree.Diagnostics);
        var (atSelection, _) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(selectedTree.Root),
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(atSelection.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(atSelection.Error.UnwrapContext());
        Assert.Equal((control.Code, control.Span), (failure.Primary.Code, failure.Primary.Span));
        Assert.Equal([ModuleUrl], fetched);

        fetched.Clear();
        var decided = await KatLangEngine.RunAsync(selected, Serving(fetched, control.DecidingModule));
        Assert.Equal(control.Decided, decided is RunResult.Success success
            ? success.ToDisplayString()
            : Assert.Single(Assert.IsType<RunResult.EvalFailure>(decided).Errors).Code.ToString());
        Assert.Equal([ModuleUrl], fetched);
    }

    [Theory]
    [InlineData("", "open Q, $MODULE\nn", KatLangErrorCode.UnresolvedOpenTarget)]
    [InlineData("", "open M.P, $MODULE\nn", KatLangErrorCode.UnresolvedOpenTarget)]
    [InlineData("L = { public X = 1 }\n", "open L.Nope, $MODULE\nn", KatLangErrorCode.UnresolvedOpenTarget)]
    [InlineData("", "$OPEN\nA(x) = x\nA", KatLangErrorCode.UnforwardableParameter)]
    [InlineData("", "$OPEN\nF(0) = 1\nF(1) = 2\nW(x) = F\nn", KatLangErrorCode.UnforwardableCallable)]
    [InlineData("", "$OPEN\nF(0) = 1\nF(1) = 2\nW = F + 1\nn", KatLangErrorCode.UnliftableClauseFamily)]
    [InlineData("", "$OPEN\ncount", KatLangErrorCode.UnforwardableParameter)]
    [InlineData("open L\nL = { public G(x) = x }\nR = G\n", "$OPEN\nR", KatLangErrorCode.UnforwardableParameter)]
    [InlineData("", "open count, $MODULE\nn", KatLangErrorCode.IllegalInOpen)]
    [InlineData("", "B = { $OPEN\n5 }\nn + Missing", KatLangErrorCode.UndeclaredIdentifier)]
    public async Task WithoutTheWrittenEvidence_TheVerdictWaits(string prefix, string body, KatLangErrorCode expected)
    {
        var (program, _) = Forms(prefix + "H(0) = 42\nH(n) = {\n" + body + "\n}\n");
        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(program + "H(0)", Serving(fetched))).Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program + "H(0)", Serving(fetched))).ToDisplayString());
        Assert.Empty(fetched);
        var selected = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(program + "H(1)", Serving(fetched)));
        Assert.Equal(expected, Assert.Single(selected.Errors).Code);
        Assert.Equal([ModuleUrl], fetched);
    }

    [Fact]
    public void SharedHostBody_DoesNotSupplyUniqueWrittenEvidence()
    {
        var shared = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var body = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("B", shared)], []);
        Assert.Null(FixedVerdicts.Inspect(body, default));
        Assert.NotNull(FixedVerdicts.Inspect(body with { Properties = [new Property("A", shared)] }, default));
    }

    [Fact]
    public async Task Materialization_DoesNotRejudgeAnInnerClausesWaitingVerdicts()
    {
        var (program, _) = Forms("H(0) = 42\nH(n) = { $OPEN\nR = {\nF(0) = 0\nF(k) = { $OPEN\nQ = 5\nQ + k }\nQ + F(1) }\nR(1,2) }\nH(1)");
        var fetched = new List<string>();
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(program, Serving(fetched)));
        Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(failure.Errors).Code);
        Assert.Equal([ModuleUrl], fetched);

        // A module the outer clause opens may supply Missing. Even when it does not, the inner
        // clause must still be selected before its own module and its remaining errors are due.
        (program, _) = Forms("H(0) = 42\nH(n) = { $OPEN\nF(0) = 7\nF(k) = { D = $HELD\nMissing + k }\nF(0) }\nH(1)");
        fetched.Clear();
        Assert.Equal("7", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program, Serving(fetched))).ToDisplayString());
        Assert.Equal([ModuleUrl], fetched);
    }

    /// <summary>
    /// SEVERAL FIXED ERRORS OF ONE CLAUSE are reported in the order the passes give the same clause without its load: each
    /// pass reports its fixed verdicts as it walks the clause's provisional text. The four below come from three passes,
    /// so they follow the pass order, not the source order. Under an <c>open</c>, the undeclared name waits (the module may
    /// supply it) and the others keep their order: the eager twin under a module that supplies the name reports exactly
    /// those.
    /// </summary>
    [Fact]
    public async Task SeveralFixedErrors_FollowThePassOrderOfTheClauseWithoutItsLoad()
    {
        const string program = "F(x) = x * 2\nL = {\n    P = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $CLAUSE\n    n = 5\n    B = {\n        open L.P\n        1\n    }\n    F + Missing + load + B\n}\nH(0)";
        var fetched = new List<string>();
        (DiagnosticCode, SourceSpan?)[] fixedErrors =
        [
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(14, 9, 14, 16)),
            (DiagnosticCode.UnboundLoadReference, new SourceSpan(14, 19, 14, 23)),
            (DiagnosticCode.ParameterPropertyCollision, new SourceSpan(9, 5, 9, 6)),
            (DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(11, 14, 11, 17)),
        ];

        var (loading, eager) = Forms(program.Replace("$CLAUSE", "Tmp = $LOAD", StringComparison.Ordinal));
        var parsed = await Parser.ParseAsync(loading, Serving(fetched));
        Assert.Equal(fixedErrors, parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(loading, Serving(fetched))).Errors));

        var (opening, _) = Forms(program.Replace("$CLAUSE", "$OPEN", StringComparison.Ordinal));
        var (_, supplied) = Forms(program.Replace("$CLAUSE", "$OPEN", StringComparison.Ordinal), "public Missing = 1");
        var waiting = await Parser.ParseAsync(opening, Serving(fetched));
        Assert.Equal(fixedErrors[1..], waiting.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(supplied).Diagnostics, waiting.Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// Fixed errors of several clauses of one program follow the same pass order: the name pass reports both clauses' names
    /// before the signature pass reports the second clause's collision.
    /// </summary>
    [Fact]
    public async Task FixedErrorsOfSeveralClauses_FollowThePassOrder()
    {
        var (deferred, eager) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    n + Missing\n}\nK(0) = 7\nK(m) = {\n    Tmp = $LOAD\n    m = 1\n    m + Other\n}\nH(0) + K(0)");
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(deferred, Serving(fetched));
        (DiagnosticCode, SourceSpan?)[] expected =
        [
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 16)),
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(10, 9, 10, 14)),
            (DiagnosticCode.ParameterPropertyCollision, new SourceSpan(9, 5, 9, 6)),
        ];
        Assert.Equal(expected, parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// A MODULE CANNOT CHANGE A FIXED VERDICT. Each witness is written with modules that supply its own names in every form
    /// a module can give them (a value, a function, a value with an inferred parameter, a literal clause, a block, a block
    /// with the member a path selects), and the eager twin under each still reports the witness's diagnostic, at its
    /// position. The search is the corpus replay's module search (MOD-10's measurement) on the witnesses.
    /// </summary>
    [Theory]
    [MemberData(nameof(WitnessNames))]
    public void Witness_NoModuleChangesTheVerdict(string name)
    {
        var witness = Witnesses[name];
        var (_, neutral) = Forms(witness.Program);
        var verdict = Assert.Single(Parser.Parse(neutral).Diagnostics);
        var names = System.Text.RegularExpressions.Regex.Matches(witness.Program, "[A-Za-z_][A-Za-z0-9_]*")
            .Select(static match => match.Value)
            .Where(static identifier => identifier is not ("open" or "load" or "public"))
            .Distinct(StringComparer.Ordinal)
            .ToList();
        var modules = names.SelectMany(static identifier => new[]
        {
            $"public {identifier} = 1", $"public {identifier}(q) = q", $"public {identifier} = q + 1", $"public {identifier}(0) = 1",
            $"public {identifier} = {{ public V = 1 }}",
        }).Concat(System.Text.RegularExpressions.Regex.Matches(witness.Program, @"([A-Za-z_]\w*)\.([A-Za-z_]\w*)")
            .SelectMany(static match => new[]
            {
                $"public {match.Groups[1].Value} = {{ public {match.Groups[2].Value} = 1 }}",
                $"public {match.Groups[1].Value} = {{ public {match.Groups[2].Value}(q) = q }}",
            }));

        foreach (var module in modules)
        {
            var (_, eager) = Forms(witness.Program, module);
            Assert.Contains(verdict, Parser.Parse(eager).Diagnostics);
        }
    }

    /// <summary>
    /// A CHECK THAT WAITS ON A MISS. The closed-body check of a body with a dot edge whose miss only implicit-argument
    /// resolution decides (M4★) waits for that decision, which resolution makes once it has processed every body: for a
    /// loading clause's provisional text, at the selection. A miss decided certain adds the edge's fallback name and nothing
    /// else, so every other name is reported before selection, at the place and with the wording the eager twin gives it;
    /// the fallback name waits with the edge, also where it occurs on its own (`R`), although no module could supply it.
    /// </summary>
    [Fact]
    public async Task ACheckThatWaitsOnAMiss_ReportsItsOtherNamesBeforeSelection()
    {
        var fetched = new List<string>();
        var (single, singleTwin) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Box.R\n}\nH(0)");
        var parsed = await Parser.ParseAsync(single, Serving(fetched));
        Assert.Equal(Parser.Parse(singleTwin).Diagnostics, parsed.Diagnostics);
        var box = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 5, 4, 8)), (box.Code, box.Span));

        var (both, bothTwin) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Box.R + R\n}\nH(0)");
        var twin = Parser.Parse(bothTwin).Diagnostics;
        Assert.Equal([new SourceSpan(4, 5, 4, 8), new SourceSpan(4, 13, 4, 14)], twin.Select(static diagnostic => diagnostic.Span));
        Assert.Equal(twin.Take(1), (await Parser.ParseAsync(both, Serving(fetched))).Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// A LOADING CLAUSE IN A MODULE THE PROGRAM LOADS is judged before its selection too, at the program's import site
    /// (module text has no positions of its own), as its eager twin is. A name the rows do not show at a position carries no
    /// edge, so it is fixed only when every edge it is the certain fallback of has a receiver the written text fixes:
    /// <c>S.X</c> on the clause's own load value waits for the module, and <c>Missing</c> is refused before selection.
    /// </summary>
    [Fact]
    public async Task ALoadingClauseInALoadedModule_IsJudgedAtTheImportSite()
    {
        const string outer = "https://katlang.org/fixed-verdicts/outer.kat";
        const string program = "O = load('" + outer + "')\nO.F(1)";
        static RunOptions Modules(List<string> fetched, string row, bool eager = false) => new()
        {
            DownloadCode = (url, _) =>
            {
                lock (fetched) fetched.Add(url);
                var load = eager ? "{ " + NeutralModule.Replace("A", "X", StringComparison.Ordinal) + " }" : "load('" + ModuleUrl + "')";
                return ValueTask.FromResult(url == outer
                    ? "public F(0) = 0\npublic F(k) = {\n    S = " + load + "\n    " + row + "\n}"
                    : NeutralModule.Replace("A", "X", StringComparison.Ordinal));
            },
        };

        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(program, Modules(fetched, "S.X + k * 0"))).Diagnostics);
        Assert.Equal([outer], fetched);
        fetched.Clear();
        Assert.Equal("1", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program, Modules(fetched, "S.X + k * 0"))).ToDisplayString());
        Assert.Equal([outer, ModuleUrl], fetched);

        fetched.Clear();
        var refused = await Parser.ParseAsync(program, Modules(fetched, "Missing + k"));
        var diagnostic = Assert.Single(refused.Diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, new SourceSpan(1, 1, 1, 2)), (diagnostic.Code, diagnostic.Span));
        Assert.Equal([outer], fetched);
        Assert.Equal((await Parser.ParseAsync(program, Modules([], "Missing + k", eager: true))).Diagnostics, refused.Diagnostics);
    }
}
