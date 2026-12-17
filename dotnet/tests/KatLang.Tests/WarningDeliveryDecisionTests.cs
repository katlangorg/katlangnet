using System.Collections.Concurrent;
using System.Reflection;

namespace KatLang.Tests;

/// <summary>
/// THE WARNING DELIVERY CONTRACT (option C, owner decision 2026-11-28:
/// <c>docs/design/warning-delivery-owner-decision-brief-2026-11.md</c>; host statement
/// <c>docs/dotnet.md</c> § Warnings). KatLang delivers a warning as a returned diagnostic of
/// the PARSE only: no result field, event or callback. These tests pin where it is created, where it
/// travels and where it is dropped, over deterministic in-memory modules: an eager import, a selected
/// deferred load, an untaken branch, repeated, failed and cancelled materializations, and a warning beside
/// a later error. Public outcomes define the portable contract. The internal assertions explain how the C# loader produces them.
/// Sections 1 to 4 use Q-49's <see cref="DiagnosticCode.UnreachableClauseAfterCatchAll"/>; section 5 repeats the
/// deciding routes for VAR-06's <see cref="DiagnosticCode.DeconstructionCountMismatch"/>, which the same
/// code-independent delivery carries.
///
/// <para>What they establish: the root parse's bounded list (<see cref="ParseResult.Diagnostics"/>) is the
/// structured warning surface, for written source and eager loads; a successfully cached module's warning enters it at its first load site, with the
/// <c>[while loading url]</c> prefix and its code and severity unchanged; no <see cref="RunResult"/> variant
/// carries a warning; a deferred materialization reports a selected module's warning into its OWN list,
/// which a published attempt drops and a failed attempt keeps inside its internal error, where the public
/// message omits it (the contract's deliberate limit: such a module's warnings are reported nowhere); and
/// once an attempt successfully caches a module, a later attempt
/// that splices it from the cache never sees its warning again. Host-only: Lean has no parser, no modules
/// and no diagnostics.</para>
/// </summary>
public class WarningDeliveryDecisionTests
{
    private const string Library = "https://katlang.org/q49-delivery/describe.kat";
    private const string Auxiliary = "https://katlang.org/q49-delivery/aux.kat";
    private const string Broken = "https://katlang.org/q49-delivery/broken.kat";
    private const string Nesting = "https://katlang.org/q49-delivery/nesting.kat";
    private const string Missing = "https://katlang.org/q49-delivery/missing.kat";
    private const string Counted = "https://katlang.org/q49-delivery/counted.kat";

    /// <summary>The catch-all on the module's line 1 shadows its line-2 clause.</summary>
    private const string LibrarySource = "public Describe(x) = 'any'\npublic Describe(0) = 'zero'\n";

    private const string LoadLibrary = $"load('{Library}')";
    private const string LoadAuxiliary = $"load('{Auxiliary}')";

    private const string Shadowed =
        "This clause is unreachable because the earlier 'Describe(x)' clause on line 1 matches every argument.";

    private const string LibraryWarning = $"[while loading {Library}] {Shadowed}";

    private const DiagnosticCode Unreachable = DiagnosticCode.UnreachableClauseAfterCatchAll;

    private static readonly TimeSpan HangGuard = TimeSpan.FromSeconds(30);

    /// <summary>The root loads the library eagerly, at line 1, column 7.</summary>
    private const string EagerProgram = $"Lib = {LoadLibrary}\nLib.Describe(0)";

    /// <summary>A family whose second branch loads the library on demand (line 3, column 11).</summary>
    private const string DeferredFamily = $"Pick(0) = 'none'\nPick(k) = {{\n    Lib = {LoadLibrary}\n    Lib.Describe(0)\n}}\n";

    /// <summary>
    /// The branch loads the library (line 3), then the auxiliary module (line 4, column 11). Both branches
    /// write two output rows (Q-48).
    /// </summary>
    private const string TwoModuleProgram =
        $"Pick(0) = 'none', 0\nPick(k) = {{\n    Lib = {LoadLibrary}\n    Aux = {LoadAuxiliary}\n    Lib.Describe(0), Aux.V\n}}\nPick(1)";

    private static readonly SourceSpan EagerLoadSite = new(1, 7, 1, 7 + LoadLibrary.Length);
    private static readonly SourceSpan BranchLoadSite = new(3, 11, 3, 11 + LoadLibrary.Length);

    /// <summary>
    /// Deterministic in-memory modules with per-address call counts. <see cref="OnAuxiliary"/> sees the
    /// auxiliary module's 1-based call number before it is served, so a test can fail or block one call.
    /// </summary>
    private sealed class Modules
    {
        private readonly ConcurrentDictionary<string, int> _calls = new(StringComparer.Ordinal);

        public Action<int, CancellationToken>? OnAuxiliary { get; init; }

        public int this[string url] => _calls.TryGetValue(url, out var calls) ? calls : 0;

        public RunOptions Options => new() { DownloadCode = Download };

        public RunOptions WithEvaluationToken(CancellationToken token)
            => new() { DownloadCode = Download, EvaluationCancellationToken = token };

        private ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            var call = _calls.AddOrUpdate(url, 1, static (_, calls) => calls + 1);
            switch (url)
            {
                case Library:
                    return ValueTask.FromResult(LibrarySource);
                case Auxiliary:
                    try
                    {
                        OnAuxiliary?.Invoke(call, cancellationToken);
                    }
                    catch (Exception error) when (error is not OperationCanceledException)
                    {
                        return ValueTask.FromException<string>(error);
                    }

                    return ValueTask.FromResult("public V = 7");
                case Counted:
                    // The assignment on the module's line 2 supplies one item for two targets.
                    return ValueTask.FromResult("public V = 7\nx, y = 1\n");
                case Broken:
                    // The shadowed clause, then a stray closer: the module's own parse fails.
                    return ValueTask.FromResult(LibrarySource + ")\n");
                case Nesting:
                    // The shadowed clause, then a nested load that cannot be fetched.
                    return ValueTask.FromResult(LibrarySource + $"public Inner = load('{Missing}')\n");
                default:
                    return ValueTask.FromException<string>(new InvalidOperationException($"no module at '{url}' in this test"));
            }
        }
    }

    private static DeferredModuleRegion Region(Algorithm root, string family, int branch)
    {
        var conditional = Assert.IsType<Algorithm.Conditional>(root.Properties.Single(property => property.Name == family).Value);
        var region = conditional.Branches[branch].Body.DeferredRegion;
        Assert.NotNull(region);
        return region;
    }

    private static EvalError.ModuleRegionMaterializationFailed MaterializationFailure(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(error);
    }

    private static void AssertLibraryValueAndSeven(EvalResult<Result> evaluated)
    {
        Assert.False(evaluated.IsError, evaluated.IsError ? evaluated.Error.ToString() : "");
        var rows = Assert.IsType<Result.SequenceValue>(evaluated.Value);
        Assert.Equal([new Result.Str("any"), new Result.Atom(7)], rows.Items);
    }

    // ── 1. The result surface ───────────────────────────────────────────────

    [Fact]
    public void NoRunResultVariant_ExposesADiagnosticList_AndAPublicErrorHasNoSeverity()
    {
        Type[] variants =
        [
            typeof(RunResult), typeof(RunResult.Success), typeof(RunResult.NoProgramOutput),
            typeof(RunResult.ParseFailure), typeof(RunResult.EvalFailure),
        ];
        foreach (var variant in variants)
        {
            foreach (var property in variant.GetProperties(BindingFlags.Public | BindingFlags.Instance))
            {
                Assert.False(
                    typeof(IEnumerable<Diagnostic>).IsAssignableFrom(property.PropertyType),
                    $"{variant.Name}.{property.Name} is a diagnostic list");
            }
        }

        // A failure's KatLangError list is the only diagnostic channel of a result, and it cannot say
        // whether an entry is a warning: the warning's own projection keeps code and position only.
        Assert.Null(typeof(KatLangError).GetProperty("Severity"));
        var projected = KatLangError.FromDiagnostic(
            new Diagnostic(Shadowed, DiagnosticSeverity.Warning, new SourceSpan(2, 1, 2, 12)) { Code = Unreachable });
        Assert.Equal(KatLangErrorCode.UnreachableClauseAfterCatchAll, projected.Code);
        Assert.Equal($"[2:1] {Shadowed}", projected.ToString());
    }

    [Fact]
    public async Task WarningOnlySource_RunsToSuccessOrNoOutput_AndNeitherCarriesTheWarning()
    {
        const string definitions = "Describe(x) = 'any'\nDescribe(0) = 'zero'\n";
        var warning = Assert.Single(Parser.Parse(definitions + "Describe(0)").Diagnostics);
        Assert.Equal(DiagnosticSeverity.Warning, warning.Severity);
        Assert.Equal(Unreachable, Assert.Single(Parser.Parse(definitions).Diagnostics).Code);

        foreach (var run in new[] { KatLangEngine.Run(definitions + "Describe(0)"), await KatLangEngine.RunAsync(definitions + "Describe(0)") })
            Assert.Equal(new Result.Str("any"), Assert.IsType<RunResult.Success>(run).Value);

        foreach (var run in new[] { KatLangEngine.Run(definitions), await KatLangEngine.RunAsync(definitions) })
            Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, Assert.IsType<RunResult.NoProgramOutput>(run).Message);
    }

    // ── 2. An eager import ──────────────────────────────────────────────────

    [Fact]
    public async Task EagerImport_ParseListHoldsTheWarningAtTheLoadSite_AndTheRunCarriesNone()
    {
        var modules = new Modules();

        var parsed = await Parser.ParseAsync(EagerProgram, modules.Options);

        var warning = Assert.Single(parsed.Diagnostics);
        Assert.False(parsed.HasErrors);
        Assert.Equal(DiagnosticSeverity.Warning, warning.Severity);
        Assert.Equal(Unreachable, warning.Code);
        // Provenance: the load call this document wrote; the line the message names is the module's.
        Assert.Equal(LibraryWarning, warning.Message);
        Assert.Equal(EagerLoadSite, warning.Span);
        Assert.Equal($"[1:7] {LibraryWarning}", KatLangError.FromDiagnostic(warning).ToString());
        Assert.Equal(1, modules[Library]);

        // The engine parses the source again, so it downloads the module again, and returns a plain success.
        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(EagerProgram, modules.Options));
        Assert.Equal(new Result.Str("any"), run.Value);
        Assert.Null(run.PropertyObservations);
        Assert.Equal(2, modules[Library]);
    }

    [Fact]
    public async Task EagerModuleWarning_FollowsTheRootsOwnParseErrors_AndTheFailureDropsIt()
    {
        // The root's parse reports first; the module's warning is reported when the load is elaborated.
        var source = $"Lib = {LoadLibrary}\nA = 1\nA = 2\nLib.Describe(0)";
        var modules = new Modules();

        var parsed = await Parser.ParseAsync(source, modules.Options);

        Assert.Equal(
            [(DiagnosticCode.DuplicateProperty, DiagnosticSeverity.Error), (Unreachable, DiagnosticSeverity.Warning)],
            parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Severity)));
        Assert.Equal(3, parsed.Diagnostics[0].Span!.Value.Start.Line);
        Assert.Equal(EagerLoadSite, parsed.Diagnostics[1].Span);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, modules.Options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.DuplicateProperty, error.Code);
        Assert.Equal(KatLangError.FromDiagnostic(parsed.Diagnostics[0]).ToString(), error.ToString());
    }

    [Fact]
    public async Task ModuleWarning_SurvivesALaterNestedLoadError_ButNotTheModulesOwnSyntaxError()
    {
        var modules = new Modules();
        var loadNesting = $"load('{Nesting}')";
        var nesting = await Parser.ParseAsync($"Lib = {loadNesting}\nLib.Describe(0)", modules.Options);

        // The warning is forwarded when the module's parse succeeds; the nested load fails afterwards,
        // at the same import site.
        Assert.Equal(
            [(Unreachable, DiagnosticSeverity.Warning), (DiagnosticCode.LoadFetchFailed, DiagnosticSeverity.Error)],
            nesting.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Severity)));
        var site = new SourceSpan(1, 7, 1, 7 + loadNesting.Length);
        Assert.All(nesting.Diagnostics, diagnostic => Assert.Equal(site, diagnostic.Span));
        Assert.Equal($"[while loading {Nesting}] {Shadowed}", nesting.Diagnostics[0].Message);
        var failure = Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync($"Lib = {loadNesting}\nLib.Describe(0)", modules.Options));
        Assert.Equal(KatLangErrorCode.LoadFetchFailed, Assert.Single(failure.Errors).Code);

        // A module whose own parse fails is summarized as one InvalidLoadedSource: its warning is dropped
        // with the rest of its parse.
        var broken = await Parser.ParseAsync($"Lib = load('{Broken}')\nLib.Describe(0)", modules.Options);
        var invalid = Assert.Single(broken.Diagnostics);
        Assert.Equal(DiagnosticCode.InvalidLoadedSource, invalid.Code);
        Assert.Equal(DiagnosticSeverity.Error, invalid.Severity);
    }

    // ── 3. Deferred loads: selected, untaken, repeated ──────────────────────

    [Fact]
    public async Task SelectedDeferredLoad_ParseSeesNoModule_AndThePublishedAttemptReportsNothing()
    {
        var modules = new Modules();
        var source = DeferredFamily + "Pick(1)";

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal(0, modules[Library]);
        var region = Region(parsed.Root, "Pick", 1);

        var evaluated = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));

        Assert.False(evaluated.IsError, evaluated.IsError ? evaluated.Error.ToString() : "");
        Assert.Equal(new Result.Str("any"), evaluated.Value);
        Assert.True(region.IsMaterialized);
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal(1, modules[Library]);
        // The published parse list is a snapshot: the attempt's own list was never added to it.
        Assert.Empty(parsed.Diagnostics);

        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options));
        Assert.Equal(new Result.Str("any"), run.Value);
        Assert.Equal(2, modules[Library]);
    }

    [Fact]
    public async Task UntakenBranch_NeverFetchesItsModule()
    {
        var modules = new Modules();
        var source = DeferredFamily + "Pick(0)";

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);
        var region = Region(parsed.Root, "Pick", 1);
        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options));
        var evaluated = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));

        Assert.Empty(parsed.Diagnostics);
        Assert.Equal(new Result.Str("none"), run.Value);
        Assert.Equal(new Result.Str("none"), evaluated.Value);
        Assert.Equal(0, region.MaterializationAttempts);
        Assert.Equal(0, modules[Library]);
    }

    [Fact]
    public async Task ABranchsOwnShadowedClauses_AreWarnedByTheParse_WhetherOrNotItIsSelected()
    {
        // Deferral concerns the branch's MODULES only: its written body is part of the root's parse.
        var source = $"Pick(0) = 'none'\nPick(k) = {{\n    Lib = {LoadLibrary}\n    G(x) = 'g'\n    G(0) = 'zero'\n    Lib.Describe(G(0))\n}}\nPick(0)";
        var modules = new Modules();

        var parsed = await Parser.ParseAsync(source, modules.Options);

        var warning = Assert.Single(parsed.Diagnostics);
        Assert.Equal(Unreachable, warning.Code);
        Assert.Equal(new SourceSpan(5, 5, 5, 9), warning.Span);
        Assert.Equal("This clause is unreachable because the earlier 'G(x)' clause on line 4 matches every argument.", warning.Message);
        Assert.Equal(0, modules[Library]);
        Assert.Equal(new Result.Str("none"), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options)).Value);
    }

    [Fact]
    public async Task RepeatedSelections_PublishEachRegionOnce_AndTwoRegionsShareOneFetch()
    {
        var modules = new Modules();
        var source = $"P(0) = 0\nP(k) = {{\n    Lib = {LoadLibrary}\n    Lib.Describe(0)\n}}\n"
            + $"Q(0) = 0\nQ(k) = {{\n    Lib = {LoadLibrary}\n    Lib.Describe(1)\n}}\nP(1), Q(1), P(2)";

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);
        Assert.Empty(parsed.Diagnostics);
        var p = Region(parsed.Root, "P", 1);
        var q = Region(parsed.Root, "Q", 1);

        var evaluated = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));

        Assert.False(evaluated.IsError, evaluated.IsError ? evaluated.Error.ToString() : "");
        var rows = Assert.IsType<Result.SequenceValue>(evaluated.Value);
        Assert.Equal([new Result.Str("any"), new Result.Str("any"), new Result.Str("any")], rows.Items);
        // The second selection of P is served by its published body; Q's attempt splices the module that
        // P's attempt fetched, so only P's attempt ever parsed the module and saw its warning.
        Assert.Equal(1, p.MaterializationAttempts);
        Assert.Equal(1, q.MaterializationAttempts);
        Assert.Equal(1, p.Loader.CachedModuleCount);
        Assert.Equal(1, modules[Library]);
        Assert.Empty(parsed.Diagnostics);

        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options));
        Assert.Equal(rows.Items, Assert.IsType<Result.SequenceValue>(run.Value).Items);
        Assert.Equal(2, modules[Library]);
    }

    [Fact]
    public async Task AModuleLoadedEagerlyAndByABranch_IsWarnedOnceAtTheEagerSite()
    {
        var modules = new Modules();
        var source = $"Lib = {LoadLibrary}\nPick(0) = 'none'\nPick(k) = {{\n    Again = {LoadLibrary}\n    Again.Describe(0)\n}}\nLib.Describe(0), Pick(1)";

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);

        var warning = Assert.Single(parsed.Diagnostics);
        Assert.Equal(EagerLoadSite, warning.Span);
        Assert.Equal(LibraryWarning, warning.Message);
        var evaluated = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
        Assert.False(evaluated.IsError, evaluated.IsError ? evaluated.Error.ToString() : "");
        Assert.Equal([new Result.Str("any"), new Result.Str("any")], Assert.IsType<Result.SequenceValue>(evaluated.Value).Items);
        Assert.Equal(1, modules[Library]);
        Assert.Single(parsed.Diagnostics);
    }

    // ── 4. Transient attempts: a failure, then a cancellation ───────────────

    [Fact]
    public async Task FailedAttempt_KeepsTheWarningInsideItsError_AndTheRetryFromTheCacheHasNone()
    {
        var modules = new Modules
        {
            OnAuxiliary = static (call, _) =>
            {
                if (call == 1)
                    throw new InvalidOperationException("deterministic first-call failure");
            },
        };
        var parsed = await SourceProvenance.ParseValidAsync(TwoModuleProgram, modules.Options);
        Assert.Empty(parsed.Diagnostics);
        var region = Region(parsed.Root, "Pick", 1);
        var program = new Expr.AlgorithmExpr(parsed.Root);

        var first = await Evaluator.RunAsync(program);

        Assert.True(first.IsError);
        var attempt = MaterializationFailure(first.Error);
        // The attempt's own bounded list: the library's warning at its branch load site, then the failure.
        Assert.Equal(
            [(Unreachable, DiagnosticSeverity.Warning), (DiagnosticCode.LoadFetchFailed, DiagnosticSeverity.Error)],
            attempt.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Severity)));
        Assert.Equal(LibraryWarning, attempt.Diagnostics[0].Message);
        Assert.Equal(BranchLoadSite, attempt.Diagnostics[0].Span);
        // The host-visible error is the failure alone: its code, its span and a message without the warning.
        var visible = KatLangError.FromEvalError(first.Error);
        Assert.Equal(KatLangErrorCode.LoadFetchFailed, visible.Code);
        Assert.Equal(attempt.Diagnostics[1].Span, visible.Span);
        Assert.Equal(4, visible.Span!.Value.Start.Line);
        Assert.DoesNotContain("unreachable", visible.Message, StringComparison.OrdinalIgnoreCase);
        Assert.False(region.IsMaterialized);
        // The library was cached inside the attempt that failed.
        Assert.Equal(1, region.Loader.CachedModuleCount);

        var second = await Evaluator.RunAsync(program);

        AssertLibraryValueAndSeven(second);
        Assert.True(region.IsMaterialized);
        Assert.Equal(2, region.MaterializationAttempts);
        // The published retry spliced the cached library and never parsed it: the warning was created once,
        // by the attempt that published nothing.
        Assert.Equal(1, modules[Library]);
        Assert.Equal(2, modules[Auxiliary]);
        Assert.Empty(parsed.Diagnostics);
    }

    [Fact]
    public async Task RetryOfAnUncachedModule_ReportsItsWarningAgain()
    {
        var modules = new Modules();
        var source = DeferredFamily.Replace(Library, Nesting, StringComparison.Ordinal) + "Pick(1)";
        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);
        var program = new Expr.AlgorithmExpr(parsed.Root);

        for (var attempt = 1; attempt <= 2; attempt++)
        {
            var result = await Evaluator.RunAsync(program);
            Assert.True(result.IsError);
            var diagnostics = MaterializationFailure(result.Error).Diagnostics;
            Assert.Equal([Unreachable, DiagnosticCode.LoadFetchFailed], diagnostics.Select(d => d.Code));
            Assert.Equal(DiagnosticSeverity.Warning, diagnostics[0].Severity);
            Assert.Equal($"[while loading {Nesting}] {Shadowed}", diagnostics[0].Message);
            Assert.Equal(attempt, modules[Nesting]);
            Assert.Equal(attempt, modules[Missing]);
        }
    }

    [Fact]
    public async Task FailedAttemptInAnEngineRun_IsTheRunsOneError_AndItsWarningIsNotShown()
    {
        var modules = new Modules
        {
            OnAuxiliary = static (_, _) => throw new InvalidOperationException("deterministic failure"),
        };

        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(TwoModuleProgram, modules.Options));

        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.LoadFetchFailed, error.Code);
        Assert.DoesNotContain("unreachable", error.Message, StringComparison.OrdinalIgnoreCase);
        Assert.DoesNotContain("unreachable", failure.ToDisplayString(), StringComparison.OrdinalIgnoreCase);
        // The warning is retained only inside the internal source of that error.
        var attempt = MaterializationFailure(Assert.IsAssignableFrom<EvalError>(error.Source));
        Assert.Equal(Unreachable, attempt.Diagnostics[0].Code);
        Assert.Equal(1, modules[Library]);
    }

    [Fact]
    public async Task CancelledAttempt_ReturnsNoResult_LeavesTheLibraryCached_AndThePublishedRetryNeverSeesItsWarning()
    {
        using var started = new ManualResetEventSlim();
        var sawCancellation = false;
        var modules = new Modules
        {
            OnAuxiliary = (call, token) =>
            {
                if (call != 1)
                    return;
                // Synchronous and token-honouring: the library is already loaded, and this download waits.
                started.Set();
                sawCancellation = token.WaitHandle.WaitOne(HangGuard);
                token.ThrowIfCancellationRequested();
            },
        };
        var parsed = await SourceProvenance.ParseValidAsync(TwoModuleProgram, modules.Options);
        var region = Region(parsed.Root, "Pick", 1);
        var program = new Expr.AlgorithmExpr(parsed.Root);
        using var cancellation = new CancellationTokenSource();

        var run = Task.Run(() => Evaluator.RunAsync(program, limits: null, cancellation.Token));
        Assert.True(started.Wait(HangGuard), "hang guard: the auxiliary download never started");
        cancellation.Cancel();

        var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => run.WaitAsync(HangGuard));
        Assert.Equal(cancellation.Token, cancelled.CancellationToken);
        Assert.True(sawCancellation, "the downloader's token was never cancelled");
        Assert.False(region.IsMaterialized);
        Assert.Equal(1, region.MaterializationAttempts);
        Assert.Equal(1, region.Loader.CachedModuleCount);

        var retry = await Evaluator.RunAsync(program).WaitAsync(HangGuard);

        AssertLibraryValueAndSeven(retry);
        Assert.Equal(2, region.MaterializationAttempts);
        Assert.Equal(1, modules[Library]);
        Assert.Equal(2, modules[Auxiliary]);
        Assert.Empty(parsed.Diagnostics);
    }

    [Fact]
    public async Task CancelledEngineRun_ThrowsInsteadOfReturningAResult()
    {
        using var started = new ManualResetEventSlim();
        using var cancellation = new CancellationTokenSource();
        var modules = new Modules
        {
            OnAuxiliary = (_, token) =>
            {
                started.Set();
                token.WaitHandle.WaitOne(HangGuard);
                token.ThrowIfCancellationRequested();
            },
        };

        var run = Task.Run(() => KatLangEngine.RunAsync(TwoModuleProgram, modules.WithEvaluationToken(cancellation.Token)));
        Assert.True(started.Wait(HangGuard), "hang guard: the auxiliary download never started");
        cancellation.Cancel();

        var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => run.WaitAsync(HangGuard));
        Assert.Equal(cancellation.Token, cancelled.CancellationToken);
        Assert.Equal(1, modules[Library]);
    }

    // ── 5. The deconstruction count warning travels the same way (VAR-06) ───

    private const string CountedWarning =
        $"[while loading {Counted}] Assignment pattern `x, y` requires 2 items, but the right-hand side provides exactly 1.";

    [Fact]
    public async Task CountWarning_OfAnEagerModule_StandsAtItsFirstLoadSite_Once()
    {
        const string source = $"A = load('{Counted}')\nB = load('{Counted}')\nA.V + B.V";
        var modules = new Modules();

        var parsed = await Parser.ParseAsync(source, modules.Options);

        // The second load is served from the cache, so the module is parsed, and warns, once.
        var warning = Assert.Single(parsed.Diagnostics);
        Assert.False(parsed.HasErrors);
        Assert.Equal((DiagnosticCode.DeconstructionCountMismatch, DiagnosticSeverity.Warning), (warning.Code, warning.Severity));
        Assert.Equal(CountedWarning, warning.Message);
        Assert.Equal(new SourceSpan(1, 5, 1, 5 + $"load('{Counted}')".Length), warning.Span);
        Assert.Equal(1, modules[Counted]);

        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options));
        Assert.Equal(new Result.Atom(14), run.Value);
    }

    [Fact]
    public async Task CountWarning_OfAModuleOnlyASelectedBranchLoads_IsPublicNowhere()
    {
        const string source = $"Pick(0) = 0\nPick(k) = {{\n    Lib = load('{Counted}')\n    Lib.V\n}}\nPick(1)";
        var modules = new Modules();

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal(0, modules[Counted]);

        var evaluated = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
        Assert.False(evaluated.IsError, evaluated.IsError ? evaluated.Error.ToString() : "");
        Assert.Equal(new Result.Atom(7), evaluated.Value);
        Assert.True(Region(parsed.Root, "Pick", 1).IsMaterialized);
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal(1, modules[Counted]);

        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, modules.Options)).Value);
    }

    [Fact]
    public async Task CountWarning_WrittenInADeferredBranchBody_IsTheRootsOwn()
    {
        // Deferral concerns the branch's modules; its written assignments belong to the parsed file.
        const string source = $"Pick(0) = 0\nPick(k) = {{\n    Lib = load('{Counted}')\n    a, b, c = 1, 2\n    Lib.V\n}}\nPick(1)";
        var modules = new Modules();

        var parsed = await SourceProvenance.ParseValidAsync(source, modules.Options);

        var warning = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.DeconstructionCountMismatch, DiagnosticSeverity.Warning), (warning.Code, warning.Severity));
        Assert.Equal("Assignment pattern `a, b, c` requires 3 items, but the right-hand side provides exactly 2.", warning.Message);
        Assert.Equal(new SourceSpan(4, 5, 4, 12), warning.Span);
        Assert.Equal(0, modules[Counted]);

        // Materializing the selected branch does not report the assignment a second time anywhere.
        Assert.Equal(new Result.Atom(7), (await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root))).Value);
        Assert.Single(parsed.Diagnostics);
    }
}
