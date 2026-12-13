using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>Completion, host-AST, module, and editor boundaries of static-open ownership.</summary>
public class StaticOpenOwnershipBoundaryTests
{
    // Every bounded wait in this file is a hang guard, never a latency claim: what it waits for
    // runs as thread-pool work, which a loaded CI runner can delay well past a tight bound (a
    // 10 s guard timed out in CI in October 2026).
    private static readonly TimeSpan WaitLimit = TimeSpan.FromSeconds(30);

    [Theory]
    [InlineData("")]
    [InlineData("Lib = { public X = 7 }\n")]
    public void ForwardedEnclosingParameter_NeverTakesOverAStaticOpenHead(string farther)
    {
        // Q-04: Outer receives a forwarded `Lib` only for Need. The written head of Inner's
        // `open Lib` keeps what name resolution gave it — the root `Lib` when there is one, and
        // nothing (an unresolved open target) when there is none. Formerly the ownership-completion
        // pass made the head Outer's forwarded parameter (OpenTargetIsParameter in both).
        const string body = "Need(Lib) = 0\nOuter = {\n    Inner(q) = {\n        open Lib\n        X\n    }\n    Inner(1) + Need\n}\nOuter(3)";
        var parsed = Parser.Parse(farther + body);
        Assert.Equal(
            farther.Length == 0
                ? new[] { DiagnosticCode.UndeclaredIdentifier, DiagnosticCode.UnresolvedOpenTarget }
                : [],
            parsed.Diagnostics.Select(d => d.Code));
        var outer = parsed.Root.Properties.Single(p => p.Name == "Outer").Value;
        Assert.Equal(["Lib"], outer.Params);
        var inner = outer.Properties.Single(p => p.Name == "Inner").Value;
        Assert.Equal("Lib", Assert.IsType<Expr.Resolve>(Assert.Single(inner.Opens)).Name);
        var line = farther.Length == 0 ? 4 : 5;
        var model = SemanticModelBuilder.Build(parsed);
        var resolution = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(line, 14)));
        Assert.Equal(
            farther.Length == 0 ? IdentifierClassification.Unresolved : IdentifierClassification.OpenTarget,
            resolution.Classification);
        if (farther.Length > 0)
        {
            Assert.Equal(new SourcePosition(1, 1), resolution.ResolvedDeclaration!.Span.Start);
            Assert.Equal("7", KatLangEngine.Run(farther + body).ToDisplayString());
        }
    }

    [Fact]
    public void RootPhantom_DoesNotOwnNestedStaticHead_ButNestedCallableDoes()
    {
        const string source = "Q.X\nLibrary = {\n    Q = { public Y = 7 }\n    Reader = {\n        open Q\n        Y\n    }\n    Reader\n}\nLibrary";
        var parsed = SourceProvenance.ParseValid(source);
        Assert.Equal(["Q", "X"], parsed.Root.Params);
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var resolution = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(5, 14)));
        Assert.Equal(IdentifierClassification.OpenTarget, resolution.Classification);
        Assert.Equal(new SourceSpan(3, 5, 3, 6), resolution.ResolvedDeclaration!.Span);
        Assert.Equal(KatLangErrorCode.UnresolvedImplicitParams,
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors).Code);

        const string callable = "Q.X\nF(Q) = {\n    open Q\n    1\n}\nF(3)";
        var invalid = Parser.Parse(callable);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, Assert.Single(invalid.Diagnostics).Code);
        Assert.DoesNotContain(invalid.Diagnostics, d => d.Code == DiagnosticCode.ParameterPropertyCollision);
    }

    [Theory]
    [InlineData("Lib = { public X = 7 }\nF(Lib) = { open Lib\n1 }\nmap([1], F)")]
    [InlineData("F(Math) = { open Math\n1 }\nF(3)")]
    [InlineData("F(count) = { open count\n1 }\nF(3)")]
    [InlineData("F(Lib) = { a, b = { open Lib\n1, 2 }\na + b }\nF(3)")]
    [InlineData("F((Lib, *xs)) = { open Lib\n1 }\nF((1, 2))")]
    public void OtherBindingSurfaces_UseTheSameOwnershipRule(string source)
    {
        var parsed = Parser.Parse(source);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, Assert.Single(parsed.Diagnostics).Code);
    }

    [Fact]
    public void LongQualifiedTarget_WithCommentContinuation_KeepsEveryEditorCoordinate()
    {
        const string source = "Root = { public Sub = { public Leaf = { public X = 7 } } }\nF(Root) = {\n    open Root # continue\n        .Sub.Leaf\n    1\n}\nF(3)";
        var parsed = Parser.Parse(source);
        var error = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, error.Code);
        Assert.Equal(new SourceSpan(3, 10, 3, 14), error.Span);
        Assert.Contains("Cannot open 'Root.Sub.Leaf'", error.Message);
        var model = SemanticModelBuilder.Build(parsed);
        var head = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(3, 13)));
        Assert.Equal(OccurrenceKind.OpenTargetReference, head.Occurrence.Kind);
        Assert.Equal(new SourceSpan(2, 3, 2, 7), head.ResolvedDeclaration!.Span);
        foreach (var column in new[] { 10, 14 })
        {
            var member = Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(4, column)));
            Assert.Equal(OccurrenceKind.OpenTargetMemberReference, member.Occurrence.Kind);
            Assert.Equal(IdentifierClassification.Unresolved, member.Classification);
            Assert.Null(member.ResolvedDeclaration);
            Assert.Null(model.FindPropertyAt(new SourcePosition(4, column)));
        }
    }

    [Fact]
    public void SharedFamilyOpens_AreClassifiedInEachCapturedOwnerContext()
    {
        var head = new Expr.Resolve("Lib") { Span = new SourceSpan(2, 10, 2, 13) };
        var family = new Algorithm.Conditional(null, [head, head],
            [new CondBranch(new Pattern.Bind("n"), new Algorithm.User(null, [], [], [], [new Expr.Num(1)]))]);
        var lib = new Algorithm.User(null, [], [], [new Property("X", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]), true)], []);
        var parent = new Algorithm.User(null, [new CaptureParameterPattern("Lib")], [], [new Property("Family", family)], [new Expr.Num(1)]);
        var root = new Algorithm.User(null, [], [],
            [new Property("Lib", lib), new Property("Outer", parent), new Property("StaticFamily", family)], []);
        var detected = ParameterDetector.Detect(root);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, Assert.Single(detected.Diagnostics).Code);
        var nested = detected.Root.Properties.Single(p => p.Name == "Outer").Value.Properties.Single().Value;
        Assert.IsType<Expr.Param>(nested.Opens[0]);
        Assert.Same(nested.Opens[0], nested.Opens[1]);
        var staticFamily = detected.Root.Properties.Single(p => p.Name == "StaticFamily").Value;
        Assert.IsType<Expr.Resolve>(staticFamily.Opens[0]);
        Assert.Same(head, family.Opens[0]);
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public async Task SuspendingModuleLoad_GatesEvaluation_AfterEagerOrDeferredElaboration(bool deferred, bool fetchFails)
    {
        var download = new TaskCompletionSource<string>(TaskCreationOptions.RunContinuationsAsynchronously);
        var calls = 0;
        var downloads = 0;
        var options = new RunOptions
        {
            DownloadCode = (_, _) => { downloads++; return new ValueTask<string>(download.Task); },
            HostOperations = HostOperations.Create(HostOperation.Create("Touch", (_, _) =>
            {
                calls++;
                return new Result.Atom(1);
            })),
        };
        if (deferred)
        {
            // A parameter-owned open head is a verdict no module of the clause can change (MOD-10): the clause that opens the
            // module beside its binder `Lib` is refused before it is selected, with nothing fetched.
            var owned = "Lib = { public X = 7 }\nF(0) = 0\nF(Lib) = {\nopen 'https://katlang.org/review.kat', Lib\nTouch()\n}\nF(3)";
            Assert.Equal(KatLangErrorCode.OpenTargetIsParameter,
                Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(owned, options)).Errors).Code);
            Assert.Equal(0, downloads);
        }

        // The gated runs: the deferred clause's verdict is one its module decides (the module may supply Missing).
        var source = deferred
            ? "Lib = { public X = 7 }\nF(0) = 0\nF(Lib) = {\nopen 'https://katlang.org/review.kat'\nTouch() + Missing\n}\nF(3)"
            : "M = load('https://katlang.org/review.kat')\nF(M) = {\nopen M.Sub.Leaf\n1\n}\nTouch()";
        if (deferred)
        {
            Assert.Empty((await Parser.ParseAsync(source, options)).Diagnostics);
            Assert.Equal("0", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(
                source.Replace("F(3)", "F(0)", StringComparison.Ordinal), options)).ToDisplayString());
            Assert.Equal(0, downloads);
        }
        var pending = KatLangEngine.RunAsync(source, options);
        Assert.False(pending.IsCompleted);
        Assert.Equal(1, downloads);
        Assert.Equal(0, calls);
        if (fetchFails)
            download.SetException(new IOException("review fetch failure"));
        else
            download.SetResult("public Sub = { public Leaf = { public X = 7 } }");
        var result = await pending.WaitAsync(WaitLimit);
        var errors = deferred
            ? Assert.IsType<RunResult.EvalFailure>(result).Errors
            : Assert.IsType<RunResult.ParseFailure>(result).Errors;
        // A failed fetch leaves the module MISSING: the eager parse is then a provisional
        // elaboration that withholds its pass diagnostics (the parameter-owned open head included)
        // until the module is available — exactly as a failed deferred materialization runs no
        // pass at all — so the fetch failure is the outcome in both timings.
        Assert.Contains(errors, e => e.Code == (fetchFails ? KatLangErrorCode.LoadFetchFailed
            : deferred ? KatLangErrorCode.UndeclaredIdentifier : KatLangErrorCode.OpenTargetIsParameter));
        Assert.Equal(0, calls);
        Assert.Equal(1, downloads);
    }

    [Theory]
    [InlineData("Lib")]
    [InlineData("q")]
    public async Task DeferredBranch_KeepsNameResolutionBindings_WhateverForwardingAdds(string liftedName)
    {
        // Q-04: forwarding gives Outer a new parameter named after Need's; the deferred branch's
        // written `open …, Lib` head keeps the root `Lib` either way (formerly a forwarded `Lib`
        // took the head over at materialization and the selected branch was OpenTargetIsParameter).
        var calls = 0;
        var options = new RunOptions
        {
            DownloadCode = (_, _) => ValueTask.FromResult("public Loaded = 1"),
            HostOperations = HostOperations.Create(HostOperation.Create("Touch", (_, _) =>
            {
                calls++;
                return new Result.Atom(1);
            })),
        };
        var source = "Lib = { public X = 7 }\nNeed(" + liftedName + ") = 0\nOuter = {\nF(0) = 0\nF(n) = {\nopen 'https://katlang.org/review.kat', Lib\nTouch() + X\n}\nF(1) + Need\n}\nOuter(3)";
        Assert.Empty((await Parser.ParseAsync(source, options)).Diagnostics);
        var result = await KatLangEngine.RunAsync(source, options);
        Assert.Equal("8", Assert.IsType<RunResult.Success>(result).ToDisplayString());
        Assert.Equal(1, calls);
    }

    [Theory]
    [InlineData("(Lib, Lib)")]
    [InlineData("(Lib*)")]
    // The comma closes the spread before the next output row (SYN-07B).
    [InlineData("Lib*, { public P = 7 }")]
    [InlineData("Lib()")]
    public void AlreadyRejectedOpenForms_DoNotAcquireOwnershipCascades(string target)
    {
        var parsed = Parser.Parse("Lib = { public X = 7 }\nF(Lib) = {\nopen " + target + "\n1\n}\nF(3)");
        Assert.Equal(DiagnosticCode.BadOpenForm, Assert.Single(parsed.Diagnostics).Code);
    }

    [Theory]
    [InlineData("(Lib)")]
    [InlineData("((Lib))")]
    [InlineData("(Lib).X")]
    public void RedundantlyGroupedOpenTarget_IsClassifiedExactlyLikeTheBareName(string target)
    {
        // PARENTHESES GROUP SYNTAX: `open (Lib)` IS `open Lib`, so its head is the
        // parameter `Lib` of the opening algorithm and the static-open ownership rule
        // reports OpenTargetIsParameter at the head — never a captured-target rejection.
        var parsed = Parser.Parse("Lib = { public X = 7 }\nF(Lib) = {\nopen " + target + "\n1\n}\nF(3)");
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, diagnostic.Code);
        var column = 6 + target.IndexOf("Lib", StringComparison.Ordinal);
        Assert.Equal(new SourceSpan(3, column, 3, column + 3), diagnostic.Span);
    }

    [Fact]
    public async Task LoadedBody_UsesItsOwnParameterBinding_AndSuppressesForeignEditorSites()
    {
        var options = new RunOptions
        {
            DownloadCode = (_, _) => ValueTask.FromResult("F(Lib) = {\n    open Lib\n    1\n}"),
        };
        const string source = "Lib = { public X = 7 }\nM = load('https://katlang.org/review.kat')\n1";
        var parsed = await Parser.ParseAsync(source, options);
        Assert.Equal(DiagnosticCode.OpenTargetIsParameter, Assert.Single(parsed.Diagnostics).Code);
        var model = SemanticModelBuilder.Build(parsed);
        Assert.Null(model.FindResolutionAt(new SourcePosition(2, 10)));
        Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, options));
    }
}
