using KatLang.Evaluation;

namespace KatLang.Tests;

/// <summary>
/// THE NEVER-PASSING READ (owner decision of 2026-12-09, Option B; <c>ownership-and-lookup.md</c>, Accessibility and
/// RES-08; Lean <c>KatLang.neverPassingReads</c>). A read that can never pass its owner's access check is a program
/// error, reported before the program runs, like an unknown name or a missing member: a written dot path whose
/// receiver is a statically known declaration (directly, or through transparent references or an <c>open</c>) and
/// whose selected member is local-only on a parameter or clause binder of an owner that can never be active where the
/// path is written. These are the decision's examples and its controls, on the C# side of the comparison: the public
/// runs (<see cref="KatLangEngine.Run(string, RunOptions?)"/> and <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>)
/// refuse each with <see cref="KatLangErrorCode.LocalOnlyProperty"/> at the written read, naming the member, the owner
/// and the parameter, before any evaluation (no evaluator run starts, no host operation is called); the editor's
/// front-end diagnostics carry the same report; every control runs as before. The Lean side,
/// <c>lean/CoreTests/NeverPassingReads.lean</c>, states the same reads; <see cref="LeanWitness_IsTheElaboratedSource"/>
/// pins each of its programs to the real elaboration, classification included.
/// </summary>
public sealed class NeverPassingReadTests
{
    private const string LeanPath = "lean/CoreTests/NeverPassingReads.lean";

    /// <summary>The witness programs of the Lean module, by their Lean names (refused programs and controls).</summary>
    public static TheoryData<string, string> Witnesses => new()
    {
        { "algorithmMemberStep", "G(x) = {\n    public Algorithm(z) = z + x\n    0\n}\nG.Algorithm(1).repeat(0)" },
        { "aliasRow", "G(x) = {\n    public F(z) = z + x\n    0\n}\nA = G.F\n7" },
        { "aliasRowInsideOwner", "G(x) = {\n  public F = {\n    public Q = 1\n    x\n  }\n  A = G.F\n  B = {\n    open A\n    Q\n  }\n  B\n}\nG(5)" },
        { "argument", "G(x) = {\n    public F(z) = z + x\n    0\n}\nH(f) = 3\nH(G.F)" },
        { "branchMemberOutside", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nif(false, F.Box.K, 3)" },
        { "clauseBinderInsideBranch", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nF(2)" },
        { "deconstructionSource", "G(x) = {\n    public F(z) = z + x\n    0\n}\na, b = G.F(1), 2\n7" },
        { "loopSetup", "G(x) = {\n    public F(z) = z + x\n    0\n}\nG.F(1).repeat(0)" },
        { "memberBody", "F(y) = {\n    A = y + 1\n    public H(k) = Box.R + k\n    H(1)\n}\nBox = { public R = if(false, F.A, 0) }\nF.H(1)" },
        { "memberWithoutParameter", "H(x) = {\n    public K(z) = z * 2\n    0\n}\nH.K(3)" },
        { "openAtOwnerLevel", "G(x) = {\n    open A\n    F = { public Q = 1\n        x }\n    Q\n}\nA = G.F\nG(5)" },
        { "openCrossedReference", "G(x) = {\n  public F = {\n    public Q = 1\n    x\n  }\n  B = {\n    open A\n    Q\n  }\n  B\n}\nA = G.F\nG(5)" },
        { "openedName", "open F.Box\nF(y) = {\n    public Box = {\n        public R = y\n        0\n    }\n    0\n}\nif(false, R, 3)" },
        { "openedNameInsideOwner", "open F.Box\nF(y) = {\n    public Box = {\n        public R = y\n        0\n    }\n    R + 1\n}\nF(4)" },
        { "openTargetStep", "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    0\n}\nB = {\n    open G.Sub\n    5\n}\nB" },
        { "openTargetStepInsideOwner", "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    B = {\n        open G.Sub\n        Q\n    }\n    B\n}\nG(5)" },
        { "openThroughValidReference", "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    0\n}\nR = G\nB = {\n    open R.Sub\n    5\n}\nB" },
        { "ownerPastNearerBinder", "Outer(n) = {\n    A = n\n    Mid(n) = {\n        public K = A\n        0\n    }\n    0\n}\nif(false, Outer.Mid.K, 1)" },
        { "ownerPastNearerBinderInClause", "F(0) = 0\nF(n) = {\n    Outer(n) = {\n        A = n\n        Mid(n) = {\n            public K = A\n            0\n        }\n        0\n    }\n    if(false, Outer.Mid.K, 1)\n}\nF(1)" },
        { "ownerPastNearerBinderInHoistedSource", "a, b = if(false, {\n    Box(n) = {\n        A = n\n        Mid(n) = {\n            public K = A\n            0\n        }\n        0\n    }\n    0\n}.Box.Mid.K, 1), 2\na" },
        { "ownerPastNearerBinderInsideOwner", "Outer(n) = {\n    A = n\n    Mid(n) = {\n        public K = A\n        0\n    }\n    P = if(false, Mid.K, 1)\n    P\n}\nOuter(5)" },
        { "ownerPastNearerBinderIsClauseBinder", "F(0) = 0\nF(n) = {\n    A = n\n    Mid(n) = {\n        public K = A\n        0\n    }\n    P = if(false, Mid.K, 1)\n    P\n}\nF(1)" },
        { "ownerPastNearerBinderIsHoistedOwner", "Outer(n) = {\n    a, b = {\n        A = n\n        Mid(n) = {\n            public K = A\n            0\n        }\n        0\n    }.Mid.K, 2\n    a\n}\nOuter(5)" },
        { "shadowInClause", "F(0) = 0\nF(n) = { M(n) = { K = n\n    0 }\n    M.K }\nF(1)" },
        { "shadowInHoistedSource", "F(n) = { a, b = { M(n) = { K = n\n    0 }\n    0 }.M.K, 2\n    a }\nF(1)" },
        { "readInsideOwner", "G(x) = {\n    public F(z) = z + x\n    G.F(1)\n}\nG(5)" },
        { "referenceChain", "G(x) = {\n    public F(z) = z + x\n    0\n}\nR = G\nS = R\nif(false, S.F(1), 3)" },
        { "runtimeReceiver", "G(x) = {\n    public F(z) = z + x\n    0\n}\nUse(y) = y.F(1)\nUse(G)" },
        { "shadowedOwner", "Outer(n) = {\n Mid(n) = { public X = n\n 0 }\n P = if(false, Mid.X, 10)\n Read = Outer.P\n Read\n}\nOuter(5)" },
        { "siblingClauseAlias", "G(x) = { F(z) = z + x\n    0 }\nL = { public Q = 1 }\nH(0) = { A = G.F\n    0 }\nH(n) = { open A\n    A = L\n    Q }\nH(1)" },
        { "siblingClauseAliasRenamed", "G(x) = { F(z) = z + x\n    0 }\nL = { public Q = 1 }\nH(0) = { A = G.F\n    0 }\nH(n) = { open B\n    B = L\n    Q }\nH(1)" },
        { "siblingClauseReads", "G(x) = { F(z) = z + x\n    0 }\nH(0) = { A = G.F\n    0 }\nH(n) = { A = G.F\n    n }\nH(1)" },
        { "staticReceiver", "G(x) = {\n    public F(z) = z + x\n    0\n}\nG.F(1)" },
        { "throughReference", "G(x) = {\n    public F(z) = z + x\n    0\n}\nR = G\nR.F(1)" },
        { "untakenBranch", "G(x) = {\n    public F(z) = z + x\n    0\n}\nif(1 == 0, G.F(1), 7)" },
        { "unusedProperty", "G(x) = {\n    public F(z) = z + x\n    0\n}\nUnused = G.F(1)\n7" },
    };

    /// <summary>
    /// Every refused witness: the written read's span (1-based start line and column, exclusive end), and the member,
    /// the receiver as written, the owner and the parameter the report names.
    /// </summary>
    public static TheoryData<string, int, int, int, int, string, string, string, string> Refusals => new()
    {
        { "staticReceiver", 5, 1, 5, 7, "F", "G", "G", "x" },
        { "untakenBranch", 5, 12, 5, 18, "F", "G", "G", "x" },
        { "aliasRow", 5, 5, 5, 8, "F", "G", "G", "x" },
        { "unusedProperty", 5, 10, 5, 16, "F", "G", "G", "x" },
        { "throughReference", 6, 1, 6, 7, "F", "R", "G", "x" },
        { "loopSetup", 5, 1, 5, 7, "F", "G", "G", "x" },
        { "algorithmMemberStep", 5, 1, 5, 15, "Algorithm", "G", "G", "x" },
        { "memberBody", 6, 30, 6, 33, "A", "F", "F", "y" },
        { "argument", 6, 3, 6, 6, "F", "G", "G", "x" },
        { "deconstructionSource", 5, 8, 5, 14, "F", "G", "G", "x" },
        { "referenceChain", 7, 11, 7, 17, "F", "S", "G", "x" },
        { "openTargetStep", 9, 10, 9, 15, "Sub", "G", "G", "x" },
        { "openedName", 9, 11, 9, 12, "R", "F.Box", "F", "y" },
        { "shadowedOwner", 4, 16, 4, 21, "X", "Mid", "Mid", "n" },
        // An alias row is judged where it is written (owner decision of 2026-12-10, Decision 1), whatever reads it: here
        // an `open` written inside the owner, which would pass its own check there.
        { "openCrossedReference", 12, 5, 12, 8, "F", "G", "G", "x" },
        { "openAtOwnerLevel", 7, 5, 7, 8, "F", "G", "G", "x" },
        // ... and an alias row in one clause body is judged whatever a sibling body declares or opens under its name.
        { "siblingClauseAlias", 4, 14, 4, 17, "F", "G", "G", "x" },
        { "siblingClauseAliasRenamed", 4, 14, 4, 17, "F", "G", "G", "x" },
        // An open written outside the owner is judged where it is written, through a reference whose own row is valid.
        { "openThroughValidReference", 10, 10, 10, 15, "Sub", "R", "G", "x" },
        // A requirement names its owner by its position, never by its name: `K` requires `Outer`'s `n` (through `A`)
        // although `Mid`'s own `n` is nearer. The report names the owner its position names, as Lean does, plainly,
        // under a clause body whose binder `n` is on the read's chain, and in a hoisted deconstruction source.
        { "ownerPastNearerBinder", 9, 11, 9, 22, "K", "Outer.Mid", "Outer", "n" },
        { "ownerPastNearerBinderInClause", 11, 15, 11, 26, "K", "Outer.Mid", "Outer", "n" },
        { "ownerPastNearerBinderInHoistedSource", 1, 18, 11, 12, "K", "{...}.Box.Mid", "Box", "n" },
        { "shadowInClause", 4, 5, 4, 8, "K", "M", "M", "n" },
        { "shadowInHoistedSource", 1, 17, 3, 12, "K", "{...}.M", "M", "n" },
    };

    /// <summary>The controls: nothing is refused before running, and each runs to its value.</summary>
    public static TheoryData<string, string> Controls => new()
    {
        { "memberWithoutParameter", "6" },
        { "readInsideOwner", "6" },
        { "openTargetStepInsideOwner", "1" },
        { "openedNameInsideOwner", "5" },
        { "clauseBinderInsideBranch", "2" },
        { "branchMemberOutside", "3" },
        { "aliasRowInsideOwner", "1" },
        { "ownerPastNearerBinderInsideOwner", "1" },
        { "ownerPastNearerBinderIsClauseBinder", "1" },
        { "ownerPastNearerBinderIsHoistedOwner", "5" },
    };

    private static string Source(string name) => (string)Witnesses.Single(row => (string)row[0] == name)[1];

    private static string Message(string member, string receiver, string owner, string parameter)
        => $"Property '{member}' on `{receiver}` is local-only because it depends on parameter '{parameter}' of `{owner}`, "
            + $"and no call of `{owner}` can be active where this read is written.";

    /// <summary>
    /// The converted pins of other suites: <paramref name="result"/> is the front end's refusal of the program's
    /// never-passing reads (and of nothing else), one of them written at <paramref name="line"/>, <paramref name="column"/>
    /// and naming <paramref name="member"/>. Returns that report.
    /// </summary>
    internal static KatLangError AssertRefusedBeforeRunning(RunResult result, string member, int line, int column)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.All(failure.Errors, static error =>
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.EndsWith("can be active where this read is written.", error.Message, StringComparison.Ordinal);
        });
        var error = Assert.Single(failure.Errors, error => error.Span?.Start == new SourcePosition(line, column));
        Assert.StartsWith($"Property '{member}' on ", error.Message, StringComparison.Ordinal);
        return error;
    }

    [Theory]
    [MemberData(nameof(Witnesses))]
    public void LeanWitness_IsTheElaboratedSource(string name, string source)
    {
        var encoded = LeanAstEncoder.EncodeProgram(SourceProvenance.ParseAllowingDiagnostics(source).Root);
        var lean = File.ReadAllText(Path.Combine(RepoRoot.Find(), LeanPath)).ReplaceLineEndings("\n");
        Assert.Contains($"def {name} : Expr :=\n  {encoded}\n", lean, StringComparison.Ordinal);
    }

    /// <summary>
    /// The synchronous public run refuses the program before evaluating anything: no evaluator run starts (the tick
    /// counter seam counts every budget a run creates) and the host operation of the appended final row is never called.
    /// The one error is the read's, at its written span.
    /// </summary>
    [Theory]
    [MemberData(nameof(Refusals))]
    public void Run_RefusesTheRead_BeforeAnyEvaluation(string name, int line, int column, int endLine, int endColumn,
        string member, string receiver, string owner, string parameter)
    {
        var marks = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("mark", (a, _) => { marks++; return a[0]; }, "x")),
        };
        using var activation = TickCounterTestSeam.Activate(0);
        var seam = Assert.IsType<TickCounterTestSeam>(TickCounterTestSeam.Current);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Source(name) + "\nmark(1)", options));

        AssertTheRead(Assert.Single(failure.Errors), line, column, endLine, endColumn, member, receiver, owner, parameter);
        Assert.Equal(0, seam.Runs);
        Assert.Equal(0, marks);
    }

    /// <summary>The asynchronous public run, with an asynchronous host operation: the same refusal, nothing evaluated.</summary>
    [Theory]
    [MemberData(nameof(Refusals))]
    public async Task RunAsync_RefusesTheRead_BeforeAnyEvaluation(string name, int line, int column, int endLine,
        int endColumn, string member, string receiver, string owner, string parameter)
    {
        var marks = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.CreateAsync("mark", async (a, _) =>
            {
                await Task.Yield();
                Interlocked.Increment(ref marks);
                return a[0];
            }, "x")),
        };
        using var activation = TickCounterTestSeam.Activate(0);
        var seam = Assert.IsType<TickCounterTestSeam>(TickCounterTestSeam.Current);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(Source(name) + "\nmark(1)", options));

        AssertTheRead(Assert.Single(failure.Errors), line, column, endLine, endColumn, member, receiver, owner, parameter);
        Assert.Equal(0, seam.Runs);
        Assert.Equal(0, Volatile.Read(ref marks));
    }

    /// <summary>
    /// The editor's front-end diagnostics (<see cref="Parser.Parse(string, RunOptions?)"/>, which editor tooling builds its
    /// model from) carry the same report: one error diagnostic, <see cref="DiagnosticCode.LocalOnlyProperty"/>, at the
    /// read, with the run's message; the semantic model is still built from the tree.
    /// </summary>
    [Theory]
    [MemberData(nameof(Refusals))]
    public void EditorDiagnostics_CarryTheRefusal(string name, int line, int column, int endLine, int endColumn,
        string member, string receiver, string owner, string parameter)
    {
        var parsed = Parser.Parse(Source(name));

        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.LocalOnlyProperty, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        AssertTheRead(KatLangError.FromDiagnostic(diagnostic), line, column, endLine, endColumn, member, receiver, owner, parameter);
        Assert.NotNull(KatLang.Semantics.SemanticModelBuilder.Build(parsed));
    }

    private static void AssertTheRead(KatLangError error, int line, int column, int endLine, int endColumn,
        string member, string receiver, string owner, string parameter)
    {
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(line, column, endLine, endColumn), error.Span);
        Assert.Equal(Message(member, receiver, owner, parameter), error.Message);
    }

    /// <summary>Every read that can never pass is reported, each at its own span, in source order.</summary>
    [Fact]
    public void EveryRead_IsReported()
    {
        var source = Source("staticReceiver") + "\nif(false, G.F(2), 0)";

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));

        Assert.Equal(
            [new SourceSpan(5, 1, 5, 7), new SourceSpan(6, 11, 6, 17)],
            failure.Errors.Select(static error => Assert.NotNull(error.Span)).ToArray());
        Assert.All(failure.Errors, static error => Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code));
    }

    /// <summary>
    /// Sibling clause bodies are distinct sites: the same read written in each is reported in each, at its own span,
    /// and nothing one body writes decides the other's (Lean <c>siblingClauseReads</c> keeps both reads).
    /// </summary>
    [Fact]
    public void SiblingClauseBodies_EachReportTheirOwnRead()
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Source("siblingClauseReads")));

        Assert.Equal(2, failure.Errors.Count);
        AssertTheRead(failure.Errors[0], 3, 14, 3, 17, "F", "G", "G", "x");
        AssertTheRead(failure.Errors[1], 5, 14, 5, 17, "F", "G", "G", "x");
    }

    /// <summary>
    /// AN ALIAS ROW IS JUDGED WHERE IT IS WRITTEN (owner decision of 2026-12-10, Decision 1), and an <c>open</c> walk
    /// through it where the <c>open</c> is written; neither judgment rescues the other. The evaluator's check sites do not
    /// change: run on the elaborated tree, as a host hands it over, each refused program's <c>open</c> — written inside
    /// the owner — walks the reference's target from the level that writes it, where a call of the owner is active, and
    /// the check passes (site (b) through a reference; Lean's <c>runResult</c> guards beside the same trees).
    /// </summary>
    [Theory]
    [InlineData("openCrossedReference")]
    [InlineData("openAtOwnerLevel")]
    public async Task RefusedAliasRow_ItsTree_ChecksTheOpenWhereTheOpenIsWritten(string name)
    {
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(Source(name));
        Assert.Single(parsed.Diagnostics);
        var tree = new Expr.AlgorithmExpr(parsed.Root);

        foreach (var evaluated in new[] { Evaluator.Run(tree), await Evaluator.RunAsync(tree) })
        {
            Assert.False(evaluated.IsError, evaluated.IsError ? KatLangError.FromEvalError(evaluated.Error).Message : null);
            Assert.Equal(new Result.Atom(1), evaluated.Value);
        }
    }

    /// <summary>
    /// The controls are accepted by the front end and run to their values: a member that requires nothing, the reads
    /// written inside their owners, a member that requires a clause binder read inside the clause, a branch-only member
    /// read from outside (static selection does not enter clauses; the read is the evaluator's, and here never runs),
    /// an alias row written inside its owner and opened there (each judged where it is written, inside the owner), and
    /// a member whose requirement's owner lies past a nearer binder of the same name, read where that owner is on the
    /// chain (inside it, inside the clause whose binder it is, in a hoisted source of it).
    /// </summary>
    [Theory]
    [MemberData(nameof(Controls))]
    public async Task Control_IsAccepted_AndRuns(string name, string expected)
    {
        SourceProvenance.ParseValid(Source(name));
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(KatLangEngine.Run(Source(name))).ToDisplayString());
        Assert.Equal(expected, Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Source(name))).ToDisplayString());
    }

    [Theory]
    [InlineData("shadowInClause")]
    [InlineData("shadowInHoistedSource")]
    public async Task ShadowedOwner_TakenReadFailsAtTheSameMember(string name)
    {
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(Source(name));
        Assert.Single(parsed.Diagnostics);
        var tree = new Expr.AlgorithmExpr(parsed.Root);
        foreach (var result in new[] { Evaluator.Run(tree), await Evaluator.RunAsync(tree) })
        {
            Assert.True(result.IsError);
            Assert.Equal("K", Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext()).PropertyName);
        }
    }

    /// <summary>
    /// A RUN-TIME RECEIVER stays the evaluator's: <c>Use(y) = y.F(1)</c> reads through a parameter, so the front end
    /// accepts the program and the run refuses the read when it is made.
    /// </summary>
    [Fact]
    public void RuntimeReceiver_IsRefusedWhenTheReadRuns()
    {
        SourceProvenance.ParseValid(Source("runtimeReceiver"));
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(Source("runtimeReceiver"))).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
    }

    private const string DeferredModule = "https://katlang.org/never-passing/a.kat";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task ImportedSiblingAliasRows_EachReportAtTheImportSite(bool deferred)
    {
        const string module = """
            G(x) = { F(z) = z + x
                0 }
            J(p) = { F(z) = z + p
                0 }
            H(0) = { A = G.F
                0 }
            H(n) = { A = J.F
                n }
            public Q = 5
            """;
        const string open = "open '" + DeferredModule + "'";
        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (_, _) =>
            {
                fetches++;
                return ValueTask.FromResult(module);
            },
        };
        var first = Message("F", "G", "G", "x");
        var second = Message("F", "J", "J", "p");

        if (deferred)
        {
            var clauses = "K(0) = 1\nK(n) = { " + open + "\n    Q }\n";
            var unused = await KatLangEngine.RunAsync(clauses + "K(0)", options);
            Assert.Equal("1", Assert.IsType<RunResult.Success>(unused).ToDisplayString());
            Assert.Equal(0, fetches);

            var result = await KatLangEngine.RunAsync(clauses + "K(1)", options);
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(result).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(new SourceSpan(2, 15, 2, 15 + DeferredModule.Length + 2), error.Span);
            // A materialization failure presents its diagnostics in one call frame.
            Assert.Equal("while evaluating call to K: " + first + "\n" + second, error.Message.ReplaceLineEndings("\n"));
        }
        else
        {
            var result = await KatLangEngine.RunAsync(open + "\nQ", options);
            var errors = Assert.IsType<RunResult.ParseFailure>(result).Errors;
            Assert.Equal(new[] { first, second }, errors.Select(static error => error.Message));
            Assert.All(errors, error =>
            {
                Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
                Assert.Equal(new SourceSpan(1, 6, 1, 6 + DeferredModule.Length + 2), error.Span);
            });
        }

        Assert.Equal(1, fetches);
    }

    private const string DeferredBranch =
        "G(x) = {\n    public F(z) = z + x\n    0\n}\nH(0) = 42\nH(n) = {\n    open '" + DeferredModule + "'\n    A + G.F(1)\n}\n";

    /// <summary>
    /// A DEFERRED MODULE REGION (a clause body that loads a module) is elaborated when evaluation selects it, and its
    /// reads are judged then, under the chain recorded at the branch, before any of the body runs: the dead branch is
    /// never fetched and refuses nothing; selecting it refuses the read at its written span. The eager equivalent is
    /// refused before the program runs.
    /// </summary>
    [Fact]
    public async Task DeferredRegion_IsJudgedWhenItMaterializes_BeforeItsBodyRuns()
    {
        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (url, _) =>
            {
                fetches++;
                return url == DeferredModule ? ValueTask.FromResult("public A = 1") : throw new Exception($"404: {url}");
            },
        };

        var dead = await KatLangEngine.RunAsync(DeferredBranch + "H(0)", options);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(dead).ToDisplayString());
        Assert.Equal(0, fetches);

        var selected = await KatLangEngine.RunAsync(DeferredBranch + "H(1)", options);
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(selected).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(8, 9, 8, 15), error.Span);
        Assert.EndsWith(Message("F", "G", "G", "x"), error.Message, StringComparison.Ordinal);
        Assert.Equal(1, fetches);

        var eager = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(
            "G(x) = {\n    public F(z) = z + x\n    0\n}\nH(n) = {\n    open '" + DeferredModule + "'\n    A + G.F(1)\n}\nH(1)",
            options));
        Assert.Equal(new SourceSpan(7, 9, 7, 15), Assert.Single(eager.Errors).Span);
    }

    private const string SuppliedHeadModule = "https://katlang.org/never-passing/g.kat";

    private const string SuppliedHeadBranch = "H(0) = 42\nH(n) = {\n    open '" + SuppliedHeadModule + "'\n    G.F(1)\n}\n";

    /// <summary>
    /// WHY A REGION IS JUDGED WHEN IT MATERIALIZES (owner decision of 2026-12-10, Decision 2): a module the region opens
    /// can supply a name its body writes, so what a written path selects is not known before the load. The head <c>G</c>
    /// of <c>G.F(1)</c> is declared nowhere on the body's chain, and the module supplies it: where the module's <c>G</c>
    /// is a callable whose <c>F</c> needs its parameter, the read can never pass and is refused when the region
    /// materializes, before its body runs; where it is a block, the same body runs to 2. The dead branch fetches nothing.
    /// </summary>
    [Theory]
    [InlineData("public G(x) = {\n    public F(z) = z + x\n    0\n}", null)]
    [InlineData("public G = {\n    public F(z) = z * 2\n}", "2")]
    public async Task DeferredRegion_ItsModuleCanSupplyAWrittenHead_SoTheReadWaitsForTheLoad(string module, string? expected)
    {
        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (url, _) =>
            {
                fetches++;
                return url == SuppliedHeadModule ? ValueTask.FromResult(module) : throw new Exception($"404: {url}");
            },
        };

        var dead = await KatLangEngine.RunAsync(SuppliedHeadBranch + "H(0)", options);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(dead).ToDisplayString());
        Assert.Equal(0, fetches);

        var selected = await KatLangEngine.RunAsync(SuppliedHeadBranch + "H(1)", options);
        Assert.Equal(1, fetches);
        if (expected is not null)
        {
            Assert.Equal(expected, Assert.IsType<RunResult.Success>(selected).ToDisplayString());
            return;
        }

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(selected).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(4, 5, 4, 11), error.Span);
        Assert.EndsWith(Message("F", "G", "G", "x"), error.Message, StringComparison.Ordinal);
    }

    /// <summary>
    /// A deferred module region decides nothing about a row outside it (Decision 1: a row's verdict depends only on the row
    /// and its lexical chain). The reviewer's witness, <c>A = G.F</c> beside an unused clause whose body loads a module as
    /// a value, is refused before running exactly as <c>aliasRow</c> is without that clause; so is <c>A = G.F</c> read
    /// by an <c>open A</c> written inside a region. Nothing is fetched.
    /// </summary>
    [Theory]
    [InlineData("G(x) = {\n    public F(z) = z + x\n    0\n}\nA = G.F\nH(0) = 0\nH(n) = {\n    Tmp = load('" + DeferredModule + "')\n    n\n}\n7", 5)]
    [InlineData("G(x) = {\n    public F = {\n        public Q = 1\n        x\n    }\n    0\n}\nA = G.F\nH(0) = 0\nH(n) = {\n    open '" + DeferredModule + "'\n    B = { open A\n        Q }\n    B\n}\nH(1)", 8)]
    public async Task AliasRowBesideADeferredRegion_IsRefusedBeforeRunning(string source, int line)
    {
        var fetches = 0;
        var options = new RunOptions
        {
            DownloadCode = (url, _) =>
            {
                fetches++;
                return ValueTask.FromResult("public A = 1");
            },
        };

        foreach (var (program, row) in new[] { (source, line), (Source("aliasRow"), 5) })
        {
            var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(program, options));
            AssertTheRead(Assert.Single(failure.Errors), row, 5, row, 8, "F", "G", "G", "x");
        }

        Assert.Equal(0, fetches);
    }

    /// <summary>
    /// The other check sites of a deferred region's body, each with the region held by a row of a selected clause body
    /// (<c>H = load(…)</c>): a name an <c>open</c> written in the body provides (c) and an <c>open</c> target's step (b),
    /// each into a declaration outside the body and into one the body declares, a path through members the body
    /// declares (a), and an alias row the body writes outside the owner that opens it (a). The recorded chain's facts were built before the body loaded and know no structure the body
    /// declares; those structures are judged all the same. The eager twin (<c>H = 0</c>) is refused before it runs; the
    /// deferred program when the region materializes, at the same span, inside the frame of the call that selected its
    /// branch.
    /// </summary>
    public static TheoryData<string, string, int, int, int, int, string, string, string, string> DeferredSites => new()
    {
        {
            "opened name",
            "Outer(p) = {\n    public Lib = {\n        public X = p + 1\n    }\n    0\n}\nF(0) = 0\nF(n) = { H = $H\n    A = { open Outer.Lib\n        X }\n    A }\nF(1)\n",
            10, 9, 10, 10, "X", "Outer.Lib", "Outer", "p"
        },
        {
            "open target step",
            "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    0\n}\nF(0) = 0\nF(n) = { H = $H\n    B = { open G.Sub\n        Q }\n    B }\nF(1)\n",
            10, 16, 10, 21, "Sub", "G", "G", "x"
        },
        {
            "opened name of a member the region declares",
            "F(0) = 0\nF(n) = { H = $H\n    Outer(p) = {\n        public Lib = {\n            public X = p + 1\n        }\n        0\n    }\n    A = { open Outer.Lib\n        X }\n    A }\nF(1)\n",
            10, 9, 10, 10, "X", "Outer.Lib", "Outer", "p"
        },
        {
            "open target step into a member the region declares",
            "F(0) = 0\nF(n) = { H = $H\n    G(x) = {\n        public Sub = {\n            public Q = 1\n            x\n        }\n        0\n    }\n    B = { open G.Sub\n        Q }\n    B }\nF(1)\n",
            10, 16, 10, 21, "Sub", "G", "G", "x"
        },
        {
            "path through members the region declares",
            "F(0) = 0\nF(n) = { H = $H\n    G(x) = {\n        public S = {\n            public W = x\n            0\n        }\n        0\n    }\n    G.S.W }\nF(1)\n",
            10, 5, 10, 10, "W", "G.S", "G", "x"
        },
        {
            // Decision 1 (2026-12-10): the alias row is judged where it is written, outside G, although the `open A`
            // that reads it is written inside G, where its own walk passes.
            "alias row the region writes outside the owner that opens it",
            "F(0) = 0\nF(n) = { H = $H\n    G(x) = {\n        public S = {\n            public Q = 1\n            x\n        }\n        B = { open A\n            Q }\n        B }\n    A = G.S\n    G(5) }\nF(1)\n",
            11, 9, 11, 12, "S", "G", "G", "x"
        },
        {
            // The owner a requirement's position names, past a nearer binder of the same name: `K` requires `Outer`'s
            // `p` through `A`, and the region's body is judged under the family level recorded at its branch.
            "requirement owner past a nearer binder the region declares",
            "F(0) = 0\nF(n) = { H = $H\n    Outer(p) = {\n        A = p\n        Mid(p) = {\n            public K = A\n            0\n        }\n        0\n    }\n    if(false, Outer.Mid.K, 1) }\nF(1)\n",
            11, 15, 11, 26, "K", "Outer.Mid", "Outer", "p"
        },
    };

    [Theory]
    [MemberData(nameof(DeferredSites))]
    public async Task DeferredRegion_JudgesEveryCheckSite_WhenItMaterializes(string name, string body, int line, int column,
        int endLine, int endColumn, string member, string receiver, string owner, string parameter)
    {
        _ = name;
        var span = new SourceSpan(line, column, endLine, endColumn);
        var message = Message(member, receiver, owner, parameter);
        var options = new RunOptions
        {
            DownloadCode = (url, _) => url == DeferredModule ? ValueTask.FromResult("public A = 1") : throw new Exception($"404: {url}"),
        };

        var eager = Assert.Single(Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync(body.Replace("$H", "0", StringComparison.Ordinal), options)).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, eager.Code);
        Assert.Equal(span, eager.Span);
        Assert.Equal(message, eager.Message);

        var deferred = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(
            body.Replace("$H", "load('" + DeferredModule + "')", StringComparison.Ordinal), options)).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, deferred.Code);
        Assert.Equal(span, deferred.Span);
        Assert.Equal("while evaluating call to F: " + message, deferred.Message);
    }

    // ── A finding without a position of its own is never dropped ──

    private const string PlainModule = "https://mods.test/plain.kat";
    private const string LibraryModule = "https://mods.test/lib.kat";

    private const string SubOwner = "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    0\n}\n";

    /// <summary>A host whose <c>trace</c> records each call, serving <see cref="PlainModule"/> and a library.</summary>
    private sealed class TracingHost
    {
        private int _fetches;

        public TracingHost()
            => Operations = HostOperations.Create(HostOperation.Create("trace", (args, _) =>
            {
                Traces.Add(SixRouteAgreement.Neutral(args[0]));
                return args[0];
            }, "x"));

        public List<string> Traces { get; } = [];

        public HostOperations Operations { get; }

        public int Fetches => Volatile.Read(ref _fetches);

        public RunOptions Options(string? library = null) => new()
        {
            AllowedHosts = ["mods.test"],
            HostOperations = Operations,
            DownloadCode = (url, _) =>
            {
                Interlocked.Increment(ref _fetches);
                return url switch
                {
                    PlainModule => ValueTask.FromResult("public K0 = 1"),
                    LibraryModule when library is not null => ValueTask.FromResult(library),
                    _ => throw new Exception($"404: {url}"),
                };
            },
        };
    }

    /// <summary>The first block written in <paramref name="row"/>, left to right.</summary>
    private static Algorithm.User? FirstBlock(Expr row) => row switch
    {
        Expr.AlgorithmExpr { Algorithm: Algorithm.User block } => block,
        Expr.Binary binary => FirstBlock(binary.Left) ?? FirstBlock(binary.Right),
        _ => null,
    };

    /// <summary>The block a deferred branch body writes in <c>D</c>'s row, or, without <c>D</c>, in its own first row.</summary>
    private static Algorithm.User WrittenBlock(Algorithm.User body)
    {
        var row = body.Properties.SingleOrDefault(static property => property.Name == "D") is { } d
            ? Assert.IsType<Algorithm.User>(d.Value).Output[0]
            : body.Output[0];
        return Assert.IsType<Algorithm.User>(FirstBlock(row));
    }

    private static Algorithm.User SecondBranchBody(Algorithm owner, string family)
        => Assert.IsType<Algorithm.User>(
            Assert.IsType<Algorithm.Conditional>(owner.Properties.Single(property => property.Name == family).Value).Branches[1].Body);

    /// <summary>
    /// An inline block a host writes as an <c>open</c> target, holding its own never-passing path: <c>M</c>'s body reads
    /// <c>Outer.K</c>, and <c>K</c> requires <c>Outer</c>'s <c>n</c>. Only the optional alias row has a position.
    /// </summary>
    private static Expr.AlgorithmExpr HostOpenBlock(SourceSpan? aliasRow = null)
    {
        var member = new Algorithm.User(null, [], [],
            [new Property("Leaf", new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.Num(1)])), IsPublic: true)],
            new OutputBundle([new Expr.Resolve("n")]));
        var owner = new Algorithm.User(null, [new CaptureParameterPattern("n")], [],
            [new Property("K", member, IsPublic: true)], new OutputBundle([new Expr.Num(0)]));
        var read = new Expr.DotCall(new Expr.Resolve("Outer"), "K", null);
        var target = aliasRow.HasValue ? new Expr.DotCall(read, "Leaf", null) { Span = aliasRow } : read;
        var reader = new Algorithm.User(null, [], [], [], new OutputBundle([target]));
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("Outer", owner, IsPublic: false), new Property("M", reader, IsPublic: true)], new OutputBundle([])));
    }

    private static void AssertMaterializationRefusal(EvalResult<Result> result, SourceSpan span, string frame, string message)
    {
        Assert.True(result.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(result.Error.UnwrapContext());
        var diagnostic = Assert.Single(failure.Diagnostics);
        Assert.Equal((DiagnosticCode.LocalOnlyProperty, span, message), (diagnostic.Code, diagnostic.Span, diagnostic.Message));
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal((KatLangErrorCode.LocalOnlyProperty, span), (error.Code, error.Span));
        Assert.Equal(frame + message, error.Message.ReplaceLineEndings("\n"));
    }

    /// <summary>
    /// HOST CONTENT A DEFERRED BODY HOLDS. The one way a read without a written span reaches the judgment from a public
    /// front-end entry, beside module content: a host edits the tree <see cref="Parser.ParseAsync(string, RunOptions?)"/>
    /// returned before the deferred region is selected, through a list the provisional body shares with the region's raw
    /// body — the open list of a block the body writes (the X-07 route). An <c>open</c> target the host adds there is
    /// judged when the region materializes; a read it makes that can never pass — the target's own step, or a path
    /// inside an inline block the host writes as the target — has no span and is reported at the NEAREST ENCLOSING
    /// POSITION: a located alias row, the declaration the block is written in, or the selected clause declaration.
    /// The body does not run now: no trace. The synchronous family has no such route: it refuses a tree carrying a
    /// deferred region before evaluating anything.
    /// </summary>
    [Theory]
    [InlineData("open target step, in a declaration")]
    [InlineData("path in a host-written open block, in a declaration")]
    [InlineData("path in a positioned alias row, in a declaration")]
    [InlineData("path in a host-written open block, outside every declaration")]
    [InlineData("open target step, outside every declaration")]
    public async Task HostContentOfADeferredBody_IsReportedAtTheNearestEnclosingPosition(string shape)
    {
        var declared = !shape.EndsWith("outside every declaration", StringComparison.Ordinal);
        // For an inline target the host introduces the only local-only member after parsing.
        var hostBlock = shape.StartsWith("path", StringComparison.Ordinal);
        var source = (hostBlock ? SubOwner.Replace("        x\n", "        0\n", StringComparison.Ordinal) : SubOwner)
            + "H(0) = 0\nH(n) = {\n    open '" + PlainModule + "'\n"
            + (declared ? "    D = { 4 } + 1\n    trace(1) + D\n" : "    trace(1) + { 4 } + 1\n") + "}\nH(1)";
        var aliasRow = shape.Contains("positioned alias", StringComparison.Ordinal) ? new SourceSpan(11, 9, 11, 14) : (SourceSpan?)null;
        var (target, message) = hostBlock
            ? ((Expr)HostOpenBlock(aliasRow), Message("K", "Outer", "Outer", "n"))
            : (new Expr.DotCall(new Expr.Resolve("G"), "Sub", null), Message("Sub", "G", "G", "x"));
        // The alias row supplied by the host, D's declaration, or the selected H(n) declaration.
        var span = aliasRow ?? (declared ? new SourceSpan(11, 5, 11, 6) : new SourceSpan(9, 1, 9, 2));
        var host = new TracingHost();
        var parsed = await SourceProvenance.ParseValidAsync(source, host.Options());
        var block = WrittenBlock(SecondBranchBody(parsed.Root, "H"));
        Assert.IsAssignableFrom<IList<Expr>>(block.Opens).Add(target);
        var tree = new Expr.AlgorithmExpr(parsed.Root);

        Assert.Throws<InvalidOperationException>(() => Evaluator.Run(tree, host.Operations, limits: null, randomSeed: null, CancellationToken.None));
        var result = await Evaluator.RunAsync(tree, host.Operations, limits: null, randomSeed: null, CancellationToken.None);

        AssertMaterializationRefusal(result, span, "while evaluating call to H: ", message);
        Assert.Empty(host.Traces);
        Assert.Equal(1, host.Fetches);
    }

    /// <summary>
    /// The control: a valid <c>open</c> target added the same way leaves the body to run, as before.
    /// </summary>
    [Fact]
    public async Task HostContentOfADeferredBody_ThatCanPass_RunsTheBody()
    {
        var host = new TracingHost();
        var parsed = await SourceProvenance.ParseValidAsync(
            "L = { public Q = 1 }\nH(0) = 0\nH(n) = {\n    open '" + PlainModule + "'\n    D = { 4 } + 1\n    trace(1) + D\n}\nH(1)",
            host.Options());
        Assert.IsAssignableFrom<IList<Expr>>(WrittenBlock(SecondBranchBody(parsed.Root, "H")).Opens).Add(new Expr.Resolve("L"));

        var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root), host.Operations, limits: null,
            randomSeed: null, CancellationToken.None);

        Assert.False(result.IsError, result.IsError ? KatLangError.FromEvalError(result.Error).Message : null);
        Assert.Equal("6", SixRouteAgreement.Neutral(result.Value!));
        Assert.Equal(["1"], host.Traces);
    }

    /// <summary>
    /// MODULE CONTENT carries no locations: a read in it is reported at its IMPORT SITE. A module a declaration holds
    /// (<c>M = load(…)</c>) is located at that declaration; a deferred region of a family a module declares at the load
    /// directive that imported the module — host content its raw body holds included. (A module opened in expression
    /// position: <see cref="ImportedSiblingAliasRows_EachReportAtTheImportSite"/>.) Neither has a synchronous route: the
    /// synchronous engine loads no module.
    /// </summary>
    [Fact]
    public async Task ModuleContent_IsReportedAtItsImportSite()
    {
        const string module = "G(x) = { F(z) = z + x\n    0 }\nA = G.F\npublic Q = 5";
        var held = "M = load('" + LibraryModule + "')\nM.Q";
        var host = new TracingHost();
        Assert.Throws<InvalidOperationException>(() => KatLangEngine.Run(held, host.Options(module)));
        var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(held, host.Options(module))).Errors);
        AssertTheRead(error, 1, 1, 1, 2, "F", "G", "G", "x");

        const string library = SubOwner + "public H(0) = 0\npublic H(n) = {\n    open '" + PlainModule + "'\n    D = { 4 } + 1\n    D\n}";
        var family = new TracingHost();
        var parsed = await SourceProvenance.ParseValidAsync("M = load('" + LibraryModule + "')\nM.H(1)", family.Options(library));
        var loaded = parsed.Root.Properties.Single(static property => property.Name == "M").Value;
        Assert.IsAssignableFrom<IList<Expr>>(WrittenBlock(SecondBranchBody(loaded, "H")).Opens)
            .Add(new Expr.DotCall(new Expr.Resolve("G"), "Sub", null));

        var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root), family.Operations, limits: null,
            randomSeed: null, CancellationToken.None);

        // The load call that imported the module.
        AssertMaterializationRefusal(result, new SourceSpan(1, 5, 1, 13 + LibraryModule.Length), "while evaluating dotCall .H of M: ",
            Message("Sub", "G", "G", "x"));
        Assert.Equal(2, family.Fetches);
    }

    [Fact]
    public async Task IsolatedImportView_ReportsAnUnlocatedFinding_OnlyWhenValidated()
    {
        const string module = "G(x) = { F(z) = z + x\n    0 }\nA = G.F\n5";
        var parsed = await SourceProvenance.ParseAllowingNeverPassingReadsAsync("M = load('" + LibraryModule + "')\n1",
            new TracingHost().Options(module));
        var view = parsed.Root.Properties.Single(property => property.Name == "M").Value;
        var diagnostics = new DiagnosticBag();
        NeverPassingReadValidator.Validate(view, diagnostics, hostOperations: null);
        var finding = Assert.Single(diagnostics);
        Assert.Equal(DiagnosticCode.LocalOnlyProperty, finding.Code);
        Assert.Equal(Message("F", "G", "G", "x"), finding.Message);
        Assert.Null(finding.Span);

        // A host can hand this same module tree to either evaluator. Neither entry elaborates it.
        var tree = new Expr.AlgorithmExpr(view);
        foreach (var result in new[] { Evaluator.Run(tree), await Evaluator.RunAsync(tree) })
        {
            Assert.False(result.IsError);
            Assert.Equal(new Result.Atom(5), result.Value);
        }
    }
}
