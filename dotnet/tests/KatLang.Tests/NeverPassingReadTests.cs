using System.Runtime.CompilerServices;
using KatLang.Evaluation;

namespace KatLang.Tests;

/// <summary>
/// THE NEVER-PASSING READ (owner decision of 2026-12-09, Option B; <c>ownership-and-lookup.md</c>, Accessibility and
/// RES-08; Lean <c>KatLang.neverPassingReads</c>). A read that can never pass its owner's access check is a program
/// error, reported before the program runs, like an unknown name or a missing member: a written dot path whose
/// receiver is a statically known declaration (directly, or through transparent references or an <c>open</c>) and
/// whose selected member is local-only on a parameter or clause binder of an owner that can never be active where the
/// path is written, or (owner decision of 2026-12-11, question 1 (a)) whose step selects a member declared only inside
/// clause branches, which a clause family never exposes. Before selection, the written text of a clause that loads a
/// module is judged for the reads no module can change (owner decision of 2026-12-11, question 2 (c); MOD-10). These
/// are the decisions' examples and their controls, on the C# side of the comparison: the public runs
/// (<see cref="KatLangEngine.Run(string, RunOptions?)"/> and <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>)
/// refuse each with <see cref="KatLangErrorCode.LocalOnlyProperty"/> at the written read, naming the member, the owner
/// and the parameter (for a branch-only step, the member and its receiver, in the evaluator's words), before any
/// evaluation (no evaluator run starts, no host operation is called); the editor's front-end diagnostics carry the
/// same report; every control runs as before. The Lean side,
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
        { "branchMemberAlgorithmStep", "F(0) = 0\nF(n) = {\n  public Algorithm = n\n  0\n}\nif(false, F.Algorithm, 3)" },
        { "branchMemberAliasRow", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nA = F.Box\n7" },
        { "branchMemberArgument", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nH(f) = 3\nH(F.Box)" },
        { "branchMemberDeconstructionSource", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\na, b = F.Box.K, 2\n7" },
        { "branchMemberInsideItsBranch", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  if(n == 1, Box.K, F.Box.K)\n}\nF(1)" },
        { "branchMemberLoopSetup", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nF.Box.repeat(0)" },
        { "branchMemberOfABlock", "Outer = {\n  public F(0) = 0\n  public F(n) = {\n    public Box = n\n    0\n  }\n}\nif(false, Outer.F.Box, 3)" },
        { "branchMemberOpenedHead", "open L\nL = {\n  public F(0) = 0\n  public F(n) = {\n    public Box = n\n    0\n  }\n}\nif(false, F.Box, 3)" },
        { "branchMemberOutside", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nif(false, F.Box.K, 3)" },
        { "branchMemberPropertyBody", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nQ = { public H(k) = if(false, F.Box.K, k) }\nQ.H(1)" },
        { "branchMemberRuntimeReceiver", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nUse(f) = f.Box.K\nUse(F)" },
        { "branchMemberTaken", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nF.Box.K" },
        { "branchMemberThroughReference", "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\nR = F\nif(false, R.Box.K, 3)" },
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

    /// <summary>
    /// Every refused witness whose step selects a member declared only inside clause branches (owner decision of
    /// 2026-12-11, question 1 (a)): the written read's span, and the member and the receiver as written the report names.
    /// The report is the evaluator's refusal of that step when it runs (<see cref="BranchOnlyMessage"/>).
    /// </summary>
    public static TheoryData<string, int, int, int, int, string, string> BranchOnlyRefusals => new()
    {
        { "branchMemberOutside", 9, 11, 9, 16, "Box", "F" },
        { "branchMemberTaken", 9, 1, 9, 6, "Box", "F" },
        { "branchMemberThroughReference", 10, 11, 10, 16, "Box", "R" },
        { "branchMemberAliasRow", 9, 5, 9, 10, "Box", "F" },
        { "branchMemberPropertyBody", 9, 31, 9, 36, "Box", "F" },
        { "branchMemberArgument", 10, 3, 10, 8, "Box", "F" },
        { "branchMemberLoopSetup", 9, 1, 9, 6, "Box", "F" },
        { "branchMemberAlgorithmStep", 6, 11, 6, 22, "Algorithm", "F" },
        { "branchMemberOfABlock", 8, 11, 8, 22, "Box", "Outer.F" },
        { "branchMemberOpenedHead", 9, 11, 9, 16, "Box", "F" },
        { "branchMemberDeconstructionSource", 9, 8, 9, 13, "Box", "F" },
        // Inside the family's own branch: the family still exposes no member, wherever the step is written.
        { "branchMemberInsideItsBranch", 7, 21, 7, 26, "Box", "F" },
    };

    /// <summary>The controls: nothing is refused before running, and each runs to its value.</summary>
    public static TheoryData<string, string> Controls => new()
    {
        { "memberWithoutParameter", "6" },
        { "readInsideOwner", "6" },
        { "openTargetStepInsideOwner", "1" },
        { "openedNameInsideOwner", "5" },
        { "clauseBinderInsideBranch", "2" },
        { "aliasRowInsideOwner", "1" },
        { "ownerPastNearerBinderInsideOwner", "1" },
        { "ownerPastNearerBinderIsClauseBinder", "1" },
        { "ownerPastNearerBinderIsHoistedOwner", "5" },
    };

    private static string Source(string name) => (string)Witnesses.Single(row => (string)row[0] == name)[1];

    private static string Message(string member, string receiver, string owner, string parameter)
        => $"Property '{member}' on `{receiver}` is local-only because it depends on parameter '{parameter}' of `{owner}`, "
            + $"and no call of `{owner}` can be active where this read is written.";

    /// <summary>The evaluator's refusal of a step that selects a member declared only inside clause branches.</summary>
    private static string BranchOnlyMessage(string member, string receiver)
        => $"Property '{member}' on `{receiver}` is local-only because properties defined inside conditional algorithms are "
            + "not publicly visible.";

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
        => AssertRunRefuses(name, new SourceSpan(line, column, endLine, endColumn), Message(member, receiver, owner, parameter));

    /// <summary>The same for a step that selects a member declared only inside clause branches.</summary>
    [Theory]
    [MemberData(nameof(BranchOnlyRefusals))]
    public void Run_RefusesABranchOnlyRead_BeforeAnyEvaluation(string name, int line, int column, int endLine, int endColumn,
        string member, string receiver)
        => AssertRunRefuses(name, new SourceSpan(line, column, endLine, endColumn), BranchOnlyMessage(member, receiver));

    private static void AssertRunRefuses(string name, SourceSpan span, string message)
    {
        var marks = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("mark", (a, _) => { marks++; return a[0]; }, "x")),
        };
        using var activation = TickCounterTestSeam.Activate(0);
        var seam = Assert.IsType<TickCounterTestSeam>(TickCounterTestSeam.Current);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Source(name) + "\nmark(1)", options));

        AssertReport(Assert.Single(failure.Errors), span, message);
        Assert.Equal(0, seam.Runs);
        Assert.Equal(0, marks);
    }

    /// <summary>The asynchronous public run, with an asynchronous host operation: the same refusal, nothing evaluated.</summary>
    [Theory]
    [MemberData(nameof(Refusals))]
    public Task RunAsync_RefusesTheRead_BeforeAnyEvaluation(string name, int line, int column, int endLine,
        int endColumn, string member, string receiver, string owner, string parameter)
        => AssertRunAsyncRefuses(name, new SourceSpan(line, column, endLine, endColumn), Message(member, receiver, owner, parameter));

    [Theory]
    [MemberData(nameof(BranchOnlyRefusals))]
    public Task RunAsync_RefusesABranchOnlyRead_BeforeAnyEvaluation(string name, int line, int column, int endLine,
        int endColumn, string member, string receiver)
        => AssertRunAsyncRefuses(name, new SourceSpan(line, column, endLine, endColumn), BranchOnlyMessage(member, receiver));

    private static async Task AssertRunAsyncRefuses(string name, SourceSpan span, string message)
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

        AssertReport(Assert.Single(failure.Errors), span, message);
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
        => AssertEditorReports(name, new SourceSpan(line, column, endLine, endColumn), Message(member, receiver, owner, parameter));

    [Theory]
    [MemberData(nameof(BranchOnlyRefusals))]
    public void EditorDiagnostics_CarryTheBranchOnlyRefusal(string name, int line, int column, int endLine, int endColumn,
        string member, string receiver)
        => AssertEditorReports(name, new SourceSpan(line, column, endLine, endColumn), BranchOnlyMessage(member, receiver));

    private static void AssertEditorReports(string name, SourceSpan span, string message)
    {
        var parsed = Parser.Parse(Source(name));

        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.LocalOnlyProperty, diagnostic.Code);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        AssertReport(KatLangError.FromDiagnostic(diagnostic), span, message);
        Assert.NotNull(KatLang.Semantics.SemanticModelBuilder.Build(parsed));
    }

    /// <summary>
    /// The report of a branch-only read is the evaluator's refusal of the same step: on the tree a host hands the
    /// evaluator, a taken read fails with the same message at the same span (sync and async), and every untaken one runs
    /// to the value the front end now refuses (Lean's <c>runResult</c> guards beside the same trees).
    /// </summary>
    [Theory]
    [InlineData("branchMemberTaken", null)]
    [InlineData("branchMemberLoopSetup", null)]
    [InlineData("branchMemberOutside", "3")]
    [InlineData("branchMemberThroughReference", "3")]
    [InlineData("branchMemberAliasRow", "7")]
    [InlineData("branchMemberPropertyBody", "1")]
    [InlineData("branchMemberArgument", "3")]
    [InlineData("branchMemberAlgorithmStep", "3")]
    [InlineData("branchMemberOfABlock", "3")]
    [InlineData("branchMemberOpenedHead", "3")]
    [InlineData("branchMemberDeconstructionSource", "7")]
    [InlineData("branchMemberInsideItsBranch", "1")]
    public async Task BranchOnlyRead_IsTheEvaluatorsRefusalOfTheStep(string name, string? untakenValue)
    {
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(Source(name));
        var report = KatLangError.FromDiagnostic(Assert.Single(parsed.Diagnostics));
        var tree = new Expr.AlgorithmExpr(parsed.Root);

        foreach (var evaluated in new[] { Evaluator.Run(tree), await Evaluator.RunAsync(tree) })
        {
            if (untakenValue is not null)
            {
                Assert.False(evaluated.IsError, evaluated.IsError ? KatLangError.FromEvalError(evaluated.Error).Message : null);
                Assert.Equal(untakenValue, SixRouteAgreement.Neutral(evaluated.Value!));
                continue;
            }

            Assert.True(evaluated.IsError);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(evaluated.Error.UnwrapContext());
            Assert.Equal(PropertyExposure.LocalOnlyConditionalAlgorithm, refusal.Exposure);
            var error = KatLangError.FromEvalError(evaluated.Error);
            Assert.Equal((report.Code, report.Span, report.Message), (error.Code, error.Span, error.Message));
        }
    }

    private static void AssertTheRead(KatLangError error, int line, int column, int endLine, int endColumn,
        string member, string receiver, string owner, string parameter)
        => AssertReport(error, new SourceSpan(line, column, endLine, endColumn), Message(member, receiver, owner, parameter));

    private static void AssertReport(KatLangError error, SourceSpan span, string message)
    {
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(span, error.Span);
        Assert.Equal(message, error.Message);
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
    /// written inside their owners, a member that requires a clause binder read inside the clause (not through the
    /// family, so no branch-only step), an alias row written inside its owner and opened there (each judged where it is
    /// written, inside the owner), and a member whose requirement's owner lies past a nearer binder of the same name,
    /// read where that owner is on the chain (inside it, inside the clause whose binder it is, in a hoisted source of it).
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
    /// accepts the program and the run refuses the read when it is made; so does <c>Use(f) = f.Box.K</c>, handed the
    /// family whose branches alone declare <c>Box</c>.
    /// </summary>
    [Theory]
    [InlineData("runtimeReceiver", "F")]
    [InlineData("branchMemberRuntimeReceiver", "Box")]
    public async Task RuntimeReceiver_IsRefusedWhenTheReadRuns(string name, string member)
    {
        SourceProvenance.ParseValid(Source(name));
        foreach (var run in new[] { KatLangEngine.Run(Source(name)), await KatLangEngine.RunAsync(Source(name)) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(member, Assert.IsType<EvalError.LocalOnlyProperty>(error.InnermostEvalError).PropertyName);
        }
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
        var origin = new RelatedModuleLocation(DeferredModule, null, null);
        var first = $"[while loading {DeferredModule}] " + Message("F", "G", "G", "x");
        var second = $"[while loading {DeferredModule}] " + Message("F", "J", "J", "p");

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
            Assert.Equal(origin, error.RelatedModule);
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
                Assert.Equal(origin, error.RelatedModule);
            });
        }

        Assert.Equal(1, fetches);
    }

    /// <summary>
    /// A deferred-region witness and its EAGER TWIN: <c>$OPEN</c> is the clause's <c>open</c> of
    /// <see cref="DeferredModule"/>, <c>$MODULE</c> the same module as one target of an <c>open</c> list, and <c>$LOAD</c>
    /// a plain-value load of it; the twin writes the module's content (<c>public A = 1</c>, what
    /// <see cref="CountingOptions"/> serves) in their place, so every read keeps its line and column.
    /// </summary>
    private static (string Deferred, string Eager) DeferredAndEager(string program) => (
        program.Replace("$OPEN", "open '" + DeferredModule + "'", StringComparison.Ordinal)
            .Replace("$MODULE", "'" + DeferredModule + "'", StringComparison.Ordinal)
            .Replace("$LOAD", "load('" + DeferredModule + "')", StringComparison.Ordinal),
        program.Replace("$OPEN", "open { public A = 1 }", StringComparison.Ordinal)
            .Replace("$MODULE", "{ public A = 1 }", StringComparison.Ordinal)
            .Replace("$LOAD", "{ public A = 1 }", StringComparison.Ordinal));

    /// <summary>Options whose downloader serves <paramref name="module"/> for <see cref="DeferredModule"/> and counts every fetch.</summary>
    private static RunOptions CountingOptions(StrongBox<int> fetches, string module = "public A = 1") => new()
    {
        DownloadCode = (url, _) =>
        {
            Interlocked.Increment(ref fetches.Value);
            return url == DeferredModule ? ValueTask.FromResult(module) : throw new Exception($"404: {url}");
        },
    };

    private const string Owner = "G(x) = {\n    public F(z) = z + x\n    0\n}\n";

    private const string Family = "F(0) = 0\nF(n) = {\n  public Box = {\n    public K = n\n    0\n  }\n  Box.K\n}\n";

    /// <summary>
    /// BEFORE SELECTION (owner decision of 2026-12-11, question 2 (c)): the written text of a clause body that loads a
    /// module is judged, as the program is parsed, for the reads that can never pass and that no module of the clause
    /// can change. The owner walk finds the head without consulting any <c>open</c>, no step goes through an opened name
    /// or a load value the clause writes (a module the program itself loads is text it already has: owner decision of
    /// 2026-12-12, option (b)), and every check is on a declaration whose requirements the written text fixes: one
    /// written outside the clause, or one the clause writes that reads nothing a module may change. A branch-only step
    /// (owner decision of 2026-12-11, question 1 (a)) qualifies the same way. Each such read is refused before the program
    /// runs, at its written span with its message; the clause is never selected (<c>H(0)</c>, which gave 42), and nothing
    /// is fetched.
    /// </summary>
    public static TheoryData<string, string, int, int, int, int, string> RefusedBeforeSelection => new()
    {
        { "decision witness", Owner + "H(0) = 42\nH(n) = {\n    $OPEN\n    G.F(n)\n}\n", 8, 5, 8, 11, Message("F", "G", "G", "x") },
        { "member of a block that heads an open target", "H(0) = 42\nH(n) = {\n    open { public S(x) = {\n        public Sub = {\n            public V = 1\n            x\n        }\n        0\n    }\n    0 }.S.Sub, $MODULE\n    n\n}\n", 3, 10, 10, 14, Message("Sub", "{ … }.S", "S", "x") },
        { "plain-value load beside the read", Owner + "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    G.F(n)\n}\n", 8, 5, 8, 11, Message("F", "G", "G", "x") },
        { "branch-only step", Family + "H(0) = 42\nH(n) = {\n    $OPEN\n    if(false, F.Box.K, n)\n}\n", 12, 15, 12, 20, BranchOnlyMessage("Box", "F") },
        { "branch-only step of a family the clause declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    B(0) = 0\n    B(m) = {\n        public Box = m\n        0\n    }\n    if(false, B.Box, n)\n}\n", 9, 15, 9, 20, BranchOnlyMessage("Box", "B") },
        { "branch-only step through a reference the clause writes", Family + "H(0) = 42\nH(n) = {\n    $OPEN\n    R = F\n    if(false, R.Box.K, n)\n}\n", 13, 15, 13, 20, BranchOnlyMessage("Box", "R") },
        { "through a reference the clause writes", Owner + "H(0) = 42\nH(n) = {\n    $OPEN\n    R = G\n    R.F(n)\n}\n", 9, 5, 9, 11, Message("F", "R", "G", "x") },
        { "alias row", Owner + "H(0) = 42\nH(n) = {\n    $OPEN\n    R = G.F\n    n\n}\n", 8, 9, 8, 12, Message("F", "G", "G", "x") },
        { "open target step", "G(x) = {\n    public Sub = {\n        public Q = 1\n        x\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = { open G.Sub\n        Q }\n    B\n}\n", 11, 16, 11, 21, Message("Sub", "G", "G", "x") },
        { "member the clause declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W(z) = z + x\n        0\n    }\n    S.W(n)\n}\n", 8, 5, 8, 11, Message("W", "S", "S", "x") },
        { "path through members the clause declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    G(x) = {\n        public S = {\n            public W = x\n            0\n        }\n        0\n    }\n    G.S.W\n}\n", 11, 5, 11, 10, Message("W", "G.S", "G", "x") },
        { "member of a block the clause writes", "H(0) = 42\nH(n) = {\n    $OPEN\n    { S(x) = {\n        public W = x\n        0\n    }\n    0 }.S.W\n}\n", 4, 5, 8, 12, Message("W", "{...}.S", "S", "x") },
        { "open target step into a member the clause declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    G(x) = {\n        public Sub = {\n            public Q = 1\n            x\n        }\n        0\n    }\n    B = { open G.Sub\n        Q }\n    B\n}\n", 11, 16, 11, 21, Message("Sub", "G", "G", "x") },
        { "target of the clause's own open, beside the module", "H(0) = 42\nH(n) = {\n    open G.Sub, $MODULE\n    G(x) = {\n        public Sub = {\n            public Q = 1\n            x\n        }\n        0\n    }\n    n\n}\n", 3, 10, 3, 15, Message("Sub", "G", "G", "x") },
        // Judged where it is written, outside G, although the `open R` that reads it is written inside G, where it passes.
        { "alias row of a member the clause declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    G(x) = {\n        public S = {\n            public Q = 1\n            x\n        }\n        B = { open R\n            Q }\n        B\n    }\n    R = G.S\n    G(5)\n}\n", 13, 9, 13, 12, Message("S", "G", "G", "x") },
        // The owner a requirement's position names, past a nearer binder of the same name: `K` requires `Outer`'s `p`.
        { "requirement owner past a nearer binder", "H(0) = 42\nH(n) = {\n    $OPEN\n    Outer(p) = {\n        M = p\n        Mid(p) = {\n            public K = M\n            0\n        }\n        0\n    }\n    if(false, Outer.Mid.K, n)\n}\n", 12, 15, 12, 26, Message("K", "Outer.Mid", "Outer", "p") },
        // What forwarding passes on is a binding the written names already have: `T` takes `S`'s `x` whatever is opened.
        { "requirement passed on to a callee with a written list", "H(0) = 42\nH(n) = {\n    $OPEN\n    T(x) = x * 2\n    S(x) = {\n        public W = T + 1\n        0\n    }\n    S.W\n}\n", 9, 5, 9, 8, Message("W", "S", "S", "x") },
        // The nearest level that provides a name decides it (RES-02), so the module the clause opens cannot supply this A.
        { "member that reads a name a nearer written open provides", "L = { public A = 1 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = { open L\n        public W = x + A\n        0\n    }\n    S.W\n}\n", 9, 5, 9, 8, Message("W", "S", "S", "x") },
        // A load value supplies no bare name, so the list `T` infers is the one the text gives it.
        { "inferred parameter beside a plain-value load", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    T = x * 2\n    S(x) = {\n        public W = T + 1\n        0\n    }\n    S.W\n}\n", 9, 5, 9, 8, Message("W", "S", "S", "x") },
        // Classified with the whole text, whatever the text reads: nothing reads the outer block's row, whose inner block
        // writes a path.
        { "read beside a block whose own row nothing reads", "L = { public X = 1 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x\n        0\n    }\n    if(false, { public T = 1\n        { P = L.X\n        2 }.P }.T + S.W, n)\n}\n", 11, 21, 11, 24, Message("W", "S", "S", "x") },
        { "read beside a deconstruction that writes blocks nothing reads", "L = { public X = 1 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x\n        0\n    }\n    a, b = { public T = 1\n        { P = 1\n        { Q = L.X\n        2 }.Q }.P }.T, 1\n    if(false, a + S.W, n)\n}\n", 13, 19, 13, 22, Message("W", "S", "S", "x") },
        { "path written inside a declaration it goes through", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    P = {\n        public B(x) = {\n            public C = x\n            2\n        }\n        if(false, P.B.C, 1)\n    }\n    P\n}\n", 9, 19, 9, 24, Message("C", "P.B", "B", "x") },
        { "member a nested clause that loads a module declares", "H(0) = 42\nH(n) = {\n    $OPEN\n    D(0) = 7\n    D(j) = {\n        Tmp = $LOAD\n        S(x) = {\n            public W = x + n\n            0\n        }\n        S.W\n    }\n    D(n)\n}\n", 11, 9, 11, 12, Message("W", "S", "S", "x") },
        // A block infers from its own rows alone: what the clause's row reads beside it changes nothing in it.
        { "inferred parameter of a block beside a path through a load value", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    if(false, { public K = y\n        y }.K, Tmp.A)\n}\n", 4, 15, 5, 14, "Property 'K' on `{...}` is local-only because it depends on parameter 'y', and no call of its owner can be active where this read is written." },
        { "read in a nested clause that loads a module too", Owner + "H(0) = 42\nH(n) = {\n    $OPEN\n    D(0) = 7\n    D(j) = {\n        Tmp = $LOAD\n        G.F(j)\n    }\n    D(n)\n}\n", 11, 9, 11, 15, Message("F", "G", "G", "x") },
    };

    /// <summary>
    /// The asynchronous public run refuses each before it runs and fetches nothing; the editor's diagnostics
    /// (<see cref="Parser.ParseAsync(string, RunOptions?)"/>, which editor tooling and the CLI read) carry the same report
    /// at the same position, and the semantic model is built. The synchronous entry points cannot load a module: they
    /// refuse a downloader before processing anything, so nothing is fetched there either, and the synchronous witness is
    /// the eager twin, refused with the same report.
    /// </summary>
    [Theory]
    [MemberData(nameof(RefusedBeforeSelection))]
    public async Task DeferredRegion_AReadNoModuleCanChange_IsRefusedBeforeSelection(string name, string program, int line,
        int column, int endLine, int endColumn, string message)
    {
        _ = name;
        var span = new SourceSpan(line, column, endLine, endColumn);
        var (deferred, eager) = DeferredAndEager(program + "H(0)");
        var fetches = new StrongBox<int>();
        var options = CountingOptions(fetches);

        AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, options)).Errors),
            span, message);
        var parsed = await Parser.ParseAsync(deferred, options);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        AssertReport(KatLangError.FromDiagnostic(diagnostic), span, message);
        Assert.NotNull(KatLang.Semantics.SemanticModelBuilder.Build(parsed));
        Assert.Throws<InvalidOperationException>(() => KatLangEngine.Run(deferred, options));
        Assert.Throws<InvalidOperationException>(() => Parser.Parse(deferred, options));
        Assert.Equal(0, fetches.Value);

        AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors), span, message);
    }

    /// <summary>Every read of one clause that no module can change is reported, each at its own span, in source order.</summary>
    [Fact]
    public async Task DeferredRegion_EveryReadNoModuleCanChange_IsReported()
    {
        var (deferred, eager) = DeferredAndEager(
            Owner + "H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x\n        0\n    }\n    G.F(n) + S.W + M.F(n) + S.W + G.F(1)\n}\nH(0)");
        var fetches = new StrongBox<int>();
        (SourceSpan?, string)[] expected =
        [
            (new SourceSpan(12, 5, 12, 11), Message("F", "G", "G", "x")),
            (new SourceSpan(12, 14, 12, 17), Message("W", "S", "S", "x")),
            (new SourceSpan(12, 29, 12, 32), Message("W", "S", "S", "x")),
            (new SourceSpan(12, 35, 12, 41), Message("F", "G", "G", "x")),
        ];

        var refused = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, CountingOptions(fetches)));
        Assert.Equal(expected, refused.Errors.Select(static error => (error.Span, error.Message)));
        Assert.Equal(0, fetches.Value);

        // The twin also refuses the head no level declares, which the clause leaves to its module (M.F).
        Assert.Contains(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors,
            static error => error.Code == KatLangErrorCode.UndeclaredIdentifier);
    }

    /// <summary>
    /// What a module of the clause can change waits for selection (owner decision of 2026-12-11, question 2 (c)): a head
    /// no level declares (the decision's <c>M.F(n)</c>: the module may supply <c>M</c>), a path through a load value
    /// (<c>Tmp</c>), and a member the clause declares that reads a name the module may supply, directly (<c>A</c>), as the
    /// fallback of an edge, past a written <c>open</c> farther out than the module's, through a callee whose inferred list
    /// the module may shorten, or through a load value. Unselected, the clause fetches nothing and the program runs to 42.
    /// Selected, with a module under which the read can never pass, the read is refused when the region materializes,
    /// before its body runs, inside the frame of the call that selected it. The entire path must qualify. A fixed
    /// destination reached through an opened name or a changeable member still waits for selection.
    /// </summary>
    public static TheoryData<string, string, string, int, int, int, int, string> RefusedAtSelection => new()
    {
        { "undeclared head", "H(0) = 42\nH(n) = {\n    $OPEN\n    M.F(n)\n}\n", "public M(x) = {\n    public F(z) = z + x\n    0\n}", 4, 5, 4, 11, Message("F", "M", "M", "x") },
        { "reference outside the clause through an opened name", "open L\nL = {\n    public F(0) = 0\n    public F(n) = { public Box = n\n        0 }\n}\nR = F\nH(0) = 42\nH(n) = {\n    $OPEN\n    R.Box\n}\n", "public A = 1", 11, 5, 11, 10, BranchOnlyMessage("Box", "R") },
        { "member reference outside the clause through an opened name", "open L\nL = {\n    public F(0) = 0\n    public F(n) = { public Box = n\n        0 }\n}\nP = { public R = F }\nH(0) = 42\nH(n) = {\n    $OPEN\n    P.R.Box\n}\n", "public A = 1", 11, 5, 11, 12, BranchOnlyMessage("Box", "P.R") },
        { "undeclared head of a branch-only step", "H(0) = 42\nH(n) = {\n    $OPEN\n    F.Box\n}\n", "public F(0) = 0\npublic F(n) = {\n    public Box = n\n    0\n}", 4, 5, 4, 10, BranchOnlyMessage("Box", "F") },
        { "path through a load value", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp.G.F(n)\n}\n", "public G(x) = {\n    public F(z) = z + x\n    0\n}", 4, 5, 4, 15, Message("F", "Tmp.G", "G", "x") },
        { "member that reads an undeclared name", "H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x + A\n        0\n    }\n    S.W\n}\n", "public A = 1", 8, 5, 8, 8, Message("W", "S", "S", "x") },
        { "member with a written list that reads an undeclared name", "H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W(z) = z + x + A\n        0\n    }\n    S.W(n)\n}\n", "public A = 1", 8, 5, 8, 11, Message("W", "S", "S", "x") },
        { "member whose edge may fall back to an undeclared name", "H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x.A\n        0\n    }\n    S.W\n}\n", "public A(v) = v", 8, 5, 8, 8, Message("W", "S", "S", "x") },
        { "member that opens the module nearer than a written open", "L = { public A = 1 }\nH(0) = 42\nH(n) = {\n    open L\n    S(x) = { $OPEN\n        public W = x + A\n        0\n    }\n    S.W\n}\n", "public A = 2", 9, 5, 9, 8, Message("W", "S", "S", "x") },
        { "member that reads through a load value", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    S(x) = {\n        public W = x + Tmp.A\n        0\n    }\n    S.W\n}\n", "public A = 1", 8, 5, 8, 8, Message("W", "S", "S", "x") },
        { "path through a member that reads through a load value", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    P = {\n        public B(x) = {\n            public C = x\n            Tmp.A\n        }\n        if(false, P.B.C, 1)\n    }\n    P\n}\n", "public A = 1", 9, 19, 9, 24, Message("C", "P.B", "B", "x") },
        { "reference through a member that reads through a load value", "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    P = {\n        public B(x) = {\n            public C = x\n            Tmp.A\n        }\n        0\n    }\n    R = P.B\n    R.C\n}\n", "public A = 1", 12, 5, 12, 8, Message("C", "R", "B", "x") },
        { "member that lifts an inferred parameter", "H(0) = 42\nH(n) = {\n    $OPEN\n    T = x * 2\n    S(x) = {\n        public W = T + 1\n        0\n    }\n    S.W\n}\n", "public A = 1", 9, 5, 9, 8, Message("W", "S", "S", "x") },
    };

    [Fact]
    public async Task DeferredRegion_UnrelatedSignatureCycle_DoesNotDelayAWrittenCapture()
    {
        const string program = "open L\nL = {\n    public X(x) = x\n    public Y(y) = y\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    A = B + X\n    B = A + Y\n    S(x) = {\n        public W(z) = z + x\n        0\n    }\n    S.W(n)\n}\nH(0)";
        const string module = "public X = 1\npublic Y = 1";
        var (deferred, _) = DeferredAndEager(program);
        var eager = program.Replace("$OPEN", "open { public X = 1 }, { public Y = 1 }", StringComparison.Ordinal);
        var span = new SourceSpan(15, 5, 15, 11);
        var message = Message("W", "S", "S", "x");
        var fetches = new StrongBox<int>();
        var options = CountingOptions(fetches, module);
        AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors), span, message);
        AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, options)).Errors),
            span, message);
        var parsed = await Parser.ParseAsync(deferred, options);
        AssertReport(KatLangError.FromDiagnostic(Assert.Single(parsed.Diagnostics)), span, message);
        Assert.Equal(0, fetches.Value);
    }

    [Theory]
    [MemberData(nameof(RefusedAtSelection))]
    public async Task DeferredRegion_AReadOutsideTheFixedPaths_IsJudgedAtSelection(string name, string program, string module,
        int line, int column, int endLine, int endColumn, string message)
    {
        _ = name;
        var (deferred, _) = DeferredAndEager(program);
        var fetches = new StrongBox<int>();
        var options = CountingOptions(fetches, module);

        var dead = await KatLangEngine.RunAsync(deferred + "H(0)", options);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(dead).ToDisplayString());
        Assert.Empty((await Parser.ParseAsync(deferred + "H(0)", options)).Diagnostics);
        Assert.Equal(0, fetches.Value);

        var selected = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(deferred + "H(1)", options)).Errors);
        AssertReport(selected, new SourceSpan(line, column, endLine, endColumn), "while evaluating call to H: " + message);
        Assert.Equal(1, fetches.Value);
    }

    private const string Loaded = "$OPEN\n    T = x * 2";

    /// <summary>
    /// WHY A MEMBER THE CLAUSE DECLARES IS JUDGED BEFORE SELECTION ONLY WHEN NOTHING IT READS CAN CHANGE. <c>T</c> infers
    /// <c>x</c>, so <c>S</c>'s <c>W</c>, which reads <c>T</c>, requires <c>S</c>'s <c>x</c> as the text stands, and
    /// <c>S.W</c> can never pass. A module that supplies <c>x</c> takes it out of <c>T</c>'s list, and the same read gives
    /// a value. Each row is one route by which the classification reaches <c>T</c> from <c>W</c>: the judgment must wait on
    /// every one. A body is charged each dotted <c>open</c> target it writes, read or not, and a name an <c>open</c>
    /// provides is charged every target of the levels it consults, whichever target of whichever level provides it (one row
    /// reaches <c>S</c>'s <c>x</c> through the fallback of <c>Tmp.x</c> instead of <c>T</c>). Unselected, each program
    /// gives 42 with nothing fetched; selected, the value under that module, and the refusal at <c>S.W</c> under one that
    /// supplies another name.
    /// </summary>
    [Theory]
    [InlineData("a name", Loaded, "public W = T + 1", "7")]
    [InlineData("a callee that opens the module itself", "T = { $OPEN\n        x * 2 }", "public W = T + 1", "7")]
    [InlineData("a member of a declared block", Loaded, "Q = { public V = T + 1 }\n        public W = Q.V", "7")]
    [InlineData("an open target its body writes and nothing reads", Loaded, "Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = { open Q.Sub\n            5 }", "5")]
    [InlineData("an open target of a level its name consults", Loaded, "open Q.Sub\n        Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = P", "4")]
    [InlineData("a target of a consulted level that does not provide its name", Loaded, "open Q.Sub, O\n        O = { public V = 5 }\n        Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = V", "5")]
    [InlineData("a target of a nearer level that does not provide its name", "open O\n    Tmp = $LOAD\n    O = { public V = 5 }", "open Q.Sub\n        Q = { public Sub = { public P = 4\n            Tmp.x } }\n        public W = V", "5")]
    [InlineData("a reference an open reads through", Loaded, "open R\n        R = Q.Sub\n        Q = { public Sub = { public P = 4\n            T + 1 } }\n        public W = P", "4")]
    [InlineData("a member of an opened block", Loaded, "open Q\n        Q = { public P = { public V = T + 1 } }\n        public W = P.V", "7")]
    [InlineData("a reference to a member of an opened block", Loaded, "open Q\n        Q = { public P = { public U = { public V = T + 1 } } }\n        R = P.U\n        public W = R.V", "7")]
    [InlineData("a member of a block its row writes", Loaded, "public W = { public V = T + 1\n            0 }.V", "7")]
    [InlineData("a family's branch", Loaded, "Q(0) = 1\n        Q(m) = T + m\n        public W = Q(1)", "7")]
    [InlineData("a deconstruction", Loaded, "a, b = T + 1, 2\n        public W = a", "7")]
    public async Task DeferredRegion_AModuleMakesTheReadPass_SoTheReadWaits(string route, string callee, string members, string value)
    {
        _ = route;
        var text = "H(0) = 42\nH(n) = {\n    " + callee + "\n    S(x) = {\n        " + members + "\n        0\n    }\n    S.W\n}\n";
        var line = text.Split('\n').ToList().IndexOf("    S.W") + 1;
        var (deferred, _) = DeferredAndEager(text);
        var fetches = new StrongBox<int>();

        var dead = await KatLangEngine.RunAsync(deferred + "H(0)", CountingOptions(fetches, "public x = 3"));
        Assert.Equal("42", Assert.IsType<RunResult.Success>(dead).ToDisplayString());
        Assert.Equal(0, fetches.Value);

        var passes = await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches, "public x = 3"));
        Assert.Equal(value, Assert.IsType<RunResult.Success>(passes).ToDisplayString());
        Assert.Equal(1, fetches.Value);

        var refused = await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches, "public y = 3"));
        AssertReport(Assert.Single(Assert.IsType<RunResult.EvalFailure>(refused).Errors), new SourceSpan(line, 5, line, 8),
            "while evaluating call to H: " + Message("W", "S", "S", "x"));
        Assert.Equal(2, fetches.Value);
    }

    /// <summary>
    /// THE LIST A BODY INFERS FOLLOWS ITS OWN TEXT, so a module may take a name out of it or bring one into it, without
    /// supplying that name: through a load value or a member that opens a module, it decides whether an edge of the body
    /// selects a member or falls back to a name. <c>P</c> infers <c>c</c> exactly when <c>Q.c</c> selects no member, and the
    /// names inside <c>P</c> that no written declaration binds read <c>P</c>'s <c>c</c> or infer their own. A block written
    /// in a row of the clause infers a list of its own. A deconstruction's source is rows of the body that writes it, which
    /// infers from them too. A name the text passes on to a callee, or reads through an <c>open</c>, becomes the parameter a
    /// body around comes to infer. Each read waits: the first module makes it pass, or moves the refusal to another step of
    /// its path or another requirement, and the second does not supply the name.
    /// </summary>
    public static TheoryData<string, string, string, string, string> ListsAModuleChanges => new()
    {
        {
            "a load value's member takes the name out of the list",
            "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    M(v) = v\n    P = {\n        T = c * 2\n        public S = { public W = T + 1 }\n        Q = Tmp.M\n        Q.c\n    }\n    if(false, P.S.W, n)\n}\n",
            "public M = { public c = 5 }", "1", "[11:15, 11:20) " + Message("W", "P.S", "P", "c")
        },
        {
            "a member's module brings the name into the list",
            "L = { public X = { public c = 5 } }\nH(0) = 42\nH(n) = {\n    open L\n    P = {\n        B = { $OPEN\n            public Q = X }\n        T = c * 2\n        S(c) = {\n            public W = T + 1\n            0\n        }\n        Z = if(false, S.W, 1)\n        B.Q.c\n    }\n    n\n}\n",
            "public X = { public y = 1 }", "1", "[13:23, 13:26) " + Message("W", "S", "S", "c")
        },
        {
            "a block in the clause's own row",
            "H(0) = 42\nH(n) = {\n    $OPEN\n    if(false, { public K = x\n        x }.K, n)\n}\n",
            "public x = 5", "1", "[4:15, 5:14) Property 'K' on `{...}` is local-only because it depends on parameter 'x', and no call of its owner can be active where this read is written."
        },
        {
            "a deconstruction's source lifts the name",
            "H(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        a, b = { public J = q + 1 }.J, 2\n        5\n    }\n    W = {\n        c, d = B + 0, 4\n        1\n    }\n    if(false, W.c, n)\n}\n",
            "public q = 5", "1", "[12:15, 12:18) " + Message("c", "W", "W", "q")
        },
        {
            "a body on the path comes to infer the name",
            "L = { public X = { public c = 5 } }\nH(0) = 42\nH(n) = {\n    open L\n    P = {\n        B = { $OPEN\n            public Q = X }\n        public S = { public V = {\n            public K = x\n            x + c } }\n        B.Q.c\n    }\n    if(false, P.S.V.K, n)\n}\n",
            "public X = { public y = 1 }", "[13:15, 13:20) " + Message("V", "P.S", "P", "c"), "[13:15, 13:22) " + Message("K", "P.S.V", "V", "x")
        },
        {
            "a body around comes to infer a name the text passes on",
            "T = c * 2\nL = { public X = { public c = 5 } }\nH(0) = 42\nH(n) = {\n    open L\n    P = {\n        B = { $OPEN\n            public Q = X }\n        S(x) = {\n            public K = T + x\n            0\n        }\n        B.Q.c\n    }\n    if(false, P.S.K, n)\n}\n",
            "public X = { public y = 1 }", "[15:15, 15:20) " + Message("K", "P.S", "P", "c"), "[15:15, 15:20) " + Message("K", "P.S", "S", "x")
        },
        {
            "a body around comes to infer a name an open provides",
            "O = { public c = 7 }\nL = { public X = { public c = 5 } }\nH(0) = 42\nH(n) = {\n    open L\n    P = {\n        B = { $OPEN\n            public Q = X }\n        S(x) = {\n            public K = { open O\n                c + x }\n            0\n        }\n        B.Q.c\n    }\n    if(false, P.S.K, n)\n}\n",
            "public X = { public y = 1 }", "[16:15, 16:20) " + Message("K", "P.S", "P", "c"), "[16:15, 16:20) " + Message("K", "P.S", "S", "x")
        },
    };

    [Theory]
    [MemberData(nameof(ListsAModuleChanges))]
    public async Task DeferredRegion_AModuleChangesAnInferredList_SoTheReadWaits(string name, string program, string module,
        string outcome, string unrelated)
    {
        _ = name;
        var (deferred, _) = DeferredAndEager(program);
        var fetches = new StrongBox<int>();

        var dead = await KatLangEngine.RunAsync(deferred + "H(0)", CountingOptions(fetches, module));
        Assert.Equal("42", Assert.IsType<RunResult.Success>(dead).ToDisplayString());
        Assert.Equal(0, fetches.Value);

        Assert.Equal(outcome, Outcome(await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches, module))));
        Assert.Equal(unrelated, Outcome(await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches, "public Z = 1"))));
        Assert.Equal(2, fetches.Value);

        static string Outcome(RunResult result)
        {
            if (result is RunResult.Success success) return success.ToDisplayString();
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(result).Errors);
            const string frame = "while evaluating call to H: ";
            Assert.StartsWith(frame, error.Message, StringComparison.Ordinal);
            return $"{error.Span} {error.Message[frame.Length..]}";
        }
    }

    /// <summary>
    /// A clause body infers no parameters, also when it loads a module (what the judgment before selection rests on): a name
    /// neither the text nor the module declares gives the clause no parameter and is undeclared — when the clause
    /// materializes if its module may supply the name, and before the clause is selected when the module is loaded only as
    /// a value, which supplies no bare name (MOD-10, the owner decision of 2026-12-12: its own example).
    /// </summary>
    [Theory]
    [InlineData("$OPEN")]
    [InlineData("Tmp = $LOAD")]
    public async Task LoadingClause_InfersNoParameters(string load)
    {
        var (deferred, _) = DeferredAndEager("H(0) = 42\nH(n) = {\n    " + load + "\n    n + q\n}\n");
        var fetches = new StrongBox<int>();
        const string undeclared = "Identifier 'q' is used in conditional branch 'H', but it is not declared in the branch pattern.";

        var parsed = await Parser.ParseAsync(deferred + "H(0)", CountingOptions(fetches));
        Assert.Empty(SecondBranchBody(parsed.Root, "H").ParameterPatterns);
        if (load != "$OPEN")
        {
            var early = Assert.Single(parsed.Diagnostics);
            Assert.Equal((DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 10)), (early.Code, early.Span));
            Assert.StartsWith(undeclared, early.Message, StringComparison.Ordinal);
            foreach (var call in new[] { "H(0)", "H(1)" })
            {
                var refused = Assert.Single(Assert.IsType<RunResult.ParseFailure>(
                    await KatLangEngine.RunAsync(deferred + call, CountingOptions(fetches))).Errors);
                Assert.Equal((KatLangErrorCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 10)), (refused.Code, refused.Span));
            }

            Assert.Equal(0, fetches.Value);
            return;
        }

        Assert.Empty(parsed.Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(deferred + "H(0)", CountingOptions(fetches))).ToDisplayString());
        Assert.Equal(0, fetches.Value);

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches))).Errors);
        Assert.Equal((KatLangErrorCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 10)), (error.Code, error.Span));
        Assert.StartsWith("while evaluating call to H: " + undeclared, error.Message, StringComparison.Ordinal);
    }

    /// <summary>
    /// A CLAUSE WRITTEN IN A LOADING CLAUSE is part of that clause's text. The inner clause's <c>S.W</c> reads a member
    /// whose body reads <c>A</c>, which the outer module may supply, so it waits; when the outer clause materializes,
    /// its module is known and <c>S</c> is written outside the inner clause, which has still not been selected: no module of
    /// the inner clause can change the read any more, and it is refused then.
    /// </summary>
    [Fact]
    public async Task NestedLoadingClause_IsJudgedAgain_WhenTheClauseAroundItMaterializes()
    {
        var (deferred, _) = DeferredAndEager("H(0) = 42\nH(n) = {\n    $OPEN\n    S(x) = {\n        public W = x + A\n        0\n    }\n"
            + "    D(0) = 7\n    D(j) = {\n        $OPEN\n        if(false, S.W, j)\n    }\n    D(0)\n}\n");
        var fetches = new StrongBox<int>();

        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(deferred + "H(0)", CountingOptions(fetches))).ToDisplayString());
        Assert.Equal(0, fetches.Value);

        var selected = await KatLangEngine.RunAsync(deferred + "H(1)", CountingOptions(fetches));
        AssertReport(Assert.Single(Assert.IsType<RunResult.EvalFailure>(selected).Errors), new SourceSpan(11, 19, 11, 22),
            "while evaluating call to H: " + Message("W", "S", "S", "x"));
        Assert.Equal(1, fetches.Value);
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
    /// A MODULE THE PROGRAM LOADS is text no module of a deferred clause can change (owner decision of 2026-12-12, option
    /// (b), kind 8; MOD-10): it is fetched with the program, before anything is selected, so a never-passing path of the
    /// clause through it, directly or through a reference held outside the clause, is refused before selection at the
    /// written read, selected or not. Until then (owner decision of 2026-12-11, question 2 (c)) it was a load value and
    /// waited. A clause a loaded module itself writes is judged before selection like any other, and refused at the
    /// module's import site (module content has no positions). The clause's own module is never fetched; the program's
    /// is fetched once per run.
    /// </summary>
    [Fact]
    public async Task ModuleTheProgramLoads_IsJudgedBeforeSelection()
    {
        const string held = "E = load('" + SuppliedHeadModule + "')\nR = E.G\nH(0) = 42\nH(n) = {\n    open '" + DeferredModule + "'\n    $READ\n}\n";
        var fetched = new List<string>();
        RunOptions Serving(string module) => new()
        {
            DownloadCode = (url, _) =>
            {
                fetched.Add(url);
                return ValueTask.FromResult(url == SuppliedHeadModule ? module : "public A = 1");
            },
        };

        foreach (var (read, receiver) in new[] { ("E.G.F(n)", "E.G"), ("R.F(n)", "R") })
        {
            var program = held.Replace("$READ", read, StringComparison.Ordinal);
            foreach (var call in new[] { "H(0)", "H(1)" })
            {
                fetched.Clear();
                var refused = await KatLangEngine.RunAsync(program + call, Serving("public " + Owner));
                AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(refused).Errors), new SourceSpan(6, 5, 6, 5 + read.Length),
                    Message("F", receiver, "G", "x"));
                Assert.Equal([SuppliedHeadModule], fetched);
            }

            fetched.Clear();
            var parsed = await Parser.ParseAsync(program + "H(0)", Serving("public " + Owner));
            AssertReport(KatLangError.FromDiagnostic(Assert.Single(parsed.Diagnostics)), new SourceSpan(6, 5, 6, 5 + read.Length),
                Message("F", receiver, "G", "x"));
            Assert.Equal([SuppliedHeadModule], fetched);
        }

        fetched.Clear();
        var written = await KatLangEngine.RunAsync("E = load('" + SuppliedHeadModule + "')\nE.H(0)",
            Serving(Owner + "public H(0) = 42\npublic H(n) = {\n    open '" + DeferredModule + "'\n    G.F(n)\n}"));
        var imported = Assert.Single(Assert.IsType<RunResult.ParseFailure>(written).Errors);
        Assert.Equal(new RelatedModuleLocation(SuppliedHeadModule, null, null), imported.RelatedModule);
        AssertReport(imported, new SourceSpan(1, 1, 1, 2), $"[while loading {SuppliedHeadModule}] " + Message("F", "G", "G", "x"));
        Assert.Equal([SuppliedHeadModule], fetched);
    }

    /// <summary>
    /// A deferred module region decides nothing about a row outside it (Decision 1: a row's verdict depends only on the row
    /// and its lexical chain). The reviewer's witness, <c>A = G.F</c> beside an unused clause whose body loads a module as
    /// a value, is refused before running exactly as <c>aliasRow</c> is without that clause; so is <c>A = G.F</c> read
    /// by an <c>open A</c> written inside a region. That <c>open</c>'s own walk through the row (RES-08 (b)) is one no
    /// module can change, so since the owner decision of 2026-12-11 (question 2 (c)) it is refused before selection too,
    /// as the eager twin refuses it. Nothing is fetched.
    /// </summary>
    [Theory]
    [InlineData("G(x) = {\n    public F(z) = z + x\n    0\n}\nA = G.F\nH(0) = 0\nH(n) = {\n    Tmp = $LOAD\n    n\n}\n7", 5, 0)]
    [InlineData("G(x) = {\n    public F = {\n        public Q = 1\n        x\n    }\n    0\n}\nA = G.F\nH(0) = 0\nH(n) = {\n    $OPEN\n    B = { open A\n        Q }\n    B\n}\nH(1)", 8, 12)]
    public async Task AliasRowBesideADeferredRegion_IsRefusedBeforeRunning(string program, int line, int openLine)
    {
        var fetches = new StrongBox<int>();
        var options = CountingOptions(fetches);
        var (deferred, eager) = DeferredAndEager(program);

        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, options));
        AssertTheRead(failure.Errors[0], line, 5, line, 8, "F", "G", "G", "x");
        if (openLine == 0)
            Assert.Single(failure.Errors);
        else
        {
            Assert.Equal(2, failure.Errors.Count);
            AssertTheRead(failure.Errors[1], openLine, 16, openLine, 17, "F", "G", "G", "x");
        }

        Assert.Equal(
            failure.Errors.Select(static error => (error.Span, error.Message)),
            Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors.Select(static error => (error.Span, error.Message)));
        AssertTheRead(Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(Source("aliasRow"), options)).Errors),
            5, 5, 5, 8, "F", "G", "G", "x");
        Assert.Equal(0, fetches.Value);
    }

    /// <summary>
    /// Every check site of a deferred region's body WHEN IT MATERIALIZES, each with the region held by a row of a selected
    /// clause body (<c>H = load(…)</c>): a name an <c>open</c> written in the body provides (c), and through it a
    /// branch-only step, into a declaration outside the body and into one the body declares; an <c>open</c> target's
    /// step (b) into a declaration the body declares; a path through members the body declares (a); and an alias row the
    /// body writes outside the owner that opens it (a). Each waits for selection because a module may change it: an opened
    /// name may be one a module supplies, and each other member checked reads the load value (<c>H.A</c>). The recorded
    /// chain's facts were built before the body loaded and know no structure the body declares; those structures are judged
    /// all the same. The eager twin is refused before it runs; the deferred program when the region materializes, at the
    /// same span, inside the frame of the call that selected its branch.
    /// </summary>
    public static TheoryData<string, string, int, int, int, int, string> DeferredSites => new()
    {
        {
            "opened name",
            "Outer(p) = {\n    public Lib = {\n        public X = p + 1\n    }\n    0\n}\nF(0) = 0\nF(n) = { H = $LOAD\n    A = { open Outer.Lib\n        X }\n    A }\nF(1)\n",
            10, 9, 10, 10, Message("X", "Outer.Lib", "Outer", "p")
        },
        {
            "branch-only step of an opened name",
            "L = {\n    public C(0) = 0\n    public C(m) = {\n        public Box = m\n        0\n    }\n}\nF(0) = 0\nF(n) = { H = $LOAD\n    A = { open L\n        C.Box }\n    A }\nF(1)\n",
            11, 9, 11, 14, BranchOnlyMessage("Box", "C")
        },
        {
            "opened name of a member the region declares",
            "F(0) = 0\nF(n) = { H = $LOAD\n    Outer(p) = {\n        public Lib = {\n            public X = p + 1\n        }\n        0\n    }\n    A = { open Outer.Lib\n        X }\n    A }\nF(1)\n",
            10, 9, 10, 10, Message("X", "Outer.Lib", "Outer", "p")
        },
        {
            "open target step into a member the region declares",
            "F(0) = 0\nF(n) = { H = $LOAD\n    G(x) = {\n        public Sub = {\n            public Q = 1\n            x + H.A\n        }\n        0\n    }\n    B = { open G.Sub\n        Q }\n    B }\nF(1)\n",
            10, 16, 10, 21, Message("Sub", "G", "G", "x")
        },
        {
            "path through members the region declares",
            "F(0) = 0\nF(n) = { H = $LOAD\n    G(x) = {\n        public S = {\n            public W = x + H.A\n            0\n        }\n        0\n    }\n    G.S.W }\nF(1)\n",
            10, 5, 10, 10, Message("W", "G.S", "G", "x")
        },
        {
            // Decision 1 (2026-12-10): the alias row is judged where it is written, outside G, although the `open A`
            // that reads it is written inside G, where its own walk passes.
            "alias row the region writes outside the owner that opens it",
            "F(0) = 0\nF(n) = { H = $LOAD\n    G(x) = {\n        public S = {\n            public Q = 1\n            x + H.A\n        }\n        B = { open A\n            Q }\n        B }\n    A = G.S\n    G(5) }\nF(1)\n",
            11, 9, 11, 12, Message("S", "G", "G", "x")
        },
        {
            // The owner a requirement's position names, past a nearer binder of the same name: `K` requires `Outer`'s
            // `p` through `A`, and the region's body is judged under the family level recorded at its branch.
            "requirement owner past a nearer binder the region declares",
            "F(0) = 0\nF(n) = { H = $LOAD\n    Outer(p) = {\n        A = p\n        Mid(p) = {\n            public K = A + H.A\n            0\n        }\n        0\n    }\n    if(false, Outer.Mid.K, 1) }\nF(1)\n",
            11, 15, 11, 26, Message("K", "Outer.Mid", "Outer", "p")
        },
    };

    [Theory]
    [MemberData(nameof(DeferredSites))]
    public async Task DeferredRegion_JudgesEveryCheckSite_WhenItMaterializes(string name, string body, int line, int column,
        int endLine, int endColumn, string message)
    {
        _ = name;
        var span = new SourceSpan(line, column, endLine, endColumn);
        var (deferred, eager) = DeferredAndEager(body);
        var fetches = new StrongBox<int>();

        AssertReport(Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors), span, message);

        Assert.Empty((await Parser.ParseAsync(deferred, CountingOptions(fetches))).Diagnostics);
        Assert.Equal(0, fetches.Value);
        var selected = Assert.Single(Assert.IsType<RunResult.EvalFailure>(
            await KatLangEngine.RunAsync(deferred, CountingOptions(fetches))).Errors);
        AssertReport(selected, span, "while evaluating call to F: " + message);
        Assert.Equal(1, fetches.Value);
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
    /// The same in a clause of the deferred body that loads a module of its own: the target the host adds selects a
    /// declaration written outside that clause, so it is judged BEFORE the clause is selected, when the body around it
    /// materializes (<c>K(0)</c> is the clause the body calls), and it keeps the nearest enclosing position, <c>D</c>'s.
    /// </summary>
    [Fact]
    public async Task HostContentOfANestedLoadingClause_JudgedBeforeItsSelection_IsReportedAtTheNearestEnclosingPosition()
    {
        var host = new TracingHost();
        var parsed = await SourceProvenance.ParseValidAsync(
            SubOwner + "H(0) = 0\nH(n) = {\n    open '" + PlainModule + "'\n    K(0) = 0\n    K(m) = {\n        open '" + PlainModule
            + "'\n        D = { 4 } + 1\n        D\n    }\n    trace(1) + K(0)\n}\nH(1)", host.Options());
        Assert.IsAssignableFrom<IList<Expr>>(WrittenBlock(SecondBranchBody(SecondBranchBody(parsed.Root, "H"), "K")).Opens)
            .Add(new Expr.DotCall(new Expr.Resolve("G"), "Sub", null));

        var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root), host.Operations, limits: null,
            randomSeed: null, CancellationToken.None);

        AssertMaterializationRefusal(result, new SourceSpan(14, 9, 14, 10), "while evaluating call to H: ", Message("Sub", "G", "G", "x"));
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
        Assert.Equal(new RelatedModuleLocation(LibraryModule, null, null), error.RelatedModule);
        AssertReport(error, new SourceSpan(1, 1, 1, 2), $"[while loading {LibraryModule}] " + Message("F", "G", "G", "x"));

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
            $"[while loading {LibraryModule}] " + Message("Sub", "G", "G", "x"));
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
