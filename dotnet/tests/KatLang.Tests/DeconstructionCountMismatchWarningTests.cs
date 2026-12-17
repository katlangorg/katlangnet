namespace KatLang.Tests;

/// <summary>
/// THE WARNING FOR A PROVABLE DECONSTRUCTION COUNT MISMATCH (VAR-06, issue #157; owner decision of
/// 2026-12-16, Option C). When the written right-hand side of an assignment deconstruction surely supplies a
/// number of items its targets cannot take, the front end reports ONE non-blocking
/// <see cref="DiagnosticCode.DeconstructionCountMismatch"/> warning over the target list, with the required and
/// the supplied count, whether or not a target is read.
///
/// <para>The warning is advisory. The elaborated program and the deferred runtime check are unchanged:
/// the program runs, and reading a target still raises the assignment's own
/// <see cref="EvalError.ArityMismatch"/>. A count the front end does not know — a name, a call, a member path, an
/// operator, a spread of one of those — gets no warning, and neither does an assignment the parser had to
/// recover.</para>
///
/// <para>Every expectation here is hand-written from the decision; the enumerated programs of section 8 compare
/// the static count with what the evaluator does. Evaluated programs run on the six execution routes of
/// <see cref="RepeatedNameConstraintTests.OnEveryRouteAsync"/>, which must agree. The warning is a C# front-end
/// diagnostic with no Lean counterpart: Lean has no parser, and its runtime check is unchanged.</para>
/// </summary>
public class DeconstructionCountMismatchWarningTests
{
    private const DiagnosticCode Mismatch = DiagnosticCode.DeconstructionCountMismatch;

    private static string Message(string pattern, string required, int supplied)
        => $"Assignment pattern `{pattern}` requires {required}, but the right-hand side provides exactly {supplied}.";

    /// <summary>The source text a one-line span covers.</summary>
    private static string TextAt(string source, SourceSpan span)
    {
        Assert.Equal(span.Start.Line, span.End.Line);
        return source.Split('\n')[span.Start.Line - 1][(span.Start.Column - 1)..(span.End.Column - 1)];
    }

    private static void AssertWarning(Diagnostic warning, SourceSpan span, string message)
    {
        Assert.Equal(DiagnosticSeverity.Warning, warning.Severity);
        Assert.Equal(Mismatch, warning.Code);
        Assert.Equal(span, warning.Span);
        Assert.Equal(message, warning.Message);
    }

    private static void AssertSilent(string source)
    {
        var parsed = Parser.Parse(source);
        Assert.True(parsed.Diagnostics.Count == 0, source + "\n" + string.Join("\n", parsed.Diagnostics));
    }

    private static async Task<string> RunAsync(string source)
        => (await RepeatedNameConstraintTests.OnEveryRouteAsync(source)).Outcome;

    private static EvalError WithoutContexts(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    /// <summary>The required and the supplied count of a count failure, or null for any other error.</summary>
    private static (int Required, int Supplied)? CountsOf(EvalError error) => error switch
    {
        EvalError.ArityMismatch exact => (exact.Expected, exact.Actual),
        EvalError.VariadicArityMismatch atLeast => (atLeast.ExpectedMinimum, atLeast.Actual),
        _ => null,
    };

    /// <summary>The failure of a program that parses without errors, without the contexts around it.</summary>
    private static EvalError FailureOf(string source)
    {
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
        Assert.True(result.IsError, source);
        return WithoutContexts(result.Error);
    }

    private static void AssertCountFailure(string source, int expected, int actual)
    {
        var mismatch = Assert.IsType<EvalError.ArityMismatch>(FailureOf(source));
        Assert.Equal((expected, actual), (mismatch.Expected, mismatch.Actual));
    }

    private static RunOptions Limited(int maxDiagnosticCount)
        => new() { SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = maxDiagnosticCount } };

    // ── 1. The acceptance example ────────────────────────────────────────────────────

    [Fact]
    public async Task OneItemForTwoTargets_GetsOneWarningOverTheTargetList_AndTheProgramRuns()
    {
        const string source = "x, y = 1\n7";

        foreach (var parsed in new[] { Parser.Parse(source), await Parser.ParseAsync(source) })
        {
            AssertWarning(
                Assert.Single(parsed.Diagnostics),
                new SourceSpan(1, 1, 1, 5),
                "Assignment pattern `x, y` requires 2 items, but the right-hand side provides exactly 1.");
            // Parsing succeeds: a warning is not an error.
            Assert.False(parsed.HasErrors);
        }

        // No target is read, so nothing fails, and the warning reaches no run result.
        Assert.Equal("ok 7", await RunAsync(source));
        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).Value);
        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source)).Value);
    }

    [Fact]
    public async Task ReadingATarget_StillFailsWithTheRuntimeCountMismatch()
    {
        const string source = "x, y = 1\nx";

        AssertWarning(
            Assert.Single(Parser.Parse(source).Diagnostics), new SourceSpan(1, 1, 1, 5), Message("x, y", "2 items", 1));
        AssertCountFailure(source, expected: 2, actual: 1);

        // The evaluation error keeps its own code and text, and stands alone in the failure.
        Assert.Equal(
            "err ArityMismatch: Assignment pattern `x, y` expects 2 values from the right-hand side, but it supplied 1 value.",
            await RunAsync(source));
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source));
        Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(failure.Errors).Code);
    }

    [Fact]
    public async Task DeclarationAlone_IsWarnedAndHasNoOutput()
    {
        const string source = "x, y = 1";

        AssertWarning(
            Assert.Single(Parser.Parse(source).Diagnostics), new SourceSpan(1, 1, 1, 5), Message("x, y", "2 items", 1));
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
            Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, Assert.IsType<RunResult.NoProgramOutput>(run).Message);
    }

    // ── 2. The decided table ─────────────────────────────────────────────────────────

    /// <summary>Assignment, its pattern, the required count as written and as a number, the supplied count.</summary>
    public static TheoryData<string, string, string, int, int> Mismatches => new()
    {
        // Several rows are combined first; one row that is already a sequence or a list is opened once.
        { "x, y = 1, 2, 3", "x, y", "2 items", 2, 3 },
        { "x, y = (1, 2, 3)", "x, y", "2 items", 2, 3 },
        { "x, y = [1, 2, 3]", "x, y", "2 items", 2, 3 },
        { "x, y = [1]", "x, y", "2 items", 2, 1 },
        { "x, y = ()", "x, y", "2 items", 2, 0 },
        { "x, y = []", "x, y", "2 items", 2, 0 },
        // Only one level is opened: the list holds one item, the pair.
        { "x, y = [(1, 2)]", "x, y", "2 items", 2, 1 },
        { "x, y = [[1, 2]]", "x, y", "2 items", 2, 1 },
        { "x, y = (1, 2), 3, 4", "x, y", "2 items", 2, 3 },

        // Scalars, including a negative literal.
        { "x, y = 'ab'", "x, y", "2 items", 2, 1 },
        { "x, y = true", "x, y", "2 items", 2, 1 },
        { "x, y = -1", "x, y", "2 items", 2, 1 },

        // `()` is one item beside another row, and no item as the only one.
        { "x, y = (), (), ()", "x, y", "2 items", 2, 3 },

        // A written spread contributes its operand's items.
        { "x, y = [1, 2, 3]*", "x, y", "2 items", 2, 3 },
        { "x, y = 1, [2, 3]*", "x, y", "2 items", 2, 3 },
        { "x, y = [[1, 2, 3]*]", "x, y", "2 items", 2, 3 },
        { "x, y = [()*, []*]", "x, y", "2 items", 2, 0 },
        { "x, y = [(1, 2), 3]*, 4", "x, y", "2 items", 2, 3 },
        // One captured item is that item, and then its own items are counted.
        { "x, y = ([(1, 2, 3)]*)", "x, y", "2 items", 2, 3 },

        // A block of rows alone has the value of its rows.
        { "x, y = { 1 }", "x, y", "2 items", 2, 1 },
        { "x, y = { 1, 2, 3 }", "x, y", "2 items", 2, 3 },

        // A collecting target takes any number of items, so only too few can be proved.
        { "x, *middle, z = [1]", "x, *middle, z", "at least 2 items", 2, 1 },
        { "x, *middle, z = 1", "x, *middle, z", "at least 2 items", 2, 1 },
        { "*rest, y, z = 1", "*rest, y, z", "at least 2 items", 2, 1 },
        { "x, *rest = ()", "x, *rest", "at least 1 item", 1, 0 },
        { "*rest, x = []", "*rest, x", "at least 1 item", 1, 0 },
        { "a, b, c = 1, 2", "a, b, c", "3 items", 3, 2 },
    };

    [Theory]
    [MemberData(nameof(Mismatches))]
    public async Task ProvableMismatch_WarnsOnce_RunsWhenUnread_AndFailsWithTheSameCountsWhenRead(
        string assignment, string pattern, string requiredText, int required, int supplied)
    {
        var source = assignment + "\n7";
        foreach (var parsed in new[] { Parser.Parse(source), await Parser.ParseAsync(source) })
        {
            AssertWarning(
                Assert.Single(parsed.Diagnostics),
                new SourceSpan(1, 1, 1, pattern.Length + 1),
                Message(pattern, requiredText, supplied));
        }

        Assert.Equal("ok 7", await RunAsync(source));
        foreach (var target in pattern.Split(", "))
            Assert.Equal((required, supplied), CountsOf(FailureOf($"{assignment}\n{target.TrimStart('*')}")));
    }

    public static TheoryData<string, string> Matches => new()
    {
        { "x, y = 1, 2\nx + y", "ok 3" },
        { "x, y = (1, 2)\nx + y", "ok 3" },
        { "x, y = [1, 2]\nx + y", "ok 3" },
        // The first target is the pair.
        { "x, y = [(1, 2), 3]\nx", "ok S[1, 2]" },
        // Spreading inside grouping exposes the pair, which the assignment then opens.
        { "x, y = ([(1, 2)]*)\nx + y", "ok 3" },
        { "x, y = { [(1, 2)]* }\nx + y", "ok 3" },
        { "x, y = (), ()\ncount(x)", "ok 0" },
        { "x, *rest = 1\nx", "ok 1" },
        { "x, *rest = 1\nrest", "ok L[]" },
        { "x, *rest, z = 1, 2\nrest", "ok L[]" },
        { "*all = ()\nall", "ok L[]" },
        { "*all = []\nall", "ok L[]" },
        // One ordinary target is an ordinary definition, whatever its value holds.
        { "x = 1, 2, 3\nx", "ok S[1, 2, 3]" },
        { "x = ()\ncount(x)", "ok 0" },
    };

    [Theory]
    [MemberData(nameof(Matches))]
    public async Task CountTheTargetsTake_IsSilent(string source, string outcome)
    {
        AssertSilent(source);
        Assert.Empty((await Parser.ParseAsync(source)).Diagnostics);
        Assert.Equal(outcome, await RunAsync(source));
    }

    // ── 3. An unknown count is a question for the run ────────────────────────────────

    [Fact]
    public async Task AParameter_StaysARuntimeQuestion()
    {
        const string sumPair = "SumPair(items) = {\n    x, y = items\n    x + y\n}\n";

        AssertSilent(sumPair + "SumPair([10, 20])");
        Assert.Equal("ok 30", await RunAsync(sumPair + "SumPair([10, 20])"));

        AssertSilent(sumPair + "SumPair([10])");
        AssertCountFailure(sumPair + "SumPair([10])", expected: 2, actual: 1);
    }

    [Theory]
    // Elaboration spreads the marked call, so two written rows supply three items.
    [InlineData("Pair(a, b)* = a, b\nx, y, z = 0, Pair(1, 2)\nx + y + z", "ok 3")]
    // The same call as a list position, and a bare name that formula lifting makes such a call.
    [InlineData("Pair(a, b)* = a, b\nx, y = [Pair(1, 2)]\nx + y", "ok 3")]
    [InlineData("P(a)* = a, 2\nF(a) = {\n    x, y = [P]\n    x + y\n}\nF(5)", "ok 7")]
    public async Task ACallThatSpreadsItsOutput_IsSilent_AndBinds(string source, string outcome)
    {
        AssertSilent(source);
        Assert.Equal(outcome, await RunAsync(source));
    }

    [Theory]
    // `Id(1)` is one item, but only resolving the callee and reading its body says so.
    [InlineData("Id(v) = v\nx, y = Id(1)")]
    [InlineData("Id(v) = v\nx, y = 1.Id")]
    [InlineData("Id(v) = v\nx, y = [Id(1)]")]
    [InlineData("Id(v) = v\nx, y = { Id(1) }")]
    [InlineData("V = 1\nx, y = V")]
    [InlineData("V = [1, 2, 3]\nx, y = V")]
    [InlineData("V = [1, 2, 3]\nx, y = V*")]
    [InlineData("V = [1, 2, 3]\nx, y = V, 1, 2")]
    [InlineData("L = { public V = 1 }\nx, y = L.V")]
    [InlineData("x, y = [1, 2, 3][0]")]
    // An operator can fail, and then its failure is what reading a target reports.
    [InlineData("x, y = 1 + 1")]
    [InlineData("x, y = 1 == 1")]
    [InlineData("x, y = not true")]
    [InlineData("x, y = 1 / 0, 2, 3")]
    // A spread reads every item, so one that can fail makes the count uncertain.
    [InlineData("x, y = [1 / 0, 2, 3]*")]
    [InlineData("x, y = [[1 / 0]*]")]
    // A block with declarations is read by elaboration, not here.
    [InlineData("x, y = {\n    a = 1\n    a\n}")]
    [InlineData("x, y = {\n    a = 1\n    1\n}")]
    public void UnknownCount_IsSilent_AlsoWhenTheRunWouldFail(string declarations)
    {
        AssertSilent(declarations + "\n7");
        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(KatLangEngine.Run(declarations + "\n7")).Value);
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(declarations + "\nx"));
    }

    [Fact]
    public async Task ACallNamedLikeAnIdentity_IsNotRecognizedByItsSpelling()
    {
        // Declarations spelled alike, returning two items, the argument, and the argument again.
        AssertSilent("Id(v) = v, v\nx, y = Id(1)\nx + y");
        Assert.Equal("ok 2", await RunAsync("Id(v) = v, v\nx, y = Id(1)\nx + y"));
        AssertSilent("Id(v) = v\nx, y = Id((1, 2))\nx + y");
        Assert.Equal("ok 3", await RunAsync("Id(v) = v\nx, y = Id((1, 2))\nx + y"));
        AssertCountFailure("Id(v) = v\nx, y = Id(1)\nx", expected: 2, actual: 1);

        const string shadowed = "Id(v) = v\nF() = {\n    Id(v) = v, v\n    x, y = Id(1)\n    x + y\n}\nF()";
        AssertSilent(shadowed);
        Assert.Equal("ok 2", await RunAsync(shadowed));
    }

    [Theory]
    [InlineData("Keep(n) = n > 1\nx, y = [1, 2].filter(Keep)")]
    [InlineData("Capture(meta op) = op\nF(n) = n\nR = Capture(F(1 / 0))\nx, y = R.Arguments")]
    public void FilteredListsAndArgumentViews_LeaveTheCountToFirstDemand(string declaration)
    {
        AssertSilent(declaration + "\nx");
        AssertCountFailure(declaration + "\nx", expected: 2, actual: 1);
    }

    [Fact]
    public void ABlockWithoutOutput_IsSilent_BecauseItSuppliesNoValue()
    {
        AssertSilent("x, y = {}\n7");
        Assert.IsType<EvalError.MissingOutput>(FailureOf("x, y = {}\nx"));
    }

    // ── 4. Laziness and effect order ─────────────────────────────────────────────────

    [Fact]
    public async Task AListPosition_CountsWithoutBeingRead()
    {
        const string assignment = "x, y = [1 / 0]\n";

        // The list surely holds one item, whatever reading that item would do.
        AssertWarning(
            Assert.Single(Parser.Parse(assignment + "7").Diagnostics), new SourceSpan(1, 1, 1, 5), Message("x, y", "2 items", 1));
        Assert.Equal("ok 7", await RunAsync(assignment + "7"));
        // The count is checked before the element is demanded.
        AssertCountFailure(assignment + "x", expected: 2, actual: 1);

        // With the right count the element's own failure is the one reported, and only when it is read.
        AssertSilent("x, y = [1 / 0, 2]\ny");
        Assert.Equal("ok 2", await RunAsync("x, y = [1 / 0, 2]\ny"));
        Assert.IsType<EvalError.DivByZero>(FailureOf("x, y = [1 / 0, 2]\nx"));
    }

    [Fact]
    public async Task AFailingRightHandSide_ReportsItsOwnFailureInsteadOfACount()
    {
        // Three rows, one of them failing: capture reads them all, so no count is ever reached.
        AssertSilent("x, y = 1 / 0, 2, 3\n7");
        Assert.IsType<EvalError.DivByZero>(FailureOf("x, y = 1 / 0, 2, 3\nx"));
        Assert.Equal("ok 7", await RunAsync("x, y = 1 / 0, 2, 3\n7"));
    }

    [Fact]
    public async Task ATargetPassedToACalleeThatIgnoresIt_IsNotRead()
    {
        const string source = "Ignore(v) = 5\nx, y = 1\nIgnore(x)";

        AssertWarning(
            Assert.Single(Parser.Parse(source).Diagnostics), new SourceSpan(2, 1, 2, 5), Message("x, y", "2 items", 1));
        Assert.Equal("ok 5", await RunAsync(source));
    }

    [Fact]
    public async Task HostEffects_HappenAtTheFirstRead_OfTheReadPositionOnly()
    {
        // `trace(n)` logs n. A list position is read on demand, so a mismatch reads none of them.
        const string mismatching = "x, y = [trace(1) + 0, trace(2) + 0, trace(3) + 0]\n";
        AssertWarning(
            Assert.Single(Parser.Parse(mismatching + "7", new RunOptions { HostOperations = Trace }).Diagnostics),
            new SourceSpan(1, 1, 1, 5),
            Message("x, y", "2 items", 3));
        Assert.Empty((await RepeatedNameConstraintTests.OnEveryRouteAsync(mismatching + "7")).HostCalls);
        var failed = await RepeatedNameConstraintTests.OnEveryRouteAsync(mismatching + "trace(9), x");
        Assert.StartsWith("err ArityMismatch:", failed.Outcome, StringComparison.Ordinal);
        Assert.Equal(["trace(9)"], failed.HostCalls);

        // With the right count the first read of a target evaluates exactly that target's position.
        var read = await RepeatedNameConstraintTests.OnEveryRouteAsync("x, y = [trace(1) + 0, trace(2) + 0]\ny, x, y");
        Assert.Equal("ok S[2, 1, 2]", read.Outcome);
        Assert.Equal(["trace(2)", "trace(1)"], read.HostCalls);
    }

    private static HostOperations Trace => HostOperations.Create(HostOperation.Create("trace", static (arguments, _) => arguments[0], "x"));

    // ── 5. Once per written assignment ───────────────────────────────────────────────

    [Theory]
    [InlineData("x, y, z = 1\n7")]
    [InlineData("x, y, z = 1\nx, y, z, x")]
    [InlineData("x, y, z = 1\nA = x\nB(v) = x + v\nA, B(1), B(2)")]
    public void ReadsTargetsAndInvocations_NeverMultiplyTheWarning(string source)
        => AssertWarning(
            Assert.Single(Parser.Parse(source).Diagnostics), new SourceSpan(1, 1, 1, 8), Message("x, y, z", "3 items", 1));

    [Fact]
    public async Task EveryMismatchingAssignment_IsWarnedInWrittenOrder()
    {
        const string source = "a, b = 1\nc, d = 1, 2\ne, f = 1, 2, 3\n*g, h = ()\nc + d";
        var parsed = Parser.Parse(source);

        Assert.Equal(3, parsed.Diagnostics.Count);
        AssertWarning(parsed.Diagnostics[0], new SourceSpan(1, 1, 1, 5), Message("a, b", "2 items", 1));
        AssertWarning(parsed.Diagnostics[1], new SourceSpan(3, 1, 3, 5), Message("e, f", "2 items", 3));
        AssertWarning(parsed.Diagnostics[2], new SourceSpan(4, 1, 4, 6), Message("*g, h", "at least 1 item", 0));
        Assert.Equal("ok 3", await RunAsync(source));
    }

    [Theory]
    // A body nobody calls, a block nobody reads, a clause after others, a module-like block, an argument block.
    [InlineData("Unused(v) = {\n    x, y = 1\n    v\n}\n7")]
    [InlineData("Unused = {\n    x, y = 1\n    2\n}\n7")]
    [InlineData("F(0) = 0\nF(n) = {\n    x, y = 1\n    n\n}\n7")]
    [InlineData("M = {\n    x, y = 1\n    public V = 2\n}\nM.V")]
    [InlineData("Id(v) = v\nId({\n    x, y = 1\n    7\n})")]
    [InlineData("A = {\n    B = {\n        C(v) = {\n            x, y = 1\n            v\n        }\n        1\n    }\n    2\n}\n7")]
    public void ADeclarationInAnyBody_IsWarnedOnce_UsedOrNot(string source)
    {
        var warning = Assert.Single(Parser.Parse(source).Diagnostics);
        var span = Assert.NotNull(warning.Span);
        Assert.Equal("x, y", TextAt(source, span));
        AssertWarning(warning, span, Message("x, y", "2 items", 1));
        Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
    }

    [Fact]
    public void AnAssignmentInsideAnotherOnesRightHandSide_IsCountedOnce()
    {
        // The outer count is unknown (its block declares something); the inner assignment is written once.
        const string source = "a, b = {\n    x, y = 1\n    1, 2, 3\n}\n7";
        AssertWarning(
            Assert.Single(Parser.Parse(source).Diagnostics), new SourceSpan(2, 5, 2, 9), Message("x, y", "2 items", 1));
    }

    // ── 6. The span and the shown pattern ────────────────────────────────────────────

    [Theory]
    [InlineData("  a,   *b , c =    [1]\n7", "a,   *b , c", "a, *b, c", "at least 2 items")]
    [InlineData("*first, b, c = [1] # three names\n7", "*first, b, c", "*first, b, c", "at least 2 items")]
    [InlineData("first, second, third =\n    1\n7", "first, second, third", "first, second, third", "3 items")]
    public void TheUnderline_RunsFromTheFirstMarkerOrNameThroughTheLastName(
        string source, string underlined, string pattern, string required)
    {
        var warning = Assert.Single(Parser.Parse(source).Diagnostics);
        var span = Assert.NotNull(warning.Span);
        Assert.Equal(underlined, TextAt(source, span));
        AssertWarning(warning, span, Message(pattern, required, 1));
        // No synthetic name of the elaboration is ever shown.
        Assert.DoesNotContain("$", warning.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void AWideAssignment_HasOneBoundedWarning()
    {
        const int targets = 4000;
        var names = string.Join(", ", Enumerable.Range(0, targets).Select(static index => $"target{index}"));

        var warning = Assert.Single(Parser.Parse($"{names} = 1\n7").Diagnostics);

        Assert.Equal(Mismatch, warning.Code);
        Assert.Equal(DiagnosticSeverity.Warning, warning.Severity);
        Assert.Equal(new SourceSpan(1, 1, 1, names.Length + 1), warning.Span);
        Assert.StartsWith("Assignment pattern `target0, target1, ", warning.Message, StringComparison.Ordinal);
        Assert.EndsWith($"…` requires {targets} items, but the right-hand side provides exactly 1.", warning.Message, StringComparison.Ordinal);
        Assert.True(warning.Message.Length < 700, $"the message holds {warning.Message.Length} characters");

        // As many rows as targets, and one row more.
        var rows = string.Join(", ", Enumerable.Repeat("1", targets));
        AssertSilent($"{names} = {rows}\n7");
        Assert.EndsWith(
            $"provides exactly {targets + 1}.",
            Assert.Single(Parser.Parse($"{names} = {rows}, 1\n7").Diagnostics).Message,
            StringComparison.Ordinal);
    }

    [Fact]
    public void ADeeplyNestedRightHandSide_IsCounted()
    {
        // Written delimiters nest; one list inside the other is one item at every depth.
        const int depth = 90;
        AssertWarning(
            Assert.Single(Parser.Parse($"x, y = {new string('[', depth)}1, 2{new string(']', depth)}\n7").Diagnostics),
            new SourceSpan(1, 1, 1, 5),
            Message("x, y", "2 items", 1));

        // A group is transparent, so the same nesting of groups supplies the two items.
        AssertSilent($"x, y = {new string('(', depth)}1, 2{new string(')', depth)}\n7");

        // A long operator chain is one uncertain row.
        AssertSilent($"x, y = {string.Join(" + ", Enumerable.Repeat("1", 200))}\n7");
    }

    // ── 7. Beside errors and other warnings ──────────────────────────────────────────

    [Theory]
    // The targets are not the ones the author wrote, or they are no pattern.
    [InlineData("x, x = 1\n7")]
    [InlineData("*x, *y, z = 1\n7")]
    [InlineData("x*, y = 1\n7")]
    [InlineData("(x, y) = 1\n7")]
    [InlineData("@, y = 1\n7")]
    // Recovery chose where the targets start: this may be a missing comma before three targets.
    [InlineData("a b, c = 1\n7")]
    [InlineData("open A, x, y = 1\n7")]
    [InlineData("public x, y = 1\n7")]
    // The right-hand side is missing, unfinished or recovered.
    [InlineData("x, y =")]
    [InlineData("x, y = [1\n7")]
    [InlineData("x, y = 1 2\n7")]
    [InlineData("x, y = 1;2\n7")]
    [InlineData("x, y = 1 )\n7")]
    [InlineData("x, y = 1 @ 2\n7")]
    [InlineData("x, y = @")]
    [InlineData("x, y = [1, ]\n7")]
    // Refused text can hold several items.
    [InlineData("x, y = \"a, b\"\n7")]
    [InlineData("x, y = [\"a, b\"]\n7")]
    [InlineData("x, y = 'a, b\n7")]
    public void ARecoveredAssignment_ReportsItsErrorsAlone(string source)
    {
        var parsed = Parser.Parse(source);
        Assert.True(parsed.HasErrors, source);
        Assert.All(parsed.Diagnostics, static diagnostic => Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity));
        Assert.DoesNotContain(parsed.Diagnostics, static diagnostic => diagnostic.Code == Mismatch);
    }

    [Theory]
    [InlineData("1e6145", DiagnosticCode.NumberLiteralTooLarge)]
    [InlineData("-1e-6177", DiagnosticCode.InvalidNumberLiteral)]
    [InlineData("[[\u0663]]", DiagnosticCode.InvalidNumberLiteral)]
    [InlineData("[\"a, b\" + 1]", DiagnosticCode.UnsupportedDoubleQuotedString)]
    [InlineData("[[\"a, b\"]]", DiagnosticCode.UnsupportedDoubleQuotedString)]
    public async Task ARejectedLiteral_SuppressesOnlyTheContainingAssignmentsWarning(string rhs, DiagnosticCode code)
    {
        // The lexer has already reported the error before parsing either assignment. The next
        // assignment really does supply one item, even when it is the literal zero.
        var source = $"x, y = {rhs}\na, b = 0\n7";
        foreach (var parsed in new[] { Parser.Parse(source), await Parser.ParseAsync(source) })
        {
            Assert.Equal([code, Mismatch], parsed.Diagnostics.Select(static d => d.Code));
            Assert.Equal(DiagnosticSeverity.Error, parsed.Diagnostics[0].Severity);
            AssertWarning(parsed.Diagnostics[1], new SourceSpan(2, 1, 2, 5), Message("a, b", "2 items", 1));
        }
    }

    [Theory]
    // A reported character that fills no gap is invisible to the grammar, as a comment is (syntax.md).
    [InlineData("@x, y = 1\n7")]
    [InlineData("x@, y = 1\n7")]
    [InlineData("x, y = 1 @\n7")]
    [InlineData("x, y = @1\n7")]
    [InlineData("{ @ x, y = 1\n x }")]
    public void AStrayCharacter_AddsItsOwnErrorAndChangesNothingElse(string source)
    {
        var parsed = Parser.Parse(source);

        Assert.Equal([DiagnosticCode.UnexpectedCharacter, Mismatch], parsed.Diagnostics.Select(static d => d.Code));
        Assert.Equal(Message("x, y", "2 items", 1), parsed.Diagnostics[1].Message);
        Assert.True(parsed.HasErrors);
    }

    [Fact]
    public void AnIndependentError_IsKeptBesideTheWarning()
    {
        // The second assignment redeclares `x`: an error of its own, and its pattern still needs two items.
        var parsed = Parser.Parse("x = 5\nx, y = 1\n7");

        Assert.Equal(
            [(DiagnosticCode.DuplicateProperty, DiagnosticSeverity.Error), (Mismatch, DiagnosticSeverity.Warning)],
            parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Severity)));
        Assert.True(parsed.HasErrors);
        AssertWarning(parsed.Diagnostics[1], new SourceSpan(2, 1, 2, 5), Message("x, y", "2 items", 1));

        // An error on another line does not touch an assignment that was read as written.
        var elsewhere = Parser.Parse("x, y = 1\nA = )\n7");
        Assert.True(elsewhere.HasErrors);
        AssertWarning(
            Assert.Single(elsewhere.Diagnostics, static diagnostic => diagnostic.Severity == DiagnosticSeverity.Warning),
            new SourceSpan(1, 1, 1, 5),
            Message("x, y", "2 items", 1));
    }

    [Fact]
    public async Task BothWarningsAndAnError_StandInWrittenOrder_AndOnlyTheErrorBlocks()
    {
        const string warned = "F(v) = 1\nF(0) = 2\nx, y = 1\n";
        var warnings = Parser.Parse(warned + "F(0)");
        Assert.Equal([DiagnosticCode.UnreachableClauseAfterCatchAll, Mismatch], warnings.Diagnostics.Select(static d => d.Code));
        Assert.All(warnings.Diagnostics, static d => Assert.Equal(DiagnosticSeverity.Warning, d.Severity));
        Assert.Equal("ok 1", await RunAsync(warned + "F(0)"));

        const string failing = warned + "A = 1\nA = 2\nF(0)";
        var parsed = Parser.Parse(failing);
        Assert.Equal(
            [DiagnosticCode.UnreachableClauseAfterCatchAll, Mismatch, DiagnosticCode.DuplicateProperty],
            parsed.Diagnostics.Select(static d => d.Code));
        foreach (var run in new[] { KatLangEngine.Run(failing), await KatLangEngine.RunAsync(failing) })
            Assert.Equal(KatLangErrorCode.DuplicateProperty, Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors).Code);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public async Task AtASmallDiagnosticLimit_OmittedWarningsNeverBlock_AndALaterErrorDoes(int limit)
    {
        // Three warnings, more than the list keeps.
        const string warned = "a, b = 1\nc, d = 1\ne, f = 1\n";
        var parsed = Parser.Parse(warned + "7", Limited(limit));

        Assert.Equal(limit + 1, parsed.Diagnostics.Count);
        Assert.All(parsed.Diagnostics.Take(limit), static d => Assert.Equal(Mismatch, d.Code));
        // The marker takes the severity of what it stands for: only warnings were omitted.
        var marker = parsed.Diagnostics[^1];
        Assert.Equal((DiagnosticCode.DiagnosticCountExceeded, DiagnosticSeverity.Warning), (marker.Code, marker.Severity));
        Assert.Null(marker.Span);
        Assert.False(parsed.HasErrors);
        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(KatLangEngine.Run(warned + "7", Limited(limit))).Value);
        Assert.Equal(new Result.Atom(7), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(warned + "7", Limited(limit))).Value);

        // A genuine error the list has no room for still blocks the run.
        const string failing = warned + "A = 1\nA = 2\n7";
        var blocked = Parser.Parse(failing, Limited(limit));
        Assert.Equal(
            (DiagnosticCode.DiagnosticCountExceeded, DiagnosticSeverity.Error),
            (blocked.Diagnostics[^1].Code, blocked.Diagnostics[^1].Severity));
        Assert.True(blocked.HasErrors);
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(failing, Limited(limit)));
        Assert.Equal(KatLangErrorCode.DiagnosticCountExceeded, Assert.Single(failure.Errors).Code);
    }

    // ── 8. The static count against the evaluator ────────────────────────────────────

    private const string UncertainDeclarations = "One = 1\nTwo(v)* = v, v\nMany = [1, 2, 3]\n";

    /// <summary>
    /// Row lists of up to three rows, each row a small nested form. The uncertain set has leaves that fail,
    /// resolve or call. Only the text is generated: the count to expect always comes from a run.
    /// </summary>
    private static IEnumerable<string> RightHandSides(bool uncertain)
    {
        string[] leaves = uncertain ? ["1", "1 / 0", "One", "Two(1)", "Many", "(1, 1 / 0)"] : ["1", "()", "[]", "(1, 2)"];
        var nested = new List<string>(leaves);
        foreach (var leaf in leaves)
            nested.AddRange([$"[{leaf}]", $"({leaf}, 3)", $"[{leaf}, 3]", $"{{ {leaf} }}", $"[[{leaf}]*]", $"([{leaf}]*)"]);

        var rows = new List<string>();
        foreach (var form in nested)
            rows.AddRange([form, $"[{form}]", $"({form})*"]);

        foreach (var row in rows)
            yield return row;
        for (var index = 0; index < rows.Count; index++)
        {
            yield return $"{rows[index]}, {rows[(index * 7 + 3) % rows.Count]}";
            yield return $"{rows[index]}, {rows[(index * 5 + 1) % rows.Count]}, {rows[(index * 11 + 2) % rows.Count]}";
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void TheStaticCount_AgreesWithTheEvaluator(bool uncertain)
    {
        (string Pattern, string Required)[] patterns =
            [("x, y", "2 items"), ("x, y, z", "3 items"), ("x, *rest, z", "at least 2 items")];
        var (warned, silent, unknown) = (0, 0, 0);

        foreach (var rightHandSide in RightHandSides(uncertain).Distinct(StringComparer.Ordinal))
        {
            foreach (var (pattern, required) in patterns)
            {
                var source = $"{UncertainDeclarations}{pattern} = {rightHandSide}\nx";
                var parsed = SourceProvenance.ParseValid(source);
                var warning = parsed.Diagnostics.SingleOrDefault();

                var result = Evaluator.Run(new Expr.AlgorithmExpr(parsed.Root));
                var counted = result.IsError ? CountsOf(WithoutContexts(result.Error)) : null;

                if (warning is not null)
                {
                    // Soundness: the run counts exactly the items the warning names, and refuses them.
                    Assert.True(counted is not null, $"warned, but the run did not refuse a count:\n{source}\n{warning}");
                    AssertWarning(warning, new SourceSpan(4, 1, 4, pattern.Length + 1), Message(pattern, required, counted.Value.Supplied));
                    warned++;
                }
                else if (counted is null)
                {
                    silent++;
                }
                else
                {
                    // Completeness: only a right-hand side with an uncertain leaf may be refused without a warning.
                    Assert.True(uncertain, $"refused with {counted} and no warning:\n{source}");
                    unknown++;
                }
            }
        }

        // Every bucket is populated, so neither direction passes vacuously.
        Assert.True(warned > 50, $"{warned} warned");
        Assert.True(silent > 50, $"{silent} silent");
        Assert.Equal(uncertain, unknown > 20);
    }

    // ── 9. The program itself is unchanged ───────────────────────────────────────────

    [Fact]
    public void TheElaboration_OfAWarnedAssignment_IsTheOrdinaryOne()
    {
        // One hoisted source, one property per target, one shared receiver: as for a count that fits.
        static (string Names, int Receivers, int Outputs) Shape(string source)
        {
            var root = Assert.IsType<Algorithm.User>(SourceProvenance.ParseValid(source).Root);
            var receivers = root.Properties.Skip(1)
                .Select(static property => Assert.IsType<Algorithm.User>(property.Value))
                .Select(static body => Assert.IsType<Expr.Call>(Assert.Single(body.Output)))
                .Select(static call => Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(call.Function).Algorithm))
                .Select(static helper => Assert.IsType<UnpackingParameterPattern>(Assert.Single(helper.ParameterPatterns)))
                .Distinct<object>(ReferenceEqualityComparer.Instance)
                .Count();
            return (string.Join(" ", root.Properties.Select(static property => property.Name)), receivers, root.Output.Count);
        }

        Assert.Equal(("$deconstruct$0 x y", 1, 1), Shape("x, y = 1\n7"));
        Assert.Equal(Shape("x, y = 1, 2\n7"), Shape("x, y = 1\n7"));
    }

    [Fact]
    public void TheCode_HasItsOwnPublicProjection()
    {
        var warning = Assert.Single(Parser.Parse("x, y = 1\n7").Diagnostics);
        var projected = KatLangError.FromDiagnostic(warning);

        Assert.Equal(KatLangErrorCode.DeconstructionCountMismatch, projected.Code);
        Assert.NotEqual(KatLangErrorCode.ArityMismatch, projected.Code);
        Assert.Equal($"[1:1] {warning.Message}", projected.ToString());
    }
}
