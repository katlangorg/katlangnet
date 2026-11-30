namespace KatLang.Tests;

public class KatLangEngineTests
{
    private static Func<string, CancellationToken, ValueTask<string>> MockDownloader(
        Dictionary<string, string> files)
    {
        return (url, _) =>
        {
            if (files.TryGetValue(url, out var content))
                return ValueTask.FromResult(content);

            var trimmed = url.TrimEnd('/');
            if (files.TryGetValue(trimmed, out content))
                return ValueTask.FromResult(content);

            throw new Exception($"404: {url}");
        };
    }

    private static string Lines(params string[] lines)
        => string.Join(Environment.NewLine, lines);

    // ── Run ──────────────────────────────────────────────────────────────────

    [Fact]
    public void Run_SimpleExpression_ReturnsSuccess()
    {
        var result = KatLangEngine.Run("2 + 3");
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([5m], success.HostAtoms());
        Assert.NotNull(success.Root);
        Assert.NotNull(success.Value);
    }

    [Fact]
    public void Run_MultipleOutputs_ReturnsAllAtoms()
    {
        var result = KatLangEngine.Run("1, 2, 3");
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([1m, 2m, 3m], success.HostAtoms());
    }

    [Fact]
    public void Run_PropertyOnlyProgram_ReturnsNoProgramOutput()
    {
        var result = KatLangEngine.Run("T = 4");

        var noOutput = Assert.IsType<RunResult.NoProgramOutput>(result);
        Assert.NotNull(noOutput.Root);
        Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, noOutput.Message);
        Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, noOutput.ToDisplayString());
    }

    [Fact]
    public void Run_MultiplePropertyDefinitionsWithoutOutput_ReturnsNoProgramOutput()
    {
        var result = KatLangEngine.Run(
            """
            Price = 10
            Tax = 2
            Total = Price + Tax
            """);

        Assert.IsType<RunResult.NoProgramOutput>(result);
    }

    [Fact]
    public void Run_PropertyOnlyProgram_WithTrailingOutput_ReturnsSuccess()
    {
        var result = KatLangEngine.Run("T = 4\nT");

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([4m], success.HostAtoms());
        Assert.Equal("4", success.ToDisplayString());
    }

    [Fact]
    public void Run_EmptySequenceValue_ReturnsEmptySequenceSuccess()
    {
        var result = KatLangEngine.Run("()");

        var success = Assert.IsType<RunResult.Success>(result);
        var group = Assert.IsType<Result.SequenceValue>(success.Value);
        Assert.Empty(group.Items);
        Assert.Empty(success.HostAtoms());
        Assert.Equal("()", success.ToDisplayString());
    }

    [Fact]
    public void Run_PropertyOnlyProgram_WithEmptySequenceOutput_ReturnsEmptySequenceSuccess()
    {
        var result = KatLangEngine.Run("T = 4\n()");

        var success = Assert.IsType<RunResult.Success>(result);
        var group = Assert.IsType<Result.SequenceValue>(success.Value);
        Assert.Empty(group.Items);
        Assert.Empty(success.HostAtoms());
    }

    [Fact]
    public void Run_EmptySequenceForms_DisplayCanonically()
    {
        AssertDisplay("()", "()");
        AssertDisplay("x = ()\nx", "()");
        AssertDisplay("(())", "()");
        AssertDisplay("x = (())\nx", "()");
        AssertDisplay("((()))", "()");
    }

    [Fact]
    public void Run_EmptyCollectedListOutputSlot_StaysVisibleUnlessSpread()
    {
        // The empty collected list is the exact list [] and stays a visible slot.
        AssertDisplay("x, *rest = 1\nrest", "[]");
        AssertDisplay("x, *rest = 1\nrest\nx", "[]\n1");
        // Spreading the empty list opens it and contributes zero items.
        AssertDisplay("x, *rest = 1\nrest*, x", "1");
    }

    [Fact]
    public void Run_EmptyAndNestedEmptySpread_Canonicalize()
    {
        AssertDisplay("1, ()*, 2", "1\n2");
        AssertDisplay("1, (())*, 2", "1\n2");
    }

    [Fact]
    public void Run_LoopStepEmptySequenceOutput_PreservesVisibleStateSlot()
        => AssertDisplay("Step(x) = ()\nStep(1).repeat(1)", "()");

    [Fact]
    public void Run_IfMultiOutputBranchProperty_DisplaysOneGroupedRow()
    {
        // Issue #130: `if` returns the selected branch as one value boundary, so a
        // multi-output property branch displays as a single grouped sequence row.
        AssertDisplay("X = 1, 2, 3\nif(true, X, X)", "(1, 2, 3)");
        AssertDisplay("X = 1, 2, 3\nif(false, X, X)", "(1, 2, 3)");
        // Explicit spread opens it back into separate rows.
        AssertDisplay("X = 1, 2, 3\nif(true, X, X)*, 997", "1\n2\n3\n997");
    }

    [Fact]
    public void Run_IfSpreadArgument_OpensIntoThreeArguments()
    {
        // Issue #131: explicit spread in call-argument position supplies the value's items
        // into the three `if` argument slots, so `if(X*)` ≡ `if(true, 2, 3)` → 2.
        AssertDisplay("TrueResult = true, 2, 3\nif(TrueResult*)", "2");
        AssertDisplay("TrueResult = (true, 2, 3)\nif(TrueResult*)", "2");
        AssertDisplay("Pair = 2, 3\nif(true, Pair*)", "2");
        // Direct builtin `if` now matches the user-defined wrapper.
        AssertDisplay("TrueResult = true, 2, 3\nMyIF(a, b, c) = if(a, b, c)\nMyIF(TrueResult*)", "2");
    }

    [Fact]
    public void Run_IfSpreadArgument_WrongExpandedArity_IsEvalFailureNotParseFailure()
    {
        // The spread now parses; a wrong expanded count surfaces as an evaluation
        // arity error, not a parser arity error.
        var result = KatLangEngine.Run("Two = 1, 2\nif(Two*)");
        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        Assert.Contains(failure.Errors, e => e.Message.Contains("3 arguments"));
    }

    private static void AssertDisplay(string source, string expected)
    {
        var result = KatLangEngine.Run(source);
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal(expected, success.ToDisplayString().Replace("\r\n", "\n"));
    }

    [Fact]
    public void Run_ParseError_ReturnsParseFai1ure()
    {
        var result = KatLangEngine.Run("2 +");
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.NotEmpty(failure.Errors);
        Assert.All(failure.Errors, e => Assert.NotNull(e.Message));
    }

    [Fact]
    public void Run_ParseError_HasSpanInfo()
    {
        var result = KatLangEngine.Run("2 +");
        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.NotNull(error.Span);
        Assert.NotNull(error.Span);
    }

    [Fact]
    public void Run_ParseFailure_HasNoRoot()
    {
        var result = KatLangEngine.Run("2 +");
        Assert.IsType<RunResult.ParseFailure>(result);
        // ParseFailure has no Root property — enforced by the type system
    }

    [Fact]
    public void Run_LoadWithoutDownloader_ReturnsParseFailure()
    {
        var result = KatLangEngine.Run("open 'https://katlang.org/demo/lib.kat'\n1");

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Contains(failure.Errors,
            error => error.Message.Contains("module elaboration is unavailable", StringComparison.OrdinalIgnoreCase));
    }

    [Fact]
    public async Task RunAsync_LoadWithDownloader_ReturnsSuccess()
    {
        var source = "open Lib\npublic Lib = load('https://katlang.org/demo/lib.kat')\nX";
        var options = new RunOptions
        {
            DownloadCode = MockDownloader(new Dictionary<string, string>
            {
                ["https://katlang.org/demo/lib.kat"] = "public X = 7"
            })
        };

        var result = await KatLangEngine.RunAsync(source, options);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([7m], success.HostAtoms());
    }

    [Fact]
    public async Task Run_LoadedHtml_ReportsLoadSiteWithoutEvaluatingTheCaller()
    {
        // Even an otherwise evaluable caller must stop at a front-end error.
        var source = """
            A = load('https://katlang.org/libraries2/example.kat')
            Use(z) = A.X
            Use(0)
            """;
        var options = new RunOptions
        {
            DownloadCode = (_, _) => ValueTask.FromResult("""
                <!doctype html>
                <html>
                  <body>Not found</body>
                </html>
                """)
        };

        var result = await KatLangEngine.RunAsync(source, options);

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Collection(
            failure.Errors,
            error =>
            {
                Assert.Contains("cannot load 'https://katlang.org/libraries2/example.kat'", error.Message);
                Assert.Contains("returned HTML", error.Message);
                Assert.Equal(1, Assert.NotNull(error.Span).Start.Line);
                Assert.Equal(5, Assert.NotNull(error.Span).Start.Column);
            });
    }

    [Fact]
    public void Run_EvalError_ReturnsEvalFailure()
    {
        var result = KatLangEngine.Run("1 / 0");
        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        Assert.NotEmpty(failure.Errors);
        Assert.Contains("zero", failure.Errors[0].Message, StringComparison.OrdinalIgnoreCase);
    }

    [Fact]
    public void Run_EvalError_HasRoot()
    {
        var result = KatLangEngine.Run("1 / 0");
        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        Assert.NotNull(failure.Root);
        Assert.IsType<Algorithm.User>(failure.Root);
    }

    [Fact]
    public void Run_EvalError_UnknownName_ReturnsEvalFailure()
    {
        var result = KatLangEngine.Run("nonexistent");
        Assert.IsType<RunResult.EvalFailure>(result);
    }

    [Fact]
    public void Run_WhileStepStateArityMismatch_GuidesNestedCapture()
    {
        var source = """
            Outer = {
                Step = {
                    n,
                    acc + 1,
                    acc < 3
                }

                Step(n, 0).while[1]
            }

            Outer(5)
            """;

        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("`while` step expects 1 state value for 1 parameter 'acc'", error.Message, StringComparison.Ordinal);
        Assert.Contains("current loop state has 2 state values", error.Message, StringComparison.Ordinal);
        Assert.Contains("names already bound by an enclosing algorithm are captured", error.Message, StringComparison.Ordinal);
        Assert.Contains("candidate", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Run_RepeatStepStateArityMismatch_GuidesNestedCapture()
    {
        var source = """
            Outer = {
                Step = {
                    n,
                    acc + 1
                }

                Step(n, 0).repeat(1)[1]
            }

            Outer(5)
            """;

        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("`repeat` step expects 1 state value for 1 parameter 'acc'", error.Message, StringComparison.Ordinal);
        Assert.Contains("current loop state has 2 state values", error.Message, StringComparison.Ordinal);
        Assert.Contains("names already bound by an enclosing algorithm are captured", error.Message, StringComparison.Ordinal);
        Assert.Contains("candidate", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Run_NoOutputAlgorithmUsedAsValue_ReturnsEvalFailure()
    {
        var result = KatLangEngine.Run(
            """
            Lib = {
              Prop = 7
            }
            Lib == ()
            """);

        Assert.IsType<RunResult.EvalFailure>(result);
    }

    [Fact]
    public void Run_NoOutputBodyForcedThroughDotCall_ReturnsEvalFailure()
    {
        var result = KatLangEngine.Run("C = {}\nC.count");

        Assert.IsType<RunResult.EvalFailure>(result);
    }

    [Theory]
    [InlineData("1 + 'x'")]
    [InlineData("Id(x) = x\nId(1, 2)")]
    [InlineData("Lib = {\n  A = 1\n}\nLib.B")]
    public void Run_OrdinaryEvalErrors_ReturnEvalFailure(string source)
    {
        var result = KatLangEngine.Run(source);

        Assert.IsType<RunResult.EvalFailure>(result);
    }

    /// <summary>
    /// SYN-05: a wrong-arity `if` call is an EVALUATION failure against the
    /// resolved builtin signature, not a parse failure from its spelling — the
    /// same partition every other fixed-arity builtin has always been in.
    /// </summary>
    [Theory]
    [InlineData("10 * if(7 < 6, 1)", "Callable `if(condition, whenTrue, whenFalse)` expects 3 arguments, but was called with 2 arguments.")]
    [InlineData("10 * count(1, 2, 3)", "Callable `count(collection)` expects 1 argument, but was called with 3 arguments.")]
    public void Run_WrongArityBuiltinCall_ReturnsEvalFailure(string source, string expectedMessage)
    {
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains(expectedMessage, error.Message);
    }

    [Fact]
    public void Run_OutputDotCall_IsOrdinaryMemberCall()
    {
        var result = KatLangEngine.Run(
            """
            Algo = {
              Output(x) = x + 1
            }
            Algo.Output(6)
            """);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal("7", success.ToDisplayString());
    }

    [Fact]
    public void Run_OutputNamedPropertyAlone_IsNoProgramOutput()
    {
        // The former explicit-output spelling is an ordinary property
        // definition: with no expression rows the program has no output.
        var result = KatLangEngine.Run("Output = 42");

        Assert.IsType<RunResult.NoProgramOutput>(result);
    }

    [Fact]
    public void Run_CallToNoOutputAlgorithm_ChecksSuppliedArityBeforeMissingOutput()
    {
        var result = KatLangEngine.Run(
            """
            Algo = {
              Prop = 7
            }
            Algo(6)
            """);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.ArityMismatch, error.Code);
        Assert.Equal("Callable `Algo` expects 0 arguments, but was called with 1 argument.", error.Message);
    }

    [Fact]
    public void Run_ParametrizedContainerWithoutOutput_ReturnsParseFailure()
    {
        var result = KatLangEngine.Run(
            """
            Algo(x, y) = {
              Prop = 7
            }
            """);

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("declares explicit parameters", error.Message);
        Assert.Contains("does not define an output", error.Message);
    }

    [Fact]
    public void Run_Filter_NonCallablePredicate_NamesTheNonCallableSlot()
    {
        // A value in the predicate slot has no CALLABLE identity: NotAnAlgorithm, named by the
        // slot's role and never described as a callable with zero parameters (Q-06).
        var result = KatLangEngine.Run("range(1, 5).filter(1)");

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.NotAnAlgorithm, error.Code);
        Assert.Contains("The filter predicate is not callable: the argument supplied for it is a value, not an algorithm.", error.Message);
        Assert.DoesNotContain("Expected 0 parameters", error.Message);
    }

    [Fact]
    public void Run_HidesBlockWrapping_RootIsAlgorithm()
    {
        var result = KatLangEngine.Run("42");
        var success = Assert.IsType<RunResult.Success>(result);
        Assert.IsType<Algorithm.User>(success.Root);
    }

    [Fact]
    public void Run_IsSuccess_IsFailure_Flags()
    {
        var ok = KatLangEngine.Run("1");
        Assert.True(ok.IsSuccess);
        Assert.False(ok.IsFailure);

        var noOutput = KatLangEngine.Run("T = 4");
        Assert.False(noOutput.IsSuccess);
        Assert.True(noOutput.IsNoProgramOutput);
        Assert.False(noOutput.IsFailure);

        var parseErr = KatLangEngine.Run("2 +");
        Assert.False(parseErr.IsSuccess);
        Assert.True(parseErr.IsFailure);

        var evalErr = KatLangEngine.Run("1 / 0");
        Assert.False(evalErr.IsSuccess);
        Assert.True(evalErr.IsFailure);
    }

    [Fact]
    public void Run_PatternMatchingOnResult_IsExhaustive()
    {
        var result = KatLangEngine.Run("5 * 5");
        var text = result switch
        {
            RunResult.Success s => string.Join(" ", s.HostAtoms()),
            RunResult.NoProgramOutput n => n.ToDisplayString(),
            RunResult.ParseFailure p => $"parse: {p.Errors.Count}",
            RunResult.EvalFailure e => $"eval: {e.Errors.Count}",
        };
        Assert.Equal("25", text);
    }

    // ── EvaluateToAtoms ──────────────────────────────────────────────────────

    [Fact]
    public void EvaluateToAtoms_SimpleExpression_ReturnsAtoms()
    {
        var atoms = KatLangEngine.EvaluateToAtoms("3 * 4");
        Assert.Equal([12m], atoms);
    }

    [Fact]
    public void EvaluateToAtoms_MultipleOutputs_ReturnsAll()
    {
        var atoms = KatLangEngine.EvaluateToAtoms("10, 20, 30");
        Assert.Equal([10m, 20m, 30m], atoms);
    }

    [Fact]
    public void EvaluateToAtoms_ParseError_Throws()
    {
        var ex = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms("2 +"));
        Assert.NotEmpty(ex.Errors);
    }

    [Fact]
    public void EvaluateToAtoms_EvalError_Throws()
    {
        var ex = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms("1 / 0"));
        Assert.NotEmpty(ex.Errors);
    }

    [Fact]
    public void EvaluateToAtoms_NoProgramOutput_Throws()
    {
        var ex = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms("T = 4"));

        var error = Assert.Single(ex.Errors);
        Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, error.Message);
    }

    // ── Text output comes from the structured result ─────────────────────────
    // The former `EvaluateToString` convenience (atoms joined by spaces, error text on
    // failure) was removed before release: it returned failure text through the same
    // string channel as program output and silently dropped strings and Booleans. Text is
    // rendered from the RunResult, whose variant keeps failure distinguishable.

    [Fact]
    public void DisplayText_ComesFromTheStructuredResult_SoFailureStaysDistinguishable()
    {
        var success = KatLangEngine.Run("5 + 5");
        Assert.True(success.IsSuccess);
        Assert.Equal("10", success.ToDisplayString());

        var rows = KatLangEngine.Run("1, 2, 3");
        Assert.True(rows.IsSuccess);
        Assert.Equal(["1", "2", "3"], rows.ToDisplayString().Split(Environment.NewLine));

        var parseFailure = KatLangEngine.Run("2 +");
        Assert.IsType<RunResult.ParseFailure>(parseFailure);
        Assert.NotEmpty(parseFailure.ToDisplayString());

        var evalFailure = KatLangEngine.Run("1 / 0");
        Assert.IsType<RunResult.EvalFailure>(evalFailure);
        Assert.Contains("zero", evalFailure.ToDisplayString(), StringComparison.OrdinalIgnoreCase);

        var noOutput = KatLangEngine.Run("T = 4");
        Assert.True(noOutput.IsNoProgramOutput);
        Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, noOutput.ToDisplayString());
    }

    [Fact]
    public void DisplayText_KeepsStringsAndBooleans_ThatAnAtomOnlyProjectionDrops()
    {
        Assert.Equal("hello", KatLangEngine.Run("'hello'").ToDisplayString());
        Assert.Equal("true", KatLangEngine.Run("true").ToDisplayString());
        Assert.Empty(KatLangEngine.EvaluateToAtoms("'hello', true"));
    }

    // ── Parser.Parse with RunOptions ─────────────────────────────────────────

    [Fact]
    public void Parser_Parse_WithoutOptions_Works()
    {
        var result = Parser.Parse("42");
        Assert.False(result.HasErrors);
        Assert.NotNull(result.Root);
    }

    [Fact]
    public void Parser_Parse_WithNullParseOptions_Works()
    {
        var result = Parser.Parse("42", (RunOptions?)null);
        Assert.False(result.HasErrors);
        Assert.NotNull(result.Root);
    }

    [Fact]
    public void Parser_Parse_WithEmptyParseOptions_Works()
    {
        var result = Parser.Parse("42", new RunOptions());
        Assert.False(result.HasErrors);
        Assert.NotNull(result.Root);
    }

    [Fact]
    public void Parser_Parse_WithEmptyParseOptions_RejectsLoad()
    {
        var result = Parser.Parse(
            "Lib = load('https://katlang.org/demo/lib.kat')",
            new RunOptions());

        Assert.True(result.HasErrors);
        Assert.Contains(result.Diagnostics,
            diagnostic => diagnostic.Message.Contains("module elaboration is unavailable", StringComparison.OrdinalIgnoreCase));
    }

    // ── RunResult.ToDisplayString ────────────────────────────────────────────

    [Fact]
    public void RunResult_ToDisplayString_OnSuccess_ShowsAtoms()
    {
        var result = KatLangEngine.Run("7");
        Assert.Equal("7", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_FlatMultiOutput_DisplaysRows()
    {
        var result = KatLangEngine.Run("1, 2, 3");

        Assert.Equal(Lines("1", "2", "3"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_CommaWithSequenceValue_DisplaysRows()
    {
        var result = KatLangEngine.Run("1, (2, 3)");

        Assert.Equal(Lines("1", "(2, 3)"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_NewlineAdjacencyAfterComma_DisplaysRows()
    {
        var result = KatLangEngine.Run(
            """
            1, 2
            3
            """);

        Assert.Equal(Lines("1", "2", "3"), result.ToDisplayString());
    }

    [Theory]
    [InlineData("1, 2")]
    [InlineData("(1, 2)")]
    public void RunResult_ToDisplayString_CommaRowsAndSequenceValue_DisplayExpectedShape(string source)
    {
        var result = KatLangEngine.Run(source);

        Assert.Equal(source.StartsWith('(') ? "(1, 2)" : Lines("1", "2"), result.ToDisplayString());
    }

    [Theory]
    [InlineData("1, 2, 3")]
    [InlineData("1, (2, 3)")]
    public void RunResult_ToDisplayString_CommaSlots_DisplayRowsOrSequenceValue(string source)
    {
        var result = KatLangEngine.Run(source);

        Assert.Equal(source.Contains("(2, 3)", StringComparison.Ordinal) ? Lines("1", "(2, 3)") : Lines("1", "2", "3"), result.ToDisplayString());
    }

    [Theory]
    [InlineData("(1, 2)")]
    [InlineData("((1, 2))")]
    public void RunResult_ToDisplayString_ParenthesizedSlots_DisplayOneSequenceValue(string source)
    {
        var result = KatLangEngine.Run(source);

        Assert.Equal("(1, 2)", result.ToDisplayString());
    }

    [Fact]
    public void Run_CallArgumentsWithoutComma_IsAParseFailure_CommaCallSucceeds()
    {
        // SYN-07A at the public engine: `Add(1 2)` is a parse failure carrying
        // the separator family; `Add(1, 2)` is the two-argument call.
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("Add(x, y) = x + y\nAdd(1 2)"));
        Assert.Equal(KatLangErrorCode.UnseparatedSameLineItem, Assert.Single(failure.Errors).Code);

        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run("Add(x, y) = x + y\nAdd(1, 2)"));
        Assert.Equal([3m], success.HostAtoms());
    }

    [Theory]
    [InlineData("Add(x, y) = x + y\nAdd(1, 2)")]
    [InlineData("Add(x, y) = x + y\nAdd (1, 2)")]
    public void Run_DirectCallWhitespaceBeforeParen_IsSameCall(string source)
    {
        var result = KatLangEngine.Run(source);

        Assert.Equal("3", result.ToDisplayString());
    }

    [Theory]
    [InlineData("Add(x, y) = x + y\nAdd(\n1, 2\n)")]
    public void Run_OpenedCallDelimiterSpansLines_IsSameCall(string source)
    {
        // Multiline calls open the delimiter before the newline; the
        // already-open argument list spans lines normally.
        var result = KatLangEngine.Run(source);

        Assert.Equal("3", result.ToDisplayString());
    }

    [Theory]
    [InlineData("open A...", "Expected property name after '.'.")]
    [InlineData("open A...B", "Expected property name after '.'.")]
    [InlineData("open 'url'...", "Expected ',' between open targets")]
    [InlineData("open A, 'url'...", "Expected ',' between open targets")]
    public void Run_OpenEllipsisRemnant_ReportsOrdinaryParseFailure(string source, string expectedMessage)
    {
        // `...` is not a token: it lexes as three dots, so a legacy
        // ellipsis-marked open target fails through the ordinary dotted-target
        // and open-separator diagnostics; the rejection happens at parse time,
        // before any evaluation.
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Contains(
            failure.Errors,
            error => error.Message.Contains(expectedMessage, StringComparison.Ordinal));
    }

    [Theory]
    [InlineData("open A*")]
    [InlineData("open A**")]
    [InlineData("open A, B*")]
    public void Run_OpenSpreadExpressionTarget_ReportsParseFailure(string source)
    {
        // A spread-marked target parses to a spread expression, which is not
        // an open form; the rejection happens at parse time, before any
        // evaluation.
        var result = KatLangEngine.Run(source + ", {}");

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Contains(
            failure.Errors,
            static error => error.Message.Contains(
                "Invalid open form: 'spread' is not allowed in open declarations",
                StringComparison.Ordinal));
    }

    [Fact]
    public void Run_ColonLedLineAfterDefinitionBody_ReportsParseFailure()
    {
        // ':' is not KatLang syntax: the retired colon selection written on the
        // line after its receiver is a parse error with the migration message
        // and its own error code.
        var result = KatLangEngine.Run("Pair = 1, 2\nP = Pair\n:0\nP");

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Contains(
            failure.Errors,
            static error => error.Code == KatLangErrorCode.RetiredColonSelection
                && error.Message.Contains("postfix brackets", StringComparison.Ordinal));
    }

    [Fact]
    public void Run_BracketLedLineAfterDefinitionBody_IsASeparateRow()
    {
        // A physical newline never continues a closed expression into postfix
        // selection: `P = Pair` newline `[0]` keeps P's body and adds the root
        // row `[0]`, so the program outputs `[0]` and then `P`.
        var result = KatLangEngine.Run("Pair = 1, 2\nP = Pair\n[0]\nP");

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal(2, success.OutputRows.Count);
    }

    [Fact]
    public void Run_ParenLedLineAfterDefinitionBody_DoesNotCreateRecursivePropertyCall()
    {
        // Regression: `A = Identity` newline `(A)` once parsed as
        // `A = Identity(A)`, so report-like programs recursed through their
        // own property and overflowed. The newline ends the body, `(A)` is a
        // report row, and the run terminates with ordinary diagnostics.
        var source = """
            Identity = x

            A = Identity
            (A)

            A
            """;
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        Assert.All(
            failure.Errors,
            static error => Assert.DoesNotContain("recursi", error.Message, StringComparison.OrdinalIgnoreCase));
    }

    [Fact]
    public void RunResult_ToDisplayString_SingleSequenceValueOutput_PreservesParentheses()
    {
        var result = KatLangEngine.Run("(1, 2, 3)");

        Assert.Equal("(1, 2, 3)", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MultipleSequenceValueOutputs_PreservesItemParentheses()
    {
        var result = KatLangEngine.Run("(1, 2), (3, 4)");

        Assert.Equal(Lines("(1, 2)", "(3, 4)"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_NestedSequenceValueOutputs_PreservesParentheses()
    {
        var result = KatLangEngine.Run("((1, 2), 3), (4, (5, 6))");

        Assert.Equal(Lines("((1, 2), 3)", "(4, (5, 6))"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MixedTopLevelOutput_DisplaysRows()
    {
        var result = KatLangEngine.Run("1, (2, 3), 4");

        Assert.Equal(Lines("1", "(2, 3)", "4"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_SemicolonSyntax_ReportsParseFailure()
    {
        var result = KatLangEngine.Run("(1, 2) ; 3");

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        Assert.Contains(failure.Errors, error => error.Message.Contains("Semicolon is not supported as an expression separator", StringComparison.Ordinal));
    }

    [Fact]
    public void RunResult_ToDisplayString_ReportStyleOutput_RemainsReadable()
    {
        var result = KatLangEngine.Run(
            """
            SalaryExpenses(amount, recurring, reimbursed) = amount, recurring, reimbursed

            SalaryExpenses(3800, 1, 0)
            ''
            SalaryExpenses(50, 0, 0)
            """);

        Assert.Equal(Lines("(3800, 1, 0)", "", "(50, 0, 0)"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_OrdinaryDotCallReceiver_ShowsSingleSequenceValueResult()
    {
        var result = KatLangEngine.Run(
            """
            Collect(list) = list
            (10, 20, 30).Collect
            """);

        Assert.Equal("(10, 20, 30)", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_VariadicDotCallReceiver_ShowsOneCollectedValue()
    {
        // A call boundary always returns one value, and dot-call passes a
        // value: the inline group is the ONE leading argument of
        // `Collect((10, 20, 30))`, collected as one item — [(10, 20, 30)],
        // displayed as a single row — alone or beside a written argument. Only
        // the fluent spread receiver supplies the three items.
        var result = KatLangEngine.Run(
            """
            Collect(*list) = list
            (10, 20, 30).Collect
            """);

        Assert.Equal("[(10, 20, 30)]", result.ToDisplayString());

        var beside = KatLangEngine.Run(
            """
            Collect(*list) = list
            (10, 20, 30).Collect(40)
            """);

        Assert.Equal("[(10, 20, 30), 40]", beside.ToDisplayString());

        var spread = KatLangEngine.Run(
            """
            Collect(*list) = list
            (10, 20, 30)*.Collect
            """);

        Assert.Equal("[10, 20, 30]", spread.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_VariadicDotCallReceiverSpread_OpensIntoRows()
    {
        // The fluent spread receiver supplies the three items as ordinary
        // argument slots, so the collected list is [10, 20, 30]; the explicit
        // caller-site spread then re-spreads the returned list into the
        // surrounding item supply, displaying separate rows.
        var result = KatLangEngine.Run(
            """
            Collect(*list) = list
            (10, 20, 30)*.Collect*, 997
            """);

        Assert.Equal(Lines("10", "20", "30", "997"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_FormatsGlobalDecimalOutput()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 3

            Math.Pi
            """);

        Assert.Equal("3.142", result.ToDisplayString());
    }

    [Theory]
    [InlineData(0, "3")]
    [InlineData(1, "3.1")]
    [InlineData(2, "3.14")]
    [InlineData(6, "3.141593")]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_RoundsAtCommonPlaces(
        int decimals,
        string expected)
    {
        var result = KatLangEngine.Run(
            $$"""
            MaxDecimalPlaces = {{decimals}}

            Math.Pi
            """);

        Assert.Equal(expected, result.ToDisplayString());
    }

    /// <summary>
    /// Final audit (September 2026): the fixed-point arm handed the runtime formatter an
    /// unrounded value, so the display tie rule was whatever <c>Decimal128.ToString("F")</c>
    /// happened to use — ties-to-even on .NET 11 RC1 (<c>0.125</c> at two places printed
    /// <c>0.12</c>) where the preview runtime rounded away from zero. KatLang owns the
    /// rounding: a midpoint rounds AWAY FROM ZERO, the same rule as <c>Math.Round</c>, so
    /// the displayed digits and <c>Math.Round(x, n)</c> always agree. A maximum alone shows the
    /// rounded value with no trailing zeros (<paramref name="expected"/>); the same count as
    /// minimum and maximum shows it at exactly that many places (<paramref name="fixedPlaces"/>).
    /// </summary>
    [Theory]
    [InlineData(2, "0.125", "0.13", "0.13")]
    [InlineData(2, "0.135", "0.14", "0.14")]
    [InlineData(2, "0.145", "0.15", "0.15")]
    [InlineData(2, "-0.125", "-0.13", "-0.13")]
    [InlineData(2, "1.005", "1.01", "1.01")]
    [InlineData(2, "2.345", "2.35", "2.35")]
    [InlineData(2, "2.675", "2.68", "2.68")]
    [InlineData(0, "0.5", "1", "1")]
    [InlineData(0, "1.5", "2", "2")]
    [InlineData(0, "2.5", "3", "3")]
    [InlineData(0, "-0.5", "-1", "-1")]
    [InlineData(0, "-2.5", "-3", "-3")]
    [InlineData(2, "-0.001", "-0", "-0.00")]
    [InlineData(1, "0.05", "0.1", "0.1")]
    [InlineData(2, "0.095", "0.1", "0.10")]
    [InlineData(2, "9.995", "10", "10.00")]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_RoundsTiesAwayFromZero_LikeMathRound(
        int decimals,
        string literal,
        string expected,
        string fixedPlaces)
    {
        var displayed = KatLangEngine.Run($"MaxDecimalPlaces = {decimals}\n{literal}").ToDisplayString();
        Assert.Equal(expected, displayed);
        Assert.Equal(
            fixedPlaces,
            KatLangEngine.Run($"MinDecimalPlaces = {decimals}\nMaxDecimalPlaces = {decimals}\n{literal}").ToDisplayString());

        // The same digits Math.Round produces for a value that has them.
        var rounded = Assert.IsType<RunResult.Success>(KatLangEngine.Run($"Math.Round({literal}, {decimals})"));
        Assert.Equal(
            System.Numerics.Decimal128.Parse(expected, System.Globalization.CultureInfo.InvariantCulture),
            Assert.Single(rounded.HostAtoms()));
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_FormatsNestedNumericLeaves()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 3

            (Math.Pi, Math.Exp(1))
            """);

        Assert.Equal("(3.142, 2.718)", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_FormatsDeepNestedNumericLeaves()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 2

            (Math.Pi, (Math.Exp(1), Math.Pi * 10))
            """);

        Assert.Equal("(3.14, (2.72, 31.42))", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_RemainsReadableProperty()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 6

            MaxDecimalPlaces
            """);

        Assert.Equal("6", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_CanBeUsedInsideExpression()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 6

            A = MaxDecimalPlaces + 1

            A
            """);

        Assert.Equal("7", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_OnlyUsesTopLevelProperty()
    {
        var result = KatLangEngine.Run(
            """
            A = {
                MaxDecimalPlaces = 2

                Math.Pi
            }

            A
            """);

        Assert.Equal("3.141592653589793238462643383279503", result.ToDisplayString());
    }

    private static void RunUnderCulture(string cultureName, Action assertions)
    {
        var previous = System.Globalization.CultureInfo.CurrentCulture;
        try
        {
            System.Globalization.CultureInfo.CurrentCulture =
                System.Globalization.CultureInfo.GetCultureInfo(cultureName);
            assertions();
        }
        finally
        {
            System.Globalization.CultureInfo.CurrentCulture = previous;
        }
    }

    [Theory]
    [InlineData("de-DE")]
    [InlineData("fr-FR")]
    [InlineData("en-US")]
    public void Display_CanonicalNumberFormatting_IsCultureInvariant(string cultureName)
    {
        // Canonical KatLang value display always uses `.` as the decimal
        // point, so fractional atoms can never collide with the `, ` element
        // separator of sequence/list rendering and output is identical on
        // every machine.
        RunUnderCulture(cultureName, () =>
        {
            Assert.Equal("(2.5, 3.5)", KatLangEngine.Run("(2.5, 3.5)").ToDisplayString());
            Assert.Equal("[1.5, -2.25]", KatLangEngine.Run("[1.5, -2.25]").ToDisplayString());
            Assert.Equal("1.0", KatLangEngine.Run("0.5 + 0.5").ToDisplayString());
            Assert.Equal("[1, (2.5, [3.5])]", KatLangEngine.Run("[1, (2.5, [3.5])]").ToDisplayString());
            Assert.Equal(
                "3.141592653589793238462643383279503",
                KatLangEngine.Run("Math.Pi").ToDisplayString());

            // MaxDecimalPlaces path stays invariant too.
            Assert.Equal(
                "3.14",
                KatLangEngine.Run("MaxDecimalPlaces = 2\nMath.Pi").ToDisplayString());

            // Diagnostics that render values keep the invariant form.
            var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("[1.5] + 1"));
            Assert.Contains("[1.5]", failure.ToDisplayString(), StringComparison.Ordinal);
        });
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_FormatsMixedNumericOutputRows()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 4

            Math.Pi
            Math.Exp(1)
            """);

        Assert.Equal(Lines("3.1416", "2.7183"), result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_DecimalPlaces_FormatScaledZeroByItsValue()
    {
        const string scaledZero = "0.000000000000000000000000000";

        // No setting: the stored quantum is shown. Any setting: the text depends on the value
        // only — a maximum alone shows the plain zero, and a minimum pads it to exactly that count.
        Assert.Equal(scaledZero, KatLangEngine.Run(scaledZero).ToDisplayString());
        Assert.Equal("0", KatLangEngine.Run($"MaxDecimalPlaces = 6\n\n{scaledZero}").ToDisplayString());
        Assert.Equal("0.000000", KatLangEngine.Run($"MinDecimalPlaces = 6\n\n{scaledZero}").ToDisplayString());
        Assert.Equal("0.000000", KatLangEngine.Run($"MinDecimalPlaces = 6\nMaxDecimalPlaces = 6\n\n{scaledZero}").ToDisplayString());
    }

    [Theory]
    [InlineData("9e6144 * 10", "Infinity")]          // overflow saturates to +Infinity
    [InlineData("(0 - 9e6144) * 10", "-Infinity")]   // ... and to -Infinity
    [InlineData("Math.Sqrt(-1)", "NaN")]             // domain violation
    [InlineData("Math.Ln(0)", "-Infinity")]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_KeepsKatLangSpellingForNonFiniteResults(
        string expression, string expectedDisplay)
    {
        // The public language surface, not only the renderer: a non-finite result
        // produced by ordinary evaluation keeps KatLang's canonical spelling when
        // MaxDecimalPlaces is in effect, instead of falling through to the runtime's
        // fixed-point formatting of special values.
        var source = $"MaxDecimalPlaces = 2\n\n{expression}";
        Assert.Equal(expectedDisplay, Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString());

        // A minimum alone, and a fixed two places, leave it alone as well: never padded.
        Assert.Equal(
            expectedDisplay,
            Assert.IsType<RunResult.Success>(KatLangEngine.Run($"MinDecimalPlaces = 2\n\n{expression}")).ToDisplayString());

        // Nested inside a sequence value and a list, the same owner applies.
        Assert.Equal(
            $"(1.50, {expectedDisplay}, [{expectedDisplay}])",
            Assert.IsType<RunResult.Success>(KatLangEngine.Run(
                $"MinDecimalPlaces = 2\nMaxDecimalPlaces = 2\n\n(1.5, {expression}, [{expression}])")).ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_DecimalPlaces_KeepTheSignOfZero_WhateverItsQuantum()
    {
        // With a setting present the text depends on the VALUE, not on the stored quantum: `-0`
        // and `-0.0` display alike, and the sign is kept. A maximum alone never pads; a minimum
        // pads the whole-number zero too.
        Assert.Equal("-0", KatLangEngine.Run("MaxDecimalPlaces = 2\n\n-0").ToDisplayString());
        Assert.Equal("-0", KatLangEngine.Run("MaxDecimalPlaces = 2\n\n-0.0").ToDisplayString());
        Assert.Equal("0", KatLangEngine.Run("MaxDecimalPlaces = 2\n\n0.0").ToDisplayString());

        Assert.Equal("-0.00", KatLangEngine.Run("MinDecimalPlaces = 2\n\n-0").ToDisplayString());
        Assert.Equal("-0.00", KatLangEngine.Run("MinDecimalPlaces = 2\n\n-0.0").ToDisplayString());
        Assert.Equal("0.00", KatLangEngine.Run("MinDecimalPlaces = 2\n\n0.0").ToDisplayString());

        // Without a setting the stored quantum is shown, exactly as before.
        Assert.Equal("-0", KatLangEngine.Run("-0").ToDisplayString());
        Assert.Equal("-0.0", KatLangEngine.Run("-0.0").ToDisplayString());
        Assert.Equal("0.0", KatLangEngine.Run("0.0").ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlaces_PreservesPrecisionForCalculations()
    {
        var result = KatLangEngine.Run(
            """
            MaxDecimalPlaces = 2

            A = Math.Pi

            A * 1000
            """);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal("3141.59", success.ToDisplayString());
        Assert.NotEqual([3140m], success.HostAtoms());
    }

    [Fact]
    public void RunResult_ToDisplayString_MaxDecimalPlacesAbsent_UsesExistingDefaultRendering()
    {
        var result = KatLangEngine.Run("Math.Pi");

        Assert.Equal("3.141592653589793238462643383279503", result.ToDisplayString());
    }

    [Theory]
    [InlineData("MaxDecimalPlaces = -1\nMath.Pi", "non-negative integer")]
    [InlineData("MaxDecimalPlaces = 1.5\nMath.Pi", "integer")]
    [InlineData("MaxDecimalPlaces = 'x'\nMath.Pi", "single numeric value")]
    [InlineData("MaxDecimalPlaces = 2, 3\nMath.Pi", "single numeric value")]
    [InlineData("MaxDecimalPlaces = (2, 3)\nMath.Pi", "single numeric value")]
    [InlineData("MaxDecimalPlaces = 100\nMath.Pi", "between 0 and 99")]
    [InlineData("MaxDecimalPlaces = 1000000000\nMath.Pi", "between 0 and 99")]
    [InlineData("MinDecimalPlaces = -1\nMath.Pi", "non-negative integer")]
    [InlineData("MinDecimalPlaces = 1.5\nMath.Pi", "integer")]
    [InlineData("MinDecimalPlaces = 'x'\nMath.Pi", "single numeric value")]
    [InlineData("MinDecimalPlaces = 2, 3\nMath.Pi", "single numeric value")]
    [InlineData("MinDecimalPlaces = (2, 3)\nMath.Pi", "single numeric value")]
    [InlineData("MinDecimalPlaces = 100\nMath.Pi", "between 0 and 99")]
    [InlineData("MinDecimalPlaces = 1000000000\nMath.Pi", "between 0 and 99")]
    public void Run_DecimalPlaces_InvalidSourceValue_ReturnsEvalFailure(
        string source,
        string expectedMessage)
    {
        SourceProvenance.ParseValid(source);
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.IllegalInEval, error.Code);
        Assert.Contains(source[..source.IndexOf(' ', StringComparison.Ordinal)] + " must be ", error.Message, StringComparison.Ordinal);
        Assert.Contains(expectedMessage, error.Message, StringComparison.Ordinal);
        Assert.Equal(new SourceSpan(1, 1, 1, 17), error.Span);
    }

    [Fact]
    public void RunResult_ToDisplayString_MinDecimalPlaces_PadsEveryNumericLeaf_AndNeverRounds()
    {
        var result = KatLangEngine.Run(
            """
            MinDecimalPlaces = 2

            (10, (2.5, [1.234567, -3]), 'text', true)
            """);

        Assert.Equal("(10.00, (2.50, [1.234567, -3.00]), text, true)", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MinDecimalPlaces_RemainsAReadableProperty()
    {
        // An ordinary property: readable, usable in an expression, and — like every number of
        // the run — displayed under the setting it supplies.
        Assert.Equal("2.00", KatLangEngine.Run("MinDecimalPlaces = 2\n\nMinDecimalPlaces").ToDisplayString());
        Assert.Equal("3.00", KatLangEngine.Run("MinDecimalPlaces = 2\n\nA = MinDecimalPlaces + 1\n\nA").ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_MinDecimalPlaces_OnlyUsesTopLevelProperty()
    {
        var result = KatLangEngine.Run(
            """
            A = {
                MinDecimalPlaces = 2

                10
            }

            A
            """);

        Assert.Equal("10", result.ToDisplayString());
    }

    [Fact]
    public void RunResult_ToDisplayString_OnParseError_ShowsErrors()
    {
        var result = KatLangEngine.Run("2 +");
        var display = result.ToDisplayString();
        Assert.NotEmpty(display);
    }

    [Fact]
    public void RunResult_ToDisplayString_OnEvalError_ShowsErrors()
    {
        var result = KatLangEngine.Run("1 / 0");
        var display = result.ToDisplayString();
        Assert.Contains("zero", display, StringComparison.OrdinalIgnoreCase);
    }

    [Fact]
    public void RunResult_ToDisplayString_OnNoProgramOutput_ShowsFriendlyMessage()
    {
        var result = KatLangEngine.Run("T = 4");

        Assert.Equal(RunResult.NoProgramOutput.DefaultMessage, result.ToDisplayString());
    }

    // ── KatLangError ─────────────────────────────────────────────────────────

    [Fact]
    public void KatLangError_FromDiagnostic_MapsFields()
    {
        var diag = new Diagnostic("test error", DiagnosticSeverity.Error,
            new SourceSpan(1, 5, 1, 11));
        var error = KatLangError.FromDiagnostic(diag);
        Assert.Equal("test error", error.Message);
        Assert.Equal(1, Assert.NotNull(error.Span).Start.Line);
        Assert.Equal(5, Assert.NotNull(error.Span).Start.Column);
        Assert.Equal(1, Assert.NotNull(error.Span).End.Line);
        Assert.Equal(11, Assert.NotNull(error.Span).End.Column);
    }

    [Fact]
    public void KatLangError_FromEvalError_WithSpan_MapsFields()
    {
        var evalErr = new EvalError.DivByZero() { Span = new SourceSpan(3, 2, 3, 6) };
        var error = KatLangError.FromEvalError(evalErr);
        Assert.Contains("zero", error.Message, StringComparison.OrdinalIgnoreCase);
        Assert.Equal(3, Assert.NotNull(error.Span).Start.Line);
        Assert.Equal(2, Assert.NotNull(error.Span).Start.Column);
    }

    [Fact]
    public void KatLangError_FromEvalError_WithoutSpan_HasNullSpan()
    {
        var evalErr = new EvalError.UnknownName("x");
        var error = KatLangError.FromEvalError(evalErr);
        Assert.Contains("x", error.Message);
        Assert.Null(error.Span);
        Assert.Null(error.Span);
    }

    [Fact]
    public void KatLangError_ToString_WithSpan_IncludesLocation()
    {
        var diag = new Diagnostic("oops", DiagnosticSeverity.Error,
            new SourceSpan(2, 3, 2, 8));
        var error = KatLangError.FromDiagnostic(diag);
        var str = error.ToString();
        Assert.Contains("[2:3]", str);
        Assert.Contains("oops", str);
    }

    [Fact]
    public void KatLangError_ToString_WithoutSpan_JustMessage()
    {
        var evalErr = new EvalError.BadIndex();
        var error = KatLangError.FromEvalError(evalErr);
        var str = error.ToString();
        Assert.DoesNotContain("[", str);
    }

    // ── Conditional branch: free identifier detection (end-to-end) ──────────

    [Fact]
    public void Run_ConditionalBranch_FreeIdentifier_ReturnsParseFailure()
    {
        var source = """
            A(2) = x
            A(2)
            """;
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.ParseFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("Identifier 'x' is used in conditional branch 'A'", error.Message);
        Assert.Contains("A(y) = y", error.Message);
    }

    [Fact]
    public void Run_ConditionalBranch_AllBindersBound_Succeeds()
    {
        var source = """
            Expense(1, qty) = 1.20 * qty
            Expense(2, qty) = 0.80 * qty
            Expense(2, 3)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([2.40m], success.HostAtoms());
    }

    [Fact]
    public void Run_FlatMultiBinderClause_HigherOrderBinding_Succeeds()
    {
        var source = """
            IsEven = y mod 2 == 0
            Choose(x, predicate) = if(predicate(x), x, 0)
            Choose(4, IsEven)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([4m], success.HostAtoms());
    }

    [Fact]
    public void Run_FlatMultiBinderClause_FalsePredicate_UsesElseBranch()
    {
        var source = """
            IsEven = y mod 2 == 0
            Choose(x, predicate) = if(predicate(x), x, 0)
            Choose(3, IsEven)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([0m], success.HostAtoms());
    }

    [Fact]
    public void Run_ClauseDefinition_SingleBinder_ElaboratesToOrdinaryAlgorithm()
    {
        var source = """
            Id(x) = x
            Id(7)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([7m], success.HostAtoms());
    }

    [Fact]
    public void Run_ClauseGroup_LiteralThenPlainBinder_RemainsConditional()
    {
        var source = """
            F(0) = 0
            F(x) = 1
            F(2)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([1m], success.HostAtoms());
    }

    [Fact]
    public void Run_ClauseDefinition_SingleBinder_HigherOrderCallUsesOrdinaryBinding()
    {
        var source = """
            Apply(f) = f(4)
            Double(x) = x * 2
            Apply(Double)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([8m], success.HostAtoms());
    }

    [Fact]
    public void Run_MapRecursiveFactorial_Succeeds()
    {
        var source = """
            Factorial = if(n == 0, 1, Factorial(n - 1) * n)
            (0, 1, 2, 3, 4).map(Factorial)
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([1m, 1m, 2m, 6m, 24m], success.HostAtoms());
    }

    [Fact]
    public void Run_InlineOpenBlock_UsesPreludeBuiltinsWithoutOpenerShadowing()
    {
        var source = """
            open {
            public Use = {1, 2}.sum
            }
            sum = 99
            Use
            """;
        var result = KatLangEngine.Run(source);

        var success = Assert.IsType<RunResult.Success>(result);
        Assert.Equal([3m], success.HostAtoms());
    }

    [Fact]
    public void Run_ClauseDefinition_SingleBinder_RejectsExtraArguments()
    {
        var source = """
            Id(x) = x
            Id(1, 2)
            """;
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        Assert.Contains("Callable `Id(x)` expects 1 argument, but was called with 2 arguments.", failure.ToDisplayString(), StringComparison.Ordinal);
    }

    [Fact]
    public void Run_ClauseDefinition_TwoBinders_RejectsMissingArgument()
    {
        var source = """
            Add(a, b) = a + b
            Add(1)
            """;
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Equal("Callable `Add(a, b)` expects 2 arguments, but was called with 1 argument.", error.Message);
        Assert.Contains(error.Message, failure.ToDisplayString(), StringComparison.Ordinal);
    }

    [Fact]
    public void Run_FlatFixedCall_MultiOutputPropertyReferenceReportsOneArgument()
    {
        var source = """
            Pair = 10, 20
            Add(x, y) = x + y
            Add(Pair)
            """;
        var result = KatLangEngine.Run(source);

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("Callable `Add(x, y)` expects 2 arguments", error.Message, StringComparison.Ordinal);
        Assert.Contains("1 argument", error.Message, StringComparison.Ordinal);
        Assert.Contains(error.Message, failure.ToDisplayString(), StringComparison.Ordinal);
    }

    [Fact]
    public void Run_TopLevel_ImplicitParameter_UsesKatLangFacingMessage()
    {
        var result = KatLangEngine.Run("x + 1");

        var failure = Assert.IsType<RunResult.EvalFailure>(result);
        var error = Assert.Single(failure.Errors);
        Assert.Contains("Identifier 'x' does not resolve to a property or other visible name here", error.Message);
        Assert.Contains("KatLang interprets it as an implicit parameter", error.Message);
        Assert.Contains("Its value is provided by the caller", error.Message);
        Assert.DoesNotContain("not defined in the current scope", error.Message);
    }
}
