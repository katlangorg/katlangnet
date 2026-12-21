using System.Globalization;
using System.Reflection;
using System.Text;

namespace KatLang.CLI.Tests;

/// <summary>
/// Behavioral coverage for the v1 CLI contract, driven through the CLI boundary
/// (<see cref="CliApplication.RunAsync"/>): argument array in, exit code and the
/// two output streams out.
/// </summary>
public sealed class CliApplicationTests
{
    private const int Success = 0;
    private const int Failure = 1;

    // ── Help and version ────────────────────────────────────────────────────

    [Fact]
    public async Task Help_PrintsTheContractUsage_OnStdout()
    {
        var result = await Cli.InvokeAsync("--help");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Contains("Usage:", result.TrimmedOutput);
        Assert.Contains("katlang run <file|link> [--allow-loading]", result.TrimmedOutput);
        Assert.Contains("katlang eval <source> [--allow-loading]", result.TrimmedOutput);
        Assert.Contains("katlang check <file|link> [--allow-loading]", result.TrimmedOutput);
        Assert.Contains("--allow-loading", result.TrimmedOutput);
        Assert.Contains("Disabled by default.", result.TrimmedOutput);
        // The help says where modules may come from: any host, at a public address only.
        Assert.Contains("HTTPS from any public address: an address on this", result.TrimmedOutput);
        Assert.Contains("machine or on a private network is refused, and", result.TrimmedOutput);
        Assert.Contains("program contacts no host it names.", result.TrimmedOutput);
        Assert.DoesNotContain("its subdomains only", result.TrimmedOutput);
        // The transport bounds the help quotes must be the ones actually enforced.
        Assert.Contains($"{HttpSourceDownloader.DownloadTimeout.TotalSeconds:0} seconds", result.TrimmedOutput);
        Assert.Contains($"1 MiB ({HttpSourceDownloader.MaxResponseBodyBytes.ToString("N0", System.Globalization.CultureInfo.InvariantCulture)} content", result.TrimmedOutput);
        Assert.Contains("bytes), excluding HTTP headers and chunk framing.", result.TrimmedOutput);
        Assert.Contains("--version", result.TrimmedOutput);
        Assert.Contains("--help", result.TrimmedOutput);
        // The options terminator the parser implements is part of the documented contract.
        Assert.Contains("--                 End of options", result.TrimmedOutput);
        Assert.Contains("katlang eval -- \"--1\"", result.TrimmedOutput);
    }

    [Fact]
    public void CliGuide_ReportsTheShippedTransportBounds()
    {
        var guide = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs/cli.md"));
        Assert.Contains($"1 MiB ({HttpSourceDownloader.MaxResponseBodyBytes.ToString("N0", System.Globalization.CultureInfo.InvariantCulture)} content bytes)", guide);
        Assert.Contains($"{HttpSourceDownloader.DownloadTimeout.TotalSeconds:0}-second cancellation deadline", guide);
    }

    /// <summary>
    /// The random-seed option has ONE spelling. The pre-release <c>--seed</c> was removed without
    /// an alias, so a maintained document, generator guidance, or the release smoke naming it would
    /// teach an option the CLI rejects. The negative tests of this project name it on purpose and
    /// are not scanned.
    /// </summary>
    [Theory]
    [InlineData("README.md")]
    [InlineData("docs/cli.md")]
    [InlineData("docs/dotnet.md")]
    [InlineData("tutorial.md")]
    [InlineData("AGENTS.md")]
    [InlineData(".github/agents/katlang-generator.agent.md")]
    [InlineData("docs/prompts/katlang-generator.txt")]
    [InlineData(".github/workflows/release.yml")]
    [InlineData("docs/design/seeded-randomness-2026-09.md")]
    [InlineData("docs/design/language-rules/evaluator-and-hosting.md")]
    [InlineData("dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md")]
    public void MaintainedDocs_NeverNameTheRemovedSeedSpelling(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath));

        Assert.DoesNotContain("--seed", text, StringComparison.Ordinal);
    }

    [Fact]
    public async Task Version_ReportsTheLoadedKatLangRuntime_AsASingleLine()
    {
        var result = await Cli.InvokeAsync("--version");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);

        // ONE line: `katlang` is the command-line distribution of KatLang, not
        // a separately versioned product.
        Assert.DoesNotContain("\n", result.TrimmedOutput);

        // The expectation is DERIVED from the loaded KatLang assembly rather
        // than restated, so this fails if the reported number ever stops
        // tracking the runtime actually executing. ProductVersionOf retains a
        // SemVer pre-release suffix while removing only SDK-added build
        // metadata. Whether that runtime is the INTENDED one is a separate,
        // independent question, checked below against test-build metadata.
        Assert.Equal($"KatLang {ProductVersionOf(typeof(KatLangEngine))}", result.TrimmedOutput);
    }

    /// <summary>
    /// The release invariant behind the single reported number: one MSBuild
    /// property (KatLangVersion, owned by KatLangVersion.props) versions both
    /// the CLI and the KatLang library, so the CLI can identify itself by the
    /// runtime it carries. If either project stops reading that property, the
    /// two assemblies desynchronize and this fails.
    /// </summary>
    [Fact]
    public void CliProductVersion_EqualsTheLoadedKatLangRuntimeVersion()
    {
        Assert.Equal(ProductVersionOf(typeof(KatLangEngine)), ProductVersionOf(typeof(CliApplication)));
    }

    /// <summary>
    /// The currently shipped version: what the build INTENDED to ship against
    /// what the CLI actually reports.
    ///
    /// <para>The expectation is injected at compile time from KatLangVersion.props
    /// - the same property that versions the KatLang library the CLI carries -
    /// so a KatLang release moves one number and lands here with nothing to
    /// restate. It is NOT read from the loaded KatLang assembly, which is what
    /// keeps the comparison meaningful: whenever the runtime the process
    /// actually loaded was built or copied from anything other than the
    /// intended number, the CLI reports that other number and this fails.</para>
    /// </summary>
    [Fact]
    public async Task Version_ReportsTheCurrentlyShippedKatLangVersion()
    {
        var result = await Cli.InvokeAsync("--version");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal($"KatLang {IntendedKatLangVersion}", result.TrimmedOutput);
    }

    [Fact]
    public async Task Help_IsAStandaloneGlobalOption()
    {
        var result = await Cli.InvokeAsync("run", "--help");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("option '--help' cannot be combined", result.TrimmedError);
    }

    // ── eval ────────────────────────────────────────────────────────────────

    [Theory]
    [InlineData("Only")]
    [InlineData("(Only)")]
    [InlineData("Only()")]
    public async Task Eval_CollectingOnlyValueDemand_RendersTheExactEmptyList(string row)
    {
        var result = await Cli.InvokeAsync("eval", $"Only(*xs) = xs\n{row}");
        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal("[]", result.TrimmedOutput);
    }

    [Fact]
    public async Task Eval_EvaluatesItsArgumentAsSource_NotAsAFileName()
    {
        var result = await Cli.InvokeAsync("eval", "sum(range(1, 100))");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("5050", result.TrimmedOutput);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Eval_SourceStartingWithMinus_StaysSource()
    {
        // Only "--" introduces an option, so a leading '-' cannot be mistaken
        // for one.
        var result = await Cli.InvokeAsync("eval", "-1");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("-1", result.TrimmedOutput);
    }

    [Fact]
    public async Task Eval_DoubleDash_AllowsSourceStartingWithTwoDashes()
    {
        var result = await Cli.InvokeAsync("eval", "--", "--1");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("1", result.TrimmedOutput);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Eval_EmptySource_IsASuccessfulProgramWithoutOutput()
    {
        var result = await Cli.InvokeAsync("eval", "");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Eval_EmptySpreadBesideControl_EmitsOnlyTheControl()
    {
        var result = await Cli.InvokeAsync("eval", "[]*, 997");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("997", result.TrimmedOutput);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Eval_ReportsSyntaxDiagnostics_OnStderr()
    {
        var result = await Cli.InvokeAsync("eval", "1 +");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("Unexpected end of input", result.TrimmedError);
        // KatLang's source location is preserved, not rewritten away.
        Assert.Matches(@"^\[\d+:\d+\] ", result.TrimmedError);
    }

    [Theory]
    [InlineData("(1", "[1:3] Expected ')' but found end of input.")]
    [InlineData("public = 1", "[1:1] Unexpected 'public'.")]
    // A character the lexer cannot recognize is reported by the lexer alone, in its own words.
    [InlineData("1 + @", "[1:5] Unexpected character: '@'.")]
    [InlineData("A.@ 1", "[1:5] Unexpected item after a closed expression on the same line.")]
    [InlineData("A.\npublic Good = 41", "[1:2] Expected property name after '.'")]
    [InlineData("A *\r\nB*, 997", "[2:1] The `*` ending an earlier line is separated from its left operand, so it is multiplication")]
    // SYN-07A: the same-line separator rule is reported at the second item's
    // first token, with the generic three-repair wording, exactly like every
    // other parser diagnostic.
    [InlineData("1 2", "[1:3] Unexpected item after a closed expression on the same line. Add ',' to separate slots, add an operator to continue the expression, or start a declaration on a new line.")]
    [InlineData("F(a, b) = a + b\r\nF(1 2)", "[2:5] Unexpected item after a closed expression on the same line.")]
    [InlineData("x = 3 y = 4", "[1:7] Unexpected item after a closed expression on the same line.")]
    public async Task Eval_ReportsUserFacingParserWordingAndLocations(string source, string expected)
    {
        var result = await Cli.InvokeAsync("eval", source);
        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains(expected, result.TrimmedError);
    }

    // ── run ─────────────────────────────────────────────────────────────────

    [Fact]
    public async Task Run_EvaluatesTheFileContents()
    {
        using var file = new TempSourceFile("Square(X) = X * X\nSquare(7)\n");

        var result = await Cli.InvokeAsync("run", file.Path);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("49", result.TrimmedOutput);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Run_PrintsTheSameResultAsEval_ForTheSameSource()
    {
        const string source = "sum(range(1, 100))";
        using var file = new TempSourceFile(source);

        var runResult = await Cli.InvokeAsync("run", file.Path);
        var evalResult = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Success, runResult.ExitCode);
        Assert.Equal(evalResult.ExitCode, runResult.ExitCode);
        Assert.Equal(evalResult.TrimmedOutput, runResult.TrimmedOutput);
    }

    [Fact]
    public async Task Run_ReportsEvaluationFailures_OnStderr()
    {
        using var file = new TempSourceFile("1 / 0\n");

        var result = await Cli.InvokeAsync("run", file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("Division by zero", result.TrimmedError);
    }

    [Theory]
    // X-23: a genuinely zero-parameter callable given a non-empty state is reported by the binding
    // fact, never as a step that "has no parameters". (A value step has no callable identity at all:
    // Eval_ValueStep_IsNotCallable. Clause families and builtins are ordinary callables since Q-23:
    // see Eval_FamilyAndBuiltinSteps_AreOrdinaryCallables.)
    [InlineData("Z = 5\nrepeat(Z(1), 2)", "[2:1] while evaluating call to repeat: `repeat` cannot bind the current loop state to its step: the current loop state has 1 state value, but the loop found no step parameter to bind it to.")]
    public async Task Eval_LoopStepWithNoBindableParameter_ReportsTheBindingFact(string source, string expected)
    {
        var result = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.StartsWith(expected, result.TrimmedError);
        Assert.DoesNotContain("has no parameters", result.TrimmedError);
    }

    [Theory]
    // Q-06: a value in an invoking position has no callable identity — NotAnAlgorithm, named by the
    // slot's role and positioned at its current callee read (META-DIAG-2), never the loop-state binding fact.
    [InlineData("Run(f) = while(f(1))\nRun(5)", "[1:16] while evaluating call to Run: while evaluating call to while: The while step is not callable: the argument supplied for it is a value, not an algorithm. Pass an algorithm: a named algorithm, a builtin, or a block { ... }.")]
    [InlineData("Run(f) = repeat(f(1), 2)\nRun([1])", "[1:17] while evaluating call to Run: while evaluating call to repeat: The repeat step is not callable: the argument supplied for it is a value, not an algorithm. Pass an algorithm: a named algorithm, a builtin, or a block { ... }.")]
    // META-S3-3: a value written as the loop's `meta step` argument is refused by META capture,
    // naming the parameter being bound (META-DIAG-1).
    [InlineData("while(5)", "[1:7] while evaluating call to while: while binding meta parameter 'step': A meta parameter needs a supplied call computation: a written invocation with an argument list, such as `Step(0)`, `Box.Step(0)` or `x.F(1)`. The argument supplied for it is not one (a value, a property read, a bare callable or member path such as `Box.Step`, an existing call reference, and a computed callee are not captured).")]
    public async Task Eval_ValueStep_IsNotCallable(string source, string expected)
    {
        var result = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(expected, result.TrimmedError);
        Assert.DoesNotContain("found no step parameter", result.TrimmedError);
    }

    [Fact]
    // META-DIAG-1: a user META parameter's refusal names the parameter, positioned at the argument.
    public async Task Eval_MetaRefusal_NamesTheBoundParameter()
    {
        var result = await Cli.InvokeAsync("eval", "Capture(meta operation) = operation\nCapture(5)");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            "[2:9] while evaluating call to Capture: while binding meta parameter 'operation': A meta parameter needs a supplied call computation: a written invocation with an argument list, such as `Step(0)`, `Box.Step(0)` or `x.F(1)`. The argument supplied for it is not one (a value, a property read, a bare callable or member path such as `Box.Step`, an existing call reference, and a computed callee are not captured).",
            result.TrimmedError);
    }

    [Fact]
    // The tutorial's shortened-name example: the closed list `(m, d, t)` has nothing named `distance` or `time`
    // to pass to `Speed` by name, so the read fails with zero arguments. The report stays at the written `Speed`
    // under the call's context, first explains why (naming only the unavailable inputs) and offers the explicit
    // call; the weak `distance` -> `distinct` near-miss is not offered. The repair the message offers runs.
    public async Task Eval_ClosedListFormulaRead_ExplainsTheZeroArguments_AndTheExplicitCallRuns()
    {
        var failure = await Cli.InvokeAsync("eval", "Speed = distance / time\nKineticEnergy(m, d, t) = m * Speed ^ 2 / 2\n\nKineticEnergy(2, 10, 5)");

        Assert.Equal(Failure, failure.ExitCode);
        Assert.Equal("", failure.Output);
        Assert.Equal(
            "[2:30] while evaluating call to KineticEnergy: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
            + "Reading 'Speed' here supplies no arguments. There are no parameters named 'distance' and 'time' in scope to pass to it. "
            + "Call 'Speed' explicitly with the values you want to pass.\n"
            + "An implicit parameter 'distance' was inferred at [1:9].\n"
            + "An implicit parameter 'time' was inferred at [1:20].",
            failure.TrimmedError);

        var repaired = await Cli.InvokeAsync("eval", "Speed = distance / time\nKineticEnergy(m, d, t) = m * Speed(d, t) ^ 2 / 2\n\nKineticEnergy(2, 10, 5)");

        Assert.Equal(Success, repaired.ExitCode);
        Assert.Equal("", repaired.Error);
        Assert.Equal("4", repaired.TrimmedOutput);
    }

    [Theory]
    // The Q-27 + Q-06 error taxonomy as a user sees it: each message names the violated contract.
    [InlineData("map([1, 2], 5)", "[1:13] while evaluating call to map: The map transform is not callable: the argument supplied for it is a value, not an algorithm. Pass an algorithm: a named algorithm, a builtin, or a block { ... }.")]
    [InlineData("-()", "[1:1] Type mismatch: operator `-` expects a numeric scalar operand, but the operand was a sequence value with 0 sequence elements: ()")]
    [InlineData("first(())", "[1:1] while evaluating call to first: first selects from an empty collection, which has no position to select: Bad index")]
    [InlineData("min(())", "[1:1] while evaluating call to min: Illegal in eval: min requires a non-empty collection")]
    public async Task Eval_ErrorTaxonomy_NamesTheViolatedContract(string source, string expected)
    {
        var result = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(expected, result.TrimmedError);
        Assert.DoesNotContain("Bad arity", result.TrimmedError);
        Assert.DoesNotContain("Expected 0 parameters", result.TrimmedError);
    }

    [Theory]
    // Q-23: a loop step is an ordinary callable invoked over the current state supply — a clause
    // family through its ordinary dispatch, a builtin through its argument roles (its one result is
    // one state slot); a zero-iteration loop never projects its step.
    [InlineData("F(0) = 5\nF(n) = n * 10\nrepeat(F(1), 2)", "100")]
    [InlineData("Countdown(0) = 0, false\nCountdown(n) = n - 1, true\nCountdown(3).while", "0")]
    [InlineData("repeat(count([1, 2]), 1)", "2")]
    [InlineData("repeat(take([1, 2, 3], 2), 1)", "[1, 2]")]
    [InlineData("Run(f) = repeat(f(5), 0)\nRun(1 / 0)", "5")]
    public async Task Eval_FamilyAndBuiltinSteps_AreOrdinaryCallables(string source, string expected)
    {
        var result = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(expected, result.TrimmedOutput);
    }

    [Fact]
    public async Task Eval_BuiltinStepEmptyResult_IsOneSlot_SoItIsTheWhileFlag()
    {
        // `first([()])` returns `()`: ONE state slot, so as a `while` step it is the flag — a kind
        // error, never the "Bad arity" a zero-slot reading would give.
        var result = await Cli.InvokeAsync("eval", "while(first([()]))");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("while continuation flag (the step's last output) must be a Boolean value (true or false), but was a sequence value with 0 sequence elements: ()",
            result.TrimmedError);
    }

    [Fact]
    public async Task Eval_FamilyStepWithNoMatchingClause_ReportsTheOrdinaryFailure()
    {
        var result = await Cli.InvokeAsync("eval", "F(0) = 1\nF(1) = 2\nrepeat(F(5), 1)");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("No matching branch for 'F'", result.TrimmedError);
        Assert.DoesNotContain("found no step parameter", result.TrimmedError);
    }

    private const string InvalidOpenTargetSource = "open {\n  N(y) = y\n  public P(x) = N\n  public X = 1\n}\nX\n";

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task InvalidOpenTargetMember_FailsTheCommandBeforeAnythingRuns(string command)
    {
        // X-48: an open target is validated like a property body; `X` is never printed.
        using var file = new TempSourceFile(InvalidOpenTargetSource);

        var result = await Cli.InvokeAsync(command, file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.StartsWith(
            "[3:17] 'N' is forwarded by name here, but its parameter 'y' is not a parameter of the enclosing explicit parameter list.",
            result.TrimmedError);
    }

    [Fact]
    public async Task Run_ProgramWithoutOutput_SucceedsSilently()
    {
        using var file = new TempSourceFile("Value = 42\n");

        var result = await Cli.InvokeAsync("run", file.Path);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("", result.Error);
    }

    // ── Display limit ───────────────────────────────────────────────────────

    /// <summary>
    /// Evaluates successfully under every default limit — each list has two
    /// item slots and strings contribute no host atoms — while the rendered
    /// text doubles per level and passes KatLang's display ceiling.
    /// </summary>
    internal const string DisplayOverflowSource =
        "'first output row'\nToText(x) = x.string\nValues = range(1, 1000).map(ToText)\n"
        + "L0 = [Values, Values]\nL1 = [L0, L0]\nL2 = [L1, L1]\nL3 = [L2, L2]\n"
        + "L4 = [L3, L3]\nL5 = [L4, L4]\nL6 = [L5, L5]\nL7 = [L6, L6]\nL7\n";

    /// <summary>
    /// The notice KatLang renders for its default display ceiling, taken from
    /// the package rather than restated, so the CLI contract is pinned to the
    /// package's wording without the tests coupling to it.
    /// </summary>
    private static string DisplayLimitNotice =>
        KatLangError.FromEvalError(
            new EvalError.DisplayLengthLimitExceeded(EvaluationLimits.MaxSupportedDisplayLength)).Message;

    [Fact]
    public async Task DisplayOverflowSource_ReachesRenderingAfterSuccessfulEvaluation()
    {
        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(DisplayOverflowSource));
        Assert.Empty(success.HostAtoms()); // Strings only: the value holds no number to project.
        Assert.Equal(2, success.OutputRows.Count);
        Assert.Equal("first output row", Assert.IsType<Result.Str>(success.OutputRows[0]).Value);

        var rendering = success.RenderDisplay();
        Assert.True(rendering.LimitExceeded);
        Assert.Equal(KatLangErrorCode.DisplayLengthLimitExceeded, rendering.LimitError!.Code);
        Assert.Equal(DisplayLimitNotice, rendering.Text);
    }

    [Fact]
    public async Task Run_OutputExceedingTheDisplayLimit_IsACommandFailure()
    {
        using var file = new TempSourceFile(DisplayOverflowSource);

        var result = await Cli.InvokeAsync("run", file.Path);

        // The notice is a diagnostic, not program output: stderr carries it,
        // stdout stays empty, and the exit code says the command failed.
        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(DisplayLimitNotice + Environment.NewLine, result.Error);
    }

    [Fact]
    public async Task Eval_OutputExceedingTheDisplayLimit_IsACommandFailure()
    {
        var result = await Cli.InvokeAsync("eval", DisplayOverflowSource);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(DisplayLimitNotice + Environment.NewLine, result.Error);
    }

    [Theory]
    [InlineData("run")]
    [InlineData("eval")]
    public async Task OutputEqualToTheDisplayLimitNotice_IsOrdinaryOutput(string command)
    {
        // The discriminator: a program whose genuine output IS the notice text
        // renders byte-identically to an overflow. The CLI must tell the two
        // apart structurally, never by looking at the text.
        using var file = new TempSourceFile($"'{DisplayLimitNotice}'\n");

        var result = await Cli.InvokeAsync(command, command == "run" ? file.Path : $"'{DisplayLimitNotice}'\n");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal(DisplayLimitNotice + Environment.NewLine, result.Output);
        Assert.Equal("", result.Error);
    }

    [Fact]
    public async Task Check_DoesNotEvaluate_SoADisplayOverflowIsNotItsConcern()
    {
        using var file = new TempSourceFile(DisplayOverflowSource);

        var result = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("", result.Error);
    }

    // ── check ───────────────────────────────────────────────────────────────

    [Fact]
    public async Task Check_ValidFile_SucceedsSilently()
    {
        using var file = new TempSourceFile("Square(X) = X * X\nSquare(7)\n");

        var result = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("", result.Error);
    }

    [Theory]
    // Both sources parse and elaborate cleanly but CANNOT be evaluated. If
    // `check` ever executed the program it would surface the very diagnostic the
    // companion `run` assertion below expects, and these cases would fail.
    [InlineData("1 / 0\n", "Division by zero")]
    [InlineData("Undefined\n", "implicit parameter")]
    // The engine's post-output reads of the root's MinDecimalPlaces and MaxDecimalPlaces
    // source settings (Q-10 D-F) are evaluation too: `check` never runs them, so an invalid,
    // failing or inconsistent source setting is reported by `run`/`eval` only.
    [InlineData("MaxDecimalPlaces = 1 / 0\n1 / 7\n", "Division by zero")]
    [InlineData("MaxDecimalPlaces = 100\n1 / 7\n", "MaxDecimalPlaces must be between 0 and 99.")]
    [InlineData("MinDecimalPlaces = 1 / 0\n1 / 7\n", "Division by zero")]
    [InlineData("MinDecimalPlaces = 100\n1 / 7\n", "MinDecimalPlaces must be between 0 and 99.")]
    [InlineData("MinDecimalPlaces = 3\nMaxDecimalPlaces = 1\n1 / 7\n", "MinDecimalPlaces must not exceed MaxDecimalPlaces")]
    public async Task Check_ValidatesWithoutEvaluating(string source, string evaluationOnlyDiagnostic)
    {
        using var file = new TempSourceFile(source);

        var checkResult = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Success, checkResult.ExitCode);
        Assert.Equal("", checkResult.Output);
        Assert.Equal("", checkResult.Error);

        // The discriminator: evaluating the same file DOES fail.
        var runResult = await Cli.InvokeAsync("run", file.Path);

        Assert.Equal(Failure, runResult.ExitCode);
        Assert.Contains(evaluationOnlyDiagnostic, runResult.TrimmedError);
    }

    [Fact]
    public async Task Check_InvalidSource_ReportsDiagnosticsAndFails()
    {
        using var file = new TempSourceFile("A = \n");

        var result = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("Unexpected end of input", result.TrimmedError);
        Assert.Matches(@"^\[\d+:\d+\] ", result.TrimmedError);
    }

    // Q-49: a clause written after a catch-all of its conditional algorithm is a WARNING. `check` writes
    // it in the ordinary `[line:column] message` form and still succeeds; `run` and `eval` run the
    // program as written — the catch-all is selected first — and report nothing.
    private const string ClauseAfterACatchAllSource = "Describe(x) = 'any'\nDescribe(0) = 'zero'\nDescribe(0)\n";

    [Fact]
    public async Task Check_ClauseAfterACatchAll_WritesTheWarningAndSucceeds()
    {
        using var file = new TempSourceFile(ClauseAfterACatchAllSource);

        var result = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            "[2:1] This clause is unreachable because the earlier 'Describe(x)' clause on line 1 matches every argument.",
            result.TrimmedError);
    }

    [Fact]
    public async Task RunAndEval_ClauseAfterACatchAll_RunTheProgramAndReportNothing()
    {
        using var file = new TempSourceFile(ClauseAfterACatchAllSource);

        var run = await Cli.InvokeAsync("run", file.Path);
        Assert.Equal(Success, run.ExitCode);
        Assert.Equal("any", run.TrimmedOutput);
        Assert.Equal("", run.Error);

        var eval = await Cli.InvokeAsync("eval", ClauseAfterACatchAllSource);
        Assert.Equal(Success, eval.ExitCode);
        Assert.Equal("any", eval.TrimmedOutput);
        Assert.Equal("", eval.Error);
    }

    [Fact]
    public async Task Check_WarningBesideAnError_WritesBothAndFails()
    {
        using var file = new TempSourceFile("F(x) = 1\nF(0) = 2\nA = 1\nA = 2\nF(0)\n");

        var result = await Cli.InvokeAsync("check", file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            "[2:1] This clause is unreachable because the earlier 'F(x)' clause on line 1 matches every argument.\n"
                + "[4:1] Property 'A' is already defined.",
            result.TrimmedError);
    }

    [Theory]
    [InlineData("check")]
    [InlineData("run")]
    public async Task StrayRootCloser_FailsTheCommand_AndNeverEvaluatesTheRecoveredRemainder(string command)
    {
        // The parser keeps `After = 2` / `After` after the stray ')' for
        // diagnostics and editor analysis, but the document is invalid: the
        // recovered remainder would print `2`, and neither command may.
        using var file = new TempSourceFile("Before = 1\n)\nAfter = 2\nAfter\n");

        var result = await Cli.InvokeAsync(command, file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            "[2:1] Unexpected ')' at the top level. There is no open '(' for it to close.",
            result.TrimmedError);
    }

    [Theory]
    [InlineData("check")]
    [InlineData("run")]
    public async Task DiagnosticFlood_PrintsOneBoundedList(string command)
    {
        // Five thousand stray closers are five thousand diagnostics; the one list keeps the
        // first MaxSupportedDiagnosticCount and ends with the limit marker, so neither command
        // prints more than that however much of the file is malformed.
        using var file = new TempSourceFile(new string(')', 5000));

        var result = await Cli.InvokeAsync(command, file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        var lines = result.TrimmedError.Split('\n');
        Assert.Equal(SourceProcessingLimits.MaxSupportedDiagnosticCount + 1, lines.Length);
        Assert.Equal("[1:1] Unexpected ')' at the top level. There is no open '(' for it to close.", lines[0]);
        Assert.Equal(
            $"Diagnostic limit of {SourceProcessingLimits.MaxSupportedDiagnosticCount} diagnostics reached: later diagnostics were omitted.",
            lines[^1]);
    }

    // ── File handling ───────────────────────────────────────────────────────

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task MissingFile_IsReportedCleanly(string command)
    {
        var result = await Cli.InvokeAsync(command, TempSourceFile.MissingPath());

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("file not found", result.TrimmedError);
    }

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task EmptyFilePath_IsReportedInCliWords(string command)
    {
        // The file API rejects an empty path with a message addressed to .NET callers
        // ("... (Parameter 'path')"); the CLI reports it in its own words instead.
        var result = await Cli.InvokeAsync(command, "");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("katlang: cannot read file '': the path is empty.", result.TrimmedError);
    }

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task WhitespaceFilePath_NeverLeaksAFrameworkParameterName(string command)
    {
        // Windows treats a whitespace-only path as empty; elsewhere it is an ordinary missing
        // file. Either way the report is the CLI's own.
        var result = await Cli.InvokeAsync(command, "   ");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.StartsWith("katlang: ", result.TrimmedError);
        Assert.DoesNotContain("(Parameter", result.TrimmedError);
    }

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task UnreadableFile_IsReportedCleanly(string command)
    {
        // A directory exists as a path but cannot be read as a file. The path is
        // used without a trailing separator so it resolves to the directory
        // itself rather than to a nameless file inside it.
        var directory = Path.TrimEndingDirectorySeparator(Path.GetTempPath());

        var result = await Cli.InvokeAsync(command, directory);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains("cannot read file", result.TrimmedError);
    }

    // ── Malformed invocations ───────────────────────────────────────────────

    [Theory]
    [InlineData(new string[0], "no command specified")]
    [InlineData(new[] { "run" }, "'run' requires a <file|link> argument")]
    [InlineData(new[] { "eval" }, "'eval' requires a <source> argument")]
    [InlineData(new[] { "check" }, "'check' requires a <file|link> argument")]
    [InlineData(new[] { "unknown" }, "unknown command 'unknown'")]
    [InlineData(new[] { "run", "a.kat", "unexpected" }, "unexpected argument 'unexpected'")]
    [InlineData(new[] { "run", "a.kat", "--nope" }, "unknown option '--nope'")]
    [InlineData(new[] { "--nope" }, "unknown option '--nope'")]
    [InlineData(new[] { "eval", "1", "--allow-loading", "--allow-loading" }, "specified more than once")]
    [InlineData(new[] { "--help", "--version" }, "cannot be combined")]
    [InlineData(new[] { "--version", "eval", "1" }, "option '--version' cannot be combined")]
    [InlineData(new[] { "--help", "--nope" }, "unknown option '--nope'")]
    public async Task MalformedInvocation_ReportsUsageErrorWithoutCrashing(string[] args, string expected)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains(expected, result.TrimmedError);
        Assert.Contains("Run 'katlang --help' for usage.", result.TrimmedError);
    }

    // ── Loading ─────────────────────────────────────────────────────────────

    private const string ModuleUrl = "https://katlang.org/demo/cli-test-lib.kat";
    private const string LoadingSource = $"open '{ModuleUrl}'\nVal\n";

    private static Dictionary<string, string> Modules() => new()
    {
        [ModuleUrl] = "public Val = 41",
    };

    [Theory]
    [InlineData("run")]
    [InlineData("check")]
    public async Task Loading_IsDisabledByDefault(string command)
    {
        var downloader = new RecordingDownloader(Modules());
        using var file = new TempSourceFile(LoadingSource);

        var result = await Cli.InvokeWithDownloaderAsync(downloader.DownloadAsync, command, file.Path);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        // Nothing was fetched: KatLang was never given a downloader.
        Assert.Empty(downloader.RequestedUrls);
        Assert.Contains("module elaboration is unavailable", result.TrimmedError);
    }

    [Fact]
    public async Task Eval_Loading_IsDisabledByDefault()
    {
        var downloader = new RecordingDownloader(Modules());

        var result = await Cli.InvokeWithDownloaderAsync(downloader.DownloadAsync, "eval", LoadingSource);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Empty(downloader.RequestedUrls);
        Assert.Contains("module elaboration is unavailable", result.TrimmedError);
    }

    [Theory]
    [InlineData("run")]
    [InlineData("eval")]
    [InlineData("check")]
    public async Task AllowLoading_RequiresACleanRootSyntaxPass(string command)
    {
        const string url = "https://modules.example/good.kat";
        const string source = "M = load('" + url + "')\nX = [1)\nM.Value";
        var modules = new Dictionary<string, string> { [url] = "public Value = 10\nValue" };

        async Task<CliResult> Invoke(string text, RecordingDownloader downloader)
        {
            using var file = new TempSourceFile(text);
            return await Cli.InvokeWithDownloaderAsync(
                downloader.DownloadAsync, command, command == "eval" ? text : file.Path, "--allow-loading");
        }

        var broken = new RecordingDownloader(modules);
        var failure = await Invoke(source, broken);
        Assert.Equal(Failure, failure.ExitCode);
        Assert.Empty(failure.Output);
        Assert.Equal("[2:7] Expected ']' but found ')'.", failure.TrimmedError);
        Assert.Empty(broken.RequestedUrls);

        var fixedRoot = new RecordingDownloader(modules);
        var success = await Invoke(source.Replace("[1)", "[1]", StringComparison.Ordinal), fixedRoot);
        Assert.Equal(Success, success.ExitCode);
        Assert.Empty(success.Error);
        Assert.Equal(command == "check" ? "" : "10", success.TrimmedOutput);
        Assert.Equal([url], fixedRoot.RequestedUrls);
    }

    [Fact]
    public async Task AllowLoading_EnablesKatLangModuleLoading_ForRun()
    {
        var downloader = new RecordingDownloader(Modules());
        using var file = new TempSourceFile(LoadingSource);

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "run", file.Path, "--allow-loading");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("41", result.TrimmedOutput);
        Assert.Equal(ModuleUrl, Assert.Single(downloader.RequestedUrls));
    }

    [Fact]
    public async Task AllowLoading_EnablesKatLangModuleLoading_ForEval()
    {
        var downloader = new RecordingDownloader(Modules());

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", LoadingSource, "--allow-loading");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("41", result.TrimmedOutput);
        Assert.Equal(ModuleUrl, Assert.Single(downloader.RequestedUrls));
    }

    [Fact]
    public async Task AllowLoading_MayAppearBeforeTheCommand()
    {
        var downloader = new RecordingDownloader(Modules());

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "--allow-loading", "eval", LoadingSource);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("41", result.TrimmedOutput);
        Assert.Equal(ModuleUrl, Assert.Single(downloader.RequestedUrls));
    }

    [Fact]
    public async Task AllowLoading_ResolvesModulesForCheck_WithoutEvaluating()
    {
        var downloader = new RecordingDownloader(Modules());
        using var file = new TempSourceFile(LoadingSource);

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "check", file.Path, "--allow-loading");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal("", result.Error);
        // Validation still had to resolve the loaded algorithm.
        Assert.Equal(ModuleUrl, Assert.Single(downloader.RequestedUrls));
    }

    [Fact]
    public async Task AllowLoading_ReportsLoadingFailures()
    {
        // Serves nothing: every fetch faults.
        var downloader = new RecordingDownloader();

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", LoadingSource, "--allow-loading");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal(ModuleUrl, Assert.Single(downloader.RequestedUrls));
        Assert.Contains("failed to fetch", result.TrimmedError);
    }

    [Fact]
    public async Task AllowLoading_InvalidOpenedModule_IsRejectedAtTheImportSite()
    {
        // X-48: a directly opened module is validated like a property-held one; the module is
        // acquired once, rejected at its import site, and its program never prints `Val`.
        const string url = "https://katlang.org/demo/cli-x48-invalid.kat";
        var downloader = new RecordingDownloader(new Dictionary<string, string>
        {
            [url] = "N(y) = y\npublic P(x) = N\npublic Val = 41",
        });

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", $"open '{url}'\nVal\n", "--allow-loading");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(url, Assert.Single(downloader.RequestedUrls));
        Assert.StartsWith($"[1:6] [while loading {url}] 'N' is forwarded by name here", result.TrimmedError);
    }

    [Fact]
    public async Task AllowLoading_ParseFailureShowsBothTheDirectiveAndTheModuleError()
    {
        var downloader = new RecordingDownloader(new Dictionary<string, string> { [ModuleUrl] = "Value = 1\n@" });
        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", $"M = load('{ModuleUrl}')\n1", "--allow-loading");

        Assert.Equal(Failure, result.ExitCode);
        Assert.StartsWith($"[1:5] load: cannot load '{ModuleUrl}'", result.TrimmedError);
        Assert.EndsWith("First error at line 2, column 1: Unexpected character: '@'.", result.TrimmedError);
    }

    [Fact]
    public async Task AllowLoading_AdmitsAModuleOnAnyHost()
    {
        // With the flag the CLI sets no allow-list (RunOptions.AllowAnyHost): KatLang hands
        // every valid HTTPS target to the CLI's downloader, whose address rule decides the rest.
        const string url = "https://example.com/x.kat";
        var downloader = new RecordingDownloader(new Dictionary<string, string> { [url] = "public Val = 7" });

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", $"open '{url}'\nVal", "--allow-loading");

        Assert.Equal((Success, "7", ""), (result.ExitCode, result.TrimmedOutput, result.Error));
        Assert.Equal(url, Assert.Single(downloader.RequestedUrls));
    }

    [Fact]
    public async Task AllowLoading_DoesNotChangeTheMeaningOfLoadFreeSource()
    {
        // PV-02: --allow-loading hands KatLang a downloader, a capability only. The written
        // inner block owns X, so A.X falls back to the lexical X(a) with or without it.
        const string source = "X(a) = 100\nA = {\n    {\n        public X = 1\n        5\n    }\n}\nA.X\nA";
        var downloader = new RecordingDownloader(Modules());

        var withoutLoading = await Cli.InvokeWithDownloaderAsync(downloader.DownloadAsync, "eval", source);
        var withLoading = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", source, "--allow-loading");

        Assert.Equal(Success, withoutLoading.ExitCode);
        Assert.Equal(Success, withLoading.ExitCode);
        Assert.Equal("100\n5", withoutLoading.TrimmedOutput);
        Assert.Equal(withoutLoading.TrimmedOutput, withLoading.TrimmedOutput);
        Assert.Empty(downloader.RequestedUrls);
    }

    [Theory]
    [InlineData("http://katlang.org/x.kat", "only HTTPS URLs are allowed")]
    [InlineData("http://example.net/x.kat", "only HTTPS URLs are allowed")]
    [InlineData("https://katlang.org:8443@example.net/x.kat", "must not contain user information")]
    [InlineData("https://alice:s3cret@katlang.org/x.kat", "must not contain user information")]
    [InlineData("https://example.net\uFF0F.katlang.org/x.kat", "its host is not a valid DNS name or IP address")]
    [InlineData("https://exa mple.net/x.kat", "invalid URL")]
    public async Task AllowLoading_RefusesForbiddenSchemesAndHosts_BeforeAnyRequest(string url, string expected)
    {
        // Admitting every host lifts only KatLang's host list: its scheme, user-information
        // and host-name checks still run before the CLI transport is ever consulted. (Which
        // ADDRESS a host may be at is the transport's rule: DownloadGuardrailTests.)
        var downloader = new RecordingDownloader();

        var result = await Cli.InvokeWithDownloaderAsync(
            downloader.DownloadAsync, "eval", $"open '{url}'\n1", "--allow-loading");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Empty(downloader.RequestedUrls);
        Assert.Contains(expected, result.TrimmedError);
    }

    [Fact]
    public async Task HttpDownloader_RefusesRedirectsBeforeFetchingTheirDestination()
    {
        await using var destination = new LoopbackHttpServer(
            () => LoopbackHttpServer.Ok("public Value = 42"));
        await using var origin = new LoopbackHttpServer(
            () => LoopbackHttpServer.Redirect(destination.Url("localhost")));

        // The shipped instance refuses a loopback server outright, so the redirect rule is
        // shown on an instance whose seam lets loopback stand in for a public host.
        using var transport = new HttpSourceDownloader(
            HttpSourceDownloader.MaxResponseBodyBytes,
            HttpSourceDownloader.DownloadTimeout,
            handler: null,
            DownloadSeam.LoopbackStandsInForPublic);

        var exception = await Assert.ThrowsAsync<DownloadException>(async () =>
            await transport.DownloadAsync(origin.Url("127.0.0.1"), CancellationToken.None));

        Assert.Equal(DownloadFailure.Redirect, exception.Failure);
        Assert.Contains("redirects are not allowed", exception.Message, StringComparison.OrdinalIgnoreCase);
        Assert.Equal(1, origin.RequestCount);
        Assert.Equal(0, destination.RequestCount);
    }

    // ── Seeding ─────────────────────────────────────────────────────────────

    /// <summary>Every random operation in both spellings, plus the cache law, so a
    /// seed that failed to reach any part of evaluation would show.</summary>
    private const string RandomSource =
        "P = Math.RandomInt(0, 1e30)\nMath.Random(0, 1), random(2, 6), P, P, P(), randomInt(-5, 5)";

    /// <summary>
    /// The CLI adds no randomness semantics of its own: <c>--random-seed</c> is exactly
    /// <see cref="RunOptions.RandomSeed"/>, so the package's own seeded display is the
    /// expectation, never a captured literal.
    /// </summary>
    private static string SeededEngineDisplay(string source, long seed)
        => Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, new RunOptions { RandomSeed = seed }))
            .ToDisplayString()
            .ReplaceLineEndings("\n");

    [Theory]
    [InlineData("0", 0L)]
    [InlineData("-0", 0L)]
    [InlineData("+0", 0L)]
    [InlineData("1", 1L)]
    [InlineData("-1", -1L)]
    [InlineData("+1", 1L)]
    [InlineData("42", 42L)]
    [InlineData("-42", -42L)]
    [InlineData("+42", 42L)]
    [InlineData("00042", 42L)]
    [InlineData("-5", -5L)]
    [InlineData("+5", 5L)]
    [InlineData("-9223372036854775808", long.MinValue)]
    [InlineData("9223372036854775807", long.MaxValue)]
    public async Task Eval_RandomSeed_AcceptsEverySignedLongSpelling_AndIsReproducible(string token, long seed)
    {
        var first = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", token);
        var second = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", token);

        Assert.Equal(Success, first.ExitCode);
        Assert.Equal("", first.Error);
        Assert.Equal(first.TrimmedOutput, second.TrimmedOutput);
        Assert.Equal(SeededEngineDisplay(RandomSource, seed), first.TrimmedOutput);
    }

    [Fact]
    public async Task RandomSeed_PlusAndMinusFive_AreDifferentStreams_AndUnseededRunsDiffer()
    {
        var plus = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", "+5");
        var minus = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", "-5");
        Assert.Equal(Success, plus.ExitCode);
        Assert.Equal(Success, minus.ExitCode);
        Assert.NotEqual(plus.TrimmedOutput, minus.TrimmedOutput);

        // Unseeded: four invocations over a 1e30-wide draw agree only by an accident
        // of probability ~1e-29.
        var unseeded = new HashSet<string>(StringComparer.Ordinal);
        for (var i = 0; i < 4; i++)
        {
            var result = await Cli.InvokeAsync("eval", "Math.RandomInt(0, 1e30)");
            Assert.Equal(Success, result.ExitCode);
            unseeded.Add(result.TrimmedOutput);
        }

        Assert.True(unseeded.Count > 1, "unseeded eval produced one constant value");
    }

    [Fact]
    public async Task Run_RandomSeed_ReproducesTheSameOutput_AndAgreesWithEval()
    {
        using var file = new TempSourceFile(RandomSource);

        var first = await Cli.InvokeAsync("run", file.Path, "--random-seed", "42");
        var second = await Cli.InvokeAsync("run", file.Path, "--random-seed", "42");
        var eval = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", "42");

        Assert.Equal(Success, first.ExitCode);
        Assert.Equal("", first.Error);
        Assert.Equal(first.TrimmedOutput, second.TrimmedOutput);
        Assert.Equal(first.TrimmedOutput, eval.TrimmedOutput);
        Assert.Equal(SeededEngineDisplay(RandomSource, 42), first.TrimmedOutput);
    }

    [Fact]
    public async Task RandomSeed_MayAppearAnywhereAmongTheArguments()
    {
        using var file = new TempSourceFile(RandomSource);
        var expected = SeededEngineDisplay(RandomSource, 7);

        foreach (var args in new[]
                 {
                     new[] { "--random-seed", "7", "run", file.Path },
                     new[] { "run", "--random-seed", "7", file.Path },
                     new[] { "run", file.Path, "--random-seed", "7" },
                     new[] { "--random-seed", "7", "run", "--", file.Path },
                     new[] { "--random-seed", "7", "eval", RandomSource },
                     new[] { "eval", "--random-seed", "7", RandomSource },
                     new[] { "eval", RandomSource, "--random-seed", "7" },
                     new[] { "eval", "--random-seed", "7", "--", RandomSource },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Success, result.ExitCode);
            Assert.Equal("", result.Error);
            Assert.Equal(expected, result.TrimmedOutput);
        }
    }

    [Fact]
    public async Task RandomSeed_AndAllowLoading_AreOrthogonal_OnALoadedRandomModule()
    {
        const string url = "https://katlang.org/demo/cli-seed-lib.kat";
        const string module = "public Val = Math.RandomInt(0, 1e30)";
        const string source = $"open '{url}'\nVal, Math.Random(0, 1)";
        var modules = new Dictionary<string, string> { [url] = module };

        var first = await Cli.InvokeWithDownloaderAsync(new RecordingDownloader(modules).DownloadAsync, "eval", source, "--allow-loading", "--random-seed", "9");
        var second = await Cli.InvokeWithDownloaderAsync(new RecordingDownloader(modules).DownloadAsync, "--random-seed", "9", "eval", source, "--allow-loading");

        Assert.Equal(Success, first.ExitCode);
        Assert.Equal("", first.Error);
        Assert.Equal(first.TrimmedOutput, second.TrimmedOutput);

        var engine = await KatLangEngine.RunAsync(
            source,
            new RunOptions { DownloadCode = new RecordingDownloader(modules).DownloadAsync, RandomSeed = 9 });
        Assert.Equal(
            Assert.IsType<RunResult.Success>(engine).ToDisplayString().ReplaceLineEndings("\n"),
            first.TrimmedOutput);

        // Loading stays disabled without its flag, seed or no seed.
        var unloaded = await Cli.InvokeWithDownloaderAsync(new RecordingDownloader(modules).DownloadAsync, "eval", source, "--random-seed", "9");
        Assert.Equal(Failure, unloaded.ExitCode);
        Assert.Contains("module elaboration is unavailable", unloaded.TrimmedError);
    }

    [Theory]
    [InlineData(new[] { "eval", "1", "--random-seed", "1", "--random-seed", "2" }, "option '--random-seed' was specified more than once.")]
    [InlineData(new[] { "eval", "1", "--random-seed", "1", "--random-seed", "1" }, "option '--random-seed' was specified more than once.")]
    [InlineData(new[] { "eval", "1", "--random-seed" }, "option '--random-seed' requires a value.")]
    [InlineData(new[] { "eval", "1", "--random-seed", "--allow-loading" }, "option '--random-seed' requires a value.")]
    [InlineData(new[] { "eval", "1", "--random-seed", "--max-decimal-places", "2" }, "option '--random-seed' requires a value.")]
    [InlineData(new[] { "eval", "1", "--random-seed", "--" }, "option '--random-seed' requires a value.")]
    // A following non-option token is always TRIED as the value (single dashes and
    // words alike): the command name is not skipped over to find a number.
    [InlineData(new[] { "--random-seed", "eval", "1" }, "option '--random-seed' requires an integer between -9223372036854775808 and 9223372036854775807; got 'eval'.")]
    // The value is the next token only: a joined value is an unknown option.
    [InlineData(new[] { "eval", "1", "--random-seed=42" }, "unknown option '--random-seed=42'.")]
    // After the terminator the spelling is a positional, here the command.
    [InlineData(new[] { "--", "--random-seed", "42" }, "unknown command '--random-seed'.")]
    [InlineData(new[] { "--help", "--random-seed", "42" }, "option '--help' cannot be combined with other arguments.")]
    [InlineData(new[] { "--random-seed", "42", "--help" }, "option '--help' cannot be combined with other arguments.")]
    [InlineData(new[] { "--version", "--random-seed", "42" }, "option '--version' cannot be combined with other arguments.")]
    [InlineData(new[] { "--random-seed", "42", "--version" }, "option '--version' cannot be combined with other arguments.")]
    public async Task RandomSeed_MalformedInvocations_ReportUsageErrors(string[] args, string expected)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Contains(expected, result.TrimmedError);
        Assert.Contains("Run 'katlang --help' for usage.", result.TrimmedError);
    }

    /// <summary>
    /// The pre-release <c>--seed</c> spelling was removed, not aliased: it is an unknown option
    /// in every form and position, never a seed, never a deprecation warning, and never a second
    /// spelling of <c>--random-seed</c> (so it is not reported as a repeat of it either).
    /// </summary>
    [Theory]
    [InlineData(new[] { "eval", "1", "--seed", "42" }, "--seed")]
    [InlineData(new[] { "eval", "1", "--seed" }, "--seed")]
    [InlineData(new[] { "eval", "1", "--seed=42" }, "--seed=42")]
    [InlineData(new[] { "--seed", "42", "eval", "1" }, "--seed")]
    [InlineData(new[] { "run", "missing-seed-audit.kat", "--seed", "42" }, "--seed")]
    [InlineData(new[] { "check", "missing-seed-audit.kat", "--seed", "42" }, "--seed")]
    [InlineData(new[] { "eval", "1", "--random-seed", "42", "--seed", "42" }, "--seed")]
    [InlineData(new[] { "--seed", "42", "--help" }, "--seed")]
    public async Task RemovedSeedSpelling_IsAnUnknownOption(string[] args, string option)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal($"katlang: unknown option '{option}'.\nRun 'katlang --help' for usage.", result.TrimmedError);
    }

    [Theory]
    [InlineData("abc")]
    [InlineData("")]
    [InlineData("+")]
    [InlineData("-")]
    [InlineData("1.5")]
    [InlineData("1e3")]
    [InlineData("0x10")]
    [InlineData("1,000")]
    [InlineData(" 5")]
    [InlineData("5 ")]
    [InlineData("-x")]
    [InlineData("9223372036854775808")]  // long.MaxValue + 1
    [InlineData("-9223372036854775809")] // long.MinValue - 1
    [InlineData("18446744073709551615")] // ulong.MaxValue
    public async Task RandomSeed_InvalidValues_AreRejectedWithTheIntegerRangeMessage(string value)
    {
        var result = await Cli.InvokeAsync("eval", "1", "--random-seed", value);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            $"katlang: option '--random-seed' requires an integer between -9223372036854775808 and 9223372036854775807; got '{value}'.\n"
            + "Run 'katlang --help' for usage.",
            result.TrimmedError);
    }

    [Fact]
    public async Task Check_RefusesTheRandomSeed_BecauseCheckDoesNotEvaluate()
    {
        using var file = new TempSourceFile(RandomSource);
        const string refusal = "katlang: option '--random-seed' is not valid for 'check': check does not evaluate.\n"
            + "Run 'katlang --help' for usage.";

        foreach (var args in new[]
                 {
                     new[] { "check", file.Path, "--random-seed", "5" },
                     new[] { "--random-seed", "0", "check", file.Path },
                     new[] { "check", "--random-seed", "-1", file.Path, "--allow-loading" },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Equal(refusal, result.TrimmedError);
        }

        // The same file still checks cleanly without the option.
        var plain = await Cli.InvokeAsync("check", file.Path);
        Assert.Equal(Success, plain.ExitCode);
    }

    [Fact]
    public async Task Check_MalformedRandomSeed_IsReportedBeforeTheApplicabilityRefusal()
    {
        using var file = new TempSourceFile(RandomSource);

        var result = await Cli.InvokeAsync("check", file.Path, "--random-seed", "abc");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Contains("requires an integer between", result.TrimmedError);
        Assert.DoesNotContain("not valid for 'check'", result.TrimmedError);
    }

    [Fact]
    public async Task DoubleDash_KeepsRandomSeedTokensPositional()
    {
        using var file = new TempSourceFile("1\n");

        // After the terminator `--random-seed` is a positional: a third positional for run.
        var run = await Cli.InvokeAsync("run", file.Path, "--", "--random-seed", "5");
        Assert.Equal(Failure, run.ExitCode);
        Assert.Contains("unexpected argument '--random-seed'.", run.TrimmedError);

        // For eval a post-terminator `--random-seed` is SOURCE, never an option and never a
        // missing value: the CLI reports exactly what KatLang reports for that text.
        var eval = await Cli.InvokeAsync("eval", "--", "--random-seed");
        Assert.Equal(Failure, eval.ExitCode);
        Assert.Equal("", eval.Output);
        Assert.Equal(KatLangEngine.Run("--random-seed").ToDisplayString().ReplaceLineEndings("\n"), eval.TrimmedError);
        Assert.DoesNotContain("requires a value", eval.TrimmedError);
        Assert.DoesNotContain("unknown option", eval.TrimmedError);

        // And a seed BEFORE the terminator still applies to source after it.
        var seededSource = await Cli.InvokeAsync("--random-seed", "3", "eval", "--", "--1 + Math.RandomInt(0, 1e30)");
        Assert.Equal(Success, seededSource.ExitCode);
        Assert.Equal(SeededEngineDisplay("--1 + Math.RandomInt(0, 1e30)", 3), seededSource.TrimmedOutput);
    }

    /// <summary>
    /// Seeding is host configuration only. Unlike <c>MaxDecimalPlaces</c>, KatLang has no seeding
    /// property: a program's own <c>RandomSeed</c> is an ordinary declaration that
    /// <c>--random-seed</c> neither reads nor yields to, and that seeds nothing on its own.
    /// </summary>
    [Fact]
    public async Task ProgramsOwnRandomSeedProperty_IsOrdinary_OnlyTheOptionSeeds()
    {
        const string declared = "RandomSeed = 7\nRandomSeed, Math.RandomInt(0, 1e30)";

        // The property is an ordinary value, and the draw is the option's seed exactly as if
        // the declaration were absent.
        var seeded = await Cli.InvokeAsync("eval", declared, "--random-seed", "42");
        Assert.Equal(Success, seeded.ExitCode);
        Assert.Equal("", seeded.Error);
        Assert.Equal(SeededEngineDisplay("7, Math.RandomInt(0, 1e30)", 42), seeded.TrimmedOutput);

        // Without the option the declaration seeds nothing: four draws over 1e30 values agree
        // only by an accident of probability ~1e-29.
        var unseeded = new HashSet<string>(StringComparer.Ordinal);
        for (var i = 0; i < 4; i++)
        {
            var result = await Cli.InvokeAsync("eval", declared);
            Assert.Equal(Success, result.ExitCode);
            unseeded.Add(result.TrimmedOutput);
        }

        Assert.True(unseeded.Count > 1, "a declared RandomSeed property seeded an unseeded eval");
    }

    [Fact]
    public async Task Help_DocumentsTheRandomSeedOption()
    {
        var result = await Cli.InvokeAsync("--help");
        var help = result.TrimmedOutput;

        Assert.Equal(Success, result.ExitCode);
        Assert.Contains("katlang run <file|link> [--allow-loading] [--random-seed <integer>]", help);
        Assert.Contains("katlang eval <source> [--allow-loading] [--random-seed <integer>]", help);
        Assert.Contains("katlang check <file|link> [--allow-loading] [--code-link]\n", help + "\n");
        Assert.DoesNotContain("check <file|link> [--allow-loading] [--random-seed", help);
        Assert.Contains("\n  --random-seed <integer>\n                     Seed KatLang's random operations (Math.Random,\n", help);
        Assert.Contains("Not valid for check", help);
        Assert.Contains("random values may differ", help);

        // One spelling: the removed `--seed` and a joined `=value` form are never taught.
        Assert.DoesNotContain("--seed", help);
        Assert.DoesNotContain("--random-seed=", help);
    }

    // ── Decimal places: the maximum ─────────────────────────────────────────

    /// <summary>Fractions, a midpoint, a list, and a sequence, so the count shows everywhere.</summary>
    private const string FractionSource = "1 / 7, 2 / 3, (2.5, [-2.5])";

    /// <summary>
    /// The CLI adds no display semantics of its own: <c>--min-decimal-places</c> and
    /// <c>--max-decimal-places</c> are exactly <see cref="RunOptions.MinDecimalPlaces"/> and
    /// <see cref="RunOptions.MaxDecimalPlaces"/>, so the package's own display under those
    /// settings is the expectation, never a re-implemented rounding.
    /// </summary>
    private static string EngineDisplay(string source, RunOptions options)
        => KatLangEngine.Run(source, options).ToDisplayString().ReplaceLineEndings("\n");

    [Theory]
    [InlineData("0")]
    [InlineData("3")]
    [InlineData("99")]
    public async Task Eval_MaxDecimalPlaces_IsKatLangsHostMaximum(string token)
    {
        var decimals = int.Parse(token, CultureInfo.InvariantCulture);

        var result = await Cli.InvokeAsync("eval", FractionSource, "--max-decimal-places", token);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(EngineDisplay(FractionSource, new RunOptions { MaxDecimalPlaces = decimals }), result.TrimmedOutput);
    }

    [Fact]
    public async Task Eval_MaxDecimalPlaces_RendersThroughThePackagesRules()
    {
        Assert.Equal("0.143", (await Cli.InvokeAsync("eval", "--max-decimal-places", "3", "1 / 7")).TrimmedOutput);

        // 0 is a real setting: midpoints round away from zero, like Math.Round.
        Assert.Equal("3\n-3", (await Cli.InvokeAsync("eval", "2.5, -2.5", "--max-decimal-places", "0")).TrimmedOutput);

        // Special values keep their spelling. A maximum alone never pads, and the text depends
        // on the value only: -0 and -0.0 are both -0, sign kept.
        Assert.Equal(
            "NaN\nInfinity\n-Infinity\n-0\n-0",
            (await Cli.InvokeAsync("eval", "Math.Sqrt(-1), 9e6144 * 10, Math.Ln(0), -0, -0.0", "--max-decimal-places", "5")).TrimmedOutput);

        // A maximum rounds and never pads: whole numbers stay plain and stored zeros are removed.
        Assert.Equal(
            "10\n2.5\n1.2346",
            (await Cli.InvokeAsync("eval", "10, 2.5000, 1.234567", "--max-decimal-places", "4")).TrimmedOutput);
    }

    [Fact]
    public async Task OmittedMaxDecimalPlaces_KeepsCanonicalOutput()
    {
        var result = await Cli.InvokeAsync("eval", FractionSource);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal(KatLangEngine.Run(FractionSource).ToDisplayString().ReplaceLineEndings("\n"), result.TrimmedOutput);
        Assert.Equal(EngineDisplay(FractionSource, new RunOptions()), result.TrimmedOutput);
    }

    /// <summary>
    /// Q-10 D-F: the option is the HOST maximum and a program's own <c>MaxDecimalPlaces</c> is
    /// the SOURCE maximum; they compose by their minimum, so the smaller count applies — the
    /// option never overrides the program, and the program never overrides the option.
    /// </summary>
    [Theory]
    [InlineData("0", "0")]
    [InlineData("3", "0.143")]
    [InlineData("6", "0.142857")]
    [InlineData("99", "0.142857")]
    public async Task ProgramsOwnMaxDecimalPlaces_ComposesWithTheOption_ByMinimum(string token, string expected)
    {
        using var file = new TempSourceFile("MaxDecimalPlaces = 6\n1 / 7\n");

        var eval = await Cli.InvokeAsync("eval", "MaxDecimalPlaces = 6\n1 / 7", "--max-decimal-places", token);
        var run = await Cli.InvokeAsync("run", file.Path, "--max-decimal-places", token);

        Assert.Equal(Success, eval.ExitCode);
        Assert.Equal(expected, eval.TrimmedOutput);
        Assert.Equal(Success, run.ExitCode);
        Assert.Equal(expected, run.TrimmedOutput);
    }

    /// <summary>
    /// The D-F composition table at the CLI boundary, against the package's own engine run with
    /// the same host filter: source absent or <c>7</c> or <c>5</c>, flag absent or <c>5</c> or
    /// <c>7</c> or <c>10</c>. The flag never bypasses the composition.
    /// </summary>
    [Theory]
    [InlineData(null, null, "0.1428571428571428571428571428571429")]
    [InlineData(null, "5", "0.14286")]
    [InlineData(7, null, "0.1428571")]
    [InlineData(7, "5", "0.14286")]
    [InlineData(5, "7", "0.14286")]
    [InlineData(7, "10", "0.1428571")]
    [InlineData(0, "7", "0")]
    [InlineData(7, "0", "0")]
    public async Task DisplayFilters_ComposeByMinimum_ExactlyLikeTheEngine(int? source, string? flag, string expected)
    {
        var program = source is { } decimals
            ? $"MaxDecimalPlaces = {decimals.ToString(CultureInfo.InvariantCulture)}\n1 / 7"
            : "1 / 7";
        string[] args = flag is null ? ["eval", program] : ["eval", program, "--max-decimal-places", flag];

        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(expected, result.TrimmedOutput);
        Assert.Equal(
            EngineDisplay(program, new RunOptions
            {
                MaxDecimalPlaces = flag is null ? null : int.Parse(flag, CultureInfo.InvariantCulture),
            }),
            result.TrimmedOutput);
    }

    /// <summary>
    /// A stricter flag never makes a declared source filter harmless: the program's
    /// <c>MaxDecimalPlaces</c> is still evaluated and validated after the output, so an invalid,
    /// out-of-range or failing one fails <c>eval</c> and <c>run</c> exactly as without the flag.
    /// </summary>
    [Theory]
    [InlineData("MaxDecimalPlaces = 100\n1 / 7", "MaxDecimalPlaces must be between 0 and 99.")]
    [InlineData("MaxDecimalPlaces = 1.5\n1 / 7", "MaxDecimalPlaces must be an integer.")]
    [InlineData("MaxDecimalPlaces = 1 / 0\n1 / 7", "Division by zero")]
    public async Task InvalidSourceFilter_StillFails_UnderAStricterFlag(string source, string message)
    {
        using var file = new TempSourceFile(source + "\n");

        var without = await Cli.InvokeAsync("eval", source);
        foreach (var args in new[]
                 {
                     new[] { "eval", source, "--max-decimal-places", "5" },
                     new[] { "eval", source, "--max-decimal-places", "0" },
                     new[] { "run", file.Path, "--max-decimal-places", "5" },
                 })
        {
            var result = await Cli.InvokeAsync(args);
            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Contains(message, result.TrimmedError);
            Assert.Equal(without.ExitCode, result.ExitCode);
        }

        Assert.Equal(without.TrimmedError, (await Cli.InvokeAsync("eval", source, "--max-decimal-places", "5")).TrimmedError);
    }

    /// <summary>
    /// An effectful source filter (a seeded draw) is evaluated once after the output whatever the
    /// flag is: the output's own draw is unchanged, the source filter's draw decides when it is
    /// the smaller count, and a stricter flag decides otherwise.
    /// </summary>
    [Fact]
    public async Task EffectfulSourceFilter_IsStillEvaluated_AndComposesWithTheFlag()
    {
        const string program = "Math.Random(0, 1)\nMaxDecimalPlaces = Math.RandomInt(6, 9)";
        var engine = Assert.IsType<RunResult.Success>(KatLangEngine.Run(program, new RunOptions { RandomSeed = 42 }));

        // The source maximum is the stream's SECOND draw. A program that also prints it makes
        // the same two draws in the same order, so its second atom is the drawn count.
        var printed = Assert.IsType<RunResult.Success>(KatLangEngine.Run(
            "Math.Random(0, 1), MaxDecimalPlaces\nMaxDecimalPlaces = Math.RandomInt(6, 9)", new RunOptions { RandomSeed = 42 }));
        Assert.Equal(engine.HostAtoms()[0], printed.HostAtoms()[0]);
        var drawn = (int)printed.HostAtoms()[1];
        Assert.InRange(drawn, 6, 9);

        var noFlag = await Cli.InvokeAsync("eval", program, "--random-seed", "42");
        var stricter = await Cli.InvokeAsync("eval", program, "--random-seed", "42", "--max-decimal-places", "5");
        var looser = await Cli.InvokeAsync("eval", program, "--random-seed", "42", "--max-decimal-places", "10");

        foreach (var result in new[] { noFlag, stricter, looser })
            Assert.Equal(Success, result.ExitCode);
        Assert.Equal(engine.ToDisplayString().ReplaceLineEndings("\n"), noFlag.TrimmedOutput);
        Assert.Equal(noFlag.TrimmedOutput, looser.TrimmedOutput);

        // The output draws the stream's first word in every case: the source maximum draws
        // afterwards, so the shown number is the same draw under every setting — displayed at
        // the drawn maximum when it is the smaller count, and at the flag's when that is.
        var outputOnly = Assert.IsType<RunResult.Success>(KatLangEngine.Run("Math.Random(0, 1)", new RunOptions { RandomSeed = 42 }));
        Assert.Equal(outputOnly.HostAtoms(), engine.HostAtoms());
        Assert.Equal(
            EngineDisplay("Math.Random(0, 1)", new RunOptions { RandomSeed = 42, MaxDecimalPlaces = drawn }),
            noFlag.TrimmedOutput);
        Assert.Equal(
            EngineDisplay("Math.Random(0, 1)", new RunOptions { RandomSeed = 42, MaxDecimalPlaces = 5 }),
            stricter.TrimmedOutput);
    }

    [Fact]
    public async Task InvalidMaxDecimalPlacesProperty_StillFails_TheOptionIsNoRecovery()
    {
        const string source = "MaxDecimalPlaces = -1\n1 / 7";

        var withOption = await Cli.InvokeAsync("eval", source, "--max-decimal-places", "3");
        var without = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, withOption.ExitCode);
        Assert.Equal("", withOption.Output);
        Assert.Contains("MaxDecimalPlaces must be a non-negative integer.", withOption.TrimmedError);
        Assert.Equal(without.ExitCode, withOption.ExitCode);
        Assert.Equal(without.TrimmedError, withOption.TrimmedError);
    }

    [Fact]
    public async Task Run_MaxDecimalPlaces_ReadsAUtf8FileByRelativePathWithSpaces()
    {
        // A path RELATIVE to the process's current directory (never changed here), through a
        // directory and a file name with spaces, holding non-ASCII UTF-8 text.
        var directory = Path.Combine(Environment.CurrentDirectory, $"katlang cli display {Guid.NewGuid():N}");
        Directory.CreateDirectory(directory);
        try
        {
            var path = Path.Combine(directory, "display program.kat");
            File.WriteAllText(path, "'π ≈ 3.14159'\nMath.Pi, 1 / 7\n", new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            var relative = Path.GetRelativePath(Environment.CurrentDirectory, path);
            Assert.False(Path.IsPathRooted(relative));

            var result = await Cli.InvokeAsync("run", "--max-decimal-places", "4", relative);

            Assert.Equal(Success, result.ExitCode);
            Assert.Equal("", result.Error);
            // Strings are never touched; every number is rounded to at most four places.
            Assert.Equal("π ≈ 3.14159\n3.1416\n0.1429", result.TrimmedOutput);
        }
        finally
        {
            Directory.Delete(directory, recursive: true);
        }
    }

    [Theory]
    [InlineData("-1")]
    [InlineData("100")]
    [InlineData("1.5")]
    [InlineData("abc")]
    [InlineData("")]
    [InlineData(" 5")]
    [InlineData("5 ")]
    [InlineData("0x10")]
    [InlineData("1e1")]
    [InlineData("1,0")]
    [InlineData("+")]
    [InlineData("-")]
    [InlineData("2147483648")]           // int.MaxValue + 1
    [InlineData("99999999999999999999")] // beyond long
    public async Task MaxDecimalPlaces_InvalidValues_AreUsageErrors_BeforeAnyEvaluation(string value)
    {
        // `Missing` would be an evaluation diagnostic if the program ran; it never does.
        var result = await Cli.InvokeAsync("eval", "Missing", "--max-decimal-places", value);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            $"katlang: option '--max-decimal-places' requires an integer between 0 and {RunOptions.DecimalPlacesLimit}; got '{value}'.\n"
            + "Run 'katlang --help' for usage.",
            result.TrimmedError);
    }

    [Theory]
    [InlineData("+2", 2)]
    [InlineData("02", 2)]
    [InlineData("-0", 0)]
    [InlineData("+0", 0)]
    public async Task MaxDecimalPlaces_AcceptsTheSameIntegerSpellingsAsSeed(string token, int decimals)
    {
        var result = await Cli.InvokeAsync("eval", FractionSource, "--max-decimal-places", token);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal(EngineDisplay(FractionSource, new RunOptions { MaxDecimalPlaces = decimals }), result.TrimmedOutput);
    }

    [Theory]
    [InlineData(new[] { "eval", "1", "--max-decimal-places" }, "option '--max-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "1", "--max-decimal-places", "--random-seed", "5" }, "option '--max-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "--max-decimal-places", "--", "1" }, "option '--max-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "1", "--max-decimal-places", "2", "--max-decimal-places", "2" }, "option '--max-decimal-places' was specified more than once.")]
    [InlineData(new[] { "eval", "1", "--max-decimal-places=2" }, "unknown option '--max-decimal-places=2'.")]
    [InlineData(new[] { "--help", "--max-decimal-places", "2" }, "option '--help' cannot be combined with other arguments.")]
    [InlineData(new[] { "--max-decimal-places", "2", "--version" }, "option '--version' cannot be combined with other arguments.")]
    [InlineData(new[] { "eval", "--max-decimal-places", "2" }, "'eval' requires a <source> argument.")]
    [InlineData(new[] { "run", "--max-decimal-places", "2" }, "'run' requires a <file|link> argument.")]
    public async Task MaxDecimalPlaces_MalformedInvocations_ReportUsageErrors(string[] args, string expected)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal($"katlang: {expected}\nRun 'katlang --help' for usage.", result.TrimmedError);
    }

    [Fact]
    public async Task MaxDecimalPlaces_TriesTheNextToken_NeverSkipsTheCommandToFindOne()
    {
        var result = await Cli.InvokeAsync("--max-decimal-places", "eval", "1");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Contains(
            $"option '--max-decimal-places' requires an integer between 0 and {RunOptions.DecimalPlacesLimit}; got 'eval'.",
            result.TrimmedError);
    }

    [Fact]
    public async Task Check_RefusesMaxDecimalPlaces_BecauseCheckDoesNotEvaluate()
    {
        using var file = new TempSourceFile("1 / 7\n");
        const string refusal = "katlang: option '--max-decimal-places' is not valid for 'check': check does not evaluate.\n"
            + "Run 'katlang --help' for usage.";

        foreach (var args in new[]
                 {
                     new[] { "check", file.Path, "--max-decimal-places", "2" },
                     new[] { "--max-decimal-places", "0", "check", file.Path },
                     new[] { "check", "--max-decimal-places", "99", file.Path, "--allow-loading" },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Equal(refusal, result.TrimmedError);
        }

        // Without the option, check is exactly as before: silent success.
        var plain = await Cli.InvokeAsync("check", file.Path);
        Assert.Equal(Success, plain.ExitCode);
        Assert.Equal("", plain.Output);
        Assert.Equal("", plain.Error);
    }

    [Fact]
    public async Task Check_MalformedMaxDecimalPlaces_IsReportedBeforeTheApplicabilityRefusal()
    {
        using var file = new TempSourceFile("1 / 7\n");

        var result = await Cli.InvokeAsync("check", file.Path, "--max-decimal-places", "abc");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Contains("requires an integer between", result.TrimmedError);
        Assert.DoesNotContain("not valid for 'check'", result.TrimmedError);
    }

    [Fact]
    public async Task Check_WithRandomSeedAndMaxDecimalPlaces_RefusesTheSeedFirst()
    {
        using var file = new TempSourceFile("1 / 7\n");

        var result = await Cli.InvokeAsync("check", file.Path, "--max-decimal-places", "2", "--random-seed", "5");

        Assert.Equal(Failure, result.ExitCode);
        Assert.Contains("option '--random-seed' is not valid for 'check'", result.TrimmedError);
    }

    [Fact]
    public async Task MaxDecimalPlaces_MayAppearAnywhere_AndComposesWithRandomSeedAndLoading()
    {
        using var file = new TempSourceFile(RandomSource);
        var expected = EngineDisplay(RandomSource, new RunOptions { RandomSeed = 42, MaxDecimalPlaces = 3 });

        foreach (var args in new[]
                 {
                     new[] { "--max-decimal-places", "3", "--random-seed", "42", "run", file.Path },
                     new[] { "run", "--random-seed", "42", "--max-decimal-places", "3", file.Path },
                     new[] { "run", file.Path, "--max-decimal-places", "3", "--random-seed", "42" },
                     new[] { "--random-seed", "42", "run", file.Path, "--max-decimal-places", "3", "--allow-loading" },
                     new[] { "--allow-loading", "--max-decimal-places", "3", "run", "--random-seed", "42", "--", file.Path },
                     new[] { "eval", RandomSource, "--random-seed", "42", "--max-decimal-places", "3" },
                     new[] { "eval", RandomSource, "--max-decimal-places", "3", "--random-seed", "42" },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Success, result.ExitCode);
            Assert.Equal("", result.Error);
            Assert.Equal(expected, result.TrimmedOutput);
        }
    }

    [Fact]
    public async Task MaxDecimalPlaces_ChangesNoSeededValue()
    {
        // The same seed draws the same values whatever is displayed: the package's own atoms
        // are identical, and only the rendered digits differ.
        var plain = Assert.IsType<RunResult.Success>(KatLangEngine.Run(RandomSource, new RunOptions { RandomSeed = 42 }));
        var shown = Assert.IsType<RunResult.Success>(
            KatLangEngine.Run(RandomSource, new RunOptions { RandomSeed = 42, MaxDecimalPlaces = 3 }));
        Assert.Equal(plain.HostAtoms(), shown.HostAtoms());

        var seeded = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", "42");
        var seededAndShown = await Cli.InvokeAsync("eval", RandomSource, "--random-seed", "42", "--max-decimal-places", "3");

        Assert.Equal(SeededEngineDisplay(RandomSource, 42), seeded.TrimmedOutput);
        Assert.Equal(shown.ToDisplayString().ReplaceLineEndings("\n"), seededAndShown.TrimmedOutput);
        Assert.NotEqual(seeded.TrimmedOutput, seededAndShown.TrimmedOutput);
    }

    [Fact]
    public async Task MaxDecimalPlaces_AndAllowLoading_AreOrthogonal()
    {
        const string url = "https://katlang.org/demo/cli-display-lib.kat";
        const string source = $"open '{url}'\nThird, Val / 7";
        var modules = new Dictionary<string, string> { [url] = "public Third = 1 / 3\npublic Val = 1" };

        var loader = new RecordingDownloader(modules);
        var loaded = await Cli.InvokeWithDownloaderAsync(loader.DownloadAsync, "eval", source, "--allow-loading", "--max-decimal-places", "2");

        Assert.Equal(Success, loaded.ExitCode);
        Assert.Equal("0.33\n0.14", loaded.TrimmedOutput);
        Assert.Equal(url, Assert.Single(loader.RequestedUrls));

        // Loading stays disabled without its flag, display option or no display option.
        var gated = new RecordingDownloader(modules);
        var unloaded = await Cli.InvokeWithDownloaderAsync(gated.DownloadAsync, "eval", source, "--max-decimal-places", "2");

        Assert.Equal(Failure, unloaded.ExitCode);
        Assert.Equal("", unloaded.Output);
        Assert.Empty(gated.RequestedUrls);
        Assert.Contains("module elaboration is unavailable", unloaded.TrimmedError);
    }

    [Fact]
    public async Task DoubleDash_KeepsMaxDecimalPlacesTokensPositional()
    {
        using var file = new TempSourceFile("1 / 7\n");

        // An option BEFORE the terminator applies to source after it that begins with two dashes.
        var dashed = await Cli.InvokeAsync("eval", "--max-decimal-places", "2", "--", "--1 / 3");
        Assert.Equal(Success, dashed.ExitCode);
        Assert.Equal("0.33", dashed.TrimmedOutput);

        // After the terminator the spelling is a positional: a third positional for run ...
        var run = await Cli.InvokeAsync("run", file.Path, "--", "--max-decimal-places", "2");
        Assert.Equal(Failure, run.ExitCode);
        Assert.Contains("unexpected argument '--max-decimal-places'.", run.TrimmedError);

        // ... and SOURCE for eval: never an option, never a missing value.
        var eval = await Cli.InvokeAsync("eval", "--", "--max-decimal-places");
        Assert.Equal(Failure, eval.ExitCode);
        Assert.DoesNotContain("requires a value", eval.TrimmedError);
        Assert.DoesNotContain("unknown option", eval.TrimmedError);
        Assert.Contains("implicit parameter", eval.TrimmedError);
    }

    // ── Decimal places: the minimum, and the pair ───────────────────────────

    [Theory]
    [InlineData("0")]
    [InlineData("2")]
    [InlineData("99")]
    public async Task Eval_MinDecimalPlaces_IsKatLangsHostMinimum(string token)
    {
        var places = int.Parse(token, CultureInfo.InvariantCulture);

        var result = await Cli.InvokeAsync("eval", FractionSource, "--min-decimal-places", token);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(EngineDisplay(FractionSource, new RunOptions { MinDecimalPlaces = places }), result.TrimmedOutput);
    }

    [Fact]
    public async Task Eval_MinDecimalPlaces_PadsAndNeverRounds()
    {
        // A minimum alone: whole numbers are padded too, and nothing is rounded.
        Assert.Equal(
            "10.00\n2.50\n1.234567\n-0.00",
            (await Cli.InvokeAsync("eval", "10, 2.5, 1.234567, -0", "--min-decimal-places", "2")).TrimmedOutput);

        // An explicit 0 is a real setting, not "no setting": it pads nothing, but it selects
        // the value-based display, which removes stored trailing zeros. Without the option the
        // stored digits are shown.
        Assert.Equal("10\n2.5", (await Cli.InvokeAsync("eval", "10.00, 2.5000", "--min-decimal-places", "0")).TrimmedOutput);
        Assert.Equal("10.00\n2.5000", (await Cli.InvokeAsync("eval", "10.00, 2.5000")).TrimmedOutput);
    }

    [Theory]
    [InlineData("2", "4", "10.00\n2.50\n1.2346\n0.125")]
    [InlineData("2", "2", "10.00\n2.50\n1.23\n0.13")]
    [InlineData("0", "99", "10\n2.5\n1.234567\n0.125")]
    [InlineData("0", "0", "10\n3\n1\n0")]
    public async Task Eval_BothDecimalPlaces_ComposeInAnyOrder(string min, string max, string expected)
    {
        const string source = "10, 2.5, 1.234567, 0.125";
        using var file = new TempSourceFile(source + "\n");

        foreach (var args in new[]
                 {
                     new[] { "eval", source, "--min-decimal-places", min, "--max-decimal-places", max },
                     new[] { "--max-decimal-places", max, "eval", "--min-decimal-places", min, source },
                     new[] { "run", "--max-decimal-places", max, file.Path, "--min-decimal-places", min },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Success, result.ExitCode);
            Assert.Equal("", result.Error);
            Assert.Equal(expected, result.TrimmedOutput);
        }

        Assert.Equal(
            EngineDisplay(source, new RunOptions
            {
                MinDecimalPlaces = int.Parse(min, CultureInfo.InvariantCulture),
                MaxDecimalPlaces = int.Parse(max, CultureInfo.InvariantCulture),
            }),
            expected);
    }

    /// <summary>
    /// The minimum composes like the maximum: the option is the HOST minimum, a program's own
    /// <c>MinDecimalPlaces</c> the SOURCE minimum, and the smaller count applies.
    /// </summary>
    [Theory]
    [InlineData(null, "2.500")]
    [InlineData("1", "2.5")]
    [InlineData("3", "2.500")]
    [InlineData("5", "2.500")]
    [InlineData("0", "2.5")]
    public async Task ProgramsOwnMinDecimalPlaces_ComposesWithTheOption_ByMinimum(string? token, string expected)
    {
        const string program = "MinDecimalPlaces = 3\n2.5";
        string[] args = token is null ? ["eval", program] : ["eval", program, "--min-decimal-places", token];

        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal(expected, result.TrimmedOutput);
    }

    /// <summary>
    /// Neither option supplies a value for the other, and each composes only with the program's
    /// property of the same name: a program minimum with only a maximum option keeps both.
    /// </summary>
    [Fact]
    public async Task PartialSettingsAcrossOrigins_AreKeptApart()
    {
        var result = await Cli.InvokeAsync("eval", "MinDecimalPlaces = 2\n10, 1.234567", "--max-decimal-places", "4");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("10.00\n1.2346", result.TrimmedOutput);
    }

    [Theory]
    [InlineData("-1")]
    [InlineData("100")]
    [InlineData("1.5")]
    [InlineData("abc")]
    [InlineData("")]
    [InlineData(" 5")]
    [InlineData("5 ")]
    [InlineData("0x10")]
    [InlineData("1e1")]
    [InlineData("1,0")]
    [InlineData("+")]
    [InlineData("-")]
    [InlineData("2147483648")]           // int.MaxValue + 1
    [InlineData("99999999999999999999")] // beyond long
    public async Task MinDecimalPlaces_InvalidValues_AreUsageErrors_BeforeAnyEvaluation(string value)
    {
        // `Missing` would be an evaluation diagnostic if the program ran; it never does.
        var result = await Cli.InvokeAsync("eval", "Missing", "--min-decimal-places", value);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(
            $"katlang: option '--min-decimal-places' requires an integer between 0 and {RunOptions.DecimalPlacesLimit}; got '{value}'.\n"
            + "Run 'katlang --help' for usage.",
            result.TrimmedError);
    }

    [Theory]
    [InlineData(new[] { "eval", "1", "--min-decimal-places" }, "option '--min-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "1", "--min-decimal-places", "--max-decimal-places", "5" }, "option '--min-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "--min-decimal-places", "--", "1" }, "option '--min-decimal-places' requires a value.")]
    [InlineData(new[] { "eval", "1", "--min-decimal-places", "2", "--min-decimal-places", "2" }, "option '--min-decimal-places' was specified more than once.")]
    [InlineData(new[] { "eval", "1", "--min-decimal-places", "2", "--max-decimal-places", "3", "--min-decimal-places", "1" }, "option '--min-decimal-places' was specified more than once.")]
    [InlineData(new[] { "eval", "1", "--min-decimal-places=2" }, "unknown option '--min-decimal-places=2'.")]
    [InlineData(new[] { "--help", "--min-decimal-places", "2" }, "option '--help' cannot be combined with other arguments.")]
    [InlineData(new[] { "--min-decimal-places", "2", "--version" }, "option '--version' cannot be combined with other arguments.")]
    [InlineData(new[] { "eval", "--min-decimal-places", "2" }, "'eval' requires a <source> argument.")]
    [InlineData(new[] { "run", "--min-decimal-places", "2" }, "'run' requires a <file|link> argument.")]
    public async Task MinDecimalPlaces_MalformedInvocations_ReportUsageErrors(string[] args, string expected)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal($"katlang: {expected}\nRun 'katlang --help' for usage.", result.TrimmedError);
    }

    /// <summary>
    /// Both options written with the minimum above the maximum: a usage error at command-line
    /// parsing, in either order and before the source is read — the file named for <c>run</c>
    /// does not exist, and the source given to <c>eval</c> would fail if it ran. Never clamped,
    /// swapped, or dropped.
    /// </summary>
    [Theory]
    [InlineData("5", "3")]
    [InlineData("1", "0")]
    [InlineData("99", "98")]
    public async Task MinAboveMax_IsAUsageError_BeforeTheSourceIsRead(string min, string max)
    {
        var expected =
            $"katlang: option '--min-decimal-places' must not exceed option '--max-decimal-places'; got {min} and {max}.\n"
            + "Run 'katlang --help' for usage.";
        var missingFile = Path.Combine(Path.GetTempPath(), $"katlang-missing-{Guid.NewGuid():N}.kat");

        foreach (var args in new[]
                 {
                     new[] { "eval", "1 / 0", "--min-decimal-places", min, "--max-decimal-places", max },
                     new[] { "eval", "--max-decimal-places", max, "--min-decimal-places", min, "1 / 0" },
                     new[] { "run", missingFile, "--min-decimal-places", min, "--max-decimal-places", max },
                     new[] { "--max-decimal-places", max, "--min-decimal-places", min, "run", missingFile, "--allow-loading" },
                 })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Equal(expected, result.TrimmedError);
        }
    }

    [Theory]
    [InlineData("0", "0")]
    [InlineData("3", "3")]
    [InlineData("99", "99")]
    [InlineData("0", "99")]
    public async Task MinNotAboveMax_IsAccepted_IncludingEqualValuesAndTheBoundaries(string min, string max)
    {
        var result = await Cli.InvokeAsync("eval", "1 / 8", "--min-decimal-places", min, "--max-decimal-places", max);

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(
            EngineDisplay("1 / 8", new RunOptions
            {
                MinDecimalPlaces = int.Parse(min, CultureInfo.InvariantCulture),
                MaxDecimalPlaces = int.Parse(max, CultureInfo.InvariantCulture),
            }),
            result.TrimmedOutput);
    }

    /// <summary>
    /// A conflict that exists only ACROSS origins — a program declaring only a minimum, run with
    /// only a maximum option below it (and the mirror image) — is not a usage error: the options
    /// are consistent, the program runs, and the run fails with KatLang's own diagnostic.
    /// </summary>
    [Theory]
    [InlineData("MinDecimalPlaces = 4\n1 / 7", "--max-decimal-places", "2",
        "MinDecimalPlaces must not exceed MaxDecimalPlaces: the minimum is 4 (from the program) and the maximum is 2 (from the host).")]
    [InlineData("MaxDecimalPlaces = 2\n1 / 7", "--min-decimal-places", "4",
        "MinDecimalPlaces must not exceed MaxDecimalPlaces: the minimum is 4 (from the host) and the maximum is 2 (from the program).")]
    [InlineData("MinDecimalPlaces = 4\nMaxDecimalPlaces = 2\n1 / 7", "--max-decimal-places", "9",
        "MinDecimalPlaces must not exceed MaxDecimalPlaces: the minimum is 4 (from the program) and the maximum is 2 (from the program).")]
    public async Task ConflictAcrossOrigins_IsTheRunsOwnFailure_NotAUsageError(string source, string option, string value, string message)
    {
        using var file = new TempSourceFile(source + "\n");

        foreach (var args in new[] { new[] { "eval", source, option, value }, new[] { "run", file.Path, option, value } })
        {
            var result = await Cli.InvokeAsync(args);

            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Contains(message, result.TrimmedError);
            Assert.DoesNotContain("Run 'katlang --help' for usage.", result.TrimmedError);
        }
    }

    [Fact]
    public async Task Check_RefusesBothDecimalPlacesOptions_TheSeedFirst_ThenTheMinimum_ThenTheMaximum()
    {
        using var file = new TempSourceFile("1 / 7\n");
        static string Refusal(string option)
            => $"katlang: option '{option}' is not valid for 'check': check does not evaluate.\n"
               + "Run 'katlang --help' for usage.";

        var minimum = await Cli.InvokeAsync("check", file.Path, "--min-decimal-places", "2");
        Assert.Equal(Failure, minimum.ExitCode);
        Assert.Equal("", minimum.Output);
        Assert.Equal(Refusal("--min-decimal-places"), minimum.TrimmedError);

        // Both written, in either order: the minimum is refused first.
        foreach (var args in new[]
                 {
                     new[] { "check", file.Path, "--max-decimal-places", "4", "--min-decimal-places", "2" },
                     new[] { "--min-decimal-places", "2", "check", "--max-decimal-places", "4", file.Path },
                 })
        {
            Assert.Equal(Refusal("--min-decimal-places"), (await Cli.InvokeAsync(args)).TrimmedError);
        }

        // The refusal of the option comes before the pair check: an inconsistent pair for check
        // is still reported as the option that check does not take.
        var inconsistent = await Cli.InvokeAsync("check", file.Path, "--min-decimal-places", "5", "--max-decimal-places", "3");
        Assert.Equal(Failure, inconsistent.ExitCode);
        Assert.Equal(Refusal("--min-decimal-places"), inconsistent.TrimmedError);

        // The seed is refused before either.
        var seeded = await Cli.InvokeAsync(
            "check", file.Path, "--max-decimal-places", "3", "--min-decimal-places", "5", "--random-seed", "5");
        Assert.Equal(Refusal("--random-seed"), seeded.TrimmedError);

        // A malformed value is still reported where it appears, ahead of the refusal.
        var malformed = await Cli.InvokeAsync("check", file.Path, "--min-decimal-places", "abc");
        Assert.Contains("requires an integer between", malformed.TrimmedError);
        Assert.DoesNotContain("not valid for 'check'", malformed.TrimmedError);
    }

    // ── The removed --display-decimals option and DisplayDecimals property ──

    [Theory]
    [InlineData(new[] { "eval", "1 / 3", "--display-decimals", "2" }, "unknown option '--display-decimals'.")]
    [InlineData(new[] { "--display-decimals", "2", "eval", "1 / 3" }, "unknown option '--display-decimals'.")]
    [InlineData(new[] { "eval", "1 / 3", "--display-decimals" }, "unknown option '--display-decimals'.")]
    [InlineData(new[] { "eval", "1 / 3", "--display-decimals=2" }, "unknown option '--display-decimals=2'.")]
    [InlineData(new[] { "check", "x.kat", "--display-decimals", "2" }, "unknown option '--display-decimals'.")]
    public async Task DisplayDecimalsOption_IsAnUnknownOption_WithNoSpecialHint(string[] args, string expected)
    {
        var result = await Cli.InvokeAsync(args);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal($"katlang: {expected}\nRun 'katlang --help' for usage.", result.TrimmedError);
    }

    [Fact]
    public async Task RootDisplayDecimalsProperty_IsAnOrdinaryProperty_WithNoDisplayEffect()
    {
        // The name has no display meaning: the output is canonical, the property is readable like
        // any other, and a value that the old setting would have rejected fails nothing.
        Assert.Equal("0.3333333333333333333333333333333333\n2.5000",
            (await Cli.InvokeAsync("eval", "DisplayDecimals = 2\n1 / 3, 2.5000")).TrimmedOutput);
        Assert.Equal("2.5\n-1", (await Cli.InvokeAsync("eval", "DisplayDecimals = -1\n2.5, DisplayDecimals")).TrimmedOutput);
        Assert.Equal("2.5", (await Cli.InvokeAsync("eval", "DisplayDecimals = 1 / 0\n2.5")).TrimmedOutput);
    }

    [Fact]
    public async Task Help_DocumentsTheDecimalPlacesOptions()
    {
        var result = await Cli.InvokeAsync("--help");
        var help = result.TrimmedOutput;

        Assert.Equal(Success, result.ExitCode);
        Assert.Contains(
            "katlang run <file|link> [--allow-loading] [--random-seed <integer>]\n"
            + "                          [--min-decimal-places <integer>]\n"
            + "                          [--max-decimal-places <integer>] [--code-link]\n", help);
        Assert.Contains(
            "katlang eval <source> [--allow-loading] [--random-seed <integer>]\n"
            + "                        [--min-decimal-places <integer>]\n"
            + "                        [--max-decimal-places <integer>] [--code-link]\n", help);
        Assert.Contains("katlang check <file|link> [--allow-loading] [--code-link]\n", help + "\n");
        Assert.DoesNotContain("check <file|link> [--allow-loading] [--m", help);

        // The quoted range is KatLang's own, once per option, and the text says what each
        // option is — a minimum that pads and never rounds, a maximum that rounds and never
        // pads, each composed with the program's own by the smaller count (Q-10 D-F), never an
        // override in either direction — never "significant digits".
        Assert.Equal(2, help.Split($"from 0 through {RunOptions.DecimalPlacesLimit}:").Length - 1);
        Assert.Contains("  --min-decimal-places <integer>\n", help);
        Assert.Contains("  --max-decimal-places <integer>\n", help);
        Assert.Contains("It never rounds.", help);
        Assert.Contains("never pads.", help);
        Assert.Contains("MinDecimalPlaces property is a minimum too", help);
        Assert.Contains("A program's own MaxDecimalPlaces", help);
        Assert.Equal(2, help.Split("the smaller count applies.").Length - 1);
        Assert.DoesNotContain("overrides", help);
        Assert.Contains("display only", help);
        Assert.DoesNotContain("significant", help, StringComparison.OrdinalIgnoreCase);

        // The two are independent, the fixed-places idiom is taught, and the conflict is named.
        Assert.Contains("The two options are independent", help);
        Assert.Contains("the same count for a fixed number of places", help);
        Assert.Contains("A minimum above the maximum", help);

        // --random-seed and both decimal-places options are refused by check.
        Assert.Equal(3, help.Split("Not valid for check").Length - 1);

        // The removed option and property are not taught.
        Assert.DoesNotContain("display-decimals", help, StringComparison.OrdinalIgnoreCase);
        Assert.DoesNotContain("DisplayDecimals", help);

        // The layout stays within an 80-column terminal.
        Assert.All(help.Split('\n'), line => Assert.True(line.Length <= 80, $"help line exceeds 80 columns: '{line}'"));
    }

    // ── Process boundary behavior ───────────────────────────────────────────

    [Fact]
    public async Task UnexpectedException_IsSummarizedWithoutAStackTrace()
    {
        var error = new StringWriter();
        var exception = new InvalidOperationException("simulated\r\ninternal failure");

        var exitCode = await CliApplication.RunAsync(
            ["--help"],
            new ThrowingTextWriter(exception),
            error);

        Assert.Equal(Failure, exitCode);
        Assert.Equal("katlang: unexpected error: simulated internal failure", error.ToString().Trim());
        Assert.DoesNotContain(nameof(InvalidOperationException), error.ToString());
        Assert.DoesNotContain(" at ", error.ToString());
    }

    [Fact]
    public async Task RequestedCancellation_IsReportedCleanly()
    {
        using var cancellation = new CancellationTokenSource();
        cancellation.Cancel();
        var output = new StringWriter();
        var error = new StringWriter();

        var exitCode = await CliApplication.RunAsync(
            ["eval", "42"],
            output,
            error,
            cancellationToken: cancellation.Token);

        Assert.Equal(Failure, exitCode);
        Assert.Equal("", output.ToString());
        Assert.Equal("katlang: cancelled.", error.ToString().Trim());
    }

    /// <summary>
    /// The package/product version of the assembly that defines
    /// <paramref name="type"/>. The SDK may append source-revision build
    /// metadata, which is deliberately not part of the package version.
    /// </summary>
    private static string ProductVersionOf(Type type)
    {
        var informational = type.Assembly
            .GetCustomAttribute<AssemblyInformationalVersionAttribute>()
            ?.InformationalVersion;
        if (!string.IsNullOrWhiteSpace(informational))
        {
            var metadata = informational.IndexOf('+');
            return metadata >= 0 ? informational[..metadata] : informational;
        }

        return type.Assembly.GetName().Version!.ToString(3);
    }

    private const string IntendedVersionKey = "IntendedKatLangVersion";

    /// <summary>
    /// The KatLang version this build intends to ship, compiled into THIS
    /// assembly from $(KatLangVersion). Reading it off the test assembly - not
    /// off KatLang.dll - is what makes it an oracle rather than an echo.
    /// </summary>
    private static string IntendedKatLangVersion => ReadIntendedKatLangVersion();

    private static string ReadIntendedKatLangVersion()
    {
        var version = typeof(CliApplicationTests).Assembly
            .GetCustomAttributes<AssemblyMetadataAttribute>()
            .SingleOrDefault(metadata => metadata.Key == IntendedVersionKey)
            ?.Value;

        // Deliberately no literal fallback. An absent or empty value means the
        // build metadata stopped flowing - a dropped KatLangVersion.props
        // import, a renamed property - and substituting a hard-coded number
        // here would silently restore the hand-synchronized version drift this
        // metadata exists to remove.
        if (string.IsNullOrWhiteSpace(version))
        {
            throw new InvalidOperationException(
                $"This test assembly carries no '{IntendedVersionKey}' assembly metadata, so the " +
                "CLI version contract has no build-time expectation to check against. " +
                "KatLang.CLI.Tests.csproj must import KatLangVersion.props and emit " +
                "$(KatLangVersion) as AssemblyMetadata.");
        }

        return version;
    }

    private sealed class ThrowingTextWriter(Exception exception) : StringWriter
    {
        public override void WriteLine(string? value) => throw exception;
    }
}
