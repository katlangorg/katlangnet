namespace KatLang.Tests;

/// <summary>
/// Diagnostic provenance for a source-based test: which language-processing
/// STAGE produced the outcome a test is asserting.
///
/// <para>
/// Track 12 found a regression test named for an evaluator branch
/// (<c>NotPublicProperty</c>) whose source the PARSER rejected. Its helper built
/// an AST with <c>Parser.Parse(source).Root</c> and evaluated the recovery tree,
/// so the test passed on an unrelated failure and never reached the branch it
/// named. The helper shape — parse, take <c>.Root</c>, discard
/// <c>Diagnostics</c> — is the root cause, and it appears throughout the suite.
/// </para>
///
/// <para>
/// This type makes the stages separately observable so a test cannot assert on
/// stage 3 while stages 1-2 were already invalid:
/// <list type="number">
/// <item>lexer/parser + front-end diagnostics (<see cref="Diagnostics"/>)</item>
/// <item>the elaborated AST actually handed to the evaluator (<see cref="Root"/>)</item>
/// <item>the evaluator outcome (<see cref="Evaluate"/>)</item>
/// </list>
/// </para>
///
/// <para>
/// Use <see cref="ParseValid"/> for ordinary source-language tests — it fails
/// loudly if the front end produced any diagnostic. Use
/// <see cref="ParseAllowingDiagnostics"/> only where malformed source is the
/// point (recovery, fuzzing, editor tooling), which states that intent at the
/// call site instead of hiding it in a shared helper.
/// </para>
/// </summary>
public sealed record SourceProvenance(string Source, ParseResult Parsed)
{
    public IReadOnlyList<Diagnostic> Diagnostics => Parsed.Diagnostics;

    public bool HasFrontEndErrors => Parsed.HasErrors;

    public Algorithm.User Root => Parsed.Root;

    /// <summary>
    /// Parses and REQUIRES a clean front end. Any parser or elaboration
    /// diagnostic fails the test immediately, naming the diagnostics, so an
    /// evaluator assertion can never stand on a recovery tree.
    /// </summary>
    public static SourceProvenance ParseValid(string source)
    {
        var parsed = Parser.Parse(source);
        RequireCleanFrontEnd(parsed, source);
        return new SourceProvenance(source, parsed);
    }

    /// <summary>
    /// Async analogue of <see cref="ParseValid"/> through the authoritative
    /// asynchronous front end (<see cref="Parser.ParseAsync"/>) — the only
    /// public entry that can elaborate <c>load</c>/<c>open 'url'</c> sources,
    /// whose module downloads may genuinely suspend source processing. Same
    /// contract: any parser or elaboration diagnostic fails the test
    /// immediately. A downloader-configured <paramref name="options"/> also
    /// guards the helper itself, because the synchronous entry points reject
    /// such an options object with <see cref="InvalidOperationException"/>
    /// before parsing — this helper cannot be quietly reimplemented over the
    /// synchronous parser without failing every loading test that uses it.
    /// </summary>
    public static async Task<SourceProvenance> ParseValidAsync(string source, RunOptions? options = null)
    {
        var parsed = await Parser.ParseAsync(source, options);
        RequireCleanFrontEnd(parsed, source);
        return new SourceProvenance(source, parsed);
    }

    private static void RequireCleanFrontEnd(ParseResult parsed, string source)
    {
        if (parsed.HasErrors)
        {
            Assert.Fail(
                "Source-language test requires a clean front end, but parsing/elaboration reported:"
                + Environment.NewLine
                + string.Join(Environment.NewLine, parsed.Diagnostics.Select(d => "  - " + d.Message.Split('\n')[0]))
                + Environment.NewLine + "Source:" + Environment.NewLine + source);
        }
    }

    /// <summary>
    /// Parses WITHOUT requiring success. For tests whose subject is malformed
    /// source: parser recovery, fuzz corpora, editor tooling, and evaluator
    /// defense against trees the front end would never produce.
    /// </summary>
    public static SourceProvenance ParseAllowingDiagnostics(string source)
        => new(source, Parser.Parse(source));

    /// <summary>
    /// Parses and requires a front end that is clean EXCEPT for never-passing reads (owner decision of 2026-12-09,
    /// Option B): reads through a statically known receiver whose access check can never pass where they are written,
    /// or that select a member declared only inside clause branches (owner decision of 2026-12-11, question 1 (a)),
    /// which the front end refuses with <see cref="DiagnosticCode.LocalOnlyProperty"/> after every other pass. That pass
    /// reads the finished tree and changes nothing in it, so the tree carries the metadata a clean parse would publish.
    /// For tests whose subject is that metadata on a program the front end now refuses before it runs; any other
    /// diagnostic fails the test, as in <see cref="ParseValid"/>.
    /// </summary>
    public static SourceProvenance ParseAllowingNeverPassingReads(string source)
    {
        var parsed = Parser.Parse(source);
        if (parsed.Diagnostics.Any(diagnostic => !IsNeverPassingRead(diagnostic)))
        {
            Assert.Fail(
                "Source-language test allows only never-passing reads, but parsing/elaboration reported:"
                + Environment.NewLine
                + string.Join(Environment.NewLine, parsed.Diagnostics.Select(d => "  - " + d.Message.Split('\n')[0]))
                + Environment.NewLine + "Source:" + Environment.NewLine + source);
        }

        return new SourceProvenance(source, parsed);
    }

    /// <summary>
    /// Async analogue of <see cref="ParseAllowingNeverPassingReads"/> through the authoritative asynchronous front end,
    /// for sources that load modules.
    /// </summary>
    public static async Task<SourceProvenance> ParseAllowingNeverPassingReadsAsync(string source, RunOptions? options = null)
    {
        var parsed = await Parser.ParseAsync(source, options);
        if (parsed.Diagnostics.Any(diagnostic => !IsNeverPassingRead(diagnostic)))
        {
            Assert.Fail(
                "Source-language test allows only never-passing reads, but parsing/elaboration reported:"
                + Environment.NewLine
                + string.Join(Environment.NewLine, parsed.Diagnostics.Select(d => "  - " + d.Message.Split('\n')[0]))
                + Environment.NewLine + "Source:" + Environment.NewLine + source);
        }

        return new SourceProvenance(source, parsed);
    }

    /// <summary>
    /// Whether <paramref name="diagnostic"/> is the front end's refusal of a never-passing read: a member whose requirement no
    /// call can meet where the read is written, or a member declared only inside clause branches.
    /// </summary>
    public static bool IsNeverPassingRead(Diagnostic diagnostic)
        => diagnostic is { Code: DiagnosticCode.LocalOnlyProperty, Severity: DiagnosticSeverity.Error }
           && (diagnostic.Message.EndsWith("can be active where this read is written.", StringComparison.Ordinal)
               || diagnostic.Message.EndsWith(
                   "because properties defined inside conditional algorithms are not publicly visible.", StringComparison.Ordinal));

    /// <summary>
    /// Raw-syntax root for tests that inspect the pre-elaboration tree
    /// (<c>Parser.ParseSyntax</c>, a different result type from
    /// <c>Parser.Parse</c>). Same contract as <see cref="ParseValid"/>: a
    /// syntax-shape test must still prove the parser accepted the source before
    /// the tree is used as evidence. Returns the root directly because the raw
    /// boundary has no elaboration stage to expose separately.
    /// </summary>
    public static Algorithm.User ParseSyntaxValidRoot(string source)
    {
        var parsed = Parser.ParseSyntax(source);
        if (parsed.HasErrors)
        {
            Assert.Fail(
                "Raw-syntax test requires a clean parse, but the parser reported:"
                + Environment.NewLine
                + string.Join(Environment.NewLine, parsed.Diagnostics.Select(d => "  - " + d.Message.Split('\n')[0]))
                + Environment.NewLine + "Source:" + Environment.NewLine + source);
        }

        return parsed.Root;
    }

    /// <summary>
    /// Raw-syntax root WITHOUT requiring a clean parse — for parser tests whose
    /// subject is malformed input and recovery-tree shape.
    /// </summary>
    public static Algorithm.User ParseSyntaxAllowingDiagnosticsRoot(string source)
        => Parser.ParseSyntax(source).Root;

    /// <summary>Evaluates the elaborated AST (stage 3).</summary>
    public EvalResult<Result> Evaluate() => Evaluator.Run(new Expr.AlgorithmExpr(Root));

    /// <summary>The innermost evaluator error, with context frames unwrapped.</summary>
    public EvalError ExpectEvaluationError()
    {
        var result = Evaluate();
        if (!result.IsError)
            Assert.Fail($"Expected an evaluation failure but got: {result.Value}");

        var error = result.Error;
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    /// <summary>
    /// Asserts the innermost evaluator error is <typeparamref name="TError"/>,
    /// which is what makes a test EVALUATOR coverage rather than merely
    /// "something failed somewhere".
    /// </summary>
    public TError ExpectEvaluationError<TError>() where TError : EvalError
    {
        var error = ExpectEvaluationError();
        if (error is not TError typed)
        {
            Assert.Fail(
                $"Expected evaluator error {typeof(TError).Name} but the innermost error was "
                + $"{error.GetType().Name}: {KatLangError.FromEvalError(error).Message.Split('\n')[0]}"
                + Environment.NewLine + "Source:" + Environment.NewLine + Source);
            return null!;
        }

        return typed;
    }

    /// <summary>
    /// Asserts the FRONT END rejected the source, and returns the diagnostics.
    /// The counterpart to <see cref="ExpectEvaluationError{TError}"/>: a test
    /// should say which layer it is testing.
    /// </summary>
    public static IReadOnlyList<Diagnostic> ExpectFrontEndError(string source)
    {
        var parsed = Parser.Parse(source);
        Assert.True(
            parsed.HasErrors,
            $"Expected a parser/elaboration diagnostic, but the front end accepted:{Environment.NewLine}{source}");
        return parsed.Diagnostics;
    }
}
