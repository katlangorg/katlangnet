using KatLang;

namespace KatLang.Formatting.PublicApi.Tests;

/// <summary>
/// <see cref="KatLangError.InnermostEvalError"/> as a NuGet consumer meets it (owner decision, option 2): this assembly
/// is not a friend of KatLang, so every member used here is public package surface. The property is the ORIGINAL error
/// beneath every <see cref="EvalError.WithContext"/> frame of <see cref="KatLangError.Source"/>, the instance a walk of
/// <see cref="EvalError.WithContext.Inner"/> reaches; <see cref="KatLangError.Source"/> itself for an unwrapped
/// evaluation error, a display-length failure included; and null for a front-end diagnostic. Reading it changes
/// nothing: <see cref="KatLangError.Source"/> keeps every frame with its context and span, and the error's span, code and
/// message stay as they were. The internal suite's <c>ContextFrameTerminalRecordTests</c> pins that a read walks no
/// frame at any depth.
/// </summary>
public sealed class InnermostEvalErrorPublicContractTests
{
    // The refusal of a member declared only in a conditional family's branches, with placeholder names. (Until the
    // removal of the alias reuse reasons on 2026-12-13, owner sub-decision B2, this was the unnamed alias's reuse message.)
    private const string ConditionalMemberMessage =
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.";

    // A member read on a parameter that the argument does not have. The refusal has no position of its own and is nested
    // in the context frames of the call of F and of the member access. (Until the owner decision of 2026-12-12, option B,
    // this test read the refused reuse of an unnamed alias's retained cell, the witness S6, which now returns a value.)
    private const string MissingMember = """
        F(x) = {
          P = x.M
          P + 1
        }
        F(1)
        """;

    // The frames, outermost first: the call of F, and the member access, which the message absorbs.
    private const string NestedMessage =
        "while evaluating call to F: Property 'M' was not found on `x`, and no visible algorithm or property named 'M' "
        + "can be used with `x` as the first argument.";

    [Fact]
    public async Task NestedRefusal_IsTheOriginalRefusalBeneathEveryFrame_OnBothEngineRoutes()
    {
        Assert.Empty(Parser.Parse(MissingMember).Diagnostics);
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(MissingMember)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(MissingMember)).Errors),
        };
        foreach (var error in errors)
        {
            var source = Assert.IsType<EvalError.WithContext>(error.Source);
            var frames = Frames(source);
            Assert.True(frames.Count > 1, "The alias refusal must be nested beneath multiple context frames.");
            var originalContexts = frames.Select(static frame => (frame.ErrorContext, frame.Span)).ToArray();
            var (span, code, message) = (error.Span, error.Code, error.Message);

            var innermost = error.InnermostEvalError;

            // The last frame holds the original refusal instance.
            Assert.Same(frames[^1].Inner, innermost);
            Assert.Same(innermost, error.InnermostEvalError);
            var refusal = Assert.IsType<EvalError.UnknownName>(innermost);
            Assert.Equal(code, refusal.Code);
            Assert.Equal(2, frames.Count);
            Assert.Equal(new CallContext("F"), frames[0].ErrorContext);
            Assert.Equal(new DotCallContext("x", "M"), frames[1].ErrorContext);

            // The refusal has no position of its own; the error is located by Span, which is the outermost frame's.
            Assert.Null(refusal.Span);
            Assert.Equal(new SourceSpan(2, 7, 2, 10), span);
            Assert.Equal(source.Span, span);

            // Source is still the original error: the same frames with their contexts and spans, rendered as before.
            Assert.Same(source, error.Source);
            var currentFrames = Frames(error.Source);
            Assert.Equal(originalContexts, currentFrames.Select(static frame => (frame.ErrorContext, frame.Span)));
            Assert.Equal<EvalError.WithContext>(frames, currentFrames, ReferenceEqualityComparer.Instance);
            Assert.Equal((span, code, message), (error.Span, error.Code, error.Message));
            Assert.Equal(KatLangErrorCode.UnknownName, code);
            Assert.Equal(NestedMessage, message);
            Assert.False(error.IsResourceLimit);

            // Projecting the original error again reaches the same refusal with the same report.
            var reprojected = KatLangError.FromEvalError(source);
            Assert.Same(innermost, reprojected.InnermostEvalError);
            Assert.Equal((span, code, message), (reprojected.Span, reprojected.Code, reprojected.Message));
        }
    }

    [Fact]
    public async Task UnwrappedEvaluationError_IsSourceItself()
    {
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("1 / 0")).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync("1 / 0")).Errors),
        };
        foreach (var error in errors)
        {
            var divide = Assert.IsType<EvalError.DivByZero>(error.Source);
            Assert.Same(divide, error.InnermostEvalError);
            Assert.Equal(new SourceSpan(1, 1, 1, 6), error.Span);
            Assert.Equal(divide.Span, error.Span);
            Assert.Equal(KatLangErrorCode.DivisionByZero, error.Code);
            Assert.Equal(error.Code, divide.Code);
            Assert.Equal("Division by zero", error.Message);
        }

        // A host's own projection of an error without frames returns the object it passed in.
        var mismatch = new EvalError.TypeMismatch("expected a number") { Span = new SourceSpan(2, 3, 2, 4) };
        var projected = KatLangError.FromEvalError(mismatch);
        Assert.Same(mismatch, projected.Source);
        Assert.Same(mismatch, projected.InnermostEvalError);
        Assert.Equal(mismatch.Span, projected.Span);
    }

    [Fact]
    public async Task FrontEndDiagnostic_HasNoEvaluationPayload()
    {
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("1 +")).Errors),
            Assert.Single(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync("1 +")).Errors),
        };
        var diagnostic = Assert.Single(Parser.Parse("1 +").Diagnostics);
        foreach (var error in errors.Append(KatLangError.FromDiagnostic(diagnostic)))
        {
            Assert.Null(error.Source);
            Assert.Null(error.InnermostEvalError);
            Assert.Equal(KatLangErrorCode.UnexpectedToken, error.Code);
            Assert.NotNull(error.Span);
            Assert.Equal(diagnostic.Span, error.Span);
            Assert.Equal(diagnostic.Message, error.Message);
            Assert.False(error.IsResourceLimit);
        }
    }

    [Fact]
    public void DisplayLengthFailure_ExposesItsLimitPayload()
    {
        var run = Assert.IsType<RunResult.Success>(KatLangEngine.Run(
            "12345", new RunOptions { EvaluationLimits = new EvaluationLimits { MaxDisplayLength = 4 } }));

        // The run's own display limit, and a lower limit for one formatter rendering.
        foreach (var (rendering, limit) in new[]
        {
            (run.RenderDisplay(), 4),
            (OutputFormatters.Exact.RenderDisplay(run, new OutputFormattingOptions { MaxDisplayLength = 3 }), 3),
        })
        {
            Assert.True(rendering.LimitExceeded);
            var error = rendering.LimitError;
            var payload = Assert.IsType<EvalError.DisplayLengthLimitExceeded>(error.InnermostEvalError);
            Assert.Same(error.Source, payload);
            Assert.Equal(limit, payload.Limit);
            Assert.Equal(KatLangErrorCode.DisplayLengthLimitExceeded, error.Code);
            Assert.Equal(error.Code, payload.Code);
            Assert.True(error.IsResourceLimit);
            Assert.Null(error.Span);
            Assert.Equal($"Display output limit of {limit} UTF-16 code units was exceeded", error.Message);
        }
    }

    [Fact]
    public void HostBuiltChains_ResolveToTheInstanceTheyWrap_AtAnyDepth()
    {
        var refusal = new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm);
        var at = new SourceSpan(1, 1, 1, 2);
        foreach (var depth in new[] { 1, 3, 100_000 })
        {
            var chain = new EvalError.WithContext(new CallContext("F0"), refusal) { Span = at };
            for (var level = 1; level < depth; level++)
                chain = new EvalError.WithContext(new CallContext("F" + level), chain) { Span = at };

            var error = KatLangError.FromEvalError(chain);
            Assert.Same(refusal, error.InnermostEvalError);
            Assert.Same(chain, error.Source);
            Assert.Equal(at, error.Span);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.EndsWith(ConditionalMemberMessage, error.Message, StringComparison.Ordinal);

            // A copy of the outermost frame at another span wraps the same instance; the error moves with the copy.
            var moved = KatLangError.FromEvalError(chain with { Span = new SourceSpan(9, 1, 9, 2) });
            Assert.Same(refusal, moved.InnermostEvalError);
            Assert.Equal(new SourceSpan(9, 1, 9, 2), moved.Span);
        }
    }

    private static List<EvalError.WithContext> Frames(EvalError? error)
    {
        var frames = new List<EvalError.WithContext>();
        for (; error is EvalError.WithContext frame; error = frame.Inner)
            frames.Add(frame);
        return frames;
    }
}
