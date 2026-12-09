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
    // The witness S6 of LocalOnlyReasonPublicContractTests (the internal suite's HP-29a): F's exported `P` reuses the
    // retained cell of the inline block `{ y.M }`, which read F's `y`. The refusal is nested in the context frames of
    // the calls that demanded `P`.
    private const string UnnamedAliasReuse = """
        Cap(meta r) = r
        Wrap(g) = Cap(g(0))
        F(y) = {
          P = X.Algorithm(5)
          Sel(k) = if(k == 0, Wrap({ y.M }), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F({ M(k) = k + 1 }).Algorithm
        X = B(0)
        B(7), X.Algorithm(0), B(1)
        """;

    private const string UnnamedAliasMessage =
        "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.";

    // The frames, outermost first: the row's call, the two selections, and the exported property P of F, whose
    // detached evaluation is the refused reader and names itself.
    private const string NestedAliasMessage =
        "while evaluating call to B: while evaluating call to if: while evaluating call to if: "
        + "while evaluating property P: " + UnnamedAliasMessage;

    [Fact]
    public async Task NestedAliasRefusal_IsTheOriginalRefusalBeneathEveryFrame_OnBothEngineRoutes()
    {
        Assert.Empty(Parser.Parse(UnnamedAliasReuse).Diagnostics);
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(UnnamedAliasReuse)).Errors),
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
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(innermost);
            Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, refusal.Reason);
            Assert.Equal(("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
            Assert.Null(refusal.RequiredParameters);
            Assert.Equal(code, refusal.Code);

            // The refusal has no position of its own; the error is located by Span, which is the outermost frame's.
            Assert.Null(refusal.Span);
            Assert.Equal(new SourceSpan(4, 7, 4, 21), span);
            Assert.Equal(source.Span, span);

            // Source is still the original error: the same frames with their contexts and spans, rendered as before.
            Assert.Same(source, error.Source);
            var currentFrames = Frames(error.Source);
            Assert.Equal(originalContexts, currentFrames.Select(static frame => (frame.ErrorContext, frame.Span)));
            Assert.Equal<EvalError.WithContext>(frames, currentFrames, ReferenceEqualityComparer.Instance);
            Assert.Equal((span, code, message), (error.Span, error.Code, error.Message));
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, code);
            Assert.Equal(NestedAliasMessage, message);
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
        var refusal = new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm)
        {
            Reason = LocalOnlyPropertyReason.UnnamedAliasReuse,
        };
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
            Assert.EndsWith(UnnamedAliasMessage, error.Message, StringComparison.Ordinal);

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
