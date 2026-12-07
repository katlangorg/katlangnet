using KatLang;

namespace KatLang.Formatting.PublicApi.Tests;

/// <summary>
/// The reason of a <see cref="EvalError.LocalOnlyProperty"/> refusal as a NuGet consumer meets it (owner decisions of
/// 2026-12-04 and 2026-12-07, ledger R-1): this assembly is not a friend of KatLang, so every member used here is public
/// package surface. The refused reuse of a retained alias with no property of its own (an inline alias block) keeps the
/// code <see cref="KatLangErrorCode.LocalOnlyProperty"/> and its earlier fields, Lean's placeholders, and carries
/// <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>; that of a named alias carries its actual name and declared
/// exposure and <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/>. A host can copy the error or rebuild it from its
/// public fields and keep the distinction; an error built from the earlier fields alone never receives either reason.
/// </summary>
public sealed class LocalOnlyReasonPublicContractTests
{
    // The witness S6 (the internal suite's HP-29a): the root row establishes the cell of the inline block
    // `{ y.M }`, which reads F's `y`; F's exported `P` then reuses that cell inside F's call and is refused.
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

    private const string ConditionalMessage =
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.";

    [Fact]
    public async Task UnnamedAliasReuse_CarriesItsReasonUnderTheLocalOnlyPropertyCode_OnBothEngineRoutes()
    {
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(UnnamedAliasReuse)).Errors),
        };
        foreach (var error in errors)
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(new SourceSpan(4, 7, 4, 21), error.Span);
            Assert.EndsWith(UnnamedAliasMessage, error.Message, StringComparison.Ordinal);
            var refusal = Innermost(error);
            Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, refusal.Reason);
            Assert.Equal(("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
            Assert.Null(refusal.RequiredParameters);
            Assert.Contains("Reason = UnnamedAliasReuse", refusal.ToString(), StringComparison.Ordinal);
        }
    }

    [Fact]
    public void CopiesAndReconstructionsFromPublicFields_KeepTheDistinction()
    {
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors);
        var refusal = Innermost(error);

        // A copy keeps every field, the reason included.
        var copy = refusal with { };
        Assert.Equal(refusal, copy);
        Assert.Equal(refusal.GetHashCode(), copy.GetHashCode());
        Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, copy.Reason);
        Assert.Equal(UnnamedAliasMessage, KatLangError.FromEvalError(copy).Message);

        // Rebuilt from its public fields, then wrapped again in its public context frames, the error is the same.
        var rebuilt = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
            Reason = refusal.Reason,
        };
        Assert.Equal(refusal, rebuilt);
        var reconstructed = KatLangError.FromEvalError(Rewrap(error.Source!, rebuilt));
        Assert.Equal((error.Code, error.Message, error.Span), (reconstructed.Code, reconstructed.Message, reconstructed.Span));
        Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, Innermost(reconstructed).Reason);
    }

    [Fact]
    public void TheEarlierFieldsAlone_NeverReceiveTheUnnamedAliasReason()
    {
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors);
        var refusal = Innermost(error);

        // An older caller that knows only the earlier fields: the placeholder names and exposure select nothing.
        var legacy = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
        };
        Assert.Equal(LocalOnlyPropertyReason.Exposure, legacy.Reason);
        Assert.NotEqual(refusal, legacy);
        var rendered = KatLangError.FromEvalError(Rewrap(error.Source!, legacy));
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, rendered.Code);
        Assert.EndsWith(ConditionalMessage, rendered.Message, StringComparison.Ordinal);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, Innermost(rendered).Reason);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, (refusal with { Reason = default }).Reason);
    }

    [Fact]
    public async Task HostBuiltConditionalMember_WithTheSameEarlierFields_KeepsTheExposureReason()
    {
        // A conditional family named `an enclosing call` whose branch declares `alias`: its refusal has the description,
        // name and exposure of the unnamed alias's placeholders, and no required names.
        var branch = new Algorithm.User(null, [], [], [new Property("alias", new Algorithm.User(null, [], [], [], new[] { (Expr)new Expr.Num(1) }))],
            new[] { (Expr)new Expr.Num(0) });
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), branch)]);
        var root = new Algorithm.User(null, [], [], [new Property("an enclosing call", family)],
            new[] { (Expr)new Expr.DotCall(new Expr.Resolve("an enclosing call"), "alias") });
        var program = new Expr.AlgorithmExpr(root);
        var unnamed = Innermost(Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors));

        foreach (var result in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
        {
            Assert.True(result.IsError);
            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(ConditionalMessage, error.Message);
            var member = Innermost(error);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, member.Reason);
            Assert.Equal(
                (unnamed.ObjectDesc, unnamed.PropertyName, unnamed.Exposure, unnamed.RequiredParameters),
                (member.ObjectDesc, member.PropertyName, member.Exposure, member.RequiredParameters));
            Assert.NotEqual(unnamed, member with { Span = unnamed.Span });
        }
    }

    [Fact]
    public void ExportedAliasRefusalControl_IsExplainedByItsExposure()
    {
        // A refusal a host builds for a named exported alias without a reason keeps the exposure reason and the
        // explanation of its exported exposure.
        var exported = new EvalError.LocalOnlyProperty("an enclosing call", "A", PropertyExposure.Exported) { RequiredParameters = [] };
        Assert.Equal(LocalOnlyPropertyReason.Exposure, exported.Reason);
        Assert.Equal(
            "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.",
            KatLangError.FromEvalError(exported).Message);
    }

    // WC4 of the receiver-head replay (owner decision of 2026-12-07): the exported root alias `A = B(0).Algorithm`
    // retains a binding that read `F(1)`'s `y` through the returned callable; `B(1)` then demands the exported `P`, whose
    // reuse of `A` is refused.
    private const string NamedAliasReuse = """
        Cap(meta r) = r
        Hold(v) = {
          G(x) = if(x == 0, [v], Cap(v).Arguments.count)
          Cap(G(0))
        }
        F(y) = {
          Box = { public Mk(k) = if(true, k + 1, y + 0) }
          P = A(0)
          Q = P[0]
          Sel(k) = if(k == 0, Hold(Box.Mk(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        B(7), A(0), A(1), B(1), B(2)
        """;

    private const string NamedAliasMessage =
        "Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.";

    [Fact]
    public async Task NamedAliasReuse_CarriesItsReasonNameAndDeclaredExposure_OnBothEngineRoutes()
    {
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(NamedAliasReuse)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(NamedAliasReuse)).Errors),
        };
        foreach (var error in errors)
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(new SourceSpan(8, 7, 8, 8), error.Span);
            Assert.EndsWith(NamedAliasMessage, error.Message, StringComparison.Ordinal);
            var refusal = Innermost(error);
            Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, refusal.Reason);
            Assert.Equal(("an enclosing call", "A", PropertyExposure.Exported),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
            Assert.Empty(refusal.RequiredParameters!);
            Assert.Contains("Reason = NamedAliasReuse", refusal.ToString(), StringComparison.Ordinal);
            Assert.Equal(2, (int)refusal.Reason);
        }
    }

    [Fact]
    public void NamedAliasReuse_CopiesAndReconstructionsKeepTheReason_TheEarlierFieldsAloneDoNot()
    {
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(NamedAliasReuse)).Errors);
        var refusal = Innermost(error);

        var copy = refusal with { };
        Assert.Equal(refusal, copy);
        Assert.Equal(refusal.GetHashCode(), copy.GetHashCode());
        Assert.Equal(NamedAliasMessage, KatLangError.FromEvalError(copy).Message);

        // Rebuilt from its public fields, then wrapped again in its public context frames, the error is the same.
        var rebuilt = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
            Reason = refusal.Reason,
        };
        Assert.Equal(refusal, rebuilt);
        var reconstructed = KatLangError.FromEvalError(Rewrap(error.Source!, rebuilt));
        Assert.Equal((error.Code, error.Message, error.Span), (reconstructed.Code, reconstructed.Message, reconstructed.Span));
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, Innermost(reconstructed).Reason);

        // Without the reason, the same fields are a refusal its exposure explains: nothing derives the reason.
        var legacy = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
        };
        Assert.Equal(LocalOnlyPropertyReason.Exposure, legacy.Reason);
        Assert.NotEqual(refusal, legacy);
        var rendered = KatLangError.FromEvalError(Rewrap(error.Source!, legacy));
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, rendered.Code);
        Assert.EndsWith(
            "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.",
            rendered.Message, StringComparison.Ordinal);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, Innermost(rendered).Reason);

        // The unnamed alias's refusal keeps its own reason: the two alias reasons never stand for each other.
        var unnamed = Innermost(Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors));
        Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, unnamed.Reason);
        Assert.NotEqual(refusal, refusal with { Reason = LocalOnlyPropertyReason.UnnamedAliasReuse });
    }

    // A host reads the payload through public members only: the context frames' Inner, down to the refusal.
    private static EvalError.LocalOnlyProperty Innermost(KatLangError error)
    {
        var source = Assert.IsAssignableFrom<EvalError>(error.Source);
        while (source is EvalError.WithContext context)
            source = context.Inner;
        return Assert.IsType<EvalError.LocalOnlyProperty>(source);
    }

    // Rebuilds the public context frames of `chain` around `innermost`, outermost frame first.
    private static EvalError Rewrap(EvalError chain, EvalError innermost)
    {
        var frames = new List<EvalError.WithContext>();
        for (var error = chain; error is EvalError.WithContext context; error = context.Inner)
            frames.Add(context);
        var rebuilt = innermost;
        for (var index = frames.Count - 1; index >= 0; index--)
            rebuilt = new EvalError.WithContext(frames[index].ErrorContext, rebuilt) { Span = frames[index].Span };
        return rebuilt;
    }
}
