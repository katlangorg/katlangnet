namespace KatLang.Tests;

/// <summary>
/// The messages of local-only refusals that the exposure explains. Until the owner decision of 2026-12-12 (option B
/// with B1 (ii)) this class also pinned the refusals of retained alias cells' reuse — their two alias reasons, payloads,
/// frames and messages — and the detached reads of WC1 and HP-29b. Since that decision an exported calculation inherits
/// nothing from its reader and no retained cell's reuse is judged, so the evaluator gives neither reason; those pins were
/// retired, and both reasons were removed from the public API on 2026-12-13 (owner sub-decision B2). These pins also stand
/// for the public-surface class <c>LocalOnlyReasonPublicContractTests</c>, removed with the reasons.
/// </summary>
public class RetainedCellReuseMessageTests
{
    [Fact]
    public void ConditionalBranchMemberRefusal_KeepsItsConditionalExplanation()
    {
        const string source = """
            Outer(0) = {
              Inner = 1
              0
            }
            Outer(x) = {
              Inner = x + 1
              x
            }
            Outer.Inner
            """;
        const string message =
            "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.";

        // `Inner` is declared only inside clause branches, so the read can never pass: the public run refuses it before
        // it runs (owner decision of 2026-12-11, question 1 (a)), with the evaluator's message at the same span.
        var refused = Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, refused.Code);
        Assert.Equal(new SourceSpan(9, 1, 9, 12), refused.Span);
        Assert.Equal(message, refused.Message);

        // The tree, as a host hands it to the evaluator, keeps the evaluator's refusal and its fields.
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(source).Root));
        Assert.False(result.IsOk);
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(9, 1, 9, 12), error.Span);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
        Assert.Equal(new EvalError.LocalOnlyProperty("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm), refusal);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
        Assert.Equal(message, error.Message);
    }

    /// <summary>
    /// A host-built conditional member whose refusal has exactly the fields the S6 refusal of an unnamed alias's reuse
    /// had (HP-29a until 2026-12-12): the same description, name and exposure and no required names. Its refusal keeps
    /// the exposure reason and the conditional explanation on both public evaluator routes. The tree is the host-parent
    /// differential corpus's HP-29c, compared with Lean there.
    /// </summary>
    [Fact]
    public async Task HostConditionalMember_WithTheAliasPlaceholderFields_KeepsTheExposureReason()
    {
        var program = HostParentDifferentialCorpus.ConditionalMemberWithTheUnnamedAliasFields();
        var results = new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) };
        foreach (var result in results)
        {
            Assert.True(result.IsError);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
            Assert.Equal(new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm), refusal);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
            Assert.Null(refusal.RequiredParameters);

            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(
                "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.",
                error.Message);
        }
    }

    /// <summary>
    /// A refusal with the default reason is explained by its exposure, whatever its names: the conditional explanation,
    /// the captured-parameter explanation with or without the required names, and the text an exported exposure renders.
    /// An error built from these fields alone has that reason, and a copy keeps it.
    /// </summary>
    [Theory]
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, null,
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm, null,
        "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, null,
        "Property 'A' on `an enclosing call` is local-only because it depends on parameter(s) owned by the enclosing algorithm.")]
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, "",
        "Property 'A' on `an enclosing call` is local-only because it depends on parameter(s) owned by the enclosing algorithm.")]
    [InlineData("Box", "Mk", PropertyExposure.LocalOnlyCapturedAncestorParameters, "y",
        "Property 'Mk' on `Box` is local-only because it depends on parameter 'y', and a required owner activation is unavailable in this lexical context.")]
    [InlineData("an enclosing call", "A", PropertyExposure.Exported, "",
        "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.")]
    public void ExposureReason_ExplainsALocalOnlyRefusalByItsExposure(
        string objectDesc, string propertyName, PropertyExposure exposure, string? requiredNames, string expected)
    {
        var refusal = new EvalError.LocalOnlyProperty(objectDesc, propertyName, exposure)
        {
            RequiredParameters = requiredNames is null ? null : requiredNames.Split(',', StringSplitOptions.RemoveEmptyEntries),
        };

        Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, (refusal with { }).Reason);
        Assert.Equal(expected, KatLangError.FromEvalError(refusal).Message);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, KatLangError.FromEvalError(refusal).Code);
    }
}
