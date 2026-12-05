namespace KatLang.Tests;

public class RetainedCellReuseMessageTests
{
    private const string SelectorFrames =
        "while evaluating call to B: while evaluating call to if: while evaluating call to if: ";

    // Both controls change just this pair of calls in the output of the published W fixture.
    private static string WitnessWithCalls(string calls)
    {
        var path = Path.Combine(RepoRoot.Find(), "docs/design/experiments/receiver-head/witness.kat");
        var witness = File.ReadAllText(path);
        const string original = "B(1), A(1)";
        Assert.Contains(original, witness, StringComparison.Ordinal);
        return witness.Replace(original, calls, StringComparison.Ordinal);
    }

    [Fact]
    public async Task ExportedAliasReuse_StatesWhyTheReuseIsRefused_WithoutCallingTheAliasLocalOnly()
    {
        var wc4 = WitnessWithCalls("A(1), B(1)");
        var span = new SourceSpan(8, 7, 8, 8);
        var expectedPayload = new EvalError.LocalOnlyProperty("an enclosing call", "A", PropertyExposure.Exported)
        {
            Span = span,
            RequiredParameters = [],
        };
        const string expectedMessage = SelectorFrames
            + "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.";

        var results = new[] { KatLangEngine.Run(wc4), await KatLangEngine.RunAsync(wc4) };
        foreach (var run in results)
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(span, error.Span);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(expectedPayload, refusal);
            // A named alias's refusal is explained by its exposure: the unnamed alias's reason is not assigned to it.
            Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
            Assert.Equal(expectedMessage, error.Message);
        }
    }

    [Fact]
    public void LocalOnlyMemberRefusal_KeepsItsLocalOnlyExplanation()
    {
        var wc1 = WitnessWithCalls("B(1), A(0)");
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(wc1)).Errors);

        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(10, 28, 10, 37), error.Span);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
        Assert.Equal(("Box", "Mk", PropertyExposure.LocalOnlyCapturedAncestorParameters, LocalOnlyPropertyReason.Exposure),
            (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure, refusal.Reason));
        Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
        Assert.Equal(
            SelectorFrames + "while evaluating call to if: Property 'Mk' on `Box` is local-only because it depends on parameter 'y', "
            + "and a required owner activation is unavailable in this lexical context.",
            error.Message);
    }

    [Fact]
    public void LocalOnlyAliasReuse_KeepsItsLocalOnlyExplanation()
    {
        // HP-19a refuses reuse at the same site as WC4. Here the alias itself captures y.
        var fixture = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-19a");
        var result = Evaluator.Run(fixture.Program);

        Assert.True(result.IsError);
        var error = KatLangError.FromEvalError(result.Error);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
        Assert.Equal(("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, LocalOnlyPropertyReason.Exposure),
            (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure, refusal.Reason));
        Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
        Assert.EndsWith(
            "Property 'A' on `an enclosing call` is local-only because it depends on parameter 'y', "
            + "and a required owner activation is unavailable in this lexical context.",
            error.Message,
            StringComparison.Ordinal);
    }

    // The block `{ y.M }` is an alias with no property of its own. `Wrap` returns a call reference whose callee
    // is that block, and `X.Algorithm` projects it. The root row first establishes the block's cell, which reads
    // `F`'s `y`. `B(1)` then reads the exported `P` inside `F`'s call, and `P` reuses that cell. The source is the
    // host-parent differential corpus's HP-29a, whose generated guards compare both engines' outcome on it.
    private const string UnnamedAliasReuse = HostParentDifferentialCorpus.UnnamedAliasReuse;

    private static readonly SourceSpan UnnamedAliasReuseSpan = new(4, 7, 4, 21);

    private const string UnnamedAliasReuseMessage = SelectorFrames
        + "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.";

    // Lean's placeholders (`aliasReuseRefusal`): the alias has no name, exposure or required names to report. The
    // refusal's own reason, set where the reuse is refused, says so (owner decision of 2026-12-04).
    private static readonly EvalError.LocalOnlyProperty UnnamedAliasReusePayload =
        new("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm)
        {
            Reason = LocalOnlyPropertyReason.UnnamedAliasReuse,
        };

    private static EvalError.LocalOnlyProperty UnnamedAliasRefusal()
    {
        var evaluated = SourceProvenance.ParseValid(UnnamedAliasReuse).Evaluate();
        Assert.True(evaluated.IsError);
        return Assert.IsType<EvalError.LocalOnlyProperty>(evaluated.Error.UnwrapContext());
    }

    [Fact]
    public async Task UnnamedAliasReuse_FromOrdinarySource_CarriesItsReasonOnEveryPublicRoute()
    {
        var parsed = SourceProvenance.ParseValid(UnnamedAliasReuse);
        var enclosing = Assert.IsType<Algorithm.User>(Assert.Single(parsed.Root.Properties, p => p.Name == "F").Value);
        Assert.Equal(PropertyExposure.Exported, Assert.Single(enclosing.Properties, p => p.Name == "P").Exposure);
        var evaluated = parsed.Evaluate();
        var evaluatedAsync = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
        Assert.True(evaluated.IsError);
        Assert.True(evaluatedAsync.IsError);
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(UnnamedAliasReuse)).Errors),
            KatLangError.FromEvalError(evaluated.Error),
            KatLangError.FromEvalError(evaluatedAsync.Error),
        };
        foreach (var error in errors)
        {
            // The broad code is unchanged, so a host that classifies by code alone still handles this refusal.
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.False(error.IsResourceLimit);
            Assert.Equal(UnnamedAliasReuseSpan, error.Span);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(UnnamedAliasReusePayload, refusal);
            Assert.Equal(UnnamedAliasReusePayload.GetHashCode(), refusal.GetHashCode());
            Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, refusal.Reason);
            Assert.Null(refusal.RequiredParameters);
            Assert.Equal(UnnamedAliasReuseMessage, error.Message);
        }
    }

    [Fact]
    public async Task UnnamedAliasReuse_WithTheExportedReaderFirst_RefusesItsOwnReadOfY()
    {
        // With `P` first, its own demand establishes the cell, and the read of `y` is refused where it occurs.
        var source = HostParentDifferentialCorpus.UnnamedAliasReaderFirst;
        Assert.NotEqual(UnnamedAliasReuse, source);

        var runs = new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) };
        foreach (var run in runs)
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
            Assert.Equal(new SourceSpan(5, 30, 5, 31), error.Span);
            Assert.Equal("y", Assert.IsType<EvalError.UnknownName>(error.Source!.UnwrapContext()).Name);
        }
    }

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
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);

        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        Assert.Equal(new SourceSpan(9, 1, 9, 12), error.Span);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
        Assert.Equal(new EvalError.LocalOnlyProperty("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm), refusal);
        Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
        Assert.Equal(
            "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            error.Message);
    }

    /// <summary>
    /// A host-built conditional member whose refusal has exactly the fields the S6 refusal had before its reason
    /// existed: the same description, name and exposure and no required names. Its refusal keeps the exposure reason
    /// and the conditional explanation on both public evaluator routes, and differs from the S6 refusal only by the
    /// reason. The tree is the host-parent differential corpus's HP-29c, compared with Lean there.
    /// </summary>
    [Fact]
    public async Task HostConditionalMember_WithTheAliasPlaceholderFields_KeepsTheExposureReason()
    {
        var program = HostParentDifferentialCorpus.ConditionalMemberWithTheUnnamedAliasFields();
        var unnamed = UnnamedAliasRefusal();
        var results = new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) };
        foreach (var result in results)
        {
            Assert.True(result.IsError);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
            Assert.Equal(new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm), refusal);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, refusal.Reason);
            Assert.Null(refusal.RequiredParameters);

            // The earlier public fields collide; the reason does not.
            Assert.Equal(
                (unnamed.ObjectDesc, unnamed.PropertyName, unnamed.Exposure, unnamed.RequiredParameters),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure, refusal.RequiredParameters));
            Assert.NotEqual(unnamed, refusal with { Span = unnamed.Span });
            Assert.Equal(unnamed, refusal with { Span = unnamed.Span, Reason = unnamed.Reason });

            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(
                "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.",
                error.Message);
        }
    }

    /// <summary>
    /// An error built from the earlier fields alone has the exposure reason, whatever its names and exposure: nothing
    /// guesses the unnamed alias's reason from the placeholder names, the conditional exposure or the message.
    /// </summary>
    [Fact]
    public void LegacyFields_NeverAssignTheUnnamedAliasReason()
    {
        var unnamed = UnnamedAliasRefusal();
        var legacy = new EvalError.LocalOnlyProperty(unnamed.ObjectDesc, unnamed.PropertyName, unnamed.Exposure)
        {
            Span = unnamed.Span,
            RequiredParameters = unnamed.RequiredParameters,
        };

        Assert.Equal(LocalOnlyPropertyReason.Exposure, legacy.Reason);
        Assert.NotEqual(unnamed, legacy);
        Assert.Equal(unnamed, legacy with { Reason = LocalOnlyPropertyReason.UnnamedAliasReuse });
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, KatLangError.FromEvalError(legacy).Code);
        Assert.Equal(
            "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            KatLangError.FromEvalError(legacy).Message);
        Assert.Equal(
            "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.",
            KatLangError.FromEvalError(unnamed).Message);
    }

    /// <summary>
    /// A copy keeps every public field, the reason included, and the formatter describes the copy's own fields. The
    /// reason alone selects the unnamed alias's explanation, which renders only the description; without it the
    /// exposure decides, as for any other refusal.
    /// </summary>
    [Theory]
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, false, LocalOnlyPropertyReason.UnnamedAliasReuse,
        "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.")]
    // The placeholders are not facts about a declaration: other names, required names or an exposure do not change it.
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, true, LocalOnlyPropertyReason.UnnamedAliasReuse,
        "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.")]
    [InlineData("Outer", "Inner", PropertyExposure.Exported, false, LocalOnlyPropertyReason.UnnamedAliasReuse,
        "Cannot reuse the binding of an unnamed alias here because it depends on an input from Outer.")]
    // A copy without the reason is a refusal its exposure explains, the placeholder fields included.
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, false, LocalOnlyPropertyReason.Exposure,
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm, false, LocalOnlyPropertyReason.Exposure,
        "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("an enclosing call", "A", PropertyExposure.Exported, true, LocalOnlyPropertyReason.Exposure,
        "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.")]
    public void CopyOfUnnamedAliasRefusal_UsesTheMessageForItsCurrentPayload(
        string objectDesc, string propertyName, PropertyExposure exposure, bool reportsRequiredNames,
        LocalOnlyPropertyReason reason, string expected)
    {
        var original = UnnamedAliasRefusal();
        var refusal = original with
        {
            ObjectDesc = objectDesc,
            PropertyName = propertyName,
            Exposure = exposure,
            RequiredParameters = reportsRequiredNames ? [] : null,
            Reason = reason,
        };

        Assert.Equal(expected, KatLangError.FromEvalError(refusal).Message);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, KatLangError.FromEvalError(refusal).Code);
        Assert.Equal(LocalOnlyPropertyReason.UnnamedAliasReuse, (original with { }).Reason);
    }
}
