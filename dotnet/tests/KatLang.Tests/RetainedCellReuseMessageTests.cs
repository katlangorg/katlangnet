namespace KatLang.Tests;

public class RetainedCellReuseMessageTests
{
    private const string SelectorFrames =
        "while evaluating call to B: while evaluating call to if: while evaluating call to if: ";

    // The exported property of `F` whose detached evaluation is refused names itself above the refusal
    // (Evaluator.FrameDetachedInputRefusal; C# diagnostics only, Option 1 of 2026-12-09): the reader `P` of a reuse.
    private const string ReaderFrame = "while evaluating property P: ";

    // Both controls change just this pair of calls in the output of the published W fixture.
    private static string WitnessWithCalls(string calls)
    {
        var path = Path.Combine(RepoRoot.Find(), "docs/design/experiments/receiver-head/witness.kat");
        var witness = File.ReadAllText(path);
        const string original = "B(1), A(1)";
        Assert.Contains(original, witness, StringComparison.Ordinal);
        return witness.Replace(original, calls, StringComparison.Ordinal);
    }

    // WC4 of the receiver-head replay: the root alias `A = B(0).Algorithm` is exported, and its retained binding read
    // `F(1)`'s `y` through the returned callable before `B(1)` demands the exported `P`, which reuses `A`.
    private static readonly SourceSpan ExportedAliasReuseSpan = new(8, 7, 8, 8);

    private const string ExportedAliasReuseText =
        "Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.";

    private const string ExportedAliasReuseMessage = SelectorFrames + ReaderFrame + ExportedAliasReuseText;

    // The refusal names the alias's actual name and declared exposure, and its own reason says why the reuse is refused
    // (owner decision of 2026-12-07): the exported exposure does not.
    private static readonly EvalError.LocalOnlyProperty ExportedAliasReusePayload =
        new("an enclosing call", "A", PropertyExposure.Exported)
        {
            Span = ExportedAliasReuseSpan,
            RequiredParameters = [],
            Reason = LocalOnlyPropertyReason.NamedAliasReuse,
        };

    private static string ExportedAliasReuse => WitnessWithCalls("A(1), B(1)");

    [Fact]
    public async Task ExportedAliasReuse_CarriesTheNamedAliasReason_OnEveryPublicRoute()
    {
        var wc4 = ExportedAliasReuse;
        var parsed = SourceProvenance.ParseValid(wc4);
        Assert.Equal(PropertyExposure.Exported, Assert.Single(parsed.Root.Properties, p => p.Name == "A").Exposure);
        var evaluated = parsed.Evaluate();
        var evaluatedAsync = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
        Assert.True(evaluated.IsError);
        Assert.True(evaluatedAsync.IsError);
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(wc4)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(wc4)).Errors),
            KatLangError.FromEvalError(evaluated.Error),
            KatLangError.FromEvalError(evaluatedAsync.Error),
        };
        foreach (var error in errors)
        {
            // The broad code is unchanged, so a host that classifies by code alone still handles this refusal.
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.False(error.IsResourceLimit);
            Assert.Equal(ExportedAliasReuseSpan, error.Span);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(ExportedAliasReusePayload, refusal);
            Assert.Equal(ExportedAliasReusePayload.GetHashCode(), refusal.GetHashCode());
            Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, refusal.Reason);
            Assert.Equal(ExportedAliasReuseMessage, error.Message);
        }
    }

    [Fact]
    public async Task LocalOnlyMemberRefusal_IsAnAccessRefusal_WithTheExposureReason()
    {
        // WC1: direct access to the local-only `Box.Mk` outside `F(1)`. It is no reuse of an alias's binding, so its
        // exposure explains it. The exported `Q`, whose detached evaluation demanded the access, names itself.
        var wc1 = WitnessWithCalls("B(1), A(0)");
        var runs = new[] { KatLangEngine.Run(wc1), await KatLangEngine.RunAsync(wc1) };
        foreach (var run in runs)
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(new SourceSpan(10, 28, 10, 37), error.Span);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(("Box", "Mk", PropertyExposure.LocalOnlyCapturedAncestorParameters, LocalOnlyPropertyReason.Exposure),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure, refusal.Reason));
            Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
            Assert.Equal(
                SelectorFrames + "while evaluating call to if: while evaluating property Q: Property 'Mk' on `Box` is local-only because it depends on parameter 'y', "
                + "and a required owner activation is unavailable in this lexical context.",
                error.Message);
        }
    }

    private const string LocalOnlyAliasReuseMessage =
        "Cannot reuse the binding of local-only alias 'A' here because it depends on an input from an enclosing call.";

    [Fact]
    public async Task LocalOnlyAliasReuse_CarriesTheNamedAliasReason_WithItsDeclaredExposure()
    {
        // HP-19a refuses reuse at the same site as WC4. Here the alias itself captures y, so its declared exposure is
        // local-only with the required name; the reason, not that exposure, explains the refusal.
        var fixture = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-19a");
        var results = new[] { Evaluator.Run(fixture.Program), await Evaluator.RunAsync(fixture.Program) };
        foreach (var result in results)
        {
            Assert.True(result.IsError);
            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, LocalOnlyPropertyReason.NamedAliasReuse),
                (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure, refusal.Reason));
            Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
            Assert.EndsWith(LocalOnlyAliasReuseMessage, error.Message, StringComparison.Ordinal);
            Assert.DoesNotContain("is local-only because", error.Message, StringComparison.Ordinal);
        }
    }

    /// <summary>
    /// A named alias's refusal keeps its reason through context frames, a copy and a reconstruction from its public
    /// fields; the same fields without the reason are a refusal its exposure explains, so nothing derives the reason from
    /// the alias's name, its exposure or the description.
    /// </summary>
    [Fact]
    public void NamedAliasRefusal_KeepsItsReasonThroughWrappingCopiesAndReconstruction_AndLegacyFieldsDoNot()
    {
        var evaluated = SourceProvenance.ParseValid(ExportedAliasReuse).Evaluate();
        Assert.True(evaluated.IsError);
        Assert.IsType<EvalError.WithContext>(evaluated.Error);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(evaluated.Error.UnwrapContext());
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, refusal.Reason);

        // Wrapped in one more frame, the reason and the message are the refusal's.
        var wrapped = KatLangError.FromEvalError(new EvalError.WithContext("an outer frame", evaluated.Error));
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, Assert.IsType<EvalError.LocalOnlyProperty>(wrapped.Source!.UnwrapContext()).Reason);
        Assert.EndsWith(ReaderFrame + ExportedAliasReuseText, wrapped.Message, StringComparison.Ordinal);

        var copy = refusal with { };
        Assert.Equal(refusal, copy);
        Assert.Equal(LocalOnlyPropertyReason.NamedAliasReuse, copy.Reason);

        var rebuilt = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
            Reason = refusal.Reason,
        };
        Assert.Equal(refusal, rebuilt);
        Assert.Equal(KatLangError.FromEvalError(refusal).Message, KatLangError.FromEvalError(rebuilt).Message);

        var legacy = new EvalError.LocalOnlyProperty(refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure)
        {
            Span = refusal.Span,
            RequiredParameters = refusal.RequiredParameters,
        };
        Assert.Equal(LocalOnlyPropertyReason.Exposure, legacy.Reason);
        Assert.NotEqual(refusal, legacy);
        Assert.Equal(refusal, legacy with { Reason = LocalOnlyPropertyReason.NamedAliasReuse });
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, KatLangError.FromEvalError(legacy).Code);
        Assert.Equal(
            "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.",
            KatLangError.FromEvalError(legacy).Message);

        // The two alias reasons are distinct from each other and from the default, field for field.
        var unnamed = UnnamedAliasRefusal();
        Assert.NotEqual(refusal, refusal with { Reason = LocalOnlyPropertyReason.UnnamedAliasReuse });
        Assert.NotEqual(unnamed, unnamed with { Reason = LocalOnlyPropertyReason.NamedAliasReuse });
    }

    // The block `{ y.M }` is an alias with no property of its own. `Wrap` returns a call reference whose callee
    // is that block, and `X.Algorithm` projects it. The root row first establishes the block's cell, which reads
    // `F`'s `y`. `B(1)` then reads the exported `P` inside `F`'s call, and `P` reuses that cell. The source is the
    // host-parent differential corpus's HP-29a, whose generated guards compare both engines' outcome on it.
    private const string UnnamedAliasReuse = HostParentDifferentialCorpus.UnnamedAliasReuse;

    private static readonly SourceSpan UnnamedAliasReuseSpan = new(4, 7, 4, 21);

    private const string UnnamedAliasReuseMessage = SelectorFrames + ReaderFrame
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
    /// reason alone selects an alias's explanation: the unnamed alias's renders only the description, the named alias's
    /// its name and declared exposure; without a reason the exposure decides, as for any other refusal.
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
    // The named alias's reason renders the copy's name and the declared exposure, exported or local-only, whatever the
    // required names; its explanation is the failed reuse, never the exposure's.
    [InlineData("an enclosing call", "A", PropertyExposure.Exported, true, LocalOnlyPropertyReason.NamedAliasReuse,
        "Cannot reuse the binding of exported alias 'A' here because it depends on an input from an enclosing call.")]
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, true, LocalOnlyPropertyReason.NamedAliasReuse,
        "Cannot reuse the binding of local-only alias 'A' here because it depends on an input from an enclosing call.")]
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, false, LocalOnlyPropertyReason.NamedAliasReuse,
        "Cannot reuse the binding of local-only alias 'A' here because it depends on an input from an enclosing call.")]
    [InlineData("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm, false, LocalOnlyPropertyReason.NamedAliasReuse,
        "Cannot reuse the binding of local-only alias 'Inner' here because it depends on an input from Outer.")]
    // Without the reason the same local-only fields are an access refusal its exposure explains.
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters, false, LocalOnlyPropertyReason.Exposure,
        "Property 'A' on `an enclosing call` is local-only because it depends on parameter(s) owned by the enclosing algorithm.")]
    public void CopyOfAliasReuseRefusal_UsesTheMessageForItsCurrentPayload(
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
