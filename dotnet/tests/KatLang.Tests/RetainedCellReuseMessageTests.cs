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
            Assert.Equal(expectedPayload, Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext()));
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
        Assert.Equal(("Box", "Mk", PropertyExposure.LocalOnlyCapturedAncestorParameters),
            (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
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
        Assert.Equal(("an enclosing call", "A", PropertyExposure.LocalOnlyCapturedAncestorParameters),
            (refusal.ObjectDesc, refusal.PropertyName, refusal.Exposure));
        Assert.Equal(new[] { "y" }, refusal.RequiredParameters!);
        Assert.EndsWith(
            "Property 'A' on `an enclosing call` is local-only because it depends on parameter 'y', "
            + "and a required owner activation is unavailable in this lexical context.",
            error.Message,
            StringComparison.Ordinal);
    }
}
