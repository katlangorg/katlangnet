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

    // The block `{ y.M }` is an alias with no property of its own. `Wrap` returns a call reference whose callee
    // is that block, and `X.Algorithm` projects it. The root row first establishes the block's cell, which reads
    // `F`'s `y`. `B(1)` then reads the exported `P` inside `F`'s call, and `P` reuses that cell.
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

    [Fact]
    public async Task UnnamedAliasReuse_FromOrdinarySource_StatesWhyTheReuseIsRefused_WithoutAConditionalReason()
    {
        var span = new SourceSpan(4, 7, 4, 21);
        // Lean's placeholders (`aliasReuseRefusal`): the alias has no name, exposure or required names to report.
        var expectedPayload = new EvalError.LocalOnlyProperty("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm);
        const string expectedMessage = SelectorFrames
            + "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.";

        var parsed = SourceProvenance.ParseValid(UnnamedAliasReuse);
        var enclosing = Assert.IsType<Algorithm.User>(Assert.Single(parsed.Root.Properties, p => p.Name == "F").Value);
        Assert.Equal(PropertyExposure.Exported, Assert.Single(enclosing.Properties, p => p.Name == "P").Exposure);
        var evaluated = parsed.Evaluate();
        Assert.True(evaluated.IsError);
        var errors = new[]
        {
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(UnnamedAliasReuse)).Errors),
            Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(UnnamedAliasReuse)).Errors),
            KatLangError.FromEvalError(evaluated.Error),
        };
        foreach (var error in errors)
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(span, error.Span);
            var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext());
            Assert.Equal(expectedPayload, refusal);
            Assert.Equal(expectedPayload.GetHashCode(), refusal.GetHashCode());
            Assert.Null(refusal.RequiredParameters);
            Assert.Equal(expectedMessage, error.Message);
        }
    }

    [Fact]
    public void UnnamedAliasReuse_WithTheExportedReaderFirst_RefusesItsOwnReadOfY()
    {
        // With `P` first, its own demand establishes the cell, and the read of `y` is refused where it occurs.
        var source = UnnamedAliasReuse.Replace("B(7), X.Algorithm(0), B(1)", "B(7), B(1), X.Algorithm(0)", StringComparison.Ordinal);
        Assert.NotEqual(UnnamedAliasReuse, source);

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        Assert.Equal(KatLangErrorCode.UnknownName, error.Code);
        Assert.Equal(new SourceSpan(5, 30, 5, 31), error.Span);
        Assert.Equal("y", Assert.IsType<EvalError.UnknownName>(error.Source!.UnwrapContext()).Name);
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
        Assert.Equal(
            new EvalError.LocalOnlyProperty("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm),
            Assert.IsType<EvalError.LocalOnlyProperty>(error.Source!.UnwrapContext()));
        Assert.Equal(
            "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            error.Message);
    }

    [Fact]
    public void HostConditionalMember_WithTheAliasPlaceholderNames_KeepsItsConditionalExplanation()
    {
        const string familyName = "an enclosing call";
        const string memberName = "alias";
        var value = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var branch = new Algorithm.User(null, [], [], [new Property(memberName, value)], [new Expr.Num(0)]);
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), branch)]);
        var access = new Expr.DotCall(new Expr.Resolve(familyName), memberName);
        var root = new Algorithm.User(null, [], [], [new Property(familyName, family)], [access]);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(root));

        Assert.True(result.IsError);
        var refusal = Assert.IsType<EvalError.LocalOnlyProperty>(result.Error.UnwrapContext());
        Assert.Equal(new EvalError.LocalOnlyProperty(familyName, memberName, PropertyExposure.LocalOnlyConditionalAlgorithm), refusal);
        Assert.Equal(
            "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.",
            KatLangError.FromEvalError(result.Error).Message);
    }

    /// <summary>
    /// Host copies retain the origin of a refusal. A copy can change the public payload, in which
    /// case the formatter must describe the replacement fields.
    /// </summary>
    [Theory]
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, false,
        "Cannot reuse the binding of an unnamed alias here because it depends on an input from an enclosing call.")]
    // A conditional family's branch member is described by its written receiver, whatever the member's name.
    [InlineData("Outer", "Inner", PropertyExposure.LocalOnlyConditionalAlgorithm, false,
        "Property 'Inner' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("Outer", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, false,
        "Property 'alias' on `Outer` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    // An alias's own property reports its required names, even an empty list.
    [InlineData("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm, true,
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("an enclosing call", "A", PropertyExposure.LocalOnlyConditionalAlgorithm, false,
        "Property 'A' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.")]
    [InlineData("an enclosing call", "A", PropertyExposure.Exported, true,
        "Cannot reuse the binding of exported property 'A' here because it depends on an input from an enclosing call.")]
    public void CopyOfUnnamedAliasRefusal_UsesTheMessageForItsCurrentPayload(
        string objectDesc, string propertyName, PropertyExposure exposure, bool reportsRequiredNames, string expected)
    {
        var evaluated = SourceProvenance.ParseValid(UnnamedAliasReuse).Evaluate();
        Assert.True(evaluated.IsError);
        var original = Assert.IsType<EvalError.LocalOnlyProperty>(evaluated.Error.UnwrapContext());
        var refusal = original with
        {
            ObjectDesc = objectDesc,
            PropertyName = propertyName,
            Exposure = exposure,
            RequiredParameters = reportsRequiredNames ? [] : null,
        };

        Assert.Equal(expected, KatLangError.FromEvalError(refusal).Message);
    }
}
