using KatLang;

namespace KatLang.Formatting.PublicApi.Tests;

/// <summary>
/// The reason of a <see cref="EvalError.LocalOnlyProperty"/> refusal as a NuGet consumer meets it: this assembly is not a
/// friend of KatLang, so every member used here is public package surface. A refusal's reason is
/// <see cref="LocalOnlyPropertyReason.Exposure"/> unless set, and its exposure explains it. Until the owner decision of
/// 2026-12-12 (option B with B1 (ii)) the evaluator also gave the reasons <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/>
/// and <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/> (owner decisions of 2026-12-04 and 2026-12-07, ledger R-1)
/// for the refused reuse of a retained alias's binding, and this class pinned them on both engine routes. Since that
/// decision no retained cell's reuse is judged, so the evaluator gives neither reason; those pins were retired (the task's
/// report lists them). Both values stay in the public enum and its baseline until a later task removes them.
/// </summary>
public sealed class LocalOnlyReasonPublicContractTests
{
    private const string ConditionalMessage =
        "Property 'alias' on `an enclosing call` is local-only because properties defined inside conditional algorithms are not publicly visible.";

    [Fact]
    public async Task HostBuiltConditionalMember_KeepsTheExposureReason()
    {
        // A conditional family named `an enclosing call` whose branch declares `alias`: its refusal has the description,
        // name and exposure that the unnamed alias's placeholders had until 2026-12-12, and no required names.
        var branch = new Algorithm.User(null, [], [], [new Property("alias", new Algorithm.User(null, [], [], [], new[] { (Expr)new Expr.Num(1) }))],
            new[] { (Expr)new Expr.Num(0) });
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), branch)]);
        var root = new Algorithm.User(null, [], [], [new Property("an enclosing call", family)],
            new[] { (Expr)new Expr.DotCall(new Expr.Resolve("an enclosing call"), "alias") });
        var program = new Expr.AlgorithmExpr(root);

        foreach (var result in new[] { Evaluator.Run(program), await Evaluator.RunAsync(program) })
        {
            Assert.True(result.IsError);
            var error = KatLangError.FromEvalError(result.Error);
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.Equal(ConditionalMessage, error.Message);
            var member = Innermost(error);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, member.Reason);
            Assert.Equal(("an enclosing call", "alias", PropertyExposure.LocalOnlyConditionalAlgorithm),
                (member.ObjectDesc, member.PropertyName, member.Exposure));
            Assert.Null(member.RequiredParameters);
            Assert.Equal(LocalOnlyPropertyReason.Exposure, (member with { }).Reason);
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

    // A host reads the payload through public members only: the error beneath the context frames, the refusal.
    private static EvalError.LocalOnlyProperty Innermost(KatLangError error)
        => Assert.IsType<EvalError.LocalOnlyProperty>(error.InnermostEvalError);
}
