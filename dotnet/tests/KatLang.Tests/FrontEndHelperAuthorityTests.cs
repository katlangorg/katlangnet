namespace KatLang.Tests;

/// <summary>
/// The source witnesses of the Q-35 decision (2026-11-30, the authority of Lean's front-end helpers), each a complete
/// program: what the program does, and the C# decision the Lean helper governs, or the boundary it does not cross. The
/// Lean side of each lives with the comparison it belongs to:
/// <list type="bullet">
/// <item>owner selection — <c>selectOwnedDeclaration</c>, normative for a supplied owner chain: FD-1 of the front-end
/// decision differential (<c>lean/CoreTests/FrontEndDecisionCases.lean</c>);</item>
/// <item>clause grouping — <c>Algorithm.elaborateClauseGroup</c>, normative for a complete ordered group: the grouping
/// comparison of the same artifact (FD-11), which holds these very programs
/// (<see cref="ClauseGroupingDifferential.Witnesses"/>);</item>
/// <item>promotion — <c>shouldTreatAsImplicitParam</c>, a partial executable reference model: FD-7, which never asks the
/// probe about a name C#'s semantic prelude declares and Lean's core prelude does not;</item>
/// <item>a failed open target — the direct probe guards of <c>lean/CoreTests/NameOwnership.lean</c>: the source and the
/// probe exercise different entry points.</item>
/// </list>
/// </summary>
public class FrontEndHelperAuthorityTests
{
    private static string Display(string source)
        => Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().Replace("\r\n", "\n", StringComparison.Ordinal);

    private static string WitnessSource(string id)
        => ClauseGroupingDifferential.Witnesses.Single(witness => witness.Id == id).Source;

    /// <summary>
    /// OWNER SELECTION. Inside <c>Line</c> the enclosing parameter owns <c>rate</c> (the deciding level is one out: the
    /// body of <c>Quote</c>), and at the root the property does. C#'s owner walk is read from the detection's own
    /// binding fact, the decision FD-1 compares with <c>selectOwnedDeclaration</c>.
    /// </summary>
    [Fact]
    public void OwnerSelection_TheEnclosingParameterOwnsTheNameInsideLine_AndThePropertyAtTheRoot()
    {
        var source = WitnessSource("owner-selection-witness");
        Assert.Equal("rate = 100\nQuote(rate) = {\n    Line = rate + 1\n    Line\n}\nQuote(4)\nrate", source);
        Assert.Equal("5\n100", Display(source));

        var program = FrontEndDecisionCorpus.Collect("q35", "owner-selection", source);
        Assert.Null(program.Skip);
        Assert.Equal(
            [(".parameter 1", true), (".property 0", false)],
            program.Occurrences.Where(static occurrence => occurrence.Name == "rate")
                .Select(static occurrence => (occurrence.Owned, occurrence.IsParameter)));
    }

    /// <summary>
    /// CLAUSE GROUPING. Only the first clause of <c>PriceFor</c> opens <c>Special</c>: the family owns no open, the first
    /// branch keeps its own, and the sibling reads the enclosing <c>open Defaults</c>. A family that also owned the copied
    /// open (the historical X-10 shape) would make <c>PriceFor(1)</c> read <c>100</c> as well; the grouping comparison
    /// exposes that shape structurally, whatever the values.
    /// </summary>
    [Fact]
    public void ClauseGrouping_TheOpenStaysInTheBranchThatWritesIt()
    {
        var source = WitnessSource("branch-open-stays-in-its-branch");
        Assert.Equal(
            "open Defaults\nDefaults = { public Price = 2 }\nSpecial = { public Price = 100 }\n\nPriceFor(0) = {\n    open Special\n"
            + "    Price\n}\nPriceFor(item) = Price\n\nPriceFor(0)\nPriceFor(1)",
            source);
        Assert.Equal("100\n2", Display(source));

        var group = Assert.Single(ClauseGroupingDifferential.Comparisons, static comparison => comparison.Observed.Name == "PriceFor");
        Assert.True(group.HasBranchOpenBesideOpenlessSibling);
        var family = Assert.IsType<Algorithm.Conditional>(group.Observed.Grouped);
        Assert.Empty(family.Opens);
        Assert.Equal(
            ["open Special", "no open"],
            family.Branches.Select(static branch => branch.Body.Opens switch
            {
                [] => "no open",
                [Expr.Resolve(var name)] => "open " + name,
                var opens => $"{opens.Count} opens",
            }));
    }

    /// <summary>
    /// PROMOTION AND THE PRELUDE. Only <c>change</c> becomes an input of <c>Direction</c>. <c>sign</c> resolves to the
    /// Math binding of C#'s semantic prelude, which Lean's core prelude does not declare, so a probe supplied with Lean's
    /// prelude alone would promote it: the differential does not ask Lean's probe about such a name (FORMAL-03's
    /// source-level capture by the prelude).
    /// </summary>
    [Fact]
    public void Promotion_OnlyTheFreeNameBecomesAnInput_AndTheMathBindingIsTheCSharpPreludes()
    {
        const string source = "Direction = sign(change)\nDirection(-8)\nDirection(0)\nDirection(8)";
        Assert.Equal("-1\n0\n1", Display(source));

        var program = FrontEndDecisionCorpus.Collect("q35", "promotion", source);
        Assert.Null(program.Skip);
        var direction = Assert.Single(program.Levels, static level => level.Path is [{ Property: "Direction", Branch: null }]);
        Assert.Equal(["change"], direction.Parameters);
        Assert.Equal(
            [("sign", FrontEndPromotionClass.PreludeOnly), ("change", FrontEndPromotionClass.Promoted)],
            direction.Promotions.Select(static promotion => (promotion.Name, promotion.Class)));
        Assert.False(direction.Promotions.Single(static promotion => promotion.Name == "sign").IsAsked);
        Assert.Contains("sign", FrontEndDecisionCorpus.PreludeProperties());
        Assert.DoesNotContain("sign", FrontEndDecisionCorpus.LeanPreludeNames);
    }

    /// <summary>
    /// AN INVALID OPEN TARGET. The front end reports <c>UnresolvedOpenTarget</c> at <c>Missing</c>, its one error, and the
    /// program never runs. The differential does not ask Lean's promotion probe over this program's tree: the probe
    /// presumes valid open targets. The Lean helper's own behavior on a failed target — the failure propagates with its
    /// open context and is never read as the probed name's absence — is checked directly in
    /// <c>lean/CoreTests/NameOwnership.lean</c>.
    /// </summary>
    [Fact]
    public void InvalidOpenTarget_IsTheFrontEndsOneStaticError_AtTheTarget()
    {
        const string source = "open Missing\nAdjusted = amount + 1\nAdjusted(4)";
        var error = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal(DiagnosticCode.UnresolvedOpenTarget, error.Code);
        Assert.Equal(new SourceSpan(1, 6, 1, 13), error.Span);
        Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));

        // C#'s detection still decides the candidate (no open provides it, so it is an input of `Adjusted`) while the
        // open-target validator reports the target; the differential does not hand that program's tree to Lean's probe.
        var program = FrontEndDecisionCorpus.Collect("q35", "invalid-open-target", source);
        Assert.Null(program.Skip);
        var adjusted = Assert.Single(program.Levels, static level => level.Path is [{ Property: "Adjusted", Branch: null }]);
        Assert.Equal([("amount", FrontEndPromotionClass.Promoted)], adjusted.Promotions.Select(static promotion => (promotion.Name, promotion.Class)));
        Assert.Null(program.Tree);
        Assert.Equal(FrontEndDecisionCorpus.InvalidOpenTarget, program.TreeSkipReason);
    }
}
