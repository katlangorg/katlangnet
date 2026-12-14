namespace KatLang.Tests;

/// <summary>
/// The held plan events (<see cref="HeldPlanEventTrace"/>; the held member call, owner decision 2026-12-05): the
/// C# record of each held plan's route classification, executions and callee projection, which the generated
/// <c>heldPlanEvents</c> guards compare with Lean's breakpoint replays.
/// </summary>
public class HeldPlanEventTraceTests
{
    /// <summary>
    /// W, WC1, WC2 and the repeated invocation from ordinary source (HP-25o…t), the host-built witnesses through an
    /// <c>open</c> (HP-25a, HP-25j) and a projected callee cell (HP-25c): the route's classification, then one selection per
    /// execution, each with its verdict and the publications made so far. WC4 (HP-25u) classifies its plan
    /// with nothing published yet. Two plans of one path text supplied to one call (HP-25v/w) keep their identities,
    /// numbered in the order of their first events: the second plan's execution comes first. A plan through <c>F</c>'s own
    /// member beside an ordinary read of an opened <c>Box</c> (HP-25x) has HP-25c's three events. Since exported
    /// calculations inherit nothing from their reader (owner decision 2026-12-12, option B) every execution is admitted
    /// inside its plan's call (the late executions under <c>Q</c> were refused while served by a detached evaluation before).
    /// Each trace is the case's artifact guard.
    /// </summary>
    [Theory]
    [InlineData("HP-25o", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25p", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25q", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25r", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1,Q=1]")]
    [InlineData("HP-25s", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25t", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1]|Box.Mk#1 exec ok [P=1,Q=1]")]
    [InlineData("HP-25a", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25c", "Box.Mk#1 route ok [P=1]|Box.Mk#1 callee ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25j", "Box.Mk#1 route ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25u", "Box.Mk#1 route ok []|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25v", "Box.Mk#1 route ok [P=1]|Box.Mk#2 route ok [P=1]|Box.Mk#2 exec ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25w", "Box.Mk#1 route ok [P=1]|Box.Mk#2 route ok [P=1]|Box.Mk#2 exec ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    [InlineData("HP-25x", "Box.Mk#1 route ok [P=1]|Box.Mk#1 callee ok [P=1]|Box.Mk#1 exec ok [P=1]")]
    public void HeldPlanEvents_ClassifyOnceAndSelectAgainAtEveryExecution(string id, string expected)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var events = HeldPlanEventTrace.Observe(hostCase);
        Assert.Equal(expected.Split('|'), events);
        var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
        Assert.Contains(HeldPlanEventTrace.Guard(hostCase.LeanName, events), lines);
    }

    /// <summary>
    /// The cases with held plan events are exactly these: the held member call's witnesses and controls (HP-25a…l, o…x), the
    /// member witnesses of HP-19 (u, v, w, each with a projected callee) and the direct <c>Box.Algorithm(5)</c> member route
    /// (HP-32g). Every other case's guard pins an empty trace. (Until 2026-12-12 HP-26j's name invocation receiver was refused
    /// with a held plan's event.)
    /// </summary>
    [Fact]
    public void CorpusCasesWithHeldPlanEvents_ArePinned()
    {
        var observed = HostParentDifferentialCorpus.AllCases()
            .Where(c => c.Divergence is null && HeldPlanEventTrace.Observe(c).Count > 0)
            .Select(c => c.Id);
        string[] expected =
        [
            "HP-19u", "HP-19v", "HP-19w",
            "HP-25a", "HP-25b", "HP-25c", "HP-25d", "HP-25e", "HP-25f", "HP-25g", "HP-25h", "HP-25i", "HP-25j", "HP-25k", "HP-25l",
            "HP-25o", "HP-25p", "HP-25q", "HP-25r", "HP-25s", "HP-25t", "HP-25u", "HP-25v", "HP-25w", "HP-25x",
            "HP-32g",
        ];
        Assert.Equal(expected, observed);
    }

    /// <summary>
    /// CELL IDENTITY IS NEEDED EXACTLY WHERE TWO PLANS SHARE THEIR PATH TEXT. The reviewed
    /// <see cref="HeldPlanEventTrace.SharedTextWitnesses"/> are exactly the comparable cases whose events name two plans of
    /// one path; only they guard that the attribution by context and path text alone is undetermined, and their mutations
    /// merge the two plans or swap the owners of their executions. Every other case's events name one plan per path, where the two attributions
    /// agree.
    /// </summary>
    [Fact]
    public void SharedTextWitnesses_AreTheCasesWithTwoPlansOfOnePath()
    {
        var cases = HostParentDifferentialCorpus.AllCases().Where(c => c.Divergence is null).ToList();
        var observed = cases.Where(c => HeldPlanEventTrace.NamesTwoPlansOfOnePath(HeldPlanEventTrace.Observe(c))).Select(c => c.Id);
        Assert.Equal(HeldPlanEventTrace.SharedTextWitnesses, observed);
        foreach (var id in new[] { "HP-25v", "HP-25w", "HP-25o" })
        {
            var hostCase = cases.Single(c => c.Id == id);
            var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
            Assert.Equal(HeldPlanEventTrace.SharedTextWitnesses.Contains(id), lines.Contains(HeldPlanEventTrace.TextAttributionGuard(hostCase.LeanName)));
        }

        // Without identity the two plans' events read as one plan's: the merged trace is the attribution by path text.
        var v = HeldPlanEventTrace.Observe(cases.Single(c => c.Id == "HP-25v"));
        var merged = Assert.Single(HeldPlanEventTrace.Mutations, m => m.Id == "HP-25v" && m.Mutation.Contains("merged", StringComparison.Ordinal)).Apply(v);
        Assert.All(merged, e => Assert.StartsWith("Box.Mk#1 ", e));
    }

    /// <summary>
    /// Each mutation of <see cref="HeldPlanEventTrace.Mutations"/> changes its witness's list, every witness is a comparable
    /// case, and the artifact guards that Lean's list is not the mutated one.
    /// </summary>
    [Fact]
    public void Mutations_ChangeTheTrace_AndAreGuardedAsNotLeans()
    {
        foreach (var witness in HeldPlanEventTrace.Mutations.GroupBy(m => m.Id, StringComparer.Ordinal))
        {
            var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == witness.Key);
            Assert.Null(hostCase.Divergence);
            var events = HeldPlanEventTrace.Observe(hostCase);
            var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
            foreach (var (_, mutation, apply) in witness)
            {
                Assert.NotEmpty(events);
                var mutated = apply(events);
                Assert.False(mutated.SequenceEqual(events, StringComparer.Ordinal), mutation);
                Assert.Contains(HeldPlanEventTrace.Guard(hostCase.LeanName, mutated, equal: false), lines);
            }
        }
    }
}
