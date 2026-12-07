using KatLang.Evaluation;

namespace KatLang.Tests;

/// <summary>
/// The held plan events (<see cref="HeldPlanEventTrace"/>; ledger R-1, the held member call, owner decision 2026-12-05): the
/// C# record of each held plan's route classification, executions and callee projection, which the generated
/// <c>heldPlanEvents</c> guards compare with Lean's breakpoint replays.
/// </summary>
public class HeldPlanEventTraceTests
{
    /// <summary>
    /// W, WC1, WC2 and the repeated invocation from ordinary source (HP-25o…t), the host-built witnesses through an
    /// <c>open</c> (HP-25a, HP-25j) and a projected callee cell (HP-25c): the route's classification, then one selection per
    /// execution, each with its attachment, its verdict — the FIRST refusal included — and the publications made so far.
    /// A refused receiver step at the classification (HP-25j) is reported too. Each trace is the case's artifact guard.
    /// </summary>
    [Theory]
    [InlineData("HP-25o", "Box.Mk route attached ok [P=1]|Box.Mk exec served refused Mk [P=1]")]
    [InlineData("HP-25p", "Box.Mk route served refused Mk [P=1]")]
    [InlineData("HP-25q", "Box.Mk route attached ok [P=1]|Box.Mk exec attached ok [P=1]")]
    [InlineData("HP-25r", "Box.Mk route attached ok [P=1]|Box.Mk exec attached ok [P=1]|Box.Mk exec served refused Mk [P=1]")]
    [InlineData("HP-25s", "Box.Mk route attached ok [P=1]|Box.Mk exec attached ok [P=1]|Box.Mk exec attached ok [P=1]|Box.Mk exec attached ok [P=1]")]
    [InlineData("HP-25t", "Box.Mk route attached ok [P=1]|Box.Mk exec attached ok [P=1]|Box.Mk exec served refused Sub [P=1]")]
    [InlineData("HP-25a", "Box.Mk route attached ok [P=1]|Box.Mk exec served refused Sub [P=1]")]
    [InlineData("HP-25c", "Box.Mk route attached ok [P=1]|Box.Mk callee attached ok [P=1]|Box.Mk exec served refused Sub [P=1]")]
    [InlineData("HP-25j", "Box.Mk route served refused Sub [P=1]")]
    public void HeldPlanEvents_ClassifyOnceAndSelectAgainAtEveryExecution(string id, string expected)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var events = HeldPlanEventTrace.Observe(hostCase);
        Assert.Equal(expected.Split('|'), events);
        var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
        Assert.Contains(HeldPlanEventTrace.Guard(hostCase.LeanName, events), lines);
    }

    /// <summary>
    /// The cases with held plan events are exactly these: the held member call's witnesses and controls (HP-25a…l, o…t), the
    /// member witnesses of HP-19 (u, w with a projected callee; v refused at its classification), the refused name invocation
    /// receiver (HP-26j) and the direct <c>Box.Algorithm(5)</c> member route (HP-32g). Every other case's guard pins an empty trace.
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
            "HP-25o", "HP-25p", "HP-25q", "HP-25r", "HP-25s", "HP-25t",
            "HP-26j", "HP-32g",
        ];
        Assert.Equal(expected, observed);
    }

    /// <summary>
    /// THE EXECUTIONS ARE THE PLAIN ROUTE REPEATS. Where an <c>open</c> provides a held plan's head, C# also records each
    /// execution's consumption of it (<see cref="OpenSelectionSite.PlainRouteRepeat"/>). In those witnesses the raw record
    /// includes the route head and, in HP-25c…f, the callee-cell projection at <see cref="OpenSelectionSite.Other"/>.
    /// Compare all three sites in consumption order, including the head and the first refused target step.
    /// </summary>
    [Fact]
    public void ExecutionEvents_MatchThePlainRouteRepeats()
    {
        var repeatCases = 0;
        var repeats = 0;
        var projections = 0;
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases().Where(c => c.Divergence is null && HostParentDifferentialCorpus.ObservesOpenConsumptions(c)))
        {
            var raw = HostParentDifferentialTests.ObserveRawOpenSelections(hostCase.Program);
            Assert.False(raw.Overflowed);
            var consumptions = raw.Consumptions;
            if (!consumptions.Any(c => c.Site == OpenSelectionSite.PlainRouteRepeat))
                continue;

            var events = HeldPlanEventTrace.Observe(hostCase);
            Assert.Equal(consumptions.Count, events.Count);
            for (var index = 0; index < events.Count; index++)
            {
                var selection = consumptions[index];
                var kind = selection.Site switch
                {
                    OpenSelectionSite.PlainRouteHead => "route",
                    OpenSelectionSite.PlainRouteRepeat => "exec",
                    OpenSelectionSite.Other when hostCase.Id is "HP-25c" or "HP-25d" or "HP-25e" or "HP-25f" => "callee",
                    _ => throw new InvalidOperationException($"Unexpected held-plan site in {hostCase.Id}: {selection.Site}"),
                };
                var verdict = selection.TargetStepRefused ? $"refused {selection.Noted[^1].Member}" : "ok";
                Assert.StartsWith(selection.Name + ".", events[index]);
                Assert.Contains($" {kind} ", events[index]);
                Assert.EndsWith(" " + verdict, HeldPlanEventTrace.WithoutPublications(events[index]));
            }
            repeatCases++;
            repeats += consumptions.Count(c => c.Site == OpenSelectionSite.PlainRouteRepeat);
            projections += consumptions.Count(c => c.Site == OpenSelectionSite.Other);
        }

        // HP-25a…f, HP-25i, HP-25k and HP-25t (two executions): HostParentDifferentialTests' PlainRouteRepeatConsumptions.
        Assert.Equal((9, 10, 4), (repeatCases, repeats, projections));
    }

    /// <summary>
    /// Each mutation of <see cref="HeldPlanEventTrace.Mutations"/> changes its witness's trace, and the artifact guards that
    /// Lean's trace is not the mutated one.
    /// </summary>
    [Fact]
    public void Mutations_ChangeTheTrace_AndAreGuardedAsNotLeans()
    {
        foreach (var witness in HeldPlanEventTrace.Mutations.GroupBy(m => m.Id, StringComparer.Ordinal))
        {
            var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == witness.Key);
            var events = HeldPlanEventTrace.Observe(hostCase);
            var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
            foreach (var (_, mutation, apply) in witness)
            {
                var mutated = apply(events);
                Assert.False(mutated.SequenceEqual(events, StringComparer.Ordinal), mutation);
                Assert.Contains(HeldPlanEventTrace.Guard(hostCase.LeanName, mutated, equal: false), lines);
            }
        }
    }
}
