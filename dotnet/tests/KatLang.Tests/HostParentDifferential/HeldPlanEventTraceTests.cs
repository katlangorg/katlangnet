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
    /// execution, each with its attachment, its verdict and the publications made so far. WC4 (HP-25u) classifies its plan
    /// with nothing published yet. Two plans of one path text supplied to one call (HP-25v/w) keep their identities,
    /// numbered in the order of their first events: the second plan's execution comes first. A plan through <c>F</c>'s own
    /// member beside an ordinary read of an opened <c>Box</c> (HP-25x) has HP-25c's three events. Since exported
    /// calculations inherit nothing from their reader (owner decision 2026-12-12, option B) no event is served by a
    /// detached evaluation, and every execution is admitted inside its plan's call (the late executions under <c>Q</c> were
    /// <c>served refused</c> before). Each trace is the case's artifact guard.
    /// </summary>
    [Theory]
    [InlineData("HP-25o", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25p", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25q", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25r", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1,Q=1]")]
    [InlineData("HP-25s", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25t", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1,Q=1]")]
    [InlineData("HP-25a", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25c", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 callee attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25j", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25u", "Box.Mk#1 route attached ok []|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25v", "Box.Mk#1 route attached ok [P=1]|Box.Mk#2 route attached ok [P=1]|Box.Mk#2 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25w", "Box.Mk#1 route attached ok [P=1]|Box.Mk#2 route attached ok [P=1]|Box.Mk#2 exec attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
    [InlineData("HP-25x", "Box.Mk#1 route attached ok [P=1]|Box.Mk#1 callee attached ok [P=1]|Box.Mk#1 exec attached ok [P=1]")]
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
    /// THE EXECUTIONS ARE THE PLAIN ROUTE REPEATS. Where an <c>open</c> provides a held plan's head, C# also records each
    /// execution's consumption of it (<see cref="OpenSelectionSite.PlainRouteRepeat"/>). In those witnesses the raw record
    /// includes the route head and, in HP-25c…f, the callee-cell projection at <see cref="OpenSelectionSite.Other"/>. In
    /// HP-25e/f the loop setups only select (owner decision C2-1) and the late operation classifies the route and, since it is
    /// no longer refused (owner decision 2026-12-12, option B), executes it.
    /// Compare all three sites in consumption order, including the head and the first refused target step, and require
    /// the consumptions the events own (<c>heldPlanConsumptions</c>) to be exactly these, each under its own event's plan:
    /// the plan's route and executions under one plain ordinal, two plans (HP-25w) under two.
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

            var trace = HeldPlanEventTrace.ObserveTrace(hostCase);
            var events = trace.Events;
            Assert.Equal(consumptions.Count, events.Count);
            Assert.Equal(consumptions.Count, trace.Consumptions.Count);
            var ranks = OpenConsumptionTrace.Ranks(consumptions);
            var ordinals = new Dictionary<string, int?>(StringComparer.Ordinal);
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
                var label = events[index][..events[index].IndexOf(' ', StringComparison.Ordinal)];
                Assert.Equal($"{label} {kind}|{OpenConsumptionTrace.Render(selection, ranks)}", trace.Consumptions[index]);
                if (kind == "callee")
                    continue;
                // One plain ordinal per plan, and a different one per plan.
                if (ordinals.TryGetValue(label, out var ordinal))
                    Assert.Equal(ordinal, selection.Receiver);
                else
                    Assert.DoesNotContain(selection.Receiver, ordinals.Values);
                ordinals[label] = selection.Receiver;
            }

            repeatCases++;
            repeats += consumptions.Count(c => c.Site == OpenSelectionSite.PlainRouteRepeat);
            projections += consumptions.Count(c => c.Site == OpenSelectionSite.Other);
        }

        // HP-25a…f, HP-25i…k, HP-25t (three executions) and HP-25w (one execution per plan): HostParentDifferentialTests'
        // PlainRouteRepeatConsumptions.
        Assert.Equal((11, 14, 4), (repeatCases, repeats, projections));
    }

    /// <summary>
    /// THE ADMISSION EVIDENCE OF THE EVENTS (<c>heldPlanConsumptions</c>, December 2026): the plain route head and each
    /// member-route execution of a held plan through an <c>open</c> (HP-25t: one entry per execution, three executions),
    /// the callee cell's projection (HP-25c), and two plans of one path text, each entry under its own plan
    /// (HP-25w). Each list is the case's artifact guard.
    /// </summary>
    [Theory]
    [InlineData("HP-25c", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 callee|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0")]
    [InlineData("HP-25t", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0")]
    [InlineData("HP-25w", "Box.Mk#1 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#2 route|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#2 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0 ¦ Box.Mk#1 exec|A|Box|Lib.Sub|exported@|Lib.Sub:Lib.Sub[captured(y)]@0")]
    public void HeldPlanConsumptions_ArePinned(string id, string expected)
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id);
        var trace = HeldPlanEventTrace.ObserveTrace(hostCase);
        Assert.Equal(expected.Split(" ¦ "), trace.Consumptions);
        var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
        Assert.Contains(HeldPlanEventTrace.ConsumptionGuard(hostCase.LeanName, trace.Consumptions), lines);
    }

    /// <summary>
    /// AN EVENT OWNS ONLY ITS OWN WINDOW'S LAST CONSUMPTION, AT ITS OWN SITE (2026-12-09). HP-25x's one consumption is an
    /// ordinary read of an opened <c>Box</c> (<see cref="OpenSelectionSite.Other"/>) inside <c>A</c>'s computation: the last
    /// consumption before the route's classification, in that event's window but at another site, and the last one before
    /// the callee cell's projection, in an earlier window. Its held plan reads <c>Box</c> as <c>F</c>'s own member, so no
    /// event owns the read and the evidence is empty, the artifact's guard of Lean's <c>heldPlanConsumptions</c>. A join that
    /// never resets its window gives the read to the projection, and one that ignores the site gives it to the route; either
    /// way the plan's events disagree on consuming its head's selection, which the recorder refuses.
    /// </summary>
    [Fact]
    public void HeldPlanConsumptions_OwnOnlyTheirOwnWindowsLastConsumptionAtTheirOwnSite()
    {
        var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-25x");
        var raw = HostParentDifferentialTests.ObserveRawOpenSelections(hostCase.Program);
        Assert.False(raw.Overflowed);
        var read = Assert.Single(raw.Consumptions);
        Assert.Equal((OpenSelectionSite.Other, "Box", "A"), (read.Site, read.Name, read.Record));

        var trace = HeldPlanEventTrace.ObserveTrace(hostCase);
        string[] decisions = ["Box.Mk#1 route", "Box.Mk#1 callee", "Box.Mk#1 exec"];
        Assert.Equal(decisions, trace.Events.Select(e => string.Join(' ', e.Split(' ')[..2])));
        Assert.Empty(trace.Consumptions);
        var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
        Assert.Contains(HeldPlanEventTrace.ConsumptionGuard(hostCase.LeanName, []), lines);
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
    /// Each mutation of <see cref="HeldPlanEventTrace.Mutations"/> and <see cref="HeldPlanEventTrace.ConsumptionMutations"/>
    /// changes its witness's list, every witness is a comparable case, and the artifact guards that Lean's list is not the
    /// mutated one.
    /// </summary>
    [Fact]
    public void Mutations_ChangeTheTrace_AndAreGuardedAsNotLeans()
    {
        var mutations = HeldPlanEventTrace.Mutations.Select(m => (m.Id, m.Mutation, m.Apply, Consumptions: false))
            .Concat(HeldPlanEventTrace.ConsumptionMutations.Select(m => (m.Id, m.Mutation, m.Apply, Consumptions: true)));
        foreach (var witness in mutations.GroupBy(m => m.Id, StringComparer.Ordinal))
        {
            var hostCase = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == witness.Key);
            Assert.Null(hostCase.Divergence);
            var trace = HeldPlanEventTrace.ObserveTrace(hostCase);
            var lines = HostParentDifferentialTests.GenerateArtifact([hostCase]).Split('\n');
            foreach (var (_, mutation, apply, consumptions) in witness)
            {
                var original = consumptions ? trace.Consumptions : trace.Events;
                Assert.NotEmpty(original);
                var mutated = apply(original);
                Assert.False(mutated.SequenceEqual(original, StringComparer.Ordinal), mutation);
                Assert.Contains(consumptions
                    ? HeldPlanEventTrace.ConsumptionGuard(hostCase.LeanName, mutated, equal: false)
                    : HeldPlanEventTrace.Guard(hostCase.LeanName, mutated, equal: false), lines);
            }
        }
    }
}
