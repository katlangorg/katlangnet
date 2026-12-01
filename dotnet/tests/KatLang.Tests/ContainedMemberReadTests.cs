using Xunit.Abstractions;
using static KatLang.PropertyDependencyGraphBuilder;
using static KatLang.Tests.SelfReadingMemberTests;

namespace KatLang.Tests;

/// <summary>
/// CONTAINED READS (December 1 2026; C# exposure implementation only — no classification, requirement, diagnostic kind,
/// value or Lean rule changes). The copied expansion of a member that reads several predecessors united each one's own
/// sets: in the acyclic path chain <c>P(i) = P(i - 1) + P(i - 2) + p(i)</c> (no member reads itself; every member carries
/// <c>Lib.X</c>, so MEMBERS BY REFERENCE holds none) it copied P(i - 1) and then looked up every entry of P(i - 2), which
/// P(i - 1) already holds: 3,999,998 union entries over K = 2,000 members, half of them a second union that adds nothing.
/// Where the expansion unites, a flat read is now left out when the widest flat seed it has already united provably
/// contains it — the expansion that produced that seed read it (its expansion record) — and its read is still recorded.
/// Oracle: the solve as before (<see cref="PropertyDependencyGraphBuilder.ContainedReadsUnitedForTesting"/>), compared by
/// every member's content with its references IN ORDER and its whole part structure, published metadata, diagnostics,
/// the checkpoint sequence, static work, settlement frames and deterministic counters, never time; and by the own-set
/// storage of every published seed (a union left out resizes nothing).
/// </summary>
public sealed class ContainedMemberReadTests(ITestOutputHelper output)
{
    private const Oracle United = Oracle.ContainedReadsUnited;

    // ── Shapes ──────────────────────────────────────────────────────────────

    /// <summary>
    /// The acyclic path chain: <c>P1 = p1 + Lib.X</c>, <c>P2 = P1 + p2</c> and from <c>P3</c> on
    /// <c>P(i) = P(i - 1) + P(i - 2) + p(i)</c>, with <paramref name="extra"/> written into every base from P3 on after
    /// both reads, or between them when <paramref name="between"/> is set.
    /// </summary>
    internal static string AcyclicPathChain(int k, string extra = "", bool between = false, string row = "Lib.X", string declarations = "")
        => Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2"
            : between ? $"P{i - 1} + {extra}P{i - 2} + p{i}" : $"P{i - 1} + P{i - 2} + {extra}p{i}", row, declarations);

    // The own entries of P(j) in the acyclic path chain: its j parameters and Lib.X.
    private static long ContainedWidths(int k) => Enumerable.Range(4, k - 3).Sum(i => (long)i - 1);

    private static string ReorderedSelfRead(int k)
        => Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : i == 2 ? "P2 + P1 + p2"
            : $"P{i} + P{i - 2} + P{i - 1} + p{i}", $"P{k}");

    // ── The acyclic path chain ──────────────────────────────────────────────

    /// <summary>
    /// From P4 on, each member of the acyclic path chain unites P(i - 1), whose expansion read P(i - 2), and leaves out
    /// P(i - 2)'s union: K - 3 reads of P(i - 2)'s width, found at the first entry of P(i - 1)'s record. P3's second read,
    /// P1, is not in a record (P2 is a share), so P3 copies it. The saved entries grow with K² while the proof's probes grow
    /// with K, and the solve is the united one's in every observation, under the ranked and the former schedule.
    /// </summary>
    [Fact]
    public void TheAcyclicPathChain_UnitesEachPredecessorOnce()
    {
        var saved = new List<long>();
        foreach (var k in new[] { 64, 128, 256 })
        {
            var source = AcyclicPathChain(k);
            var (production, united) = AssertSameOutcome(source, oracle: United);
            AssertSameOutcome(source, discoveryOrder: true, oracle: United);
            var (h, u) = (production.Observations, united.Observations);
            Assert.Equal(k - 3, h.SummaryMemberContainedReads);
            Assert.Equal(ContainedWidths(k), h.SummaryMemberContainedReadEntries);
            Assert.Equal(k - 2, h.SummaryMemberContainedReadLookups);
            Assert.Equal(k - 3, h.SummaryMemberContainedReadProbes);
            Assert.Equal(u.SummaryMemberExpansions, h.SummaryMemberExpansions);
            saved.Add(h.SummaryMemberContainedReadEntries);
            output.WriteLine($"K={k}: contained reads {h.SummaryMemberContainedReads} of {h.SummaryMemberContainedReadEntries} entries, "
                + $"{h.SummaryMemberContainedReadLookups} record lookups, {h.SummaryMemberContainedReadProbes} probes, {h.SummaryMemberExpansions} expansions");
        }

        Assert.InRange((double)saved[2] / saved[1], 3.5, 4.5);
    }

    [Fact]
    public void ReorderedFirstVisit_KeepsTheFirstPredecessorsOrder()
    {
        const int width = 12;
        var source = ReorderedSelfRead(width);
        var (production, _) = AssertSameOutcome(source, oracle: United);
        Assert.Equal(0, production.Observations.SummaryMemberContainedReadLookups);
        Assert.Equal(0, production.Observations.SummaryMemberFirstVisitDominatingReads);
        var members = MembersOf(Memo(SourceProvenance.ParseValid(source).Root), "P1");
        var reference = Assert.Single(members["P1"].Clone().PendingReferences);
        Assert.Equal("Lib", reference.Head);
        Assert.Equal("X", Assert.Single(reference.Members));
        for (var i = 3; i <= width; i++)
        {
            var seed = members[$"P{i}"].Clone();
            Assert.Same(reference, Assert.Single(seed.PendingReferences));
            var firstPair = i % 2 == 0 ? new[] { "p2", "p1" } : new[] { "p1", "p2" };
            var expected = firstPair.Concat(Enumerable.Range(3, i - 2).Select(j => $"p{j}"));
            Assert.Equal(expected, seed.OwnerQualifiedParameters.Select(q => q.Name));
        }
    }

    /// <summary>
    /// The published seeds are the united solve's seed for seed: the same content in the same order, part structure, own-set
    /// objects' entry counts, enumeration order of every own set and storage (a union left out resizes nothing), for the
    /// chain, its readers, three predecessors, a small first read, and a path or an escaping name in every base.
    /// </summary>
    [Fact]
    public void ContainedReads_PublishTheSameSeedsAndStorage()
    {
        const int k = 96;
        var sources = new[]
        {
            AcyclicPathChain(k),
            AcyclicPathChain(k, row: $"R{k}", declarations: string.Concat(Enumerable.Range(1, k).Select(i => $"R{i} = P{i} + Lib.Y\n"))),
            Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : i == 3 ? "P2 + P1 + p3" : $"P{i - 1} + P{i - 2} + P{i - 3} + p{i}", "Lib.X"),
            Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : $"A + P{i - 1} + P{i - 2} + p{i}", "Lib.X", "A = Lib.Y + p1\n"),
            AcyclicPathChain(k, "Lib.Y + "),
            "E = 5\n" + AcyclicPathChain(k, "E + "),
            "E = 5\n" + AcyclicPathChain(k, "E + ", between: true),
        };
        foreach (var source in sources)
        {
            var (production, _) = AssertSameOutcome(source, oracle: United);
            Assert.InRange(production.Observations.SummaryMemberContainedReads, k - 3, 2L * k);
            var root = SourceProvenance.ParseValid(source).Root;
            var left = Memo(root);
            var right = As(United, () => Memo(root));
            foreach (var (name, seed) in MembersOf(right, "P1"))
                AssertSameStorage(MembersOf(left, "P1")[name], seed, name);
        }
    }

    // Each own set of two seeds: the same entry count, the same entries in the same enumeration order and the same storage.
    private static void AssertSameStorage(SummarySeed production, SummarySeed expected, string where)
    {
        var left = production.OwnSetObjects().ToArray();
        var right = expected.OwnSetObjects().ToArray();
        Assert.Equal(right.Length, left.Length);
        for (var i = 0; i < right.Length; i++)
        {
            Assert.Equal(right[i].Count, left[i].Count);
            switch (right[i].Set, left[i].Set)
            {
                case (HashSet<string> e, HashSet<string> p):
                    Assert.Equal(e.ToArray(), p.ToArray());
                    Assert.True(e.Capacity == p.Capacity, $"{where}: {e.Capacity} -> {p.Capacity}");
                    break;
                case (HashSet<OwnerQualifiedParameter> e, HashSet<OwnerQualifiedParameter> p):
                    Assert.Equal(e.ToArray(), p.ToArray());
                    Assert.True(e.Capacity == p.Capacity, $"{where}: {e.Capacity} -> {p.Capacity}");
                    break;
                case (PendingReferenceSet e, PendingReferenceSet p):
                    Assert.Equal(e.Select(r => r.ContentKey), p.Select(r => r.ContentKey));
                    break;
                default:
                    Assert.Fail($"{where}: own set {i} differs in kind");
                    break;
            }
        }
    }

    /// <summary>
    /// CONTROLS. Where no flat seed the expansion united provably contains a later read, every read is united as before: the
    /// reference-free chain (MEMBERS BY REFERENCE holds both predecessors, and holds them as before), the contained
    /// predecessor read first, a second chain over Lib.Y that overlaps P(i - 1), one over parameters of its own (disjoint),
    /// and P(i - 3), which P(i - 1) contains only through P(i - 2)'s record (the record is not searched further: only P4
    /// leaves out P1, which P3's expansion read). Each keeps the united solve's outcome and summaries.
    /// </summary>
    [Fact]
    public void ReadsNotProvablyContained_AreUnitedAsBefore()
    {
        const int k = 48;
        var overlap = string.Concat(Enumerable.Range(1, k).Select(i => i == 1 ? "Q1 = Lib.Y + p1\n" : $"Q{i} = Q{i - 1} + p{i}\n"));
        var disjoint = $"F({Names("p", 1, k)}, {Names("q", 1, k)}) = {{\nLib = {{\npublic X = 1\npublic Y = 2\n}}\n"
            + string.Concat(Enumerable.Range(1, k).Select(i => i == 1 ? "P1 = p1 + Lib.X\n" : $"P{i} = P{i - 1} + Q{i - 1} + p{i}\n"))
            + string.Concat(Enumerable.Range(1, k).Select(i => i == 1 ? "Q1 = q1 + Lib.Y\n" : $"Q{i} = Q{i - 1} + q{i}\n"))
            + $"Lib.X\n}}\nF({Arguments(2 * k)})\n";
        var cases = new (string Source, long Contained)[]
        {
            (Level(k, i => i == 1 ? "p1" : i == 2 ? "P1 + p2" : $"P{i - 1} + P{i - 2} + p{i}", "Lib.X"), 0),
            (Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : $"P{i - 2} + P{i - 1} + p{i}", "Lib.X"), 0),
            (Level(k, i => i == 1 ? "p1 + Lib.X" : $"P{i - 1} + Q{i - 1} + p{i}", "Lib.X", overlap), 0),
            (disjoint, 0),
            (Level(k, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : i == 3 ? "P2 + P1 + p3" : $"P{i - 1} + P{i - 3} + p{i}", "Lib.X"), 1),
        };
        foreach (var (source, contained) in cases)
        {
            foreach (var discoveryOrder in new[] { false, true })
            {
                var (production, united) = AssertSameOutcome(source, discoveryOrder, United);
                Assert.Equal(contained, production.Observations.SummaryMemberContainedReads);
                Assert.Equal(united.Observations.SummaryMemberExpansionHeldParts, production.Observations.SummaryMemberExpansionHeldParts);
            }
        }
    }

    /// <summary>
    /// A SEED THAT HOLDS PARTS IS NO CONTAINER. X holds the reference-free A and B by reference (MEMBERS BY REFERENCE), and its
    /// record lists A. R unites P (it carries Lib.X), then X — whose own sets are only its three parameters; A and B wait for
    /// the fold at the end — then A, then D. A's union writes A's entries before D's: leaving A out because X's record lists
    /// it would move them after D's, into the fold. Every requirement set keeps the united solve's enumeration order.
    /// </summary>
    [Fact]
    public void AReadWithinAHoldersParts_IsUnitedWhereTheUnionWritesIt()
    {
        var a = Enumerable.Range(1, 12).Select(i => $"a{i}").ToArray();
        var b = Enumerable.Range(1, 12).Select(i => $"b{i}").ToArray();
        var d = Enumerable.Range(1, 12).Select(i => $"d{i}").ToArray();
        var parameters = string.Join(", ", a.Concat(b).Concat(d).Append("x1").Append("x2").Append("x3").Append("r"));
        var source = $"F({parameters}) = {{\nLib = {{\npublic X = 1\npublic Y = 2\n}}\n"
            + $"A = {string.Join(" + ", a)}\nB = {string.Join(" + ", b)}\nX = A + B + x1 + x2 + x3\nP = Lib.X + r\n"
            + $"D = {string.Join(" + ", d)} + Lib.Y\nR = P + X + A + D + r\nR\n}}\nF({Arguments(40)})\n";
        var (production, united) = AssertSameOutcome(source, oracle: United);
        Assert.Equal(0, production.Observations.SummaryMemberContainedReads);
        Assert.Equal(united.Observations.SummaryMemberExpansionHeldParts, production.Observations.SummaryMemberExpansionHeldParts);
        var root = SourceProvenance.ParseValid(source).Root;
        Assert.NotNull(MembersOf(As(United, () => Memo(root)), "R")["X"].AbsorbedPartsWithoutFolding);
    }

    /// <summary>
    /// CYCLES. A copied later visit of a member that reads itself unites its own seed first, and the expansion that produced
    /// that seed read every predecessor: with a path in each base (<c>P(i) = P(i) + P(i - 1) + Lib.Y + p(i)</c>), which
    /// takes the copied union on every visit, each later visit leaves out P(i - 1); where only every other base carries the
    /// path, the first visits of the path-bearing members leave out P(i - 2) as well. A mixed cycle and the self-reads
    /// control keep the united solve's outcome under both schedules.
    /// </summary>
    [Fact]
    public void CopiedEvaluationsInCycles_LeaveOutReadsTheirOwnSeedContains()
    {
        const int k = 40;
        var pathBases = Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : $"P{i} + P{i - 1} + Lib.Y + p{i}", $"P{k}");
        var (path, pathUnited) = AssertSameOutcome(pathBases, oracle: United);
        Assert.Equal(k - 1, path.Observations.SummaryMemberContainedReads);
        Assert.Equal(pathUnited.Observations.SummaryMemberSelfReadCopies, path.Observations.SummaryMemberSelfReadCopies);
        AssertSameOutcome(pathBases, discoveryOrder: true, oracle: United);

        // Each path-bearing member from P5 on leaves out three reads: P(i - 2) on its first visit, which P(i - 1)'s record
        // (a later visit over P(i - 1)'s own sets) read, and both predecessors on its later visit, which its own seed's record
        // read. P3 leaves out two: P2 is a share and makes no record.
        var alternating = Level(k, i => i == 1 ? "P1 + p1 + Lib.X" : i == 2 ? "P2 + P1 + p2"
            : $"P{i} + P{i - 1} + P{i - 2} + {(i % 2 == 1 ? "Lib.Y + " : "")}p{i}", $"P{k}");
        var (alternate, _) = AssertSameOutcome(alternating, oracle: United);
        Assert.Equal(2 + 3 * (k / 2 - 2), alternate.Observations.SummaryMemberContainedReads);
        AssertSameOutcome(alternating, discoveryOrder: true, oracle: United);

        var cycle = Level(k, i => i == 1 ? $"P{k} + p1 + Lib.X" : i == 2 ? "P1 + p2" : $"P{i - 1} + P{i - 2} + p{i}", "Lib.X");
        foreach (var source in new[] { cycle, SelfReads(k), TwoPredecessors(k, "last") })
        {
            AssertSameOutcome(source, oracle: United);
            AssertSameOutcome(source, discoveryOrder: true, oracle: United);
        }
    }

    /// <summary>
    /// THE PROOF'S ALLOWANCE. The proof scans the container's record for at most as many entries as the read it would leave
    /// out has, the entries its union visits. C's record lists twenty one-entry members before X, which holds its
    /// <paramref name="width"/> parameters and Lib.X: R = C + X + r unites X after three probes when X is that narrow, and
    /// leaves it out after twenty-one when X is wider than its position.
    /// </summary>
    [Theory]
    [InlineData(2, 0, 3)]
    [InlineData(24, 1, 21)]
    public void TheProof_ScansAtMostTheEntriesTheUnionVisits(int width, int contained, int probes)
    {
        var members = string.Join(" + ", Enumerable.Range(1, 20).Select(i => $"A{i}"));
        var source = $"F(r, {Names("a", 1, 20)}, {Names("x", 1, width)}) = {{\nLib = {{\npublic X = 1\n}}\n"
            + string.Concat(Enumerable.Range(1, 20).Select(i => $"A{i} = a{i}\n"))
            + $"X = {string.Join(" + ", Enumerable.Range(1, width).Select(i => $"x{i}"))} + Lib.X\n"
            + $"C = {members} + X + Lib.X\nR = C + X + r\nR\n}}\nF({Arguments(21 + width)})\n";
        var (production, _) = AssertSameOutcome(source, oracle: United);
        Assert.Equal(contained, production.Observations.SummaryMemberContainedReads);
        Assert.Equal(probes, production.Observations.SummaryMemberContainedReadProbes);
    }

    // ── Generated levels ────────────────────────────────────────────────────

    /// <summary>
    /// Generated levels — the self-reading levels of <see cref="SelfReadingMemberTests"/> and acyclic levels of members that
    /// read several earlier ones beside paths, escaping names, readers and shares — keep the united solve's outcome,
    /// checkpoints, frames, part work, static work and summaries wherever a read is left out.
    /// </summary>
    [Fact]
    public void GeneratedLevels_KeepTheUnitedSolve()
    {
        long programs = 0, taking = 0, contained = 0;
        foreach (var source in SelfReadingLevels(80, seed: 31337).Concat(AcyclicLevels(80, seed: 4242)))
        {
            if (Parser.Parse(source).Diagnostics.Count != 0)
                continue;
            programs++;
            var observed = Parse(source).Observations;
            if (observed.SummaryMemberContainedReads == 0)
                continue;
            taking++;
            contained += observed.SummaryMemberContainedReads;
            AssertSameOutcome(source, oracle: United);
        }

        output.WriteLine($"{programs} levels: {taking} leave out {contained} contained reads");
        Assert.InRange(programs, 120, 160);
        Assert.InRange(taking, 20, programs);
    }

    /// <summary>Acyclic levels whose members read up to four earlier members beside paths, escaping names and parameters.</summary>
    internal static IEnumerable<string> AcyclicLevels(int count, int seed)
    {
        var random = new Random(seed);
        for (var n = 0; n < count; n++)
        {
            var parameters = Enumerable.Range(1, 2 + random.Next(20)).Select(i => $"p{i}").ToArray();
            var members = 4 + random.Next(30);
            var paths = random.Next(3) == 0 ? 0.0 : 0.05 + random.NextDouble() * 0.2;
            var escaping = random.Next(4) == 0;
            string Pick(params string[] items) => items[random.Next(items.Length)];
            var declarations = new List<string>();
            for (var i = 1; i <= members; i++)
            {
                var atoms = new List<string>();
                if (i > 1)
                {
                    foreach (var back in Enumerable.Range(1, Math.Min(i - 1, 1 + random.Next(4))).OrderBy(_ => random.Next()))
                        atoms.Add($"M{i - (random.Next(4) == 0 ? 1 + random.Next(i - 1) : back)}");
                }
                if (random.NextDouble() < paths || i == 1)
                    atoms.Insert(random.Next(atoms.Count + 1), Pick("Lib.X", "Lib.Y", "Lib.W(1)"));
                if (escaping && random.Next(3) == 0)
                    atoms.Insert(random.Next(atoms.Count + 1), "E");
                atoms.Add(Pick(parameters));
                declarations.Add($"M{i} = {string.Join(" + ", atoms.Distinct())}");
            }

            if (random.Next(3) == 0)
                declarations.Reverse();
            var readers = random.Next(3) == 0
                ? string.Concat(Enumerable.Range(1, 1 + random.Next(3)).Select(r => $"R{r} = M{1 + random.Next(members)} + Lib.Y\n")) : "";
            yield return $"{(escaping ? "E = 5\n" : "")}F({string.Join(", ", parameters)}) = {{\nLib = {{\npublic X = 1\npublic Y = 2\n"
                + $"public W(a) = a + 1\n}}\n{string.Join("\n", declarations)}\n{readers}M{members}\n}}\n"
                + $"F({string.Join(", ", parameters.Select((_, i) => i + 1))})\n";
        }
    }

    // ── Cancellation and the work bound ─────────────────────────────────────

    /// <summary>
    /// CANCELLATION. A left-out union observes no checkpoint, so the checkpoint sequence is the united solve's: a token
    /// cancelled at any summary-channel checkpoint of the chain escapes with that token at the same ordinal, with the same
    /// counters as the united solve except the contained reads' own, and leaves nothing behind.
    /// </summary>
    [Theory]
    [InlineData(12, false)]
    [InlineData(24, false)]
    [InlineData(12, true)]
    [InlineData(24, true)]
    public void CancellationAtAnySummaryCheckpoint_StopsWhereTheUnitedSolveStops(int width, bool reordered)
    {
        var source = reordered ? ReorderedSelfRead(width) : AcyclicPathChain(width);
        var uncancelled = Parse(source);
        var last = uncancelled.Observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel);
        Assert.InRange(last, 20, 400);
        for (var target = 1L; target <= last; target++)
        {
            var production = CancelAt(source, target);
            var united = As(United, () => CancelAt(source, target));
            Assert.Equal(united.Checkpoints, production.Checkpoints);
            Assert.Equal(united.Expansions, production.Expansions);
            Assert.Equal(united.Evaluations, production.Evaluations);
            Assert.Equal(0, united.Contained);
        }

        Assert.Equal(uncancelled.Metadata, Parse(source).Metadata);
    }

    private static (long Checkpoints, long Expansions, long Evaluations, long Contained) CancelAt(string source, long target)
    {
        using var cancellation = new CancellationTokenSource();
        FrontEndTraversalObservations observations = null!;
        observations = new FrontEndTraversalObservations
        {
            CheckpointReached = (kind, ordinal) =>
            {
                if (kind == FrontEndCancellationCheckpoint.SummaryChannel && ordinal == target)
                    cancellation.Cancel();
            },
        };
        var error = Assert.Throws<OperationCanceledException>(() => Parser.ParseObserved(
            source, new RunOptions { SourceProcessingCancellationToken = cancellation.Token }, observations));
        Assert.Equal(cancellation.Token, error.CancellationToken);
        Assert.Equal(target, observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.SummaryChannel));
        return (target, observations.SummaryMemberExpansions, observations.SummaryMemberEvaluations, observations.SummaryMemberContainedReads);
    }

    /// <summary>
    /// The work bound is resource policy (SETTLEMENT FRAME CHARGE): the acyclic path chain and its three-predecessor variant
    /// are admitted at exactly the united solve's charge and refused one unit below it.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void TheWorkBound_AdmitsAtTheUnitedCharge_AndRefusesOneUnitBelow(bool three)
    {
        var source = three
            ? Level(48, i => i == 1 ? "p1 + Lib.X" : i == 2 ? "P1 + p2" : i == 3 ? "P2 + P1 + p3" : $"P{i - 1} + P{i - 2} + P{i - 3} + p{i}", "Lib.X")
            : AcyclicPathChain(48);

        long Run(long? limit)
        {
            var (resolved, ledger, _) = ExposureSettlementFrameChargeTests.Resolved(source,
                limits => limit.HasValue ? limits with { MaxEvaluations = limit.Value } : limits);
            _ = PropertyExposureResolver.Resolve(resolved);
            return ledger.WorkCharged;
        }

        var charge = As(United, () => Run(null));
        Assert.Equal(charge, Run(null));
        Assert.Equal(charge, Run(charge));
        Assert.Throws<StaticQueryLimitExceededException>(() => Run(charge - 1));
    }
}
