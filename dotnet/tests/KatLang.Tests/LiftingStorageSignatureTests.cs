namespace KatLang.Tests;

/// <summary>
/// THE STORAGE OF LIFTED SIGNATURES. A lifted signature holds its callee's structural groups, and three things in it grow
/// with the names inside a group, however few positions the signature has: the copy of a group that loses a name or gets a
/// new origin, the template's facts about every capture, and the bundle that forwards them. Each is charged where it is
/// built, and a shared object once: owners that read one callee alike share its template, owners whose names meet it alike
/// share the part without those names, and only different collisions keep different content (FE-3). Every count is taken by
/// reference identity from the trees (<see cref="LiftingStorageCensus"/>).
/// </summary>
public class LiftingStorageSignatureTests
{
    // The documented weights, in 64-byte ledger slots, written out so that a changed weight is seen here.
    private const long SlotsPerPattern = 4;
    private const long SlotsPerNestedCapture = 2;
    private const long SlotsPerPosition = 2;

    /// <summary>One copied group: its record, its view and its interner entries, and a slot for every eight items.</summary>
    private static long CopiedGroup(int items) => 4 + (items + 7) / 8;

    private static string Names(int width, int without = -1)
        => "(" + string.Join(", ", Enumerable.Range(0, width).Where(i => i != without).Select(i => $"a{i}")) + ")";

    /// <summary>What the weights give for the signatures and bundles the resolved tree holds.</summary>
    private static long Retained(LiftingStorageCensus census)
        => SlotsPerPattern * census.TemplatePatterns + SlotsPerNestedCapture * census.NestedCaptures
            + 4L * census.Groups + census.GroupItemSlots + SlotsPerPosition * (census.OuterPositions + census.NestedPositions);

    private static Algorithm.User[] Readers(LiftingRun run, char prefix = 'G')
        => [.. run.Resolved.Properties.Where(property => property.Name[0] == prefix).Select(static property => Assert.IsType<Algorithm.User>(property.Value))];

    private static ImplicitSignatureTemplate TailOf(Algorithm.User owner)
    {
        var template = Assert.IsType<ImplicitSignatureTemplate>(owner.ParameterPatterns);
        return template.Tail ?? template;
    }

    // ── 1. Owners of one grouped callee ─────────────────────────────────────────────────────────────

    /// <summary>
    /// M owners lift <c>F((a0, …, a(n-1)), b)</c>. Owners with no name of their own hold ONE template; owners that write
    /// <c>a0</c> hold one head each over ONE part without it; owners that write a different name each hold a part, and a
    /// copied group of n - 1 names, each. One bundle forwards all of them, whatever they write.
    /// </summary>
    [Theory]
    [InlineData(4, 2)]
    [InlineData(8, 8)]
    [InlineData(16, 16)]
    [InlineData(32, 32)]
    [InlineData(64, 16)]
    [InlineData(16, 64)]
    public void OwnersOfAGroupedCallee_AreChargedForWhatTheirCollisionsCopy(int width, int owners)
    {
        // The callee's whole signature, built once per resolution, and the one bundle.
        var whole = 2 * SlotsPerPattern + SlotsPerNestedCapture * width + CopiedGroup(width);
        var bundle = SlotsPerPosition * (2 + width);
        var part = 2 * SlotsPerPattern + SlotsPerNestedCapture * (width - 1) + CopiedGroup(width - 1);
        var parts = Math.Min(width, owners);

        var plain = LiftingRun.Of(LiftingAccountingSources.Installed(width, owners));
        Assert.All(Readers(plain), owner => Assert.Equal($"{Names(width)}, b", LiftingStorageCensus.Written(owner.ParameterPatterns)));
        Assert.Single(Readers(plain).Select(static owner => owner.ParameterPatterns).Distinct());
        Assert.Equal((1, 2, width, 1, width), Signatures(plain));

        var same = LiftingRun.Of(LiftingAccountingSources.Installed(width, owners, "same"));
        Assert.All(Readers(same), owner => Assert.Equal($"a0, {Names(width, without: 0)}, b", LiftingStorageCensus.Written(owner.ParameterPatterns)));
        Assert.Single(Readers(same).Select(TailOf).Distinct());
        Assert.Equal(owners, Readers(same).Select(static owner => owner.ParameterPatterns).Distinct().Count());
        Assert.Equal((1 + owners, 2 + owners, width - 1, 1, width - 1), Signatures(same));

        var distinct = LiftingRun.Of(LiftingAccountingSources.Installed(width, owners, "distinct"));
        for (var i = 0; i < owners; i++)
        {
            var name = i % width;
            Assert.Equal($"a{name}, {Names(width, without: name)}, b", LiftingStorageCensus.Written(distinct.Property($"G{i}").ParameterPatterns));
            // An exclusion met again reuses the part the first one built.
            Assert.Same(TailOf(distinct.Property($"G{name}")), TailOf(distinct.Property($"G{i}")));
        }

        Assert.Equal(parts, Readers(distinct).Select(TailOf).Distinct().Count());
        Assert.Equal((parts + owners, 2 * parts + owners, parts * (width - 1), parts, parts * (width - 1)), Signatures(distinct));

        foreach (var run in new[] { plain, same, distinct })
            Assert.Equal((1, 2, width), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));

        Assert.Equal(whole + bundle, plain.Charged);
        Assert.Equal(whole + bundle + part + SlotsPerPattern * owners, same.Charged);
        Assert.Equal(whole + bundle + parts * part + SlotsPerPattern * owners, distinct.Charged);
        // Counted from the trees: what they hold, and the callee's whole signature, which no owner that meets it keeps.
        Assert.Equal(Retained(plain.Census), plain.Charged);
        Assert.Equal(Retained(same.Census) + whole, same.Charged);
        Assert.Equal(Retained(distinct.Census) + whole, distinct.Charged);

        static (int Templates, int Patterns, int Captures, int Groups, int Items) Signatures(LiftingRun run)
            => (run.Census.Templates, run.Census.TemplatePatterns, run.Census.NestedCaptures, run.Census.Groups, run.Census.GroupItems);
    }

    /// <summary>
    /// Doubling the width and the owners together multiplies the copied names by about four, and the charge follows them:
    /// it is never the two positions each signature has. The shared variants grow with the width and the owners only.
    /// </summary>
    [Fact]
    public void TheChargeFollowsTheCopiedNames_NotTheSignaturesPositions()
    {
        var small = LiftingRun.Of(LiftingAccountingSources.Installed(64, 64, "distinct"));
        var large = LiftingRun.Of(LiftingAccountingSources.Installed(128, 128, "distinct"));
        var items = (double)large.Census.GroupItems / small.Census.GroupItems;
        Assert.InRange(items, 4.0, 4.1);
        Assert.InRange((double)large.Charged / small.Charged, 0.9 * items, 1.1 * items);

        var sharedSmall = LiftingRun.Of(LiftingAccountingSources.Installed(64, 64, "same"));
        var sharedLarge = LiftingRun.Of(LiftingAccountingSources.Installed(128, 128, "same"));
        Assert.InRange((double)sharedLarge.Charged / sharedSmall.Charged, 1.5, 2.0);
    }

    /// <summary>
    /// One wide group in a signature's only position. Its owners' parts have one position each, so a charge per position
    /// would be the same for every width.
    /// </summary>
    [Theory]
    [InlineData(8)]
    [InlineData(64)]
    public void OneWideGroup_InASinglePosition_IsChargedForItsWidth(int width)
    {
        const int Owners = 8;
        var names = string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}"));
        var run = LiftingRun.Of($"F(({names})) = a0\n" + string.Concat(Enumerable.Range(0, Owners).Select(i => $"G{i} = F + a{i}\n")) + "1\n");
        Assert.All(Readers(run), owner => Assert.Single(TailOf(owner)));
        Assert.Equal(Owners * (width - 1), run.Census.GroupItems);

        var whole = SlotsPerPattern + SlotsPerNestedCapture * width + CopiedGroup(width);
        var part = SlotsPerPattern + SlotsPerNestedCapture * (width - 1) + CopiedGroup(width - 1);
        Assert.Equal(whole + Owners * (part + SlotsPerPattern) + SlotsPerPosition * (1 + width), run.Charged);
        Assert.Equal(Retained(run.Census) + whole, run.Charged);
    }

    /// <summary>Flat signatures keep their charge: an owner that meets a flat callee copies one pattern less, never a group.</summary>
    [Theory]
    [InlineData(8, 8)]
    [InlineData(32, 16)]
    public void FlatSignatures_KeepTheirCharge(int width, int owners)
    {
        var names = string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}"));
        var run = LiftingRun.Of($"F({names}) = a0\n" + string.Concat(Enumerable.Range(0, owners).Select(i => $"G{i} = F + a{i}\n")) + "1\n");
        Assert.Equal((0, 0, 0), (run.Census.Groups, run.Census.NestedCaptures, run.Census.NestedPositions));
        Assert.Equal(
            SlotsPerPattern * (width + owners * (width - 1) + owners) + SlotsPerPosition * width,
            run.Charged);
    }

    /// <summary>
    /// A chain <c>G(i) = G(i - 1) + x(i)</c> over one grouped callee. Each signature is its own names over the one part that
    /// holds the group, and the bundle that calls it is those names' arguments over the one bundle of that part. So a link
    /// is charged for its names alone, however wide the group is. The group is copied once, and rebuilt once for the
    /// callee's own list and once for the part.
    /// </summary>
    [Theory]
    [InlineData(3, 2)]
    [InlineData(3, 4)]
    [InlineData(64, 4)]
    [InlineData(16, 12)]
    public void AComposedSignature_IsChargedForItsNames_AndTheSharedGroupOnce(int width, int links)
    {
        var names = string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}"));
        var run = LiftingRun.Of($"F(({names})) = a0\nG0 = F + x0\n"
            + string.Concat(Enumerable.Range(1, links - 1).Select(i => $"G{i} = G{i - 1} + x{i}\n")) + "1\n");
        var chain = Enumerable.Range(0, links).Select(i => run.Property($"G{i}")).ToArray();
        for (var i = 0; i < links; i++)
        {
            var own = string.Concat(Enumerable.Range(0, i + 1).Reverse().Select(static name => $"x{name}, "));
            Assert.Equal($"{own}({names})", LiftingStorageCensus.Written(chain[i].ParameterPatterns));
            Assert.Same(TailOf(chain[0]), TailOf(chain[i]));
        }

        Assert.Equal($"({names})", LiftingStorageCensus.Written(LiftingRun.ArgumentsOf(chain[0])));
        Assert.Single(chain[1..].Select(static link => Assert.IsType<OutputBundle>(LiftingRun.ArgumentsOf(link).Tail)).Distinct());

        // Link i has i + 1 names of its own list, and calls a callee with i of them.
        var (listed, passed) = (links * (links + 1) / 2, links * (links - 1) / 2);
        Assert.Equal((links + 1, 1 + listed, width, 1), (run.Census.Templates, run.Census.TemplatePatterns, run.Census.NestedCaptures, run.Census.Groups));
        Assert.Equal((links + 1, 2 + passed, 2 * width), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
        Assert.Equal(
            SlotsPerPattern * (1 + listed) + SlotsPerNestedCapture * width + CopiedGroup(width) + SlotsPerPosition * (2 + passed + 2 * width),
            run.Charged);
        Assert.Equal(Retained(run.Census), run.Charged);
    }

    /// <summary>
    /// What a collision leaves of a group: a sequence of one is its item, a list of one stays a list, a group with no name
    /// left disappears, and an unaffected group is the callee's own copy, shared and charged once.
    /// </summary>
    [Fact]
    public void AGroupThatLosesItsNames_KeepsItsKind_OrDisappears()
    {
        var run = LiftingRun.Of("F((a, b), [c, d], (e, f), (g, h)) = a\nG = F + a + c + e + f\nH = F + e + f\n1\n");
        Assert.Equal("a, c, e, f, b, [d], (g, h)", LiftingStorageCensus.Written(run.Property("G").ParameterPatterns));
        Assert.Equal("e, f, (a, b), [c, d], (g, h)", LiftingStorageCensus.Written(run.Property("H").ParameterPatterns));
        Assert.Same(run.Property("G").ParameterPatterns[^1], run.Property("H").ParameterPatterns[^1]);

        // The callee's four groups and 8 names; G's part b, [d], (g, h) with one new group; H's part with no new group; the
        // two heads of four and two names; and one bundle of four groups of two.
        var whole = 4 * SlotsPerPattern + 8 * SlotsPerNestedCapture + 4 * CopiedGroup(2);
        var left = 3 * SlotsPerPattern + 3 * SlotsPerNestedCapture + CopiedGroup(1);
        var unaffected = 3 * SlotsPerPattern + 6 * SlotsPerNestedCapture;
        Assert.Equal(whole + left + unaffected + 6 * SlotsPerPattern + SlotsPerPosition * (4 + 8), run.Charged);
    }

    // ── 2. A recursive ring and its final origins ───────────────────────────────────────────────────

    /// <summary>
    /// A ring of M formulas over two callees with the same N pairs in one outer group. Settling the ring builds the two
    /// callees' signatures only; each member's FINAL signature is its own copy of the outer group and all N pairs, because
    /// its captures name the sources of the cycle. Every copy, its captures and its bundle are charged.
    /// </summary>
    [Theory]
    [InlineData(2, 2)]
    [InlineData(8, 4)]
    [InlineData(16, 8)]
    [InlineData(8, 16)]
    public void AGroupedRing_IsChargedForEachMembersFinalSignature(int pairs, int members)
    {
        var run = LiftingRun.Of(LiftingAccountingSources.Replay(pairs, members, 0));
        var group = "((" + string.Join("), (", Enumerable.Range(0, pairs).Select(i => $"a{i}, b{i}")) + "))";
        var ring = Readers(run, 'F');
        Assert.Equal(members, ring.Length);
        Assert.All(ring, member => Assert.Equal(group, LiftingStorageCensus.Written(member.ParameterPatterns)));
        Assert.All(ring, member => Assert.All(ParameterPattern.FlattenCaptures(member.ParameterPatterns), capture =>
        {
            var origin = Assert.IsType<ParameterCycleOrigin>(capture.InferredProvenance?.CycleOrigin);
            Assert.Equal(members, origin.Members.Count);
            Assert.Equal(["X", "Y"], origin.Roots.Select(static root => root.Provider));
        }));

        Assert.Equal((members, members, 2 * members * pairs), (run.Census.Templates, run.Census.TemplatePatterns, run.Census.NestedCaptures));
        Assert.Equal((members * (1 + pairs), 3 * members * pairs), (run.Census.Groups, run.Census.GroupItems));
        // One bundle for each member's signature, and one for each callee.
        Assert.Equal((members + 2, members + 2, 3 * (members + 2) * pairs), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));

        var signature = SlotsPerPattern + 2 * SlotsPerNestedCapture * pairs + CopiedGroup(pairs) + pairs * CopiedGroup(2);
        Assert.Equal((members + 2) * (signature + SlotsPerPosition * (1 + 3 * pairs)), run.Charged);
        Assert.Equal(Retained(run.Census) + 2 * signature, run.Charged);

        // Every merge of a list reads its pairs and their names. Each callee's list is read once before the first round.
        // The round then merges each pair of lists it meets, two in a ring of two and three in a longer one, and has
        // charged every node of them. Sealing merges two lists for each member, and has charged their names.
        var (list, met) = (3 * pairs, members == 2 ? 2 : 3);
        Assert.Equal(list * (2 + 2 * met + 2 * members), run.Observed.LiftedGroupItemsRead);
        Assert.Equal(list * 2 * met + 2 * members * (2 * pairs - 1), run.Observed.LiftedGroupItemsPrepaid);
    }

    /// <summary>
    /// Sealing copies a group only when an origin inside it changes. Both callees supply <c>(a, b)</c>, so each member gets
    /// its own copy that names both sources. Only <c>X</c> supplies <c>[c, d]</c>, so its captures stay X's own, and both
    /// members hold the callee's one copy of that group.
    /// </summary>
    [Fact]
    public void SealingARing_SharesAGroupWhoseOriginsStay()
    {
        var run = LiftingRun.Of("X((a, b), [c, d]) = a\nY((a, b)) = a\nF0 = F1 + X\nF1 = F0 + Y\n1\n");
        var (first, second) = (run.Property("F0").ParameterPatterns, run.Property("F1").ParameterPatterns);
        Assert.Equal("(a, b), [c, d]", LiftingStorageCensus.Written(first));
        Assert.Equal("(a, b), [c, d]", LiftingStorageCensus.Written(second));
        Assert.NotSame(first[0], second[0]);
        Assert.Same(first[1], second[1]);
        Assert.Equal(["X", "Y"], Assert.IsType<ParameterCycleOrigin>(
            ParameterPattern.FlattenCaptures(first)[0].InferredProvenance?.CycleOrigin).Roots.Select(static root => root.Provider));
        Assert.Null(ParameterPattern.FlattenCaptures(first)[2].InferredProvenance?.CycleOrigin);

        // Two members' copies of (a, b) and one copy of [c, d] are in the trees.
        Assert.Equal((2, 4, 8, 3), (run.Census.Templates, run.Census.TemplatePatterns, run.Census.NestedCaptures, run.Census.Groups));
        // A ring whose names all have one source seals its members over the callee's own template: nothing is copied.
        var single = LiftingRun.Of("X((a, b), [c, d]) = a\nF0 = F1 + X\nF1 = F2 + 1\nF2 = F0 + 2\n1\n");
        Assert.Single(Readers(single, 'F').Select(static member => member.ParameterPatterns).Distinct());
        Assert.Equal((1, 2, 4, 2), (single.Census.Templates, single.Census.TemplatePatterns, single.Census.NestedCaptures, single.Census.Groups));
        Assert.Equal(Retained(single.Census), single.Charged);
    }

    /// <summary>
    /// Readers of the ring add no signature: each lifts every member, and the first member's list is the merged one. What a
    /// reader adds is the visit of every group of every member, so its work grows with the width, and it is charged.
    /// </summary>
    [Theory]
    [InlineData(8, 8)]
    [InlineData(32, 8)]
    [InlineData(8, 16)]
    public void AReaderOfARing_IsChargedForTheGroupsItMerges(int pairs, int members)
    {
        const int Few = 4, Many = 12;
        var few = LiftingRun.Of(LiftingAccountingSources.Replay(pairs, members, Few));
        var many = LiftingRun.Of(LiftingAccountingSources.Replay(pairs, members, Many));
        Assert.Equal(Few, Orders(few));
        Assert.Equal(Many, Orders(many));
        Assert.Equal(few.Charged, many.Charged);
        Assert.Equal(Retained(few.Census), Retained(many.Census));

        // Three item visits for each pair: the pair in the outer group and its two names, for every member and reader.
        var visits = (long)(Many - Few) * members * 3 * pairs;
        Assert.Equal(visits, many.Observed.LiftedGroupItemsRead - few.Observed.LiftedGroupItemsRead);
        Assert.InRange(many.WorkAdded - few.WorkAdded, visits, visits + 64L * (Many - Few) * members);

        static int Orders(LiftingRun run) => Readers(run, 'H').Select(static reader => string.Join(' ', Leaves(Assert.Single(reader.Output)))).Distinct().Count();

        static IEnumerable<string> Leaves(Expr row) => row switch
        {
            Expr.Binary binary => Leaves(binary.Left).Concat(Leaves(binary.Right)),
            Expr.Call { Function: Expr.Resolve callee } => [callee.Name],
            _ => throw new InvalidOperationException($"A reader's row holds a {row.GetType().Name}."),
        };
    }

    /// <summary>
    /// Moving the declarations changes no binding, so every signature, every origin and every charge stays. The rows are
    /// reversed: the ring is then met at its other end, and its readers before it. Only the order in which an origin lists
    /// its members and sources follows the text, so the sets are compared.
    /// </summary>
    [Theory]
    [InlineData(4, 4, 6)]
    [InlineData(8, 8, 8)]
    public void DeclarationOrder_ChangesNoSignatureAndNoCharge(int pairs, int members, int readers)
    {
        var source = LiftingAccountingSources.Replay(pairs, members, readers);
        var lines = source.Split('\n', StringSplitOptions.RemoveEmptyEntries);
        var written = LiftingRun.Of(source);
        var reversed = LiftingRun.Of(string.Join('\n', lines[..^1].Reverse()) + "\n" + lines[^1] + "\n");
        Assert.NotEqual(written.Resolved.Properties[0].Name, reversed.Resolved.Properties[0].Name);

        foreach (var property in written.Resolved.Properties)
        {
            var (left, right) = (written.Property(property.Name).ParameterPatterns, reversed.Property(property.Name).ParameterPatterns);
            Assert.Equal(LiftingStorageCensus.Written(left), LiftingStorageCensus.Written(right));
            Assert.Equal(Origins(left), Origins(right));
        }

        Assert.Equal(written.Charged, reversed.Charged);

        static string[] Origins(IReadOnlyList<ParameterPattern> patterns)
            => [.. ParameterPattern.FlattenCaptures(patterns).Select(static capture => capture.InferredProvenance?.CycleOrigin is { } cycle
                ? $"{capture.Name}: {string.Join(' ', cycle.Members.Select(static member => member.Path).Order(StringComparer.Ordinal))} from {string.Join(' ', cycle.Roots.Select(static root => root.Provider).Order(StringComparer.Ordinal))}"
                : capture.Name)];
    }

    /// <summary>
    /// A round charges every node of the callees it composes from, before it composes. In this ring the rounds copy
    /// groups: <c>F0</c> writes <c>a</c>, so it keeps <c>(b, c)</c> of the group it lifts. That storage is covered by the
    /// round's own charge as far as it goes, so what the weights give is charged once: in part by the rounds, and the rest
    /// by the copies.
    /// </summary>
    [Fact]
    public void GroupsThatRoundsCopy_AreNotChargedTwice()
    {
        var run = LiftingRun.Of("X((a, b, c)) = a\nF0 = F1 + a\nF1 = F0 + X\n1\n");
        Assert.Equal("a, (b, c)", LiftingStorageCensus.Written(run.Property("F0").ParameterPatterns));
        Assert.Equal("a, (b, c)", LiftingStorageCensus.Written(run.Property("F1").ParameterPatterns));

        // Once X's list is known, a round meets 3 nodes inside groups for each member, and each then copies (b, c) at a
        // higher cost. The next round meets 2 for F0 and 5 for F1, and lists two names inside a group, 4 slots, for each.
        var observed = run.Observed;
        Assert.Equal(3 + 3 + 2 + 4, observed.LiftingStorageUnitsPrepaid);
        Assert.Equal(
            SlotsPerPattern * (observed.SignatureTemplateSlotsBuilt + observed.OwnerSignatureHeadSlots)
                + SlotsPerNestedCapture * observed.SignatureNestedCapturesIndexed + observed.SignatureGroupStorageUnits
                + SlotsPerPosition * (observed.ImplicitArgumentSlotsBuilt + observed.ImplicitArgumentNestedSlotsBuilt),
            observed.LiftingStorageUnitsCharged + observed.LiftingStorageUnitsPrepaid);
    }

    // ── 3. The interner's own accounting ────────────────────────────────────────────────────────────

    private static StaticQueryResourceBudget Ledger(long slots = long.MaxValue / 2)
        => new(new StaticQueryLimits(long.MaxValue, 64, MaxStorageUnits: slots));

    private static CaptureParameterPattern Capture(string name) => new(name);

    private static SequenceValueParameterPattern Group(params ParameterPattern[] items) => new(items);

    /// <summary>
    /// Filtering (a, (a, b0, …, b7)) after a keeps two temporary lists live while it builds the inner copy.
    /// The outer sequence collapses. Only the inner copy should remain charged after the merge.
    /// </summary>
    [Fact]
    public void NestedFilters_ReserveTheirListsBeforeGrowth_AndReleaseOnEveryExit()
    {
        var merge = typeof(ImplicitArgumentResolver)
            .GetMethod("MergeLiftedTail", System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Static)!
            .CreateDelegate<Func<IReadOnlyList<IReadOnlyList<ParameterPattern>>, ImplicitSignatureTemplateInterner, IReadOnlyList<ParameterPattern>>>();
        var items = new CountedPatternItems([Capture("a"), .. Enumerable.Range(0, 8).Select(i => Capture($"b{i}"))]);
        IReadOnlyList<IReadOnlyList<ParameterPattern>> inputs = [[Capture("a"), Group(Capture("a"), new SequenceValueParameterPattern(items))]];
        IReadOnlyList<ParameterPattern> Merge(StaticQueryResourceBudget ledger, CancellationToken token = default)
            => merge(inputs, new ImplicitSignatureTemplateInterner(null, ledger, token));

        const long Temporary = 2 + 3; // Each list and array header, plus one slot per eight references of capacity.
        var admitted = Ledger(Temporary + CopiedGroup(8));
        Assert.Equal("a, (b0, b1, b2, b3, b4, b5, b6, b7)", LiftingStorageCensus.Written(Merge(admitted)));
        Assert.Equal((Temporary + CopiedGroup(8), CopiedGroup(8)), (admitted.PeakStorageUnits, admitted.StorageUnits));

        items.Reads = 0;
        var tight = Ledger(Temporary - 1);
        Assert.Equal(StaticQueryBoundKind.Envelope, Assert.Throws<StaticQueryLimitExceededException>(() => Merge(tight)).Bound);
        Assert.Equal((true, 1, 0L), (tight.IsFailed, items.Reads, tight.StorageUnits));

        using var cancellation = new CancellationTokenSource();
        items.OnRead = index => { if (index == 1) cancellation.Cancel(); };
        var cancelled = Ledger();
        Assert.ThrowsAny<OperationCanceledException>(() => Merge(cancelled, cancellation.Token));
        Assert.Equal((true, Temporary, 0L), (cancelled.IsFailed, cancelled.PeakStorageUnits, cancelled.StorageUnits));
    }

    /// <summary>
    /// A group is charged before it is read: a ledger with room for its copy makes one copy, and one that is a slot short is
    /// failed with the host's list unread. The group and its copy are then known, and neither is copied again.
    /// </summary>
    [Fact]
    public void AGroup_IsChargedBeforeItIsRead_AndCopiedOnce()
    {
        const int Width = 20;
        var items = new CountedPatternItems([.. Enumerable.Range(0, Width).Select(i => Capture($"a{i}"))]);
        var group = new SequenceValueParameterPattern(items);

        var ledger = Ledger(CopiedGroup(Width));
        var interner = new ImplicitSignatureTemplateInterner(null, ledger, CancellationToken.None);
        var copy = interner.Freeze(group);
        Assert.Equal((CopiedGroup(Width), Width), (ledger.MetadataUnits, items.Reads));
        Assert.Same(copy, interner.Freeze(group));
        Assert.Same(copy, interner.Freeze(copy));
        Assert.Equal((CopiedGroup(Width), Width), (ledger.MetadataUnits, items.Reads));

        items.Reads = 0;
        var tight = Ledger(CopiedGroup(Width) - 1);
        var refusal = Assert.Throws<StaticQueryLimitExceededException>(
            () => new ImplicitSignatureTemplateInterner(null, tight, CancellationToken.None).Freeze(group));
        Assert.Equal(StaticQueryBoundKind.Envelope, refusal.Bound);
        Assert.Equal((true, 0L, 0), (tight.IsFailed, tight.MetadataUnits, items.Reads));
    }

    /// <summary>
    /// Signatures over one group share the group and each lists its captures again: a template, and a head that is copied
    /// when its signature is extended. A shared tail's captures are listed by the tail alone.
    /// </summary>
    [Fact]
    public void ASharedGroup_IsCopiedOnce_AndItsCapturesAreChargedToEverySignatureThatListsThem()
    {
        var ledger = Ledger();
        var observed = new FrontEndTraversalObservations();
        var interner = new ImplicitSignatureTemplateInterner(observed, ledger, CancellationToken.None);
        var expected = 0L;
        void Charged(long units)
        {
            expected += units;
            Assert.Equal((expected, expected), (ledger.MetadataUnits, observed.LiftingStorageUnitsCharged));
        }

        // (a, b, [c, d]) is two groups and four captures.
        var group = interner.Freeze(Group(Capture("a"), Capture("b"), new ListValueParameterPattern([Capture("c"), Capture("d")])));
        Charged(CopiedGroup(3) + CopiedGroup(2));
        _ = interner.InternFlat([group]);
        Charged(SlotsPerPattern + 4 * SlotsPerNestedCapture);
        _ = interner.InternFlat([group]);
        Charged(0);
        var tail = interner.InternFlat([group, Capture("x")]);
        Charged(2 * SlotsPerPattern + 4 * SlotsPerNestedCapture);

        var head = interner.Compose([Capture("y")], tail);
        Charged(SlotsPerPattern);
        var grouped = interner.Freeze(Group(Capture("p"), Capture("q")));
        Charged(CopiedGroup(2));
        var extended = interner.Compose([grouped], head);
        Charged(2 * SlotsPerPattern + 2 * SlotsPerNestedCapture);
        var again = interner.Compose([Capture("z")], extended);
        Charged(3 * SlotsPerPattern + 2 * SlotsPerNestedCapture);
        Assert.Same(tail, again.Tail);
        Assert.Equal("z, (p, q), y, (a, b, [c, d]), x", LiftingStorageCensus.Written(again));
    }

    /// <summary>
    /// A host can share one group along many paths, and a signature's facts list its captures along every one. The charge
    /// counts those, so 2^10 of them are charged in full, and a signature with 2^90 is refused before anything lists them.
    /// </summary>
    [Fact]
    public void AGroupSharedAlongManyPaths_IsChargedForEveryListedCapture()
    {
        static ParameterPattern Doubled(int levels)
        {
            ParameterPattern pattern = Capture("x");
            for (var level = 0; level < levels; level++)
                pattern = Group(pattern, pattern);
            return pattern;
        }

        var ledger = Ledger();
        var template = new ImplicitSignatureTemplateInterner(null, ledger, CancellationToken.None).InternFlat([Doubled(10)]);
        Assert.Equal(10 * CopiedGroup(2) + SlotsPerPattern + 1024 * SlotsPerNestedCapture, ledger.MetadataUnits);
        Assert.Equal(1024, template.Facts.CaptureCount);

        var refusing = Ledger();
        Assert.Throws<StaticQueryLimitExceededException>(
            () => new ImplicitSignatureTemplateInterner(null, refusing, CancellationToken.None).InternFlat([Doubled(90)]));
        Assert.Equal((true, 90 * CopiedGroup(2)), (refusing.IsFailed, refusing.MetadataUnits));
    }

    /// <summary>
    /// What a round paid for its callees' nested nodes is spent on what its composition builds and reads inside groups, and
    /// on nothing else: not on a pattern of the signature itself, and not on anything built after the composition.
    /// </summary>
    [Fact]
    public void ARoundsCharge_IsSpentInsideItsOwnComposition()
    {
        var ledger = Ledger();
        var observed = new FrontEndTraversalObservations();
        var interner = new ImplicitSignatureTemplateInterner(observed, ledger, CancellationToken.None);
        ParameterPattern Wide(char name) => Group([.. Enumerable.Range(0, 8).Select(i => Capture($"{name}{i}"))]);

        interner.Prepay(CopiedGroup(8) + 1);
        interner.ReadGroup(4);
        var group = interner.Freeze(Wide('a'));
        Assert.Equal((0L, 0L), (ledger.MetadataUnits, ledger.WorkCharged));
        interner.ReadGroup(4);
        _ = interner.InternFlat([group]);
        var template = SlotsPerPattern + 8 * SlotsPerNestedCapture - 1;
        // Eight items were read, six of them paid for; a template's own pattern is one more step.
        Assert.Equal((template, 8 - (CopiedGroup(8) + 1) + 1), (ledger.MetadataUnits, ledger.WorkCharged));
        Assert.Equal((template, CopiedGroup(8) + 1), (observed.LiftingStorageUnitsCharged, observed.LiftingStorageUnitsPrepaid));

        interner.Prepay(1000);
        interner.Prepay(0);
        _ = interner.Freeze(Wide('b'));
        interner.ReadGroup(8);
        Assert.Equal((template + CopiedGroup(8), 8 - (CopiedGroup(8) + 1) + 1 + 8), (ledger.MetadataUnits, ledger.WorkCharged));
    }
}
