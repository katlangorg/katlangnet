namespace KatLang.Tests;

/// <summary>
/// THE STORAGE OF REBUILT ARGUMENTS. A callee's structural group is rebuilt around the caller's bindings (FWD-02), so one
/// argument position can hold a whole sequence or list, and every position inside it is a new expression in a new array.
/// Formula lifting and closed bare forwarding therefore charge every position they build, at any depth, and not only the
/// bundle's own: <c>F((a0, …, a(n-1)))</c> read by M closed bodies costs M(n + 1) positions, as <c>F(a0, …, a(n-1))</c>
/// costs Mn. Every count below is taken by reference identity from the trees (<see cref="LiftingStorageCensus"/>), never
/// from the counters the resolver computes its charge from.
/// </summary>
public class LiftingStorageArgumentTests
{
    /// <summary>The ledger slots of one built argument position: its expression and its place in its array.</summary>
    private const long SlotsPerPosition = 2;

    // ── 1. Formula lifting in closed bodies ─────────────────────────────────────────────────────────

    /// <summary>
    /// M closed bodies read one callee, whose N parameters stand in one group or side by side. A closed body keeps its own
    /// bundle, so both shapes are built M times: M·N flat positions, or M groups of N. Three parameters and two readers are
    /// small enough to check by hand: 2 · (1 + 3) positions, 16 slots.
    /// </summary>
    [Theory]
    [InlineData(3, 2)]
    [InlineData(8, 8)]
    [InlineData(16, 8)]
    [InlineData(32, 8)]
    [InlineData(8, 32)]
    [InlineData(32, 32)]
    public void ClosedReaders_AreChargedForEveryPosition_OfAGroupedCalleeAndOfAFlatOne(int width, int readers)
    {
        var flat = LiftingRun.Of(LiftingAccountingSources.Enclosed(width, readers));
        Assert.Equal((readers, readers * width, 0), (flat.Census.Bundles, flat.Census.OuterPositions, flat.Census.NestedPositions));
        Assert.Equal(readers * width, flat.Census.ArgumentNodes);
        Assert.Equal(SlotsPerPosition * readers * width, flat.Charged);

        var grouped = LiftingRun.Of(LiftingAccountingSources.Enclosed(width, readers, grouped: true));
        Assert.Equal((readers, readers, readers * width), (grouped.Census.Bundles, grouped.Census.OuterPositions, grouped.Census.NestedPositions));
        Assert.Equal(readers * (1 + width), grouped.Census.ArgumentNodes);
        Assert.Equal(SlotsPerPosition * readers * (1 + width), grouped.Charged);

        // The ledger received the charge: the two programs differ in nothing else resolution stores.
        Assert.Equal(grouped.Charged - flat.Charged, grouped.MetadataAdded - flat.MetadataAdded);
        Assert.Equal(0, grouped.Census.Templates + flat.Census.Templates);
        // The resolver's own counters report what the trees hold.
        foreach (var run in new[] { flat, grouped })
            Assert.Equal((run.Census.OuterPositions, run.Census.NestedPositions),
                (run.Observed.ImplicitArgumentSlotsBuilt, run.Observed.ImplicitArgumentNestedSlotsBuilt));
    }

    /// <summary>The written shape and order of a rebuilt group, and the value of a program that runs it.</summary>
    [Fact]
    public void AGroupedCallee_IsGivenItsGroupInWrittenOrder()
    {
        var grouped = LiftingRun.Of(LiftingAccountingSources.Enclosed(3, 2, grouped: true));
        var outer = grouped.Property("Outer");
        Assert.All(outer.Properties, property => Assert.Equal("(a0, a1, a2)",
            LiftingStorageCensus.Written(LiftingRun.ArgumentsOf(Assert.IsType<Algorithm.User>(property.Value)))));
        Assert.NotSame(LiftingRun.ArgumentsOf(LiftingRun.PropertyOf(outer, "G0")), LiftingRun.ArgumentsOf(LiftingRun.PropertyOf(outer, "G1")));

        const string program = "F((a, b, c)) = 100 * a + 10 * b + c\nOuter(a, b, c) = {\n    G() = F + 1000\n    G\n}\nOuter(1, 2, 3)";
        _ = SourceProvenance.ParseValid(program);
        Assert.Equal("1123", KatLangEngine.Run(program).ToDisplayString());
    }

    /// <summary>
    /// A list with a collector inside it, beside a sequence: a list position is rebuilt as a list, the collecting binding is
    /// spread into it, and every position inside either group is charged. A repeated name fills every written position.
    /// </summary>
    [Theory]
    [InlineData("[a, *rest], b", "[a, *rest], b", "[a, rest*], b", 2, 2)]
    [InlineData("([a, *rest], b), c", "[a, *rest], b, c", "([a, rest*], b), c", 2, 4)]
    [InlineData("(a, b), [a, b], a", "a, b", "(a, b), [a, b], a", 3, 4)]
    [InlineData("(a, a, b)", "a, b", "(a, a, b)", 1, 3)]
    [InlineData("[], [[a]]", "a", "[], [[a]]", 2, 2)]
    public void NestedGroups_AreRebuiltAsWritten_AndEveryPositionIsCharged(string callee, string caller, string arguments, int outer, int nested)
    {
        const int Readers = 4;
        var source = $"F({callee}) = a\nOuter({caller}) = {{\n"
            + string.Concat(Enumerable.Range(0, Readers).Select(i => $"    G{i}() = F + {i}\n")) + "    a\n}\n1\n";
        _ = SourceProvenance.ParseValid(source);

        var run = LiftingRun.Of(source);
        Assert.All(run.Property("Outer").Properties, property => Assert.Equal(arguments,
            LiftingStorageCensus.Written(LiftingRun.ArgumentsOf(Assert.IsType<Algorithm.User>(property.Value)))));
        Assert.Equal((Readers, Readers * outer, Readers * nested), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
        Assert.Equal(SlotsPerPosition * Readers * (outer + nested), run.Charged);
    }

    /// <summary>The lifted call of a callee that takes a list with a collector gives what the written call gives.</summary>
    [Fact]
    public void ALiftedListWithACollector_EvaluatesLikeTheWrittenCall()
    {
        const string callee = "F([a, *rest], (b, c)) = [a, rest.count, b, c]\n";
        const string lifted = callee + "Outer([a, *rest], b, c) = {\n    G() = [F][0]\n    G\n}\nOuter([7, 8, 9], 1, 2)";
        const string written = callee + "F([7, 8, 9], (1, 2))";
        _ = SourceProvenance.ParseValid(lifted);
        _ = SourceProvenance.ParseValid(written);
        Assert.Equal("[7, 2, 1, 2]", KatLangEngine.Run(written).ToDisplayString());
        Assert.Equal(KatLangEngine.Run(written).ToDisplayString(), KatLangEngine.Run(lifted).ToDisplayString());
    }

    // ── 2. Closed bare forwarding ───────────────────────────────────────────────────────────────────

    [Fact]
    public void BareForwarding_PreservesANestedCollectorAndEveryRepeatedPosition()
    {
        const string definitions = "F([a, *rest], (b, b)) = [a, rest, b]\nG([a, *rest], (b, b)) = F\n";
        const string source = definitions + "G([7, 8, 9], (3, 3))\n";
        _ = SourceProvenance.ParseValid(source);
        Assert.Equal("[7, [8, 9], 3]", KatLangEngine.Run(source).ToDisplayString());

        var run = LiftingRun.Of(definitions + "1\n");
        Assert.Equal("[a, rest*], (b, b)", LiftingStorageCensus.Written(LiftingRun.ArgumentsOf(run.Property("G"))));
        // The spread and its parameter are two nodes in one position.
        Assert.Equal((2, 4, 7), (run.Census.OuterPositions, run.Census.NestedPositions, run.Census.ArgumentNodes));
        Assert.Equal(SlotsPerPosition * (2 + 4), run.Charged);
    }

    /// <summary>
    /// A callee with K separately written groups of one contract, forwarded to by M bare rows. The groups agree but are
    /// K pattern objects, so each row rebuilds all K: M·K groups of N positions. Two names, two groups and one row give
    /// 2 + 4 positions.
    /// </summary>
    [Theory]
    [InlineData(2, 2, 1)]
    [InlineData(8, 4, 4)]
    [InlineData(16, 4, 4)]
    [InlineData(32, 4, 4)]
    [InlineData(8, 16, 4)]
    [InlineData(8, 4, 16)]
    public void BareRows_AreChargedForEveryPosition_OfEverySeparatelyWrittenGroup(int width, int groups, int rows)
    {
        var run = LiftingRun.Of(LiftingAccountingSources.Nested(width, groups, rows));
        var row = run.Property("G0");
        var arguments = LiftingRun.ArgumentsOf(row);
        var group = "(" + string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}")) + ")";
        Assert.Equal(string.Join(", ", Enumerable.Repeat(group, groups)), LiftingStorageCensus.Written(arguments));
        Assert.Equal(groups, arguments.Distinct(ReferenceEqualityComparer.Instance).Count());

        Assert.Equal((rows, rows * groups, rows * groups * width), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
        Assert.Equal(rows * groups * (1 + width), run.Census.ArgumentNodes);
        Assert.Equal(SlotsPerPosition * rows * groups * (1 + width), run.Charged);
    }

    /// <summary>
    /// The same row over a callee whose K positions hold ONE pattern object — only a host builds it — rebuilds that group
    /// once: K positions read one expression, and nothing below it is built or charged again. Contract equality is not
    /// what shares it: the separately written groups above have the same contract.
    /// </summary>
    [Fact]
    public void OnePatternObjectInEveryPosition_IsRebuiltOnce()
    {
        const int Width = 8, Groups = 4, Rows = 4;
        var syntax = SourceProvenance.ParseSyntaxValidRoot(LiftingAccountingSources.Nested(Width, Groups, Rows));
        var callee = LiftingRun.PropertyOf(syntax, "F");
        var shared = callee with { ParameterPatterns = [.. Enumerable.Repeat(callee.ParameterPatterns[0], Groups)] };
        var run = LiftingRun.Of(syntax with
        {
            Properties = [.. syntax.Properties.Select(property => property.Name == "F" ? property with { Value = shared } : property)],
        });

        var arguments = LiftingRun.ArgumentsOf(run.Property("G0"));
        Assert.Equal(Groups, arguments.Count);
        Assert.Single(arguments.Distinct(ReferenceEqualityComparer.Instance));
        Assert.Equal((Rows, Rows * Groups, Rows * Width), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
        Assert.Equal(Rows * (1 + Width), run.Census.ArgumentNodes);
        Assert.Equal(SlotsPerPosition * Rows * (Groups + Width), run.Charged);
    }

    /// <summary>A bare row that reads flat parameters is charged as before: one position for each argument it passes.</summary>
    [Theory]
    [InlineData(4, 2)]
    [InlineData(32, 8)]
    public void FlatBareRows_KeepTheirCharge(int width, int rows)
    {
        var names = string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}"));
        var run = LiftingRun.Of($"F({names}, *more) = a0\n" + string.Concat(Enumerable.Range(0, rows).Select(i => $"G{i}({names}) = F\n")) + "1\n");
        // Nothing of the rows' own supplies the collector, so it is given no argument.
        Assert.Equal((rows, rows * width, 0), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
        Assert.Equal(SlotsPerPosition * rows * width, run.Charged);
    }

    // ── 3. One bundle for every reader that can share it ────────────────────────────────────────────

    /// <summary>
    /// Open readers of one grouped callee share one bundle (FE-3), so its nested positions are built and charged once
    /// however many readers hold it, and a reader added later is charged nothing for it.
    /// </summary>
    [Fact]
    public void OpenReaders_ShareOneRebuiltGroup()
    {
        var few = LiftingRun.Of(LiftingAccountingSources.Installed(16, 4));
        var many = LiftingRun.Of(LiftingAccountingSources.Installed(16, 64));
        foreach (var run in new[] { few, many })
        {
            Assert.Equal((1, 2, 16), (run.Census.Bundles, run.Census.OuterPositions, run.Census.NestedPositions));
            Assert.Single(run.Resolved.Properties.Where(static property => property.Name.StartsWith('G'))
                .Select(static property => LiftingRun.ArgumentsOf(Assert.IsType<Algorithm.User>(property.Value))).Distinct());
        }

        Assert.Equal(few.Charged, many.Charged);
    }
}
