namespace KatLang.Tests;

/// <summary>
/// THE REFUSAL OF AN OVER-BUDGET LIFTING. A program whose rebuilt arguments or copied signatures do not fit its envelope is
/// refused while resolution builds them, by the ordinary unpositioned <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>:
/// nothing is published, the root is a placeholder no run evaluates, and the rest is never built. Every family has one fixed
/// envelope that refuses it and one that admits it; a charge of a bundle's or a signature's own positions alone would admit
/// each of them under both.
/// </summary>
public class LiftingStorageRefusalTests
{
    private const long KiB = 1024;
    private const long Generous = 8 * 1024 * KiB;
    private const string ModuleHost = "modules.example";

    /// <summary>Each family's program at a size, and the envelope that refuses the full size.</summary>
    public static TheoryData<string, long> Families => new()
    {
        { "lifted groups", 2560 * KiB },
        { "forwarded groups", 3584 * KiB },
        { "distinct collisions", 3072 * KiB },
        { "recursive ring", 2048 * KiB },
    };

    private static string Program(string family, bool small = false) => family switch
    {
        "lifted groups" => LiftingAccountingSources.Enclosed(small ? 64 : 512, 32, grouped: true),
        "forwarded groups" => LiftingAccountingSources.Nested(small ? 16 : 128, 8, 16),
        "distinct collisions" => LiftingAccountingSources.Installed(small ? 32 : 256, 64, "distinct"),
        "recursive ring" => LiftingAccountingSources.Replay(small ? 8 : 64, 16, 0),
        _ => throw new ArgumentOutOfRangeException(nameof(family), family, null),
    };

    private static RunOptions Envelope(long bytes) => new() { SourceProcessingLimits = new() { MaxStaticStructureBytes = bytes } };

    private static string StorageRefusal(long bytes)
        => $"Static structure analysis exceeded its resource bound. The static operation exceeded its metadata storage bound ({bytes / 64} slots). "
            + StaticStructureAdmission.EnvelopeSentence;

    // ── 1. The public routes ────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// The full program under its tight envelope: one error, in the storage bound's words, raised while implicit-argument
    /// resolution runs, and the same refusal from the engine. A small program of the family is admitted there.
    /// </summary>
    [Theory]
    [MemberData(nameof(Families))]
    public void AnOverBudgetProgram_IsRefusedInsideResolution_AndPublishesNothing(string family, long tight)
    {
        var source = Program(family);
        var observed = new FrontEndTraversalObservations();
        string? stage = null;
        observed.StageObserver = (name, begin) => stage = name.StartsWith("pass:", StringComparison.Ordinal) ? $"{name} {(begin ? "began" : "ended")}" : stage;

        var refused = Parser.ParseObserved(source, Envelope(tight), observed);
        var refusal = Assert.Single(refused.Diagnostics);
        Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, DiagnosticSeverity.Error, null), (refusal.Code, refusal.Severity, refusal.Span));
        Assert.Equal(StorageRefusal(tight), refusal.Message);
        Assert.Equal(FrontEndPassStage.Resolve + " began", stage);
        Assert.True(refused.HasErrors);
        Assert.Empty(refused.Root.Properties);
        Assert.Empty(refused.Root.Output);
        Assert.Null(refused.Root.CompletedStructure);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source, Envelope(tight)));
        var error = Assert.Single(failure.Errors);
        Assert.Equal((KatLangErrorCode.StaticStructureLimitExceeded, StorageRefusal(tight)), (error.Code, error.Message));

        Assert.Empty(Parser.Parse(Program(family, small: true), Envelope(tight)).Diagnostics);
    }

    /// <summary>The same programs are admitted and run under a larger envelope and under the default one.</summary>
    [Theory]
    [MemberData(nameof(Families))]
    public void TheSameProgram_IsAdmittedWhereItFits(string family, long tight)
    {
        Assert.True(tight < Generous);
        var source = Program(family);
        foreach (var options in new[] { Envelope(Generous), new RunOptions() })
        {
            var admitted = Parser.Parse(source, options);
            Assert.Empty(admitted.Diagnostics);
            Assert.NotNull(admitted.Root.CompletedStructure);
            Assert.Equal("1", KatLangEngine.Run(source, options).ToDisplayString());
        }
    }

    // ── 2. Growth stops at the refusal ──────────────────────────────────────────────────────────────

    /// <summary>
    /// The resolver builds no further bundle or signature once the envelope is spent: under a tight envelope only part of
    /// the readers' bundles exist, and under a tighter one fewer, where the full program builds one for every reader.
    /// </summary>
    [Fact]
    public void ARefusedLifting_StopsBuilding()
    {
        long Built(long? bytes)
        {
            var observed = new FrontEndTraversalObservations();
            var parsed = Parser.ParseObserved(Program("lifted groups"), bytes is { } envelope ? Envelope(envelope) : new RunOptions(), observed);
            Assert.Equal(bytes is not null, parsed.HasErrors);
            Assert.InRange(observed.LiftingStorageUnitsCharged, 0, (bytes ?? long.MaxValue) / 64);
            return observed.ImplicitArgumentBundlesBuilt;
        }

        var full = Built(null);
        var tight = Built(2048 * KiB);
        var tighter = Built(1536 * KiB);
        Assert.Equal(32, full);
        Assert.InRange(tight, 1, full - 1);
        Assert.InRange(tighter, 0, tight - 1);
    }

    /// <summary>
    /// A group wider than the room that is left is refused before its first item is built, and what its bundle had reserved
    /// is given back. The callee's own group reports its reads: under a bound one slot short of what the builder holds when
    /// it starts on the group, every earlier pass has walked the group and the builder never does.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AGroupThatDoesNotFit_IsRefusedBeforeItIsBuilt(bool bare)
    {
        const int Width = 2048;
        var (input, items) = CountedPatternItems.In(LiftingRun.Detect(Reader(Names(Width), Names(Width), bare)), "F");
        var walks = items.Walks(input, index: 0);
        var builder = walks.All[walks.Builder];
        // The bundle's own position, the group's entry, and the group's positions; the operation never held more before.
        Assert.Equal((2 + 1 + 2 * Width, builder.Storage), (walks.Reserved, builder.Peak));

        var tight = LiftingRun.Operation(input, storage: builder.Storage - 1);
        var started = 0;
        items.OnRead = index => started += index == 0 ? 1 : 0;
        var refusal = Assert.Throws<StaticQueryLimitExceededException>(
            () => ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: tight));
        Assert.Equal(StaticQueryBoundKind.Envelope, refusal.Bound);
        Assert.Equal(walks.Builder, started);
        Assert.True(tight.Queries.Resources.IsFailed);
        Assert.Equal(builder.Storage - walks.Reserved, tight.Queries.Resources.StorageUnits);
        Assert.Null(input.CompletedStructure);
    }

    private static string Names(int width) => string.Join(", ", Enumerable.Range(0, width).Select(i => $"a{i}"));

    /// <summary>One closed reader of a callee that takes one group: <c>G() = F + 1</c> inside a body, or the bare row <c>G((…)) = F</c>.</summary>
    private static string Reader(string group, string names, bool bare) => bare
        ? $"F(({group})) = a0\nG(({group})) = F\n1\n"
        : $"F(({group})) = a0\nOuter({names}) = {{\n    G() = F + 1\n    a0\n}}\n1\n";

    // ── 3. Work ─────────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Readers of a grouped ring store nothing and still visit every group they merge. Under a work bound between the
    /// work of the ring with few readers and with many, the many are refused by the WORK bound, and the exact work of the
    /// whole program is enough for it.
    /// </summary>
    [Fact]
    public void MergedGroups_AreBoundedByTheWorkBound()
    {
        const int Pairs = 32, Members = 8, Readers = 24;
        static long Work(Algorithm input, long? bound = null)
        {
            var operation = LiftingRun.Operation(input, work: bound);
            _ = ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: operation);
            return operation.Queries.Resources.WorkCharged;
        }

        var ring = Work(LiftingRun.Detect(LiftingAccountingSources.Replay(Pairs, Members, 0)));
        var input = LiftingRun.Detect(LiftingAccountingSources.Replay(Pairs, Members, Readers));
        var visits = 3L * Pairs * Members * Readers;
        // Half of the readers' visits, beside everything the ring costs without them.
        var refusal = Assert.Throws<StaticQueryLimitExceededException>(() => Work(input, ring + visits / 2));
        Assert.Equal(StaticQueryBoundKind.Work, refusal.Bound);
        Assert.Null(input.CompletedStructure);

        var exact = Work(input);
        Assert.Equal(exact, Work(input, exact));
        Assert.Throws<StaticQueryLimitExceededException>(() => Work(input, exact - 1));
    }

    // ── 4. Cancellation ─────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Cancelling after any pass has read the callee's whole group stops the resolution and publishes nothing, and the
    /// same tree then resolves with a fresh operation. When the pass is the argument builder, it gives back all it had
    /// reserved: the position of the group, its entry, and its positions, the last of them not built yet.
    /// </summary>
    [Theory]
    [InlineData("lifted")]
    [InlineData("bare")]
    [InlineData("copied")]
    public void CancellationInsideAGroup_PublishesNothing_AndAFreshRunSucceeds(string reader)
    {
        const int Width = 64;
        var (group, names) = ($"{Names(Width - 1)}, (b, c)", $"{Names(Width - 1)}, b, c");
        // The third reader writes a name of the group, so its signature copies the group without it.
        var source = reader == "copied" ? $"F(({group})) = a0\nG = F + c\n1\n" : Reader(group, names, reader == "bare");
        var (input, items) = CountedPatternItems.In(LiftingRun.Detect(source), "F");
        var walks = items.Walks(input, index: Width - 1);
        Assert.Equal(2 + 1 + 2 * Width, walks.Reserved);

        for (var at = 0; at < walks.All.Count; at++)
        {
            var (ledger, read) = items.CancelAt(input, index: Width - 1, at);
            Assert.InRange(read, at + 1, walks.All.Count);
            if (at != walks.Builder)
                continue;
            Assert.Equal((true, at + 1), (ledger.IsFailed, read));
            Assert.Equal(walks.All[at].Storage - walks.Reserved, ledger.StorageUnits);
        }

        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: LiftingRun.Operation(input));
        Assert.NotNull(resolved.CompletedStructure);
    }

    // ── 5. Standalone resolution ────────────────────────────────────────────────────────────────────

    /// <summary>
    /// A host that resolves a name-resolved tree itself gets its own operation with the same charges: a tree that fits is
    /// resolved, a ledger without room for it is failed, and neither changes the tree it was given.
    /// </summary>
    [Theory]
    [MemberData(nameof(Families))]
    public void StandaloneResolution_ChargesTheSameStorage(string family, long tight)
    {
        var input = LiftingRun.Detect(Program(family));
        var observed = new FrontEndTraversalObservations();
        var resolved = ImplicitArgumentResolver.ResolveNameResolvedPrevalidated(input, observed);
        Assert.NotNull(resolved.CompletedStructure);
        Assert.Equal(LiftingRun.Of(Program(family)).Charged, observed.LiftingStorageUnitsCharged);

        var operation = LiftingRun.Operation(input, storage: tight / 64);
        var refusal = Assert.Throws<StaticQueryLimitExceededException>(
            () => ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: operation));
        Assert.Equal(StaticQueryBoundKind.Envelope, refusal.Bound);
        Assert.Null(input.CompletedStructure);
        Assert.NotNull(ImplicitArgumentResolver.ResolveNameResolved(input).CompletedStructure);
    }

    // ── 6. A clause that loads a module ─────────────────────────────────────────────────────────────

    private const int ClauseWidth = 256;
    private const int ClauseReaders = 64;
    private const long ClauseTight = 3072 * KiB;

    private static string ClauseNames { get; } = string.Join(", ", Enumerable.Range(0, ClauseWidth).Select(i => $"a{i}"));

    private static string ClauseOuter { get; } = $"    Outer({ClauseNames}) = {{\n"
        + string.Concat(Enumerable.Range(0, ClauseReaders).Select(i => $"        G{i}() = F + {i}\n")) + "        a0\n    }\n";

    /// <summary>The clause writes the grouped callee itself; its module supplies an unrelated member.</summary>
    private static string WrittenClause(int selected)
        => $"P(0) = 0\nP(v) = {{\n    M = load('https://{ModuleHost}/m.kat')\n    F(({ClauseNames})) = a0\n{ClauseOuter}    M.Z + v\n}}\nP({selected})";

    /// <summary>
    /// Only the module decides the expansion: until it is loaded, <c>F</c> is the constant a block the root opens provides,
    /// and the readers forward nothing.
    /// </summary>
    private static string ModuleClause(int selected)
        => $"open L\nL = {{\n    public F = 0\n}}\nP(0) = 0\nP(v) = {{\n    open 'https://{ModuleHost}/m.kat'\n{ClauseOuter}    Z + v\n}}\nP({selected})";

    private static (RunOptions Options, Func<int> Downloads) Module(string module, long? bytes)
    {
        var downloads = 0;
        return (new RunOptions
        {
            AllowedHosts = [ModuleHost],
            DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult(module); },
            SourceProcessingLimits = bytes is { } envelope ? new() { MaxStaticStructureBytes = envelope } : null,
        }, () => downloads);
    }

    /// <summary>
    /// A callee the clause writes itself is lifted in the clause's provisional body, so its storage is charged to the
    /// PARSE, which refuses it whether or not a run selects the clause and downloads nothing.
    /// </summary>
    [Fact]
    public async Task AClausesOwnGroupedCallee_IsChargedToTheParse()
    {
        foreach (var selected in new[] { 0, 1 })
        {
            var (tight, downloads) = Module("public Z = 10\n0", ClauseTight);
            var refusal = Assert.Single((await Parser.ParseAsync(WrittenClause(selected), tight)).Diagnostics);
            Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, null, StorageRefusal(ClauseTight)), (refusal.Code, refusal.Span, refusal.Message));
            var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(WrittenClause(selected), tight));
            Assert.Equal(KatLangErrorCode.StaticStructureLimitExceeded, Assert.Single(failure.Errors).Code);
            Assert.Equal(0, downloads());

            var (generous, loaded) = Module("public Z = 10\n0", Generous);
            _ = await SourceProvenance.ParseValidAsync(WrittenClause(selected), generous);
            Assert.Equal(selected == 1 ? "11" : "0", (await KatLangEngine.RunAsync(WrittenClause(selected), generous)).ToDisplayString());
            Assert.Equal(selected, loaded());
        }
    }

    /// <summary>
    /// A callee only the module supplies is lifted when a run selects the clause, so its storage is charged to that
    /// MATERIALIZATION: the parse is clean, a run of the other clause downloads nothing and succeeds, and the run that
    /// selects this one is refused. Under a larger envelope it gives its value.
    /// </summary>
    [Fact]
    public async Task AGroupedCalleeOnlyTheModuleSupplies_IsChargedToTheSelectedClause()
    {
        var module = $"public Z = 10\npublic F(({ClauseNames})) = a0\n";
        var (tight, downloads) = Module(module, ClauseTight);
        _ = await SourceProvenance.ParseValidAsync(ModuleClause(1), tight);
        Assert.Equal("0", (await KatLangEngine.RunAsync(ModuleClause(0), tight)).ToDisplayString());
        Assert.Equal(0, downloads());

        var refused = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(ModuleClause(1), tight));
        var error = Assert.Single(refused.Errors);
        Assert.Equal(KatLangErrorCode.StaticStructureLimitExceeded, error.Code);
        Assert.Contains($"metadata storage bound ({ClauseTight / 64} slots)", error.Message, StringComparison.Ordinal);
        Assert.Equal(1, downloads());

        var (generous, _) = Module(module, Generous);
        Assert.Equal("11", (await KatLangEngine.RunAsync(ModuleClause(1), generous)).ToDisplayString());
    }
}
