using KatLang.ParserFuzz;

namespace KatLang.Tests;

/// <summary>
/// REBUILT ARGUMENTS IN A RECOVERY TREE. <c>F((a0))</c> is refused by the parser
/// (<see cref="DiagnosticCode.SingletonSequencePattern"/>), and the recovery tree keeps the written group for tooling, so
/// every later pass still runs over it: implicit-argument resolution reaches both argument builders with a group that no
/// value could match. The rebuilt argument of a one-item sequence is its item, so each level of such a group leaves no
/// container behind, where the valid list of the same depth keeps one per level. No test here evaluates a recovery tree,
/// and a public run refuses to.
/// </summary>
public class LiftingStorageRecoveryTests
{
    private const long SlotsPerPosition = 2;

    private sealed record Observation(ParseResult Parsed, FrontEndTraversalObservations Observed, IReadOnlyList<string> Stages);

    /// <summary>The public parse of <paramref name="source"/> through the production pipeline, observed.</summary>
    private static Observation Parse(string source, SourceProcessingLimits? limits = null)
    {
        var stages = new List<string>();
        var observed = new FrontEndTraversalObservations { OnSignatureSelection = _ => stages.Add("selection") };
        observed.StageObserver = (name, begin) =>
        {
            if (begin && name.StartsWith("pass:", StringComparison.Ordinal))
                stages.Add(name);
        };
        return new(Parser.ParseObserved(source, new RunOptions { SourceProcessingLimits = limits }, observed), observed, stages);
    }

    /// <summary>A reader that declares the callee's own pattern, so that bare forwarding supplies it: <c>G0((a0)) = F</c>.</summary>
    private static string SameContract(int depth, int readers, string shape)
    {
        var pattern = shape switch
        {
            "flat" => "a0",
            "singleton" => new string('(', depth) + "a0" + new string(')', depth),
            "list" => new string('[', depth) + "a0" + new string(']', depth),
            _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
        };
        return $"F({pattern}) = a0\n" + string.Concat(Enumerable.Range(0, readers).Select(i => $"G{i}({pattern}) = F\n")) + "1\n";
    }

    private static Algorithm.User[] Readers(Algorithm root)
    {
        var owner = root.Properties.SingleOrDefault(static property => property.Name == "Outer")?.Value ?? root;
        return [.. owner.Properties.Where(static property => property.Name[0] == 'G').Select(static property => Assert.IsType<Algorithm.User>(property.Value))];
    }

    // ── 1. Formula lifting ──────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Every closed reader of the malformed callee gets its bundle, as the flat and the list reader do. The one parse error
    /// is the innermost group's, the declared group stays in the tree, and the argument is the bare binding at every depth:
    /// the recovery builds exactly what the flat callee builds, and the list keeps a container for each level.
    /// </summary>
    [Theory]
    [InlineData(1, 1)]
    [InlineData(1, 4)]
    [InlineData(1, 16)]
    [InlineData(2, 1)]
    [InlineData(2, 4)]
    [InlineData(2, 16)]
    [InlineData(4, 1)]
    [InlineData(4, 4)]
    [InlineData(4, 16)]
    public void ALiftedSingletonGroup_LeavesNoContainer(int depth, int readers)
    {
        var flat = Parse(LiftingAccountingSources.Recovery(depth, readers, "flat", bare: false));
        var list = Parse(LiftingAccountingSources.Recovery(depth, readers, "list", bare: false));
        var source = LiftingAccountingSources.Recovery(depth, readers, "singleton", bare: false);
        var singleton = Parse(source);

        Assert.Empty(flat.Parsed.Diagnostics);
        Assert.Empty(list.Parsed.Diagnostics);
        AssertSingletonErrorAlone(source, singleton.Parsed, groups: 1, depth);
        Assert.Equal(new string('(', depth) + "a0" + new string(')', depth),
            LiftingStorageCensus.Written(LiftingRun.PropertyOf(singleton.Parsed.Root, "F").ParameterPatterns));

        // The public parse reports that error, and the public run stops at it.
        Assert.Equal(Reported(singleton.Parsed), Reported(SourceProvenance.ParseAllowingDiagnostics(source).Parsed));
        Assert.Equal(KatLangErrorCode.SingletonSequencePattern,
            Assert.Single(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors).Code);

        foreach (var observation in new[] { flat, list, singleton })
        {
            Assert.Contains(FrontEndPassStage.Detect, observation.Stages);
            Assert.Contains(FrontEndPassStage.Resolve, observation.Stages);
            Assert.Contains("selection", observation.Stages);
            Assert.Equal(FrontEndPassStage.Exposure, observation.Stages[^1]);
            Assert.Equal((readers, readers), (observation.Observed.ImplicitArgumentBundlesBuilt, observation.Observed.ImplicitArgumentSlotsBuilt));
        }

        Assert.All(Readers(flat.Parsed.Root), static reader => Assert.IsType<Expr.Param>(Assert.Single(LiftingRun.ArgumentsOf(reader))));
        Assert.All(Readers(singleton.Parsed.Root), static reader => Assert.IsType<Expr.Param>(Assert.Single(LiftingRun.ArgumentsOf(reader))));
        Assert.All(Readers(list.Parsed.Root), reader => Assert.Equal(new string('[', depth) + "a0" + new string(']', depth),
            LiftingStorageCensus.Written(LiftingRun.ArgumentsOf(reader))));

        Assert.Equal(SlotsPerPosition * readers, flat.Observed.LiftingStorageUnitsCharged);
        Assert.Equal(SlotsPerPosition * readers, singleton.Observed.LiftingStorageUnitsCharged);
        Assert.Equal(SlotsPerPosition * readers * (1 + depth), list.Observed.LiftingStorageUnitsCharged);
    }

    // ── 2. Bare forwarding ──────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// A flat reader of a grouped callee declares no pattern of the callee's contract, so bare forwarding stops at the
    /// contract check, before its builder: each row is left as written with
    /// <see cref="DiagnosticCode.UnforwardableParameter"/>, for the malformed group and for the valid list alike.
    /// </summary>
    [Theory]
    [InlineData(1, 4)]
    [InlineData(4, 16)]
    public void AReaderWithoutTheContract_NeverReachesTheBuilder(int depth, int readers)
    {
        foreach (var shape in new[] { "singleton", "list" })
        {
            var observation = Parse(LiftingAccountingSources.Recovery(depth, readers, shape, bare: true));
            var expected = Enumerable.Repeat(DiagnosticCode.UnforwardableParameter, readers);
            Assert.Equal(shape == "singleton" ? expected.Prepend(DiagnosticCode.SingletonSequencePattern) : expected,
                observation.Parsed.Diagnostics.Select(static diagnostic => diagnostic.Code));
            Assert.Contains(FrontEndPassStage.Resolve, observation.Stages);
            Assert.Equal((0, 0, 0), (observation.Observed.BareForwardingArgumentsBuilt, observation.Observed.ImplicitArgumentBundlesBuilt,
                observation.Observed.LiftingStorageUnitsCharged));
            Assert.All(Readers(observation.Parsed.Root), static reader => Assert.IsType<Expr.Resolve>(Assert.Single(reader.Output)));
        }
    }

    /// <summary>
    /// A reader that declares the same malformed pattern is supplied from it, so the builder does run: each row passes the
    /// bare binding, and the parser's errors, one for the callee and one for each reader, are all there is.
    /// </summary>
    [Theory]
    [InlineData(1, 1)]
    [InlineData(1, 16)]
    [InlineData(4, 4)]
    public void AReaderWithTheMalformedContract_ReachesTheBuilder_AndLeavesNoContainer(int depth, int readers)
    {
        var flat = Parse(SameContract(depth, readers, "flat"));
        var list = Parse(SameContract(depth, readers, "list"));
        var source = SameContract(depth, readers, "singleton");
        var singleton = Parse(source);
        Assert.Empty(flat.Parsed.Diagnostics);
        Assert.Empty(list.Parsed.Diagnostics);
        AssertSingletonErrorAlone(source, singleton.Parsed, groups: 1 + readers, depth);

        foreach (var observation in new[] { flat, list, singleton })
            Assert.Equal((readers, readers), (observation.Observed.BareForwardingArgumentsBuilt, observation.Observed.ImplicitArgumentBundlesBuilt));
        Assert.All(Readers(singleton.Parsed.Root), static reader => Assert.IsType<Expr.Param>(Assert.Single(LiftingRun.ArgumentsOf(reader))));
        Assert.Equal(SlotsPerPosition * readers, flat.Observed.LiftingStorageUnitsCharged);
        Assert.Equal(SlotsPerPosition * readers, singleton.Observed.LiftingStorageUnitsCharged);
        Assert.Equal(SlotsPerPosition * readers * (1 + depth), list.Observed.LiftingStorageUnitsCharged);
    }

    // ── 3. What a rebuilt group holds and costs while it is built ───────────────────────────────────

    /// <summary>
    /// The builder of a malformed group holds its own position and one entry for each level, never a position of a level:
    /// no array is built for a one-item sequence. The list of the same depth holds a position for each level as well. Both
    /// are held only while the bundle is built, and a cancellation on the way gives all of it back.
    /// </summary>
    [Theory]
    [InlineData(1, false)]
    [InlineData(2, false)]
    [InlineData(4, false)]
    [InlineData(1, true)]
    [InlineData(4, true)]
    public void TheBuilderOfAMalformedGroup_HoldsAnEntryForEachLevel_AndNoArray(int depth, bool bare)
    {
        foreach (var shape in new[] { "singleton", "list" })
        {
            var source = bare ? SameContract(depth, 1, shape) : LiftingAccountingSources.Recovery(depth, 1, shape, bare: false);
            var (input, items) = CountedPatternItems.In(LiftingRun.Detect(SourceProvenance.ParseSyntaxAllowingDiagnosticsRoot(source)), "F");
            var walks = items.Walks(input, index: 0);
            Assert.Equal(SlotsPerPosition + depth + (shape == "list" ? SlotsPerPosition * depth : 0), walks.Reserved);

            // Stop one step before the builder can read the innermost item. This is a work boundary
            // even for a collapsed singleton, where there is no child array to charge as storage.
            var builder = walks.All[walks.Builder];
            var limited = LiftingRun.Operation(input, work: builder.Work - 1);
            items.Reads = 0;
            var refusal = Assert.Throws<StaticQueryLimitExceededException>(
                () => ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: limited));
            Assert.Equal(StaticQueryBoundKind.Work, refusal.Bound);
            Assert.Equal((true, walks.Builder, builder.Storage - walks.Reserved),
                (limited.Queries.Resources.IsFailed, items.Reads, limited.Queries.Resources.StorageUnits));
            Assert.Null(input.CompletedStructure);

            var (ledger, read) = items.CancelAt(input, index: 0, walks.Builder);
            Assert.Equal((true, walks.Builder + 1), (ledger.IsFailed, read));
            Assert.Equal(builder.Storage - walks.Reserved, ledger.StorageUnits);
        }
    }

    /// <summary>
    /// Every level a reader rebuilds costs one step of work, for the malformed group and the list alike: the read of the
    /// group's one item. So the work of a recovery tree is bounded like that of a valid program, by readers times levels.
    /// </summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(4)]
    public void EachLevelAReaderRebuilds_IsOneStepOfWork(int depth)
    {
        Assert.Equal(depth, StepsPerReader("singleton") - StepsPerReader("flat"));
        Assert.Equal(depth, StepsPerReader("list") - StepsPerReader("flat"));

        long StepsPerReader(string shape)
        {
            const int Few = 4, Many = 16;
            var steps = Resolved(Many).WorkAdded - Resolved(Few).WorkAdded;
            Assert.Equal(0, steps % (Many - Few));
            return steps / (Many - Few);

            LiftingRun Resolved(int readers) => LiftingRun.Of(SourceProvenance.ParseSyntaxAllowingDiagnosticsRoot(
                LiftingAccountingSources.Recovery(depth, readers, shape, bare: false)));
        }
    }

    // ── 4. Diagnostics under limits ─────────────────────────────────────────────────────────────────

    /// <summary>
    /// A small diagnostic limit changes which errors are kept and nothing else: the earliest stay, the marker follows, and
    /// the readers are resolved as before.
    /// </summary>
    [Fact]
    public void ASmallDiagnosticLimit_KeepsTheEarliestErrors_AndTheSameTree()
    {
        var source = SameContract(2, 4, "singleton");
        var full = Parse(source);
        Assert.Equal(5, full.Parsed.Diagnostics.Count);
        foreach (var limit in new[] { 1, 3 })
        {
            var limited = Parse(source, new() { MaxDiagnosticCount = limit });
            Assert.Equal(Reported(full.Parsed).Take(limit), Reported(limited.Parsed).Take(limit));
            Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, limited.Parsed.Diagnostics[limit].Code);
            Assert.Equal(limit + 1, limited.Parsed.Diagnostics.Count);
            Assert.Equal(full.Observed.LiftingStorageUnitsCharged, limited.Observed.LiftingStorageUnitsCharged);
            Assert.Equal(FrontEndFingerprint.ComputeParseResult(full.Parsed.Root, []), FrontEndFingerprint.ComputeParseResult(limited.Parsed.Root, []));
        }
    }

    /// <summary>
    /// The resource refusal of a malformed program comes after its syntax errors and replaces the tree. A list that is
    /// already full keeps its first error and marks the refusal as dropped, and the program stays refused.
    /// </summary>
    [Fact]
    public void AResourceRefusal_FollowsTheSyntaxError_AndAFullListKeepsTheSyntaxError()
    {
        // Wrap the wide group itself in an invalid singleton. Every reader must reconstruct its only item.
        var source = LiftingAccountingSources.Enclosed(512, 32, grouped: true)
            .Replace("F((", "F(((", StringComparison.Ordinal).Replace(")) = a0", "))) = a0", StringComparison.Ordinal);
        var syntax = SourceProvenance.ParseSyntaxAllowingDiagnosticsRoot(source);
        var wrapper = Assert.IsType<SequenceValueParameterPattern>(Assert.Single(LiftingRun.PropertyOf(syntax, "F").ParameterPatterns));
        Assert.Equal(512, Assert.IsType<SequenceValueParameterPattern>(Assert.Single(wrapper.Items)).Items.Count);
        // 2,560 KiB allows all 32 bundles and fails later in resolution. Reach the builder's own limit.
        const long Tight = 2112 * 1024;
        var refused = Parse(source, new() { MaxStaticStructureBytes = Tight });
        Assert.Equal([DiagnosticCode.SingletonSequencePattern, DiagnosticCode.StaticStructureLimitExceeded],
            refused.Parsed.Diagnostics.Select(static diagnostic => diagnostic.Code));
        Assert.Contains("metadata storage bound", refused.Parsed.Diagnostics[1].Message, StringComparison.Ordinal);
        Assert.Contains("selection", refused.Stages);
        Assert.Equal(FrontEndPassStage.Resolve, refused.Stages.Last(FrontEndPassStage.IsPass));
        Assert.InRange(refused.Observed.ImplicitArgumentBundlesBuilt, 1, 31);
        Assert.Empty(refused.Parsed.Root.Properties);
        Assert.Null(refused.Parsed.Root.CompletedStructure);

        var full = Parse(source, new() { MaxStaticStructureBytes = Tight, MaxDiagnosticCount = 1 });
        Assert.Equal([DiagnosticCode.SingletonSequencePattern, DiagnosticCode.DiagnosticCountExceeded],
            full.Parsed.Diagnostics.Select(static diagnostic => diagnostic.Code));
        Assert.True(full.Parsed.HasErrors);
        Assert.Empty(full.Parsed.Root.Properties);
        Assert.Null(full.Parsed.Root.CompletedStructure);
        Assert.Equal(refused.Observed.ImplicitArgumentBundlesBuilt, full.Observed.ImplicitArgumentBundlesBuilt);

        var admitted = Parse(source, new() { MaxStaticStructureBytes = 8 * 1024 * 1024 });
        Assert.Equal(DiagnosticCode.SingletonSequencePattern, Assert.Single(admitted.Parsed.Diagnostics).Code);
        Assert.Equal(32, admitted.Observed.ImplicitArgumentBundlesBuilt);
        Assert.All(Readers(admitted.Parsed.Root), static reader =>
            Assert.Equal(512, Assert.IsType<Expr.Capture>(Assert.Single(LiftingRun.ArgumentsOf(reader))).Body.Count));
    }

    // ── 5. The public routes of a malformed root ────────────────────────────────────────────────────

    /// <summary>
    /// A malformed root is parsed and refused, never run, and the module it loads is never fetched, whether its readers'
    /// arguments fit the envelope or resolution refuses them as well. The same root with a well-formed callee fetches the
    /// module and runs, so the counts would show either.
    /// </summary>
    [Theory]
    [InlineData(8 * 1024 * 1024, false)]
    [InlineData(2560 * 1024, true)]
    public async Task AMalformedRoot_NeverRuns_AndFetchesNoModule(long bytes, bool overBudget)
    {
        var (downloads, evaluations) = (0, 0);
        RunOptions Options(long envelope) => new()
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult("public Z = 10\n0"); },
            HostOperations = HostOperations.Create(HostOperation.Create("Probe", (_, _) => { evaluations++; return new Result.Atom(1); })),
            SourceProcessingLimits = new() { MaxStaticStructureBytes = envelope },
        };
        static string Root(string callee) => $"Lone({callee}) = a0\nM = load('https://modules.example/m.kat')\n"
            + LiftingAccountingSources.Enclosed(512, 32, grouped: true) + "Lone(Probe()) + M.Z\n";

        var parsed = await Parser.ParseAsync(Root("(a0)"), Options(bytes));
        Assert.Equal(overBudget ? [DiagnosticCode.SingletonSequencePattern, DiagnosticCode.StaticStructureLimitExceeded] : [DiagnosticCode.SingletonSequencePattern],
            parsed.Diagnostics.Select(static diagnostic => diagnostic.Code));
        var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(Root("(a0)"), Options(bytes)));
        Assert.Equal(overBudget ? [KatLangErrorCode.SingletonSequencePattern, KatLangErrorCode.StaticStructureLimitExceeded] : [KatLangErrorCode.SingletonSequencePattern],
            failure.Errors.Select(static error => error.Code));
        Assert.Equal((0, 0), (downloads, evaluations));

        Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Root("a0"), Options(8 * 1024 * 1024)));
        Assert.Equal((1, 1), (downloads, evaluations));
    }

    private static IEnumerable<(DiagnosticCode Code, SourceSpan? Span, string Message)> Reported(ParseResult parsed)
        => parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span, diagnostic.Message));

    /// <summary>The errors of a malformed program: one per written one-item group, at its innermost level, and no other.</summary>
    private static void AssertSingletonErrorAlone(string source, ParseResult parsed, int groups, int depth)
    {
        Assert.Equal(groups, parsed.Diagnostics.Count);
        var at = -1;
        foreach (var diagnostic in parsed.Diagnostics)
        {
            Assert.Equal((DiagnosticCode.SingletonSequencePattern, DiagnosticSeverity.Error), (diagnostic.Code, diagnostic.Severity));
            at = source.IndexOf(new string('(', depth) + "a0", at + 1, StringComparison.Ordinal) + depth - 1;
            var line = source[..at].Count(static character => character == '\n') + 1;
            var column = at - (source.LastIndexOf('\n', at) + 1) + 1;
            Assert.Equal((line, column), (diagnostic.Span!.Value.Start.Line, diagnostic.Span.Value.Start.Column));
            Assert.Equal((line, column + 4), (diagnostic.Span.Value.End.Line, diagnostic.Span.Value.End.Column));
        }
    }
}
