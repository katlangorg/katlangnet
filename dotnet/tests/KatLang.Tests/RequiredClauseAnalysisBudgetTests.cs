using KatLang.Evaluation;
using KatLang.Semantics;
using static KatLang.Tests.ExposureEvidenceSources;

namespace KatLang.Tests;

/// <summary>
/// A REQUIRED CHECK BELONGS TO THE OPERATION THAT ADMITS THE PROGRAM (owner decision of 2027-01-01; MOD-10 and RUN-03). The written
/// text of a clause that loads a module is analyzed before the clause is selected, on a ledger of its own
/// (<c>NeverPassingReadValidator.ClauseText</c>). When that ledger runs out, nobody knows whether a read is fixed, and that is no
/// reason to let the program run: it is refused with the one unpositioned <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>,
/// also when no run would select the clause. Fewer resources can turn an ordinary refusal, or a success, into that refusal. They
/// never turn a refusal into a success. A check that a module of the clause can decide still waits for the selection.
/// <para>Most tests lower the clause's ledger alone, through <see cref="FrontEndTraversalObservations.ClauseAnalysisLedger"/>, while the
/// program's own ledger keeps its limits. The default public limits reach the same stop by work. A lowered
/// <see cref="SourceProcessingLimits.MaxStaticStructureBytes"/> stops another ledger first in the programs below. Counted work and storage
/// are the oracle, never time.</para>
/// </summary>
public sealed class RequiredClauseAnalysisBudgetTests
{
    private const string Outer = "https://katlang.org/fixed-verdicts/outer.kat";
    private const string FixedRead = "Property 'W' on `S` is local-only because it depends on parameter 'x' of `S`, and no call of `S` can be active where this read is written.";

    /// <summary>The decision's example. <c>W</c> captures <c>x</c> of <c>S</c> or not, or also reads a name the module may supply.</summary>
    private static string Clause(string body, string last, string before = "", string row = "S.W(n)", string more = "")
        => $"{before}H(0) = 42\nH(n) = {{\n    open '{Url}'\n{more}    S(x) = {{\n        public W(z) = {body}\n        0\n    }}\n    {row}\n}}\n{last}";

    // The analysis of an inline block that heads an `open` target has an operation of its own, whose work the clause's ledger pays for.
    private const string OpenedBlock = "H(0) = 42\nH(n) = {\n    open { public S(x) = {\n        public Sub = {\n            public V = 1\n            x\n        }\n        0\n    }\n    0 }.S.Sub, '" + Url + "'\n    n\n}\nH(0)";

    private sealed record Outcome(ParseResult Parsed, RunResult Run, string[] Fetches, int Marks, long EvaluatorRuns, List<StaticQueryResourceBudget> Ledgers)
    {
        public IEnumerable<(DiagnosticCode, SourceSpan?, string)> Errors => Parsed.Diagnostics.Select(static d => (d.Code, d.Span, d.Message));
    }

    /// <summary>
    /// The public parse and the public asynchronous run of <paramref name="source"/>. <paramref name="bound"/> gives the limits of each
    /// clause analysis from the measured ones and the number of fetches so far.
    /// </summary>
    private static async Task<Outcome> Process(string source, Func<StaticQueryLimits, int, StaticQueryLimits>? bound = null,
        SourceProcessingLimits? limits = null, CancellationTokenSource? cancelAtAnalysis = null, string module = "public w = 1")
    {
        var (fetches, ledgers, marks) = (new List<string>(), new List<StaticQueryResourceBudget>(), 0);
        RunOptions Options() => new()
        {
            DownloadCode = (url, _) =>
            {
                lock (fetches) fetches.Add(url);
                return ValueTask.FromResult(url == Outer ? "public outer = 100" : module);
            },
            HostOperations = HostOperations.Create(HostOperation.Create("mark", (arguments, _) => { Interlocked.Increment(ref marks); return arguments[0]; }, "x")),
            SourceProcessingLimits = limits,
            SourceProcessingCancellationToken = cancelAtAnalysis?.Token ?? default,
            TraversalObservations = new()
            {
                ClauseAnalysisLedger = measured =>
                {
                    cancelAtAnalysis?.Cancel();
                    var ledger = new StaticQueryResourceBudget(bound?.Invoke(measured, fetches.Count) ?? measured);
                    ledgers.Add(ledger);
                    return ledger;
                },
            },
        };

        var parsed = await Parser.ParseAsync(source, Options());
        Assert.Empty(fetches);
        using var activation = TickCounterTestSeam.Activate(0);
        var seam = Assert.IsType<TickCounterTestSeam>(TickCounterTestSeam.Current);
        var run = await KatLangEngine.RunAsync(source, Options());
        return new(parsed, run, [.. fetches], marks, seam.Runs, ledgers);
    }

    /// <summary>The program is refused before anything runs or is fetched, and nothing of it is published.</summary>
    private static void AssertRefusedForResources(Outcome outcome, string bound, int earlier = 0)
    {
        var refusal = outcome.Parsed.Diagnostics[^1];
        Assert.Equal(earlier + 1, outcome.Parsed.Diagnostics.Count);
        Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, DiagnosticSeverity.Error, (SourceSpan?)null), (refusal.Code, refusal.Severity, refusal.Span));
        Assert.StartsWith($"Static structure analysis exceeded its resource bound. The static operation exceeded its {bound}. ", refusal.Message, StringComparison.Ordinal);
        Assert.Empty(outcome.Parsed.Root.Properties);
        Assert.Null(outcome.Parsed.Root.CompletedStructure);
        Assert.NotNull(SemanticModelBuilder.Build(outcome.Parsed));

        var failure = Assert.IsType<RunResult.ParseFailure>(outcome.Run);
        Assert.Equal(outcome.Errors, failure.Errors.Select(static e => (Enum.Parse<DiagnosticCode>(e.Code.ToString()), e.Span, e.Message)));
        Assert.Equal(KatLangErrorCode.StaticStructureLimitExceeded, failure.Errors[^1].Code);
        AssertNothingRan(outcome);
    }

    private static void AssertNothingRan(Outcome outcome)
    {
        Assert.Empty(outcome.Fetches);
        Assert.Equal((0, 0L), (outcome.Marks, outcome.EvaluatorRuns));
    }

    /// <summary>
    /// EVERY ALLOWANCE SHORT OF THE ANALYSIS REFUSES THE PROGRAM, from no allowance to one unit too little, for work and for storage, and
    /// whichever clause the last row calls. So a stop counts wherever it comes: in the classification, or later while the reads of the
    /// clause are collected. The exact need gives what the full allowance gives: the fixed read at its place, the value of the clause
    /// that is called with nothing fetched, or the verdict of the module once the clause is selected. (An inline <c>open</c> block has
    /// its own structural facts, whose work is one charge of some hundred units, so those rows try fewer allowances inside it.)
    /// </summary>
    [Theory]
    [InlineData("z + x", "H(0)", null, 0)]
    [InlineData("z + x", "H(1)", null, 0)]
    [InlineData("z + 1", "H(0)", "42", 0)]
    [InlineData("z + 1", "H(1)", "2", 1)]
    [InlineData("z + x + w", "H(0)", "42", 0)]
    [InlineData("z + x + w", "H(1)", "selected", 1)]
    [InlineData("{ open { public V = 1 }\n        V + z }", "H(0)", "42", 0)]
    [InlineData(null, "H(0)", null, 0)]
    public async Task AnAllowanceShortOfTheAnalysis_RefusesTheProgram(string? body, string last, string? value, int fetches)
    {
        var source = body is null ? OpenedBlock : Clause(body, last);
        Assert.Empty(Parser.ParseSyntax(source).Diagnostics);
        var full = await Process(source);
        AssertFull(full);
        // One analysis for the parse and one for the run, and nothing else on their ledgers.
        Assert.Equal(2, full.Ledgers.Count);
        var (work, storage) = (full.Ledgers[0].WorkCharged, full.Ledgers[0].PeakStorageUnits);
        Assert.InRange(work, 8, 1_000);
        Assert.Equal((work, storage), (full.Ledgers[1].WorkCharged, full.Ledgers[1].PeakStorageUnits));

        for (var allowance = 0L; allowance <= work; allowance += allowance is >= 32 && allowance < work - 64 ? 31 : 1)
        {
            var outcome = await Process(source, (measured, _) => measured with { MaxEvaluations = allowance });
            if (allowance == work) AssertFull(outcome);
            else AssertRefusedForResources(outcome, $"work bound ({allowance})");
            Assert.All(outcome.Ledgers, ledger => Assert.Equal((allowance < work, true), (ledger.IsFailed, ledger.WorkCharged <= allowance)));
        }

        for (var allowance = 0L; allowance <= storage; allowance++)
        {
            var outcome = await Process(source, (measured, _) => measured with { MaxStorageUnits = allowance });
            if (allowance == storage) AssertFull(outcome);
            else AssertRefusedForResources(outcome, $"metadata storage bound ({allowance} slots)");
        }

        void AssertFull(Outcome outcome)
        {
            if (value is null)
            {
                var error = Assert.Single(outcome.Parsed.Diagnostics);
                var (span, message) = body is null
                    ? (new SourceSpan(3, 10, 10, 14), "Property 'Sub' on `{ … }.S` is local-only because it depends on parameter 'x' of `S`, and no call of `S` can be active where this read is written.")
                    : (new SourceSpan(8, 5, 8, 11), FixedRead);
                Assert.Equal((DiagnosticCode.LocalOnlyProperty, (SourceSpan?)span, message), (error.Code, error.Span, error.Message));
                Assert.Equal(error.Message, Assert.Single(Assert.IsType<RunResult.ParseFailure>(outcome.Run).Errors).Message);
                AssertNothingRan(outcome);
                return;
            }

            Assert.Empty(outcome.Parsed.Diagnostics);
            Assert.Equal(Enumerable.Repeat(Url, fetches), outcome.Fetches);
            if (value == "selected")
            {
                // The module supplies `w` and leaves the read as it was: the eager twin gives the same verdict.
                var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(outcome.Run).Errors);
                var twin = Assert.Single(Parser.Parse(source.Replace($"'{Url}'", "{ public w = 1 }", StringComparison.Ordinal)).Diagnostics);
                Assert.Equal((KatLangErrorCode.LocalOnlyProperty, (SourceSpan?)new SourceSpan(8, 5, 8, 11), "while evaluating call to H: " + FixedRead), (error.Code, error.Span, error.Message));
                Assert.Equal((DiagnosticCode.LocalOnlyProperty, error.Span, FixedRead), (twin.Code, twin.Span, twin.Message));
            }
            else
                Assert.Equal(value, Assert.IsType<RunResult.Success>(outcome.Run).ToDisplayString());
        }
    }

    /// <summary>
    /// BOTH STAGES STOP THE PROGRAM. The classification of the clause's members comes first, and its frames are charged to the
    /// clause's ledger. The reads are collected after it. An allowance just short of the classification stops there, and one that the
    /// classification uses up stops at the first read: the same refusal.
    /// </summary>
    [Theory]
    [InlineData("z + x")]
    [InlineData("z + 1")]
    public async Task AStopInEitherStage_IsTheSameRefusal(string body)
    {
        var source = Clause(body, "H(0)", more: "    P0 = { public A(y) = y + 1 }\n    P1 = { public A(y) = P0.A(1) + 1 }\n    P2 = { public A(y) = P1.A(1) + P0.A(1) }\n");
        var full = await Process(source);
        var clause = Assert.IsType<Algorithm.Conditional>(Assert.Single(full.Parsed.Root.Properties, static p => p.Name == "H").Value).Branches[1];
        var region = Assert.IsType<DeferredModuleRegion>(clause.Body.DeferredRegion);
        Algorithm? Classify(StaticQueryResourceBudget ledger) => PropertyExposureResolver.ClassifyProvisionalBranch(clause.Body, region.Exposure!, clause.Pattern, ledger, CancellationToken.None);

        var limits = new StaticQueryLimits(1_000_000, 4, 1_000_000, 1_000_000);
        var measured = new StaticQueryResourceBudget(limits);
        Assert.NotNull(Classify(measured));
        var classification = measured.WorkCharged;
        Assert.InRange(classification, 1, full.Ledgers[0].WorkCharged - 1);
        Assert.Throws<StaticQueryLimitExceededException>(() => Classify(new(limits with { MaxEvaluations = classification - 1 })));
        Assert.NotNull(Classify(new(limits with { MaxEvaluations = classification })));

        foreach (var allowance in new[] { classification - 1, classification, full.Ledgers[0].WorkCharged - 1 })
            AssertRefusedForResources(await Process(source, (known, _) => known with { MaxEvaluations = allowance }), $"work bound ({allowance})");
        Assert.Equal(full.Errors, (await Process(source, (known, _) => known with { MaxEvaluations = full.Ledgers[0].WorkCharged })).Errors);
    }

    /// <summary>
    /// THE FIRST FAILURE ENDS THE OPERATION. What was found before the analysis ran out stays, in its order, and the resource refusal
    /// follows it: no later error, and none that the unfinished analysis would have given. A diagnostic limit of one drops the refusal
    /// and keeps the program out all the same.
    /// </summary>
    [Fact]
    public async Task EarlierErrorsStay_AndNothingFollowsTheRefusal()
    {
        const string owner = "G(x) = {\n    public F(z) = z + x\n    0\n}\n";
        // `G` is written outside the clause, so a read of its member needs no analysis of the clause.
        var source = Clause("z + x", "H(0)", before: owner + "A = G.F\n", row: "G.F(n) + S.W(n) + G.F(1)");
        var full = await Process(source);
        Assert.Equal(["5:5", "13:5", "13:14", "13:23"], full.Parsed.Diagnostics.Select(static d => $"{d.Span!.Value.Start.Line}:{d.Span.Value.Start.Column}"));
        Assert.All(full.Parsed.Diagnostics, static d => Assert.Equal(DiagnosticCode.LocalOnlyProperty, d.Code));

        var stopped = await Process(source, static (measured, _) => measured with { MaxEvaluations = 0 });
        AssertRefusedForResources(stopped, "work bound (0)", earlier: 2);
        Assert.Equal(full.Parsed.Diagnostics.Take(2), stopped.Parsed.Diagnostics.Take(2));

        foreach (var (limit, kept) in new[] { (1, 1), (2, 2), (3, 2) })
        {
            var limited = await Process(source, static (measured, _) => measured with { MaxEvaluations = 0 }, new() { MaxDiagnosticCount = limit });
            Assert.Equal(full.Parsed.Diagnostics.Take(kept), limited.Parsed.Diagnostics.Take(kept));
            var last = Assert.Single(limited.Parsed.Diagnostics.Skip(kept));
            Assert.Equal((limit == 3 ? DiagnosticCode.StaticStructureLimitExceeded : DiagnosticCode.DiagnosticCountExceeded, DiagnosticSeverity.Error, (SourceSpan?)null), (last.Code, last.Severity, last.Span));
            Assert.Equal(limited.Errors.Select(static e => e.Item3), Assert.IsType<RunResult.ParseFailure>(limited.Run).Errors.Select(static e => e.Message));
            Assert.Empty(limited.Parsed.Root.Properties);
            AssertNothingRan(limited);
        }
    }

    /// <summary>
    /// A CHECK THAT WAITS LEAVES ITS NEIGHBOURS ALONE, and a stop is not a reason to wait. <c>S.V</c> reads a member no module can
    /// change and <c>S.W</c> one that a module may. With enough resources <c>S.V</c> alone is refused. Short of that, neither verdict is
    /// given.
    /// </summary>
    [Theory]
    [InlineData("S.W(n) + S.V", 14)]
    [InlineData("S.V + S.W(n)", 5)]
    public async Task AFixedReadBesideAWaitingOne_IsRefusedAloneOrNotJudged(string row, int column)
    {
        var source = Clause("z + x + w\n        public V = x", "H(0)", row: row);
        var full = await Process(source);
        var error = Assert.Single(full.Parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.LocalOnlyProperty, (SourceSpan?)new SourceSpan(9, column, 9, column + 3)), (error.Code, error.Span));
        Assert.StartsWith("Property 'V' on `S` is local-only ", error.Message, StringComparison.Ordinal);
        AssertNothingRan(full);

        var work = full.Ledgers[0].WorkCharged;
        for (var allowance = 0L; allowance < work; allowance++)
            AssertRefusedForResources(await Process(source, (measured, _) => measured with { MaxEvaluations = allowance }), $"work bound ({allowance})");
    }

    /// <summary>
    /// UNDER THE DEFAULT LIMITS a clause can be too large to judge. It declares a chain whose settlement needs more frames than the
    /// clause's own work bound allows, beside the read of <c>S.W</c>. The program is refused whichever clause it calls, before anything is
    /// fetched. Before the decision <c>H(0)</c> returned <c>42</c>, and <c>H(1)</c> failed after it had fetched the module.
    /// </summary>
    [Fact]
    public async Task UnderTheDefaultLimits_AClauseTooLargeToJudge_RefusesTheProgramWhicheverClauseItCalls()
    {
        await Task.WhenAll(new[] { "H(0)", "H(1)" }.Select(last => Task.Run(async () =>
        {
            var fetches = 0;
            var source = Clause("z + x", last, more: ExposureSettlementFootprintTests.NestedOwnerBranchingDeclaration(17, 24, "    "));
            var run = await KatLangEngine.RunAsync(source, new() { DownloadCode = (_, _) => { fetches++; return ValueTask.FromResult("public w = 1"); } });
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal((KatLangErrorCode.StaticStructureLimitExceeded, (SourceSpan?)null, 0), (error.Code, error.Span, fetches));
            Assert.StartsWith("Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (", error.Message, StringComparison.Ordinal);
        })));
    }

    /// <summary>
    /// A CLAUSE OF AN IMPORTED MODULE IS JUDGED WHEN ITS TEXT IS FIRST KNOWN, again under the default limits. The module declares <c>K(0) = 42</c>
    /// and the clause <c>K(n)</c>, which loads a further module and which no call selects. If the root opens the module, the initial compilation has
    /// the text and refuses the program. If the clause <c>D(n)</c> loads it, the program is admitted and its first row runs. The selection of
    /// that clause then ends the run before its body runs. The further module is never requested. <c>D(0)</c> loads nothing, so no text is there to
    /// judge. An ordinary refusal comes at the same two places. Before the decision, both programs gave <c>42</c> with the longer chain.
    /// </summary>
    [Theory]
    [InlineData("z + x", 20, KatLangErrorCode.LocalOnlyProperty)]
    [InlineData("z + 1", 20, null)]
    [InlineData("z + 1", 24, KatLangErrorCode.StaticStructureLimitExceeded)]
    public async Task AClauseOfAnImportedModule_IsJudgedWhenItsTextIsFirstKnown(string body, int links, KatLangErrorCode? refusal)
    {
        var imported = Clause(body, "", more: ExposureSettlementFootprintTests.NestedOwnerBranchingDeclaration(17, links, "    "))
            .Replace("H(", "public K(", StringComparison.Ordinal);
        async Task<(RunResult Run, string[] Fetches, int Marks)> Run(string source)
        {
            var (fetches, marks) = (new List<string>(), 0);
            var run = await KatLangEngine.RunAsync(source, new()
            {
                DownloadCode = (url, _) => { lock (fetches) fetches.Add(url); return ValueTask.FromResult(url == Outer ? imported : "public w = 1"); },
                HostOperations = HostOperations.Create(HostOperation.Create("mark", (arguments, _) => { Interlocked.Increment(ref marks); return arguments[0]; }, "x")),
            });
            return (run, [.. fetches], marks);
        }

        var clause = $"D(0) = 7\nD(n) = {{\n    open '{Outer}'\n    mark(K(n - 1))\n}}\nmark(5)\n";
        var runs = await Task.WhenAll(new[] { $"open '{Outer}'\nmark(5)\nmark(K(0))", clause + "D(1)", clause + "D(0)" }.Select(source => Task.Run(() => Run(source))));
        var (opened, selected, skipped) = (runs[0], runs[1], runs[2]);
        Assert.Equal(("5, 7", 1), (Assert.IsType<RunResult.Success>(skipped.Run).ToDisplayString().ReplaceLineEndings(", "), skipped.Marks));
        Assert.Empty(skipped.Fetches);
        Assert.All(new[] { opened, selected }, static run => Assert.Equal([Outer], run.Fetches));
        if (refusal is null)
        {
            Assert.All(new[] { opened, selected }, static run => Assert.Equal(("5, 42", 2),
                (Assert.IsType<RunResult.Success>(run.Run).ToDisplayString().ReplaceLineEndings(", "), run.Marks)));
            return;
        }

        var atOnce = Assert.Single(Assert.IsType<RunResult.ParseFailure>(opened.Run).Errors);
        var late = Assert.Single(Assert.IsType<RunResult.EvalFailure>(selected.Run).Errors);
        Assert.Equal((refusal, refusal, 0, 1), (atOnce.Code, late.Code, opened.Marks, selected.Marks));
        Assert.Equal("while evaluating call to D: " + atOnce.Message, late.Message);
        // A fixed read of the module is reported at its import. The resource refusal has no place of its own, so a run reports it at the call.
        var (place, call) = refusal == KatLangErrorCode.LocalOnlyProperty
            ? (new SourceSpan(1, 6, 1, 8 + Outer.Length), new SourceSpan(3, 10, 3, 12 + Outer.Length))
            : ((SourceSpan?)null, new SourceSpan(7, 1, 7, 5));
        Assert.Equal((place, (SourceSpan?)call), (atOnce.Span, late.Span));
        var origin = refusal == KatLangErrorCode.LocalOnlyProperty ? new RelatedModuleLocation(Outer, null, null) : null;
        Assert.Equal(origin, atOnce.RelatedModule);
        Assert.Equal(origin, late.RelatedModule);
        Assert.StartsWith(refusal == KatLangErrorCode.LocalOnlyProperty ? $"[while loading {Outer}] " + FixedRead
            : "Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (", atOnce.Message, StringComparison.Ordinal);
    }

    /// <summary>
    /// WHICH LEDGER STOPS UNDER A LOWERED ENVELOPE. The parse solves the members of a skipped clause itself, for what the declarations
    /// around it require. So a ring of 64 members read both ways, which writes about 170,000 slots there, is refused under 8 MiB (131,072
    /// slots) by the program's own ledger wherever it is written, and the clause's analysis is not reached. The default envelope admits
    /// it in each of those places, and 8 MiB admit the ring read one way round. An allowance of the clause alone is therefore what exhausts its
    /// storage in the tests above.
    /// </summary>
    [Fact]
    public async Task TheMembersOfASkippedClause_AreSolvedOnTheProgramsOwnLedger()
    {
        var lowered = new SourceProcessingLimits { MaxStaticStructureBytes = 8L * 1024 * 1024 };
        foreach (var (ring, limits, admitted) in new (string, SourceProcessingLimits?, bool)[] { (TwoWayRing(64), lowered, false), (TwoWayRing(64), null, true), (OneWayRing(64), lowered, true) })
        foreach (var (source, value) in new[] { (ring + "0\n", "0"), (Unasked(ring, "H(0)"), "42"), (Clause("z + 1", "H(0)", more: ring), "42") })
        {
            var outcome = await Process(source, limits: limits);
            if (admitted)
            {
                Assert.Equal((value, 0), (Assert.IsType<RunResult.Success>(outcome.Run).ToDisplayString(), outcome.Fetches.Length));
                continue;
            }

            AssertRefusedForResources(outcome, "metadata storage bound (131072 slots)");
            Assert.Empty(outcome.Ledgers);
        }
    }

    // A clause whose text no check asks about.
    private static string Unasked(string body, string last) => $"H(0) = 42\nH(n) = {{\nopen '{Url}'\n{body}n\n}}\n{last}";

    /// <summary>
    /// THE MATERIALIZATION HAS A LEDGER OF ITS OWN, and its refusal still waits for the selection. 16 MiB leave room for the parse of a line of
    /// 256 members that read themselves, and for the analysis of its clause, but not for the compilation of the whole body. The program that
    /// skips the clause gives <c>42</c>, a fixed read in it is refused before selection as with any envelope, and the selected clause fetches its
    /// module and ends the run with the resource error.
    /// </summary>
    [Fact]
    public async Task AMaterializationWithoutRoom_RefusesTheSelectionAlone()
    {
        var line = SelfReadingLine(256);
        var limits = new SourceProcessingLimits { MaxStaticStructureBytes = 16L * 1024 * 1024 };
        var skipped = await Process(Unasked(line, "H(0)"), limits: limits);
        Assert.Equal(("42", 0), (Assert.IsType<RunResult.Success>(skipped.Run).ToDisplayString(), skipped.Fetches.Length));
        Assert.Empty(skipped.Ledgers);

        var refused = await Process(Clause("z + x", "H(0)", more: line), limits: limits);
        Assert.Equal((DiagnosticCode.LocalOnlyProperty, FixedRead), (Assert.Single(refused.Parsed.Diagnostics).Code, refused.Parsed.Diagnostics[0].Message));
        Assert.Equal([false, false], refused.Ledgers.Select(static ledger => ledger.IsFailed));
        AssertNothingRan(refused);

        var selected = await Process(Unasked(line, "H(1)"), limits: limits);
        Assert.Empty(selected.Parsed.Diagnostics);
        Assert.Equal([Url], selected.Fetches);
        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(selected.Run).Errors);
        Assert.Equal(KatLangErrorCode.StaticStructureLimitExceeded, error.Code);
        Assert.Contains("metadata storage bound (262144 slots)", error.Message, StringComparison.Ordinal);
        Assert.Equal("1", Assert.IsType<RunResult.Success>((await Process(Unasked(line, "H(1)"))).Run).ToDisplayString());
    }

    /// <summary>
    /// THE READS THE ANALYSIS COLLECTS ARE BOUNDED WITH IT. A name that no declaration around it answers is read past every body that could
    /// infer it and past every open list, and each such step is one slot. A name written again adds no slot, whatever the number of its uses.
    /// Different names cost their steps, exactly: one for each body, and two where each body also opens something. One slot short of the
    /// need refuses the program.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task TheReadsOfAClause_AreOneSlotForEachStepOfAName(bool opened)
    {
        // `levels` bodies inside one another, and a row of `uses` names at the bottom that none of them declares.
        string Source(int levels, int names, int uses)
        {
            var lists = opened ? Lines(names, static i => $"public p{i} = {i}") : "";
            return Clause("z + 1", "H(0)", more: (opened ? "L = {\n" + lists + "0\n}\n" + Lines(levels, static i => $"U{i} = {{ public q{i} = 1\n0 }}") : "") + $"A = {{\n{(opened ? "open L\n" : "")}"
                + Lines(levels, i => $"B{i} = {{" + (opened ? $"\nopen U{i}" : "")) + $"[{string.Join(", ", Enumerable.Range(0, uses).Select(i => $"p{i % names}"))}]\n"
                + Lines(levels, static _ => "}\n0") + "}\n");
        }

        async Task<(long Slots, long Work)> Of(int levels, int names, int uses)
        {
            var outcome = await Process(Source(levels, names, uses));
            Assert.Equal("42", Assert.IsType<RunResult.Success>(outcome.Run).ToDisplayString());
            return (outcome.Ledgers[0].PeakStorageUnits, outcome.Ledgers[0].WorkCharged);
        }

        var (few, more, most) = (await Of(8, 1, 16), await Of(8, 1, 32), await Of(8, 1, 64));
        Assert.Equal((few.Slots, few.Slots), (more.Slots, most.Slots));
        Assert.Equal(2 * (more.Work - few.Work), most.Work - more.Work);

        var (one, deep, wide, both) = (await Of(8, 8, 8), await Of(16, 8, 8), await Of(8, 16, 16), await Of(16, 16, 16));
        Assert.Equal((opened ? 2 : 1) * 8 * 8, both.Slots - deep.Slots - wide.Slots + one.Slots);

        var source = Source(8, 8, 8);
        Assert.Equal("42", Assert.IsType<RunResult.Success>((await Process(source, (measured, _) => measured with { MaxStorageUnits = one.Slots })).Run).ToDisplayString());
        AssertRefusedForResources(await Process(source, (measured, _) => measured with { MaxStorageUnits = one.Slots - 1 }), $"metadata storage bound ({one.Slots - 1} slots)");
    }

    /// <summary>
    /// ONE ANALYSIS SERVES EVERY READ OF THE CLAUSE, so its work follows the number of reads. A member that captures <c>x</c> is refused at each
    /// read before anything is fetched, whichever clause is called, and a diagnostic limit keeps the first of them. A member that does not
    /// gives the value of the clause that is called: nothing is fetched for <c>H(0)</c>, and one module for <c>H(1)</c>, which then agrees with
    /// its eager twin. What the module declares changes nothing here. The reads are the elements of one list: written as rows of their own they
    /// would give the clause more outputs than <c>H(0)</c> has, which is an error that comes before the analysis.
    /// </summary>
    [Theory]
    [InlineData("public w = 1")]
    [InlineData("public unrelated = 1")]
    public async Task ManyReadsOfOneMember_ShareOneAnalysis(string module)
    {
        var rows = await Process(PendingReads(2, captures: true, selected: false), module: module);
        Assert.Equal(DiagnosticCode.BranchOutputArityMismatch, Assert.Single(rows.Parsed.Diagnostics).Code);
        Assert.Empty(rows.Ledgers);

        var work = new Dictionary<(int, bool), long>();
        foreach (var width in new[] { 1, 16, 32, 64 })
        foreach (var selected in new[] { false, true })
        {
            var refused = await Process(PendingReads(width, captures: true, selected, list: true), module: module);
            Assert.Equal(Enumerable.Range(0, width).Select(i => (DiagnosticCode.LocalOnlyProperty, (SourceSpan?)new SourceSpan(8, 2 + 5 * i, 8, 5 + 5 * i), FixedRead)), refused.Errors);
            Assert.Equal(width, Assert.IsType<RunResult.ParseFailure>(refused.Run).Errors.Count);
            AssertNothingRan(refused);
            var limited = await Process(PendingReads(width, captures: true, selected, list: true), limits: new() { MaxDiagnosticCount = 1 }, module: module);
            Assert.Equal(refused.Parsed.Diagnostics[0], limited.Parsed.Diagnostics[0]);
            Assert.Equal(width == 1 ? [] : [DiagnosticCode.DiagnosticCountExceeded], limited.Parsed.Diagnostics.Skip(1).Select(static d => d.Code));
            AssertNothingRan(limited);

            var source = PendingReads(width, captures: false, selected, list: true);
            var admitted = await Process(source, module: module);
            Assert.Empty(admitted.Parsed.Diagnostics);
            Assert.Equal(selected ? [Url] : [], admitted.Fetches);
            Assert.Equal(Assert.IsType<RunResult.Success>(KatLangEngine.Run(source.Replace($"'{Url}'", "{ " + module + " }", StringComparison.Ordinal))).ToDisplayString(),
                Assert.IsType<RunResult.Success>(admitted.Run).ToDisplayString());

            // One for the parse and one for the run.
            foreach (var (outcome, captures) in new[] { (refused, true), (admitted, false) })
            {
                Assert.Equal(2, outcome.Ledgers.Count);
                Assert.Equal(outcome.Ledgers[0].WorkCharged, outcome.Ledgers[1].WorkCharged);
                Assert.Equal(work.TryGetValue((width, captures), out var known) ? known : outcome.Ledgers[0].WorkCharged, outcome.Ledgers[0].WorkCharged);
                work[(width, captures)] = outcome.Ledgers[0].WorkCharged;
            }
        }

        foreach (var captures in new[] { false, true })
            Assert.Equal(2 * (work[(32, captures)] - work[(16, captures)]), work[(64, captures)] - work[(32, captures)]);
    }

    /// <summary>CANCELLATION COMES FIRST. A token cancelled as the analysis starts ends the operation with that token, whatever its allowance.</summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1_000)]
    public async Task ACancelledAnalysis_KeepsItsToken(long allowance)
    {
        using var parse = new CancellationTokenSource();
        var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(
            () => Process(Clause("z + x", "H(0)"), (measured, _) => measured with { MaxEvaluations = allowance }, cancelAtAnalysis: parse));
        Assert.Equal(parse.Token, cancelled.CancellationToken);
    }

    // The clause `H(n)` loads a module, and so does the clause `D(j)` written in it, whose analysis is needed again when `H(n)` is compiled.
    private static string Nested(string last) => $"H(0) = 42\nH(n) = {{\n    open '{Outer}'\n    T = load('{Outer}')\n    D(0) = 7\n    D(j) = {{\n        open '{Url}'\n        S(x) = {{\n            public W(z) = z + 1\n            0\n        }}\n        S.W(j)\n    }}\n    D(n - 1) + outer + T.outer\n}}\nmark(5)\n{last}";

    /// <summary>
    /// THE SAME RULE HOLDS WHILE A SELECTED BODY IS COMPILED. The program is admitted, its first row runs and calls the host, and
    /// <c>H(1)</c> fetches the module of the clause it selects. Compiling that body needs the analysis of the nested clause. When the
    /// analysis runs out, the run ends with the resource error, the body does not run, and the nested clause's module is not fetched.
    /// </summary>
    [Fact]
    public async Task AnAnalysisThatRunsOutInASelectedBody_EndsTheRun()
    {
        var full = await Process(Nested("H(1)"));
        Assert.Equal("5, 207", Assert.IsType<RunResult.Success>(full.Run).ToDisplayString().ReplaceLineEndings(", "));
        Assert.Equal([Outer], full.Fetches);
        Assert.Equal(1, full.Marks);
        // The parse, the admission of the run, and the compilation of the selected body.
        Assert.Equal([false, false, false], full.Ledgers.Select(static ledger => ledger.IsFailed));

        var work = full.Ledgers[2].WorkCharged;
        for (var allowance = 0L; allowance <= work; allowance++)
        {
            StaticQueryLimits Selected(StaticQueryLimits measured, int fetched) => fetched == 0 ? measured : measured with { MaxEvaluations = allowance };
            var skipped = await Process(Nested("H(0)"), Selected);
            Assert.Equal("5, 42", Assert.IsType<RunResult.Success>(skipped.Run).ToDisplayString().ReplaceLineEndings(", "));
            Assert.Empty(skipped.Fetches);

            var outcome = await Process(Nested("H(1)"), Selected);
            Assert.Empty(outcome.Parsed.Diagnostics);
            Assert.Equal([Outer], outcome.Fetches);
            Assert.Equal((1, 1L), (outcome.Marks, outcome.EvaluatorRuns));
            if (allowance == work)
            {
                Assert.IsType<RunResult.Success>(outcome.Run);
                continue;
            }

            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(outcome.Run).Errors);
            Assert.Equal(KatLangErrorCode.StaticStructureLimitExceeded, error.Code);
            Assert.Contains($"Static structure analysis exceeded its resource bound. The static operation exceeded its work bound ({allowance}). ", error.Message, StringComparison.Ordinal);
        }
    }

    /// <summary>
    /// A STOPPED ATTEMPT LEAVES THE CLAUSE AS IT WAS. Nothing is published, the lookup caches are as the parse left them, and the splices
    /// that were not published take no source allowance. The module that was fetched stays loaded. So the next attempt of the same
    /// program, with enough resources, fetches nothing again and gives the value.
    /// </summary>
    [Fact]
    public async Task AStoppedAttempt_PublishesNothing_AndTheNextOneStartsFresh()
    {
        const string module = "public outer = 100";
        var source = Nested("H(1)");
        var fetches = new List<string>();
        var parsed = await Parser.ParseAsync(source, new RunOptions
        {
            DownloadCode = (url, _) => { lock (fetches) fetches.Add(url); return ValueTask.FromResult(module); },
            HostOperations = HostOperations.Create(HostOperation.Create("mark", static (arguments, _) => arguments[0], "x")),
        });
        Assert.Empty(parsed.Diagnostics);
        var clause = Assert.IsType<Algorithm.Conditional>(Assert.Single(parsed.Root.Properties, static p => p.Name == "H").Value).Branches[1].Body;
        var region = Assert.IsType<DeferredModuleRegion>(clause.DeferredRegion);
        var cache = region.Exposure!.Scope.PropertyScope.MemberIndexes!;
        (int, int, int, int) Tables() => (cache.Count, cache.BodyLevelCount, cache.CompletedLevels.Count, cache.OpenBlockHeadLevels.Count);
        (int, long) Charged() => (region.Loader.SourceBudget.ModuleCount, region.Loader.SourceBudget.AggregateSource);
        var before = Tables();
        Assert.Equal((0, (long)source.Length), Charged());

        foreach (var attempt in new[] { 1, 2 })
        {
            region.Loader.TraversalObservations = new() { ClauseAnalysisLedger = static measured => new(measured with { MaxEvaluations = 3 }) };
            var refused = await region.MaterializeAsync(CancellationToken.None);
            var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(refused.Error);
            var diagnostic = Assert.Single(failure.Diagnostics);
            Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, DiagnosticSeverity.Error, (SourceSpan?)null), (diagnostic.Code, diagnostic.Severity, diagnostic.Span));
            Assert.Equal((attempt, false), (region.MaterializationAttempts, region.IsMaterialized));
            Assert.Equal(before, Tables());
            Assert.Equal((1, (long)source.Length + module.Length), Charged());
            Assert.Equal([Outer], fetches);
        }

        region.Loader.TraversalObservations = null;
        Assert.True((await region.MaterializeAsync(CancellationToken.None)).IsOk);
        // The download stays charged, and the published body pays for its two uses of the loaded module.
        Assert.Equal((1, (long)source.Length + 3 * module.Length), Charged());
        Assert.Equal([Outer], fetches);
    }
}
