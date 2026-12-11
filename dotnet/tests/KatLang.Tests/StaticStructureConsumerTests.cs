using System.Numerics;
using System.Runtime.CompilerServices;

namespace KatLang.Tests;

/// <summary>The production passes share one admitted structural operation.</summary>
public sealed class StaticStructureConsumerTests
{
    [Theory]
    [InlineData(1000)]
    [InlineData(2000)]
    public void DeterministicAdmission_OriginalWideSourceWitness(int size)
    {
        var source = "a=1\nb=2\nc=3\n" + string.Join('\n', Enumerable.Range(0, size)
            .Select(i => $"P{i}=a+b+c+{i}")) + $"\nP{size - 1}";
        var parsed = Parser.Parse(source);
        Assert.False(parsed.HasErrors, string.Join('\n', parsed.Diagnostics));
        var result = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        Assert.Equal((Decimal128)(size + 5), Assert.IsType<Result.Atom>(result.Value).Value);
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        var measurement = StaticStructureAdmission.Create(raw).Measurement;
        Assert.Equal(1024L * 1024 * 1024, measurement.GraphBytes);
        Assert.InRange(measurement.Limits.MaxEntries, 1, 1_048_576);
        Assert.InRange(measurement.Limits.MaxStorageUnits, 1, 16_777_216);
        Assert.InRange(measurement.Limits.MaxReads, 1, long.MaxValue - 1);
        Assert.InRange(measurement.Limits.MaxEvaluations, 1, long.MaxValue - 1);
    }

    [Theory]
    [InlineData("A=1\nA")]
    [InlineData("Lib={public V=7\n0}\nA=Lib\nB=A\nB.V")]
    [InlineData("Lib={public V=7\n0}\nA=Lib\nB=A\nP={open Lib,A,B\nV+0}\nP")]
    public async Task ExplicitAdmissionBudget_RefusesWithoutCompletedPublication(string source)
    {
        var options = new RunOptions { SourceProcessingLimits = new() { MaxStaticStructureBytes = 1024 } };
        foreach (var parsed in new[] { Parser.Parse(source, options), await Parser.ParseAsync(source, options) })
        {
            Assert.True(parsed.HasErrors);
            Assert.Contains(parsed.Diagnostics, d => d.Code == DiagnosticCode.StaticStructureLimitExceeded);
            Assert.DoesNotContain(parsed.Diagnostics, d => d.Code == DiagnosticCode.SelfDependentInferredParameters);
            Assert.Null(parsed.Root.CompletedStructure);
            Assert.Empty(parsed.Root.Properties);
        }
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source, options));
        Assert.Contains(failure.Errors, e => e.Code == KatLangErrorCode.StaticStructureLimitExceeded);
        Assert.False(Parser.Parse(source).HasErrors);
    }

    [Fact]
    public void ExplicitAdmissionBudget_ClampsWithoutOverflowAndRejectsInvalidValues()
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot("A=1\nA");
        var baseline = StaticStructureAdmission.Create(raw).Measurement;
        var clamped = StaticStructureAdmission.Create(raw, sourceProcessingLimits: new() { MaxStaticStructureBytes = long.MaxValue }).Measurement;
        Assert.Equal(baseline, clamped);
        Assert.Throws<ArgumentOutOfRangeException>(() => new SourceProcessingLimits { MaxStaticStructureBytes = 0 });
        Assert.Throws<ArgumentOutOfRangeException>(() => new SourceProcessingLimits { MaxStaticStructureBytes = -1 });
        using var cts = new CancellationTokenSource();
        cts.Cancel();
        Assert.Throws<OperationCanceledException>(() => StaticStructureAdmission.Create(raw,
            sourceProcessingLimits: new() { MaxStaticStructureBytes = 1 }, cancellationToken: cts.Token));
        var error = Assert.Throws<OperationCanceledException>(() => Parser.Parse("A=1\nA", new RunOptions
        {
            SourceProcessingLimits = new() { MaxStaticStructureBytes = 1 }, SourceProcessingCancellationToken = cts.Token,
        }));
        Assert.Equal(cts.Token, error.CancellationToken);
    }

    [Fact]
    public void ExplicitAdmissionBudget_SharedDagCountsEdgesAndDistinctNodes()
    {
        var shared = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var root = new Algorithm.User(null, [], [], Enumerable.Range(0, 256)
            .Select(i => new Property($"P{i}", shared)).ToArray(), []);
        var admitted = StaticStructureAdmission.Create(root, sourceProcessingLimits: new() { MaxStaticStructureBytes = 1024 * 1024 }, phase: StaticAstPhase.Resolved);
        Assert.True(admitted.Measurement.Edges > admitted.Measurement.Nodes);
        Assert.Throws<StaticQueryLimitExceededException>(() => StaticStructureAdmission.Create(root,
            sourceProcessingLimits: new() { MaxStaticStructureBytes = 1024 }, phase: StaticAstPhase.Resolved));
        Assert.Null(root.CompletedStructure);
    }

    [Fact]
    public async Task ExplicitAdmissionBudget_IsInheritedByEagerAndDeferredModuleCompilation()
    {
        var downloads = 0;
        var module = string.Join('\n', Enumerable.Range(0, 1000).Select(i => $"public P{i}={i}+0")) + "\npublic V=7\n0";
        var options = new RunOptions
        {
            SourceProcessingLimits = new() { MaxStaticStructureBytes = 4 * 1024 * 1024 },
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult(module); },
        };
        var eager = await Parser.ParseAsync("open 'https://modules.example/large.kat'\nV+0", options);
        Assert.Contains(eager.Diagnostics, d => d.Code == DiagnosticCode.StaticStructureLimitExceeded);
        Assert.Null(eager.Root.CompletedStructure);
        const string family = "F(true)={open 'https://modules.example/large.kat'\nV+0}\nF(false)=0\n";
        downloads = 0;
        Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(family + "F(false)", options));
        Assert.Equal(0, downloads);
        var refused = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(family + "F(true)", options));
        Assert.Contains(refused.Errors, e => e.Code == KatLangErrorCode.StaticStructureLimitExceeded);
        Assert.Equal(1, downloads);
    }

    private static (Algorithm Root, DiagnosticBag Diagnostics, StaticStructureOperation Operation) Process(string source, bool reverse = false)
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot(source);
        if (reverse) raw = raw with { Properties = raw.Properties.Reverse().ToArray() };
        var operation = new StaticStructureOperation(raw, new(20_000_000, 4, 2_000_000, 80_000_000));
        var diagnostics = new DiagnosticBag();
        var modules = new ModuleUnits();
        var detectedInput = ParameterDetector.DetectPrevalidated(raw, diagnostics: diagnostics, modules: modules, structuralOperation: operation);
        var (detected, _) = detectedInput;
        if (diagnostics.Any(d => d.Code == DiagnosticCode.SelfDependentInferredParameters)) return (detected, diagnostics, operation);
        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected, diagnostics: diagnostics, modules: modules, structuralOperation: operation);
        var exposed = PropertyExposureResolver.Resolve(resolved, observations: null, hostOperations: null, modules: modules);
        return (exposed, diagnostics, operation);
    }

    [Theory]
    [InlineData("F = x + 1\nF(41)", 42)]
    [InlineData("Lib = { public V = 42\n0 }\nA = Lib\nA.V", 42)]
    [InlineData("F(v)=0\nK(v)=7\nA=A.F\nP=A.x\nP(K)", 7)]
    [InlineData("P(x) = { A = x.Q\n5 }\nP(9)", 5)]
    [InlineData("F(0)=1\nF(x)=x+1\nF(41)", 42)]
    [InlineData("Mk(n)=n+1\nCnt(k)=k\nF(x)=x\nH=if(true,1,A.repeat(Cnt))\nA=Mk(F+0).Algorithm\nH(1)", 1)]
    [InlineData("Mk(n)=n+1\nCnt(k)=k\nF(x)=x\nLib={public Me=Lib\npublic A=Mk(F+0).Algorithm\npublic H=if(true,1,Me.A.repeat(Cnt))\n0}\nLib.H(1)", 1)]
    public void ActualPassesShareStructuralFacts(string source, int expected)
    {
        foreach (var reversed in new[] { false, true })
        {
            var result = Process(source, reversed);
            Assert.Empty(result.Diagnostics);
            var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.Root));
            Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
            Assert.Equal(new Decimal128[] { expected }, actual.Value);
        }
    }

    [Theory]
    [InlineData("A.3.1")]
    [InlineData("A.3.2")]
    [InlineData("A.3.3a")]
    [InlineData("A.3.3b")]
    public void ApprovedSelfDependentCases_ReportA1ThroughActualDetection(string witness)
    {
        foreach (var reversed in new[] { false, true })
        {
            var result = Process(StaticStructureWitnessSources.Cases[witness], reversed);
            var diagnostic = Assert.Single(result.Diagnostics, d => d.Code == DiagnosticCode.SelfDependentInferredParameters
                && d.Message.Contains("'P'", StringComparison.Ordinal));
            Assert.Contains("Declare the parameters explicitly", diagnostic.Message);
            Assert.NotNull(diagnostic.Span);
        }
    }

    [Fact]
    public void StrataZeroGet_Reaches42ThroughTheActualPasses()
    {
        var result = Process(StaticStructureWitnessSources.Cases["strata0-get"]);
        Assert.Empty(result.Diagnostics);
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.Root));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 42 }, actual.Value);
    }

    [Fact]
    public void StrataZeroAmbiguity_IsAStaticDiagnosticFromActualDetection()
    {
        var result = Process(StaticStructureWitnessSources.Cases["strata0-ambiguous"]);
        Assert.Contains(result.Diagnostics, d => d.Code == DiagnosticCode.AmbiguousOpen);
    }

    [Fact]
    public void PrivatePipelineRunsTheSharedProductionPassesAndCompletedValidators()
    {
        var result = FrontEndPipeline.Process(StaticStructureWitnessSources.Cases["strata0-get"]);
        Assert.False(result.HasErrors, string.Join('\n', result.Diagnostics.Select(d => d.Message)));
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 42 }, actual.Value);
    }

    [Fact]
    public void PrivatePipelineStopsBeforeLiftingAfterA1()
    {
        var result = FrontEndPipeline.Process(StaticStructureWitnessSources.Cases["A.3.1"]);
        Assert.Contains(result.Diagnostics, d => d.Code == DiagnosticCode.SelfDependentInferredParameters);
        Assert.True(result.HasErrors);
    }

    [Fact]
    public void AdmissionIsScaledAndResourceFailuresRemainDistinctFromA1()
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot("P = x + y\nP(1,2)");
        var admitted = StaticStructureAdmission.Create(raw, sourceProcessingLimits: new() { MaxStaticStructureBytes = 256 * 1024 * 1024 });
        Assert.True(admitted.Measurement.Nodes > 0);
        Assert.True(admitted.Measurement.Limits.MaxEntries > 4096);
        var refused = Assert.Throws<StaticQueryLimitExceededException>(() => StaticStructureAdmission.Create(raw, sourceProcessingLimits: new() { MaxStaticStructureBytes = 1024 }));
        Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, StaticStructureAdmission.Rejection(refused).Code);
    }

    /// <summary>
    /// The refusal names the exhausted counter and then says what a host can do: the envelope is at most 1 GiB and a
    /// host may only lower it. The exact text is pinned on the parser, async parser and engine routes, and on a direct
    /// rejection; the kind stays <see cref="DiagnosticCode.StaticStructureLimitExceeded"/>.
    /// </summary>
    [Fact]
    public async Task Refusal_NamesTheExhaustedCounter_AndThatTheEnvelopeCannotBeRaised()
    {
        // Three alias rows need 194 entries (36 per row plus 86); a 64-KiB envelope allows 64. That is the envelope's part
        // of the mixed entry bound, far below the program's part, so the envelope sentence explains it (both sides:
        // EntryBoundRefusal_ExplainsThePartThatSetIt_OnBothSidesOfTheMixedLimit).
        const string source = "A0 = A1\nA1 = A2\nA2 = A3\nA3 = 42\nA0";
        const string envelope = "The program exceeds the host's static-structure envelope (at most 1 GiB; a host may only lower it).";
        const string expected = "Static structure analysis exceeded its resource bound. The static queries exceeded their entry bound (64). " + envelope;
        var options = new RunOptions { SourceProcessingLimits = new() { MaxStaticStructureBytes = 64 * 1024 } };
        foreach (var parsed in new[] { Parser.Parse(source, options), await Parser.ParseAsync(source, options) })
        {
            var refusal = Assert.Single(parsed.Diagnostics, d => d.Code == DiagnosticCode.StaticStructureLimitExceeded);
            Assert.Equal(DiagnosticSeverity.Error, refusal.Severity);
            Assert.Equal(expected, refusal.Message);
        }

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source, options));
        var error = Assert.Single(failure.Errors, e => e.Code == KatLangErrorCode.StaticStructureLimitExceeded);
        Assert.Equal(expected, error.Message);
        Assert.False(Parser.Parse(source).HasErrors);

        // Every counter's own sentence comes first, and the envelope sentence follows it.
        var direct = StaticStructureAdmission.Rejection(new StaticQueryLimitExceededException("Static source admission exceeded its edge-work envelope."));
        Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, direct.Code);
        Assert.Equal("Static structure analysis exceeded its resource bound. Static source admission exceeded its edge-work envelope. " + envelope, direct.Message);
        Assert.Null(direct.Span);
    }

    /// <summary>
    /// The WORK bound's refusal has its own last sentence. The bound scales with the admitted structure and does not
    /// move with <see cref="SourceProcessingLimits.MaxStaticStructureBytes"/>, so the envelope sentence ("a host may
    /// only lower it") would misstate the remedy: lowering the envelope never lowers the work bound. The ledger marks its
    /// work refusal, and only that one; its storage bound keeps the envelope sentence. The routes are pinned in
    /// <c>ExposureSettlementFrameChargeTests</c>; the read bound's and signature selection's own sentences are pinned in
    /// <c>StaticQueryEngineTests</c> and <c>SignatureSelectionTests</c>, the entry bound's, the refinement limit's and
    /// the certificate ceiling's in the three tests that follow, and every kind's sentence below.
    /// </summary>
    [Fact]
    public void WorkBoundRefusal_SaysTheBoundScalesWithTheProgram_NotThatTheHostMayLowerIt()
    {
        const string workBound = "This bound scales with the size of the analyzed program (16,384 + 1,024 per node and edge) rather than with the host's static-structure envelope, so no envelope setting raises or lowers it.";
        const string envelope = "The program exceeds the host's static-structure envelope (at most 1 GiB; a host may only lower it).";

        var work = Assert.Throws<StaticQueryLimitExceededException>(
            () => new StaticQueryResourceBudget(new StaticQueryLimits(MaxEvaluations: 3, MaxRefinements: 4)).Work(4));
        Assert.Equal(StaticQueryBoundKind.Work, work.Bound);
        var refusal = StaticStructureAdmission.Rejection(work);
        Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, refusal.Code);
        Assert.Null(refusal.Span);
        Assert.Equal(
            "Static structure analysis exceeded its resource bound. The static operation exceeded its work bound (3). " + workBound,
            refusal.Message);

        var storage = Assert.Throws<StaticQueryLimitExceededException>(
            () => new StaticQueryResourceBudget(new StaticQueryLimits(MaxEvaluations: 100, MaxRefinements: 4, MaxStorageUnits: 3)).Reserve(4));
        Assert.Equal(StaticQueryBoundKind.Envelope, storage.Bound);
        Assert.Equal(
            "Static structure analysis exceeded its resource bound. The static operation exceeded its metadata storage bound (3 slots). " + envelope,
            StaticStructureAdmission.Rejection(storage).Message);

        // Each kind's sentence, in full: none of the non-envelope bounds says that a host may lower it.
        Assert.Equal(envelope, StaticStructureAdmission.EnvelopeSentence);
        Assert.Equal(workBound, StaticStructureAdmission.WorkBoundSentence);
        Assert.Equal(
            "This bound scales with the size of the analyzed program (65,536 + 4,096 per node and edge) rather than with the host's static-structure envelope, so no envelope setting raises or lowers it.",
            StaticStructureAdmission.ReadBoundSentence);
        Assert.Equal(
            "This limit is fixed: the count doubles with each .Algorithm link classified together, and 2^62 or more is refused whatever the size of the program or the host's static-structure envelope, so no host setting raises or lowers it.",
            StaticStructureAdmission.SignatureEnumerationSentence);
        // The entry bound's program part: a host that lowers the envelope far enough makes the envelope part the smaller,
        // so this sentence says only that no envelope setting raises it.
        Assert.Equal(
            "This bound scales with the size of the analyzed program (4,096 + 128 per node and edge) and is below what the host's static-structure envelope allows (one entry per KiB), so no envelope setting raises it.",
            StaticStructureAdmission.ProgramScaledEntryBoundSentence);
        Assert.Equal(
            "This limit is fixed: no static query may refine its answer more often, whatever the size of the program or the host's static-structure envelope, so no host setting raises or lowers it.",
            StaticStructureAdmission.RefinementLimitSentence);
        Assert.Equal(
            "This limit is fixed: a namespace certificate counts at most 2,147,483,647 records, whatever the size of the program or the host's static-structure envelope, so no host setting raises or lowers it.",
            StaticStructureAdmission.CertificateStorageSentence);
        foreach (var (kind, sentence) in new[]
        {
            (StaticQueryBoundKind.Reads, StaticStructureAdmission.ReadBoundSentence),
            (StaticQueryBoundKind.SignatureEnumeration, StaticStructureAdmission.SignatureEnumerationSentence),
            (StaticQueryBoundKind.ProgramScaledEntries, StaticStructureAdmission.ProgramScaledEntryBoundSentence),
            (StaticQueryBoundKind.Refinements, StaticStructureAdmission.RefinementLimitSentence),
            (StaticQueryBoundKind.CertificateStorage, StaticStructureAdmission.CertificateStorageSentence),
        })
        {
            Assert.Equal("Static structure analysis exceeded its resource bound. The counter. " + sentence,
                StaticStructureAdmission.Rejection(new StaticQueryLimitExceededException("The counter.", kind)).Message);
            Assert.DoesNotContain("may only lower it", sentence, StringComparison.Ordinal);
        }

        // Every kind has a sentence of its own: none falls through to the unreachable arm, and no two kinds share one.
        var explained = Enum.GetValues<StaticQueryBoundKind>()
            .Select(kind => StaticStructureAdmission.Rejection(new StaticQueryLimitExceededException("The counter.", kind)).Message)
            .ToArray();
        Assert.Equal(7, explained.Length);
        Assert.Equal(explained.Length, explained.Distinct(StringComparer.Ordinal).Count());
    }

    /// <summary>
    /// The ENTRY bound is mixed: the smaller of one entry per KiB of the envelope and 4,096 + 128 per admitted node and
    /// edge. Its refusal explains the part that set it, on both sides of the point where the two parts meet, while the
    /// threshold stays the same number on both sides. Under the default envelope the program's part is the smaller for
    /// every small program; at a tie the envelope bounds the entries as much as the program does, so the envelope
    /// sentence stays true there (the envelope part rounds down to whole KiB). Both refusal sites are covered at the
    /// admitted limits: the engine's, by a chain of fresh keys that stops at the first key over the bound (at most
    /// 4,096 + 128F + 1 keys, about 26,000 for this small program, never a ceiling-size graph), and the callback graph's,
    /// by a count alone. The source route of the envelope side is
    /// <see cref="Refusal_NamesTheExhaustedCounter_AndThatTheEnvelopeCannotBeRaised"/>.
    /// </summary>
    [Fact]
    public void EntryBoundRefusal_ExplainsThePartThatSetIt_OnBothSidesOfTheMixedLimit()
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot("A=1\nA");
        var measured = StaticStructureAdmission.Create(raw).Measurement;
        var facts = measured.Nodes + measured.Edges;
        var program = 4096 + 128 * facts;
        // The default envelope allows 1,048,576 entries, so its part is the larger for fewer than 8,160 nodes and edges.
        Assert.InRange(facts, 1, 8_159);
        var cases = new (long? Envelope, long Entries, bool ProgramScaled)[]
        {
            (null, program, true),
            (1024 * (program + 1), program, true),       // one KiB above the meeting point
            (1024 * (program + 1) - 1, program, false),  // one byte less: the envelope's part rounds down to a tie
            (1024 * program, program, false),            // the meeting point
            (1024 * (program - 1), program - 1, false),  // one KiB below it
            (64 * 1024, 64, false),                      // the envelope of the source-route test
        };
        foreach (var (envelope, entries, programScaled) in cases)
        {
            var limits = StaticStructureAdmission.Create(raw,
                sourceProcessingLimits: envelope is { } bytes ? new() { MaxStaticStructureBytes = bytes } : null).Measurement.Limits;
            var kind = programScaled ? StaticQueryBoundKind.ProgramScaledEntries : StaticQueryBoundKind.Envelope;
            var sentence = programScaled ? StaticStructureAdmission.ProgramScaledEntryBoundSentence : StaticStructureAdmission.EnvelopeSentence;
            Assert.Equal(entries, limits.MaxEntries);
            Assert.Equal(programScaled, limits.ProgramScaledEntries);
            Assert.Equal(kind, limits.EntryBound);

            var engine = new StaticQueryEngine<int, int>(new EntryChain(), limits: limits);
            var refusal = Assert.Throws<StaticQueryLimitExceededException>(() => engine.Get(0));
            Assert.Equal(kind, refusal.Bound);
            Assert.Equal(entries, engine.Statistics.Entries);
            var diagnostic = StaticStructureAdmission.Rejection(refusal);
            Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, diagnostic.Code);
            Assert.Null(diagnostic.Span);
            Assert.Equal(
                $"Static structure analysis exceeded its resource bound. The static queries exceeded their entry bound ({entries}). " + sentence,
                diagnostic.Message);

            // The callback graph shares the bound with the engine's entries: one running entry leaves room for one
            // record fewer than the bound, and a count of the bound itself is refused with the same explanation.
            Assert.Equal(0, new StaticQueryEngine<int, int>(new CallbackCount((int)entries - 1), limits: limits).Get(0));
            var callback = Assert.Throws<StaticQueryLimitExceededException>(
                () => new StaticQueryEngine<int, int>(new CallbackCount((int)entries), limits: limits).Get(0));
            Assert.Equal(kind, callback.Bound);
            Assert.Equal(
                $"Static structure analysis exceeded its resource bound. The static query callback graph exceeded its entry bound ({entries}). " + sentence,
                StaticStructureAdmission.Rejection(callback).Message);
        }
    }

    /// <summary>
    /// The REFINEMENT limit is fixed: every admitted operation allows four strict changes of one query's answer, whatever
    /// the program's size or the envelope, and its refusal says that no host setting moves it. The production fact order
    /// changes a fact at most twice. In the test definition one key settles after four changes. A second key in the
    /// same engine gets its own four changes before the fifth is refused.
    /// </summary>
    [Fact]
    public void RefinementLimitRefusal_IsFixed_AndSaysNoHostSettingMovesIt()
    {
        const string expected = "Static structure analysis exceeded its resource bound. A static query exceeded its refinement bound (4). "
            + "This limit is fixed: no static query may refine its answer more often, whatever the size of the program or the host's static-structure envelope, so no host setting raises or lowers it.";
        var small = SourceProvenance.ParseSyntaxValidRoot("A=1\nA");
        var wide = SourceProvenance.ParseSyntaxValidRoot(string.Join('\n', Enumerable.Range(0, 100).Select(i => $"P{i} = {i}")) + "\nP0");
        foreach (var raw in new[] { small, wide })
        {
            foreach (var envelope in new long?[] { null, 256L * 1024 * 1024, 64 * 1024 })
            {
                var limits = StaticStructureAdmission.Create(raw,
                    sourceProcessingLimits: envelope is { } bytes ? new() { MaxStaticStructureBytes = bytes } : null).Measurement.Limits;
                Assert.Equal(4, limits.MaxRefinements);

                var engine = new StaticQueryEngine<int, int>(new Climb(), limits: limits);
                Assert.Equal(4, engine.Get(4));
                Assert.Equal(4L, engine.Statistics.ValueChanges);
                var refusal = Assert.Throws<StaticQueryLimitExceededException>(() => engine.Get(5));
                Assert.Equal(StaticQueryBoundKind.Refinements, refusal.Bound);
                var statistics = engine.Statistics;
                Assert.Equal((2, 8L), (statistics.Entries, statistics.ValueChanges));
                var diagnostic = StaticStructureAdmission.Rejection(refusal);
                Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, diagnostic.Code);
                Assert.Null(diagnostic.Span);
                Assert.Equal(expected, diagnostic.Message);
            }
        }
    }

    /// <summary>
    /// A namespace certificate holds its record count in a 32-bit integer: a FIXED ceiling with its own explanation, at
    /// the same threshold as before (a count of 2,147,483,647 is accepted, any larger one refused, with no overflow on the
    /// way). It is pinned from counts, never from that many records, because no operation reaches it: a certificate
    /// charges each count to the callback graph's entry bound before it adds a record, and that bound refuses the
    /// largest count a certificate could present even under the unbounded limits (one running entry leaves
    /// 2,147,483,646 records), while admission never allows more entries than one per KiB of the 1-GiB envelope.
    /// </summary>
    [Fact]
    public void CertificateStorageCeiling_IsFixed_AndTheCallbackEntryBoundRefusesFirst()
    {
        Assert.Equal(int.MaxValue, StaticStructureQueries.NamespaceCertificateTotal(int.MaxValue - 1, 0, 1));
        Assert.Equal(int.MaxValue, StaticStructureQueries.NamespaceCertificateTotal(int.MaxValue / 2, int.MaxValue / 2 + 1, 0));
        foreach (var (live, temporary, extra) in new[] { (int.MaxValue, 0, 1), (int.MaxValue / 2 + 1, int.MaxValue / 2 + 1, 0), (int.MaxValue, int.MaxValue, 1) })
        {
            var refusal = Assert.Throws<StaticQueryLimitExceededException>(() => StaticStructureQueries.NamespaceCertificateTotal(live, temporary, extra));
            Assert.Equal(StaticQueryBoundKind.CertificateStorage, refusal.Bound);
            var diagnostic = StaticStructureAdmission.Rejection(refusal);
            Assert.Equal(DiagnosticCode.StaticStructureLimitExceeded, diagnostic.Code);
            Assert.Null(diagnostic.Span);
            Assert.Equal(
                "Static structure analysis exceeded its resource bound. The namespace certificate exceeded its storage bound. "
                + StaticStructureAdmission.CertificateStorageSentence,
                diagnostic.Message);
        }

        // Under the unbounded limits the callback graph accepts at most 2,147,483,646 records and refuses the next count,
        // so a certificate's own ceiling is never crossed. These are counts: nothing of that size is allocated.
        Assert.Equal(0, new StaticQueryEngine<int, int>(new CallbackCount(int.MaxValue - 1), limits: StaticQueryLimits.Default).Get(0));
        var first = Assert.Throws<StaticQueryLimitExceededException>(
            () => new StaticQueryEngine<int, int>(new CallbackCount(int.MaxValue), limits: StaticQueryLimits.Default).Get(0));
        Assert.Equal($"The static query callback graph exceeded its entry bound ({int.MaxValue}).", first.Message);
        Assert.Equal(StaticQueryBoundKind.Envelope, first.Bound);
        // The largest request is clamped to the 1-GiB envelope, whose part of the entry bound is 1,048,576 entries.
        var largest = StaticStructureAdmission.Create(SourceProvenance.ParseSyntaxValidRoot("A=1\nA"),
            sourceProcessingLimits: new() { MaxStaticStructureBytes = long.MaxValue }).Measurement;
        Assert.Equal(SourceProcessingLimits.MaxSupportedStaticStructureBytes, largest.GraphBytes);
        Assert.InRange(largest.Limits.MaxEntries, 1, largest.GraphBytes / 1024);
    }

    /// <summary>Key k reads key k + 1, so a solve from key 0 discovers fresh keys until the entry bound refuses one.</summary>
    private sealed class EntryChain : IStaticQueryDefinition<int, int>
    {
        public StaticQueryStep<int> Compute(int key, StaticQueryReader<int, int> reader) => StaticQueryStep.Complete(reader.Read(key + 1));
        public int Initial(int key) => 0;
        public int PathCycleValue => -1;
        public bool ValueEquals(int left, int right) => left == right;
        public bool IsRefinement(int before, int after) => before == after;
    }

    /// <summary>Each key's answer increases by one on every computation until it reaches the key.</summary>
    private sealed class Climb : IStaticQueryDefinition<int, int>
    {
        public StaticQueryStep<int> Compute(int key, StaticQueryReader<int, int> reader) => StaticQueryStep.Complete(Math.Min(key, reader.Read(key) + 1));
        public int Initial(int key) => 0;
        public int PathCycleValue => -1;
        public bool ValueEquals(int left, int right) => left == right;
        public bool IsRefinement(int before, int after) => after >= before;
    }

    /// <summary>One key whose computation charges a callback graph of <paramref name="liveEntries"/> records, as a certificate does.</summary>
    private sealed class CallbackCount(int liveEntries) : IStaticQueryDefinition<int, int>
    {
        public StaticQueryStep<int> Compute(int key, StaticQueryReader<int, int> reader)
        {
            reader.ChargeAuxiliary(liveEntries);
            return StaticQueryStep.Complete(0);
        }
        public int Initial(int key) => 0;
        public int PathCycleValue => -1;
        public bool ValueEquals(int left, int right) => left == right;
        public bool IsRefinement(int before, int after) => before == after;
    }

    [Fact]
    public void PublishedAliasesDoNotRetainTheQueryOperation()
    {
        var result = CompileAndReleaseOperation();
        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
        Assert.False(result.Operation.IsAlive);
        GC.KeepAlive(result.Root);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static (Algorithm Root, WeakReference Operation) CompileAndReleaseOperation()
    {
        var result = Process("Lib={public V=42\n0}\nA=Lib\nA.V");
        Assert.Empty(result.Diagnostics);
        return (result.Root, new(result.Operation));
    }

    [Fact]
    public void SelfPathSignatureChain_PreservesTheExistingFortyMemberProgram()
    {
        var source = "open M\nM={public fam(0)=0\npublic fam(n)=n}\nF(x)=x\nLib={\n"
            + string.Join('\n', Enumerable.Range(1, 39).Select(i => $"public A{i}=fam(Lib.A{i+1})+0"))
            + "\npublic A40=F+0\n0}\nLib.A1(3)";
        var result = FrontEndPipeline.Process(source);
        Assert.False(result.HasErrors, string.Join('\n', result.Diagnostics.Select(d => d.Message)));
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 3 }, actual.Value);
    }

    /// <summary>
    /// Written parameter lists escape the circular inference of witness A.3.1. What the front end still reports are the
    /// reads <c>L</c> and <c>L3</c> make of <c>P.R</c> and <c>P.R2</c>, which with the lists depend on <c>P</c>'s
    /// parameters and are written outside every call of <c>P</c>: they can never pass, and since the owner decision of
    /// 2026-12-09 (Option B) they are refused before the program runs although no route reads them. The elaborated tree
    /// still evaluates.
    /// </summary>
    [Fact]
    public void ExplicitParametersEscapeTheApprovedCircularInferenceWitness()
    {
        var source = StaticStructureWitnessSources.Cases["A.3.1"].Replace("P = {", "P(x,y) = {", StringComparison.Ordinal)
            .Replace("P(K)", "P(5,6)", StringComparison.Ordinal);
        var result = FrontEndPipeline.Process(source);
        Assert.All(result.Diagnostics, static diagnostic => Assert.True(SourceProvenance.IsNeverPassingRead(diagnostic), diagnostic.Message));
        Assert.Equal(
            ["Property 'R' on `P` is local-only because it depends on parameter 'x' of `P`",
                "Property 'R2' on `P` is local-only because it depends on parameter 'y' of `P`"],
            result.Diagnostics.Select(static diagnostic => diagnostic.Message[..diagnostic.Message.IndexOf(", and no call", StringComparison.Ordinal)]));
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 11 }, actual.Value);
    }

    [Fact]
    public async Task PrivateCandidateRunsGenericOptimizedAndSuspendingAsync()
    {
        const string source = "F=x+1\nPause()+F(41)";
        var operations = HostOperations.Create(HostOperation.Create("Pause", (_, _) => new Result.Atom(0)));
        var compiled = FrontEndPipeline.Process(source, new RunOptions { HostOperations = operations });
        Assert.False(compiled.HasErrors);
        foreach (var optimized in new[] { false, true })
        {
            var (result, _) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(compiled.ElaboratedRoot), null,
                enableOptimizations: optimized, hostOperations: operations);
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : "");
            Assert.Equal((Decimal128)42, Assert.IsType<Result.Atom>(result.Value.Value).Value);
        }
        var suspending = HostOperations.Create(HostOperation.CreateAsync("Pause", async (_, _) => { await Task.Yield(); return new Result.Atom(0); }));
        compiled = FrontEndPipeline.Process(source, new RunOptions { HostOperations = suspending });
        Assert.False(compiled.HasErrors);
        var (asynchronous, _) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(compiled.ElaboratedRoot), null, hostOperations: suspending);
        Assert.False(asynchronous.IsError, asynchronous.IsError ? asynchronous.Error.ToString() : "");
        Assert.Equal((Decimal128)42, Assert.IsType<Result.Atom>(asynchronous.Value.Value).Value);
    }

    [Fact]
    public async Task EagerModulesShareIdentityAndRemainHygienicThroughThePrivateConsumers()
    {
        var downloads = 0;
        var options = new RunOptions
        {
            AllowedHosts = ["mods.test"],
            DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult("public V=21\n0"); },
        };
        var result = await FrontEndPipeline.ProcessAsync(
            "M1=load('https://mods.test/a.kat')\nM2=load('https://mods.test/a.kat')\nA=M1\nA.V+M2.V", options);
        Assert.False(result.HasErrors, string.Join('\n', result.Diagnostics.Select(d => d.Message)));
        Assert.Equal(1, downloads);
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 42 }, actual.Value);
        result = await FrontEndPipeline.ProcessAsync(
            "M=load('https://mods.test/a.kat')\nP(V)={open M\nV+0}\nP(7)", options);
        Assert.False(result.HasErrors, string.Join('\n', result.Diagnostics.Select(d => d.Message)));
        actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.False(actual.IsError, actual.IsError ? actual.Error.ToString() : "");
        Assert.Equal(new Decimal128[] { 7 }, actual.Value);
    }

    [Fact]
    public void BlockHeadedRuntimeLinkUsesItsRawQueryDefinitionAfterQ8RewritesTheBlock()
    {
        var result = FrontEndPipeline.Process(
            "Mk(n)=n+1\nF(x)=x\nH={public A=Mk(F+0).Algorithm}.A.abs+0\nH(3)");
        Assert.False(result.HasErrors, string.Join('\n', result.Diagnostics.Select(d => d.Message)));
        var actual = Evaluator.RunFlat(new Expr.AlgorithmExpr(result.ElaboratedRoot));
        Assert.True(actual.IsError);
        Assert.Equal(KatLangErrorCode.TypeMismatch, actual.Error.Code);
    }

    [Fact]
    public void AdmissionBoundsRepeatedEdges_WithoutQueuingEveryOccurrence()
    {
        var shared = new Expr.Num(0);
        var raw = new Algorithm.User(null, [], [], [], Enumerable.Repeat<Expr>(shared, 1_000_000).ToArray());
        var before = GC.GetAllocatedBytesForCurrentThread();
        var error = Assert.Throws<StaticQueryLimitExceededException>(() => StaticStructureAdmission.Create(raw, sourceProcessingLimits: new() { MaxStaticStructureBytes = 1024 * 1024 }));
        Assert.Contains("edge-work", error.Message);
        Assert.InRange(GC.GetAllocatedBytesForCurrentThread() - before, 1, 2 * 1024 * 1024);
    }

    [Fact]
    public void NeverCalledRootInputsDoNotBecomeCallableOpenHeads()
    {
        var raw = SourceProvenance.ParseSyntaxValidRoot("Q.X\nP={open Q\n0}\n0");
        var operation = new StaticStructureOperation(raw, new(1_000_000, 4, 200_000, 4_000_000));
        var rootLevel = ElaboratedScopeLookup.CreateScope(raw, operation.CreatePreludeScope());
        var bindings = ParameterOwnership.Empty.Extend(rootLevel, new[] { "Q", "X" }, ownerIsNeverCalled: true);
        Assert.Equal(OwnedDeclarationKind.Parameter, ElaboratedScopeLookup.SelectOwnedDeclaration(rootLevel, "Q", bindings).Kind);
        Assert.Equal(OwnedDeclarationKind.None, ElaboratedScopeLookup.SelectOwnedDeclaration(rootLevel, "Q", bindings.CallableBindings).Kind);
        var ordinary = FrontEndPipeline.Process("Q.X\nP={open Q\n0}\n0");
        var candidate = FrontEndPipeline.Process("Q.X\nP={open Q\n0}\n0");
        Assert.Equal(ordinary.Diagnostics.Select(d => (d.Code, d.Message)), candidate.Diagnostics.Select(d => (d.Code, d.Message)));
    }

    [Fact]
    public async Task NestedOpenLinkHead_DoesNotInventAnOuterProviderCycle()
    {
        const string prefix = "open P2\nMk(n)=n+1\nF(x)=x\nG(g)=g\nfam(0)=0\nfam(n)=n\n";
        string[] declarations = [
            "P2={public X2=Mk(F+0).Algorithm\npublic V=P1+0\n0}",
            "P1={open Q\npublic X1=Mk(X2.fam+0).Algorithm\nG+0}",
            "Q={public X2=Mk(y).Algorithm}"];
        int[][] orders = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
        foreach (var order in orders)
        {
            var source = prefix + string.Join('\n', order.Select(i => declarations[i])) + "\nP2.V(7)";
            var compiled = FrontEndPipeline.Process(source);
            Assert.False(compiled.HasErrors, string.Join('\n', compiled.Diagnostics.Select(d => d.Message)));
            var p2 = Assert.IsType<Algorithm.User>(compiled.ElaboratedRoot.Properties.Single(p => p.Name == "P2").Value);
            Assert.Equal(new[] { "g" }, p2.Properties.Single(p => p.Name == "V").Value.Params);
            foreach (var optimized in new[] { false, true })
            {
                var (result, _) = Evaluator.RunCountedObserved(new Expr.AlgorithmExpr(compiled.ElaboratedRoot), null,
                    enableOptimizations: optimized);
                Assert.False(result.IsError, result.IsError ? result.Error.ToString() : "");
                Assert.Equal((Decimal128)7, Assert.IsType<Result.Atom>(result.Value.Value).Value);
            }
            var (asyncResult, _) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(compiled.ElaboratedRoot), null);
            Assert.False(asyncResult.IsError, asyncResult.IsError ? asyncResult.Error.ToString() : "");
            Assert.Equal((Decimal128)7, Assert.IsType<Result.Atom>(asyncResult.Value.Value).Value);

            var pauses = 0;
            var host = HostOperations.Create(HostOperation.CreateAsync("Pause", async (_, _) =>
            {
                await Task.Yield();
                pauses++;
                return new Result.Atom(0);
            }));
            var suspendedSource = source.Replace("\nP2.V(7)", "\nPause()+P2.V(7)", StringComparison.Ordinal);
            var suspended = FrontEndPipeline.Process(suspendedSource, new RunOptions { HostOperations = host });
            Assert.False(suspended.HasErrors, string.Join('\n', suspended.Diagnostics.Select(d => d.Message)));
            var (suspendedResult, _) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(suspended.ElaboratedRoot), null, hostOperations: host);
            Assert.False(suspendedResult.IsError, suspendedResult.IsError ? suspendedResult.Error.ToString() : "");
            Assert.Equal((Decimal128)7, Assert.IsType<Result.Atom>(suspendedResult.Value.Value).Value);
            Assert.Equal(1, pauses);
        }
    }
}
