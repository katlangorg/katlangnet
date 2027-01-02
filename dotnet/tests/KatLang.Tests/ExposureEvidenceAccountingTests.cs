using static KatLang.Tests.ExposureEvidenceSources;

namespace KatLang.Tests;

/// <summary>
/// WHAT THE EVIDENCE OF A FIXED VERDICT AND THE STORES OF EXPOSURE COST (January 1 2027; RUN-03: a resource policy of this host, which
/// changes no verdict, classification or binding). Two parts of the front end could hold or visit far more than the program writes:
/// <list type="bullet">
/// <item>the evidence that no module can change why a marked name is refused (<c>FixedVerdicts.MayChange</c>), which walked every
/// written path of a provider again for every name;</item>
/// <item>what the exposure pass builds beside the tree: the sets of a level's member solve, the flat views of members it navigates into,
/// the copies anchored above a namespace, the canonical requirement sets and a level's dependency index.</item>
/// </list>
/// The first is now shared between the names, and both are reserved on the ledger of the operation that asked. The oracle is that ledger
/// and the observation counters beside it, never time or process memory.
/// </summary>
public sealed class ExposureEvidenceAccountingTests
{
    private static string OpenedProperty(string name) => $"Grace cannot reorder '{name}' because it already resolves to an opened property. "
        + "Grace `~` only reorders the parameters an algorithm infers from its own free names; remove the marker.";

    // ── The evidence of one clause ──────────────────────────────────────────

    // PeakBefore is the most storage the operation had held when the evidence followed its first path.
    private sealed record Detection(IReadOnlyList<Diagnostic> Findings, StaticQueryLimitExceededException? Refusal,
        StaticQueryResourceBudget Ledger, FrontEndTraversalObservations Observations, long StartWork, long StartStorage, long PeakBefore)
    {
        public long Work => Ledger.WorkCharged - StartWork;
        public long PeakStorage => Ledger.PeakStorageUnits - StartStorage;
    }

    /// <summary>
    /// Parameter detection of a program whose clauses load modules, in an operation admitted as the pipeline admits it.
    /// <paramref name="work"/> is what detection may still charge: the rest of the operation's own ledger is used up before it starts.
    /// <paramref name="storage"/> uses up all but that many slots later, when the evidence follows the path of that number.
    /// </summary>
    private static async Task<Detection> Detect(string source, long? work = null, (long Path, long Slots)? storage = null, Action<long, StaticQueryResourceBudget>? atPath = null,
        CancellationToken cancellationToken = default)
    {
        var diagnostics = new DiagnosticBag();
        var loader = new ModuleLoader(diagnostics, static (_, _) => throw new InvalidOperationException("nothing is fetched"), [new Uri(Url).Host]);
        var loaded = await loader.ElaborateAsync(SourceProvenance.ParseSyntaxValidRoot(source));
        var (operation, measurement) = StaticStructureAdmission.Create(loaded, cancellationToken: cancellationToken);
        var ledger = operation.Queries.Resources;
        var (startWork, startStorage, peakBefore) = (ledger.WorkCharged, ledger.StorageUnits, 0L);
        if (work is { } units) ledger.Work(measurement.Limits.MaxEvaluations - startWork - units, default);
        var observations = new FrontEndTraversalObservations
        {
            OnFixedVerdictPathRead = count =>
            {
                if (count == 1) peakBefore = ledger.PeakStorageUnits;
                if (storage is { } left && left.Path == count) ledger.Reserve(measurement.Limits.MaxStorageUnits - ledger.StorageUnits - left.Slots, default);
                atPath?.Invoke(count, ledger);
            },
        };
        operation.Queries.Observations = observations;
        StaticQueryLimitExceededException? refusal = null;
        try { _ = ParameterDetector.DetectPrevalidated(loaded, hostOperations: null, observations, diagnostics, loader.ModuleUnits.BeginOperation(), operation); }
        catch (StaticQueryLimitExceededException error) { refusal = error; }
        return new([.. diagnostics], refusal, ledger, observations, startWork, startStorage, peakBefore);
    }

    // `T` references to one provider, in front of the provider itself or not. A module that supplies `w` can undo each of them.
    private static string References(int targets, int names, bool provider)
        => $"H(0) = 42\nH(n) = {{\nopen {string.Join(", ", Enumerable.Range(0, targets).Select(static i => $"P{i}"))}{(provider ? ", Q" : "")}\nQ = {{\nopen '{Url}'\n"
            + Lines(names, static i => $"public a{i} = 1") + "w\n}\n" + Lines(targets, static i => $"P{i} = Q") + $"G() = {{\nopen '{Url}'\n" + Lines(names, static i => $"~a{i}") + "}\nn\n}\nH(0)\n";

    /// <summary>
    /// NO COST GROWS WITH TARGETS × NAMES. The program opens one provider through many targets and marks many of its names. Each target is
    /// followed once, whatever number of names is asked about, so doubling both dimensions costs exactly what doubling each alone adds:
    /// the mixed difference is zero, for the paths followed, for the work and for the slots kept. Before, each name followed each target
    /// again. The targets are one reference written many times, the provider written many times, or a reference each.
    /// </summary>
    [Theory]
    [InlineData("one reference", 1)]
    [InlineData("one reference, suffix marks", 1)]
    [InlineData("one reference, one name", 1)]
    [InlineData("the provider", 0)]
    [InlineData("a reference each", 1)]
    [InlineData("a reference each, then the provider", 1)]
    public async Task TheEvidence_FollowsEachTargetOnce(string form, int perTarget)
    {
        string Source(int targets, int names) => form switch
        {
            "one reference" => Evidence(targets, names),
            "one reference, suffix marks" => Evidence(targets, names, suffix: true),
            "one reference, one name" => Evidence(targets, names, repeatName: true),
            "the provider" => Evidence(targets, names, direct: true),
            _ => References(targets, names, provider: form.EndsWith("provider", StringComparison.Ordinal)),
        };

        foreach (var (targets, names) in new[] { (1, 1), (8, 1), (1, 8), (8, 8) })
            Assert.Equal(perTarget * targets + 1, (await Detect(Source(targets, names))).Observations.FixedVerdictPathReads);

        foreach (var (targets, names) in new[] { (8, 8), (16, 16) })
        {
            var (one, wide, many, both) = (await Detect(Source(targets, names)), await Detect(Source(2 * targets, names)),
                await Detect(Source(targets, 2 * names)), await Detect(Source(2 * targets, 2 * names)));
            Assert.Equal(0, both.Observations.FixedVerdictPathReads - wide.Observations.FixedVerdictPathReads - many.Observations.FixedVerdictPathReads + one.Observations.FixedVerdictPathReads);
            Assert.Equal(0, both.Work - wide.Work - many.Work + one.Work);
            Assert.Equal(0, both.Ledger.StorageUnits - wide.Ledger.StorageUnits - many.Ledger.StorageUnits + one.Ledger.StorageUnits);
            Assert.InRange(both.Work, one.Work, 2 * Math.Max(wide.Work, many.Work));
            Assert.InRange(both.PeakStorage, one.PeakStorage, 2 * Math.Max(wide.PeakStorage, many.PeakStorage));
        }
    }

    /// <summary>
    /// A NAME WITHOUT A MARKER ASKS ABOUT THE OPENS AROUND IT, and each of them is followed once as well. Whether one may be a module's
    /// decides for an undeclared name and for an ambiguous one whether its error is fixed, and the answer does not depend on the name.
    /// Every name is reported before selection.
    /// </summary>
    [Theory]
    [InlineData("undeclared", DiagnosticCode.UndeclaredIdentifier)]
    [InlineData("ambiguous", DiagnosticCode.AmbiguousOpen)]
    public async Task TheOpensAroundAName_AreFollowedOnceForEveryName(string form, DiagnosticCode code)
    {
        var providers = form == "ambiguous" ? 2 : 0;
        foreach (var (targets, names) in new[] { (1, 1), (8, 1), (1, 8), (8, 8) })
        {
            var opened = Enumerable.Range(0, targets).Select(static i => $"Q{i}").Concat(Enumerable.Range(0, providers).Select(static i => $"R{i}"));
            var found = await Detect($"H(0) = 42\nH(n) = {{\nopen {string.Join(", ", opened)}\nTmp = load('{Url}')\n" + Lines(targets, static i => $"Q{i} = {{ public q{i} = 1\n0 }}")
                + string.Concat(Enumerable.Range(0, providers).Select(p => $"R{p} = {{\n" + Lines(names, static i => $"public a{i} = 1") + "0\n}\n"))
                + "G() = {\n" + Lines(names, static i => $"a{i}") + "}\nn\n}\nH(0)\n");
            Assert.Equal(Enumerable.Repeat(code, names), found.Findings.Select(static d => d.Code));
            Assert.Equal(targets + providers, found.Observations.FixedVerdictPathReads);
        }
    }

    /// <summary>
    /// WHAT THE PROGRAMS ABOVE MEAN. A module that supplies <c>w</c> changes what the reference <c>P</c> leads to, so each marker waits
    /// for the clause. Opened directly, the provider supplies every name whatever the module holds, so each marker is refused before
    /// selection, in the order of the rows and for the opened property. The answer is the same for both marks, for one target and for
    /// many, and whichever clause is called. Nothing is fetched before the clause is selected, and then its one module is. The eager twin
    /// of the clause gives the same errors.
    /// </summary>
    [Theory]
    [InlineData(1, 1)]
    [InlineData(8, 1)]
    [InlineData(1, 8)]
    [InlineData(8, 8)]
    public async Task TheGenerators_ReachBothAnswers(int targets, int names)
    {
        foreach (var suffix in new[] { false, true })
        foreach (var direct in new[] { false, true })
        foreach (var repeatName in new[] { false, true })
        foreach (var selected in new[] { false, true })
        foreach (var module in new[] { "public w = 1", "public unrelated = 1" })
        {
            var source = Evidence(targets, names, suffix, selected, direct, repeatName);
            var served = new ModuleRouteAgreement.Modules((Url, module));
            var options = new RunOptions { DownloadCode = served.Download };
            var parsed = await Parser.ParseAsync(source, options);
            Assert.Empty(served.Fetches);
            // The first marked row stands after the clause's head, `open`, the provider and, unless it is opened itself, the reference.
            var line = 3 + 2 + names + 2 + (direct ? 0 : 1) + 3;
            (DiagnosticCode, SourceSpan?, string)[] marks = [.. Enumerable.Range(0, names).Select(i =>
            {
                var name = repeatName ? "a0" : $"a{i}";
                return (DiagnosticCode.InvalidGraceMarker, (SourceSpan?)new SourceSpan(line + i, 1, line + i, 2 + name.Length), OpenedProperty(name));
            })];
            Assert.Equal(marks, Parser.Parse(source.Replace($"'{Url}'", "{ " + module + " }", StringComparison.Ordinal))
                .Diagnostics.Take(names).Select(static d => (d.Code, d.Span, d.Message)));
            var run = await KatLangEngine.RunAsync(source, options);
            if (direct)
            {
                Assert.Equal(marks, parsed.Diagnostics.Select(static d => (d.Code, d.Span, d.Message)));
                var errors = Assert.IsType<RunResult.ParseFailure>(run).Errors;
                Assert.All(errors, static e => Assert.Equal(KatLangErrorCode.InvalidGraceMarker, e.Code));
                Assert.Equal(marks.Select(static m => (m.Item2, m.Item3)), errors.Select(static e => (e.Span, e.Message)));
                Assert.Empty(served.Fetches);
                continue;
            }

            Assert.Empty(parsed.Diagnostics);
            if (!selected)
            {
                Assert.Equal("42", Assert.IsType<RunResult.Success>(run).ToDisplayString());
                Assert.Empty(served.Fetches);
                continue;
            }

            Assert.Equal(new Dictionary<string, int> { [Url] = 1 }, served.Fetches);
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.InvalidGraceMarker, error.Code);
            Assert.Equal((marks[0].Item2, "while evaluating call to H: " + string.Join("\n", marks.Select(static m => m.Item3))), (error.Span, error.Message.ReplaceLineEndings("\n")));
        }
    }

    // `Ref.Sub` and `V` both lead to `P.Sub`. A module that supplies `X` undoes the reference `Ref`, and nothing undoes `V`.
    private static string TwoPaths(string targets) => $"H(0) = 42\nH(n) = {{\nopen '{Url}', Back\nBack = {{ public N = G.R }}\nG = {{ public R = C\nC = {{ public X = Ref\nN }}\n0 }}\nF = {{ open G.R\nX }}\n"
        + $"P = {{ public Sub = {{ public a = 1\npublic b = 2 }}\nF }}\nRef = P\nV = P.Sub\nK = {{ open {targets}\n~a + ~b }}\nK\n}}\nH(0)";

    /// <summary>
    /// A SHARED PATH IS NEVER MERGED WITH ANOTHER. Two targets lead to one provider, and a module can undo only one of them. The provider
    /// still supplies both names through the other, whichever is written first, so both markers are refused before selection. With the
    /// undoable path alone both markers wait.
    /// </summary>
    [Theory]
    [InlineData("Ref.Sub, V", 2)]
    [InlineData("V, Ref.Sub", 2)]
    [InlineData("V", 2)]
    [InlineData("Ref.Sub, Ref.Sub", 0)]
    public async Task TwoPathsToOneProvider_AreProvedApart(string targets, int refused)
    {
        var found = await Detect(TwoPaths(targets));
        Assert.Equal(refused, found.Findings.Count);
        Assert.All(found.Findings, static d => Assert.Equal(DiagnosticCode.InvalidGraceMarker, d.Code));
        Assert.Equal(new[] { "'a'", "'b'" }.Take(refused), found.Findings.Select(static d => d.Message.Split(' ')[3]));
    }

    /// <summary>
    /// THE EVIDENCE SHARES THE OPERATION'S LEDGER, AND A STOP PROVES NOTHING. Every work allowance short of the need is tried near the
    /// end of detection, and many before it. Detection stops with the resource failure, and its findings are the first ones of the
    /// complete walk: none is missing before the stop, none is new and none has another reason. Some of the stops fall on the evidence
    /// itself. The exact need completes the walk, and a new operation starts with a new allowance.
    /// </summary>
    [Fact]
    public async Task AnAllowanceShortOfTheEvidence_StopsWithItsFirstFindings()
    {
        // Fixed reasons through a written provider, and then through references beside it, which the module can undo.
        var source = Evidence(2, 2, direct: true).Replace("H(0)\n", "", StringComparison.Ordinal)
            + References(3, 3, provider: true).Replace("H(", "K(", StringComparison.Ordinal);
        var full = await Detect(source);
        Assert.Null(full.Refusal);
        Assert.Equal(5, full.Findings.Count);
        var (inEvidence, kept) = (0, new HashSet<int>());
        for (var allowance = 0L; allowance <= full.Work; allowance += allowance < full.Work - 400 ? 23 : 1)
        {
            var stopped = await Detect(source, work: allowance);
            Assert.Equal(full.Findings.Take(stopped.Findings.Count), stopped.Findings);
            if (allowance == full.Work)
            {
                Assert.Null(stopped.Refusal);
                Assert.Equal(full.Findings, stopped.Findings);
                break;
            }

            Assert.NotNull(stopped.Refusal);
            Assert.True(stopped.Ledger.IsFailed);
            Assert.Equal(StaticQueryBoundKind.Work, stopped.Refusal.Bound);
            kept.Add(stopped.Findings.Count);
            if (stopped.Refusal.StackTrace!.Contains("KatLang.FixedVerdicts.", StringComparison.Ordinal)) inEvidence++;
        }

        Assert.True(inEvidence > 0, "no allowance stopped the evidence itself");
        Assert.Contains(0, kept);
        Assert.Contains(kept, static count => count is > 0 and < 5);
        Assert.Null((await Detect(source)).Refusal);
    }

    /// <summary>
    /// ITS STORAGE HAS THE SAME BOUNDARY. Before it asks about a marked name, detection has held more for the clause's targets than it
    /// holds at any time afterwards, so a lowered storage limit alone stops there and no finding of the clause exists yet. That is the
    /// gate. The evidence's own slots are reached here by using up the rest of the ledger while it follows a path: its next answer,
    /// path, index entry or stack place no longer fits. The names found before the stop stay, and no other.
    /// </summary>
    [Fact]
    public async Task TheEvidence_StopsWhereItsNextSlotDoesNotFit()
    {
        var source = References(3, 3, provider: true);
        var full = await Detect(source);
        Assert.Equal((null, 3, 4L), (full.Refusal, full.Findings.Count, full.Observations.FixedVerdictPathReads));
        Assert.Equal(full.Ledger.PeakStorageUnits, full.PeakBefore);
        var sites = new HashSet<string>();
        for (var path = 1; path <= 4; path++)
        {
            var (slots, stopped) = (0L, await Detect(source, storage: (path, 0)));
            for (; stopped.Refusal is { } refusal; stopped = await Detect(source, storage: (path, ++slots)))
            {
                Assert.Contains("metadata storage bound", refusal.Message, StringComparison.Ordinal);
                Assert.Equal(full.Findings.Take(stopped.Findings.Count), stopped.Findings);
                Assert.True(stopped.Ledger.IsFailed);
                if (refusal.StackTrace!.Split('\n').FirstOrDefault(static line => line.Contains("KatLang.FixedVerdicts.", StringComparison.Ordinal)) is { } site) sites.Add(site.Trim());
            }

            Assert.True(slots > 0, $"path {path} needs no further slot");
            Assert.Equal(full.Findings, stopped.Findings);
        }

        Assert.NotEmpty(sites);
    }

    // The marked names of one provider, opened through a chain of references, or through one reference at each of the levels around them.
    private static string Chained(int links, int names)
        => $"H(0) = 42\nH(n) = {{\nopen P0\nQ = {{\nopen '{Url}'\n" + Lines(names, static i => $"public a{i} = 1") + "w\n}\n"
            + Lines(links, i => $"P{i} = {(i == links - 1 ? "Q" : $"P{i + 1}")}") + $"G() = {{\nopen '{Url}'\n" + Lines(names, static i => $"~a{i}") + "}\nn\n}\nH(0)\n";

    private static string AtEachLevel(int levels, int names)
        => "H(0) = 42\nH(n) = {\n" + string.Concat(Enumerable.Range(0, levels).Select(level =>
                $"open P{level}\nQ{level} = {{\nopen '{Url}'\n" + Lines(names, static i => $"public a{i} = 1") + $"w\n}}\nP{level} = Q{level}\nB{level} = {{\n"))
            + $"G() = {{\nopen '{Url}'\n" + Lines(names, static i => $"~a{i}") + "}\n0\n" + string.Concat(Enumerable.Repeat("}\n0\n", levels)) + "}\nH(0)\n";

    /// <summary>
    /// EVERY STORE OF THE EVIDENCE HAS ITS SLOTS, one for each entry: the targets of a level grouped by their provider, each path that can
    /// still be proved with the references it depends on, the answer for each name and for each body whose reference was asked about, each
    /// provider, and the places of the two stacks at their largest. The sum is exact, so a store that nobody reserves is missed by its own
    /// number, and no term multiplies the names.
    /// </summary>
    [Theory]
    [InlineData("one reference")]
    [InlineData("a reference each")]
    [InlineData("the provider")]
    [InlineData("a chain of references")]
    [InlineData("a reference at each level")]
    public async Task TheEvidence_ReservesEveryStore(string form)
    {
        foreach (var (size, names) in new[] { (1, 1), (2, 1), (8, 1), (2, 8), (8, 8) })
        {
            // A single spelling already identifies the written path. Only repeated providers need the grouping index.
            var index = size == 1 ? 0 : size;
            var (source, grouped, paths, bodies, providers, toProve, alternatives) = form switch
            {
                "one reference" => (Evidence(size, names), index, 2 * size, 2, 1, 3, 1),
                "a reference each" => (References(size, names, provider: false), index, 2 * size, size + 1, 1, 3, 1),
                "the provider" => (Evidence(size, names, direct: true), index, 0, 0, 1, 1, 0),
                "a chain of references" => (Chained(size, names), 0, 2, size + 1, 1, size + 2, 1),
                _ => (AtEachLevel(size, names), 0, 2 * size, 2 * size, size, 3, size),
            };
            var found = await Detect(source);
            Assert.Null(found.Refusal);
            Assert.Equal(form == "the provider" ? names : 0, found.Findings.Count);
            Assert.Equal(grouped + paths + names + bodies + providers + toProve + alternatives, found.Observations.FixedVerdictEvidenceSlots);
        }
    }

    /// <summary>
    /// A LIST THAT NEVER WRITES A NAME NEEDS NO EVIDENCE. A module can change each of the lists around the closed body, but no row of them
    /// writes the name asked about, so none of them can gain it and no answer is kept. The names are undeclared, supplied by a written
    /// <c>open</c>, or a receiver such an <c>open</c> supplies, whose lists are asked about in one go, each from a place of its own.
    /// </summary>
    [Theory]
    [InlineData("undeclared", DiagnosticCode.UndeclaredIdentifier, 0)]
    [InlineData("opened", DiagnosticCode.InvalidGraceMarker, 0)]
    [InlineData("receiver", DiagnosticCode.UndeclaredIdentifier, 1)]
    public async Task AListThatNeverWritesTheName_NeedsNoEvidence(string form, DiagnosticCode code, int perList)
    {
        string Source(int lists, int names) => $"H(0) = 42\nH(n) = {{\nTmp = load('{Url}')\nLib = {{\npublic Q = {{\n" + Lines(names, static i => $"public a{i} = 1") + "0\n}\n"
            + Lines(names, static i => $"public a{i} = 1") + "0\n}\n" + string.Concat(Enumerable.Range(0, lists).Select(static i => $"B{i} = {{\nTmp.v\n")) + "G() = {\n"
            + form switch
            {
                "undeclared" => Lines(names, static i => $"a{i}"),
                "opened" => "open Lib\n" + Lines(names, static i => $"~a{i}"),
                _ => "open Lib\n" + Lines(names, static i => $"Q.b{i}"),
            } + "}\n" + string.Concat(Enumerable.Repeat("0\n}\n", lists)) + "n\n}\nH(0)\n";

        foreach (var names in new[] { 1, 4 })
        {
            var (one, more) = (await Detect(Source(1, names)), await Detect(Source(5, names)));
            Assert.Equal(Enumerable.Repeat(code, names), one.Findings.Select(static d => d.Code));
            Assert.Equal(Enumerable.Repeat(code, names), more.Findings.Select(static d => d.Code));
            Assert.Equal(4 * perList, more.Observations.FixedVerdictEvidenceSlots - one.Observations.FixedVerdictEvidenceSlots);
        }
    }

    /// <summary>
    /// ITS SLOTS ARE HELD WHILE THE CLAUSE IS WALKED, AND THEN GIVEN BACK. The targets are one reference written many times, so after the
    /// first two the operation has every fact it is asked for and what grows from path to path is the evidence alone: two slots, for the
    /// path and for the one reference it depends on, and one unit of work. After the walk nothing of it is left. More targets then leave as much as they
    /// leave in the same program without markers, which asks for no evidence.
    /// </summary>
    [Fact]
    public async Task TheEvidence_HoldsTwoSlotsForEachPath_AndGivesThemBack()
    {
        var held = new List<(long Slots, long Work)>();
        var marked = await Detect(Evidence(8, 8), atPath: (_, ledger) => held.Add((ledger.StorageUnits, ledger.WorkCharged)));
        Assert.Equal((null, 9), (marked.Refusal, held.Count));
        // The first eight follow the targets, the last one the row of the reference.
        Assert.Equal(Enumerable.Repeat((2L, 1L), 6), held.Take(8).Skip(2).Zip(held.Skip(1), static (next, last) => (next.Slots - last.Slots, next.Work - last.Work)));

        static async Task<long> Left(int targets, bool marks)
        {
            var source = Evidence(targets, 8);
            var detected = await Detect(marks ? source : source.Replace("~", "", StringComparison.Ordinal));
            Assert.Equal(marks, detected.Observations.FixedVerdictPathReads > 0);
            return detected.Ledger.StorageUnits - detected.StartStorage;
        }

        Assert.Equal(await Left(16, marks: false) - await Left(8, marks: false), await Left(16, marks: true) - await Left(8, marks: true));
    }

    /// <summary>
    /// THE PUBLIC LIST AT THE SAME BOUNDARY. A host that lowers <see cref="SourceProcessingLimits.MaxStaticStructureBytes"/> gets the whole
    /// list, or its first errors and the one unpositioned resource refusal. Less room never gives a clean program, an error the larger
    /// run does not have, or a fetch. A diagnostic limit of one keeps the first of them and the program stays refused.
    /// </summary>
    [Fact]
    public async Task ALoweredEnvelope_KeepsTheFirstErrorsAndTheRefusal()
    {
        var source = Evidence(1, 6, direct: true).Replace("H(0)\n", "", StringComparison.Ordinal) + References(12, 6, provider: true).Replace("H(", "K(", StringComparison.Ordinal);
        var fetched = 0;
        async Task<IReadOnlyList<Diagnostic>> Errors(long? bytes, int? limit = null)
        {
            var options = new RunOptions
            {
                DownloadCode = (_, _) => { fetched++; return ValueTask.FromResult("public w = 1"); },
                SourceProcessingLimits = new() { MaxStaticStructureBytes = bytes, MaxDiagnosticCount = limit },
            };
            var parsed = await Parser.ParseAsync(source, options);
            Assert.Equal(parsed.Diagnostics.Select(static d => d.Message), Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, options)).Errors.Select(static e => e.Message));
            return parsed.Diagnostics;
        }

        var full = await Errors(null);
        Assert.Equal(12, full.Count);
        Assert.All(full, static d => Assert.Equal(DiagnosticCode.InvalidGraceMarker, d.Code));
        var (complete, partial, alone) = (0, 0, 0);
        for (var bytes = 64L * 1024; complete == 0 && bytes <= 2 * 1024 * 1024; bytes += 16 * 1024)
        {
            var errors = await Errors(bytes);
            if (errors.Count == full.Count && errors[^1].Code == DiagnosticCode.InvalidGraceMarker)
            {
                Assert.Equal(full, errors);
                complete++;
                continue;
            }

            Assert.Equal(full.Take(errors.Count - 1), errors.SkipLast(1));
            Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, DiagnosticSeverity.Error, (SourceSpan?)null), (errors[^1].Code, errors[^1].Severity, errors[^1].Span));
            if (errors.Count == 1) alone++;
            else
            {
                partial++;
                var limited = await Errors(bytes, limit: 1);
                Assert.Equal([errors[0].Message], limited.Take(1).Select(static d => d.Message));
                Assert.Equal(DiagnosticCode.DiagnosticCountExceeded, Assert.Single(limited.Skip(1)).Code);
            }
        }

        Assert.True(complete > 0 && partial > 0 && alone > 0, $"{complete} complete, {alone} refusals alone, {partial} after other errors");
        Assert.Equal(0, fetched);
    }

    // Resolution decides the miss in Check after detection has reported the markers. Its anchor puts the error first
    // only if resolution runs. With a missing eager module the pass reports all go to a stage that is never committed.
    // In either case the terminal diagnostic belongs to the operation, after everything it has actually reported.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task AStopDuringDetection_LeavesAnchorsEmptyAndStagesWithheld(bool missing)
    {
        const string prefix = "Mk(t) = t + 1\nF(z) = z\nB = Mk(F + 0).Algorithm\nCheck() = B.bar\n";
        var source = prefix + (missing ? "U = load('http://katlang.org/refused.kat')\n" : "")
            + Evidence(1, 2, direct: true).Replace("H(0)\n", "", StringComparison.Ordinal)
            + References(12, 2, provider: true).Replace("H(", "K(", StringComparison.Ordinal);
        _ = SourceProvenance.ParseSyntaxValidRoot(source);
        var requests = 0;
        var stages = new List<string>();
        RunOptions Options(long? bytes, int? cap = null) => new()
        {
            DownloadCode = (_, _) => { requests++; return ValueTask.FromResult("public w = 1"); },
            SourceProcessingLimits = new() { MaxStaticStructureBytes = bytes, MaxDiagnosticCount = cap },
            TraversalObservations = new() { StageObserver = (stage, begin) => { if (begin && FrontEndPassStage.IsPass(stage)) stages.Add(stage); } },
        };

        var full = (await Parser.ParseAsync(source, Options(null))).Diagnostics;
        Assert.Contains(FrontEndPassStage.Resolve, stages);
        if (missing)
            Assert.Equal(DiagnosticCode.InvalidLoadUrl, Assert.Single(full).Code);
        else
        {
            Assert.Equal((DiagnosticCode.UndeclaredIdentifier, (SourceSpan?)new SourceSpan(4, 13, 4, 16)), (full[0].Code, full[0].Span));
            Assert.Equal(4, full.Count - 1);
            Assert.All(full.Skip(1), static d => Assert.Equal(DiagnosticCode.InvalidGraceMarker, d.Code));
        }

        for (var bytes = 64L * 1024; bytes <= 2 * 1024 * 1024; bytes += 16 * 1024)
        {
            stages.Clear();
            var stopped = await Parser.ParseAsync(source, Options(bytes));
            var errors = stopped.Diagnostics;
            if (stages.LastOrDefault() != FrontEndPassStage.Detect || errors.Count < 2) continue;
            Assert.Equal(missing ? full : full.Skip(1).Take(errors.Count - 1), errors.SkipLast(1));
            Assert.Equal((DiagnosticCode.StaticStructureLimitExceeded, DiagnosticSeverity.Error, (SourceSpan?)null),
                (errors[^1].Code, errors[^1].Severity, errors[^1].Span));
            Assert.Null(stopped.Root.CompletedStructure);
            var run = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, Options(bytes)));
            Assert.Equal(errors.Select(static d => (d.Message, d.Span)), run.Errors.Select(static e => (e.Message, e.Span)));
            var limited = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, Options(bytes, cap: 1)));
            Assert.Equal(errors[0].Message, limited.Errors[0].Message);
            Assert.Equal(KatLangErrorCode.DiagnosticCountExceeded, Assert.Single(limited.Errors.Skip(1)).Code);
            Assert.Equal(0, requests);
            return;
        }

        Assert.Fail("No envelope stopped detection after the first public error.");
    }

    /// <summary>A token cancelled inside the evidence of a name ends detection with that token at the walk's next step: no path is followed after it.</summary>
    [Fact]
    public async Task ACancelledWalk_KeepsItsTokenAndFollowsNoOtherPath()
    {
        using var source = new CancellationTokenSource();
        var followed = 0L;
        var cancelled = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => Detect(References(8, 4, provider: true), atPath: (count, _) =>
        {
            followed = count;
            if (count == 3) source.Cancel();
        }, cancellationToken: source.Token));
        Assert.Equal(source.Token, cancelled.CancellationToken);
        Assert.Equal(3, followed);
        Assert.True((await Detect(References(8, 4, provider: true))).Observations.FixedVerdictPathReads > 3);
    }

    /// <summary>
    /// A WIDE LEVEL IS PAID FOR WHERE IT IS SCANNED. An ambiguous name is not answered by the level's index, so each of its lookups asks
    /// every provider. Above eight providers each of those visits is a unit of work: the mixed difference of the charge counts them.
    /// A level of at most eight providers is scanned without a charge, as before. The names and providers reported are the same.
    /// </summary>
    [Theory]
    [InlineData(1, 2, false)]
    [InlineData(10, 20, true)]
    public async Task AnAmbiguousNameAtAWideLevel_PaysForEachProvider(int narrow, int wide, bool charged)
    {
        static string Source(int others, int names) => $"H(0) = 42\nH(n) = {{\nopen {string.Join(", ", Enumerable.Range(0, others).Select(static i => $"Q{i}"))}, R, S\n"
            + Lines(others, static i => $"Q{i} = {{ public q{i} = 1\n0 }}") + "R = {\n" + Lines(names, static i => $"public a{i} = 1") + "0\n}\nS = {\n" + Lines(names, static i => $"public a{i} = 2")
            + "0\n}\nG() = {\n" + Lines(names, static i => $"a{i}") + "}\nn\n}\nH(0)\n";

        async Task<long> Work(int others, int names)
        {
            var found = await Detect(Source(others, names));
            Assert.Equal(Enumerable.Range(0, names).Select(static i => $"'a{i}' is ambiguous: 2 different opened algorithms provide it at the same open level (R, S)"),
                found.Findings.Select(static d => d.Message.Split(", ", 3) is [var first, var second, ..] ? first + ", " + second : ""));
            return found.Work;
        }

        var mixed = await Work(wide, 16) - await Work(narrow, 16) - await Work(wide, 8) + await Work(narrow, 8);
        if (charged) Assert.InRange(mixed, 1 * (wide - narrow) * 8, 16 * (wide - narrow) * 8);
        else Assert.Equal(0, mixed);
    }

    /// <summary>
    /// EXPOSURE RESOLVES THE SAME TARGETS AGAIN, once for each ambiguous name that a declaration reads, so it pays for them at the same
    /// width: one unit for each name and target above eight, exactly, and nothing at a level of at most eight.
    /// </summary>
    [Theory]
    [InlineData(1, 2, false)]
    [InlineData(10, 20, true)]
    public void AnAmbiguousNameSettledAtAWideLevel_PaysForEachTarget(int narrow, int wide, bool charged)
    {
        static long Work(int others, int names)
        {
            var source = $"F(x) = {{\nopen {string.Join(", ", Enumerable.Range(0, others).Select(static i => $"Q{i}"))}, R, S\n" + Lines(others, static i => $"Q{i} = {{ public q{i} = x\n0 }}")
                + "R = {\n" + Lines(names, static i => $"public a{i} = x") + "0\n}\nS = {\n" + Lines(names, static i => $"public a{i} = x") + "0\n}\nG() = {\n" + Lines(names, static i => $"a{i}") + "}\nx\n}\n0\n";
            var syntax = SourceProvenance.ParseSyntaxValidRoot(source);
            var operation = StaticStructureAdmission.Create(syntax).Operation;
            var detected = ParameterDetector.DetectPrevalidated(syntax, structuralOperation: operation);
            Assert.Equal(names, detected.Diagnostics.Count);
            Assert.All(detected.Diagnostics, static d => Assert.Equal(DiagnosticCode.AmbiguousOpen, d.Code));
            var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected);
            var before = operation.Queries.Resources.WorkCharged;
            _ = PropertyExposureResolver.Resolve(resolved);
            return operation.Queries.Resources.WorkCharged - before;
        }

        var mixed = Work(wide, 16) - Work(narrow, 16) - Work(wide, 8) + Work(narrow, 8);
        Assert.Equal(charged ? (wide - narrow) * 8 : 0, mixed);
    }

    // ── What exposure builds beside the tree ────────────────────────────────

    private sealed record Exposure(Algorithm? Root, StaticQueryLimitExceededException? Refusal, StaticQueryResourceBudget Ledger, FrontEndTraversalObservations Observations,
        long Before, long WorkBefore)
    {
        public long Peak => Ledger.PeakStorageUnits - Before;
        public long Work => Ledger.WorkCharged - WorkBefore;
    }

    private static Exposure Expose(string source, long? storage = null)
    {
        var (resolved, ledger, _) = ExposureSettlementFrameChargeTests.Resolved(source, limits => limits with { MaxStorageUnits = storage ?? limits.MaxStorageUnits });
        // An earlier pass can have held more than this one will. That much is taken first, so what rises above it is this pass's own.
        ledger.Reserve(ledger.PeakStorageUnits - ledger.StorageUnits, default);
        var observations = new FrontEndTraversalObservations();
        var (before, work) = (ledger.StorageUnits, ledger.WorkCharged);
        try { return new(PropertyExposureResolver.Resolve(resolved, observations), null, ledger, observations, before, work); }
        catch (StaticQueryLimitExceededException error) { return new(null, error, ledger, observations, before, work); }
    }

    public static TheoryData<string, int, double, int> Stores => new()
    {
        // The store, a size, and the least it holds there beside what every run reserves: a factor and a power of the size.
        { nameof(TwoWayRing), 32, 0.6, 3 },
        { nameof(SelfReadingLine), 64, 1, 2 },
        { nameof(LibraryViews), 64, 1.5, 2 },
        { nameof(Namespaces), 64, 1, 2 },
        { nameof(PairsOfIntervals), 16, 1.5, 3 },
        { nameof(LiveReads), 192, 0.5, 2 },
    };

    private static Func<int, string> Family(string name) => name switch
    {
        nameof(TwoWayRing) => TwoWayRing,
        nameof(OneWayRing) => OneWayRing,
        nameof(SelfReadingLine) => SelfReadingLine,
        nameof(Line) => Line,
        nameof(LibraryViews) => LibraryViews,
        nameof(Namespaces) => Namespaces,
        nameof(PairsOfIntervals) => PairsOfIntervals,
        nameof(LiveReads) => LiveReads,
        _ => throw new ArgumentOutOfRangeException(nameof(name)),
    };

    /// <summary>
    /// EVERY STORE THAT OUTGROWS THE PROGRAM IS RESERVED WHILE IT GROWS. Each program makes one store of the exposure pass hold the product,
    /// or the cube, of what it writes. The operation's ledger holds at least that much at its peak and gives it back when the pass ends:
    /// what stays is a few slots per declaration for the published tree. The exact peak is enough and gives the same classification for
    /// the same work. One slot less stops the pass, which publishes nothing, and a new operation is not affected.
    /// </summary>
    [Theory]
    [MemberData(nameof(Stores))]
    public void AStoreThatOutgrowsTheProgram_IsReservedAndReleased(string family, int size, double factor, int power)
    {
        var source = Family(family)(size);
        var full = Expose(source);
        Assert.NotNull(full.Root);
        var metadata = ExposureSettlementFrameChargeTests.Metadata(full.Root);
        Assert.True(full.Peak >= factor * Math.Pow(size, power), $"{family}({size}) reserved {full.Peak} slots at its peak");

        if (family == nameof(LiveReads))
            Assert.True(full.Peak >= full.Observations.RequiredAncestorDependencyPeakEntries, "the dependency index holds more entries than were reserved");

        // What stays: the unit's facts and its requirement lists.
        var declarations = source.Count(static c => c == '=');
        Assert.InRange(full.Ledger.StorageUnits - full.Before, 1, 30 * declarations + 200);

        var exact = Expose(source, full.Ledger.PeakStorageUnits);
        Assert.NotNull(exact.Root);
        Assert.Equal(metadata, ExposureSettlementFrameChargeTests.Metadata(exact.Root));
        Assert.Equal((full.Work, full.Peak), (exact.Work, exact.Peak));

        var stopped = Expose(source, full.Ledger.PeakStorageUnits - 1);
        Assert.NotNull(stopped.Refusal);
        Assert.Contains("metadata storage bound", stopped.Refusal.Message, StringComparison.Ordinal);
        Assert.True(stopped.Ledger.IsFailed);
        Assert.Null(stopped.Root);

        Assert.Equal(metadata, ExposureSettlementFrameChargeTests.Metadata(Expose(source).Root!));
    }

    /// <summary>
    /// A FINISHED LEVEL KEEPS WHAT ITS SEEDS REACH, AND NOTHING ELSE OF ITS SOLVE. The seeds answer other levels, so they stay reserved as
    /// long as the pass. Each body here is one level, and every further one raises the peak by the same amount. The members of a line
    /// require everything before them, so their seeds alone hold half the square. The members of a ring all end with one set of every
    /// input, although the solve wrote two thirds of the cube to find it.
    /// </summary>
    [Theory]
    [InlineData(nameof(SelfReadingLine), 128, 128 * 128 / 2, 128 * 128)]
    [InlineData(nameof(TwoWayRing), 32, 32, 64)]
    public void TheSeedsOfAFinishedLevel_StayReserved(string family, int size, int least, int most)
    {
        long Peak(int bodies) => Expose(string.Concat(Enumerable.Range(0, bodies).Select(i => Family(family)(size).Replace("F(", $"F{i}(", StringComparison.Ordinal)))).Peak;
        var (two, three, four) = (Peak(2), Peak(3), Peak(4));
        Assert.InRange(three - two, least, most);
        Assert.Equal(three - two, four - three);
    }

    /// <summary>
    /// A REPLACED SEED THAT A BUDGET FOLDS IS RESERVED TOO. The change test can leave the fold of a replaced seed to the first fold budget
    /// that reads it. No member holds that seed any more, so only the solve's own storage shows what the fold wrote.
    /// </summary>
    [Fact]
    public void AReplacedSeedThatABudgetFolds_IsReserved()
    {
        static PropertyDependencyGraphBuilder.SummarySeed Part(string name) => new(Enumerable.Range(0, 20).Select(i => $"{name}{i}"));
        var ledger = new StaticQueryResourceBudget(new(1_000, 4));
        using (var storage = new PropertyDependencyGraphBuilder.SeedStorage(new() { Ledger = ledger }))
        {
            var replaced = new PropertyDependencyGraphBuilder.SummarySeed(["own"]);
            replaced.AbsorbReference(Part("a"));
            replaced.AbsorbReference(Part("b"));
            storage.Hold(replaced);
            Assert.Equal(1, ledger.StorageUnits);

            var budget = new PropertyDependencyGraphBuilder.HeldMemberSeeds(observations: null, default) { Storage = storage };
            budget.FoldOnRead(replaced);
            Assert.True(budget.MayHold(replaced));
            Assert.Null(replaced.AbsorbedPartsWithoutFolding);
            Assert.Equal(1 + 2 * 20, ledger.StorageUnits);
        }

        Assert.Equal(0, ledger.StorageUnits);
    }

    /// <summary>
    /// THE PUBLISHED LISTS STAY RESERVED. The tree keeps one list for each different requirement, so their slots are not given back when
    /// the pass ends. In both programs 64 readers read two members each. In one they all read the same two, in the other each reads a
    /// pair of its own. What the second leaves reserved beyond the first is what its further lists hold: a slot for every eight names and
    /// every four captures. A list close to a longer one is derived from it. The tree of 32 entries it starts from and the path of the
    /// one entry it adds are reserved too, for the names and for the captures.
    /// </summary>
    [Fact]
    public void ThePublishedLists_StayReservedWithTheTree()
    {
        static (long Left, long Slots, Exposure Run) Of(string source)
        {
            var full = Expose(source);
            var lists = new Dictionary<string, long>(StringComparer.Ordinal);
            void Visit(Algorithm body)
            {
                foreach (var property in body.Properties)
                {
                    lists[string.Join(' ', property.RequiredAncestorParameters)] = (property.RequiredAncestorParameters.Count + 7) / 8;
                    lists[string.Join(' ', (property.CaptureRequirements ?? []).Select(static c => $"{c.Name}@{c.OwnerDepth}"))] = ((property.CaptureRequirements?.Count ?? 0) + 3) / 4;
                    Visit(property.Value);
                }
            }

            Visit(full.Root!);
            return (full.Ledger.StorageUnits - full.Before, lists.Values.Sum(), full);
        }

        var pairs = PairsOfIntervals(8);
        var shared = Of(System.Text.RegularExpressions.Regex.Replace(pairs, @"(?m)^(C\d+) = .*$", "$1 = [A0, A7]"));
        var own = Of(pairs);
        Assert.Equal((18L, 72L, 0L), (shared.Run.Observations.RequiredAncestorListsMaterialized, own.Run.Observations.RequiredAncestorListsMaterialized, own.Run.Observations.RequiredAncestorPersistentBases));
        Assert.Equal(own.Slots - shared.Slots, own.Left - shared.Left);

        static string OneMore(string second) => $"F({Inputs(32)}, y) = {{\nW = [{Inputs(32)}]\nC = [W, {second}]\n0\n}}\n";
        var (same, derived) = (Of(OneMore("W")), Of(OneMore("y")));
        Assert.Equal((0L, 64L), (same.Run.Observations.RequiredAncestorPersistentBaseEntries, derived.Run.Observations.RequiredAncestorPersistentBaseEntries));
        Assert.Equal(2 * 32 + 2 * 7, derived.Left - same.Left);
    }

    /// <summary>
    /// THE CONTROLS FOLLOW THE PROGRAM. Rings read one way round, plain lines, rows, chains, argument lists, repeated targets, sibling
    /// declarations, the holders of a deconstruction and owners that spell one parameter alike reserve a few slots for each thing
    /// they write. The step from twice to four times a size costs at most about twice the step before it.
    /// </summary>
    [Theory]
    [InlineData("one-way ring", 16)]
    [InlineData("plain line", 16)]
    [InlineData("rows of one member", 64)]
    [InlineData("rows of as many members", 32)]
    [InlineData("member chain with a parameter", 32)]
    [InlineData("wide argument list", 64)]
    [InlineData("one target repeated", 32)]
    [InlineData("holders of a deconstruction", 32)]
    [InlineData("owners with one spelling", 32)]
    [InlineData("names of an outer open, more names", 32)]
    [InlineData("names of an outer open, more bodies", 8)]
    public void AControl_ReservesWhatItWrites(string form, int size)
    {
        string Source(int n) => form switch
        {
            "one-way ring" => OneWayRing(n),
            "plain line" => Line(n),
            "rows of one member" => "F(x) = {\nG = x\n" + Lines(n, static _ => "G") + "}\nF(1)\n",
            "rows of as many members" => "F(x) = {\n" + Lines(n, static i => $"G{i} = x") + Lines(n, static i => $"G{i}") + "}\nF(1)\n",
            "member chain with a parameter" => "P0 = { public A(x) = x + 1 }\n" + Lines(n, static i => $"P{i + 1} = {{ public A(x) = P{i}.A(1) + 1 }}") + $"P{n}.A(1)\n",
            "wide argument list" => $"F(x) = {{\nG({string.Join(", ", Enumerable.Range(0, n).Select(static i => $"a{i}"))}) = a0\nG({string.Join(", ", Enumerable.Repeat("x", n))})\n}}\nF(1)\n",
            "one target repeated" => "F(x) = {\nM = {\n" + Lines(8, static i => $"public P{i} = x") + $"0\n}}\nB = {{\nopen {string.Join(", ", Enumerable.Repeat("M", n))}\n" + Lines(8, static i => $"P{i}") + "}\nB\n}\nF(1)\n",
            "holders of a deconstruction" => $"F(x) = {{\n{string.Join(", ", Enumerable.Range(0, n).Select(static i => $"a{i}"))} = {string.Join(", ", Enumerable.Repeat("x", n))}\n" + Lines(n, static i => $"a{i}") + "}\nF(1)\n",
            "owners with one spelling" => Lines(n, static i => $"O{i}(x) = {{\npublic W(z) = z + x\nW(1)\n}}") + Lines(n, static i => $"O{i}(1)"),
            "names of an outer open, more names" => Opened(8, n),
            "names of an outer open, more bodies" => Opened(n, 8),
            _ => throw new ArgumentOutOfRangeException(nameof(form)),
        };

        var (one, two, four) = (Expose(Source(size)), Expose(Source(2 * size)), Expose(Source(4 * size)));
        var (peaks, work) = ((four.Peak - two.Peak, two.Peak - one.Peak), (four.Work - two.Work, two.Work - one.Work));
        Assert.True(peaks.Item1 <= 2.25 * peaks.Item2 + 16, $"{form}: {one.Peak}, {two.Peak}, {four.Peak} slots");
        Assert.True(work.Item1 <= 2.25 * work.Item2 + 16, $"{form}: {one.Work}, {two.Work}, {four.Work} units");
    }

    /// <summary>
    /// A SHARED EXPRESSION COSTS ITS NODES. Each level of this host-built row adds the level below to itself, so 64 levels have 2^64 paths
    /// and 64 nodes. Exposure charges and reserves for the nodes: twice the levels cost twice as much more.
    /// </summary>
    [Fact]
    public void ASharedExpression_IsChargedForItsNodes()
    {
        static (long Work, long Peak) Of(int levels)
        {
            var root = SourceProvenance.ParseSyntaxValidRoot("F(x) = {\nG = { x + 1 }\nG\n}\nF(1)\n");
            var body = Assert.IsType<Algorithm.User>(root.Properties[0].Value);
            var row = body.Output[0];
            for (var level = 0; level < levels; level++) row = new Expr.Binary(BinaryOp.Add, row, row);
            root = root with { Properties = [root.Properties[0] with { Value = body with { Output = [row] } }] };
            var operation = StaticStructureAdmission.Create(root).Operation;
            var detected = ParameterDetector.DetectPrevalidated(root, structuralOperation: operation);
            Assert.Empty(detected.Diagnostics);
            var ledger = operation.Queries.Resources;
            var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected);
            ledger.Reserve(ledger.PeakStorageUnits - ledger.StorageUnits, default);
            var (work, storage) = (ledger.WorkCharged, ledger.StorageUnits);
            Assert.Equal(["x"], PropertyExposureResolver.Resolve(resolved).Properties[0].Value.Properties[0].RequiredAncestorParameters);
            return (ledger.WorkCharged - work, ledger.PeakStorageUnits - storage);
        }

        var (one, two, four) = (Of(16), Of(32), Of(64));
        Assert.Equal((2 * (two.Work - one.Work), 2 * (two.Peak - one.Peak)), (four.Work - two.Work, four.Peak - two.Peak));
    }
}
