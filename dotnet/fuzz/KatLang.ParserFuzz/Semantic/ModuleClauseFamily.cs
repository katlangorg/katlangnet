using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using KatLang;

namespace KatLang.ParserFuzz;

/// <summary>
/// THE MODULE CLAUSE FAMILY (<c>dotnet/fuzz/README.md</c>, Deferred branches): a small deterministic family of clean
/// frontend inputs whose load-bearing clause branches stages 8 and 9 of the frontend target (<see cref="FrontEndModuleStage"/>)
/// select and publish at constructed depths and origins. It grows the clause-family seeds (<c>mc_*</c>) along four factors:
/// the load-bearing branches of the depth-0 family, bounded nesting, origins written in the input or spliced from
/// <c>d.kat</c>, and the captures of the deepest body. It also keeps, as clean programs, the six outcomes of the
/// 2026-12-02 campaigns in which a mutated seed published one body and had another selection refused. Every case uses only
/// the in-memory modules of <see cref="FrontEndModules"/> and is ordinary source text, the frontend target's payload, so it
/// seeds a campaign as a file (<see cref="RunSource"/>) and replays against its constructed outcome (<see cref="RunReplay"/>).
/// What a campaign's retained input reaches is printed in the same terms (<see cref="RunObserve"/>) and counted over whole
/// seed sets and corpora by <see cref="ModuleClauseCensus"/>.
///
/// <para><b>Levels.</b> A family written in the input sits at depth 0 (<c>F</c>, binder <c>k</c>), 1 (<c>G</c>, <c>m</c>)
/// or 2 (<c>H</c>, <c>p</c>). Each has a literal clause first and its selected load-bearing branch last; that branch opens
/// <c>a.kat</c>, <c>f.kat</c> or <c>n.kat</c>, declares <c>V</c>, <c>W</c> or <c>U</c> from the module's member, and returns
/// that declaration plus the call of the next level's family. The deepest written body opens <c>d.kat</c> instead when the
/// chain ends in that module, whose family <c>D</c> then publishes one level further down.</para>
///
/// <para><b>Publishing cases</b> (<see cref="Lead"/> × <see cref="Nest"/>): every lead with every nesting, except the
/// depth-3 chain under the alternating lead (a fifth selection) and the eager lead (the shared module adds no region). The capture
/// (<see cref="Capture"/>) is <c>(lead + nest) mod 3</c> over the enum positions, so each lead meets each capture at least
/// twice and each nesting offered under all three leads meets each capture once. Nothing is refused.</para>
///
/// <para><b>Mixed cases</b> (<see cref="RefusalSite"/> × <see cref="RefusalCause"/>): the source report's six outcomes,
/// written cleanly. Beside a published depth-0 body, a sibling branch of the same family is refused by an <c>http</c> URL
/// (<c>InvalidLoadUrl</c>) or a module nothing serves (<c>LoadFetchFailed</c>), both selected before the published one, or
/// by an undeclared name read in its output row after it (<c>UndeclaredIdentifier</c>). Inside the published body, the
/// branch of the nested family is refused by the same two URLs or by an undeclared name read in a declaration that the row
/// forwards by name (<c>UnforwardableParameter</c>).</para>
///
/// <para><b>Construction.</b> A case states its outcome from its factors, never from a run: the regions in the stage's walk
/// order (a module the root opens lists its family before the input's; a family's load-bearing branches in clause order),
/// stage 9's selection policy (in each walk the first region and every second one after it, at most four in all, the
/// eager walk first and then each published body's in publication order), one request per module per run (a module is
/// elaborated once and spliced by reference at every load site, so a body that opens a module the root already opened
/// adds no region of it), the modules' values (<c>A</c>, <c>Inc(0)</c> and <c>N(0)</c> are 1, <c>D(1)</c> is 2), the
/// binders' arguments (<c>k</c> 2, <c>m</c> 3, <c>p</c> 4, the host's <c>y</c> 5) and the capture positions a branch
/// body's declaration publishes (the binder of the written family <c>j</c> levels out at <c>2j + 1</c>, the host's
/// parameter at <c>2j + 2</c> past the outermost one). An evaluation selects the branches in the stages' order, so it
/// requests what the stages request, up to and including a refused selection, where it fails with that refusal.</para>
/// </summary>
internal static class ModuleClauseFamily
{
    /// <summary>The depth-0 family and what the root holds before it.</summary>
    internal enum Lead
    {
        /// <summary><c>F(0) = 0</c> and the load-bearing <c>F(k)</c>: one region, selected.</summary>
        Single,

        /// <summary>Load-bearing <c>F(0)</c> (<c>a.kat</c>), <c>F(1)</c> (<c>n.kat</c>) and <c>F(k)</c>: the first and the third selected, <c>F(1)</c> untaken.</summary>
        Alternating,

        /// <summary>The root opens <c>d.kat</c>, whose family <c>D</c> is listed and selected first; then <c>F(0)</c> (<c>n.kat</c>, untaken) and <c>F(k)</c>.</summary>
        EagerModule,
    }

    /// <summary>What the selected body of <c>F(k)</c> nests.</summary>
    internal enum Nest
    {
        /// <summary>Nothing deferred.</summary>
        Leaf,

        /// <summary>It opens <c>d.kat</c>: <c>D</c>'s branch at depth 1.</summary>
        Module,

        /// <summary>A family <c>G</c> written in the input: its branch at depth 1.</summary>
        Input,

        /// <summary><c>G</c>, whose body opens <c>d.kat</c>: <c>D</c>'s branch at depth 2.</summary>
        InputModule,

        /// <summary><c>G</c> and, in its body, <c>H</c>: depth 2.</summary>
        InputInput,

        /// <summary><c>G</c> with three load-bearing branches, two of them selected at depth 1.</summary>
        InputAlternating,

        /// <summary><c>G</c>, <c>H</c> and, in <c>H</c>'s body, <c>d.kat</c>: <c>D</c>'s branch at depth 3. Under <see cref="Lead.Single"/> only.</summary>
        InputInputModule,
    }

    /// <summary>What the deepest written body's declaration reads besides its module's member.</summary>
    internal enum Capture
    {
        /// <summary>No binder: the declaration publishes no capture.</summary>
        None,

        /// <summary>Its own branch's binder, one level out.</summary>
        Own,

        /// <summary>Every binder of the written families and, through a host <c>Host(y)</c> around the program, <c>y</c>.</summary>
        All,
    }

    /// <summary>Where a mixed case's refused selection sits.</summary>
    internal enum RefusalSite
    {
        /// <summary>A branch of the depth-0 family beside the published one (<see cref="Lead.Alternating"/>, <see cref="Nest.Leaf"/>).</summary>
        Sibling,

        /// <summary>The branch of the family inside the published depth-0 body (<see cref="Lead.Single"/>, <see cref="Nest.Input"/>).</summary>
        Nested,
    }

    /// <summary>What refuses a mixed case's selection.</summary>
    internal enum RefusalCause
    {
        /// <summary>The branch opens an <c>http</c> URL: <c>InvalidLoadUrl</c>, nothing requested.</summary>
        InvalidUrl,

        /// <summary>The branch opens a module nothing serves: <c>LoadFetchFailed</c>.</summary>
        MissingModule,

        /// <summary>An undeclared name: read in the sibling's output row (<c>UndeclaredIdentifier</c>), or in the nested
        /// branch's declaration, which its row forwards by name (<c>UnforwardableParameter</c>).</summary>
        Elaboration,
    }

    /// <summary>The 19 publishing cases in (lead, nest) order, then the 6 mixed cases in (site, cause) order.</summary>
    internal static IReadOnlyList<ModuleClauseCase> Cases { get; } = Build();

    private static IReadOnlyList<ModuleClauseCase> Build()
    {
        var cases = new List<ModuleClauseCase>();
        var prefix = ImmutableArray<int>.Empty;
        ChoiceTreeChooser chooser;
        do
        {
            chooser = new ChoiceTreeChooser(prefix);
            cases.Add(SemanticGrammar.BuildModuleClause(chooser));
        }
        while (chooser.TryNext(out prefix));

        return cases.AsReadOnly();
    }

    /// <summary>The seed file name of a case: its id with every <c>/</c> replaced by <c>_</c>.</summary>
    internal static string FileName(string id) => id.Replace('/', '_');

    /// <summary>A module URL with the served prefix removed, as the stage descriptions show it.</summary>
    internal static string Short(string url)
        => url.StartsWith(FrontEndModules.Prefix, StringComparison.Ordinal) ? url[FrontEndModules.Prefix.Length..] : url;

    // ── Observation (the replay path) ───────────────────────────────────────

    /// <summary>
    /// What the frontend target and an evaluation reach on <paramref name="source"/>, in the terms of
    /// <see cref="ModuleClauseCase.Expected"/>: every stage of the frontend target runs (an invariant violation escapes),
    /// stage 9 reports each selection at its publication depth, and the source is evaluated with a fresh downloader
    /// over the same modules and limits.
    /// </summary>
    internal static ModuleClauseOutcome Observe(string source)
        => TryObserve(source, evaluate: true)
            ?? throw new InvalidOperationException("The source kept no load directive, so stages 8 and 9 did not run.");

    /// <summary>
    /// <see cref="Observe"/> for any source: <c>null</c> when its no-download front end kept no load directive, so stages 8
    /// and 9 did not run. Without <paramref name="evaluate"/> nothing is evaluated and both evaluation fields are empty.
    /// </summary>
    internal static ModuleClauseOutcome? TryObserve(string source, bool evaluate)
    {
        if (TryObserveStages(source) is not { } observed)
            return null;

        var stages = observed.Outcome;
        if (!evaluate)
            return stages;

        var downloader = new FrontEndModuleDownloader();
        var run = KatLangEngine.RunAsync(source, new RunOptions
        {
            DownloadCode = downloader.Download,
            SourceProcessingLimits = FrontEndModuleStage.Limits,
        }).GetAwaiter().GetResult();
        var evaluation = run switch
        {
            RunResult.Success success => "value " + success.ToDisplayString(),
            RunResult.EvalFailure { Errors.Count: 1 } failure => "error " + failure.Errors[0].Code,
            _ => "unexpected " + run.GetType().Name,
        };

        return stages with { Evaluation = evaluation, EvaluationRequested = Join(downloader.Log.Select(Short)) };
    }

    /// <summary>
    /// THE ONE OBSERVATION of stages 8 and 9 behind <see cref="TryObserve"/> and the census (<see cref="ModuleClauseCensus"/>):
    /// every stage of the frontend target runs on <paramref name="source"/> (an invariant violation escapes), and each
    /// selection is recorded at its publication depth and origin in the order stage 9 made it. <c>null</c> when the
    /// no-download front end kept no load directive, so neither stage ran. Nothing is evaluated.
    /// </summary>
    internal static ModuleClauseStages? TryObserveStages(string source)
    {
        var selections = ImmutableArray.CreateBuilder<ModuleClauseSelection>();
        void RecordSelection(int depth, DeferredModuleRegion region, EvalResult<Algorithm> outcome)
            => selections.Add(new ModuleClauseSelection(
                depth, region.ImportChain.IsEmpty ? "input" : Short(region.ImportChain[^1]),
                outcome.IsError ? outcome.Error.Code.ToString() : null));

        var phase = FrontEndPhase.RawParse;
        FrontEndInvariants.Run(source, ref phase, out var modules, RecordSelection);
        if (modules is null)
            return null;
        if (selections.Count != modules.Selected)
            throw new InvalidOperationException(
                $"Stage 9 reported {modules.Selected} selection(s) but recorded {selections.Count}.");

        return new ModuleClauseStages(
            modules.Selectable, modules.Regions, modules.Untaken, selections.ToImmutable(),
            Join(modules.Requested.Select(Short)), modules.EagerRequests);
    }

    internal static string Place(int depth, string origin) => depth.ToString(CultureInfo.InvariantCulture) + " " + origin;

    internal static string Join(IEnumerable<string> items) => string.Join(", ", items);

    // ── Commands ────────────────────────────────────────────────────────────

    /// <summary>
    /// <c>frontend-clause-source</c> lists the case ids; <c>frontend-clause-source ID</c> prints that case's source;
    /// <c>frontend-clause-source --write DIR</c> writes every case into <c>DIR</c> as a seed file named by
    /// <see cref="FileName"/> (UTF-8, LF). A file that already holds the same bytes is kept; one that holds other bytes is
    /// never overwritten and fails the command. Other files in <c>DIR</c> are left alone.
    /// </summary>
    internal static int RunSource(string[] args, TextWriter output, TextWriter error)
    {
        if (args.Length == 1)
        {
            foreach (var item in Cases)
                output.WriteLine(item.Id);
            return 0;
        }

        if (args.Length == 2 && Cases.FirstOrDefault(item => item.Id == args[1]) is { } selected)
        {
            output.Write(selected.Source);
            return 0;
        }

        if (args.Length == 3 && args[1] == "--write")
        {
            var directory = args[2];
            Directory.CreateDirectory(directory);
            int written = 0, kept = 0, conflicts = 0;
            foreach (var item in Cases)
            {
                var path = Path.Combine(directory, FileName(item.Id));
                var bytes = Encoding.UTF8.GetBytes(item.Source);
                if (!File.Exists(path))
                {
                    var temporary = Path.Combine(directory, Path.GetRandomFileName());
                    var stream = new FileStream(temporary, FileMode.CreateNew, FileAccess.Write, FileShare.None);
                    try
                    {
                        using (stream)
                            stream.Write(bytes);
                        File.Move(temporary, path, overwrite: false);
                        written++;
                        continue;
                    }
                    catch (IOException) when (File.Exists(path))
                    {
                        // Another writer published first. Compare its completed file below.
                    }
                    finally
                    {
                        File.Delete(temporary);
                    }
                }
                if (File.ReadAllBytes(path).AsSpan().SequenceEqual(bytes))
                    kept++;
                else
                {
                    conflicts++;
                    error.WriteLine($"conflict: {path} exists with other content; not overwritten");
                }
            }

            output.WriteLine($"frontend-clause-source: {Cases.Count} case(s) in {directory}: {written} written, {kept} already present, {conflicts} conflict(s).");
            return conflicts == 0 ? 0 : 1;
        }

        error.WriteLine("usage: frontend-clause-source [CASE-ID | --write DIR] (no argument lists the case ids)");
        return 2;
    }

    /// <summary>
    /// <c>frontend-clause-replay [ID...]</c> runs every case (or the named ones) through the frontend target and an
    /// evaluation (<see cref="Observe"/>) and compares what they reached with the case's constructed outcome, one line per
    /// case. Exit 0 iff every case matched; an unknown id, an invariant violation or any other exception fails.
    /// </summary>
    internal static int RunReplay(string[] args, TextWriter output, TextWriter error)
    {
        var chosen = new List<ModuleClauseCase>();
        foreach (var id in args.Skip(1))
        {
            if (Cases.FirstOrDefault(item => item.Id == id) is not { } found)
            {
                error.WriteLine($"unknown case id: {id}");
                return 2;
            }

            chosen.Add(found);
        }

        if (chosen.Count == 0)
            chosen.AddRange(Cases);

        var mismatches = 0;
        var shapes = new SortedSet<string>(StringComparer.Ordinal);
        foreach (var item in chosen)
        {
            var expected = item.Expected;
            try
            {
                var observed = Observe(item.Source);
                if (observed == expected)
                {
                    output.WriteLine($"ok   {item.Id}: {expected}");
                    if (expected.Refused.Length == 0)
                        shapes.Add(expected.Published);
                }
                else
                {
                    mismatches++;
                    output.WriteLine($"FAIL {item.Id}");
                    output.WriteLine($"     expected {expected}");
                    output.WriteLine($"     observed {observed}");
                }
            }
            catch (Exception exception)
            {
                mismatches++;
                output.WriteLine($"FAIL {item.Id}");
                output.WriteLine($"     {exception.GetType().Name}: {exception.Message}");
            }
        }

        output.WriteLine($"frontend-clause-replay: {chosen.Count} case(s), {mismatches} mismatch(es); {shapes.Count} distinct publication shape(s) without a refusal.");
        return mismatches == 0 ? 0 : 1;
    }

    /// <summary>
    /// <c>frontend-clause-observe PATH...</c> prints what stages 8 and 9 reach on any input file, a campaign's retained
    /// bytes included (<see cref="TryObserve"/> without an evaluation, so an input the frontend target accepts never runs
    /// unbounded): one line per file, a directory's files in ordinal order. The bytes are decoded as the frontend target
    /// decodes them (UTF-8, an invalid sequence as U+FFFD). Exit 0 iff no file failed (an invariant violation or any other
    /// exception); a missing path fails before anything runs.
    /// </summary>
    internal static int RunObserve(string[] args, TextWriter output, TextWriter error)
    {
        if (args.Length < 2)
        {
            error.WriteLine("usage: frontend-clause-observe PATH... (files, or directories of files)");
            return 2;
        }

        var files = new List<string>();
        foreach (var path in args.Skip(1))
        {
            if (Directory.Exists(path))
                files.AddRange(Directory.EnumerateFiles(path).Order(StringComparer.Ordinal));
            else if (File.Exists(path))
                files.Add(path);
            else
            {
                error.WriteLine($"no such file or directory: {path}");
                return 2;
            }
        }

        int loaded = 0, failures = 0;
        foreach (var file in files)
        {
            try
            {
                var observed = TryObserve(Encoding.UTF8.GetString(File.ReadAllBytes(file)), evaluate: false);
                if (observed is null)
                {
                    output.WriteLine($"{file}: no load directive; stages 8 and 9 did not run");
                    continue;
                }

                loaded++;
                output.WriteLine($"{file}: {observed.Stages}");
            }
            catch (Exception exception)
            {
                failures++;
                output.WriteLine($"FAIL {file}: {exception.GetType().Name}: {exception.Message}");
            }
        }

        output.WriteLine($"frontend-clause-observe: {files.Count} input(s), {loaded} reached stages 8 and 9, {failures} failure(s).");
        return failures == 0 ? 0 : 1;
    }
}

/// <summary>
/// What one input of <see cref="ModuleClauseFamily"/> reaches, constructed (<see cref="ModuleClauseCase.Expected"/>) or
/// observed (<see cref="ModuleClauseFamily.Observe"/>). Lists are joined with <c>", "</c> so the record compares by value.
/// </summary>
/// <param name="Selectable">The front end with modules reported no error, permitting stage 9 to select any eligible branches.</param>
/// <param name="Regions">Every region the selections listed.</param>
/// <param name="Untaken">The listed regions no selection took.</param>
/// <param name="Published">Each published region as <c>depth origin</c>, sorted: depth 0 in the eager tree, d + 1 inside a body published at depth d; origin <c>input</c> or the module whose text holds the family.</param>
/// <param name="Refused">Each refused region as <c>depth origin code</c>, sorted.</param>
/// <param name="Requested">The modules the stages requested, in request order.</param>
/// <param name="EagerRequests">How many of them the eager front end requested.</param>
/// <param name="Evaluation"><c>value V</c>, or <c>error CODE</c> for an evaluation that failed with one error.</param>
/// <param name="EvaluationRequested">The modules that evaluation requested, in request order.</param>
internal sealed record ModuleClauseOutcome(
    bool Selectable,
    int Regions,
    int Untaken,
    string Published,
    string Refused,
    string Requested,
    int EagerRequests,
    string Evaluation,
    string EvaluationRequested)
{
    /// <summary>What the stages reached: <see cref="ToString"/> without the evaluation.</summary>
    public string Stages
        => $"{(Selectable ? "selectable" : "recovery")}: {Regions} region(s), {Untaken} untaken; published [{Published}]; refused [{Refused}]; "
            + $"requested [{Requested}], {EagerRequests} eagerly";

    public override string ToString() => $"{Stages}; evaluation {Evaluation} requesting [{EvaluationRequested}]";
}

/// <summary>One selection stage 9 made (<see cref="ModuleClauseFamily.TryObserveStages"/>).</summary>
/// <param name="Depth">The publication depth: 0 in the eager tree, d + 1 inside a body published at depth d.</param>
/// <param name="Origin"><c>input</c>, or the module whose text holds the family.</param>
/// <param name="Refusal">The code that refused the selection; <c>null</c> when it published a body.</param>
internal readonly record struct ModuleClauseSelection(int Depth, string Origin, string? Refusal)
{
    /// <summary><c>depth origin</c>: an entry of <see cref="ModuleClauseOutcome.Published"/>.</summary>
    public string Place => ModuleClauseFamily.Place(Depth, Origin);

    /// <summary>The place, then a refusal's code: an entry of <see cref="ModuleClauseOutcome.Refused"/>.</summary>
    public override string ToString() => Refusal is null ? Place : Place + " " + Refusal;
}

/// <summary>
/// What stages 8 and 9 reached on one source (<see cref="ModuleClauseFamily.TryObserveStages"/>), each selection in the order
/// stage 9 made it. <see cref="Outcome"/> states the same observation in <see cref="ModuleClauseOutcome"/>'s sorted terms.
/// It holds no tree, so a census keeps one per distinct input.
/// </summary>
internal sealed class ModuleClauseStages(
    bool selectable, int regions, int untaken, ImmutableArray<ModuleClauseSelection> selections, string requested, int eagerRequests)
{
    /// <summary>The front end with modules reported no error, permitting stage 9 to select any eligible branches.</summary>
    public bool Selectable { get; } = selectable;

    /// <summary>Every region the selections listed.</summary>
    public int Regions { get; } = regions;

    /// <summary>The listed regions no selection took.</summary>
    public int Untaken { get; } = untaken;

    /// <summary>Every selection, published or refused, in the order stage 9 made it.</summary>
    public ImmutableArray<ModuleClauseSelection> Selections { get; } = selections;

    /// <summary>The modules the stages requested, in request order, joined.</summary>
    public string Requested { get; } = requested;

    /// <summary>How many of them the eager front end requested.</summary>
    public int EagerRequests { get; } = eagerRequests;

    /// <summary>The publication shape: the place of every published selection, sorted, so a multiset with its multiplicity.</summary>
    public IEnumerable<string> Published
        => Selections.Where(static selection => selection.Refusal is null).Select(static selection => selection.Place).Order(StringComparer.Ordinal);

    /// <summary>Every refused selection as <c>depth origin code</c>, in the order stage 9 selected them.</summary>
    public IEnumerable<string> Refusals
        => Selections.Where(static selection => selection.Refusal is not null).Select(static selection => selection.ToString());

    /// <summary>The stages in <see cref="ModuleClauseOutcome"/>'s terms (refusals sorted), without an evaluation.</summary>
    public ModuleClauseOutcome Outcome
        => new(Selectable, Regions, Untaken, ModuleClauseFamily.Join(Published), ModuleClauseFamily.Join(Refusals.Order(StringComparer.Ordinal)),
            Requested, EagerRequests, Evaluation: "", EvaluationRequested: "");
}

/// <summary>One generated case of <see cref="ModuleClauseFamily"/>.</summary>
/// <param name="Lead">The depth-0 family; a mixed case's base template's.</param>
/// <param name="Nest">What the selected body nests; a mixed case's base template's.</param>
/// <param name="Capture">What the deepest written declaration reads.</param>
/// <param name="Site">Where a mixed case's refused selection sits; <c>null</c> for a publishing case.</param>
/// <param name="Cause">What refuses it; <c>null</c> for a publishing case.</param>
internal sealed record ModuleClauseCase(
    ModuleClauseFamily.Lead Lead,
    ModuleClauseFamily.Nest Nest,
    ModuleClauseFamily.Capture Capture,
    ModuleClauseFamily.RefusalSite? Site,
    ModuleClauseFamily.RefusalCause? Cause)
{
    // One written family level: its name, branch binder and argument, the declaration of its selected body, and the
    // module that body opens with the member it reads (each member's value is 1).
    private sealed record Level(string Family, string Binder, int Argument, string Declaration, string Module, string Member);

    private static readonly Level[] Levels =
    [
        new("F", "k", 2, "V", "a.kat", "A"),
        new("G", "m", 3, "W", "f.kat", "Inc(0)"),
        new("H", "p", 4, "U", "n.kat", "N(0)"),
    ];

    private const int HostArgument = 5;

    // A region as the construction plans it: where its family's text is (origin), the module its selection requests
    // (null when none is requested), the code that refuses it (null when it publishes) and the regions its body adds.
    private sealed record PlannedRegion(string Origin, string? Request, string? Refusal, IReadOnlyList<PlannedRegion> Body);

    /// <summary>A case whose every selection publishes.</summary>
    internal static ModuleClauseCase Publishing(ModuleClauseFamily.Lead lead, ModuleClauseFamily.Nest nest, ModuleClauseFamily.Capture capture)
        => new(lead, nest, capture, null, null);

    /// <summary>A case with one refused selection beside its published body (the base template of its site, no capture).</summary>
    internal static ModuleClauseCase Mixed(ModuleClauseFamily.RefusalSite site, ModuleClauseFamily.RefusalCause cause)
        => site == ModuleClauseFamily.RefusalSite.Sibling
            ? new(ModuleClauseFamily.Lead.Alternating, ModuleClauseFamily.Nest.Leaf, ModuleClauseFamily.Capture.None, site, cause)
            : new(ModuleClauseFamily.Lead.Single, ModuleClauseFamily.Nest.Input, ModuleClauseFamily.Capture.None, site, cause);

    /// <summary>Whether one selection is refused beside the published bodies.</summary>
    public bool IsMixed => Site is not null;

    /// <summary>
    /// The stable case id: <c>mcf/{lead}/{nest}/{capture}</c> for a publishing case, <c>mcf/mixed/{site}/{cause}</c> for a
    /// mixed one, with the elaboration cause named by its code (<c>undeclared</c>, <c>unforwardable</c>).
    /// </summary>
    public string Id => IsMixed
        ? $"mcf/mixed/{Kebab(Site!.Value)}/{CauseName}"
        : $"mcf/{Kebab(Lead)}/{Kebab(Nest)}/{Kebab(Capture)}";

    private string CauseName => Cause switch
    {
        ModuleClauseFamily.RefusalCause.InvalidUrl => "invalid-url",
        ModuleClauseFamily.RefusalCause.MissingModule => "missing-module",
        _ => Site == ModuleClauseFamily.RefusalSite.Sibling ? "undeclared" : "unforwardable",
    };

    /// <summary>The written family level whose body is deepest: 0 (<c>F</c>), 1 (<c>G</c>) or 2 (<c>H</c>).</summary>
    public int DeepestLevel => Nest switch
    {
        ModuleClauseFamily.Nest.Leaf or ModuleClauseFamily.Nest.Module => 0,
        ModuleClauseFamily.Nest.InputInput or ModuleClauseFamily.Nest.InputInputModule => 2,
        _ => 1,
    };

    /// <summary>Whether the deepest written body opens <c>d.kat</c> (instead of its level's module).</summary>
    public bool EndsInModule => Nest is ModuleClauseFamily.Nest.Module or ModuleClauseFamily.Nest.InputModule or ModuleClauseFamily.Nest.InputInputModule;

    /// <summary>The declaration of the deepest written body, whose captures <see cref="Capture"/> chooses.</summary>
    public string DeepestDeclaration => Levels[DeepestLevel].Declaration;

    /// <summary>
    /// The captures that declaration publishes, as <c>name@depth</c> sorted by name: the binder of the written family
    /// <c>j</c> levels out at <c>2j + 1</c> (its own branch's at 1), the host's <c>y</c> at <c>2j + 2</c> past the outermost.
    /// </summary>
    public IReadOnlyList<string> DeepestCaptures
    {
        get
        {
            var level = DeepestLevel;
            var captures = new List<string>();
            if (Capture == ModuleClauseFamily.Capture.Own)
                captures.Add(Levels[level].Binder + "@1");
            if (Capture == ModuleClauseFamily.Capture.All)
            {
                for (var j = 0; j <= level; j++)
                    captures.Add(Levels[j].Binder + "@" + (2 * (level - j) + 1).ToString(CultureInfo.InvariantCulture));
                captures.Add("y@" + (2 * level + 2).ToString(CultureInfo.InvariantCulture));
            }

            return [.. captures.Order(StringComparer.Ordinal)];
        }
    }

    // ── Source ──────────────────────────────────────────────────────────────

    /// <summary>The source program (LF line ends, two-space indentation, a final LF).</summary>
    public string Source
    {
        get
        {
            var lines = new List<string>();
            if (Lead == ModuleClauseFamily.Lead.EagerModule)
                lines.Add(Open(FrontEndModules.Prefix + "d.kat"));
            var (family, call) = Family(0);
            lines.AddRange(family);
            lines.Add(call);

            var text = new StringBuilder();
            if (Capture == ModuleClauseFamily.Capture.All)
            {
                text.Append("Host(y) = {\n");
                foreach (var line in lines)
                    text.Append("  ").Append(line).Append('\n');
                text.Append("}\nHost(").Append(HostArgument.ToString(CultureInfo.InvariantCulture)).Append(")\n");
            }
            else
            {
                foreach (var line in lines)
                    text.Append(line).Append('\n');
            }

            return text.ToString();
        }
    }

    // Whether the family written at this level has three load-bearing branches (two selected).
    private bool AlternatingAt(int level)
        => level == 0 ? Lead == ModuleClauseFamily.Lead.Alternating : level == DeepestLevel && Nest == ModuleClauseFamily.Nest.InputAlternating;

    // The family written at this level (its clauses) and the expression that calls it.
    private (List<string> Lines, string Call) Family(int level)
    {
        var spec = Levels[level];
        var lines = new List<string>();
        string call;
        if (AlternatingAt(level))
        {
            lines.AddRange(Clause($"{spec.Family}(0)", [Open(LeafUrl(level)), "A"]));
            lines.AddRange(Clause($"{spec.Family}(1)", [Open(FrontEndModules.Prefix + "n.kat"), "N(1)"]));
            call = $"{spec.Family}(0) + {spec.Family}({Number(spec.Argument)})";
        }
        else if (level == 0 && Lead == ModuleClauseFamily.Lead.EagerModule)
        {
            lines.AddRange(Clause("F(0)", [Open(FrontEndModules.Prefix + "n.kat"), "N(0)"]));
            call = $"D(1) + F({Number(spec.Argument)})";
        }
        else
        {
            lines.Add($"{spec.Family}(0) = 0");
            call = $"{spec.Family}({Number(spec.Argument)})";
        }

        lines.AddRange(Clause($"{spec.Family}({spec.Binder})", Body(level)));
        return (lines, call);
    }

    // The selected branch's body at this level.
    private List<string> Body(int level)
    {
        var spec = Levels[level];
        var deepest = level == DeepestLevel;
        var body = new List<string> { Open(BodyUrl(level)) };
        var row = spec.Declaration;
        if (!deepest)
        {
            var (child, call) = Family(level + 1);
            body.AddRange(child);
            row += " + " + call;
        }

        var value = deepest && EndsInModule ? "D(1)" : spec.Member;
        if (deepest && Capture != ModuleClauseFamily.Capture.None)
            value += " + " + spec.Binder;
        if (deepest && Capture == ModuleClauseFamily.Capture.All)
        {
            for (var j = level - 1; j >= 0; j--)
                value += " + " + Levels[j].Binder;
            value += " + y";
        }

        if (IsCause(ModuleClauseFamily.RefusalSite.Nested, ModuleClauseFamily.RefusalCause.Elaboration) && level == 1)
            value += " + Dec(0)";
        if (IsCause(ModuleClauseFamily.RefusalSite.Sibling, ModuleClauseFamily.RefusalCause.Elaboration) && level == 0)
            row += " + j";

        body.Add($"{spec.Declaration} = {value}");
        body.Add(row);
        return body;
    }

    // The URL the selected body at this level opens.
    private string BodyUrl(int level)
    {
        if (level == 1 && Site == ModuleClauseFamily.RefusalSite.Nested && RefusalUrl() is { } refused)
            return refused + Levels[1].Module;
        return FrontEndModules.Prefix + (level == DeepestLevel && EndsInModule ? "d.kat" : Levels[level].Module);
    }

    // The URL the first (literal) branch of an alternating family opens.
    private string LeafUrl(int level)
        => level == 0 && Site == ModuleClauseFamily.RefusalSite.Sibling && RefusalUrl() is { } refused
            ? refused + "a.kat"
            : FrontEndModules.Prefix + "a.kat";

    // The prefix a refused URL replaces the served one with, or null when the cause is not a URL. A missing module keeps
    // the served prefix and names a file nothing serves.
    private string? RefusalUrl() => Cause switch
    {
        ModuleClauseFamily.RefusalCause.InvalidUrl => "http://katlang.org/fuzz/",
        ModuleClauseFamily.RefusalCause.MissingModule => FrontEndModules.Prefix + "missing-",
        _ => null,
    };

    private bool IsCause(ModuleClauseFamily.RefusalSite site, ModuleClauseFamily.RefusalCause cause) => Site == site && Cause == cause;

    private static string Open(string url) => $"open '{url}'";

    private static IEnumerable<string> Clause(string head, IEnumerable<string> body)
        => [$"{head} = {{", .. body.Select(static line => "  " + line), "}"];

    private static string Number(int value) => value.ToString(CultureInfo.InvariantCulture);

    // ── The constructed outcome ─────────────────────────────────────────────

    /// <summary>
    /// What the stages and an evaluation reach, constructed from the factors (<see cref="ModuleClauseFamily"/>,
    /// Construction): the planned regions run through stage 9's selection policy, with the requests, value and
    /// evaluation requests that follow.
    /// </summary>
    public ModuleClauseOutcome Expected
    {
        get
        {
            var requested = new List<string>();
            if (Lead == ModuleClauseFamily.Lead.EagerModule)
                requested.Add("d.kat");
            var eager = requested.Count;

            var published = new List<string>();
            var refused = new List<string>();
            var listed = 0;
            var untaken = 0;
            var selected = 0;
            var requestedBeforeRefusal = -1;
            var pending = new Queue<(PlannedRegion Region, int Position, int Depth)>();
            void Enlist(IReadOnlyList<PlannedRegion> regions, int depth)
            {
                for (var i = 0; i < regions.Count; i++)
                {
                    pending.Enqueue((regions[i], i, depth));
                    listed++;
                }
            }

            Enlist(EagerRegions(), 0);
            while (pending.TryDequeue(out var next))
            {
                if (next.Position % 2 != 0 || selected == FrontEndModuleStage.MaxSelections)
                {
                    untaken++;
                    continue;
                }

                selected++;
                if (next.Region.Request is { } module && !requested.Contains(module))
                    requested.Add(module);
                if (next.Region.Refusal is { } code)
                {
                    refused.Add(ModuleClauseFamily.Place(next.Depth, next.Region.Origin) + " " + code);
                    requestedBeforeRefusal = requestedBeforeRefusal < 0 ? requested.Count : requestedBeforeRefusal;
                    continue;
                }

                published.Add(ModuleClauseFamily.Place(next.Depth, next.Region.Origin));
                Enlist(next.Region.Body, next.Depth + 1);
            }

            var refusal = refused.Count == 0 ? null : refused[0][(refused[0].LastIndexOf(' ') + 1)..];
            var evaluation = refusal is null ? "value " + Number(Value()) : "error " + refusal;
            var evaluationRequested = refusal is null ? requested : requested.Take(requestedBeforeRefusal);
            return new ModuleClauseOutcome(
                Selectable: true, listed, untaken, ModuleClauseFamily.Join(published.Order(StringComparer.Ordinal)),
                ModuleClauseFamily.Join(refused.Order(StringComparer.Ordinal)), ModuleClauseFamily.Join(requested), eager,
                evaluation, ModuleClauseFamily.Join(evaluationRequested));
        }
    }

    // The regions the eager walk lists, in walk order.
    private List<PlannedRegion> EagerRegions()
    {
        var regions = new List<PlannedRegion>();
        if (Lead == ModuleClauseFamily.Lead.EagerModule)
            regions.Add(ModuleFamily());
        regions.AddRange(FamilyRegions(0));
        return regions;
    }

    // d.kat's family D: its one load-bearing branch opens a.kat, and its body defers nothing.
    private static PlannedRegion ModuleFamily() => new("d.kat", "a.kat", null, []);

    // The load-bearing branches of the family written at this level, in clause order.
    private List<PlannedRegion> FamilyRegions(int level)
    {
        var regions = new List<PlannedRegion>();
        if (AlternatingAt(level))
        {
            var leafRefusal = level == 0 && Site == ModuleClauseFamily.RefusalSite.Sibling ? UrlRefusal() : null;
            regions.Add(new("input", leafRefusal is null ? "a.kat" : LeafRequest(), leafRefusal, []));
            regions.Add(new("input", "n.kat", null, []));
        }
        else if (level == 0 && Lead == ModuleClauseFamily.Lead.EagerModule)
        {
            regions.Add(new("input", "n.kat", null, []));
        }

        regions.Add(BranchRegion(level));
        return regions;
    }

    // The selected branch at this level: what it requests, what refuses it, and what its body adds.
    private PlannedRegion BranchRegion(int level)
    {
        var deepest = level == DeepestLevel;
        var module = deepest && EndsInModule ? "d.kat" : Levels[level].Module;
        string? refusal = null;
        var request = module;
        if (level == 1 && Site == ModuleClauseFamily.RefusalSite.Nested)
        {
            refusal = Cause == ModuleClauseFamily.RefusalCause.Elaboration ? "UnforwardableParameter" : UrlRefusal();
            request = Cause switch
            {
                ModuleClauseFamily.RefusalCause.InvalidUrl => null,
                ModuleClauseFamily.RefusalCause.MissingModule => "missing-" + module,
                _ => module,
            };
        }
        else if (level == 0 && IsCause(ModuleClauseFamily.RefusalSite.Sibling, ModuleClauseFamily.RefusalCause.Elaboration))
        {
            refusal = "UndeclaredIdentifier";
        }

        List<PlannedRegion> body = [];
        if (!deepest)
            body.AddRange(FamilyRegions(level + 1));
        else if (EndsInModule && Lead != ModuleClauseFamily.Lead.EagerModule)
            body.Add(ModuleFamily());   // under the eager lead, d.kat's one splice already listed its family
        return new("input", request, refusal, body);
    }

    private string? UrlRefusal() => Cause switch
    {
        ModuleClauseFamily.RefusalCause.InvalidUrl => "InvalidLoadUrl",
        ModuleClauseFamily.RefusalCause.MissingModule => "LoadFetchFailed",
        _ => null,
    };

    private string? LeafRequest() => Cause == ModuleClauseFamily.RefusalCause.MissingModule ? "missing-a.kat" : null;

    // The value an evaluation returns (a publishing case): each member 1, D(1) 2, binders k 2, m 3, p 4, y 5.
    private int Value()
    {
        var value = BodyValue(0);
        return Lead switch
        {
            ModuleClauseFamily.Lead.Alternating => 1 + value,   // F(0) returns a.kat's A
            ModuleClauseFamily.Lead.EagerModule => 2 + value,   // D(1)
            _ => value,
        };
    }

    private int BodyValue(int level)
    {
        if (level < DeepestLevel)
            return 1 + (AlternatingAt(level + 1) ? 1 : 0) + BodyValue(level + 1);

        var value = EndsInModule ? 2 : 1;
        if (Capture != ModuleClauseFamily.Capture.None)
            value += Levels[level].Argument;
        if (Capture == ModuleClauseFamily.Capture.All)
        {
            for (var j = 0; j < level; j++)
                value += Levels[j].Argument;
            value += HostArgument;
        }

        return value;
    }

    private static string Kebab<T>(T value) where T : struct, Enum
    {
        var text = new StringBuilder();
        foreach (var ch in value.ToString())
        {
            if (char.IsUpper(ch) && text.Length > 0)
                text.Append('-');
            text.Append(char.ToLowerInvariant(ch));
        }

        return text.ToString();
    }
}
