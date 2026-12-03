using System.Globalization;
using System.Security.Cryptography;
using System.Text;

namespace KatLang.ParserFuzz;

/// <summary>
/// THE MODULE CLAUSE CENSUS (<c>dotnet/fuzz/README.md</c>, Module clause family): <c>frontend-clause-census</c> counts what
/// stages 8 and 9 reach over whole directories of frontend inputs, the seed sets of a campaign comparison and the corpora
/// their campaigns retained, with the observation <c>frontend-clause-observe</c> prints for one file
/// (<see cref="ModuleClauseFamily.TryObserveStages"/>; nothing is evaluated), so a comparison's counts are reproduced
/// from its saved inputs rather than from scratch aggregation.
///
/// <para><b>Files and bytes.</b> A file is one occurrence; its bytes, identified by SHA-256, are its content. Each distinct
/// content is observed once, since the stages replay from the bytes alone. Every count of inputs counts occurrences, and
/// the pooled and outcome counts give the distinct contents beside them.</para>
///
/// <para><b>Seeds and mutations.</b> A seed set (<c>--seeds NAME=DIR</c>) is replayed as a campaign starts from it: every
/// file. A corpus (<c>--matched NAME=DIR</c> or <c>--repeat NAME=DIR</c>) is what one campaign started from seed set NAME
/// retained. A file with the bytes of a seed of NAME is a seed copy: it is reported by the seed's name and counted nowhere
/// else. Every other file is a retained mutation, a file with the bytes of another set's seed included (it is reported
/// too). The matched starts of a set are averaged per corpus and pooled; its repeats are pooled apart from them.</para>
///
/// <para><b>Shapes and outcomes.</b> A publication shape is the sorted multiset of the places (<c>depth origin</c>) stage 9
/// published in one input, so depth, origin and multiplicity are kept. The outcome of an input that made a selection is
/// its shape with its refusals, each a <c>depth origin code</c> entry, in the order stage 9 selected them. Shapes and
/// outcomes are compared as these exact lists: two inputs whose refusals carry the same codes at swapped places, or in the
/// other order, are two outcomes. <c>frontend-clause-observe</c> prints the refusals sorted instead; the census reports
/// how many inputs list them in another order and how many outcomes sorting would merge.</para>
///
/// <para><b>Comparisons.</b> A set's seed shapes are the shapes its seeds publish, with or without a refusal, and its seed
/// outcomes those of its seeds that published and refused. An addition is an outcome of a mutation that published and
/// refused and that no seed of any named set reaches. A set's own shapes are the seed shapes no other named set
/// publishes.</para>
/// </summary>
internal static class ModuleClauseCensus
{
    internal const string Usage =
        "usage: frontend-clause-census --seeds NAME=DIR [--seeds NAME=DIR]... [--matched NAME=DIR]... [--repeat NAME=DIR]...";

    /// <summary>What a named directory holds.</summary>
    internal enum Role
    {
        /// <summary>A seed set: every file is replayed as an initial input.</summary>
        Seeds,

        /// <summary>The corpus of one matched start of a set's campaigns.</summary>
        Matched,

        /// <summary>The corpus of a separate repeat, kept apart from the matched starts.</summary>
        Repeat,
    }

    /// <summary>How a refused-and-published outcome no seed reaches differs from the seeds, checked in this order.</summary>
    internal enum AdditionKind
    {
        /// <summary>It refuses two or more selections.</summary>
        TwoOrMoreRefusals,

        /// <summary>One refusal, at depth 2 or more.</summary>
        DeepRefusal,

        /// <summary>One refusal at depth 0 or 1 beside a body a module's family published at depth 0 (an eagerly opened module).</summary>
        ModuleBodyAtDepthZero,

        /// <summary>One refusal at depth 0 or 1 beside several bodies.</summary>
        SeveralBodies,

        /// <summary>One refusal at depth 0 or 1 beside one input body.</summary>
        OneBody,
    }

    /// <summary>One directory named on the command line.</summary>
    internal sealed record Source(Role Role, string Set, string Directory)
    {
        /// <summary>A seed set's label is its name; a corpus's is its directory's name.</summary>
        public string Label => Role == Role.Seeds
            ? Set
            : Path.GetFileName(Path.TrimEndingDirectorySeparator(Path.GetFullPath(Directory)));
    }

    /// <summary>One file: its name in its directory and the SHA-256 of its bytes (lowercase hex).</summary>
    internal sealed record FileEntry(string Name, string Sha256);

    /// <summary>What the stages reached on one content: <see cref="Stages"/> <c>null</c> without a load directive, or the failure.</summary>
    internal sealed record Observation(ModuleClauseStages? Stages, string? Failure);

    /// <summary>A file of a corpus with the bytes of a seed (<see cref="Seed"/>: the seed files' names) of set <see cref="Set"/>.</summary>
    internal sealed record SeedMatch(FileEntry File, string Set, string Seed);

    /// <summary>A named seed set and its files in ordinal order.</summary>
    internal sealed record SeedSet(string Name, string Directory, IReadOnlyList<FileEntry> Files);

    /// <summary>A named corpus: its files, the copies of its own set's seeds, the other sets' seeds it holds, and its mutations.</summary>
    internal sealed record Corpus(
        Role Role, string Set, string Label, string Directory, IReadOnlyList<FileEntry> Files, IReadOnlyList<SeedMatch> SeedCopies,
        IReadOnlyList<SeedMatch> OtherSeeds, IReadOnlyList<FileEntry> Mutations);

    /// <summary>What one input that made a selection reached: its publication shape and its refusals in selection order.</summary>
    internal readonly record struct Outcome(string Shape, string Refusals)
    {
        public static Outcome Of(ModuleClauseStages stages)
            => new(ModuleClauseFamily.Join(stages.Published), ModuleClauseFamily.Join(stages.Refusals));

        /// <summary>The same outcome with its refusals sorted, as <c>frontend-clause-observe</c> lists them.</summary>
        public Outcome Sorted
            => this with { Refusals = ModuleClauseFamily.Join(Split(Refusals).Order(StringComparer.Ordinal)) };

        public override string ToString() => $"published [{Shape}]; refused [{Refusals}]";
    }

    /// <summary>
    /// Per-input counts over file occurrences: every file counts once; <see cref="Distinct"/> counts their contents.
    /// <see cref="Deferred"/> inputs listed a region; <see cref="Recovery"/> ones did so in a tree with front-end errors,
    /// where nothing is selected. The branch counts add up the selections and the untaken regions of every input.
    /// </summary>
    internal sealed record Counts(
        int Files, int Distinct, int Failed, int Loaded, int Deferred, int Recovery, int Selected, int Published, int Nested,
        int Deep, int Refused, int Mixed, int RefusedOnly, int BranchesSelected, int BranchesPublished, int BranchesRefused,
        int BranchesUntaken);

    /// <summary>Occurrences of keys (shapes or outcomes) over the files of a group, with their contents, corpora and first file.</summary>
    internal sealed class Tally<TKey>
        where TKey : notnull
    {
        private readonly Dictionary<TKey, Entry> _entries = [];

        internal sealed class Entry(string example)
        {
            /// <summary>The files with this key.</summary>
            public int Occurrences { get; set; }

            /// <summary>Their distinct contents.</summary>
            public HashSet<string> Contents { get; } = new(StringComparer.Ordinal);

            /// <summary>The corpora they are in, in census order.</summary>
            public List<string> Corpora { get; } = [];

            /// <summary>The content of the first of them in census order.</summary>
            public string Example { get; } = example;
        }

        public IReadOnlyDictionary<TKey, Entry> Entries => _entries;

        public int Occurrences => _entries.Values.Sum(static entry => entry.Occurrences);

        public int Distinct => _entries.Values.Sum(static entry => entry.Contents.Count);

        public void Add(TKey key, string corpus, string content)
        {
            if (!_entries.TryGetValue(key, out var entry))
                _entries.Add(key, entry = new Entry(content));
            entry.Occurrences++;
            entry.Contents.Add(content);
            if (!entry.Corpora.Contains(corpus))
                entry.Corpora.Add(corpus);
        }
    }

    /// <summary>The mutations of one set's matched starts, or of its repeats, sorted by what each input reached.</summary>
    internal sealed class Group(string set, Role role, IReadOnlyList<Corpus> corpora)
    {
        public string Set { get; } = set;

        public Role Role { get; } = role;

        public IReadOnlyList<Corpus> Corpora { get; } = corpora;

        /// <summary>Inputs that published without a refusal, by shape.</summary>
        public Tally<string> Pure { get; } = new();

        /// <summary>Inputs that were refused without publishing, by outcome.</summary>
        public Tally<Outcome> RefusedOnly { get; } = new();

        /// <summary>Inputs that published and refused, by outcome.</summary>
        public Tally<Outcome> Mixed { get; } = new();

        public string Name => Set + " " + (Role == Role.Matched ? "matched" : "repeat");
    }

    /// <summary>Every named directory, read and observed.</summary>
    internal sealed class Census
    {
        private readonly Dictionary<string, HashSet<string>> _seedShapes = new(StringComparer.Ordinal);
        private readonly Dictionary<string, HashSet<Outcome>> _seedOutcomes = new(StringComparer.Ordinal);

        public Census(IReadOnlyList<SeedSet> seedSets, IReadOnlyList<Corpus> corpora, IReadOnlyDictionary<string, Observation> observations,
            IReadOnlyDictionary<string, string> firstPaths)
        {
            SeedSets = seedSets;
            Corpora = corpora;
            Observations = observations;
            FirstPaths = firstPaths;
            foreach (var seeds in seedSets)
            {
                var shapes = new HashSet<string>(StringComparer.Ordinal);
                var outcomes = new HashSet<Outcome>();
                foreach (var file in seeds.Files)
                {
                    if (StagesOf(file) is not { Selections.IsEmpty: false } stages)
                        continue;
                    var outcome = Outcome.Of(stages);
                    if (outcome.Shape.Length > 0)
                        shapes.Add(outcome.Shape);
                    if (outcome.Shape.Length > 0 && outcome.Refusals.Length > 0)
                        outcomes.Add(outcome);
                }

                _seedShapes.Add(seeds.Name, shapes);
                _seedOutcomes.Add(seeds.Name, outcomes);
            }

            var groups = new List<Group>();
            foreach (var seeds in seedSets)
            {
                foreach (var role in new[] { Role.Matched, Role.Repeat })
                {
                    var members = corpora.Where(corpus => corpus.Set == seeds.Name && corpus.Role == role).ToList();
                    if (members.Count == 0)
                        continue;
                    var group = new Group(seeds.Name, role, members);
                    foreach (var corpus in members)
                    {
                        foreach (var file in corpus.Mutations)
                        {
                            if (StagesOf(file) is not { Selections.IsEmpty: false } stages)
                                continue;
                            var outcome = Outcome.Of(stages);
                            if (outcome.Refusals.Length == 0)
                                group.Pure.Add(outcome.Shape, corpus.Label, file.Sha256);
                            else if (outcome.Shape.Length == 0)
                                group.RefusedOnly.Add(outcome, corpus.Label, file.Sha256);
                            else
                                group.Mixed.Add(outcome, corpus.Label, file.Sha256);
                        }
                    }

                    groups.Add(group);
                }
            }

            Groups = groups;
        }

        public IReadOnlyList<SeedSet> SeedSets { get; }

        public IReadOnlyList<Corpus> Corpora { get; }

        public IReadOnlyList<Group> Groups { get; }

        /// <summary>The observation of every distinct content, by SHA-256.</summary>
        public IReadOnlyDictionary<string, Observation> Observations { get; }

        /// <summary>The first path read with each content, for the failure lines.</summary>
        public IReadOnlyDictionary<string, string> FirstPaths { get; }

        public int Files => SeedSets.Sum(static seeds => seeds.Files.Count) + Corpora.Sum(static corpus => corpus.Files.Count);

        public int Failures => Observations.Values.Count(static observation => observation.Failure is not null);

        /// <summary>The shapes the seeds of <paramref name="set"/> publish, with or without a refusal.</summary>
        public IReadOnlySet<string> SeedShapes(string set) => _seedShapes[set];

        /// <summary>The outcomes of the seeds of <paramref name="set"/> that published and refused.</summary>
        public IReadOnlySet<Outcome> SeedOutcomes(string set) => _seedOutcomes[set];

        /// <summary>The shapes of every named set's seeds.</summary>
        public IReadOnlySet<string> AllSeedShapes => _seedShapes.Values.SelectMany(static shapes => shapes).ToHashSet(StringComparer.Ordinal);

        /// <summary>The published-and-refused outcomes of every named set's seeds.</summary>
        public IReadOnlySet<Outcome> AllSeedOutcomes => _seedOutcomes.Values.SelectMany(static outcomes => outcomes).ToHashSet();

        /// <summary>The seed shapes of <paramref name="set"/> that no other named set's seeds publish.</summary>
        public IReadOnlySet<string> OwnShapes(string set)
            => _seedShapes[set].Where(shape => !_seedShapes.Any(other => other.Key != set && other.Value.Contains(shape))).ToHashSet(StringComparer.Ordinal);

        /// <summary>The outcomes of <paramref name="group"/>'s inputs that published and refused, outside every set's seed outcomes.</summary>
        public IEnumerable<KeyValuePair<Outcome, Tally<Outcome>.Entry>> Additions(Group group)
        {
            var seeds = AllSeedOutcomes;
            return group.Mixed.Entries.Where(entry => !seeds.Contains(entry.Key));
        }

        public ModuleClauseStages? StagesOf(FileEntry file) => Observations[file.Sha256].Stages;

        /// <summary>The kind of an addition, read from the selections of its first content.</summary>
        public AdditionKind KindOf(Tally<Outcome>.Entry entry)
        {
            var selections = Observations[entry.Example].Stages!.Selections;
            var refusals = selections.Where(static selection => selection.Refusal is not null).ToList();
            if (refusals.Count > 1)
                return AdditionKind.TwoOrMoreRefusals;
            if (refusals[0].Depth >= 2)
                return AdditionKind.DeepRefusal;
            var published = selections.Where(static selection => selection.Refusal is null).ToList();
            if (published.Any(static selection => selection.Depth == 0 && selection.Origin != "input"))
                return AdditionKind.ModuleBodyAtDepthZero;
            return published.Count > 1 ? AdditionKind.SeveralBodies : AdditionKind.OneBody;
        }

        /// <summary>The per-input counts over <paramref name="files"/>.</summary>
        public Counts Count(IEnumerable<FileEntry> files)
        {
            int count = 0, failed = 0, loaded = 0, deferred = 0, recovery = 0, selected = 0, published = 0, nested = 0, deep = 0;
            int refused = 0, mixed = 0, refusedOnly = 0, branchesSelected = 0, branchesPublished = 0, branchesRefused = 0, untaken = 0;
            var contents = new HashSet<string>(StringComparer.Ordinal);
            foreach (var file in files)
            {
                count++;
                contents.Add(file.Sha256);
                var observation = Observations[file.Sha256];
                if (observation.Failure is not null)
                {
                    failed++;
                    continue;
                }

                if (observation.Stages is not { } stages)
                    continue;
                loaded++;
                untaken += stages.Untaken;
                if (stages.Regions > 0)
                {
                    deferred++;
                    if (!stages.Selectable)
                        recovery++;
                }

                var bodies = stages.Selections.Where(static selection => selection.Refusal is null).ToList();
                var refusals = stages.Selections.Length - bodies.Count;
                branchesSelected += stages.Selections.Length;
                branchesPublished += bodies.Count;
                branchesRefused += refusals;
                selected += stages.Selections.IsEmpty ? 0 : 1;
                published += bodies.Count > 0 ? 1 : 0;
                nested += bodies.Any(static body => body.Depth > 0) ? 1 : 0;
                deep += bodies.Any(static body => body.Depth >= 2) ? 1 : 0;
                refused += refusals > 0 ? 1 : 0;
                mixed += bodies.Count > 0 && refusals > 0 ? 1 : 0;
                refusedOnly += bodies.Count == 0 && refusals > 0 ? 1 : 0;
            }

            return new Counts(
                count, contents.Count, failed, loaded, deferred, recovery, selected, published, nested, deep, refused, mixed,
                refusedOnly, branchesSelected, branchesPublished, branchesRefused, untaken);
        }
    }

    // ── The command ─────────────────────────────────────────────────────────

    /// <summary>
    /// <c>frontend-clause-census --seeds NAME=DIR... [--matched NAME=DIR]... [--repeat NAME=DIR]...</c> reads the named
    /// directories (their files, not subdirectories), observes each distinct content once and prints the census
    /// (<see cref="Print"/>). Every corpus names a seed set; a corpus is labelled by its directory's name, so two corpora
    /// need two names. Exit 0 iff no input failed (an invariant violation or any other exception); a usage error, a missing
    /// directory or an unknown set fails with 2 before anything is read.
    /// </summary>
    internal static int Run(string[] args, TextWriter output, TextWriter error)
    {
        if (!TryParse(args, out var sources, out var problem))
        {
            error.WriteLine(problem);
            error.WriteLine(Usage);
            return 2;
        }

        Census census;
        try
        {
            census = Read(sources);
        }
        catch (Exception exception) when (exception is IOException or UnauthorizedAccessException)
        {
            // Without the bytes, a retained file cannot be classified against its seed set.
            error.WriteLine($"Cannot read census inputs: {exception.Message}");
            return 1;
        }

        Print(census, output);
        return census.Failures == 0 ? 0 : 1;
    }

    internal static bool TryParse(string[] args, out List<Source> sources, out string problem)
    {
        sources = [];
        problem = "";
        if (args.Length < 2)
        {
            problem = "name at least one seed set";
            return false;
        }

        for (var i = 1; i < args.Length; i += 2)
        {
            Role role;
            switch (args[i])
            {
                case "--seeds":
                    role = Role.Seeds;
                    break;
                case "--matched":
                    role = Role.Matched;
                    break;
                case "--repeat":
                    role = Role.Repeat;
                    break;
                default:
                    problem = $"unknown option: {args[i]}";
                    return false;
            }

            if (i + 1 == args.Length)
            {
                problem = $"{args[i]} needs NAME=DIR";
                return false;
            }

            var value = args[i + 1];
            var separator = value.IndexOf('=');
            if (separator <= 0 || separator == value.Length - 1 || value[..separator].Any(char.IsWhiteSpace))
            {
                problem = $"{args[i]} needs NAME=DIR (a name without spaces, then a directory): {value}";
                return false;
            }

            var directory = value[(separator + 1)..];
            if (!Directory.Exists(directory))
            {
                problem = $"no such directory: {directory}";
                return false;
            }

            sources.Add(new Source(role, value[..separator], directory));
        }

        var sets = new HashSet<string>(StringComparer.Ordinal);
        foreach (var seeds in sources.Where(static source => source.Role == Role.Seeds))
        {
            if (!sets.Add(seeds.Set))
            {
                problem = $"two seed sets are named {seeds.Set}";
                return false;
            }
        }

        if (sets.Count == 0)
        {
            problem = "name at least one seed set";
            return false;
        }

        var labels = new HashSet<string>(StringComparer.Ordinal);
        foreach (var corpus in sources.Where(static source => source.Role != Role.Seeds))
        {
            if (!sets.Contains(corpus.Set))
            {
                problem = $"no seed set is named {corpus.Set} (corpus {corpus.Directory})";
                return false;
            }

            if (!labels.Add(corpus.Label))
            {
                problem = $"two corpora are named {corpus.Label}; a corpus is labelled by its directory's name";
                return false;
            }
        }

        return true;
    }

    /// <summary>Reads every named directory in order (each one's files in ordinal order) and observes each distinct content once.</summary>
    internal static Census Read(IReadOnlyList<Source> sources)
    {
        var observations = new Dictionary<string, Observation>(StringComparer.Ordinal);
        var firstPaths = new Dictionary<string, string>(StringComparer.Ordinal);
        var read = new List<(Source Source, List<FileEntry> Files)>();
        foreach (var source in sources)
        {
            var files = new List<FileEntry>();
            foreach (var path in Directory.EnumerateFiles(source.Directory).Order(StringComparer.Ordinal))
            {
                var bytes = File.ReadAllBytes(path);
                var content = Convert.ToHexStringLower(SHA256.HashData(bytes));
                if (firstPaths.TryAdd(content, path))
                    observations.Add(content, Observe(bytes));
                files.Add(new FileEntry(Path.GetFileName(path), content));
            }

            read.Add((source, files));
        }

        var seedSets = read.Where(static entry => entry.Source.Role == Role.Seeds)
            .Select(static entry => new SeedSet(entry.Source.Set, entry.Source.Directory, entry.Files))
            .ToList();
        var seedNames = seedSets.ToDictionary(
            static seeds => seeds.Name,
            static seeds => seeds.Files.GroupBy(static file => file.Sha256, StringComparer.Ordinal)
                .ToDictionary(static same => same.Key, static same => string.Join(", ", same.Select(static file => file.Name)), StringComparer.Ordinal),
            StringComparer.Ordinal);
        var corpora = new List<Corpus>();
        foreach (var (source, files) in read.Where(static entry => entry.Source.Role != Role.Seeds))
        {
            var own = seedNames[source.Set];
            var copies = new List<SeedMatch>();
            var others = new List<SeedMatch>();
            var mutations = new List<FileEntry>();
            foreach (var file in files)
            {
                if (own.TryGetValue(file.Sha256, out var seed))
                {
                    copies.Add(new SeedMatch(file, source.Set, seed));
                    continue;
                }

                mutations.Add(file);
                foreach (var seeds in seedSets.Where(seeds => seeds.Name != source.Set))
                {
                    if (seedNames[seeds.Name].TryGetValue(file.Sha256, out var other))
                        others.Add(new SeedMatch(file, seeds.Name, other));
                }
            }

            corpora.Add(new Corpus(source.Role, source.Set, source.Label, source.Directory, files, copies, others, mutations));
        }

        return new Census(seedSets, corpora, observations, firstPaths);
    }

    private static Observation Observe(byte[] bytes)
    {
        try
        {
            // Decoded as the frontend target decodes its bytes (Program.DecodeSource).
            return new Observation(ModuleClauseFamily.TryObserveStages(Encoding.UTF8.GetString(bytes)), Failure: null);
        }
        catch (Exception exception)
        {
            return new Observation(Stages: null, $"{exception.GetType().Name}: {exception.Message}");
        }
    }

    // ── The report ──────────────────────────────────────────────────────────

    /// <summary>
    /// Prints the census: the seed sets, the corpora, the means of each set's matched starts, what each group's mutations
    /// reached (shapes, refusals and outcomes against the seeds), every addition by kind, every shape against the seeds,
    /// and each repeat's overlap with the matched starts. Tables are tab-separated; the last line is the summary.
    /// </summary>
    internal static void Print(Census census, TextWriter output)
    {
        output.WriteLine("Counts are file occurrences; \"distinct\" counts contents (SHA-256). A shape is the sorted multiset of the");
        output.WriteLine("places (depth origin) stage 9 published in one input; an outcome adds its refusals (depth origin code) in");
        output.WriteLine("selection order. Branches: selected/published/refused/untaken.");
        output.WriteLine();
        PrintSeedSets(census, output);
        if (census.Corpora.Count > 0)
        {
            PrintCorpora(census, output);
            PrintMatchedMeans(census, output);
            foreach (var group in census.Groups)
                PrintGroup(census, group, output);
            PrintAdditions(census, output);
        }

        PrintShapes(census, output);
        PrintOverlap(census, output);
        foreach (var (content, observation) in census.Observations)
        {
            if (observation.Failure is not null)
                output.WriteLine($"FAIL {census.FirstPaths[content]}: {observation.Failure}");
        }

        var matched = census.Corpora.Count(static corpus => corpus.Role == Role.Matched);
        output.WriteLine(
            $"frontend-clause-census: {census.SeedSets.Count} seed set(s), {matched} matched and {census.Corpora.Count - matched} repeat corpus(es); " +
            $"{census.Files} file(s), {census.Observations.Count} distinct content(s) observed once each, {census.Failures} failure(s).");
    }

    private static void PrintSeedSets(Census census, TextWriter output)
    {
        output.WriteLine("Initial seeds: every file of each seed set.");
        output.WriteLine("set\tfiles\tdistinct\tfailed\tload\tdeferred\trecovery\tselected\tpublished\tnested\tdepth2+\trefused\tmixed\trefused-only\tbranches\tshapes\tmixed outcomes");
        foreach (var seeds in census.SeedSets)
        {
            var counts = census.Count(seeds.Files);
            output.WriteLine($"{seeds.Name}\t{CountColumns(counts)}\t{census.SeedShapes(seeds.Name).Count}\t{census.SeedOutcomes(seeds.Name).Count}");
        }

        output.WriteLine();
    }

    private static void PrintCorpora(Census census, TextWriter output)
    {
        output.WriteLine("Retained files: a seed copy has the bytes of a seed of the corpus's own set and is left out; every other file is a mutation.");
        output.WriteLine("corpus\tset\trole\tfiles\tseed copies\tmutations\tdistinct\tfailed\tload\tdeferred\trecovery\tselected\tpublished\tnested\tdepth2+\trefused\tmixed\trefused-only\tbranches");
        foreach (var corpus in census.Corpora)
        {
            var counts = census.Count(corpus.Mutations);
            output.WriteLine($"{corpus.Label}\t{corpus.Set}\t{RoleName(corpus.Role)}\t{corpus.Files.Count}\t{corpus.SeedCopies.Count}\t{CountColumns(counts)}");
        }

        foreach (var corpus in census.Corpora)
        {
            foreach (var copy in corpus.SeedCopies)
                output.WriteLine($"seed copy: {corpus.Label}/{copy.File.Name} has the bytes of {copy.Set} seed {copy.Seed}; left out");
            foreach (var other in corpus.OtherSeeds)
                output.WriteLine($"other set's seed: {corpus.Label}/{other.File.Name} has the bytes of {other.Set} seed {other.Seed}; kept as a mutation");
        }

        output.WriteLine();
    }

    private static void PrintMatchedMeans(Census census, TextWriter output)
    {
        var groups = census.Groups.Where(static group => group.Role == Role.Matched).ToList();
        if (groups.Count == 0)
            return;

        output.WriteLine("Matched starts: mean (min to max) of the per-corpus mutation counts; repeats left out.");
        output.WriteLine("count\t" + string.Join("\t", groups.Select(static group => $"{group.Set} ({group.Corpora.Count})")));
        var perCorpus = groups.Select(group => group.Corpora.Select(corpus => census.Count(corpus.Mutations)).ToList()).ToList();
        (string Name, Func<Counts, int> Read)[] rows =
        [
            ("mutations", static counts => counts.Files),
            ("failed", static counts => counts.Failed),
            ("load", static counts => counts.Loaded),
            ("deferred", static counts => counts.Deferred),
            ("recovery", static counts => counts.Recovery),
            ("selected", static counts => counts.Selected),
            ("published", static counts => counts.Published),
            ("nested", static counts => counts.Nested),
            ("depth2+", static counts => counts.Deep),
            ("refused", static counts => counts.Refused),
            ("mixed", static counts => counts.Mixed),
            ("refused-only", static counts => counts.RefusedOnly),
            ("branches selected", static counts => counts.BranchesSelected),
            ("branches published", static counts => counts.BranchesPublished),
            ("branches refused", static counts => counts.BranchesRefused),
            ("branches untaken", static counts => counts.BranchesUntaken),
        ];
        foreach (var (name, read) in rows)
        {
            output.WriteLine(name + "\t" + string.Join("\t", perCorpus.Select(counts =>
            {
                var values = counts.Select(read).ToList();
                return $"{Mean(values)} ({values.Min()} to {values.Max()})";
            })));
        }

        foreach (var group in groups)
        {
            var pooled = census.Count(group.Corpora.SelectMany(static corpus => corpus.Mutations));
            output.WriteLine(
                $"{group.Set} matched, pooled: {pooled.Files} mutation(s) ({pooled.Distinct} distinct); {pooled.Deferred} with deferred branches, " +
                $"{pooled.Recovery} of them ({Percent(pooled.Recovery, pooled.Deferred)}) in a recovery tree.");
        }

        output.WriteLine();
    }

    private static void PrintGroup(Census census, Group group, TextWriter output)
    {
        var set = group.Set;
        var own = census.SeedShapes(set);
        var all = census.AllSeedShapes;
        var ownOutcomes = census.SeedOutcomes(set);
        var ownShapes = census.OwnShapes(set);
        output.WriteLine($"{group.Name} ({string.Join(", ", group.Corpora.Select(static corpus => corpus.Label))}): input occurrences, distinct contents in parentheses.");

        var pure = group.Pure.Entries;
        output.WriteLine(
            $"  published without a refusal: {group.Pure.Occurrences} ({group.Pure.Distinct}) input(s) in {pure.Count} shape(s); " +
            $"outside {set}'s seed shapes: {Describe(pure.Where(entry => !own.Contains(entry.Key)), "shape")}; " +
            $"outside every set's: {Describe(pure.Where(entry => !all.Contains(entry.Key)), "shape")}; " +
            $"{set}'s own shapes: {Describe(pure.Where(entry => ownShapes.Contains(entry.Key)), "shape")}");
        output.WriteLine(
            $"  refused without publishing: {group.RefusedOnly.Occurrences} ({group.RefusedOnly.Distinct}) input(s) in {group.RefusedOnly.Entries.Count} outcome(s)");

        var mixed = group.Mixed.Entries;
        var additions = census.Additions(group).ToList();
        output.WriteLine(
            $"  published and refused: {group.Mixed.Occurrences} ({group.Mixed.Distinct}) input(s) in {mixed.Count} outcome(s); " +
            $"outside {set}'s seed outcomes: {Describe(mixed.Where(entry => !ownOutcomes.Contains(entry.Key)), "outcome")}; " +
            $"outside every set's (additions): {Describe(additions, "outcome")}");
        output.WriteLine(
            $"  their published parts outside {set}'s seed shapes: {Describe(mixed.Where(entry => !own.Contains(entry.Key.Shape)), "outcome")}; " +
            $"outside every set's: {Describe(mixed.Where(entry => !all.Contains(entry.Key.Shape)), "outcome")}");
        output.WriteLine($"  {set}'s seed outcomes reached again: {ownOutcomes.Count(mixed.ContainsKey)} of {ownOutcomes.Count}");

        var published = pure.Keys.Concat(mixed.Keys.Select(static outcome => outcome.Shape)).ToHashSet(StringComparer.Ordinal);
        var missed = own.Where(shape => !published.Contains(shape)).Order(StringComparer.Ordinal).ToList();
        output.WriteLine($"  {set}'s seed shapes no input here published, with or without a refusal: {missed.Count} of {own.Count}{ShapeList(missed)}");
        var ownMissed = ownShapes.Where(shape => !published.Contains(shape)).Order(StringComparer.Ordinal).ToList();
        output.WriteLine(
            $"  {set}'s own shapes (no other set's seeds publish them): {ownShapes.Count}; published here: {ownShapes.Count - ownMissed.Count}, by " +
            $"{pure.Where(entry => ownShapes.Contains(entry.Key)).Sum(static entry => entry.Value.Occurrences)} input(s) without and " +
            $"{mixed.Where(entry => ownShapes.Contains(entry.Key.Shape)).Sum(static entry => entry.Value.Occurrences)} with a refusal; " +
            $"not published: {ownMissed.Count}{ShapeList(ownMissed)}");

        foreach (var (label, outcomes) in new[] { ("mixed", mixed), ("refused-only", group.RefusedOnly.Entries) })
        {
            var unsorted = outcomes.Where(static entry => entry.Key.Sorted != entry.Key).Sum(static entry => entry.Value.Occurrences);
            var merged = outcomes.Count - outcomes.Keys.Select(static outcome => outcome.Sorted).Distinct().Count();
            output.WriteLine($"  {label} refusal order: {unsorted} input(s) list their refusals out of sorted order; sorting them would merge {merged} outcome(s)");
        }

        if (group.Role == Role.Repeat && census.Groups.FirstOrDefault(other => other.Set == set && other.Role == Role.Matched) is { } matched)
        {
            var matchedAdditions = census.Additions(matched).Select(static entry => entry.Key).ToHashSet();
            output.WriteLine(
                $"  against {set}'s matched starts: additions they also reached: {additions.Count(entry => matchedAdditions.Contains(entry.Key))} of {additions.Count}; " +
                $"published-and-refused outcomes they did not reach: {Describe(mixed.Where(entry => !matched.Mixed.Entries.ContainsKey(entry.Key)), "outcome")}; " +
                $"shapes they did not publish without a refusal: {Describe(pure.Where(entry => !matched.Pure.Entries.ContainsKey(entry.Key)), "shape")}");
        }

        output.WriteLine();
    }

    private static void PrintAdditions(Census census, TextWriter output)
    {
        foreach (var group in census.Groups)
        {
            var additions = census.Additions(group).ToList();
            var matchedGroup = census.Groups.FirstOrDefault(other => other.Set == group.Set && other.Role == Role.Matched);
            var repeatGroup = census.Groups.FirstOrDefault(other => other.Set == group.Set && other.Role == Role.Repeat);
            if (group.Role == Role.Repeat && matchedGroup is not null)
                additions = additions.Where(entry => !matchedGroup.Mixed.Entries.ContainsKey(entry.Key)).ToList();
            if (additions.Count == 0)
                continue;

            var rows = additions.Select(entry => (Kind: census.KindOf(entry.Value), entry.Key, entry.Value))
                .OrderBy(static row => row.Kind)
                .ThenBy(static row => row.Key.Shape, StringComparer.Ordinal)
                .ThenBy(static row => row.Key.Refusals, StringComparer.Ordinal)
                .ToList();
            output.WriteLine(group.Role == Role.Repeat && matchedGroup is not null
                ? $"Additions of {group.Name} that the matched starts did not reach:"
                : $"Additions of {group.Name}: outcomes that published and refused and that no set's seeds reach.");
            output.WriteLine("kind\toutcome\tinputs\tdistinct\tcorpora\talso in the repeats\tfirst content");
            foreach (var (kind, outcome, entry) in rows)
            {
                var repeated = group.Role == Role.Matched && repeatGroup is not null && repeatGroup.Mixed.Entries.ContainsKey(outcome) ? "yes" : "-";
                output.WriteLine($"{KindName(kind)}\t{outcome}\t{entry.Occurrences}\t{entry.Contents.Count}\t{string.Join(" ", entry.Corpora)}\t{repeated}\t{entry.Example[..12]}");
            }

            output.WriteLine(
                $"{group.Name} additions by kind: " + string.Join("; ", rows.GroupBy(static row => row.Kind)
                    .Select(static kind => $"{KindName(kind.Key)}: {kind.Count()} outcome(s) in {kind.Sum(static row => row.Value.Occurrences)} input(s)")));
            output.WriteLine();
        }
    }

    private static void PrintShapes(Census census, TextWriter output)
    {
        var shapes = new SortedSet<string>(StringComparer.Ordinal);
        foreach (var seeds in census.SeedSets)
            shapes.UnionWith(census.SeedShapes(seeds.Name));
        foreach (var group in census.Groups)
        {
            shapes.UnionWith(group.Pure.Entries.Keys);
            shapes.UnionWith(group.Mixed.Entries.Keys.Select(static outcome => outcome.Shape));
        }

        if (shapes.Count == 0)
            return;

        output.WriteLine("Publication shapes: the seed sets that publish each (how many seeds, with or without a refusal), then each group's inputs without/with a refusal.");
        output.WriteLine("shape\tseeds\t" + string.Join("\t", census.Groups.Select(static group => group.Name)));
        foreach (var shape in shapes)
        {
            var seeds = census.SeedSets
                .Select(seeds => (seeds.Name, Count: seeds.Files.Count(file => census.StagesOf(file) is { } stages && ModuleClauseFamily.Join(stages.Published) == shape)))
                .Where(static entry => entry.Count > 0)
                .Select(static entry => $"{entry.Name}:{entry.Count}");
            var groups = census.Groups.Select(group =>
                $"{(group.Pure.Entries.TryGetValue(shape, out var pure) ? pure.Occurrences : 0)}/" +
                $"{group.Mixed.Entries.Where(entry => entry.Key.Shape == shape).Sum(static entry => entry.Value.Occurrences)}");
            output.WriteLine($"[{shape}]\t{Or(string.Join(" ", seeds), "-")}\t{string.Join("\t", groups)}");
        }

        output.WriteLine();
    }

    private static void PrintOverlap(Census census, TextWriter output)
    {
        var repeats = census.Corpora.Where(static corpus => corpus.Role == Role.Repeat).ToList();
        if (repeats.Count == 0)
            return;

        output.WriteLine("Repeat overlap: distinct mutation contents shared with each matched start of the same set, over their union (Jaccard).");
        foreach (var repeat in repeats)
        {
            var contents = repeat.Mutations.Select(static file => file.Sha256).ToHashSet(StringComparer.Ordinal);
            var overlaps = census.Corpora.Where(corpus => corpus.Role == Role.Matched && corpus.Set == repeat.Set).Select(corpus =>
            {
                var other = corpus.Mutations.Select(static file => file.Sha256).ToHashSet(StringComparer.Ordinal);
                var shared = contents.Count(other.Contains);
                return $"{corpus.Label} {Percent(shared, contents.Union(other).Count())} ({shared} shared)";
            });
            output.WriteLine($"{repeat.Label}\t{Or(string.Join("\t", overlaps), "no matched start")}");
        }

        output.WriteLine();
    }

    // ── Formatting ──────────────────────────────────────────────────────────

    private static string CountColumns(Counts counts)
        => string.Join("\t", new[]
        {
            counts.Files, counts.Distinct, counts.Failed, counts.Loaded, counts.Deferred, counts.Recovery, counts.Selected,
            counts.Published, counts.Nested, counts.Deep, counts.Refused, counts.Mixed, counts.RefusedOnly,
        }.Select(Number)) + $"\t{counts.BranchesSelected}/{counts.BranchesPublished}/{counts.BranchesRefused}/{counts.BranchesUntaken}";

    // "N shape(s) in M (D) input(s)": keys, then their occurrences and distinct contents.
    private static string Describe<TKey>(IEnumerable<KeyValuePair<TKey, Tally<TKey>.Entry>> entries, string noun)
        where TKey : notnull
    {
        var list = entries.ToList();
        return $"{list.Count} {noun}(s) in {list.Sum(static entry => entry.Value.Occurrences)} ({list.Sum(static entry => entry.Value.Contents.Count)}) input(s)";
    }

    private static string ShapeList(IReadOnlyList<string> shapes)
        => shapes.Count == 0 ? "" : ": " + string.Join(", ", shapes.Select(static shape => $"[{shape}]"));

    private static string KindName(AdditionKind kind) => kind switch
    {
        AdditionKind.TwoOrMoreRefusals => "two or more refusals",
        AdditionKind.DeepRefusal => "one refusal at depth 2 or more",
        AdditionKind.ModuleBodyAtDepthZero => "one refusal beside a module's depth-0 body",
        AdditionKind.SeveralBodies => "one refusal beside several bodies",
        AdditionKind.OneBody => "one refusal beside one input body",
        _ => throw new ArgumentOutOfRangeException(nameof(kind), kind, null),
    };

    private static string RoleName(Role role) => role switch
    {
        Role.Seeds => "seeds",
        Role.Matched => "matched",
        Role.Repeat => "repeat",
        _ => throw new ArgumentOutOfRangeException(nameof(role), role, null),
    };

    private static string Number(int value) => value.ToString(CultureInfo.InvariantCulture);

    private static string Mean(IReadOnlyCollection<int> values)
        => (values.Sum() / (double)values.Count).ToString("0.0", CultureInfo.InvariantCulture);

    private static string Percent(int part, int whole)
        => whole == 0 ? "-" : (100.0 * part / whole).ToString("0.0", CultureInfo.InvariantCulture) + "%";

    private static string Or(string text, string empty) => text.Length == 0 ? empty : text;

    private static IEnumerable<string> Split(string joined) => joined.Length == 0 ? [] : joined.Split(", ");
}
