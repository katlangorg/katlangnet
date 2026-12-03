using System.Text;
using KatLang.ParserFuzz;

namespace KatLang.Tests;

using Family = ModuleClauseFamily;
using Role = ModuleClauseCensus.Role;

/// <summary>
/// THE MODULE CLAUSE CENSUS (<see cref="ModuleClauseCensus"/>; <c>dotnet/fuzz/README.md</c>, Module clause family; harness
/// only, no production or Lean rule): <c>frontend-clause-census</c> counts what stages 8 and 9 reach over seed sets and the
/// corpora campaigns retained from them, with the observation of <c>frontend-clause-observe</c>.
///
/// <para>Small directories of family sources pin the counting rules: a repeated file is one more occurrence of one
/// content, a file with the bytes of a seed of the corpus's own set is a seed copy and no mutation, and a repeat stays out
/// of the matched starts; an outcome that published and refused is an addition only when no named set's seeds reach it;
/// and refusals keep their depth, origin and code together in selection order, so reversed refusals are two outcomes. The
/// family itself, as a seed set, is counted as its constructed outcomes say.</para>
///
/// <para>What the suite cannot show: the counts of the 2026-12-03 campaigns. Their saved corpora are ignored artifacts; the
/// README (Module clause family) records the census of them.</para>
/// </summary>
public sealed class ModuleClauseCensusTests
{
    private const string Served = "https://katlang.org/fuzz/";

    private static string Source(string id) => Family.Cases.Single(clause => clause.Id == id).Source;

    private static string[] Lines(StringWriter writer)
        => [.. writer.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(static line => line.TrimEnd('\r'))];

    private static string[] Split(string joined) => joined.Length == 0 ? [] : joined.Split(", ");

    private static string ReplaceOnce(string text, string old, string replacement)
    {
        var at = text.IndexOf(old, StringComparison.Ordinal);
        Assert.True(at >= 0 && text.IndexOf(old, at + 1, StringComparison.Ordinal) < 0, $"expected one '{old}'");
        return text[..at] + replacement + text[(at + old.Length)..];
    }

    private static (int Exit, string[] Lines, string Error) Run(params string[] args)
    {
        var output = new StringWriter();
        var error = new StringWriter();
        var exit = ModuleClauseCensus.Run(["frontend-clause-census", .. args], output, error);
        return (exit, Lines(output), error.ToString());
    }

    /// <summary>Directories of named files under one temporary root, deleted afterwards.</summary>
    private sealed class Fixture : IDisposable
    {
        private readonly string _root = Path.Combine(Path.GetTempPath(), "katlang-module-clause-census-" + Guid.NewGuid().ToString("N"));

        public string Directory(string name, params (string Name, string Text)[] files)
        {
            var directory = Path.Combine(_root, name);
            System.IO.Directory.CreateDirectory(directory);
            foreach (var (file, text) in files)
                File.WriteAllBytes(Path.Combine(directory, file), Encoding.UTF8.GetBytes(text));
            return directory;
        }

        public void Dispose()
        {
            if (System.IO.Directory.Exists(_root))
                System.IO.Directory.Delete(_root, recursive: true);
        }
    }

    /// <summary>
    /// A REPEATED FILE. Two seed files with the same bytes are two seeds and one content. A corpus file with the bytes of
    /// a seed of its own set is a seed copy, named by the seeds it repeats and counted nowhere else. A mutation retained
    /// twice in one corpus and once in another is three input occurrences of one content in the matched starts, and the
    /// repeat's copy of it is counted apart from them, in the repeat's overlap with each matched start.
    /// </summary>
    [Fact]
    public void ARepeatedFile_IsOneMoreOccurrenceOfOneContent_ASeedCopyIsNoMutation_AndTheRepeatStaysApart()
    {
        using var fixture = new Fixture();
        var leaf = Source("mcf/single/leaf/none");
        var nested = Source("mcf/single/input/all");
        var mutant = Source("mcf/alternating/leaf/own");
        var other = Source("mcf/single/module/own");
        var seeds = fixture.Directory("S", ("leaf", leaf), ("leaf-copy", leaf), ("nested", nested));
        var first = fixture.Directory("S-1", ("a", leaf), ("b", mutant), ("c", mutant));
        var second = fixture.Directory("S-2", ("d", mutant));
        var repeat = fixture.Directory("S-1r", ("e", mutant), ("f", other));

        var census = ModuleClauseCensus.Read(
        [
            new(Role.Seeds, "S", seeds), new(Role.Matched, "S", first), new(Role.Matched, "S", second), new(Role.Repeat, "S", repeat),
        ]);
        Assert.Equal(9, census.Files);
        Assert.Equal(4, census.Observations.Count);
        var seedCounts = census.Count(census.SeedSets.Single().Files);
        Assert.Equal((3, 2, 3, 3), (seedCounts.Files, seedCounts.Distinct, seedCounts.Loaded, seedCounts.Published));

        var corpus = census.Corpora[0];
        Assert.Equal(("S-1", 3), (corpus.Label, corpus.Files.Count));
        var copy = Assert.Single(corpus.SeedCopies);
        Assert.Equal(("a", "S", "leaf, leaf-copy"), (copy.File.Name, copy.Set, copy.Seed));
        Assert.Equal(["b", "c"], corpus.Mutations.Select(static file => file.Name));
        var counts = census.Count(corpus.Mutations);
        Assert.Equal((2, 1, 2, 2), (counts.Files, counts.Distinct, counts.Loaded, counts.Published));

        var matched = census.Groups.Single(static group => group.Role == Role.Matched);
        var shape = Assert.Single(matched.Pure.Entries);
        Assert.Equal("0 input, 0 input", shape.Key);
        Assert.Equal((3, 1), (shape.Value.Occurrences, shape.Value.Contents.Count));
        Assert.Equal(["S-1", "S-2"], shape.Value.Corpora);
        var repeated = census.Groups.Single(static group => group.Role == Role.Repeat);
        Assert.Equal(["0 input, 0 input", "0 input, 1 d.kat"], repeated.Pure.Entries.Keys.Order(StringComparer.Ordinal));
        Assert.Equal((2, 2), (repeated.Pure.Occurrences, repeated.Pure.Distinct));

        var (exit, lines, error) = Run("--seeds", "S=" + seeds, "--matched", "S=" + first, "--matched", "S=" + second, "--repeat", "S=" + repeat);
        Assert.Equal(0, exit);
        Assert.Empty(error);
        Assert.Contains("seed copy: S-1/a has the bytes of S seed leaf, leaf-copy; left out", lines);
        Assert.Contains("S matched, pooled: 3 mutation(s) (1 distinct); 3 with deferred branches, 0 of them (0.0%) in a recovery tree.", lines);
        Assert.Contains(
            "  published without a refusal: 3 (1) input(s) in 1 shape(s); outside S's seed shapes: 1 shape(s) in 3 (1) input(s); " +
            "outside every set's: 1 shape(s) in 3 (1) input(s); S's own shapes: 0 shape(s) in 0 (0) input(s)",
            lines);
        Assert.Contains("S-1r\tS-1 50.0% (1 shared)\tS-2 50.0% (1 shared)", lines);
        Assert.Equal(
            "frontend-clause-census: 1 seed set(s), 2 matched and 1 repeat corpus(es); 9 file(s), 4 distinct content(s) observed once each, 0 failure(s).",
            lines[^1]);
    }

    /// <summary>
    /// A MIXED OUTCOME: an input that published one body and had another selection refused. Both mutations here are
    /// outcomes P's seeds do not reach, but one of them is a seed of G, so only the other is an addition, of the kind that
    /// pairs a code with a place beside one input body. The file with G's seed bytes stays a mutation of P's corpus and is
    /// reported; the file with P's seed bytes is a seed copy.
    /// </summary>
    [Fact]
    public void AMixedOutcome_IsAnAdditionOnlyWhenNoSetsSeedsReachIt()
    {
        using var fixture = new Fixture();
        var leaf = Source("mcf/single/leaf/none");
        var nestedMissing = Source("mcf/mixed/nested/missing-module");
        var siblingUndeclared = Source("mcf/mixed/sibling/undeclared");
        var p = fixture.Directory("P", ("leaf", leaf));
        var g = fixture.Directory("G", ("nested-missing", nestedMissing));
        var run = fixture.Directory("P-1", ("m", nestedMissing), ("n", siblingUndeclared), ("o", leaf));

        var census = ModuleClauseCensus.Read([new(Role.Seeds, "P", p), new(Role.Seeds, "G", g), new(Role.Matched, "P", run)]);
        Assert.Empty(census.SeedOutcomes("P"));
        Assert.Equal(["published [0 input]; refused [1 input LoadFetchFailed]"], census.SeedOutcomes("G").Select(static outcome => outcome.ToString()));
        var corpus = Assert.Single(census.Corpora);
        Assert.Equal("o", Assert.Single(corpus.SeedCopies).File.Name);
        var otherSeed = Assert.Single(corpus.OtherSeeds);
        Assert.Equal(("m", "G", "nested-missing"), (otherSeed.File.Name, otherSeed.Set, otherSeed.Seed));

        var group = Assert.Single(census.Groups);
        Assert.Equal((2, 2), (group.Mixed.Occurrences, group.Mixed.Entries.Count));
        var addition = Assert.Single(census.Additions(group));
        Assert.Equal("published [0 input]; refused [0 input UndeclaredIdentifier]", addition.Key.ToString());
        Assert.Equal(ModuleClauseCensus.AdditionKind.OneBody, census.KindOf(addition.Value));

        var (exit, lines, _) = Run("--seeds", "P=" + p, "--seeds", "G=" + g, "--matched", "P=" + run);
        Assert.Equal(0, exit);
        Assert.Contains("other set's seed: P-1/m has the bytes of G seed nested-missing; kept as a mutation", lines);
        Assert.Contains(
            "  published and refused: 2 (2) input(s) in 2 outcome(s); outside P's seed outcomes: 2 outcome(s) in 2 (2) input(s); " +
            "outside every set's (additions): 1 outcome(s) in 1 (1) input(s)",
            lines);
        Assert.Contains(
            $"one refusal beside one input body\tpublished [0 input]; refused [0 input UndeclaredIdentifier]\t1\t1\tP-1\t-\t{addition.Value.Example[..12]}",
            lines);
        Assert.Contains("P matched additions by kind: one refusal beside one input body: 1 outcome(s) in 1 input(s)", lines);
    }

    // The alternating family of mcf/alternating/input/none with its first depth-0 branch and its nested branch opening
    // the given URLs: the first refused at depth 0, the second at depth 1.
    private static string AcrossDepths(string depthZero, string depthOne)
    {
        var source = ReplaceOnce(Source("mcf/alternating/input/none"), $"F(0) = {{\n  open '{Served}a.kat'", $"F(0) = {{\n  open '{depthZero}'");
        return ReplaceOnce(source, $"open '{Served}f.kat'", $"open '{depthOne}'");
    }

    // Five load-bearing depth-0 branches: stage 9 selects the first, third and fifth, so the first two selections are
    // refused by the given URLs, in this order, and the fifth publishes.
    private static string AtDepthZero(string first, string second) => $$"""
        F(0) = {
          open '{{first}}'
          A
        }
        F(1) = {
          open '{{Served}}n.kat'
          N(1)
        }
        F(2) = {
          open '{{second}}'
          A
        }
        F(3) = {
          open '{{Served}}n.kat'
          N(3)
        }
        F(k) = {
          open '{{Served}}a.kat'
          V = A
          V
        }
        F(0) + F(2)

        """.ReplaceLineEndings("\n");

    /// <summary>
    /// REVERSED REFUSALS. Two inputs refused with LoadFetchFailed and InvalidLoadUrl at depths 0 and 1, the codes swapped
    /// between the depths, are two outcomes: the campaigns' <c>0c63ae3b8ba1</c> and <c>6e612a47074a</c>. Keying the codes
    /// apart from their places (sorted places, then the set of codes) merges them, which is how an earlier count lost one
    /// of the 31 additions. Two inputs refused at depth 0 with the same two codes in the other selection order are two
    /// outcomes too; <c>frontend-clause-observe</c>'s sorted list shows them alike, and the census reports that sorting
    /// would merge them.
    /// </summary>
    [Fact]
    public void ReversedRefusals_AreTwoOutcomes()
    {
        var invalid = "http://katlang.org/fuzz/a.kat";
        var missing = Served + "missing-a.kat";
        var acrossFetchFirst = AcrossDepths(missing, "http://katlang.org/fuzz/f.kat");
        var acrossInvalidFirst = AcrossDepths(invalid, Served + "missing-f.kat");
        var atZeroInvalidFirst = AtDepthZero(invalid, missing);
        var atZeroFetchFirst = AtDepthZero(missing, invalid);
        // Refuse the last branch as well. The same reversal now occurs without any publication.
        string RefuseLast(string source) => ReplaceOnce(source, $"open '{Served}a.kat'", $"open '{missing}'");

        using var fixture = new Fixture();
        var seeds = fixture.Directory("S", ("leaf", Source("mcf/single/leaf/none")));
        var run = fixture.Directory("S-1",
            ("across-fetch-first", acrossFetchFirst), ("across-invalid-first", acrossInvalidFirst),
            ("zero-fetch-first", atZeroFetchFirst), ("zero-invalid-first", atZeroInvalidFirst),
            ("only-fetch-first", RefuseLast(atZeroFetchFirst)), ("only-invalid-first", RefuseLast(atZeroInvalidFirst)));
        var census = ModuleClauseCensus.Read([new(Role.Seeds, "S", seeds), new(Role.Matched, "S", run)]);

        var group = Assert.Single(census.Groups);
        Assert.Equal(
            [
                "published [0 input]; refused [0 input InvalidLoadUrl, 0 input LoadFetchFailed]",
                "published [0 input]; refused [0 input InvalidLoadUrl, 1 input LoadFetchFailed]",
                "published [0 input]; refused [0 input LoadFetchFailed, 0 input InvalidLoadUrl]",
                "published [0 input]; refused [0 input LoadFetchFailed, 1 input InvalidLoadUrl]",
            ],
            group.Mixed.Entries.Keys.Select(static outcome => outcome.ToString()).Order(StringComparer.Ordinal));
        Assert.Equal(4, census.Additions(group).Count());
        Assert.All(census.Additions(group), entry => Assert.Equal(ModuleClauseCensus.AdditionKind.TwoOrMoreRefusals, census.KindOf(entry.Value)));

        // The earlier key: sorted places and the set of codes, which cannot tell the two inputs across the depths apart.
        static (string, string) Decoupled(string source)
        {
            var refused = Split(Family.TryObserve(source, evaluate: false)!.Refused);
            return (string.Join(", ", refused.Select(static entry => entry[..entry.LastIndexOf(' ')]).Order(StringComparer.Ordinal)),
                string.Join(",", refused.Select(static entry => entry[(entry.LastIndexOf(' ') + 1)..]).Distinct().Order(StringComparer.Ordinal)));
        }

        Assert.Equal(Decoupled(acrossFetchFirst), Decoupled(acrossInvalidFirst));
        Assert.Equal(("0 input, 1 input", "InvalidLoadUrl,LoadFetchFailed"), Decoupled(acrossFetchFirst));
        Assert.Equal("0 input InvalidLoadUrl, 0 input LoadFetchFailed", Family.TryObserve(atZeroFetchFirst, evaluate: false)!.Refused);
        Assert.Equal("0 input InvalidLoadUrl, 0 input LoadFetchFailed", Family.TryObserve(atZeroInvalidFirst, evaluate: false)!.Refused);

        var (exit, lines, _) = Run("--seeds", "S=" + seeds, "--matched", "S=" + run);
        Assert.Equal(0, exit);
        Assert.Equal(2, group.RefusedOnly.Entries.Count);
        Assert.Contains("  mixed refusal order: 1 input(s) list their refusals out of sorted order; sorting them would merge 1 outcome(s)", lines);
        Assert.Contains("  refused-only refusal order: 1 input(s) list their refusals out of sorted order; sorting them would merge 1 outcome(s)", lines);
        Assert.Contains("S matched additions by kind: two or more refusals: 4 outcome(s) in 4 input(s)", lines);
    }

    /// <summary>
    /// The family as a seed set: the census counts each case as its constructed outcome says (published bodies, nesting,
    /// refusals, branches and untaken regions), finds its 17 publication shapes and its six mixed outcomes, and reads
    /// nothing else into the set.
    /// </summary>
    [Fact]
    public void TheFamilyAsASeedSet_IsCountedAsItsConstructedOutcomesSay()
    {
        using var fixture = new Fixture();
        var directory = fixture.Directory("family", [.. Family.Cases.Select(static clause => (Family.FileName(clause.Id), clause.Source))]);
        var expected = Family.Cases.Select(static clause => clause.Expected).ToList();
        var published = expected.Select(static outcome => Split(outcome.Published)).ToList();
        var refused = expected.Select(static outcome => Split(outcome.Refused)).ToList();
        var nested = published.Count(static places => places.Any(static place => !place.StartsWith("0 ", StringComparison.Ordinal)));
        var deep = published.Count(static places => places.Any(static place => place[0] >= '2'));
        var branches = $"{published.Sum(static places => places.Length) + refused.Sum(static codes => codes.Length)}/" +
            $"{published.Sum(static places => places.Length)}/{refused.Sum(static codes => codes.Length)}/{expected.Sum(static outcome => outcome.Untaken)}";
        var shapes = expected.Select(static outcome => outcome.Published).Distinct().Count();
        Assert.Equal(17, shapes);

        var (exit, lines, error) = Run("--seeds", "F=" + directory);
        Assert.Equal(0, exit);
        Assert.Empty(error);
        Assert.Contains($"F\t25\t25\t0\t25\t25\t0\t25\t25\t{nested}\t{deep}\t6\t6\t0\t{branches}\t{shapes}\t6", lines);
        Assert.Equal(
            "frontend-clause-census: 1 seed set(s), 0 matched and 0 repeat corpus(es); 25 file(s), 25 distinct content(s) observed once each, 0 failure(s).",
            lines[^1]);
    }

    /// <summary>
    /// Usage: at least one seed set; every corpus names one; NAME=DIR with an existing directory; distinct seed set names
    /// and corpus directory names. Each failure prints its reason and the usage and exits 2 before anything is read.
    /// </summary>
    [Fact]
    public void TheCommand_RejectsAMalformedOrAmbiguousCall_BeforeReadingAnything()
    {
        using var fixture = new Fixture();
        var seeds = fixture.Directory("S", ("leaf", Source("mcf/single/leaf/none")));
        var corpus = fixture.Directory("S-1");
        var sameName = fixture.Directory(Path.Combine("elsewhere", "S-1"));
        var missing = Path.Combine(seeds, "missing");
        (string[] Args, string Problem)[] calls =
        [
            ([], "name at least one seed set"),
            (["--matched", "S=" + corpus], "name at least one seed set"),
            (["--seeds"], "--seeds needs NAME=DIR"),
            (["--seeds", seeds], $"--seeds needs NAME=DIR (a name without spaces, then a directory): {seeds}"),
            (["--seeds", "S=" + seeds, "--corpus", "S=" + corpus], "unknown option: --corpus"),
            (["--seeds", "S=" + missing], $"no such directory: {missing}"),
            (["--seeds", "S=" + seeds, "--seeds", "S=" + corpus], "two seed sets are named S"),
            (["--seeds", "S=" + seeds, "--matched", "T=" + corpus], $"no seed set is named T (corpus {corpus})"),
            (["--seeds", "S=" + seeds, "--matched", "S=" + corpus, "--repeat", "S=" + sameName], "two corpora are named S-1; a corpus is labelled by its directory's name"),
        ];
        foreach (var (args, problem) in calls)
        {
            var (exit, lines, error) = Run(args);
            Assert.Equal(2, exit);
            Assert.Empty(lines);
            Assert.Equal([problem, ModuleClauseCensus.Usage], error.Split('\n', StringSplitOptions.RemoveEmptyEntries).Select(static line => line.TrimEnd('\r')));
        }
    }
}
