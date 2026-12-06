using System.Diagnostics;
using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;

namespace KatLang.Tests.Infrastructure;

/// <summary>
/// The case labels of the Lean-model mutation runner (<c>scripts/run-lean-model-mutants.ps1</c>): a guard belongs
/// to the case of the program it observes, and a catalog entry's <c>RequiredKillers</c> may name only such a case
/// (docs/design/lean-model-mutation-campaign-2026-12.md, sections 11 and 15).
///
/// <para>Each test runs the runner itself, copied byte for byte, the way the workflows do
/// (<c>pwsh -NoProfile -File</c>), over a scratch repository root: a fixture model, a scratch catalog and one
/// host-parent corpus, either the header forms of the generator (<see cref="RepresentativeCorpus"/>) or the
/// committed <c>lean/CoreTests/HostParentDifferential.lean</c>. A named id is eligible for
/// <c>RequiredKillers</c> when at least one guard carries it. Line-number fallbacks are ineligible.</para>
///
/// <para>The child's <c>PATH</c> is an empty directory, so no <c>lake</c> and no <c>git</c> can start: a catalog
/// check and a refused run need neither, and a run that passes the check stops at its first tool.</para>
/// </summary>
public class LeanMutationRunnerCaseLabelTests
{
    private const string RunnerPath = "scripts/run-lean-model-mutants.ps1";
    private const string WitnessModulePath = "scripts/LeanMutationWitnesses.lean";
    private const string HostParentCorpusPath = "lean/CoreTests/HostParentDifferential.lean";

    private const string NamedEntry = "named-cases";
    private const string NamedGroup = "named";
    private const string RefusedGroup = "refused";
    private const string RefusedRun = "RequiredKillers that are not cases of the corpora: ";

    // The fixture model and the one substitution every scratch entry makes in it (at its line 2).
    private const string FixtureModel =
        "-- The model of the fixture: before a build the runner only substitutes text in it.\n" +
        "def fixtureDecision : Nat := 1\n";
    private const string FixtureEdit = "@{ Find = 'fixtureDecision : Nat := 1'; Replace = 'fixtureDecision : Nat := 2' }";
    private const int FixtureEditLine = 2;

    // Historical HostParent header at 917ed40f, before HP-25a joined the comparable partition.
    private const string DivergentHeader = """
        -- HP-25a [KNOWN DIVERGENCE - excluded from the comparable partition]: R-1 head repeat: A(1) reads the held plan's .Arguments early (route decided, Box consumed); Q's demand of P's position runs the plan's VALUE
        -- Reason: R-1 HEAD-REPEAT (owner decision): Lean's member route consumes the receiver head's selection again in its execution's callee phase (NeedPlan.executeAlong), and a later served detached evaluation refuses that consumption; C# executes over the member its route selected (Evaluator.PlanRoute.Wired) and consumes nothing there
        -- C# observes ok raw=S[L[2], 1, 2] n=1 (pinned by HostParentDifferentialTests).
        """;

    /// <summary>
    /// The comment forms <c>HostParentDifferentialTests</c> writes around a program's guards, in the corpus's own
    /// comment lines (HP-25a's three are those of the corpus at 917ed40f, while HP-25a…h were known
    /// divergences); the programs and most guards are left out. Each case keeps only the guards under the form
    /// it stands for, so its id is a label exactly when THOSE guards carry it: HP-25a under a known divergence's
    /// three-line header; HP-25c under the notes that interrupt a guard group; HP-17a, HP-17b, HP-22t and HP-22y
    /// in the evidence blocks that follow every program; <c>zero</c> and <c>long-string</c> under an exporter
    /// example's own line. The KL-06 probe and the partition count observe no program and are reported by
    /// their line. HP-22t's evidence adds two forms the committed corpus does not have: a one-word mutation
    /// description, which has a header's form, and a string that names the program of HP-22u, which is defined
    /// after HP-22t's and has no guard.
    /// </summary>
    private static readonly string RepresentativeCorpus = $$"""
        -- KL-06 observation states (hand-written states, not evaluator programs): NO OBSERVATION
        -- (`none`: an incomplete outcome, or an owner still active), a completed run with an EMPTY
        -- cache (`some 0`) and a completed run with entries are three different observations, and
        -- a failed run keeps the entries of its state exactly as a successful one does.
        #guard (publicationsOf (.error .divByZero)
            { EvalState.empty with zeroArgPropertyCache := [(observedEntryProbe, (.atom 7, 1))] }).map List.length == some 1

        -- Exporter cross-check (KL-07; StructuralIdentityExamples): every Lean-comparable example
        -- value was built by C# and is written here as a Lean literal; the expected text is the C#
        -- encoder's text of the C# value.
        -- zero
        #guard StructuralIdentity.encode (.atom 0) == some "kl-struct-v1:1:n1:0;"
        -- long-string
        #guard StructuralIdentity.encode (.str "a string of forty characters, 0123456789") == some "kl-struct-v1:1:t40:a string of forty characters, 0123456789;"


        -- HP-17a: KL-07: a host property holding the list of the two strings a and b
        def hp_17a : Expr :=
          (.algorithmExpr (alg [] [] []))

        -- HP-17b: KL-07: a host property holding the list of the ONE host-built string a', 'b
        def hp_17b : Expr :=
          (.algorithmExpr (alg [] [] []))

        -- HP-22t: R-1 admission evidence: open L, M, N over one reference path Box.Sub.Bin — six steps, each later target's walk replayed under its own frame
        def hp_22t : Expr :=
          (.algorithmExpr (alg [] [] []))

        -- HP-22u: R-1 admission evidence: a nested shared prefix (M = L.Next, N = M) beside the self-contained provider Other — eight steps
        def hp_22u : Expr :=
          (.algorithmExpr (alg [] [] []))

        -- HP-22y: R-1 admission evidence: a repeated written key walks once per lookup; B then A select different providers in each of two activations
        def hp_22y : Expr :=
          (.algorithmExpr (alg [] [] []))

        {{DivergentHeader}}
        def hp_25a : Expr :=
          (.algorithmExpr (alg [] [] []))
        #guard obs hp_25a == "err localOnlyProperty"
        #guard obs hp_25a != "ok raw=S[L[2], 1, 2] n=1"

        -- HP-25c: R-1 held member call: A(1) invokes the held plan's .Algorithm early (route, then its callee cell's projection); Q runs the plan's VALUE, refused at Sub
        def hp_25c : Expr :=
          (.algorithmExpr (alg [] [] []))
        -- C# also consumed 1 open selection(s) inside a retained cell's computation at another site, which these guards do not compare (OpenConsumptionTrace).
        -- C# also consumed 1 open selection(s) at a plain plan's member-route execution, which these guards do not compare (OpenConsumptionTrace).
        #guard openConsumptions hp_25c == some []
        -- R-1 early route, LEAN ONLY (openPlanRouteStates): each held plan's recorded route and VALUE state.
        #guard openPlanRouteStates hp_25c == some ["Box.Mk route=call value=err localOnlyProperty"]

        -- KL-07 acceptance (HP-17a / HP-17b): both values have the neutral text ok raw=L['a', 'b'] n=1,
        -- pinned above, but different kl-struct-v1 identities: neither Lean value has the other's.
        #guard structural hp_17a != some "kl-struct-v1:2:t6:a', 'bl1:0,;"
        #guard structural hp_17b != some "kl-struct-v1:3:t1:at1:bl2:0,1,;"

        -- R-1 admission evidence (HP-22t): its openConsumptions guard compares the C# trace step by step;
        -- each list below differs from that trace by one mutation of distinct steps, and Lean's trace is none of them.
        -- the second target's Bin step dropped
        #guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub[captured(y)]@0;L:Box.Sub.Bin[captured(y)]@0;M:Box.Sub[captured(y)]@0", "hp_22u"]
        -- reordered
        #guard openConsumptions hp_22t != some ["A|G|L|exported@|L:Box.Sub.Bin[captured(y)]@0;L:Box.Sub[captured(y)]@0"]

        -- Dropping one lookup or attaching its selection to the other occurrence must fail.
        #guard openConsumptions hp_22y != some ["A|G|Box.Sub|exported@|Box.Sub:Box.Sub[captured(y)]@0", "B|K|Other|exported@|Box.Sub:Box.Sub[captured(y)]@1"]

        /--
        Machine-checked comparable partition count: the id list is built by the loop that emits the guards
        above, while the expected total is computed independently from the corpus partition.
        -/
        def comparableCaseIds : List String := [
          "HP-17a",
          "HP-17b",
          "HP-22t",
          "HP-22u",
          "HP-22y",
          "HP-25c"
        ]
        #guard comparableCaseIds.length == 6

        -- 6 comparable cases, 1 known divergences.

        """.ReplaceLineEndings("\n");

    private static readonly string[] RepresentativeCases =
        ["HP-17a", "HP-17b", "HP-22t", "HP-22y", "HP-25a", "HP-25c", "zero", "long-string"];

    /// <summary>
    /// Every representative case is accepted, and nothing else a header or a note could be read as is: the
    /// word the retired rule took from the comment line above a guard, a later line of a three-line header,
    /// a header with its category, the head of an evidence block, a program's Lean name, a case in other
    /// letter case, a case only a string names, a case of no corpus, and the line label of an unnamed guard.
    /// </summary>
    [Fact]
    public void RepresentativeHostParentHeaders_NameTheirCases_AndNoProseAboveAGuardNamesOne()
    {
        // The fixture holds the prose that used to become a label: the retired rule read these nine.
        var retired = RetiredLabels(RepresentativeCorpus);
        Assert.Equal(["C#", "Dropping", "R-1", "a", "long-string", "pinned", "reordered", "the", "zero"], retired);

        string[] refused =
        [
            .. retired.Except(RepresentativeCases, StringComparer.Ordinal),
            "Reason",
            "HP-25a [KNOWN DIVERGENCE - excluded from the comparable partition]",
            "KL-07",
            "hp_25a",
            "hp-25a",
            "HP-22u",
            "HP-99z",
            LineLabel(RepresentativeCorpus, "#guard (publicationsOf "),
            LineLabel(RepresentativeCorpus, "#guard comparableCaseIds.length "),
        ];
        Assert.Equal(refused.Length, refused.Distinct(StringComparer.Ordinal).Count());

        using var sandbox = new Sandbox(RepresentativeCorpus);
        AssertCatalogCheck(sandbox, RepresentativeCases, refused);
    }

    /// <summary>
    /// The committed corpus, as its generator wrote it: every case of its own machine-checked inventories and
    /// every exporter example is accepted, and no other word the retired rule read above one of its guards is.
    /// This checks the set of named ids visible to catalog admission.
    /// </summary>
    [Fact]
    public void CommittedHostParentCorpus_NamesEveryCaseOfItsInventories_AndNoProseAboveAGuard()
    {
        var corpus = CheckoutText.Normalize(File.ReadAllText(Absolute(HostParentCorpusPath)));
        string[] cases =
        [
            .. InventoryIds(corpus, "comparableCaseIds"),
            .. InventoryIds(corpus, "divergentCaseIds"),
        ];
        Assert.NotEmpty(cases);
        string[] named = [.. cases, .. StructuralIdentityExamples.LeanComparable.Select(static example => example.Name)];
        Assert.Equal(named.Length, named.Distinct(StringComparer.Ordinal).Count());
        var refused = RetiredLabels(corpus).Except(named, StringComparer.Ordinal).ToArray();

        using var sandbox = new Sandbox(corpus);
        AssertCatalogCheck(sandbox, named, refused);
    }

    /// <summary>
    /// With just one guard in all four corpora, admission of HP-25a identifies that specific guard.
    /// Its observed program is on a continuation line. The later definition appears only in a trailing
    /// comment. An invalid killer must fail in the normal run before the first workspace or build.
    /// </summary>
    [Fact]
    public void RunWithAnInvalidRequiredKiller_IsRefusedBeforeTheWorkspaceANamedCaseReaches()
    {
        var corpus = $$"""
            {{DivergentHeader}}
            def hp_25a := 0

            -- HP-25c: R-1 held member call
            def hp_25c := 1

            -- Dropping one lookup or attaching its selection to the other occurrence must fail.
            #guard (
              hp_25a == 0) -- hp_25c
            """.ReplaceLineEndings("\n");
        using var sandbox = new Sandbox(corpus);
        string[] invalid = ["C#", LineLabel(corpus, "#guard (")];
        var entries = sandbox.WriteCatalog(["HP-25a"], invalid);

        for (var index = 0; index < invalid.Length; index++)
        {
            var refused = sandbox.Run("-Mutants", entries[index], "-Groups", RefusedGroup, "-Workspace", sandbox.WorkspaceParent);
            Assert.True(refused.ExitCode == 1, refused.Describe());
            Assert.Contains($"{RefusedRun}{entries[index]} ({invalid[index]})", refused.StandardError, StringComparison.Ordinal);
            // It printed neither its diagnostics directory nor its workspace, and made none.
            Assert.True(refused.OutputLines.Length == 0, refused.Describe());
            Assert.Empty(Directory.EnumerateFileSystemEntries(sandbox.WorkspaceParent));
        }

        var admitted = sandbox.Run("-Mutants", NamedEntry, "-Groups", NamedGroup, "-Workspace", sandbox.WorkspaceParent);
        Assert.True(admitted.ExitCode != 0, admitted.Describe());
        Assert.DoesNotContain(RefusedRun, admitted.StandardError, StringComparison.Ordinal);
        Assert.Contains("git", admitted.StandardError, StringComparison.Ordinal);
        var workspace = Assert.Single(Directory.EnumerateFileSystemEntries(sandbox.WorkspaceParent));
        Assert.StartsWith("katlang-mutants-", Path.GetFileName(workspace), StringComparison.Ordinal);
        Assert.Empty(Directory.EnumerateFileSystemEntries(workspace));
    }

    // The catalog check over one entry that requires every named id and one entry per refused id: the named
    // entry alone is a valid catalog (exit 0); beside it, each refused entry is INVALID for exactly its id and
    // the check fails.
    private static void AssertCatalogCheck(Sandbox sandbox, IReadOnlyList<string> named, IReadOnlyList<string> refused)
    {
        var entries = sandbox.WriteCatalog(named, refused);
        var accepted = Verdict(NamedEntry, $"ok       {NamedGroup}  line {FixtureEditLine.ToString(CultureInfo.InvariantCulture)}");

        var valid = sandbox.Run("-CheckCatalog", "-Groups", NamedGroup);
        Assert.True(valid.ExitCode == 0 && valid.OutputLines is [var only] && only == accepted, valid.Describe());
        if (refused.Count == 0)
            return;

        var mixed = sandbox.Run("-CheckCatalog", "-Groups", $"{NamedGroup},{RefusedGroup}");
        Assert.True(mixed.ExitCode == 1, mixed.Describe());
        Assert.True(mixed.OutputLines.Length == 1 + refused.Count, mixed.Describe());
        Assert.True(mixed.OutputLines[0] == accepted, mixed.Describe());
        for (var index = 0; index < refused.Count; index++)
        {
            var verdict = Verdict(entries[index], "INVALID  RequiredKillers names no case of the corpora: ");
            var line = mixed.OutputLines[index + 1];
            // On Windows the child writes its console code page, which loses a non-ASCII id.
            var reported = Ascii.IsValid(refused[index])
                ? line == verdict + refused[index]
                : line.StartsWith(verdict, StringComparison.Ordinal);
            Assert.True(reported, $"'{refused[index]}' is not a case, and the check must say so for {entries[index]}.\n{mixed.Describe()}");
        }

        Assert.Contains($"{refused.Count.ToString(CultureInfo.InvariantCulture)} mutant(s) are stale", mixed.StandardError, StringComparison.Ordinal);
    }

    // One line of the catalog check: the entry's name, padded as the runner pads it, and its verdict.
    private static string Verdict(string entry, string verdict) => $"{entry,-34} {verdict}";

    /// <summary>
    /// What the retired rule (<c>Get-GuardCase</c>, before 917ed40f) called each guard: the nearest line above
    /// it that starts with <c>-- </c>, cut to its first word, with a bracket after that word as a member's role.
    /// Distinct, in ordinal order.
    /// </summary>
    private static string[] RetiredLabels(string corpus)
    {
        var lines = corpus.Split('\n');
        var labels = new SortedSet<string>(StringComparer.Ordinal);
        for (var index = 0; index < lines.Length; index++)
        {
            if (!Regex.IsMatch(lines[index], @"^#guard\s"))
                continue;

            for (var above = index - 1; above >= 0; above--)
            {
                var line = lines[above];
                if (!line.StartsWith("-- ", StringComparison.Ordinal))
                    continue;

                var match = Regex.Match(line, @"^-- (?<id>\S+?)(?::|\s|$)(?:\s*(?<role>\[[^\]]+\]))?");
                if (!match.Success)
                    labels.Add(line[3..].Trim());
                else if (match.Groups["role"].Success && !Regex.IsMatch(line, @"^-- \S+ \[[^\]]+\]:"))
                    labels.Add($"{match.Groups["id"].Value} {match.Groups["role"].Value}");
                else
                    labels.Add(match.Groups["id"].Value);
                break;
            }
        }

        return [.. labels];
    }

    // The ids of one machine-checked inventory of the corpus, whose own guard states their count.
    private static string[] InventoryIds(string corpus, string list)
    {
        var block = Regex.Match(corpus,
            @"(?m)^def " + list + @" : List String := \[\n(?<ids>(?:  ""[^""\n]*"",?\n|\n)*)\]\n#guard " + list + @"\.length == (?<count>[0-9]+)$");
        Assert.True(block.Success, $"{HostParentCorpusPath} has no {list} inventory of the expected form.");
        var ids = Regex.Matches(block.Groups["ids"].Value, @"""(?<id>[^""\n]*)""").Select(static match => match.Groups["id"].Value).ToArray();
        Assert.Equal(int.Parse(block.Groups["count"].Value, CultureInfo.InvariantCulture), ids.Length);
        return ids;
    }

    // The label of a guard that names no case: its 1-based line. Exactly one guard starts with the text.
    private static string LineLabel(string corpus, string guardStart)
    {
        var lines = corpus.Split('\n');
        var index = Assert.Single(Enumerable.Range(0, lines.Length), at => lines[at].StartsWith(guardStart, StringComparison.Ordinal));
        return $"(line {(index + 1).ToString(CultureInfo.InvariantCulture)})";
    }

    private static string Absolute(string relativePath) => Path.GetFullPath(relativePath, RepoRoot.Find());

    private sealed record RunnerRun(int ExitCode, string StandardOutput, string StandardError)
    {
        public string[] OutputLines { get; } =
            StandardOutput.ReplaceLineEndings("\n").Split('\n', StringSplitOptions.RemoveEmptyEntries);

        public string Describe() => $"exit {ExitCode}\n--- standard output ---\n{StandardOutput}\n--- standard error ---\n{StandardError}";
    }

    /// <summary>
    /// A scratch repository root for the runner: its own script and witness module from the checkout, the
    /// fixture model, the given host-parent corpus and three corpora without a case. The workspace parent and
    /// the empty <c>PATH</c> directory are beside the root, never inside it.
    /// </summary>
    private sealed class Sandbox : IDisposable
    {
        private static readonly Lazy<string> PowerShell = new(FindPowerShell);

        private readonly string _root;
        private readonly string _repository;
        private readonly string _noTools;
        private readonly string _catalog;

        public Sandbox(string hostParentCorpus)
        {
            _root = Path.Combine(Path.GetTempPath(), $"katlang mutant labels {Guid.NewGuid():N}");
            _repository = Path.Combine(_root, "repository root");
            _noTools = Path.Combine(_root, "no tools");
            _catalog = Path.Combine(_root, "catalog.psd1");
            WorkspaceParent = Path.Combine(_root, "workspace parent");
            Directory.CreateDirectory(Path.Combine(_repository, "scripts"));
            Directory.CreateDirectory(Path.Combine(_repository, "lean", "CoreTests"));
            Directory.CreateDirectory(_noTools);
            Directory.CreateDirectory(WorkspaceParent);

            foreach (var script in new[] { RunnerPath, WitnessModulePath })
                File.Copy(Absolute(script), Path.GetFullPath(script, _repository));

            WriteLean("KatLang.lean", FixtureModel);
            WriteLean("CoreTests/HostParentDifferential.lean", hostParentCorpus);
            foreach (var other in new[] { "LanguageSpecCases.lean", "SemanticExplorerCases.lean", "CoreTests/SemanticGeneratedCases.lean" })
                WriteLean(other, "-- The fixture has no case in this corpus.\n");
        }

        public string WorkspaceParent { get; }

        /// <summary>
        /// Writes the catalog: <see cref="NamedEntry"/> requires every id of <paramref name="named"/>, and one
        /// entry of the refused group requires each id of <paramref name="refused"/>. Returns those entries' names.
        /// </summary>
        public string[] WriteCatalog(IReadOnlyList<string> named, IReadOnlyList<string> refused)
        {
            var names = Enumerable.Range(0, refused.Count)
                .Select(static index => $"refused-{index.ToString(CultureInfo.InvariantCulture)}")
                .ToArray();
            var catalog = new StringBuilder("@{\n    Mutants = @(\n");
            AppendEntry(catalog, NamedEntry, NamedGroup, named);
            for (var index = 0; index < refused.Count; index++)
                AppendEntry(catalog, names[index], RefusedGroup, [refused[index]]);
            catalog.Append("    )\n}\n");
            File.WriteAllText(_catalog, catalog.ToString(), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            return names;
        }

        /// <summary>Runs the copied runner as a file, with the catalog last written, and waits for it.</summary>
        public RunnerRun Run(params string[] arguments)
        {
            var start = new ProcessStartInfo(PowerShell.Value)
            {
                UseShellExecute = false,
                CreateNoWindow = true,
                RedirectStandardOutput = true,
                RedirectStandardError = true,
                WorkingDirectory = _root,
            };
            string[] command = ["-NoProfile", "-NonInteractive", "-File", Path.GetFullPath(RunnerPath, _repository), "-Catalog", _catalog, .. arguments];
            foreach (var argument in command)
                start.ArgumentList.Add(argument);

            start.Environment["PATH"] = _noTools;
            start.Environment["NO_COLOR"] = "1";
            start.Environment["POWERSHELL_TELEMETRY_OPTOUT"] = "1";
            start.Environment["POWERSHELL_UPDATECHECK"] = "Off";
            start.Environment.Remove("GITHUB_STEP_SUMMARY");

            using var process = Process.Start(start)!;
            var standardError = process.StandardError.ReadToEndAsync();
            var standardOutput = process.StandardOutput.ReadToEndAsync();
            process.WaitForExit();
            return new RunnerRun(process.ExitCode, standardOutput.GetAwaiter().GetResult(), standardError.GetAwaiter().GetResult());
        }

        public void Dispose()
        {
            try
            {
                Directory.Delete(_root, recursive: true);
            }
            catch (IOException)
            {
            }
            catch (UnauthorizedAccessException)
            {
            }
        }

        private void WriteLean(string relativePath, string text)
            => File.WriteAllText(Path.GetFullPath(relativePath, Path.Combine(_repository, "lean")), text, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));

        private static void AppendEntry(StringBuilder catalog, string name, string group, IReadOnlyList<string> requiredKillers)
        {
            catalog.Append("        @{\n");
            catalog.Append($"            Name = '{name}'; Group = '{group}'; Expect = 'Killed'\n");
            catalog.Append($"            RequiredKillers = @({string.Join(", ", requiredKillers.Select(Quote))})\n");
            catalog.Append($"            Edits = @({FixtureEdit})\n");
            catalog.Append("        }\n");
        }

        private static string Quote(string text) => "'" + text.Replace("'", "''", StringComparison.Ordinal) + "'";

        // The scripts of this repository run under PowerShell 7; without it this check cannot run at all.
        private static string FindPowerShell()
        {
            var file = OperatingSystem.IsWindows() ? "pwsh.exe" : "pwsh";
            foreach (var directory in (Environment.GetEnvironmentVariable("PATH") ?? "").Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries))
            {
                try
                {
                    var candidate = Path.Combine(directory.Trim().Trim('"'), file);
                    if (File.Exists(candidate))
                        return candidate;
                }
                catch (ArgumentException)
                {
                }
            }

            throw new InvalidOperationException($"{file} (PowerShell 7) is not on PATH; {RunnerPath} runs under it.");
        }
    }
}
