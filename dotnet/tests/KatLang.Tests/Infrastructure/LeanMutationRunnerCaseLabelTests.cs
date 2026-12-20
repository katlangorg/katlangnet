using System.Diagnostics;
using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;

namespace KatLang.Tests.Infrastructure;

/// <summary>
/// The case labels of the Lean-model mutation runner (<c>scripts/run-lean-model-mutants.ps1</c>): a guard belongs
/// to the case of the program it observes, and a catalog entry's <c>RequiredKillers</c> may name only such a case
/// (docs/design/lean-model-mutation-campaign-2026-12.md, sections 11, 15 and 21). Also the runner's selection:
/// named mutants take precedence over groups, and only the effective selection is checked against the catalog.
/// A simulated Lake process checks the weekly runner's scheduling and result attribution.
///
/// <para>Each test runs the runner itself, copied byte for byte, the way the workflows do
/// (<c>pwsh -NoProfile -File</c>), over a scratch repository root: a fixture model, a scratch catalog and one
/// host-parent corpus, either the header forms of the generator (<see cref="RepresentativeCorpus"/>), the
/// committed <c>lean/CoreTests/HostParentDifferential.lean</c> or the label rules' fixture
/// (<see cref="LabelRulesCorpus"/>). A named id is eligible for <c>RequiredKillers</c> when at least one guard
/// carries it. Line-number fallbacks are ineligible. The label rules' tests load the copied runner's functions
/// the way <c>-CheckCatalog</c> leaves them (a driver dot-sources the runner) and call them directly.</para>
///
/// <para>The child's <c>PATH</c> is an empty directory, so no <c>lake</c> and no <c>git</c> can start: a catalog
/// check and a refused run need neither, and a run that passes the check stops at its first tool.</para>
///
/// <para>The child is the PowerShell 7 that <see cref="PowerShell7"/> finds (<c>KATLANG_PWSH</c>, then the test
/// process's <c>PATH</c>, then the standard installation folders). Without it every test fails, naming the three ways.</para>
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
    /// The comment forms <c>HostParentDifferentialTests</c> writes around a program's guards, or wrote until 2026-12-13 (the notes
    /// and evidence blocks of the retired <c>open</c>-consumption traces, which older corpora still carry), in the corpus's own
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

    private const string HostParentCorpusRelative = "CoreTests/HostParentDifferential.lean";
    private const string UnknownGroup = "no-such-group";
    private const string UnknownMutant = "no-such-mutant";

    // The corpus of the selection tests: one case, HP-25a, with one guard.
    private static readonly string SelectionCorpus = $$"""
        {{DivergentHeader}}
        def hp_25a := 0
        #guard hp_25a == 0
        """.ReplaceLineEndings("\n");

    /// <summary>
    /// The label rules' fixture, the one the hand-run <c>scripts/test-lean-model-mutant-labels.ps1</c> checked
    /// until 2026-12-08: the header and guard layouts of the corpus generators, one guard per rule. Its seven
    /// guards are, in order: HP-25a's under the three-line header of a known divergence; root__l12's under a
    /// header whose colon is followed by a bracket; a member's under a header with its role; a guard under a
    /// header-shaped note (<c>-- R-1</c>) whose trailing comment names <c>other</c>, a program defined after
    /// <c>hp_25a</c>; a guard under a two-line evidence note whose string names <c>other</c> and which goes on
    /// to a continuation line; a standalone guard under its own header; an unnamed guard.
    /// </summary>
    private static readonly string LabelRulesCorpus = """
        -- Known divergences in the following group.
        -- HP-25a [KNOWN DIVERGENCE]: held plan
        -- Reason: two implementations observe different results
        -- C# observes a value.
        def hp_25a := 0
        #guard hp_25a == 0
        -- root__l12: [1, 2]
        def other := 1
        #guard other == 1
        -- sem2b/v3/sys/meta/0 [alpha-rename]
        def renamed := 2
        #guard renamed == 2
        -- R-1
        #guard hp_25a == 0 -- other
        -- Evidence: a later check on the earlier program
        -- the note continues here.
        #guard ("other", hp_25a) ==
          ("other", 0)
        -- exporter-example
        #guard true

        #guard true
        """.ReplaceLineEndings("\n");

    // Every named case of the label rules' fixture.
    private static readonly string[] LabelRulesCases = ["HP-25a", "root__l12", "sem2b/v3/sys/meta/0 [alpha-rename]", "exporter-example"];

    /// <summary>
    /// The driver of the label rules' tests. It loads the copied runner's functions through the runner's own
    /// catalog check over <see cref="NamedGroup"/>, which must pass, and prints every guard's label in source
    /// order (<c>Get-GuardCases</c>). Given a Lean transcript, it lets <c>Read-ModuleOutcome</c> read the
    /// host-parent corpus's run from it and prints the module's state, its failing cases and the
    /// <paramref name="required"/> ids that <c>Get-MissingCaseIds</c>
    /// finds missing from them, as a finished run computes an entry's missing required killers.
    /// </summary>
    private static string LabelRulesDriver(IReadOnlyList<string> required) => $$"""
        param(
            [Parameter(Mandatory = $true)][string]$DriverRunner,
            [Parameter(Mandatory = $true)][string]$DriverCatalog,
            [Parameter(Mandatory = $true)][string]$DriverLean,
            [Parameter(Mandatory = $true)][string]$DriverLog,
            [Parameter(Mandatory = $true)][string]$DriverTranscript
        )

        . $DriverRunner -CheckCatalog -Catalog $DriverCatalog -Groups {{NamedGroup}}

        $relative = '{{HostParentCorpusRelative}}'
        $lines = [System.IO.File]::ReadAllText((Join-Path $DriverLean $relative)).Replace("`r`n", "`n").Split("`n")
        $labels = Get-GuardCases -Lines $lines
        foreach ($line in @($labels.Keys | Sort-Object)) { "label`t$line`t$($labels[$line])" }

        $transcript = [System.IO.File]::ReadAllText($DriverTranscript)
        if ($transcript.Length -gt 0) {
            $run = [pscustomobject]@{ ExitCode = 1; TimedOut = $false; Seconds = 0; Output = $transcript }
            $module = Read-ModuleOutcome -RelativePath $relative -WorkspaceDirectory $DriverLean -Log $DriverLog -Run $run
            "module`t$($module.State)`t$($module.FailingGuards)"
            foreach ($case in @($module.FailingCases)) { "failing`t$case" }
            $required = @({{string.Join(", ", required.Select(PowerShellQuote))}})
            foreach ($id in @(Get-MissingCaseIds -Required $required -Observed $module.FailingCases)) { "missing`t$id" }
        }
        """;

    // Lean's report of the failing guards at these lines of the host-parent corpus, in the form the runner reads.
    private static string Transcript(IEnumerable<int> failing) => string.Concat(failing.Select(static line =>
        $"{HostParentCorpusRelative}:{line.ToString(CultureInfo.InvariantCulture)}:0: error: Expression\n  guard\ndid not evaluate to `true`\n"));

    private static string PowerShellQuote(string text) => "'" + text.Replace("'", "''", StringComparison.Ordinal) + "'";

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

    /// <summary>
    /// Selector precedence: named mutants take precedence over groups. The scratch catalog has neither default
    /// group (<c>hunt-gaps</c>, <c>extension</c>), so a named entry is checked and run without <c>-Groups</c>; a
    /// <c>-Groups</c> passed beside the name, a valid group whose own entry is invalid or a group the catalog lacks,
    /// neither adds entries nor is checked. The normal run, not only the catalog check, follows the named selection.
    /// </summary>
    [Fact]
    public void NamedMutants_TakePrecedenceOverDefaultAndExplicitGroups()
    {
        using var sandbox = new Sandbox(SelectionCorpus);
        var entries = sandbox.WriteCatalog(["HP-25a"], ["C#"]);
        string[] accepted = [Verdict(NamedEntry, $"ok       {NamedGroup}  line {FixtureEditLine.ToString(CultureInfo.InvariantCulture)}")];

        string[][] named =
        [
            ["-CheckCatalog", "-Mutants", NamedEntry],
            ["-CheckCatalog", "-Mutants", NamedEntry, "-Groups", RefusedGroup],
            ["-CheckCatalog", "-Mutants", NamedEntry, "-Groups", $"{RefusedGroup},{UnknownGroup}"],
        ];
        foreach (var arguments in named)
        {
            var check = sandbox.Run(arguments);
            Assert.True(check.ExitCode == 0 && check.OutputLines.SequenceEqual(accepted), $"{string.Join(' ', arguments)}\n{check.Describe()}");
        }

        // The refused entry, named beside the valid group: only it is checked, and it is invalid.
        var refused = sandbox.Run("-CheckCatalog", "-Mutants", entries[0], "-Groups", NamedGroup);
        Assert.True(refused.ExitCode == 1, refused.Describe());
        Assert.True(refused.OutputLines is [var only] && only == Verdict(entries[0], "INVALID  RequiredKillers names no case of the corpora: C#"), refused.Describe());

        var run = sandbox.Run("-Mutants", NamedEntry, "-Workspace", sandbox.WorkspaceParent);
        Assert.True(run.ExitCode != 0, run.Describe());
        Assert.DoesNotContain("unknown group", run.StandardError, StringComparison.Ordinal);
        Assert.Contains("git", run.StandardError, StringComparison.Ordinal);
        var workspace = Assert.Single(Directory.EnumerateFileSystemEntries(sandbox.WorkspaceParent));
        Assert.StartsWith("katlang-mutants-", Path.GetFileName(workspace), StringComparison.Ordinal);
    }

    /// <summary>
    /// The invalid inputs of each selection: an unknown mutant name is refused alone, beside a known name, in
    /// another letter case and beside a valid group (the name still takes precedence: the group's entries do not
    /// run instead); without a name the groups are checked, so the default groups a scratch catalog lacks and an
    /// explicit unknown group are refused. Every refusal comes before the check prints a verdict or a run makes
    /// its workspace.
    /// </summary>
    [Fact]
    public void UnknownNamesAndGroups_AreRefused_ByTheSelectionThatUsesThem()
    {
        using var sandbox = new Sandbox(SelectionCorpus);
        sandbox.WriteCatalog(["HP-25a"], ["C#"]);

        (string[] Arguments, string Refusal)[] invalid =
        [
            (["-CheckCatalog", "-Mutants", UnknownMutant], $"unknown mutant '{UnknownMutant}'"),
            (["-CheckCatalog", "-Mutants", $"{NamedEntry},{UnknownMutant}"], $"unknown mutant '{UnknownMutant}'"),
            (["-CheckCatalog", "-Mutants", "Named-Cases"], "unknown mutant 'Named-Cases'"),
            (["-CheckCatalog", "-Mutants", UnknownMutant, "-Groups", NamedGroup], $"unknown mutant '{UnknownMutant}'"),
            (["-CheckCatalog"], "unknown group 'hunt-gaps'"),
            (["-CheckCatalog", "-Groups", $"{NamedGroup},{UnknownGroup}"], $"unknown group '{UnknownGroup}'"),
            (["-Mutants", UnknownMutant, "-Groups", NamedGroup, "-Workspace", sandbox.WorkspaceParent], $"unknown mutant '{UnknownMutant}'"),
            (["-Workspace", sandbox.WorkspaceParent], "unknown group 'hunt-gaps'"),
        ];
        foreach (var (arguments, refusal) in invalid)
        {
            var result = sandbox.Run(arguments);
            var context = $"{string.Join(' ', arguments)}\n{result.Describe()}";
            Assert.True(result.ExitCode == 1 && result.OutputLines.Length == 0, context);
            Assert.True(result.StandardError.Contains(refusal, StringComparison.Ordinal), context);
            Assert.Empty(Directory.EnumerateFileSystemEntries(sandbox.WorkspaceParent));
        }
    }

    /// <summary>
    /// The label rules, read off the runner's own <c>Get-GuardCases</c>: the exact label of every guard of
    /// <see cref="LabelRulesCorpus"/>, in source order. A known divergence's three-line header names its case;
    /// a bracket after a header's colon is source text, not a role (<c>root__l12</c>); a member's role is part
    /// of its label (<c>sem2b/v3/sys/meta/0 [alpha-rename]</c>); a guard that refers to a program takes that
    /// program's case, whatever header-shaped note stands above it (<c>-- R-1</c>, <c>-- Evidence: ...</c>), and
    /// neither a trailing comment nor a string naming a later program changes that, also when the guard
    /// continues on the next line; a standalone guard takes the header above it; an unnamed guard its line.
    /// </summary>
    [Fact]
    public void GuardLabels_FollowTheCaseRules_InSourceOrder()
    {
        using var sandbox = new Sandbox(LabelRulesCorpus);
        sandbox.WriteCatalog(LabelRulesCases, []);
        var lines = LabelRulesCorpus.Split('\n');
        var guards = Enumerable.Range(1, lines.Length).Where(line => lines[line - 1].StartsWith("#guard ", StringComparison.Ordinal)).ToArray();
        Assert.Equal(7, guards.Length);

        var result = sandbox.RunDriver(LabelRulesDriver([]));
        Assert.True(result.ExitCode == 0, result.Describe());
        string[] expected =
        [
            .. new[] { "HP-25a", "root__l12", "sem2b/v3/sys/meta/0 [alpha-rename]", "HP-25a", "HP-25a", "exporter-example" }
                .Select((label, index) => $"label\t{guards[index].ToString(CultureInfo.InvariantCulture)}\t{label}"),
            $"label\t{guards[6].ToString(CultureInfo.InvariantCulture)}\t(line {guards[6].ToString(CultureInfo.InvariantCulture)})",
        ];
        Assert.Equal(expected, result.OutputLines.Where(static line => line.StartsWith("label\t", StringComparison.Ordinal)));
    }

    /// <summary>
    /// A required killer is met only by a case whose guards FAILED. HP-25a and root__l12 are both cases of the
    /// corpus: the catalog check that loads the runner admits an entry requiring every case of
    /// <see cref="LabelRulesCases"/>. A transcript in Lean's format then fails three guards, two of HP-25a and the
    /// unnamed one, and the runner's own <c>Read-ModuleOutcome</c> reads it. <c>Get-MissingCaseIds</c> compares
    /// the required ids with the failing cases. root__l12 and the other admitted cases are reported missing; so are
    /// HP-25a in another letter case, prose words and the unnamed guard's line label, though that guard failed.
    /// </summary>
    [Fact]
    public void RequiredKillers_AreMetOnlyByTheCasesWhoseGuardsFailed()
    {
        using var sandbox = new Sandbox(LabelRulesCorpus);
        sandbox.WriteCatalog(LabelRulesCases, []);
        var lines = LabelRulesCorpus.Split('\n');
        var guards = Enumerable.Range(1, lines.Length).Where(line => lines[line - 1].StartsWith("#guard ", StringComparison.Ordinal)).ToArray();
        int[] failing = [guards[3], guards[4], guards[6]];
        var lineLabel = $"(line {guards[6].ToString(CultureInfo.InvariantCulture)})";
        string[] notKilling = [.. LabelRulesCases.Where(static id => id != "HP-25a")];
        string[] neverCases = ["hp-25a", "C#", "R-1", "Reason", "Evidence", lineLabel];
        string[] required = ["HP-25a", .. notKilling, .. neverCases];

        var result = sandbox.RunDriver(LabelRulesDriver(required), Transcript(failing));
        Assert.True(result.ExitCode == 0, result.Describe());
        Assert.Equal(
            [Verdict(NamedEntry, $"ok       {NamedGroup}  line {FixtureEditLine.ToString(CultureInfo.InvariantCulture)}")],
            result.OutputLines.Where(static line => line.StartsWith(NamedEntry, StringComparison.Ordinal)));
        Assert.Equal(["module\tGuardsFailed\t3"], result.OutputLines.Where(static line => line.StartsWith("module\t", StringComparison.Ordinal)));
        Assert.Equal(
            [.. notKilling.Concat(neverCases).Select(static id => $"missing\t{id}")],
            result.OutputLines.Where(static line => line.StartsWith("missing\t", StringComparison.Ordinal)));
        Assert.Equal(["failing\tHP-25a", $"failing\t{lineLabel}"], result.OutputLines.Where(static line => line.StartsWith("failing\t", StringComparison.Ordinal)));
    }

    // The two simulated elaborations must meet at a barrier. This checks actual overlap without
    // comparing elapsed times. Only HostParent reports a guard failure, with a different deadline.
    [Fact]
    public void WeeklyCampaign_OverlapsReaders_PreservingOrderDeadlinesAndImportFailures()
    {
        using var sandbox = new Sandbox(SelectionCorpus);
        sandbox.WriteCatalog(["HP-25a"], []);
        var result = sandbox.RunDriver($$"""
            param($DriverRunner, $DriverCatalog, $DriverLean, $DriverLog, $DriverTranscript)
            . $DriverRunner -CheckCatalog -Catalog $DriverCatalog -Groups {{NamedGroup}} -OverlapCorpora
            [AppDomain]::CurrentDomain.SetData("readers", [System.Threading.Barrier]::new(2))
            [AppDomain]::CurrentDomain.SetData("transcript", [IO.File]::ReadAllText($DriverTranscript))

            function Invoke-Lake {
                param([string[]]$Arguments, [string]$WorkingDirectory, [string]$Log, [int]$TimeoutSeconds)
                $run = [pscustomobject]@{ ExitCode = 0; TimedOut = $false; Seconds = 10; Output = "" }
                if ($Arguments[0] -eq "build") {
                    if ($Log.EndsWith("broken-HostParent-imports.log")) {
                        $run.ExitCode = 1
                        $run.Output = "error: Proof.lean:1:0: failed import"
                    }
                    return $run
                }

                $hostParent = $Arguments[-1] -eq '{{HostParentCorpusRelative}}'
                if ($hostParent) { $run.Seconds = 50 }
                if ($Log.EndsWith("broken-LanguageSpec.log")) { return $run }
                if (-not [AppDomain]::CurrentDomain.GetData("readers").SignalAndWait(30000)) {
                    throw "corpus readers did not overlap"
                }
                if ($TimeoutSeconds -gt 0) {
                    $expected = if ($hostParent) { 300 } else { 240 }
                    if ($TimeoutSeconds -ne $expected) { throw "unexpected deadline $TimeoutSeconds" }
                    if ($hostParent) {
                        $run.ExitCode = 1
                        $run.Output = [AppDomain]::CurrentDomain.GetData("transcript")
                    }
                }
                return $run
            }

            $candidate = @{
                WorkspaceDirectory = $DriverLean
                Diagnostics = $DriverLean
                ModelText = "fixture"
                CorpusUnits = @(
                    @{ Name = "LanguageSpec"; LogName = "LanguageSpec"; Path = "LanguageSpecCases.lean"; Targets = @() }
                    @{ Name = "HostParent"; LogName = "HostParent"; Path = '{{HostParentCorpusRelative}}'; Targets = @("+Proof") }
                )
                ControlUnits = @()
            }
            $baseline = Invoke-Candidate @candidate -Name baseline
            $mutant = Invoke-Candidate @candidate -Name mutant -Baseline $baseline
            $broken = Invoke-Candidate @candidate -Name broken -Baseline $baseline
            foreach ($run in @($baseline, $mutant, $broken)) {
                "observed $($run.Name) $($run.Corpora.Corpus -join ',') $($run.Corpora.State -join ',') $(Get-Verdict -Run $run)"
            }
            "observed $($mutant.Corpora[1].Log) $($mutant.Corpora[1].FailingCases) $($broken.Corpora[1].ImportFailure)"
            if (Get-Job) { throw "a worker was left behind" }
            """, Transcript([SelectionCorpus.Split('\n').Length]));

        Assert.True(result.ExitCode == 0, result.Describe());
        Assert.Equal(
            [
                "observed baseline LanguageSpec,HostParent Clean,Clean Survived",
                "observed mutant LanguageSpec,HostParent Clean,GuardsFailed Killed",
                "observed broken LanguageSpec,HostParent Clean,ImportsFailed Inconclusive",
                "observed mutant-HostParent.log HP-25a Proof.lean:1:0: failed import",
            ],
            result.OutputLines.Where(static line => line.StartsWith("observed ", StringComparison.Ordinal)));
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
            => Start(["-NoProfile", "-NonInteractive", "-File", Path.GetFullPath(RunnerPath, _repository), "-Catalog", _catalog, .. arguments]);

        /// <summary>
        /// Runs <paramref name="driver"/> as a file beside the repository root and waits for it. It receives the
        /// copied runner, the catalog last written, the root's <c>lean</c> directory, a log path and a file holding
        /// <paramref name="transcript"/> (see <see cref="LabelRulesDriver"/>).
        /// </summary>
        public RunnerRun RunDriver(string driver, string transcript = "")
        {
            var driverPath = Path.Combine(_root, "label driver.ps1");
            var transcriptPath = Path.Combine(_root, "lean transcript.txt");
            File.WriteAllText(driverPath, driver.ReplaceLineEndings("\n"), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            File.WriteAllText(transcriptPath, transcript, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
            return Start(["-NoProfile", "-NonInteractive", "-File", driverPath,
                "-DriverRunner", Path.GetFullPath(RunnerPath, _repository), "-DriverCatalog", _catalog,
                "-DriverLean", Path.Combine(_repository, "lean"), "-DriverLog", Path.Combine(_root, "module.log"),
                "-DriverTranscript", transcriptPath]);
        }

        private RunnerRun Start(string[] command)
        {
            var start = new ProcessStartInfo(PowerShell7.Executable)
            {
                UseShellExecute = false,
                CreateNoWindow = true,
                RedirectStandardOutput = true,
                RedirectStandardError = true,
                WorkingDirectory = _root,
            };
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
            catalog.Append($"            RequiredKillers = @({string.Join(", ", requiredKillers.Select(PowerShellQuote))})\n");
            catalog.Append($"            Edits = @({FixtureEdit})\n");
            catalog.Append("        }\n");
        }
    }
}
