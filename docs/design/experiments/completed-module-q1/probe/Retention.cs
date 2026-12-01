// THE RETENTION MEASUREMENT (December 1, 2026). The decision brief's November 27 figures for allocation and retained
// heap (six selections; branches that hold a module and read a member of it, or hold it only) came from a harness whose
// archive is lost. This rebuilds the measurement from the current source: for every arm, module root, holder and width,
// one child process runs the same program twice and measures the second round, so that JIT and first-use costs fall into
// the first. Per selection it records the bytes allocated on the thread that materializes the branch (each
// materialization must complete synchronously, which the fixed in-memory downloader allows); after the last selection it
// records the live heap with the program alive and after the program is released. A second child records the summary
// counters of the same selections with traversal observations attached, which allocate themselves.
using System.Diagnostics;
using System.Globalization;
using System.Runtime;
using System.Text;
using KatLang;
using Graph = KatLang.PropertyDependencyGraphBuilder;
using Route = KatLang.PropertyDependencyGraphBuilder.Q1Route;
using Mode = KatLang.CompletedProviderSummaries.Mode;

internal static partial class Driver
{
    /// <summary>A2 for every output shape: the form of the redirect the November 27 figures measured for a general row.</summary>
    private static readonly Arm RedirectAllArm = new("redirect-all", Route.RedirectUnbounded, Mode.Shared);

    private static Arm[] RetentionArms => [Today, ReferenceArm, DirectArm, RedirectArm, RedirectAllArm, ApartArm, BindArm];

    private static readonly string[] RetentionRoots = ["plain", "literal", "open", "row"];

    private static readonly string[] RetentionHolders = ["held-only", "member-read"];

    private const int RetentionSelections = 6;

    /// <summary>The November 27 module: <paramref name="width"/> members <c>public F_i(x) = Helper(x) + i</c> under one root shape.</summary>
    private static string RetentionModule(string root, int width)
    {
        var members = new StringBuilder("Helper(x) = x * 2\n");
        for (var index = 0; index < width; index++) members.Append($"public F{index}(x) = Helper(x) + {index}\n");
        return root switch
        {
            "plain" => members.ToString(),
            "literal" => members + "7\n",
            "open" => $"open '{Url("tiny2")}'\n" + members,
            "row" => members + "F0(3)\n",
            _ => throw new ArgumentOutOfRangeException(nameof(root)),
        };
    }

    /// <summary>
    /// Six branches <c>G0</c> to <c>G5</c>, each opening <c>tiny</c> and holding <c>L = load('lib')</c>; a held-only branch
    /// returns <c>W(n)</c>, a member-read branch adds <c>L.F_i(n)</c> for its own member. The first selection completes
    /// (first publishes) the module; the later ones find it completed.
    /// </summary>
    private static Prog RetentionProgram(string root, string holder, int width)
    {
        var lib = Url("lib");
        var tiny = Url("tiny");
        var source = new StringBuilder();
        for (var index = 0; index < RetentionSelections; index++)
        {
            var read = holder == "member-read" ? $" + L.F{index * (width - 1) / (RetentionSelections - 1)}(n)" : "";
            source.Append($"G{index}(0) = 0\nG{index}(n) = {{\n    open '{tiny}'\n    L = load('{lib}')\n    W(n){read}\n}}\n");
        }

        for (var index = 0; index < RetentionSelections; index++) source.Append($"G{index}(1)\n");
        return new($"retention/{root}/{holder}/{width}", source.ToString(),
            new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = RetentionModule(root, width) },
            InClass: root is "literal" or "open");
    }

    private sealed class RetentionRound
    {
        public readonly List<long> Allocated = [];
        public readonly List<bool> Synchronous = [];
        public readonly List<string> Results = [];
        public readonly List<SortedDictionary<string, long>> Counters = [];
        public int Published;
        public object? Program;
    }

    private static async Task<RetentionRound> RetentionRunRound(Prog program, Arm arm, bool counters)
    {
        Graph.Q1Reset();
        Graph.Q1Mode = arm.Route;
        Graph.Q1Memo = arm.Memo;
        Graph.Q1Oracles = false;
        Graph.Q1LivePurity = false;
        Graph.Q1Case = $"{program.Name}|{arm.Label}";
        Graph.Q1CaseInClass = program.InClass;
        var round = new RetentionRound();
        var options = new RunOptions
        {
            AllowedHosts = [Host],
            DownloadCode = (url, _) => ValueTask.FromResult(program.Library[url[$"https://{Host}/".Length..^".kat".Length]]),
        };
        var saved = CompletedProviderSummaries.ModeForTesting.Value;
        CompletedProviderSummaries.ModeForTesting.Value = arm.Mode;
        try
        {
            var compiled = await FrontEndPipeline.ProcessAsync(program.Source, options, comparisonObservations: null, traversalObservations: null);
            if (compiled.Diagnostics.Count > 0) throw new InvalidOperationException("parse: " + string.Join(" | ", compiled.Diagnostics.Select(static d => d.Message)));
            var regions = new List<DeferredModuleRegion>();
            Describe(compiled.ElaboratedRoot, new StringBuilder(), new HashSet<object>(ReferenceEqualityComparer.Instance), regions);
            if (regions.Count != RetentionSelections) throw new InvalidOperationException($"{regions.Count} branch regions");
            foreach (var region in regions)
            {
                var observations = counters ? new FrontEndTraversalObservations() : null;
                region.Loader.TraversalObservations = observations;
                var before = GC.GetAllocatedBytesForCurrentThread();
                var task = region.MaterializeAsync(CancellationToken.None);
                var synchronous = task.IsCompleted;
                var body = await task;
                round.Allocated.Add(GC.GetAllocatedBytesForCurrentThread() - before);
                round.Synchronous.Add(synchronous);
                round.Results.Add(body.IsOk ? "ok" : "error");
                region.Loader.TraversalObservations = null;
                if (observations is not null) round.Counters.Add(Counters(observations));
            }

            round.Published = regions[0].Loader.ModuleUnits.CompletedProviders.Count;
            round.Program = (compiled, regions);
        }
        finally { CompletedProviderSummaries.ModeForTesting.Value = saved; }

        return round;
    }

    private static long FullCollection()
    {
        for (var pass = 0; pass < 3; pass++)
        {
            GCSettings.LargeObjectHeapCompactionMode = GCLargeObjectHeapCompactionMode.CompactOnce;
            GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
            GC.WaitForPendingFinalizers();
        }

        return GC.GetTotalMemory(forceFullCollection: false);
    }

    /// <summary>One configuration in this process: round 1 warms up, round 2 is measured. Prints one RESULT line.</summary>
    private static async Task<int> RetentionChild(Arm arm, string root, string holder, int width, bool counters)
    {
        var program = RetentionProgram(root, holder, width);
        var warm = await RetentionRunRound(program, arm, counters);
        warm.Program = null;
        Graph.Q1Reset();
        FullCollection();
        var round = await RetentionRunRound(program, arm, counters);
        var line = new StringBuilder($"RESULT {arm.Label} {root} {holder} {width}");
        if (counters)
        {
            foreach (var name in new[] { "SummaryMemberEvaluations", "DependencyAlgorithmSummaryComputations", "CompletedProviderSummariesKept", "CompletedProviderSummaryAdoptions", "RequiredAncestorSettlementFrames" })
                line.Append($" {name}={string.Join('/', round.Counters.Select(selection => selection.GetValueOrDefault(name)))}");
            line.Append($" published={round.Published}");
        }
        else
        {
            // Bind's scratch occurrence maps have process roots. Take both readings so the cost of those
            // maps and other probe roots is visible separately from the graph held by the program alone.
            var withProbe = FullCollection();
            Graph.Q1Reset();
            var alive = FullCollection();
            GC.KeepAlive(round.Program);
            round.Program = null;
            var released = FullCollection();
            line.Append($" allocated={string.Join('/', round.Allocated)} synchronous={string.Join('/', round.Synchronous.Select(static flag => flag ? 1 : 0))}"
                + $" results={string.Join('/', round.Results)} published={round.Published} withProbe={withProbe} alive={alive} released={released}");
        }

        Console.WriteLine(line);
        return round.Synchronous.All(static flag => flag) && round.Results.All(static result => result == "ok") ? 0 : 1;
    }

    private sealed record RetentionResult(string Arm, string Root, string Holder, int Width, IReadOnlyDictionary<string, string> Fields);

    private static RetentionResult RetentionChildProcess(string command, Arm arm, string root, string holder, int width)
    {
        var start = new ProcessStartInfo("dotnet")
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
        };
        foreach (var argument in new[] { typeof(Driver).Assembly.Location, command, arm.Label, root, holder, width.ToString(CultureInfo.InvariantCulture) })
            start.ArgumentList.Add(argument);
        // A non-concurrent workstation collector: every collection is a blocking one, in every child alike.
        start.Environment["DOTNET_gcConcurrent"] = "0";
        start.Environment["DOTNET_gcServer"] = "0";
        using var process = Process.Start(start)!;
        var output = process.StandardOutput.ReadToEnd();
        var error = process.StandardError.ReadToEnd();
        process.WaitForExit();
        var result = output.Split('\n').Select(static line => line.Trim()).FirstOrDefault(static line => line.StartsWith("RESULT ", StringComparison.Ordinal))
            ?? throw new InvalidOperationException($"{command} {arm.Label} {root} {holder} {width} printed no result (exit {process.ExitCode}):\n{output}\n{error}");
        if (process.ExitCode != 0) throw new InvalidOperationException($"{command} {arm.Label} {root} {holder} {width}: exit {process.ExitCode}: {result}\n{error}");
        var fields = result.Split(' ').Skip(5).Select(static field => field.Split('=', 2)).ToDictionary(static pair => pair[0], static pair => pair[1], StringComparer.Ordinal);
        return new(arm.Label, root, holder, width, fields);
    }

    private static Arm RetentionArm(string label) => RetentionArms.Single(arm => arm.Label == label);

    private static string KiB(long bytes) => (bytes / 1024.0).ToString("N0", CultureInfo.InvariantCulture);

    /// <summary>
    /// Every arm, module root and holder at each of <paramref name="widths"/>, each configuration in two child processes
    /// (allocation and heap; counters). Prints per selection the KiB allocated, the member evaluations, summaries kept and
    /// adopted, and after the run the entries published and the program's live heap: with it alive, and alive minus
    /// released. Differences are against today's route in the same configuration.
    /// </summary>
    private static int RetentionMatrix(int[] widths)
    {
        Console.WriteLine("== retention: allocation per selection (KiB, second round), member evaluations, kept / adopted, published entries, live heap");
        Console.WriteLine("   s0 is the first publication (the branch that completes the module); s1-s5 find it completed.");
        foreach (var root in RetentionRoots)
        foreach (var holder in RetentionHolders)
        {
            Console.WriteLine($"\n== module '{root}', branch {holder}");
            foreach (var width in widths)
            {
                Console.WriteLine($"   -- {width} members");
                RetentionResult? today = null;
                foreach (var arm in RetentionArms)
                {
                    var measured = RetentionChildProcess("retention-child", arm, root, holder, width);
                    var counted = RetentionChildProcess("retention-child-counters", arm, root, holder, width);
                    today ??= measured;
                    var allocated = measured.Fields["allocated"].Split('/').Select(long.Parse).ToArray();
                    var program = long.Parse(measured.Fields["alive"]) - long.Parse(measured.Fields["released"]);
                    var todayProgram = long.Parse(today.Fields["alive"]) - long.Parse(today.Fields["released"]);
                    var probeRoots = long.Parse(measured.Fields["withProbe"]) - long.Parse(measured.Fields["alive"]);
                    var aliveDelta = long.Parse(measured.Fields["alive"]) - long.Parse(today.Fields["alive"]);
                    if (measured.Fields["published"] != counted.Fields["published"])
                        throw new InvalidOperationException($"{arm.Label} {root} {holder} {width}: the two children published different entries.");
                    Console.WriteLine($"      {arm.Label,-13} KiB {string.Join(" / ", allocated.Select(KiB))}"
                        + $" | heap held by the program {KiB(program)} (vs today {(program - todayProgram >= 0 ? "+" : "")}{KiB(program - todayProgram)}; live heap vs today {(aliveDelta >= 0 ? "+" : "")}{KiB(aliveDelta)}) | additional live heap before clearing probe roots {KiB(probeRoots)} KiB");
                    // The deterministic part, one labelled line per configuration.
                    Console.WriteLine($"      {"",-13} counters {root}/{holder}/{width} {arm.Label}: evaluations {counted.Fields["SummaryMemberEvaluations"]}"
                        + $" | kept {counted.Fields["CompletedProviderSummariesKept"]} | adopted {counted.Fields["CompletedProviderSummaryAdoptions"]}"
                        + $" | published {counted.Fields["published"]} | frames {counted.Fields["RequiredAncestorSettlementFrames"]}");
                }
            }
        }

        return 0;
    }

    /// <summary>The commands of the retention measurement; null when <paramref name="args"/> names none of them.</summary>
    private static async Task<int?> RetentionCommand(string[] args)
    {
        switch (args[0])
        {
            case "retention-matrix":
                return RetentionMatrix(args.Length > 1 ? [.. args[1..].Select(int.Parse)] : [250, 1000, 4000]);
            case "retention-child" or "retention-child-counters":
                return await RetentionChild(RetentionArm(args[1]), args[2], args[3], int.Parse(args[4]), counters: args[0] == "retention-child-counters");
            default:
                return null;
        }
    }
}
