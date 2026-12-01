// The limits experiment (November 30, 2026): can the static-work charge of a later selection decide between
// acceptance and refusal? Every arm runs the same source through the PUBLIC engine entry; what differs is how the
// scratch build answers the output request for a completed module's resolved root.
using System.Text;
using KatLang;
using Graph = KatLang.PropertyDependencyGraphBuilder;
using Route = KatLang.PropertyDependencyGraphBuilder.Q1Route;
using Mode = KatLang.CompletedProviderSummaries.Mode;

internal static partial class Driver
{
    /// <summary>One way of answering the output request, in one share mode, with one summary memo (ViewProbe.cs).</summary>
    internal sealed record Arm(string Label, Route Route, Mode Mode, Graph.Q1MemoMode Memo = Graph.Q1MemoMode.Production);

    /// <summary>Today's route: the shipped empty shortcut for a module with no opens and no rows, the ordinary walk otherwise.</summary>
    private static readonly Arm Today = new("today", Route.Existing, Mode.Shared);

    /// <summary>The ordinary walk forced where today's route takes the shipped shortcut; the share is unchanged.</summary>
    private static readonly Arm Forced = new("forced-walk", Route.ForcedWalk, Mode.Shared);

    /// <summary>The bounded experimental candidate: an empty seed, without a walk, for the class of Q2.</summary>
    private static readonly Arm DirectArm = new("direct", Route.Direct, Mode.Shared);

    /// <summary>The A2 redirect for the class of Q2.</summary>
    private static readonly Arm RedirectArm = new("redirect", Route.Redirect, Mode.Shared);

    /// <summary>The reference without the share: no shortcut, no adoption, nothing kept.</summary>
    private static readonly Arm ReferenceArm = new("reference", Route.Existing, Mode.Unshared);

    private static readonly Arm[] LimitArms = [Today, Forced, DirectArm, RedirectArm, ReferenceArm];

    /// <summary>What the cancellation control does with the token both run options carry.</summary>
    internal sealed record Cancellation(string Label, int? AtMaterialization = null, long? AtCharge = null);

    /// <summary>
    /// One completed exposure run and its operation's ledger. <see cref="Work"/> is the work charged when exposure
    /// ended, the figure the Q1 sections quote; <see cref="Whole"/> is everything the operation's ledger was charged
    /// by the end of the run, which is what its work bound is compared with.
    /// </summary>
    internal sealed record Operation(bool Deferred, int Materialization, int Ordinal, long Work, long Whole, long Adapter, long Metadata, long Peak,
        long Storage, long WorkBound, long StorageBound, long FinalAdapter, long FinalMetadata, long FinalPeak, long FinalStorage);

    internal sealed record Limited(string Outcome, Operation[] Operations, Graph.Q1Refusal[] Refusals, int Materializations, int Downloads, long Charges,
        long[] ChargesAtStart, IReadOnlyDictionary<int, Graph.Q1FootprintCounts>? Footprints = null, IReadOnlyDictionary<string, long>? Paths = null)
    {
        public IEnumerable<Operation> Deferred => Operations.Where(static operation => operation.Deferred);

        public Operation? Of(int materialization) => Operations.FirstOrDefault(operation => operation.Deferred && operation.Materialization == materialization);

        /// <summary>Everything a host can see or the ledgers record, a refusal's charge included.</summary>
        public string Signature => Outcome + " # " + string.Join(' ', Operations.Select(static operation => operation.ToString()))
            + " # " + string.Join(' ', Refusals.Select(static refusal => refusal.ToString())) + $" # {Materializations} {Downloads}";

        /// <summary>The same without the two work figures, which are what the arms may differ in.</summary>
        public string SignatureWithoutWork => Outcome + " # " + string.Join(' ', Operations.Select(static operation => (operation with { Work = 0, Whole = 0 }).ToString()))
            + $" # {Materializations} {Downloads}";

        public string Works => string.Join('/', Deferred.Select(static operation => operation.Work)) + " whole " + string.Join('/', Deferred.Select(static operation => operation.Whole));
    }

    private static string Describe(RunResult result)
    {
        static string Errors(IReadOnlyList<KatLangError> errors)
            => string.Join(" | ", errors.Select(static error => $"{error.Code} at {(error.Span is { } span ? span.ToString() : "no position")}: {error.Message}"));
        return result switch
        {
            RunResult.Success success => "Success " + success.ToDisplayString().ReplaceLineEndings(" "),
            RunResult.EvalFailure failure => "EvalFailure " + Errors(failure.Errors),
            RunResult.ParseFailure failure => "ParseFailure " + Errors(failure.Errors),
            _ => result.GetType().Name,
        };
    }

    /// <summary>
    /// One run of <paramref name="program"/> through <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>.
    /// <paramref name="plan"/> replaces the work bound of one ledger, named by materialization attempt and ordinal (a
    /// scratch seam); <paramref name="limits"/> are the host's source-processing limits; <paramref name="cancellation"/>
    /// gives both tokens of the run options one source and may cancel it.
    /// </summary>
    internal static async Task<Limited> RunPublic(Prog program, Arm arm, Func<int, int, long?>? plan = null, SourceProcessingLimits? limits = null,
        Cancellation? cancellation = null)
    {
        Graph.Q1Reset();
        Graph.Q1Mode = arm.Route;
        Graph.Q1Memo = arm.Memo;
        Graph.Q1Oracles = false;
        Graph.Q1LivePurity = false;
        Graph.Q1Case = $"{program.Name}|{arm.Label}";
        Graph.Q1CaseInClass = program.InClass;
        Graph.Q1WorkBoundPlan = plan;
        using var source = new CancellationTokenSource();
        // The settlement charges made when each materialization starts: its own are the ones after them.
        var chargesAtStart = new List<long>();
        Graph.Q1MaterializationObserver = index =>
        {
            chargesAtStart.Add(Graph.Q1Charges);
            if (index == cancellation?.AtMaterialization) source.Cancel();
        };
        if (cancellation?.AtCharge is { } charge)
            Graph.Q1ChargeObserver = (_, ordinal) => { if (ordinal == charge) source.Cancel(); };
        var downloads = 0;
        var options = new RunOptions
        {
            AllowedHosts = [Host],
            DownloadCode = (url, _) =>
            {
                downloads++;
                var name = url[$"https://{Host}/".Length..^".kat".Length];
                return program.Library.TryGetValue(name, out var text) ? ValueTask.FromResult(text) : throw new InvalidOperationException($"404: {url}");
            },
            SourceProcessingLimits = limits,
            SourceProcessingCancellationToken = cancellation is null ? default : source.Token,
            EvaluationCancellationToken = cancellation is null ? default : source.Token,
        };
        string outcome;
        var saved = CompletedProviderSummaries.ModeForTesting.Value;
        CompletedProviderSummaries.ModeForTesting.Value = arm.Mode;
        try { outcome = Describe(await KatLangEngine.RunAsync(program.Source, options)); }
        catch (OperationCanceledException error)
        {
            outcome = $"cancelled ({error.GetType().Name}, {(error.CancellationToken == source.Token ? "the run's token" : "another token")})";
        }
        catch (Exception error) { outcome = $"threw {error.GetType().Name}: {error.Message}"; }
        finally { CompletedProviderSummaries.ModeForTesting.Value = saved; }

        var operations = Graph.Q1Ledgers.Zip(Graph.Q1Bounds, static (snapshot, ledger) => new Operation(snapshot.Deferred,
            ledger?.Q1Cell.Materialization ?? -1, ledger?.Q1Cell.Ordinal ?? -1, snapshot.Work, ledger?.WorkCharged ?? -1,
            snapshot.Adapter, snapshot.Metadata, snapshot.Peak, snapshot.Storage, ledger?.Q1Cell.Bound ?? -1, ledger?.Q1StorageBound ?? -1,
            ledger?.AdapterWork ?? -1, ledger?.MetadataUnits ?? -1, ledger?.PeakStorageUnits ?? -1, ledger?.StorageUnits ?? -1)).ToArray();
        var seen = new Limited(outcome, operations, [.. Graph.Q1Refusals], Graph.Q1Materializations, downloads, Graph.Q1Charges, [.. chargesAtStart],
            new SortedDictionary<int, Graph.Q1FootprintCounts>(Graph.Q1Footprints), new SortedDictionary<string, long>(Graph.Q1Paths, StringComparer.Ordinal));
        Graph.Q1LimitReset();
        return seen;
    }

    // ── The corpus: owner-sensitive modules under holders that read them more than once ──────────

    private const string MinimalMembers = "public FB(x) = {\n    Inner = {\n        public Y = x\n    }\n    Inner.Y\n}\n";

    private static IEnumerable<Module> LimitModules()
    {
        yield return new("minimal", MinimalMembers, ["L.FB(n)"]);
        yield return new("callers", MinimalMembers + "public F0(x) = FB(x) + 1\npublic F1(x) = F0(x) + FB(1)\n", ["L.FB(n)", "L.F0(n)", "L.F1(n)"]);
        yield return new("chain", "public M0(x) = {\n    Inner = {\n        public Y = x\n    }\n    Inner.Y\n}\n"
            + string.Concat(Enumerable.Range(1, 4).Select(static i => $"public M{i}(x) = {{\n    Inner = {{\n        public Y = x + M{i - 1}(x)\n    }}\n    Inner.Y\n}}\n")),
            ["L.M4(n)", "L.M2(n)", "L.M0(n)"]);
        yield return new("mutual", "public E(x) = {\n    Inner = {\n        public Y = if(x <= 0, 0, O(x - 1))\n    }\n    Inner.Y\n}\n"
            + "public O(x) = {\n    Inner = {\n        public Y = if(x <= 0, 1, E(x - 1))\n    }\n    Inner.Y\n}\n", ["L.E(n)", "L.O(n)"]);
        yield return new("deepowner", "public FB(x) = {\n    A(a) = {\n        B(b) = {\n            Inner = {\n                public Y = x + a + b\n            }\n            Inner.Y\n        }\n        B(a)\n    }\n    A(x)\n}\n",
            ["L.FB(n)"]);
        yield return new("hold", LoadT2 + "public FB(x) = {\n    Hold = x + 1\n    T2.Q(x) + Hold\n}\npublic F0(x) = FB(x) + 1\n", ["L.FB(n)", "L.F0(n)"], HasT2: true);
        yield return new("ownedpath", LoadT2 + "public FB(x) = {\n    Hold = x + T2.Q(x)\n    Inner = {\n        public Y = Hold + T2.Z\n        public W = Y + x\n    }\n    Inner.W + Inner.Y\n}\n",
            ["L.FB(n)"], HasT2: true);
        yield return new("branching", "P0 = { public A(x) = x + 1 }\nP1 = { public A(x) = P0.A(1) + 1 }\n"
            + string.Concat(Enumerable.Range(2, 5).Select(static i => $"P{i} = {{ public A(x) = P{i - 1}.A(1) + P{i - 2}.A(1) }}\n"))
            + "public Top(x) = {\n    Inner = {\n        public Y = x + P6.A(x)\n    }\n    Inner.Y\n}\npublic Low(x) = P3.A(x) + Top(x)\n", ["L.Top(n)", "L.Low(n)"]);
        yield return new("sibling", "public FB(x) = {\n    Inner = {\n        public Y = x\n        public Z = Y + x\n    }\n    Other = {\n        public U = Inner.Z + x\n    }\n    Inner.Y + Other.U\n}\npublic F0(x) = FB(x) + FB(x + 1)\n",
            ["L.FB(n)", "L.F0(n)"]);
        // The module member that reads the owner-bound member of a NESTED module with a literal row (Q1's second way).
        yield return new("nestedliteral", $"T4 = load('{Url("litmod")}')\npublic F0(x) = T4.FB(x) + 1\npublic F1(x) = F0(x) + T4.FB(1)\n", ["L.F0(n)", "L.F1(n)"],
            More: new Dictionary<string, string> { ["litmod"] = MinimalMembers + "7\n" });
        // A member under seventeen owners of its own: one more than a footprint or an absence record holds.
        yield return new("seventeen", "public FB(x) = {\n" + Owners(17, 1, static inner => inner + "Inner = {\n" + inner + "    public Y = x" + OwnerSum(17) + "\n" + inner + "}\n" + inner + "Inner.Y\n", "x") + "}\n",
            ["L.FB(n)"]);
    }

    private static string OwnerSum(int owners) => string.Concat(Enumerable.Range(1, owners).Select(static owner => $" + p{owner}"));

    /// <summary><paramref name="owners"/> nested owners <c>O{j}(p{j})</c>, each called by the level above it; <paramref name="body"/> writes the innermost rows.</summary>
    private static string Owners(int owners, int depth, Func<string, string> body, string outermostArgument)
    {
        var text = new StringBuilder();
        for (var owner = 1; owner <= owners; owner++)
            text.Append(' ', 4 * (depth + owner - 1)).Append($"O{owner}(p{owner}) = {{\n");
        text.Append(body(new string(' ', 4 * (depth + owners))));
        for (var owner = owners; owner >= 1; owner--)
        {
            text.Append(' ', 4 * (depth + owner - 1)).Append("}\n");
            text.Append(' ', 4 * (depth + owner - 1)).Append(owner > 1 ? $"O{owner}({owner})\n" : $"O1({outermostArgument})\n");
        }

        return text.ToString();
    }

    private static IEnumerable<(string Id, Func<string, string> Text, bool Shipped)> LimitRoots()
    {
        // The shipped shortcut's class: today's route skips the walk, the forced walk makes it.
        yield return ("none", static members => members, true);
        // The class of Q2: today's route walks, the direct candidate and the redirect do not.
        yield return ("literal", static members => members + "7\n", false);
        yield return ("open", static members => $"open '{Url("tiny2")}'\n" + members, false);
    }

    private static IEnumerable<(string Id, Func<Module, int, string> Body)> LimitHolders()
    {
        var lib = Url("lib");
        var tiny = Url("tiny");
        static string Read(Module m, int index, string holder = "L", string argument = "n")
            => m.Reads[index % m.Reads.Length].Replace("L.", holder + ".", StringComparison.Ordinal).Replace("(n)", $"({argument})", StringComparison.Ordinal);
        var load = $"    L = load('{lib}')\n";
        yield return ("row", (m, i) => load + $"    {Read(m, i)}\n");
        yield return ("lazy-second-read", (m, i) => load + $"    Unused = {Read(m, i + 1)}\n    {Read(m, i)}\n");
        yield return ("sibling-chain", (m, i) => load + $"    P1 = {Read(m, i)} + 1\n    P2 = P1 + {Read(m, i + 1)}\n    P3 = P2 + P1 + {Read(m, i)}\n    P3\n");
        yield return ("forward", (m, i) => load + $"    P1 = P2 + {Read(m, i)}\n    P2 = P3 + {Read(m, i + 1)}\n    P3 = {Read(m, i)}\n    P1\n");
        yield return ("nested-readers", (m, i) => load + $"    A = {{\n        public P = {Read(m, i)}\n    }}\n    B = {{\n        public Q = {{\n            public R = {Read(m, i + 1)}\n        }}\n    }}\n"
            + $"    A.P + B.Q.R + {Read(m, i)}\n");
        yield return ("function", (m, i) => load + $"    H(y) = {Read(m, i, argument: "y")} + n\n    H(n) + H(1)\n");
        yield return ("component", (m, i) => load + $"    E(k) = if(k <= 0, {Read(m, i)}, O(k - 1))\n    O(k) = if(k <= 0, 0, E(k - 1)) + {Read(m, i + 1)}\n    E(2)\n");
        yield return ("owner-nest", (m, i) => load + $"    A(a) = {{\n        B(b) = {{\n            C(c) = {Read(m, i)} + a + b + c\n            C(1)\n        }}\n        B(2)\n    }}\n    A(n) + {Read(m, i + 1)}\n");
        yield return ("inner-capture", (m, i) => load + $"    A = {{\n        Inner = {{\n            public Y = {Read(m, i)} + n\n        }}\n        public Z = Inner.Y + {Read(m, i + 1)}\n    }}\n    A.Z\n");
        yield return ("open-walk", (m, i) => $"    open '{tiny}'\n" + load + $"    P = W(n) + {Read(m, i)}\n    Q = V + P + {Read(m, i + 1)}\n    Q\n");
        yield return ("two-holders", (m, i) => load + $"    M = load('{lib}')\n    {Read(m, i)} + {Read(m, i + 1, "M")}\n");
        // Seventeen nested owners around the read, each parameter read: one more than a footprint records.
        yield return ("seventeen-owners", (m, i) => load + Owners(17, 1, inner => inner + Read(m, i) + OwnerSum(17) + "\n", "n")[..^"    O1(n)\n".Length]
            + $"    O1(n) + {Read(m, i + 1)}\n");
        // THE DISCRIMINATING SHAPE: sixteen owners, exactly what a footprint records, around a branching chain whose
        // first link reads the member. A walked resolved view adds one membership to every settlement that reaches it.
        yield return ("sixteen-owner-chain", (m, i) => load + Owners(16, 1, inner => inner + $"P0 = {{ public A(x) = {Read(m, i, argument: "x")}{OwnerSum(16)} }}\n"
            + inner + "P1 = { public A(x) = P0.A(1) + 1 }\n"
            + string.Concat(Enumerable.Range(2, 5).Select(link => inner + $"P{link} = {{ public A(x) = P{link - 1}.A(1) + P{link - 2}.A(1) }}\n"))
            + inner + "P6.A(1)\n", "1")[..^"    O1(1)\n".Length]
            + $"    {Read(m, i + 1)} + O1(1) * 0\n");
    }

    internal static IEnumerable<Prog> LimitCorpus()
    {
        foreach (var module in LimitModules())
        foreach (var (rootId, rootText, shipped) in LimitRoots())
        foreach (var (holderId, body) in LimitHolders())
        {
            var library = new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = rootText(module.Text) };
            foreach (var (name, more) in module.More ?? new Dictionary<string, string>()) library[name] = more;
            yield return new($"limits/{module.Id}/{rootId}/{holderId}", Families(index => body(module, index)), library, InClass: !shipped);
        }
    }

    // ── A later selection at its admitted work bound ────────────────────────

    /// <summary>
    /// The branching chain of <paramref name="links"/> links under seventeen owners (the source shape whose settlement
    /// frames outgrow the work bound: ExposureSettlementFrameChargeTests), written inside the SECOND branch of a
    /// program whose first branch has already completed the module both hold. The second branch reads the
    /// owner-bound member twice, as the Q1 witness does, and declares <paramref name="padding"/> constant rows: each
    /// adds admitted nodes and edges, and with them 1,024 units of work bound apiece, at a small cost in work.
    /// </summary>
    internal static Prog LimitHeavy(string root, int links, int padding)
    {
        var lib = Url("lib");
        // "<root>@<owners>": the number of nested owners (seventeen unless written).
        var name = root;
        var owners = 17;
        if (root.Split('@') is [var before, var count]) (root, owners) = (before, int.Parse(count));
        // "<root>+inside": the chain's first link reads the module member too, under every owner.
        var inside = root.EndsWith("+inside", StringComparison.Ordinal);
        if (inside) root = root[..^"+inside".Length];
        var chain = new StringBuilder();
        chain.Append(Owners(owners, 1, inner =>
        {
            var lines = new StringBuilder();
            lines.Append(inner).Append($"P0 = {{ public A(x) = {(inside ? "L.FB(x)" : "x")}{OwnerSum(owners)} }}\n");
            lines.Append(inner).Append("P1 = { public A(x) = P0.A(1) + 1 }\n");
            for (var link = 2; link <= links; link++)
                lines.Append(inner).Append($"P{link} = {{ public A(x) = P{link - 1}.A(1) + P{link - 2}.A(1) }}\n");
            lines.Append(inner).Append($"P{links}.A(1)\n");
            return lines.ToString();
        }, "1"));
        // The declaration only: the branch's own row calls it.
        var declaration = chain.ToString()[..^"    O1(1)\n".Length];
        var source = $"G0(0) = 0\nG0(n) = {{\n    L = load('{lib}')\n    L.FB(n)\n}}\n"
            + $"G1(0) = 0\nG1(n) = {{\n    L = load('{lib}')\n    Unused = L.FB(n)\n" + declaration
            + string.Concat(Enumerable.Range(0, padding).Select(static index => $"    Q{index} = {index}\n"))
            + "    L.FB(n) + O1(1) * 0\n}\nG0(1)\nG1(1)\n";
        var members = root switch
        {
            "none" => MinimalMembers,
            "literal" => MinimalMembers + "7\n",
            "open" => $"open '{Url("tiny2")}'\n" + MinimalMembers,
            _ => throw new ArgumentOutOfRangeException(nameof(root)),
        };
        return new($"heavy/{name}/{links}/{padding}", source,
            new Dictionary<string, string>(StringComparer.Ordinal) { ["lib"] = members, ["tiny2"] = Tiny2 }, InClass: root != "none");
    }

    /// <summary>Programs kept as files: every subdirectory holds <c>main.kat</c> and its modules, <c>name.kat</c> for <c>load('…/name.kat')</c>.</summary>
    internal static IEnumerable<Prog> LimitFiles(string directory)
    {
        foreach (var folder in Directory.EnumerateDirectories(directory).Order(StringComparer.Ordinal))
        {
            var main = Path.Combine(folder, "main.kat");
            if (!File.Exists(main)) continue;
            var library = Directory.EnumerateFiles(folder, "*.kat").Where(file => !string.Equals(file, main, StringComparison.OrdinalIgnoreCase))
                .ToDictionary(static file => Path.GetFileNameWithoutExtension(file), static file => File.ReadAllText(file).ReplaceLineEndings("\n"), StringComparer.Ordinal);
            yield return new("files/" + Path.GetFileName(folder), File.ReadAllText(main).ReplaceLineEndings("\n"), library);
        }
    }

    /// <summary>
    /// Every program on every arm through the public engine: the public outcome, every ledger field of every
    /// operation and the bounds it ran under. Reports each program whose arms differ, and how. Returns the number of
    /// programs that are not deterministic on today's route.
    /// </summary>
    private static async Task<int> LimitScan(IEnumerable<Prog> programs, bool verbose)
    {
        var total = 0;
        var findings = 0;
        var leastRoom = long.MaxValue;
        var leastRoomProgram = "";
        foreach (var program in programs)
        {
            total++;
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in LimitArms) runs[arm] = await RunPublic(program, arm);
            var today = runs[Today];
            Count(today.Outcome.StartsWith("Success", StringComparison.Ordinal) ? "limits: programs that succeed today"
                : "limits: programs with another outcome today: " + (today.Outcome.Length > 60 ? today.Outcome[..60] : today.Outcome));
            if ((await RunPublic(program, Today)).Signature != today.Signature)
            {
                findings++;
                Report($"NOT DETERMINISTIC [{program.Name}]");
            }

            foreach (var arm in LimitArms.Skip(1))
            {
                var other = runs[arm];
                var what = $"limits: {arm.Label} / today";
                if (other.Outcome != today.Outcome)
                {
                    Count($"{what}: DIFFERENT public outcome");
                    Report($"{what} [{program.Name}] outcome: {today.Outcome} / {other.Outcome}");
                }
                else if (other.SignatureWithoutWork != today.SignatureWithoutWork)
                {
                    Count($"{what}: DIFFERENT ledger field other than work, or bound");
                    Report($"{what} [{program.Name}] other field:\n   {today.SignatureWithoutWork}\n   {other.SignatureWithoutWork}");
                }
                else if (!other.Operations.SequenceEqual(today.Operations) || !other.Refusals.SequenceEqual(today.Refusals))
                {
                    Count($"{what}: DIFFERENT static work");
                    Report($"{what} [{program.Name}] work: {today.Works} / {other.Works}");
                    foreach (var delta in today.Deferred.Zip(other.Deferred, static (left, right) => right.Whole - left.Whole).Where(static delta => delta != 0))
                        Count($"{what}: static work per selection {delta:+0;-0}");
                }
                else Count($"{what}: same");
            }

            foreach (var operation in today.Deferred)
            {
                var room = operation.WorkBound - operation.Whole;
                if (room >= leastRoom) continue;
                leastRoom = room;
                leastRoomProgram = $"{program.Name}: {operation.Whole} units of work under the bound {operation.WorkBound}";
            }

            if (!verbose) continue;
            Console.WriteLine($"{program.Name}: {today.Outcome}");
            foreach (var arm in LimitArms)
                Console.WriteLine($"   {arm.Label,-12} work {runs[arm].Works}; bounds {string.Join('/', runs[arm].Deferred.Select(static o => o.WorkBound))}; "
                    + $"peak {string.Join('/', runs[arm].Deferred.Select(static o => o.Peak))}; settlement charges {runs[arm].Charges}"
                    + (runs[arm].Refusals.Length > 0 ? "; refused at " + runs[arm].Refusals[0] : ""));
        }

        Console.WriteLine($"\n== {total} programs ==");
        foreach (var (key, value) in Tally) Console.WriteLine($"  {value,7}  {key}");
        Console.WriteLine($"\n== the least room a selection left under its work bound, today's route ==\n  {leastRoom}  {leastRoomProgram}");
        Console.WriteLine($"\n== reports ({Reports.Count}) ==");
        foreach (var report in Reports.Take(200)) Console.WriteLine("  " + report);
        return findings;
    }

    /// <summary>
    /// ADJACENT WORK BOUNDS (scratch seam): the work bound of the ledger materialization <paramref name="target"/>
    /// charges is replaced by the values immediately below, at and above each measured whole charge, and each
    /// arm's public outcome is recorded. Then the first bound at which two arms disagree, with the refusal's
    /// diagnostic and the charge it stopped at. Returns 1 when the arms disagree at some bound.
    /// </summary>
    private static async Task<int> LimitBoundary(Prog program, int target, Arm[]? armList = null)
    {
        var LimitArms = armList ?? Driver.LimitArms;
        Console.WriteLine($"--- {program.Name}\n{program.Source}\n--- lib\n{program.Library.GetValueOrDefault("lib")}");
        var free = new Dictionary<Arm, Limited>();
        foreach (var arm in LimitArms) free[arm] = await RunPublic(program, arm);
        Console.WriteLine($"\n== admitted bound: materialization {target} of {free[Today].Materializations}");
        foreach (var arm in LimitArms)
        {
            var operation = free[arm].Of(target) ?? throw new InvalidOperationException($"{arm.Label} did not complete materialization {target}: {free[arm].Outcome}");
            Console.WriteLine($"   {arm.Label,-12} {free[arm].Outcome}; work when exposure ended {operation.Work}, of the whole operation {operation.Whole}; "
                + $"other fields ({operation.Adapter}, {operation.Metadata}, {operation.Peak}, {operation.Storage}); "
                + $"work bound {operation.WorkBound}; storage bound {operation.StorageBound}; room {operation.WorkBound - operation.Whole}");
        }

        var ordinal = free[Today].Of(target)!.Ordinal;
        if (LimitArms.Any(arm => free[arm].Of(target)!.Ordinal != ordinal)) throw new InvalidOperationException("The arms charge different ledgers.");
        var works = LimitArms.Select(arm => free[arm].Of(target)!.Whole).ToArray();
        // Every bound next to a charge some arm makes: between two of them no arm changes its answer.
        var bounds = works.Distinct().SelectMany(static work => new[] { work - 1, work, work + 1 }).Distinct().Order().ToArray();
        Console.WriteLine($"\n== replaced work bound of that ledger: {string.Join(", ", bounds)}");
        string? firstDifference = null;
        foreach (var bound in bounds)
        {
            var line = new StringBuilder($"   bound {bound}:");
            var forced = bound;
            var outcomes = new List<string>();
            foreach (var arm in LimitArms)
            {
                var seen = await RunPublic(program, arm, (materialization, ledger) => materialization == target && ledger == ordinal ? forced : null);
                var refusal = seen.Refusals.FirstOrDefault();
                // The bound is inclusive: an arm is accepted exactly when it covers the operation's whole charge.
                if ((refusal is null) != (forced >= free[arm].Of(target)!.Whole))
                    throw new InvalidOperationException($"{arm.Label} at bound {forced}: the refusal does not follow the operation's whole charge.");
                outcomes.Add(seen.Outcome);
                line.Append($" {arm.Label} {(refusal is null ? "accepts" : "REFUSES")};");
                if (refusal is not null && firstDifference is null && works.Any(work => work <= forced))
                    firstDifference = $"bound {forced}: {arm.Label} is refused where another arm is accepted.\n      public outcome: {seen.Outcome}\n      charge: {refusal}";
            }

            Console.WriteLine(line + (outcomes.Distinct().Count() == 1 ? "  (one outcome)" : "  DIFFERENT OUTCOMES"));
        }

        Console.WriteLine(firstDifference is null
            ? "\n== no bound separates the arms: every arm charges this operation the same work"
            : "\n== first differing public outcome\n   " + firstDifference);
        return firstDifference is null ? 0 : 1;
    }

    /// <summary>
    /// THE ADMITTED BOUND, REACHED THROUGH SOURCE: for <paramref name="root"/> and <paramref name="links"/>, the
    /// smallest number of padding rows at which each arm's second selection is accepted, the outcome with one row
    /// less, and what the accepted run left under its bound. Padding moves the bound in the only way anything can:
    /// by the admitted nodes and edges. Returns 1 when the arms need different padding or differ one row below it.
    /// </summary>
    private static async Task<int> LimitReach(string root, int links, int maximum)
    {
        Console.WriteLine($"== root '{root}', {links} links under seventeen owners, second selection");
        var results = new List<string>();
        foreach (var arm in LimitArms)
        {
            async Task<Limited> At(int padding) => await RunPublic(LimitHeavy(root, links, padding), arm);
            var top = await At(maximum);
            if (top.Refusals.Length > 0 || !top.Outcome.StartsWith("Success", StringComparison.Ordinal))
            {
                Console.WriteLine($"   {arm.Label,-12} still not accepted with {maximum} padding rows: {top.Outcome}");
                results.Add("unreached");
                continue;
            }

            var bottom = await At(0);
            if (bottom.Refusals.Length == 0)
            {
                var whole = bottom.Of(1)!;
                Console.WriteLine($"   {arm.Label,-12} accepted without padding: {bottom.Outcome}; whole work {whole.Whole} under the bound {whole.WorkBound} (room {whole.WorkBound - whole.Whole})");
                results.Add($"0|{bottom.Outcome}|{whole.Whole}|{whole.WorkBound}");
                continue;
            }

            var (refused, accepted) = (0, maximum);
            while (accepted - refused > 1)
            {
                var middle = refused + (accepted - refused) / 2;
                if ((await At(middle)).Refusals.Length == 0) accepted = middle;
                else refused = middle;
            }

            var (first, below) = (await At(accepted), await At(refused));
            var operation = first.Of(1)!;
            var refusal = below.Refusals[0];
            Console.WriteLine($"   {arm.Label,-12} first accepted with {accepted} padding rows: {first.Outcome}; whole work {operation.Whole} under the bound {operation.WorkBound} "
                + $"(room {operation.WorkBound - operation.Whole})");
            Console.WriteLine($"   {"",-12} with {refused}: {below.Outcome}");
            Console.WriteLine($"   {"",-12} refused charge: {refusal}");
            results.Add($"{accepted}|{first.Outcome}|{operation.Whole}|{operation.WorkBound}|{below.Outcome}|{refusal}");
        }

        var agree = results.Distinct().Count() == 1;
        Console.WriteLine(agree ? "   every arm agrees: the same padding, outcomes, work, bound and refused charge" : "   THE ARMS DIFFER");
        return agree ? 0 : 1;
    }

    /// <summary>
    /// ADJACENT SOURCE SIZES: the heavy program of <paramref name="root"/> at each chain length from
    /// <paramref name="from"/> to <paramref name="to"/>, on every arm, under the bound admission gives it. Stops after
    /// the first length at which the arms' public outcomes differ and prints them in full. Returns 1 when one differs.
    /// </summary>
    private static async Task<int> LimitLinks(string root, int from, int to)
    {
        Console.WriteLine($"== root '{root}': second selection by chain length, every arm under its admitted bound");
        for (var links = from; links <= to; links++)
        {
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in LimitArms) runs[arm] = await RunPublic(LimitHeavy(root, links, 0), arm);
            Console.WriteLine($"   {links} links: " + string.Join("; ", LimitArms.Select(arm => runs[arm].Of(1) is { } operation
                ? $"{arm.Label} accepts, {operation.Whole} of {operation.WorkBound}"
                : $"{arm.Label} REFUSED at {runs[arm].Refusals.FirstOrDefault()?.Bound}")));
            if (runs.Values.Select(static run => run.Outcome).Distinct().Count() == 1) continue;
            Console.WriteLine($"\n== first differing public outcome: {links} links ({LimitHeavy(root, links, 0).Name})");
            var completed = new List<Operation>();
            foreach (var arm in LimitArms)
            {
                Console.WriteLine($"   {arm.Label,-12} {runs[arm].Outcome}");
                if (runs[arm].Refusals.FirstOrDefault() is { } refusal)
                {
                    Console.WriteLine($"   {"",-12} refused charge: {refusal}; settlement charges made {runs[arm].Charges}");
                    // What the operation would have been charged: the same run with that one ledger's bound lifted (scratch seam).
                    var lifted = await RunPublic(LimitHeavy(root, links, 0), arm, (materialization, ledger)
                        => materialization == refusal.Materialization && ledger == refusal.Ordinal ? long.MaxValue / 2 : null);
                    Console.WriteLine($"   {"",-12} with that ledger's bound lifted: {lifted.Outcome}; whole work {lifted.Of(1)?.Whole}; settlement charges made {lifted.Charges}");
                    completed.Add(lifted.Of(1) ?? throw new InvalidOperationException(lifted.Outcome));
                }
                else if (runs[arm].Of(1) is { } operation)
                {
                    completed.Add(operation);
                    Console.WriteLine($"   {"",-12} whole work {operation.Whole} under the bound {operation.WorkBound}; other fields ({operation.Adapter}, {operation.Metadata}, {operation.Peak}, {operation.Storage}); "
                        + $"settlement charges made {runs[arm].Charges}");
                }
            }

            if (completed.Count != LimitArms.Length || completed.Select(static op => op with { Work = 0, Whole = 0, WorkBound = 0 }).Distinct().Count() != 1)
                throw new InvalidOperationException("Completing the same selection on every arm changed a non-work ledger field.");
            var refused = runs.Values.SelectMany(static run => run.Refusals).Distinct().Single();
            Console.WriteLine($"   At refusal (adapter, metadata, peak, storage): ({refused.Adapter}, {refused.Metadata}, {refused.Peak}, {refused.Storage}) on every refused arm.");
            return 1;
        }

        Console.WriteLine("\n== no chain length in the range separates the arms");
        return 0;
    }

    /// <summary>
    /// THE FOOTPRINT BOUND: the heavy program of <paramref name="root"/> at <paramref name="links"/> links under each
    /// number of owners from <paramref name="from"/> to <paramref name="to"/>, with every arm's whole work and
    /// settlement charges. A settlement's footprint records at most sixteen bound-owner memberships
    /// (SettlementShare.MaxFootprint). Returns the number of owner counts at which the arms' work differs.
    /// </summary>
    private static async Task<int> LimitOwners(string root, int links, int from, int to)
    {
        Console.WriteLine($"== root '{root}', {links} links: second selection by number of nested owners (whole work, settlement charges)");
        var differing = 0;
        for (var owners = from; owners <= to; owners++)
        {
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in LimitArms) runs[arm] = await RunPublic(LimitHeavy($"{root}@{owners}", links, 0), arm);
            var differs = runs.Values.Select(static run => run.Of(1)?.Whole).Distinct().Count() > 1;
            if (differs) differing++;
            Console.WriteLine($"   {owners} owners: " + string.Join("; ", LimitArms.Select(arm => $"{arm.Label} {runs[arm].Of(1)?.Whole} ({runs[arm].Charges})"))
                + (differs ? "  <-- differs" : ""));
        }

        return differing;
    }

    /// <summary>The smallest value of one host limit at which <paramref name="arm"/> still returns <paramref name="expected"/>, with the outcome one below it.</summary>
    private static async Task<(long Accepted, string Below)> Threshold(Prog program, Arm arm, string expected, Func<long, SourceProcessingLimits> limit, long supported)
    {
        if ((await RunPublic(program, arm, limits: limit(supported))).Outcome != expected)
            throw new InvalidOperationException("The supported maximum does not give the unlimited outcome.");
        long refused = 0, accepted = supported;
        while (accepted - refused > 1)
        {
            var middle = refused + (accepted - refused) / 2;
            if ((await RunPublic(program, arm, limits: limit(middle))).Outcome == expected) accepted = middle;
            else refused = middle;
        }

        return (accepted, refused == 0 ? "(no positive value is refused)" : (await RunPublic(program, arm, limits: limit(refused))).Outcome);
    }

    /// <summary>
    /// THE SUPPORTED HOST LIMITS as controls: for each source-processing limit a host can set, the smallest value at
    /// which each arm still returns the unlimited outcome, and what one unit less returns. Returns the number of
    /// limits on which the arms disagree.
    /// </summary>
    private static async Task<int> LimitHost(Prog program)
    {
        var limits = new (string Name, Func<long, SourceProcessingLimits> Limit, long Supported)[]
        {
            ("MaxStaticStructureBytes", static value => new() { MaxStaticStructureBytes = value }, SourceProcessingLimits.MaxSupportedStaticStructureBytes),
            ("MaxAggregateSourceLength", static value => new() { MaxAggregateSourceLength = value }, SourceProcessingLimits.MaxSupportedAggregateSourceLength),
            ("MaxSourceLength", static value => new() { MaxSourceLength = (int)value }, SourceProcessingLimits.MaxSupportedSourceLength),
            ("MaxModuleCount", static value => new() { MaxModuleCount = (int)value }, SourceProcessingLimits.MaxSupportedModuleCount),
            ("MaxModuleDepth", static value => new() { MaxModuleDepth = (int)value }, SourceProcessingLimits.MaxSupportedModuleDepth),
            ("MaxDiagnosticCount", static value => new() { MaxDiagnosticCount = (int)value }, SourceProcessingLimits.MaxSupportedDiagnosticCount),
        };
        var differing = 0;
        Console.WriteLine($"--- {program.Name}");
        foreach (var (name, limit, supported) in limits)
        {
            Console.WriteLine($"== {name} (supported maximum {supported})");
            var seen = new List<string>();
            foreach (var arm in LimitArms)
            {
                var expected = (await RunPublic(program, arm)).Outcome;
                var (accepted, below) = await Threshold(program, arm, expected, limit, supported);
                seen.Add($"{accepted}|{below}|{expected}");
                Console.WriteLine($"   {arm.Label,-12} smallest accepted value {accepted}; one less: {below}");
            }

            if (seen.Distinct().Count() == 1) Console.WriteLine("   every arm agrees");
            else { differing++; Console.WriteLine("   THE ARMS DIFFER"); }
        }

        return differing;
    }

    // The actual host envelope at the first byte at which the direct candidate succeeds.
    // Repeat both adjacent settings on all routes, allowing each one to reach its own first refusal.
    private static async Task<int> LimitEnvelope(Prog program)
    {
        static SourceProcessingLimits Envelope(long bytes) => new() { MaxStaticStructureBytes = bytes };
        var (accepted, _) = await Threshold(program, DirectArm, "Success 1 1", Envelope, SourceProcessingLimits.MaxSupportedStaticStructureBytes);
        if (accepted != 2248704) throw new InvalidOperationException($"The first accepting envelope moved to {accepted} bytes.");
        foreach (var bytes in new[] { accepted - 1, accepted })
        {
            Console.WriteLine($"== MaxStaticStructureBytes {bytes}");
            foreach (var arm in LimitArms)
            {
                var seen = await RunPublic(program, arm, limits: Envelope(bytes));
                Console.WriteLine($"   {arm.Label,-12} {seen.Outcome}");
                var shouldAccept = bytes == accepted && (arm == DirectArm || arm == RedirectArm);
                var candidate = arm == DirectArm || arm == RedirectArm;
                var reason = candidate ? "metadata storage bound (35135 slots)" : "work bound (1147904)";
                if (shouldAccept ? seen.Outcome != "Success 1 1"
                    : !(seen.Outcome.StartsWith("EvalFailure StaticStructureLimitExceeded at [84:1, 84:6)", StringComparison.Ordinal)
                        && seen.Outcome.Contains(reason, StringComparison.Ordinal)))
                    throw new InvalidOperationException($"Unexpected public outcome on {arm.Label} with {bytes} bytes.");
                if (seen.Refusals.FirstOrDefault() is { } refusal)
                    Console.WriteLine($"                {refusal}");
            }
        }
        return 0;
    }

    // The six empty-module cases in the original Q1 sweep, using the public engine in place of manual materialization.
    private static async Task<int> LimitSix(bool beforeAbsenceRecord)
    {
        foreach (var name in new[] { "minimal/none/lazy-second-read", "ownedpath/none/lazy-second-read", "nestedliteral/none/twice",
                     "nestedliteral/none/lazy-second-read", "nestedliteral/none/root-also", "nestedliteral/none/all-members" })
        {
            var program = Corpus().Single(program => program.Name == name);
            var today = await RunPublic(program, Today);
            var forced = await RunPublic(program, Forced);
            var reference = await RunPublic(program, ReferenceArm);
            if (forced.Signature != reference.Signature || forced.SignatureWithoutWork != today.SignatureWithoutWork)
                throw new InvalidOperationException($"The independent walk disagrees with the reference, or a non-work control changed in {name}.");
            var deltas = forced.Deferred.Zip(today.Deferred, static (walk, shipped) => walk.Whole - shipped.Whole).ToArray();
            var delta = beforeAbsenceRecord ? (name.StartsWith("ownedpath/", StringComparison.Ordinal) ? 3 : 2) : 0;
            var first = name == "nestedliteral/none/root-also" ? delta : 0;
            if (!deltas.SequenceEqual(new long[] { first, delta, delta, delta }))
                throw new InvalidOperationException($"Unexpected charge difference in {name}: {string.Join(' ', deltas)}");
            Console.WriteLine($"{name}: forced walk and reference agree; work above shipped by selection [{string.Join(", ", deltas)}]");
        }
        return 0;
    }

    /// <summary>
    /// CANCELLATION as a control: a live token changes nothing; a token cancelled when materialization
    /// <paramref name="target"/> starts, or at a settlement charge inside it, ends every arm in cancellation and never
    /// in a refusal. Returns the number of unexpected results.
    /// </summary>
    private static async Task<int> LimitCancel(Prog program, int target)
    {
        var differing = 0;
        Console.WriteLine($"--- {program.Name}");
        foreach (var arm in LimitArms)
        {
            var free = await RunPublic(program, arm);
            var live = await RunPublic(program, arm, cancellation: new("live token"));
            var same = live.Signature == free.Signature && live.Charges == free.Charges;
            if (!same) differing++;
            Console.WriteLine($"   {arm.Label,-12} live token: {(same ? "same outcome, ledgers, bounds and charges" : "DIFFERS")}; {free.Outcome}; {free.Charges} settlement charges");
            // The settlement charges made before the target materialization started: its own are the ones after them.
            var before = free.ChargesAtStart.ElementAtOrDefault(target);
            var inside = (target + 1 < free.ChargesAtStart.Length ? free.ChargesAtStart[target + 1] : free.Charges) - before;
            // A refused run's last charge is the one its bound refused: the last one admitted is the one before it.
            var refused = free.Refusals.Length > 0;
            var last = before + inside - (refused ? 1 : 0);
            var points = new (string Label, Cancellation Cancellation)[]
            {
                ($"when materialization {target} starts", new("start", AtMaterialization: target)),
                ($"at settlement charge {before + 1} (its first of {inside})", new("first", AtCharge: before + 1)),
                ($"at settlement charge {before + Math.Max(1, inside / 2)} (the middle one)", new("middle", AtCharge: before + Math.Max(1, inside / 2))),
                ($"at settlement charge {last} (its last{(refused ? " admitted" : "")})", new("last", AtCharge: last)),
            };
            foreach (var (label, cancellation) in points)
            {
                var seen = await RunPublic(program, arm, cancellation: cancellation);
                var cancelled = seen.Outcome == "cancelled (OperationCanceledException, the run's token)" && seen.Refusals.Length == 0;
                if (!cancelled) differing++;
                Console.WriteLine($"      cancelled {label}: {seen.Outcome}{(cancelled ? "" : "  UNEXPECTED")}");
            }

            if (!refused) continue;
            // Informational: the token cancelled at the very charge the bound refuses. A frame's charge observes no
            // token (it is no cancellation checkpoint), so which of the two the run reports is recorded, not required.
            var atRefusal = await RunPublic(program, arm, cancellation: new("refused", AtCharge: before + inside));
            Console.WriteLine($"      cancelled at settlement charge {before + inside} (the one the bound refuses): {(atRefusal.Outcome.Length > 110 ? atRefusal.Outcome[..110] + "…" : atRefusal.Outcome)}");
        }

        return differing;
    }

    /// <summary>
    /// The traversal counters of materialization <paramref name="target"/> on every arm, in EVALUATION order (the
    /// evaluator selects the branches as the program's rows run), with the counters the arms disagree on marked. The
    /// tree is parsed by the front-end pipeline and evaluated by the evaluator's own entry, so that each
    /// materialization can be given its own observations.
    /// </summary>
    private static async Task<int> LimitDetail(Prog program, int target, Arm[]? armList = null)
    {
        var LimitArms = armList ?? Driver.LimitArms;
        Console.WriteLine($"--- {program.Name}: materialization {target}");
        var seen = new List<(Arm Arm, string Outcome, SortedDictionary<string, long>? Counters)>();
        foreach (var arm in LimitArms)
        {
            Graph.Q1Reset();
            Graph.Q1Mode = arm.Route;
            Graph.Q1Memo = arm.Memo;
            Graph.Q1Oracles = false;
            Graph.Q1LivePurity = false;
            Graph.Q1Case = $"{program.Name}|{arm.Label}";
            Graph.Q1CaseInClass = program.InClass;
            var options = new RunOptions
            {
                AllowedHosts = [Host],
                DownloadCode = (url, _) => ValueTask.FromResult(program.Library[url[$"https://{Host}/".Length..^".kat".Length]]),
            };
            var compiled = await FrontEndPipeline.ProcessAsync(program.Source, options, comparisonObservations: null, traversalObservations: null);
            var regions = new List<DeferredModuleRegion>();
            Describe(compiled.ElaboratedRoot, new StringBuilder(), new HashSet<object>(ReferenceEqualityComparer.Instance), regions);
            var loader = regions[0].Loader;
            var observations = new List<FrontEndTraversalObservations>();
            Graph.Q1MaterializationObserver = _ =>
            {
                observations.Add(new FrontEndTraversalObservations());
                loader.TraversalObservations = observations[^1];
            };
            string outcome;
            var saved = CompletedProviderSummaries.ModeForTesting.Value;
            CompletedProviderSummaries.ModeForTesting.Value = arm.Mode;
            try
            {
                var flat = await Evaluator.RunFlatAsync(new Expr.AlgorithmExpr(compiled.ElaboratedRoot), null, CancellationToken.None);
                outcome = flat.IsOk ? "values " + string.Join(' ', flat.Value) : "error " + flat.Error.GetType().Name;
            }
            finally
            {
                CompletedProviderSummaries.ModeForTesting.Value = saved;
                loader.TraversalObservations = null;
            }

            var counters = target < observations.Count ? Counters(observations[target]) : null;
            // The probe's own footprint counts of that materialization (ViewProbe.cs), beside the library's observations.
            if (counters is not null && Graph.Q1Footprints.TryGetValue(target, out var footprint))
                (counters["~probe: memberships present"], counters["~probe: memberships absent"], counters["~probe: off-chain owners"], counters["~probe: footprint overflows"])
                    = (footprint.Present, footprint.Absent, footprint.Missing, footprint.Overflows);
            seen.Add((arm, outcome, counters));
            Graph.Q1LimitReset();
        }

        foreach (var (arm, outcome, _) in seen) Console.WriteLine($"   {arm.Label,-12} {outcome}");
        Console.WriteLine($"   {"counter",-44} {string.Join(' ', LimitArms.Select(static arm => $"{arm.Label,12}"))}");
        var differing = 0;
        foreach (var name in seen.Where(static item => item.Counters is not null).SelectMany(static item => item.Counters!.Keys).Distinct().Order(StringComparer.Ordinal))
        {
            var values = seen.Select(item => item.Counters?.GetValueOrDefault(name) ?? -1).ToArray();
            if (values.All(static value => value == 0)) continue;
            var differs = values.Distinct().Count() > 1;
            if (differs) differing++;
            Console.WriteLine($"   {name,-44} {string.Join(' ', values.Select(static value => $"{value,12}"))}{(differs ? "  <-- differs" : "")}");
        }

        return differing == 0 ? 0 : 1;
    }

    private static Prog LimitProgram(string name)
    {
        if (Directory.Exists(name))
        {
            var folder = Path.GetFullPath(name).TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar);
            return LimitFiles(Path.GetDirectoryName(folder)!).Single(program => program.Name == "files/" + Path.GetFileName(folder));
        }

        // heavy/<root>/<links>/<padding>
        if (name.Split('/') is ["heavy", var root, var links, var padding]) return LimitHeavy(root, int.Parse(links), int.Parse(padding));
        return LimitCorpus().Concat(Corpus()).Concat(Extra()).First(program => program.Name == name);
    }

    /// <summary>The commands of the limits experiment; null when <paramref name="args"/> names none of them.</summary>
    private static async Task<int?> LimitCommand(string[] args)
    {
        switch (args[0])
        {
            case "limits-scan":
                return await LimitScan(LimitCorpus().Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)), verbose: args.Length > 1);
            case "limits-corpus":
                // The Q1 and direct-shortcut corpora on the limits arms, through the public engine.
                return await LimitScan(Corpus().Concat(Extra()).Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)), verbose: args.Length > 1);
            case "limits-conformance":
                return await LimitScan(Conformance(args[1]), verbose: false);
            case "limits-files":
                return await LimitScan(LimitFiles(args[1]).Where(program => args.Length < 3 || program.Name.Contains(args[2], StringComparison.Ordinal)), verbose: true);
            case "limits-program":
                return await LimitScan([LimitProgram(args[1])], verbose: true);
            case "limits-boundary":
                return await LimitBoundary(LimitProgram(args[1]), args.Length > 2 ? int.Parse(args[2]) : 1);
            case "limits-detail":
                return await LimitDetail(LimitProgram(args[1]), args.Length > 2 ? int.Parse(args[2]) : 1);
            case "limits-links":
                return await LimitLinks(args[1], int.Parse(args[2]), int.Parse(args[3]));
            case "limits-owners":
                return await LimitOwners(args[1], int.Parse(args[2]), int.Parse(args[3]), int.Parse(args[4]));
            case "limits-reach":
                return await LimitReach(args[1], int.Parse(args[2]), args.Length > 3 ? int.Parse(args[3]) : 4096);
            case "limits-host":
                return await LimitHost(LimitProgram(args[1]));
            case "limits-envelope":
                return await LimitEnvelope(LimitProgram(args[1]));
            case "limits-six":
                return await LimitSix(args[1] == "e58d2ae4");
            case "limits-cancel":
                return await LimitCancel(LimitProgram(args[1]), args.Length > 2 ? int.Parse(args[2]) : 1);
            case "limits-export":
            {
                // <program> <directory>: main.kat and one file per module, for the check on the unmodified library.
                var program = LimitProgram(args[1]);
                Directory.CreateDirectory(args[2]);
                File.WriteAllText(Path.Combine(args[2], "main.kat"), program.Source);
                foreach (var (name, text) in program.Library) File.WriteAllText(Path.Combine(args[2], name + ".kat"), text);
                Console.WriteLine($"{program.Name} -> {args[2]}");
                return 0;
            }
            case "limits-list":
                foreach (var program in args.Length > 1 && args[1].StartsWith("heavy/", StringComparison.Ordinal) ? [LimitProgram(args[1])]
                             : LimitCorpus().Where(program => args.Length < 2 || program.Name.Contains(args[1], StringComparison.Ordinal)))
                    Console.WriteLine($"--- {program.Name}\n{program.Source}\n--- lib\n{program.Library["lib"]}");
                return 0;
            default:
                return null;
        }
    }
}
