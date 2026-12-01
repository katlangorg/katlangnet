// The view-specific memo experiment (December 1, 2026). The limits experiment found that a later reader of an
// owner-bound member pays one footprint membership more when the summary memo answers its exact read with the resolved
// view's seed, and that inside sixteen owners this decides a refusal at 22 links. ViewProbe.cs builds the two proposals
// that remove the membership at its source: the memo keeps the two views APART, or it BINDS a contextual hit to the view
// that was asked for. This file compares them through the public engine with today's route, the forced ordinary walk,
// the reference without the share, the direct shortcut and the A2 redirect, and searches for the opposite direction:
// an input that a candidate refuses, or charges more, where today's route accepts.
using System.Text;
using KatLang;
using Graph = KatLang.PropertyDependencyGraphBuilder;
using Route = KatLang.PropertyDependencyGraphBuilder.Q1Route;
using Mode = KatLang.CompletedProviderSummaries.Mode;
using Memo = KatLang.PropertyDependencyGraphBuilder.Q1MemoMode;

internal static partial class Driver
{
    private static readonly Arm ApartArm = new("apart", Route.Existing, Mode.Shared, Memo.Apart);
    private static readonly Arm ApartForced = new("apart-forced", Route.ForcedWalk, Mode.Shared, Memo.Apart);
    private static readonly Arm ApartReference = new("apart-reference", Route.Existing, Mode.Unshared, Memo.Apart);
    private static readonly Arm BindArm = new("bind", Route.Existing, Mode.Shared, Memo.Bind);
    private static readonly Arm BindForced = new("bind-forced", Route.ForcedWalk, Mode.Shared, Memo.Bind);
    private static readonly Arm BindReference = new("bind-reference", Route.Existing, Mode.Unshared, Memo.Bind);

    // Two weaker forms of Bind, compared only by views-bind-variants: the union of every pair's map, and fresh copies.
    private static readonly Arm BindUnionArm = new("bind-union", Route.Existing, Mode.Shared, Memo.BindUnion);
    private static readonly Arm BindFreshArm = new("bind-fresh", Route.Existing, Mode.Shared, Memo.BindFresh);

    /// <summary>The limits experiment's five arms, then each view-specific memo on today's route, the forced walk and the reference.</summary>
    private static Arm[] ViewArms => [Today, Forced, DirectArm, RedirectArm, ReferenceArm, ApartArm, ApartForced, ApartReference, BindArm, BindForced, BindReference];

    /// <summary>The proposals whose refusals or extra charges against today's route are the opposite direction.</summary>
    private static Arm[] CandidateArms => [DirectArm, RedirectArm, ApartArm, ApartForced, ApartReference, BindArm, BindForced, BindReference];

    /// <summary>The arms of the generated opposite-direction family: today's route and the four candidates on it.</summary>
    private static Arm[] OppositeArms => [Today, DirectArm, RedirectArm, ApartArm, BindArm];

    private static bool Accepted(Limited run) => run.Outcome.StartsWith("Success", StringComparison.Ordinal);

    private static long OverflowsOf(Limited run) => run.Footprints?.Values.Sum(static counts => counts.Overflows) ?? 0;

    private static long OffChainOf(Limited run) => run.Footprints?.Values.Sum(static counts => counts.Missing) ?? 0;

    private static long PathOf(Limited run, string path) => run.Paths?.GetValueOrDefault(path) ?? 0;

    /// <summary>
    /// Every program on every arm through the public engine. Against today's route: the public outcome and which way it
    /// differs, every ledger field other than work, and the whole work of each selection, more or less. Between arms:
    /// whether each memo makes the forced walk and the reference charge what its shared route charges, whether the two
    /// memos agree, and whether they charge what the skipped routes charge for the class of Q2. Returns the number of
    /// programs that a candidate refuses where today's route accepts.
    /// </summary>
    private static async Task<int> ViewScan(IEnumerable<Prog> programs, Arm[] arms, bool verbose)
    {
        var total = 0;
        var opposite = 0;
        foreach (var program in programs)
        {
            total++;
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in arms) runs[arm] = await RunPublic(program, arm);
            var today = runs[Today];
            Count(Accepted(today) ? "views: programs that succeed today" : "views: programs with another outcome today");
            foreach (var arm in arms.Where(static arm => arm != Today))
            {
                var other = runs[arm];
                var what = $"views: {arm.Label} / today";
                if (other.Outcome != today.Outcome)
                {
                    var refuses = Accepted(today) && !Accepted(other);
                    var direction = refuses ? "REFUSES WHERE TODAY ACCEPTS" : !Accepted(today) && Accepted(other) ? "accepts where today refuses" : "another outcome";
                    Count($"{what}: DIFFERENT public outcome, {direction}");
                    Report($"{what} [{program.Name}] {direction}: {today.Outcome} / {other.Outcome}");
                    if (refuses && CandidateArms.Contains(arm)) opposite++;
                    continue;
                }

                if (other.SignatureWithoutWork != today.SignatureWithoutWork)
                {
                    Count($"{what}: DIFFERENT ledger field other than work, or bound");
                    Report($"{what} [{program.Name}] other field:\n   {today.SignatureWithoutWork}\n   {other.SignatureWithoutWork}");
                    continue;
                }

                if (!other.Refusals.SequenceEqual(today.Refusals))
                {
                    Count($"{what}: DIFFERENT refused charge");
                    Report($"{what} [{program.Name}] refused charge: {string.Join(' ', today.Refusals)} / {string.Join(' ', other.Refusals)}");
                    continue;
                }

                // Compare both work snapshots at every operation, eager parse included. SignatureWithoutWork
                // already checked operation count, order, bounds, and every non-work field.
                var deltas = today.Operations.Zip(other.Operations)
                    .SelectMany(static pair => new[] { pair.Second.Work - pair.First.Work, pair.Second.Whole - pair.First.Whole }).ToArray();
                if (deltas.Any(static delta => delta > 0))
                {
                    Count($"{what}: CHARGES MORE at some selection");
                    Report($"{what} [{program.Name}] MORE work at a selection: {today.Works} / {other.Works}");
                }
                else if (deltas.Any(static delta => delta < 0))
                {
                    Count($"{what}: charges less");
                    if (verbose) Report($"{what} [{program.Name}] less work: {today.Works} / {other.Works}");
                }
                else Count($"{what}: same");
            }

            // Between arms: everything a host can see or the ledgers record, work included.
            void Same(Arm left, Arm right, string what)
            {
                if (!runs.TryGetValue(left, out var a) || !runs.TryGetValue(right, out var b)) return;
                var same = a.Signature == b.Signature;
                Count($"views: {what}: {(same ? "same" : "DIFFERENT")}");
                if (!same) Report($"views: {what} [{program.Name}]: {a.Outcome} {a.Works} / {b.Outcome} {b.Works}");
            }

            Same(ApartArm, ApartForced, "apart / apart-forced (walking the resolved view)");
            Same(ApartArm, ApartReference, "apart / apart-reference (the share)");
            Same(BindArm, BindForced, "bind / bind-forced (walking the resolved view)");
            Same(BindArm, BindReference, "bind / bind-reference (the share)");
            Same(ApartArm, BindArm, "apart / bind");
            if (program.InClass)
            {
                Same(ApartArm, DirectArm, "apart / direct (class of Q2)");
                Same(BindArm, DirectArm, "bind / direct (class of Q2)");
                Same(ApartArm, RedirectArm, "apart / redirect (class of Q2)");
            }

            foreach (var arm in arms)
            {
                Count($"views: footprint overflows, {arm.Label}", (int)OverflowsOf(runs[arm]));
                Count($"views: off-chain owners, {arm.Label}", (int)OffChainOf(runs[arm]));
                Count($"views: summaries kept (staged), {arm.Label}", (int)PathOf(runs[arm], "window-kept"));
                Count($"views: summaries adopted, {arm.Label}", (int)PathOf(runs[arm], "adopted"));
            }

            if (!verbose) continue;
            Console.WriteLine($"{program.Name}: {today.Outcome}");
            foreach (var arm in arms)
                Console.WriteLine($"   {arm.Label,-16} work {runs[arm].Works}; overflows {OverflowsOf(runs[arm])}; off-chain {OffChainOf(runs[arm])}; "
                    + $"kept {PathOf(runs[arm], "window-kept")}; adopted {PathOf(runs[arm], "adopted")}"
                    + (runs[arm].Refusals.Length > 0 ? "; refused at " + runs[arm].Refusals[0] : ""));
        }

        Console.WriteLine($"\n== {total} programs ==");
        foreach (var (key, value) in Tally) Console.WriteLine($"  {value,9}  {key}");
        Console.WriteLine($"\n== programs a candidate refuses where today's route accepts: {opposite}");
        Console.WriteLine($"\n== reports ({Reports.Count}) ==");
        foreach (var report in Reports.Take(300)) Console.WriteLine("  " + report);
        return opposite;
    }

    /// <summary>
    /// THE FOOTPRINT BOUND on every arm: the heavy program of <paramref name="root"/> at <paramref name="links"/> links
    /// under each number of owners, with the second selection's whole work, the run's settlement charges, and what that
    /// selection's settlements read: footprint overflows and off-chain owners. Returns the owner counts at which work differs.
    /// </summary>
    private static async Task<int> ViewOwners(string root, int links, int from, int to)
    {
        Console.WriteLine($"== root '{root}', {links} links: second selection by number of nested owners");
        Console.WriteLine("   whole work (settlement charges of the run) [footprint overflows / off-chain owners of the second selection]");
        var differing = 0;
        for (var owners = from; owners <= to; owners++)
        {
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in ViewArms) runs[arm] = await RunPublic(LimitHeavy($"{root}@{owners}", links, 0), arm);
            var differs = runs.Values.Select(static run => run.Of(1)?.Whole).Distinct().Count() > 1;
            if (differs) differing++;
            Console.WriteLine($"   {owners} owners{(differs ? "  <-- work differs" : "")}");
            foreach (var arm in ViewArms)
            {
                var footprint = runs[arm].Footprints?.GetValueOrDefault(1);
                Console.WriteLine($"      {arm.Label,-16} {runs[arm].Of(1)?.Whole,9} ({runs[arm].Charges}) [{footprint?.Overflows ?? 0} / {footprint?.Missing ?? 0}]");
            }
        }

        return differing;
    }

    /// <summary>
    /// ADJACENT SOURCE SIZES on every arm under the admitted bound: the heavy program of <paramref name="root"/> from
    /// <paramref name="from"/> to <paramref name="to"/> links. At each length where the arms' public outcomes differ, every
    /// refused arm is run again with that one ledger's bound lifted (scratch seam), and every completed operation's
    /// ledger fields other than work are compared. Returns 1 when some length separates the arms.
    /// </summary>
    private static async Task<int> ViewLinks(string root, int from, int to)
    {
        Console.WriteLine($"== root '{root}': second selection by chain length, every arm under its admitted bound");
        var separated = 0;
        for (var links = from; links <= to; links++)
        {
            var runs = new Dictionary<Arm, Limited>();
            foreach (var arm in ViewArms)
            {
                var run = runs[arm] = await RunPublic(LimitHeavy(root, links, 0), arm);
                if (run.Of(1) is not null && run.Outcome == "Success 1 1" && run.Refusals.Length == 0) continue;
                if (run.Of(1) is null && run.Outcome.StartsWith("EvalFailure StaticStructureLimitExceeded ", StringComparison.Ordinal)
                    && run.Refusals is [{ Materialization: 1 }] && run.Outcome.Contains("exceeded its work bound", StringComparison.Ordinal)) continue;
                throw new InvalidOperationException($"{arm.Label}, {root}, {links} links: unexpected public outcome {run.Outcome}");
            }
            Console.WriteLine($"   {links} links: " + string.Join("; ", ViewArms.Select(arm => runs[arm].Of(1) is { } operation
                ? $"{arm.Label} accepts, {operation.Whole} of {operation.WorkBound}"
                : $"{arm.Label} REFUSED at {runs[arm].Refusals.FirstOrDefault()?.Bound}")));
            if (runs.Values.Select(static run => run.Outcome).Distinct().Count() == 1) continue;
            separated = 1;
            Console.WriteLine($"   -- {LimitHeavy(root, links, 0).Name}: the arms' outcomes differ");
            var completed = new List<(Arm Arm, Operation Operation)>();
            foreach (var arm in ViewArms)
            {
                Console.WriteLine($"      {arm.Label,-16} {runs[arm].Outcome}");
                if (runs[arm].Refusals.FirstOrDefault() is { } refusal)
                {
                    var lifted = await RunPublic(LimitHeavy(root, links, 0), arm, (materialization, ledger)
                        => materialization == refusal.Materialization && ledger == refusal.Ordinal ? long.MaxValue / 2 : null);
                    Console.WriteLine($"      {"",-16} refused charge: {refusal}; with that ledger's bound lifted: {lifted.Outcome}, whole work {lifted.Of(1)?.Whole}");
                    if (lifted.Outcome != "Success 1 1" || lifted.Of(1) is not { } operation || lifted.Refusals.Length != 0)
                        throw new InvalidOperationException($"{arm.Label}, {root}, {links} links: lifted control did not complete");
                    completed.Add((arm, operation));
                }
                else if (runs[arm].Of(1) is { } operation)
                {
                    completed.Add((arm, operation));
                    var footprint = runs[arm].Footprints?.GetValueOrDefault(1);
                    Console.WriteLine($"      {"",-16} whole work {operation.Whole} under {operation.WorkBound}; other fields ({operation.Adapter}, {operation.Metadata}, {operation.Peak}, {operation.Storage}); "
                        + $"footprint overflows {footprint?.Overflows ?? 0}, off-chain owners {footprint?.Missing ?? 0}");
                }
            }

            var shapes = completed.Select(static item => (item.Operation with { Work = 0, Whole = 0, WorkBound = 0 }).ToString()).Distinct().ToArray();
            Console.WriteLine(shapes.Length == 1 ? "      completing the selection, every arm has the same ledger fields other than work"
                : "      LEDGER FIELDS OTHER THAN WORK DIFFER:\n         " + string.Join("\n         ", completed.Select(static item => $"{item.Arm.Label}: {item.Operation}")));
        }

        return separated;
    }

    // ── The census and oracle sweeps (Q1's machinery under each memo) ───────

    /// <summary>
    /// <paramref name="programs"/> on today's route in the shared mode under <paramref name="memo"/>, with the memo census
    /// (every contextual hit by its relation to the request) and, with <paramref name="oracles"/>, Q1's oracle comparisons at
    /// every eligible request plus, under Bind, every rebound hit against the requested body's own summary. Each run is
    /// compared with a production run without the probe's checks. Returns 1 when a check reports a finding.
    /// </summary>
    private static async Task<int> ViewOracle(Memo memo, IEnumerable<Prog> programs, bool oracles)
    {
        var total = 0;
        foreach (var program in programs)
        {
            total++;
            Graph.Q1ViewCensus = false;
            Graph.Q1BindOracle = false;
            var production = await Run(program, Route.Existing, Mode.Shared, oracles: false);
            if (!production.Outcome.StartsWith("values ", StringComparison.Ordinal))
            {
                Count("skipped: " + (production.Outcome.Length > 40 ? production.Outcome[..40] : production.Outcome));
                continue;
            }

            Count(program.InClass ? "programs in the class" : "programs outside the class");
            Graph.Q1ViewCensus = true;
            Graph.Q1BindOracle = oracles && memo == Memo.Bind;
            try
            {
                var seen = await Run(program, Route.Existing, Mode.Shared, oracles, memo);
                Compare($"{memo}{(oracles ? " with oracles" : "")} / production", program, production, seen, countersToo: false);
            }
            finally { Graph.Q1ViewCensus = Graph.Q1BindOracle = false; }
        }

        Console.WriteLine($"\n== {total} programs, memo {memo}{(oracles ? ", oracles" : "")} ==");
        foreach (var (key, value) in Tally) Console.WriteLine($"  {value,9}  {key}");
        Console.WriteLine("\n== probe census ==");
        foreach (var (key, value) in Graph.Q1Census) Console.WriteLine($"  {value,9}  {key}");
        Console.WriteLine($"\n== findings ({Graph.Q1Findings.Count} shown) ==");
        foreach (var finding in Graph.Q1Findings.Take(80)) Console.WriteLine("  " + finding);
        Console.WriteLine($"\n== reports ({Reports.Count}) ==");
        foreach (var report in Reports.Take(120)) Console.WriteLine("  " + report);
        return Graph.Q1Findings.Count == 0 ? 0 : 1;
    }

    // ── The opposite-direction family ───────────────────────────────────────

    private static IEnumerable<(string Id, Func<Module, string> Text, bool InClass)> OppositeRoots()
    {
        yield return ("none", static m => m.Text, false);
        yield return ("literal", static m => m.Text + "7\n", true);
        yield return ("open", static m => $"open '{Url("tiny2")}'\n" + m.Text, true);
        // Outside the class of Q2: a general row calling the module's first read member.
        yield return ("row", static m => m.Text + m.Reads[0].Replace("L.", "", StringComparison.Ordinal).Replace("(n)", "(3)", StringComparison.Ordinal) + "\n", false);
    }

    /// <summary>
    /// <paramref name="inner"/> (the innermost lines, at the given indentation) inside <paramref name="owners"/> nested owners
    /// <c>O{j}(p{j})</c>, each called by the level above it, followed by the branch's own row. With no owner the lines stand
    /// in the branch body itself and the innermost row is added to the branch's row.
    /// </summary>
    private static string Nest(int owners, Func<string, string> inner, string innerRow, string outerRow)
    {
        if (owners == 0) return inner("    ") + $"    {innerRow} + {outerRow}\n";
        var text = new StringBuilder();
        for (var owner = 1; owner <= owners; owner++)
            text.Append(' ', 4 * owner).Append($"O{owner}(p{owner}) = {{\n");
        var indent = new string(' ', 4 * (owners + 1));
        text.Append(inner(indent)).Append(indent).Append(innerRow).Append('\n');
        for (var owner = owners; owner >= 1; owner--)
        {
            text.Append(' ', 4 * owner).Append("}\n");
            if (owner > 1) text.Append(' ', 4 * owner).Append($"O{owner}({owner})\n");
        }

        return text.Append($"    O1(1) * 0 + {outerRow}\n").ToString();
    }

    private static string ChainLinks(string indent, string prefix, Func<int, string> extra, int links = 6)
    {
        var lines = new StringBuilder();
        lines.Append(indent).Append($"{prefix}0 = {{ public A(x) = x{extra(0)} }}\n");
        lines.Append(indent).Append($"{prefix}1 = {{ public A(x) = {prefix}0.A(1) + 1{extra(1)} }}\n");
        for (var link = 2; link <= links; link++)
            lines.Append(indent).Append($"{prefix}{link} = {{ public A(x) = {prefix}{link - 1}.A(1) + {prefix}{link - 2}.A(1){extra(link)} }}\n");
        return lines.ToString();
    }

    /// <summary>
    /// THE RANDOM FAMILY (fixed seed): a module of the limits corpus under one of four roots, read by a branch inside 0 to
    /// 18 owners from a chain of 1 to 9 links (or a component, or a single read) whose links read it with the link's
    /// parameter, a constant or an owner's parameter, each link with probability one half, plus a second read in the row.
    /// </summary>
    internal static IEnumerable<Prog> RandomCorpus(int count, int seed)
    {
        var random = new Random(seed);
        var modules = LimitModules().ToArray();
        var roots = OppositeRoots().ToArray();
        var lib = Url("lib");
        for (var index = 0; index < count; index++)
        {
            var module = modules[random.Next(modules.Length)];
            var (rootId, rootText, inClass) = roots[random.Next(roots.Length)];
            var owners = random.Next(19);
            var links = 1 + random.Next(9);
            var shape = random.Next(3);
            var picks = Enumerable.Range(0, links + 1).Select(_ => random.Next(2) == 0).ToArray();
            var arguments = Enumerable.Range(0, links + 1).Select(_ => random.Next(3)).ToArray();
            var sum = random.Next(2) == 0 ? OwnerSum(owners) : "";
            // A read inside the owners may pass an owner's parameter; the branch's own row (outside them) passes n.
            string Read(int at, int i, string parameter, bool inside = true)
            {
                var argument = arguments[at] switch { 0 => parameter, 1 => "1", _ => owners == 0 || !inside ? parameter : $"p{1 + at % owners}" };
                return module.Reads[(i + at) % module.Reads.Length].Replace("(n)", $"({argument})", StringComparison.Ordinal);
            }

            var name = $"random/{seed}/{index}/{module.Id}/{rootId}/{owners}/{(shape switch { 0 => "single", 1 => "chain", _ => "component" })}/{links}";
            string Body(int i) => $"    L = load('{lib}')\n" + (shape switch
            {
                0 => Nest(owners, static _ => "", $"{Read(0, i, "n")}{sum}", Read(1, i + 1, "n", inside: false)),
                1 => Nest(owners, indent => ChainLinks(indent, "P", link => picks[link] || link == 0 ? $" + {Read(link, i, "x")}{sum}" : "", links),
                    $"P{links}.A(1)", Read(links, i + 1, "n", inside: false)),
                _ => Nest(owners, indent => indent + $"Ev(c) = if(c <= 0, {Read(0, i, "n")}{sum}, Od(c - 1))\n"
                    + indent + $"Od(c) = if(c <= 0, 0, Ev(c - 1)) + {Read(1, i + 1, "n")}\n", $"Ev({links})", Read(2 % (links + 1), i, "n", inside: false)),
            });
            var library = new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = rootText(module) };
            foreach (var (more, text) in module.More ?? new Dictionary<string, string>()) library[more] = text;
            yield return new(name, Families(Body), library, InClass: inClass);
        }
    }

    private static IEnumerable<(string Id, Func<Module, int, string> Body)> OppositePlacements(int owners)
    {
        var lib = Url("lib");
        var load = $"    L = load('{lib}')\n";
        var sum = OwnerSum(owners);
        static string Read(Module m, int index, string argument = "n")
            => m.Reads[index % m.Reads.Length].Replace("(n)", $"({argument})", StringComparison.Ordinal);
        // One read inside the owners, one in the branch's row.
        yield return ("single", (m, i) => load + Nest(owners, static _ => "", $"{Read(m, i)}{sum}", Read(m, i + 1)));
        // A branching chain of six links whose first, last or every link reads the member under every owner.
        yield return ("chain-first", (m, i) => load + Nest(owners, indent => ChainLinks(indent, "P", link => link == 0 ? $" + {Read(m, i, "x")}{sum}" : ""), "P6.A(1)", Read(m, i + 1)));
        yield return ("chain-last", (m, i) => load + Nest(owners, indent => ChainLinks(indent, "P", link => link == 6 ? $" + {Read(m, i, "x")}{sum}" : ""), "P6.A(1)", Read(m, i + 1)));
        yield return ("chain-every", (m, i) => load + Nest(owners, indent => ChainLinks(indent, "P", link => $" + {Read(m, i, "x")}{sum}"), "P6.A(1)", Read(m, i + 1)));
        // Two sibling chains that both read the member in their first link.
        yield return ("two-chains", (m, i) => load + Nest(owners, indent => ChainLinks(indent, "P", link => link == 0 ? $" + {Read(m, i, "x")}{sum}" : "")
            + ChainLinks(indent, "S", link => link == 0 ? $" + {Read(m, i + 1, "x")}{sum}" : ""), "P6.A(1) + S6.A(1)", Read(m, i + 1)));
        // A component of two mutually recursive members, each reading the module.
        yield return ("component", (m, i) => load + Nest(owners, indent => indent + $"Ev(c) = if(c <= 0, {Read(m, i)}{sum}, Od(c - 1))\n"
            + indent + $"Od(c) = if(c <= 0, 0, Ev(c - 1)) + {Read(m, i + 1)}\n", "Ev(2)", Read(m, i + 1)));
    }

    /// <summary>
    /// THE OPPOSITE-DIRECTION FAMILY: the limits corpus's eleven owner-sensitive modules under four root shapes (no opens
    /// or rows; a literal row; a root open; a general row), each read by a branch inside 0, 1, 15, 16 or 17 nested owners in
    /// six placements. Four selections per program, as in the other corpora.
    /// </summary>
    internal static IEnumerable<Prog> OppositeCorpus()
    {
        foreach (var module in LimitModules())
        foreach (var (rootId, rootText, inClass) in OppositeRoots())
        foreach (var owners in new[] { 0, 1, 15, 16, 17 })
        foreach (var (placement, body) in OppositePlacements(owners))
        {
            var library = new Dictionary<string, string>(StringComparer.Ordinal) { ["tiny"] = Tiny, ["tiny2"] = Tiny2, ["lib"] = rootText(module) };
            foreach (var (name, more) in module.More ?? new Dictionary<string, string>()) library[name] = more;
            yield return new($"opposite/{module.Id}/{rootId}/{owners}/{placement}", Families(index => body(module, index)), library, InClass: inClass);
        }
    }

    /// <summary>
    /// The reduced witnesses of the view experiment. <c>witness/fresh-copy-bind</c>: a held module with a literal row whose
    /// two members each read the owner-bound member of a nested module with a literal row, both read by the branch.
    /// Rebinding with fresh copies at every hit charges its later selection one settlement frame more than today's route;
    /// rebinding each stored seed once does not.
    /// </summary>
    internal static IEnumerable<Prog> ViewWitnesses()
    {
        var lib = Url("lib");
        var body = $"    L = load('{lib}')\n    L.F0(n) + L.F1(n)\n";
        yield return new("witness/fresh-copy-bind",
            $"G0(0) = 0\nG0(n) = {{\n{body}}}\nG1(0) = 0\nG1(n) = {{\n{body}}}\nG0(1)\nG1(1)\n",
            new Dictionary<string, string>(StringComparer.Ordinal)
            {
                ["lib"] = $"T4 = load('{Url("litmod")}')\npublic F0(x) = T4.FB(x)\npublic F1(x) = T4.FB(x)\n7\n",
                ["litmod"] = MinimalMembers + "7\n",
            });
    }

    private static Prog ViewProgram(string name)
    {
        if (name.StartsWith("witness/", StringComparison.Ordinal)) return ViewWitnesses().Single(program => program.Name == name);
        if (name.StartsWith("opposite/", StringComparison.Ordinal)) return OppositeCorpus().First(program => program.Name == name);
        // random/<seed>/<index>/…: the generator is replayed up to that program.
        if (name.Split('/') is ["random", var seed, var index, ..]) return RandomCorpus(int.Parse(index) + 1, int.Parse(seed)).Last();
        return LimitProgram(name);
    }

    private static IEnumerable<Prog> Filtered(IEnumerable<Prog> programs, string[] args, int at)
        => programs.Where(program => args.Length <= at || program.Name.Contains(args[at], StringComparison.Ordinal));

    /// <summary>The commands of the view-specific memo experiment; null when <paramref name="args"/> names none of them.</summary>
    private static async Task<int?> ViewCommand(string[] args)
    {
        switch (args[0])
        {
            case "views-scan":
                return await ViewScan(Filtered(LimitCorpus(), args, 1), ViewArms, verbose: args.Length > 1);
            case "views-corpus":
                return await ViewScan(Filtered(Corpus().Concat(Extra()), args, 1), ViewArms, verbose: args.Length > 1);
            case "views-conformance":
                return await ViewScan(Filtered(Conformance(args[1]), args, 2), ViewArms, verbose: false);
            case "views-opposite":
                return await ViewScan(Filtered(OppositeCorpus(), args, 1), OppositeArms, verbose: args.Length > 1);
            case "views-files":
            {
                // <directory> [arm labels…]: programs kept as files (main.kat and its modules), e.g. the reduced witnesses.
                Arm[] all = [.. ViewArms, BindUnionArm, BindFreshArm];
                Arm[] chosen = args.Length > 2 ? [Today, .. args[2..].Select(label => all.Single(arm => arm.Label == label))] : ViewArms;
                return await ViewScan(LimitFiles(args[1]), chosen, verbose: true);
            }
            case "views-witnesses":
                return await ViewScan(ViewWitnesses(), [Today, DirectArm, RedirectArm, ApartArm, BindArm, BindUnionArm, BindFreshArm], verbose: true);
            case "views-bind-variants":
                // The hand corpus and its witnesses with Bind, its two weaker forms and Apart beside today's route.
                return await ViewScan(Filtered(Corpus().Concat(Extra()), args, 1), [Today, ApartArm, BindArm, BindUnionArm, BindFreshArm], verbose: args.Length > 1);
            case "views-random":
                // <count> <seed> [filter]
                return await ViewScan(Filtered(RandomCorpus(int.Parse(args[1]), int.Parse(args[2])), args, 3), OppositeArms, verbose: args.Length > 3);
            case "views-program":
                return await ViewScan([ViewProgram(args[1])], ViewArms, verbose: true);
            case "views-owners":
                return await ViewOwners(args[1], int.Parse(args[2]), int.Parse(args[3]), int.Parse(args[4]));
            case "views-links":
                return await ViewLinks(args[1], int.Parse(args[2]), int.Parse(args[3]));
            case "views-detail":
                return await LimitDetail(ViewProgram(args[1]), args.Length > 2 ? int.Parse(args[2]) : 1, ViewArms);
            case "views-boundary":
                return await LimitBoundary(ViewProgram(args[1]), args.Length > 2 ? int.Parse(args[2]) : 1, ViewArms);
            case "views-census" or "views-oracle":
            {
                // <memo> core|conformance <features directory> [filter]
                var memo = Enum.Parse<Memo>(args[1]);
                var programs = args[2] == "conformance" ? Filtered(Conformance(args[3]), args, 4) : Filtered(Corpus().Concat(Extra()), args, 3);
                return await ViewOracle(memo, programs, oracles: args[0] == "views-oracle");
            }
            case "views-list":
                var programsToPrint = args.Length > 1 && (args[1].StartsWith("random/", StringComparison.Ordinal)
                    || args[1].StartsWith("witness/", StringComparison.Ordinal)) ? [ViewProgram(args[1])] : Filtered(OppositeCorpus(), args, 1);
                foreach (var program in programsToPrint)
                {
                    Console.WriteLine($"--- {program.Name}/main.kat\n{program.Source}");
                    foreach (var (module, source) in program.Library)
                        Console.WriteLine($"--- {module}.kat\n{source}");
                }
                return 0;
            default:
                return null;
        }
    }
}
