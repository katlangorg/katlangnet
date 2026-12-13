using System.Collections.Concurrent;
using System.Diagnostics;
using System.Globalization;
using System.Runtime.CompilerServices;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.ParserFuzz;
using KatLang.Tests.LanguageSpec;
using KatLang.Tests.SemanticTesting;

namespace KatLang.Tests;

/// <summary>
/// THE WITHOUT-DETACHMENT REPLAY'S C# SIDE (December 2026). Copied into a scratch copy of <c>KatLang.Tests</c> by
/// <c>reproduce.ps1</c>, never built in the repository. Every program is run in four MODES on three ROUTES:
/// <list type="bullet">
///   <item><c>today</c>: production semantics (detachment and the retained-cell judgment on);</item>
///   <item><c>none</c>: the candidate rule — detachment and the retained-cell judgment off
///   (<c>DetachedEvaluationTestSeam.DisableDetachmentAndRetainedCellJudgment</c>, added to the scratch copy by
///   <c>instrument.py</c>): an exported calculation runs in its reader's context with the reader's values;</item>
///   <item><c>tiers</c>: the narrower variant — the same, except that an exported calculation starts with empty
///   inherited tiers (<c>DetachedEvaluationTestSeam.KeepOnlyEmptyTiers</c>);</item>
///   <item><c>fresh</c>: owner decision B1 (ii) (2026-12-12) — <c>tiers</c>, and the exported calculation also starts in a
///   fresh binding context (<c>DetachedEvaluationTestSeam.EmptyTiersInFreshBindingContext</c>): it inherits nothing from
///   its reader.</item>
/// </list>
/// A host-built or forced tree with at least two root rows is also run with its root rows reversed
/// (<see cref="WithoutDetachment.Reversed"/>), so that the order check covers host trees as well as source rows.
/// The routes are the generic and the optimized synchronous observed runs and the forced asynchronous twin. Each route
/// records the outcome (value or error category), the shared error payload, the formatted diagnostic, the
/// <c>tick()</c> count, the random draws (raw 64-bit draws of the run's seeded stream), the charges (steps, expression
/// checkpoints, peak depth, materialized items) and the number of detachment points reached
/// (<c>Evaluator.DetachedEvaluation</c> calls, counted by the scratch instrumentation in every mode).
/// </summary>
internal static class WithoutDetachment
{
    internal const long Seed = 20261212;
    internal static readonly string[] ModeNames = ["today", "none", "tiers", "fresh"];
    // Only the arbitrary test-literal corpus includes intentionally nonterminating programs.
    internal static readonly AsyncLocal<bool> LimitLiteral = new();
    private static readonly object WriteGate = new();
    private static readonly ConcurrentDictionary<string, StreamWriter> Writers = new(StringComparer.Ordinal);

    internal static string? Output => Environment.GetEnvironmentVariable("WITHOUT_DETACHMENT_OUT");

    internal sealed record RouteRecord(
        string Outcome, string Payload, string[]? Rows, string Error,
        long Ticks, long Steps, long Checkpoints, int Depth, long Materialized, long Draws, long Detach);

    internal sealed record ModeRecord(RouteRecord Generic, RouteRecord Optimized, RouteRecord Async);

    internal sealed record ProgramRecord(ModeRecord Today, ModeRecord None, ModeRecord Tiers, ModeRecord Fresh, ModeRecord? TodayAgain)
    {
        internal bool Interesting =>
            Today.Generic.Detach + Today.Optimized.Detach + Today.Async.Detach != 0
            || !Same(Today, None) || !Same(None, Tiers) || !Same(Tiers, Fresh)
            || !RoutesAgree(Today) || !RoutesAgree(None) || !RoutesAgree(Tiers) || !RoutesAgree(Fresh)
            || (TodayAgain is { } again && !Same(Today, again));
    }

    private static (string, string, string, long, long, long, int, long, long) Key(RouteRecord r)
        => (r.Outcome, r.Payload, r.Error, r.Ticks, r.Steps, r.Checkpoints, r.Depth, r.Materialized, r.Draws);

    internal static bool Same(ModeRecord a, ModeRecord b)
        => Key(a.Generic) == Key(b.Generic) && Key(a.Optimized) == Key(b.Optimized) && Key(a.Async) == Key(b.Async);

    // Compress only a record whose diagnostic, effects and charges also agree on every route.
    internal static bool RoutesAgree(ModeRecord m)
        => Key(m.Generic) == Key(m.Optimized) && Key(m.Generic) == Key(m.Async);

    // ── Observation ─────────────────────────────────────────────────────────────────────────────────────

    internal static async Task<ProgramRecord> Observe(Expr program, bool again)
    {
        var rows = RowCount(program);
        var today = await ObserveMode(program, "today", rows);
        var none = await ObserveMode(program, "none", rows);
        var tiers = await ObserveMode(program, "tiers", rows);
        var fresh = await ObserveMode(program, "fresh", rows);
        var todayAgain = again ? await ObserveMode(program, "today", rows) : null;
        return new(today, none, tiers, fresh, todayAgain);
    }

    /// <summary>
    /// <paramref name="program"/> with its READER ROWS in reverse order (B1 (ii) measurement, 2026-12-13: host and forced
    /// trees are reversed as well as source rows), or null. The reader rows are the root's rows when it has at least two;
    /// when its one row reads a property (<c>Run</c>) that the root or a block it opens declares as a parameterless body of
    /// at least two rows — the host-parent corpus's <c>OpenedThrough</c> shape — they are that body's rows, and the root's
    /// one value is their sequence. Null for any other shape, and for an elaborated root holding row-input facts (Q-42),
    /// which are tied to the written row list. Every declaration keeps its identity, parent, opens and properties (each
    /// changed body occurs once, so the one declaration rule is unaffected).
    /// </summary>
    internal static Expr? Reversed(Expr program) => ReversedWithWidth(program)?.Tree;

    /// <summary>The order list of <see cref="Reversed"/>: position <c>p</c> holds the original reader row <c>n - 1 - p</c>.</summary>
    internal static int[] ReversedOrder(Expr program)
        => Enumerable.Range(0, ReversedWithWidth(program)?.Width ?? 0).Reverse().ToArray();

    private static (Expr Tree, int Width)? ReversedWithWidth(Expr program)
    {
        if (program is not Expr.AlgorithmExpr { Algorithm: Algorithm.User { RootRowInputs: null } root })
            return null;
        if (root.Output.Count >= 2)
            return (new Expr.AlgorithmExpr(root with { Output = Flip(root.Output) }), root.Output.Count);
        if (root.Output.Count != 1 || root.Output[0] is not Expr.Resolve { Name: var name })
            return null;
        if (FlipBody(root.Properties, name) is { } own)
            return (new Expr.AlgorithmExpr(root with { Properties = own.Properties }), own.Width);
        for (var i = 0; i < root.Opens.Count; i++)
            if (root.Opens[i] is Expr.AlgorithmExpr { Algorithm: Algorithm.User block } && FlipBody(block.Properties, name) is { } opened)
            {
                var opens = root.Opens.ToArray();
                opens[i] = new Expr.AlgorithmExpr(block with { Properties = opened.Properties });
                return (new Expr.AlgorithmExpr(root with { Opens = opens }), opened.Width);
            }
        return null;
    }

    private static (IReadOnlyList<Property> Properties, int Width)? FlipBody(IReadOnlyList<Property> properties, string name)
    {
        var index = -1;
        for (var i = 0; i < properties.Count; i++)
            if (properties[i].Name == name)
            {
                if (index >= 0)
                    return null;
                index = i;
            }
        if (index < 0 || properties[index].Value is not Algorithm.User { ParameterPatterns.Count: 0, Output.Count: >= 2 } body)
            return null;
        var flipped = properties.ToArray();
        flipped[index] = properties[index] with { Value = body with { Output = Flip(body.Output) } };
        return (flipped, body.Output.Count);
    }

    private static OutputBundle Flip(OutputBundle rows) => OutputBundle.From(rows.Reverse().ToArray());

    /// <summary>Observes <paramref name="program"/> outside the caller's execution context (no ambient seam flows in).</summary>
    internal static ProgramRecord ObserveIsolated(Expr program, bool again)
    {
        Task<ProgramRecord> pending;
        using (ExecutionContext.SuppressFlow())
            pending = Task.Run(() => Observe(program, again));
        return pending.GetAwaiter().GetResult();
    }

    internal static int RowCount(Expr program)
        => program is Expr.AlgorithmExpr { Algorithm: Algorithm.User root } ? root.Output.Count : 1;

    private static async Task<ModeRecord> ObserveMode(Expr program, string mode, int rows)
    {
        using var seam = mode switch
        {
            "none" => DetachedEvaluationTestSeam.DisableDetachmentAndRetainedCellJudgment(),
            "tiers" => DetachedEvaluationTestSeam.KeepOnlyEmptyTiers(),
            "fresh" => DetachedEvaluationTestSeam.EmptyTiersInFreshBindingContext(),
            _ => DetachedEvaluationTestSeam.Production(),
        };
        var generic = Sync(program, optimized: false, rows);
        var optimizedRoute = Sync(program, optimized: true, rows);
        var asynchronous = await Async(program, rows);
        return new(generic, optimizedRoute, asynchronous);
    }

    /// <summary>
    /// Runs <paramref name="route"/> on a dedicated thread with a 256 MiB stack, so that a deep program meets the
    /// deterministic depth limit before the machine-dependent stack backstop (`EvaluationStackExhausted`) of a 1 MiB pool
    /// thread. The ambient seam flows into the thread with the execution context.
    /// </summary>
    private static RouteRecord OnLargeStack(Func<RouteRecord> route)
    {
        RouteRecord? record = null;
        var thread = new Thread(() =>
        {
            ExperimentCapture.Suppressed++;
            try
            {
                record = route();
            }
            finally
            {
                ExperimentCapture.Suppressed--;
            }
        }, 256 * 1024 * 1024);
        thread.Start();
        thread.Join();
        return record!;
    }

    private static RouteRecord Sync(Expr program, bool optimized, int rows) => OnLargeStack(() => SyncCore(program, optimized, rows));

    private static Task<RouteRecord> Async(Expr program, int rows)
        => Task.FromResult(OnLargeStack(() => AsyncCore(program, rows).GetAwaiter().GetResult()));

    private static RouteRecord SyncCore(Expr program, bool optimized, int rows)
    {
        using var timeout = new CancellationTokenSource(LimitLiteral.Value ? TimeSpan.FromSeconds(120) : Timeout.InfiniteTimeSpan);
        ExperimentCapture.Suppressed++;
        try
        {
            var (result, budget) = Evaluator.RunCountedObserved(
                program, enableOptimizations: optimized, randomSeed: Seed, cancellationToken: timeout.Token);
            return Describe(result, budget, rows);
        }
        catch (OperationCanceledException)
        {
            return Failed("timeout");
        }
        catch (Exception exception)
        {
            return Failed("exception " + exception.GetType().Name + ": " + FirstLine(exception.Message));
        }
        finally
        {
            ExperimentCapture.Suppressed--;
        }
    }

    private static async Task<RouteRecord> AsyncCore(Expr program, int rows)
    {
        using var timeout = new CancellationTokenSource(LimitLiteral.Value ? TimeSpan.FromSeconds(120) : Timeout.InfiniteTimeSpan);
        ValueTask<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> pending;
        ExperimentCapture.Suppressed++;
        try
        {
            pending = Evaluator.RunCountedObservedAsync(
                program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), randomSeed: Seed,
                cancellationToken: timeout.Token);
        }
        catch (OperationCanceledException)
        {
            return Failed("timeout");
        }
        catch (Exception exception)
        {
            return Failed("exception " + exception.GetType().Name + ": " + FirstLine(exception.Message));
        }
        finally
        {
            ExperimentCapture.Suppressed--;
        }

        try
        {
            var (result, budget) = await pending;
            return Describe(result, budget, rows);
        }
        catch (OperationCanceledException)
        {
            return Failed("timeout");
        }
        catch (Exception exception)
        {
            return Failed("exception " + exception.GetType().Name + ": " + FirstLine(exception.Message));
        }
    }

    private static RouteRecord Failed(string what) => new(what, "-", null, "", -1, -1, -1, -1, -1, -1, -1);

    private static RouteRecord Describe(EvalResult<Evaluator.CountedResult> result, EvaluationBudget budget, int rows)
    {
        string outcome, payload = "-", error = "";
        string[]? values = null;
        if (result.IsError)
        {
            var observed = DifferentialErrors.Observe(result.Error);
            outcome = "err " + observed.Category;
            // The shared payload as the Lean side prints it (kind and names; `CoreTests/HostParentDifferential.lean` `sharedError`).
            if (observed.Payload is { } p)
                payload = p.Kind + "[" + string.Join(",", p.Names) + "]";
            error = KatLangError.FormatEvalError(result.Error);
        }
        else
        {
            var value = result.Value.Value;
            outcome = $"ok raw={SemanticExplorerHarness.Neutral(value)} n={result.Value.EmittedCount}";
            if (rows == 1)
                values = [SemanticExplorerHarness.Neutral(value)];
            else if (result.Value.EmittedCount == rows && value is Result.SequenceValue sequence && sequence.Items.Count == rows)
                values = sequence.Items.Select(SemanticExplorerHarness.Neutral).ToArray();
        }

        return new(outcome, payload, values, error, budget.TickCount, budget.ConsumedSteps, budget.ConsumedExpressionCheckpoints,
            budget.PeakDepth, budget.MaterializedItems, Draws(budget), budget.ExperimentDetachmentPoints);
    }

    // The number of raw 64-bit draws the run took from its seeded stream: the position of the stream's next value in a
    // fresh stream of the same seed.
    private static long Draws(EvaluationBudget budget)
    {
        var next = budget.RandomSource.NextUInt64();
        var reference = RandomSourceFactory.Create(Seed, RandomSourceFactory.ProductionEntropy);
        for (long i = 0; i < 1_000_000; i++)
            if (reference.NextUInt64() == next)
                return i;
        return -1;
    }

    internal static string FirstLine(string text)
    {
        var end = text.IndexOf('\n');
        return (end < 0 ? text : text[..end]).Trim();
    }

    // ── Output ──────────────────────────────────────────────────────────────────────────────────────────

    private static readonly JsonSerializerOptions Json = new() { DefaultIgnoreCondition = System.Text.Json.Serialization.JsonIgnoreCondition.WhenWritingNull };

    private static object Compact(RouteRecord r) => new Dictionary<string, object?>
    {
        ["o"] = r.Outcome, ["p"] = r.Payload, ["r"] = r.Rows, ["e"] = r.Error.Length == 0 ? null : r.Error,
        ["t"] = r.Ticks, ["s"] = r.Steps, ["c"] = r.Checkpoints, ["d"] = r.Depth, ["m"] = r.Materialized, ["rd"] = r.Draws,
        ["dp"] = r.Detach,
    };

    private static object Compact(ModeRecord m) => new Dictionary<string, object?>
    {
        ["gen"] = Compact(m.Generic), ["opt"] = Compact(m.Optimized), ["asy"] = Compact(m.Async),
    };

    internal static void Write(string file, Dictionary<string, object?> record)
    {
        var line = JsonSerializer.Serialize(record, Json);
        StreamWriter? writer;
        lock (WriteGate)
        {
            // One writer per file: GetOrAdd's factory may run twice under contention, and a file opens only once.
            if (!Writers.TryGetValue(file, out writer))
            {
                var stream = new FileStream(Path.Combine(Output!, file), FileMode.Append, FileAccess.Write, FileShare.Read);
                writer = new StreamWriter(stream, new UTF8Encoding(false)) { AutoFlush = false };
                Writers[file] = writer;
            }
        }
        lock (writer)
        {
            writer.Write(line);
            writer.Write('\n');
        }
    }

    internal static void FlushAll()
    {
        foreach (var writer in Writers.Values)
            lock (writer)
                writer.Flush();
    }

    /// <summary>
    /// Whether the TREE the Lean encoder would write for <paramref name="program"/> stays small: the number of root paths of
    /// its (possibly shared) graph, counted iteratively over <c>AstStructuralPreflight.TryGetChild</c> with a per-node memo,
    /// is below 200,000. A shared graph such as <c>DetachedPlannedLoopModeTests</c>' 2^40-path temp is evaluated, never
    /// encoded. A cycle or a node the preflight does not know counts as too large.
    /// </summary>
    internal static bool SmallEnoughToEncode(Expr program)
    {
        const long limit = 200_000;
        var memo = new Dictionary<object, long>(ReferenceEqualityComparer.Instance);
        var onStack = new HashSet<object>(ReferenceEqualityComparer.Instance);
        var stack = new Stack<(object Node, int Next, long Total)>();
        stack.Push((program, 0, 1));
        onStack.Add(program);
        try
        {
            while (stack.Count > 0)
            {
                var (node, next, total) = stack.Pop();
                if (total >= limit)
                    return false;
                if (AstStructuralPreflight.TryGetChild(node, next, out var child))
                {
                    stack.Push((node, next + 1, total));
                    if (memo.TryGetValue(child, out var known))
                    {
                        var (n, i, t) = stack.Pop();
                        stack.Push((n, i, t + known));
                    }
                    else if (!onStack.Add(child))
                        return false;
                    else
                        stack.Push((child, 0, 1));
                    continue;
                }

                memo[node] = total;
                onStack.Remove(node);
                if (stack.Count > 0)
                {
                    var (parent, index, parentTotal) = stack.Pop();
                    stack.Push((parent, index, parentTotal + total));
                }
                else
                    return total < limit;
            }
        }
        catch (InvalidOperationException)
        {
            return false;
        }
        return true;
    }

    /// <summary>One full record: the program's identity, its Lean text when encodable, and every mode's routes.</summary>
    internal static Dictionary<string, object?> FullRecord(
        string group, string id, string family, int[]? order, string note, string? source, Expr program, string? leanName,
        ProgramRecord observed, bool encode = true, string kind = "source")
    {
        string? lean = null, leanError = null, rootRows = null;
        if (leanName is null && encode && !SmallEnoughToEncode(program))
            leanError = "not encoded: the shared graph expands to 200,000 or more nodes";
        else if (leanName is null && encode)
        {
            try
            {
                lean = LeanAstEncoder.EncodeExpr(program);
                if (program is Expr.AlgorithmExpr { Algorithm: var root })
                    rootRows = LeanAstEncoder.EncodeRootRowInputs(root);
            }
            catch (Exception exception)
            {
                leanError = exception.GetType().Name + ": " + FirstLine(exception.Message);
            }
        }
        else if (leanName is not null && program is Expr.AlgorithmExpr { Algorithm: var named })
        {
            try
            {
                rootRows = LeanAstEncoder.EncodeRootRowInputs(named);
            }
            catch (Exception exception)
            {
                leanError = exception.GetType().Name + ": " + FirstLine(exception.Message);
            }
        }

        return new Dictionary<string, object?>
        {
            ["g"] = group, ["id"] = id, ["fam"] = family, ["ord"] = order, ["note"] = note, ["src"] = source,
            ["kind"] = kind, ["lean"] = lean, ["leanName"] = leanName, ["rr"] = rootRows, ["le"] = leanError,
            ["rows"] = RowCount(program),
            ["today"] = Compact(observed.Today), ["none"] = Compact(observed.None), ["tiers"] = Compact(observed.Tiers),
            ["fresh"] = Compact(observed.Fresh),
            ["today2"] = observed.TodayAgain is { } again ? Compact(again) : null,
        };
    }

    // ── Row orders ──────────────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// The other orders of the root rows of <paramref name="source"/> when its last line holds every root row as a
    /// comma-separated list (checked by the caller against the parsed root's row count): every order up to four rows,
    /// otherwise 23 further orders chosen by a fixed seed (rotations and reversals first).
    /// </summary>
    internal static IEnumerable<(int[] Order, string Source)> RowOrders(string source, int rootRows)
    {
        var text = source.ReplaceLineEndings("\n").TrimEnd('\n', ' ');
        var cut = text.LastIndexOf('\n');
        var prefix = cut < 0 ? "" : text[..(cut + 1)];
        var last = cut < 0 ? text : text[(cut + 1)..];
        if (last.Length == 0 || char.IsWhiteSpace(last[0]) || last.Contains('#'))
            yield break;
        var rows = SplitTopLevel(last);
        if (rows is null || rows.Count < 2 || rows.Count != rootRows || rows.Any(IsDeclarationLike))
            yield break;

        foreach (var order in Orders(rows.Count))
            yield return (order, prefix + string.Join(", ", order.Select(i => rows[i].Trim())) + "\n");
    }

    private static IEnumerable<int[]> Orders(int n)
    {
        var identity = Enumerable.Range(0, n).ToArray();
        var seen = new HashSet<string>(StringComparer.Ordinal) { string.Join(".", identity) };
        IEnumerable<int[]> candidates;
        if (n <= 4)
            candidates = Permutations(identity);
        else
        {
            var list = new List<int[]> { identity.Reverse().ToArray() };
            for (var r = 1; r < n; r++)
                list.Add(identity.Skip(r).Concat(identity.Take(r)).ToArray());
            var random = new Random(n * 7919);
            for (var i = 0; i < 400; i++)
                list.Add(identity.OrderBy(_ => random.Next()).ToArray());
            candidates = list;
        }

        var produced = 0;
        foreach (var order in candidates)
        {
            if (!seen.Add(string.Join(".", order)))
                continue;
            yield return order;
            if (++produced == 23)
                yield break;
        }
    }

    private static IEnumerable<int[]> Permutations(int[] items)
    {
        if (items.Length <= 1)
        {
            yield return items;
            yield break;
        }
        for (var i = 0; i < items.Length; i++)
        {
            var rest = items.Where((_, j) => j != i).ToArray();
            foreach (var tail in Permutations(rest))
                yield return [items[i], .. tail];
        }
    }

    private static List<string>? SplitTopLevel(string line)
    {
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        var quoted = false;
        for (var i = 0; i < line.Length; i++)
        {
            var c = line[i];
            if (quoted)
            {
                if (c == '\'') quoted = false;
                continue;
            }
            switch (c)
            {
                case '\'': quoted = true; break;
                case '(' or '[' or '{': depth++; break;
                case ')' or ']' or '}': depth--; if (depth < 0) return null; break;
                case ',' when depth == 0:
                    parts.Add(line[start..i]);
                    start = i + 1;
                    break;
            }
        }
        if (depth != 0 || quoted)
            return null;
        parts.Add(line[start..]);
        return parts.Any(string.IsNullOrWhiteSpace) ? null : parts;
    }

    private static bool IsDeclarationLike(string row)
    {
        var trimmed = row.Trim();
        if (trimmed.StartsWith("open ", StringComparison.Ordinal) || trimmed.EndsWith('*'))
            return true;
        var depth = 0;
        for (var i = 0; i < trimmed.Length; i++)
        {
            var c = trimmed[i];
            if (c is '(' or '[' or '{') depth++;
            else if (c is ')' or ']' or '}') depth--;
            else if (c == '=' && depth == 0)
            {
                var before = i > 0 ? trimmed[i - 1] : ' ';
                var after = i + 1 < trimmed.Length ? trimmed[i + 1] : ' ';
                if (before is not ('=' or '<' or '>' or '!') && after != '=')
                    return true;
            }
        }
        return false;
    }
}

/// <summary>
/// THE CAPTURE of every program a test class evaluates (<c>WITHOUT_DETACHMENT_CAPTURE</c>, the class names separated by
/// commas): installed by a module initializer, it receives each program at <c>Evaluator.PrepareAdmittedRun</c> (the scratch
/// hook <c>ExperimentCapture</c>), names it by the running test of a captured class, and observes it once, outside the test's
/// execution context, in every mode. A program whose Lean text (or, when it has none, whose reference) was seen is skipped.
/// </summary>
internal static class WithoutDetachmentCapture
{
    private static readonly HashSet<string> Seen = new(StringComparer.Ordinal);
    private static readonly ConditionalWeakTable<Expr, object> SeenTrees = new();
    private static readonly Dictionary<string, int> Numbers = new(StringComparer.Ordinal);
    private static readonly object Gate = new();
    private static string[] s_classes = [];
    private static readonly ConditionalWeakTable<Expr, string[]> ForcedTrees = new();

    /// <summary>
    /// Registers a tree the test classes' <c>MisExposed</c> helpers built by forcing <paramref name="paths"/> exported in
    /// the elaboration of <paramref name="source"/> (instrumented helpers only), so the capture observes its correctly
    /// classified twin too.
    /// </summary>
    internal static Expr Forced(Expr program, string source, string[] paths)
    {
        ForcedTrees.AddOrUpdate(program, [source, .. paths]);
        return program;
    }

    [ModuleInitializer]
    internal static void Install()
    {
        var classes = Environment.GetEnvironmentVariable("WITHOUT_DETACHMENT_CAPTURE");
        if (string.IsNullOrEmpty(classes) || WithoutDetachment.Output is null)
            return;
        s_classes = classes.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        ExperimentCapture.Hook = OnRun;
    }

    private static void OnRun(Expr program)
    {
        var (testClass, test) = CallingTest();
        if (testClass is null)
            return;

        string? lean = null;
        try
        {
            if (WithoutDetachment.SmallEnoughToEncode(program))
                lean = LeanAstEncoder.EncodeExpr(program);
        }
        catch (Exception)
        {
            // A tree the encoder refuses, or one too large to write, is deduplicated by reference.
        }

        string id;
        lock (Gate)
        {
            if (lean is not null ? !Seen.Add(lean) : SeenTrees.TryGetValue(program, out _))
                return;
            if (lean is null)
                SeenTrees.Add(program, Gate);
            Numbers[test!] = Numbers.GetValueOrDefault(test!) + 1;
            id = test + "#" + Numbers[test!].ToString(CultureInfo.InvariantCulture);
        }

        var group = testClass == "DetachedPlannedLoopModeTests" ? "DP" : testClass == "DetachedExportedEvaluationTests" ? "DE" : testClass;
        var observed = WithoutDetachment.ObserveIsolated(program, again: true);
        string? source = null, forced = null;
        Dictionary<string, object?>? twin = null;
        if (ForcedTrees.TryGetValue(program, out var origin))
        {
            source = origin[0];
            forced = string.Join(", ", origin[1..]);
            // The correctly classified twin: the same source elaborated by the front end (allowing a never-passing read,
            // which a correct classification refuses before the run; the tree a host would hand the evaluator).
            var correct = new Expr.AlgorithmExpr(DetachedExportedEvaluationTests.HostTree(source));
            twin = WithoutDetachment.FullRecord(group, id + "/twin", id, null, "correctly classified twin", source, correct, null,
                WithoutDetachment.ObserveIsolated(correct, again: false), encode: false, kind: "classified");
        }

        // A captured tree carries no record of how the test built it unless it is a registered forced tree.
        var kind = forced is null ? "captured" : "forced";
        var note = forced is null ? "" : "forced exported: " + forced;
        var record = WithoutDetachment.FullRecord(group, id, id, null, note, source, program, null, observed, kind: kind);
        record["twin"] = twin;
        WithoutDetachment.Write("capture.jsonl", record);
        // The same tree with its root rows reversed (B1 (ii) measurement: host and forced trees are reversed too).
        if (WithoutDetachment.Reversed(program) is { } reversed)
            WithoutDetachment.Write("capture.jsonl", WithoutDetachment.FullRecord(group, id + "@rev", id,
                WithoutDetachment.ReversedOrder(program), note + (note.Length == 0 ? "" : "; ") + "root rows reversed", source,
                reversed, null, WithoutDetachment.ObserveIsolated(reversed, again: true), kind: kind));
        WithoutDetachment.FlushAll();
    }

    private static readonly Regex StateMachine = new(@"^<(?<name>[A-Za-z0-9_]+)>d__\d+$", RegexOptions.CultureInvariant);

    /// <summary>The outermost frame of a captured class: its class and the test method's name.</summary>
    private static (string? Class, string? Test) CallingTest()
    {
        string? foundClass = null, found = null;
        foreach (var frame in new StackTrace().GetFrames())
        {
            var method = frame.GetMethod();
            var type = method?.DeclaringType;
            if (type is null)
                continue;
            if (type.DeclaringType is { } outer && s_classes.Contains(outer.Name) && StateMachine.Match(type.Name) is { Success: true } match)
            {
                foundClass = outer.Name;
                found = match.Groups["name"].Value;
            }
            else if (s_classes.Contains(type.Name) && method is { } direct && !direct.Name.StartsWith('<') && direct.IsPublic)
            {
                foundClass = type.Name;
                found = direct.Name;
            }
        }
        return (foundClass, found);
    }
}

/// <summary>The replay's explicit witnesses and corpora (<c>WITHOUT_DETACHMENT_PARTS</c>).</summary>
public sealed class WithoutDetachmentReplay
{
    private sealed record Item(string Group, string Id, string Family, int[]? Order, string Note, string? Source,
        Func<Task<Expr>> Build, string? LeanName, bool Full, bool Again, string Kind = "source");

    [Fact]
    public async Task Record()
    {
        if (WithoutDetachment.Output is null)
            return;
        var parts = (Environment.GetEnvironmentVariable("WITHOUT_DETACHMENT_PARTS")
                ?? "oe,rh,cf,hp,c1,c5,conformance,tutorial,generator,explorer,generated,reentry,literals")
            .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        var log = new StringBuilder();
        foreach (var part in parts)
        {
            var started = Stopwatch.StartNew();
            List<Item> items;
            try
            {
                items = await Load(part);
            }
            catch (Exception exception)
            {
                File.AppendAllText(Path.Combine(WithoutDetachment.Output!, "record.log"),
                    $"part {part} failed to load: {exception.GetType().Name}: {exception.Message.ReplaceLineEndings(" ⏎ ")}\n");
                throw;
            }

            Assert.NotEmpty(items);
            var failures = new ConcurrentBag<string>();
            var interesting = 0;
            var written = 0;
            var refused = 0;
            await Parallel.ForEachAsync(items, new ParallelOptions { MaxDegreeOfParallelism = Math.Max(1, Environment.ProcessorCount - 2) },
                async (item, _) =>
                {
                    Expr program;
                    try
                    {
                        program = await item.Build();
                    }
                    catch (Exception exception)
                    {
                        // A corpus program the front end refuses is not evaluated; only a witness's failure is listed.
                        if (item.Full)
                            failures.Add($"{item.Id}: {exception.GetType().Name}: {exception.Message.ReplaceLineEndings(" ⏎ ")}");
                        else
                            Interlocked.Increment(ref refused);
                        return;
                    }

                    WithoutDetachment.LimitLiteral.Value = item.Group == "test-literal";
                    var observed = await WithoutDetachment.Observe(program, item.Again);
                    if (item.Full || observed.Interesting)
                    {
                        Interlocked.Increment(ref interesting);
                        WithoutDetachment.Write(part + ".jsonl", WithoutDetachment.FullRecord(
                            item.Group, item.Id, item.Family, item.Order, item.Note, item.Source, program, item.LeanName, observed,
                            kind: item.Kind));
                    }
                    else
                    {
                        // An uninteresting corpus program: no detachment point on any route, every mode and route alike.
                        WithoutDetachment.Write(part + ".plain.tsv", new Dictionary<string, object?>
                        {
                            ["g"] = item.Group, ["id"] = item.Id, ["shared"] = observed.Today.Generic,
                        });
                    }
                    Interlocked.Increment(ref written);
                });
            WithoutDetachment.FlushAll();
            log.Append($"part {part}: {items.Count} items, {written} observed, {interesting} full records, {failures.Count} witness build failures, {refused} corpus programs refused by the front end, {started.Elapsed}\n");
            foreach (var failure in failures.OrderBy(static f => f, StringComparer.Ordinal))
                log.Append("  build failure " + failure + "\n");
            File.AppendAllText(Path.Combine(WithoutDetachment.Output!, "record.log"), log.ToString());
            log.Clear();
            Assert.Empty(failures);
            Assert.True(written > 0, $"No program of {part} was evaluated.");
        }
    }

    private static Item Witness(string group, string id, string note, string source, Func<string, Task<Expr>>? build = null,
        string family = "", int[]? order = null, bool full = true, bool again = true, string kind = "source")
    {
        build ??= static s => Task.FromResult<Expr>(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(s).Root));
        return new(group, id, family.Length == 0 ? id : family, order, note, source, () => build(source), null, full, again, kind);
    }

    /// <summary>A host-built tree and, when it has at least two root rows, the same tree with its root rows reversed.</summary>
    private static IEnumerable<Item> TreeWithReversal(string group, string id, string note, string? source, Func<Expr> tree,
        string? leanName, string kind = "host")
    {
        yield return new(group, id, id, null, note, source, () => Task.FromResult(tree()), leanName, true, true, kind);
        var program = tree();
        if (WithoutDetachment.Reversed(program) is not null)
            yield return new(group, id + "@rev", id, WithoutDetachment.ReversedOrder(program), note + "; root rows reversed", source,
                () => Task.FromResult(WithoutDetachment.Reversed(tree())!), null, true, true, kind);
    }

    /// <summary>The witness and, when its last line lists every root row, each other row order of it.</summary>
    private static async Task<List<Item>> WithOrders(string group, string id, string note, string source, Func<string, Task<Expr>>? build = null,
        string kind = "source")
    {
        build ??= static s => Task.FromResult<Expr>(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(s).Root));
        var items = new List<Item> { Witness(group, id, note, source, build, kind: kind) };
        int rootRows;
        try
        {
            rootRows = WithoutDetachment.RowCount(await build(source));
        }
        catch (Exception)
        {
            return items;
        }
        foreach (var (order, permuted) in WithoutDetachment.RowOrders(source, rootRows))
            items.Add(Witness(group, id + "@" + string.Join(".", order.Select(i => i + 1)), note, permuted, build, family: id, order: order,
                kind: kind));
        return items;
    }

    private static async Task<List<Item>> Load(string part)
    {
        var list = new List<Item>();
        var root = RepoRoot.Find();
        var seenSources = new HashSet<string>(StringComparer.Ordinal);
        // Every written witness is listed under its own id first; then the other orders of each, except a source already
        // listed in the group under the same builder (the owner establishment replay's families list every order
        // themselves, so their order variants are those witnesses).
        var bases = new List<(string Group, string Id, string Note, string Source, Func<string, Task<Expr>>? Build, string Kind)>();
        Task AddWithOrders(string group, string id, string note, string source, Func<string, Task<Expr>>? build = null,
            string kind = "source")
        {
            bases.Add((group, id, note, source, build, kind));
            return Task.CompletedTask;
        }

        switch (part)
        {
            case "counterexample":
            {
                // Stable names, independent of xUnit's enumeration order. Repeat the two failing host shapes
                // in reverse, with the owner's ordinary-source D2 pair and the original HP-18a as controls.
                foreach (var reverse in new[] { false, true })
                    list.Add(new("C5", reverse ? "Free@2.1" : "Free", "Free", reverse ? [1, 0] : null,
                        "Exported P = Expr.Param(x), no lexical owner", reverse ? "G(9), G(7)" : "G(7), G(9)",
                        () => Task.FromResult(WithoutDetachmentWitnesses.FreeParameterTree(
                            PropertyExposure.Exported, invoke: false, reverse: reverse)), null, true, true, "host"));
                var guard = DetachedExportedEvaluationTests.AttachedOutcomes()
                    .Single(row => ((string)row[0]).Contains("B = F.P + 0", StringComparison.Ordinal));
                await AddWithOrders("DE", "RunScopedReader", "forced exported: F.P", (string)guard[0],
                    s => Task.FromResult(DetachedExportedEvaluationTests.MisExposed(s, (string)guard[1])), kind: "forced");
                foreach (var w in OwnerEstablishmentWitnessList.All().Where(w => w.Id is "D2.1" or "D2.2"))
                    list.Add(Witness(w.Group, w.Id, w.Note, w.Source));
                var hp = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-18a");
                list.AddRange(TreeWithReversal("HP", hp.Id, hp.Description, null, () => hp.Program, hp.LeanName));
                break;
            }
            case "oe":
                foreach (var witness in OwnerEstablishmentWitnessList.All())
                    await AddWithOrders(witness.Group, witness.Id, witness.Note, witness.Source);
                break;
            case "rh":
            {
                var receiverHead = Path.Combine(root, "docs", "design", "experiments", "receiver-head");
                await AddWithOrders("RH", "RH-original", "receiver-head original.kat",
                    File.ReadAllText(Path.Combine(receiverHead, "original.kat")).ReplaceLineEndings("\n"));
                foreach (var (id, source) in Sources.Variants(File.ReadAllText(Path.Combine(receiverHead, "witness.kat")).ReplaceLineEndings("\n")))
                    await AddWithOrders("RH", "RH-" + id, "receiver-head variant " + id, source);
                break;
            }
            case "cf":
                foreach (var file in new[] { "call-reference-demand.json", "loop-steps.json", "exposure-shapes.json" })
                {
                    using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(root, "conformance", "features", file)));
                    foreach (var entry in document.RootElement.EnumerateArray())
                    {
                        var id = entry.GetProperty("id").GetString()!;
                        var outcome = entry.GetProperty("outcome").GetString();
                        if (outcome is "Evaluates" or "EvalError")
                            await AddWithOrders("CF", "CF-" + id, file + " (" + outcome + ")", entry.GetProperty("source").GetString()!);
                        if (entry.TryGetProperty("probes", out var probes))
                        {
                            var index = 0;
                            foreach (var probe in probes.EnumerateArray())
                            {
                                index++;
                                await AddWithOrders("CF", "CF-" + id + "/probe" + index.ToString(CultureInfo.InvariantCulture), file + " probe",
                                    probe.GetProperty("source").GetString()!);
                            }
                        }
                    }
                }
                break;
            case "hp":
                foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
                {
                    var program = hostCase.Program;
                    var leanName = hostCase.Divergence is null ? hostCase.LeanName : null;
                    if (HostParentDifferentialCorpus.ClassifiedSourceOf(program) is { } classified)
                    {
                        // The front end's own classification of ordinary source: its other orders are that source permuted.
                        list.Add(new("HP", hostCase.Id, hostCase.Id, null, hostCase.Description, null, () => Task.FromResult(program),
                            leanName, true, true, "classified"));
                        foreach (var (order, permuted) in WithoutDetachment.RowOrders(classified, WithoutDetachment.RowCount(program)))
                            list.Add(Witness("HP", hostCase.Id + "@" + string.Join(".", order.Select(i => i + 1)), hostCase.Description,
                                permuted, family: hostCase.Id, order: order));
                    }
                    else
                        list.AddRange(TreeWithReversal("HP", hostCase.Id, hostCase.Description, null, () => program, leanName));
                }
                break;
            case "c1":
                foreach (var witness in WithoutDetachmentWitnesses.KeySoundness())
                    await AddWithOrders(witness.Group, witness.Id, witness.Note, witness.Source, witness.Build, witness.Kind);
                break;
            case "c5":
                foreach (var witness in WithoutDetachmentWitnesses.Misclassification())
                {
                    if (witness.Tree is { } tree)
                        list.AddRange(TreeWithReversal(witness.Group, witness.Id, witness.Note, witness.Source, tree, null, witness.Kind));
                    else
                        await AddWithOrders(witness.Group, witness.Id, witness.Note, witness.Source, witness.Build, witness.Kind);
                }
                break;
            case "conformance":
                foreach (var c in new SharedConformanceFiles(Path.Combine(root, "conformance")).ReadCases())
                {
                    list.Add(Corpus("conformance", c.Id, c.Source));
                    for (var i = 0; i < c.Probes.Count; i++)
                        list.Add(Corpus("conformance-probe", $"{c.Id}#probe{i + 1}", c.Probes[i].Probe));
                }
                break;
            case "tutorial":
            {
                var ordinal = 0;
                foreach (var example in TutorialCorpus.Examples)
                    list.Add(Corpus("tutorial", (ordinal++).ToString(CultureInfo.InvariantCulture), example.Source));
                break;
            }
            case "generator":
            {
                foreach (var c in new SharedConformanceFiles(Path.Combine(root, "conformance")).ReadCases())
                    if (c.IncludeInGeneratorPrompt)
                        list.Add(Corpus("generator-prompt", c.Id, c.Source));
                var path = Path.Combine(root, ".github", "agents", "katlang-generator.agent.md");
                var lines = File.ReadAllLines(path);
                var fence = 0;
                for (var i = 0; i < lines.Length; i++)
                {
                    if (!lines[i].TrimStart().StartsWith("```kat", StringComparison.Ordinal))
                        continue;
                    var start = i + 1;
                    var end = start;
                    while (end < lines.Length && !lines[end].TrimStart().StartsWith("```", StringComparison.Ordinal))
                        end++;
                    list.Add(Corpus("generator-agent-fence", $"{++fence}@{start + 1}", string.Join("\n", lines[start..end])));
                    i = end;
                }
                break;
            }
            case "explorer":
                foreach (var c in SemanticExplorerCorpus.AllCases())
                    list.Add(Corpus("explorer", c.Id, c.Source));
                break;
            case "generated":
                foreach (var c in SemanticCorpus.All())
                    foreach (var member in c.Members)
                        list.Add(Corpus("generated-sem2b", member.Role == SemanticMember.BaseRole ? c.CaseId : c.CaseId + "/" + member.Role,
                            SemanticGeneratedLeanArtifactTests.IdentityPrelude + member.Source));
                break;
            case "reentry":
                foreach (var c in ConsultedLevelReentryFamily.Cases)
                    list.Add(Corpus("reentry-family", c.Id, c.Source));
                break;
            case "literals":
            {
                var file = Environment.GetEnvironmentVariable("WITHOUT_DETACHMENT_LITERALS");
                if (string.IsNullOrEmpty(file))
                    break;
                foreach (var line in File.ReadLines(file))
                {
                    var tab = line.IndexOf('\t');
                    if (tab < 0)
                        continue;
                    string literal;
                    try
                    {
                        literal = JsonSerializer.Deserialize<string>(line[(tab + 1)..])!;
                    }
                    catch (JsonException)
                    {
                        // A literal holding a lone surrogate (a lexer test) is no UTF-16 program text the probe can hold.
                        continue;
                    }
                    list.Add(Corpus("test-literal", line[..tab], literal));
                }
                break;
            }
            default:
                throw new ArgumentException("unknown part " + part);
        }

        var expanded = new List<List<Item>>();
        foreach (var (group, id, note, source, build, kind) in bases)
            expanded.Add(await WithOrders(group, id, note, source, build, kind));
        string Key(Item item, Func<string, Task<Expr>>? build)
            => item.Group + "\u0001" + (build is null ? "parse" : RuntimeHelpers.GetHashCode(build).ToString(CultureInfo.InvariantCulture))
                + "\u0001" + item.Source;
        for (var i = 0; i < bases.Count; i++)
            if (seenSources.Add(Key(expanded[i][0], bases[i].Build)))
                list.Add(expanded[i][0]);
        for (var i = 0; i < bases.Count; i++)
            foreach (var variant in expanded[i].Skip(1))
                if (seenSources.Add(Key(variant, bases[i].Build)))
                    list.Add(variant);

        return list;
    }

    // A corpus program is evaluated only when the front end accepts it; its full record is written only when it reaches a
    // detachment point or any mode or route differs (`ProgramRecord.Interesting`).
    private static Item Corpus(string group, string id, string source)
        => new(group, id, id, null, "", source, () =>
        {
            var parsed = SourceProvenance.ParseAllowingDiagnostics(source.ReplaceLineEndings("\n"));
            if (parsed.HasFrontEndErrors)
                throw new InvalidOperationException("front-end error");
            return Task.FromResult<Expr>(new Expr.AlgorithmExpr(parsed.Root));
        }, null, Full: false, Again: false);
}
