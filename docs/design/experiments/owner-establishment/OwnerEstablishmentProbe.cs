using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Text.Json;
using System.Text.RegularExpressions;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// THE OWNER ESTABLISHMENT REPLAY'S C# SIDE (December 2026). Copied into a scratch copy of <c>KatLang.Tests</c> by
/// <c>reproduce.ps1</c>, never built in the repository. Every witness program is recorded ONCE in
/// <c>$OWNER_ESTABLISHMENT_OUT/witnesses.jsonl</c>: its group and id, the C# observation of the host-parent harness
/// (<see cref="HostParentDifferentialHarness.Observe"/>: every C# route agreeing on value, emitted count, error payload and
/// <c>tick()</c> count), and its Lean text (<see cref="LeanAstEncoder"/>), which <c>replay.py</c> runs through today's Lean
/// evaluator and the model.
/// </summary>
internal static class OwnerEstablishmentCapture
{
    private static readonly object Gate = new();
    private static readonly HashSet<string> Seen = new(StringComparer.Ordinal);
    private static readonly Dictionary<string, int> Numbers = new(StringComparer.Ordinal);
    private static readonly ConditionalWeakTable<Expr, Origin> Origins = new();

    private sealed record Origin(string Source, string How);

    internal static string? Output => Environment.GetEnvironmentVariable("OWNER_ESTABLISHMENT_OUT");

    /// <summary>Registers the source a test helper built <paramref name="program"/> from (instrumented helpers only).</summary>
    internal static Expr Source(Expr program, string source, string how)
    {
        Origins.AddOrUpdate(program, new Origin(source, how));
        return program;
    }

    /// <summary>The instrumented run helper's hook: records <paramref name="program"/> and returns <paramref name="value"/>.</summary>
    internal static T Pass<T>(Expr program, T value)
    {
        Capture(program);
        return value;
    }

    /// <summary>Records a program a test of <c>DetachedExportedEvaluationTests</c> runs, once, under the test's name.</summary>
    internal static void Capture(Expr program)
    {
        if (Output is null)
            return;
        Origins.TryGetValue(program, out var origin);
        Record("DE", CallingTest(), origin?.How ?? "", program, leanName: null, source: origin?.Source, numbered: true);
    }

    /// <summary>
    /// Records one program: its C# observation and its Lean text. With <paramref name="numbered"/>, a program whose Lean
    /// text was recorded before is skipped, and the id is <paramref name="id"/> with an ordinal.
    /// </summary>
    internal static void Record(string group, string id, string note, Expr program, string? leanName, string? source, bool numbered)
    {
        string? lean = null, leanError = null, rootRows = null;
        try
        {
            lean = leanName ?? LeanAstEncoder.EncodeExpr(program);
            if (program is Expr.AlgorithmExpr { Algorithm: var root })
                rootRows = LeanAstEncoder.EncodeRootRowInputs(root);
        }
        catch (Exception e)
        {
            leanError = e.GetType().Name + ": " + FirstLine(e.Message);
        }

        lock (Gate)
        {
            if (numbered)
            {
                if (!Seen.Add(lean ?? leanError + "\n" + source))
                    return;
                Numbers[id] = Numbers.GetValueOrDefault(id) + 1;
                id = id + "#" + Numbers[id].ToString(System.Globalization.CultureInfo.InvariantCulture);
            }
        }

        string csharp, payload = "-";
        long? ticks = null;
        int? published = null;
        try
        {
            var hostCase = new HostParentCase("OE-" + id, note, program, []);
            var observation = ObserveProduction(hostCase);
            csharp = observation.Neutral;
            if (observation.ErrorPayload is { } error)
                payload = error.Kind + "[" + string.Join(",", error.Names) + "]";
            ticks = observation.Ticks.Generic;
            published = observation.PublishedTotal;
        }
        catch (Exception e)
        {
            csharp = "exception " + e.GetType().Name + ": " + FirstLine(e.Message);
        }

        var retry = group == "RETRY" ? ObserveRetry((Expr.AlgorithmExpr)program) : null;
        Write(new Dictionary<string, object?>
        {
            ["group"] = group, ["id"] = id, ["note"] = note, ["source"] = source,
            ["csharp"] = csharp, ["payload"] = payload, ["ticks"] = ticks, ["published"] = published,
            ["lean"] = leanName is null ? lean : null, ["leanName"] = leanName, ["rootRows"] = rootRows, ["leanError"] = leanError, ["retry"] = retry,
        });
    }

    // A mutation test still runs with its requested seam. Its separate baseline observation must use production settings.
    private static HostParentObservation ObserveProduction(HostParentCase hostCase)
    {
        if (DetachedEvaluationTestSeam.Current is null)
            return HostParentDifferentialHarness.Observe(hostCase);

        Task<HostParentObservation> production;
        using (ExecutionContext.SuppressFlow())
            production = Task.Run(() => HostParentDifferentialHarness.Observe(hostCase));
        return production.GetAwaiter().GetResult();
    }

    // An ordinary root stops at the first error. This internal driver deliberately catches it and dispatches the
    // second written row in the very same root activation, cache and budget.
    private static string ObserveRetry(Expr.AlgorithmExpr expression)
    {
        var prelude = BuiltinRegistry.CreateRuntimePreludeAlgorithm();
        var ctx = Evaluator.EvalCtx.Empty with
        {
            CallStack = [prelude],
            Services = Evaluator.RunServices.Unconfigured with { ZeroArgPropertyResultCache = new RunScopedZeroArgPropertyResultCache() },
        };
        ctx.Budget.DecideInvocationPlanRetention(Evaluator.ProgramMayCaptureCalls(expression));
        var root = Evaluator.WireOpenBlockToGlobalScope(expression.Algorithm, prelude);
        ctx = Evaluator.EnterAlgorithmBody(root, ctx, []);
        var attempts = new List<string>();
        foreach (var row in root.Output)
        {
            var result = Evaluator.EvalCounted(row, ctx, []);
            Assert.True(result.IsError);
            attempts.Add(DifferentialErrors.Observe(result.Error).Category + "@" + ctx.Budget.TickCount);
        }
        return string.Join(",", attempts);
    }

    /// <summary>A HOST-PARENT corpus case: recorded under its own id, its Lean text the corpus module's definition.</summary>
    internal static void RecordCorpusCase(HostParentCase hostCase)
    {
        string csharp, payload = "-";
        long? ticks = null;
        int? published = null;
        try
        {
            var observation = HostParentDifferentialHarness.Observe(hostCase);
            csharp = observation.Neutral;
            if (observation.ErrorPayload is { } error)
                payload = error.Kind + "[" + string.Join(",", error.Names) + "]";
            ticks = observation.Ticks.Generic;
            published = observation.PublishedTotal;
        }
        catch (Exception e)
        {
            csharp = "exception " + e.GetType().Name + ": " + FirstLine(e.Message);
        }

        string? rootRows = hostCase.Program is Expr.AlgorithmExpr { Algorithm: var root } ? LeanAstEncoder.EncodeRootRowInputs(root) : null;
        Write(new Dictionary<string, object?>
        {
            ["group"] = "HP", ["id"] = hostCase.Id, ["note"] = hostCase.Description, ["source"] = null,
            ["csharp"] = csharp, ["payload"] = payload, ["ticks"] = ticks, ["published"] = published,
            ["lean"] = null, ["leanName"] = hostCase.LeanName, ["rootRows"] = rootRows, ["leanError"] = null,
            ["divergence"] = hostCase.Divergence is null ? null : "reviewed Lean/C# divergence",
        });
    }

    private static void Write(Dictionary<string, object?> record)
    {
        var line = JsonSerializer.Serialize(record);
        lock (Gate)
            File.AppendAllText(Path.Combine(Output!, "witnesses.jsonl"), line + "\n");
    }

    private static string FirstLine(string text)
    {
        var end = text.IndexOf('\n');
        return (end < 0 ? text : text[..end]).Trim();
    }

    private static readonly Regex StateMachine = new(@"^<(?<name>[A-Za-z0-9_]+)>d__\d+$", RegexOptions.CultureInvariant);

    /// <summary>The test method of <c>DetachedExportedEvaluationTests</c> whose evaluation is running (its outermost frame).</summary>
    private static string CallingTest()
    {
        string? found = null;
        foreach (var frame in new StackTrace().GetFrames())
        {
            var method = frame.GetMethod();
            var type = method?.DeclaringType;
            if (type is null)
                continue;
            if (type.DeclaringType?.Name == "DetachedExportedEvaluationTests" && StateMachine.Match(type.Name) is { Success: true } match)
                found = match.Groups["name"].Value;
            else if (type.Name == "DetachedExportedEvaluationTests" && method is { } direct && !direct.Name.StartsWith('<'))
                found = direct.Name;
        }
        return found ?? "unknown";
    }
}

/// <summary>The explicit witnesses: the review's programs and reconstructions, the new witnesses, and the tracked corpora.</summary>
public sealed class OwnerEstablishmentWitnesses
{
    [Fact]
    public void Record()
    {
        if (OwnerEstablishmentCapture.Output is null)
            return;
        var repo = RepoRoot.Find();

        foreach (var witness in OwnerEstablishmentWitnessList.All())
            RecordSource(witness.Group, witness.Id, witness.Note, witness.Source);

        // HP-19 … HP-29 and HP-32 of the host-parent corpus, under their own ids and Lean definitions.
        foreach (var hostCase in HostParentDifferentialCorpus.AllCases())
        {
            if (Regex.Match(hostCase.Id, @"^HP-(\d+)") is { Success: true } match
                && int.Parse(match.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture) is (>= 19 and <= 29) or 32)
                OwnerEstablishmentCapture.RecordCorpusCase(hostCase);
        }

        // The receiver-head replay's sources (docs/design/experiments/receiver-head/), verbatim.
        var receiverHead = Path.Combine(repo, "docs", "design", "experiments", "receiver-head");
        RecordSource("RH", "RH-original", "receiver-head original.kat", File.ReadAllText(Path.Combine(receiverHead, "original.kat")).ReplaceLineEndings("\n"));
        foreach (var (id, source) in Sources.Variants(File.ReadAllText(Path.Combine(receiverHead, "witness.kat")).ReplaceLineEndings("\n")))
            RecordSource("RH", "RH-" + id, "receiver-head variant " + id, source);

        // Every case and probe of the two conformance files that carry ledger R-1's portable cases.
        foreach (var file in new[] { "call-reference-demand.json", "loop-steps.json" })
        {
            using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(repo, "conformance", "features", file)));
            foreach (var entry in document.RootElement.EnumerateArray())
            {
                var id = entry.GetProperty("id").GetString()!;
                var outcome = entry.GetProperty("outcome").GetString();
                if (outcome is "Evaluates" or "EvalError")
                    RecordSource("CF", "CF-" + id, file + " (" + outcome + ")", entry.GetProperty("source").GetString()!);
                if (entry.TryGetProperty("probes", out var probes))
                {
                    var index = 0;
                    foreach (var probe in probes.EnumerateArray())
                    {
                        index++;
                        RecordSource("CF", "CF-" + id + "/probe" + index.ToString(System.Globalization.CultureInfo.InvariantCulture),
                            file + " probe", probe.GetProperty("source").GetString()!);
                    }
                }
            }
        }
    }

    private static void RecordSource(string group, string id, string note, string source)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        OwnerEstablishmentCapture.Record(group, id, note, program, leanName: null, source: source, numbered: false);
    }
}
