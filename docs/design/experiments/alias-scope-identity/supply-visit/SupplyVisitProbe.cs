// Supply-visit study (8 December 2026; docs/design/experiments/alias-scope-identity/supply-visit/README.md).
// reproduce.sh copies this file into a scratch export of dotnet/src/KatLang, and patch.pl routes the hooks through it:
// each alias-chase visit (with its call path), each supply-time classification and the cell SupplyCell forms, each
// route decision and memo publication, each continuation or cancellation checkpoint, and the run gate. It is never
// built in the repository. Every hook only observes, except the SkipClassification switch, which is the Lean-like
// mutant: the supply-time classification answers "no reach" without running its chase (Lean `supplyNeed` classifies
// nothing).
using System.Diagnostics;
using System.Runtime.CompilerServices;
using KatLang.Evaluation;

namespace KatLang;

internal static class SupplyVisitProbe
{
    internal static volatile bool Enabled;
    internal static volatile bool SkipClassification;

    [ThreadStatic] private static int t_classifying;

    private static readonly object Gate = new();
    private static List<Event> s_events = [];

    internal sealed record Event(int Run, string Kind, string Text, bool InClassification, string? Stack);

    // Per run (budget) counters, keyed by the budget's identity.
    internal sealed class Counters
    {
        public int Visits, ClassificationVisits, RouteNavigations, ClassificationRouteNavigations, SettledRouteHits,
            RoutesLeftOpen, MemoPublications, ClassificationMemoPublications, ContinuationChecks, TokenChecks,
            CancellationChecks, ClassificationCheckpoints,
            Classifications, ClassificationsTrue, Supplies, RuntimeProjectionSupplies;
        public bool? ProgramMayReach;
        public string Describe() =>
            $"visits={Visits} classVisits={ClassificationVisits} routeNav={RouteNavigations} classRouteNav={ClassificationRouteNavigations} " +
            $"settledHits={SettledRouteHits} leftOpen={RoutesLeftOpen} memoPub={MemoPublications} classMemoPub={ClassificationMemoPublications} " +
            $"continuationChecks={ContinuationChecks} tokenChecks={TokenChecks} cancellationChecks={CancellationChecks} " +
            $"classCheckpoints={ClassificationCheckpoints} classifications={Classifications} " +
            $"classTrue={ClassificationsTrue} supplies={Supplies} rtSupplies={RuntimeProjectionSupplies} programMayReach={ProgramMayReach}";
    }

    private static readonly ConditionalWeakTable<EvaluationBudget, Counters> s_counters = new();
    private static readonly ConditionalWeakTable<EvaluationBudget, object> s_runIds = new();
    private static int s_nextRun;

    internal static bool InClassification => t_classifying > 0;

    internal static List<Event> Drain()
    {
        lock (Gate)
        {
            var drained = s_events;
            s_events = [];
            return drained;
        }
    }

    internal static Counters Of(EvaluationBudget budget) => s_counters.GetValue(budget, static _ => new Counters());

    internal static int RunId(EvaluationBudget budget)
        => (int)s_runIds.GetValue(budget, static _ => Interlocked.Increment(ref s_nextRun));

    internal static void EnterClassification() => t_classifying++;
    internal static void ExitClassification() => t_classifying--;

    private static void Add(EvaluationBudget budget, string kind, string text, bool stack)
    {
        lock (Gate)
            s_events.Add(new Event(RunId(budget), kind, text, InClassification, stack ? Frames() : null));
    }

    // The KatLang frames of the current stack, innermost first, without this probe's own frames.
    private static string Frames()
    {
        var trace = new StackTrace(2, false);
        var frames = new List<string>();
        foreach (var frame in trace.GetFrames())
        {
            var method = frame.GetMethod();
            if (method?.DeclaringType is not { } type)
                continue;
            var full = type.FullName ?? type.Name;
            if (!full.StartsWith("KatLang", StringComparison.Ordinal) || full.StartsWith("KatLang.Tests", StringComparison.Ordinal))
                continue;
            var owner = type.DeclaringType is { } outer && full.Contains('+') ? outer.Name + "." + type.Name : type.Name;
            frames.Add(owner + "." + method.Name);
        }
        // Collapse immediate repeats (async state machines, local functions).
        var collapsed = new List<string>();
        foreach (var name in frames)
            if (collapsed.Count == 0 || collapsed[^1] != name)
                collapsed.Add(name);
        return string.Join(" <- ", collapsed);
    }

    internal static void Visit(EvaluationBudget budget, string rootChase, bool follow, bool project, string alias, bool added)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters)
        {
            counters.Visits++;
            if (InClassification) counters.ClassificationVisits++;
        }
        Add(budget, "VISIT", $"root={rootChase} follow={follow} project={project} alias={alias} first={added}", stack: true);
    }

    internal static void RouteNavigation(EvaluationBudget budget, string alias)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters)
        {
            counters.RouteNavigations++;
            if (InClassification) counters.ClassificationRouteNavigations++;
        }
        Add(budget, "ROUTE", alias, stack: false);
    }

    internal static void SettledHit(EvaluationBudget budget)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters) counters.SettledRouteHits++;
        Add(budget, "SETTLED-ROUTE", "", stack: false);
    }

    internal static void RouteLeftOpen(EvaluationBudget budget)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters) counters.RoutesLeftOpen++;
        Add(budget, "OPEN-ROUTE", "", stack: false);
    }

    internal static void MemoPublication(EvaluationBudget budget, int keys)
    {
        if (!Enabled || keys == 0) return;
        var counters = Of(budget);
        lock (counters)
        {
            counters.MemoPublications += keys;
            if (InClassification) counters.ClassificationMemoPublications += keys;
        }
        Add(budget, "MEMO", $"keys={keys}", stack: false);
    }

    internal static void Checkpoint(EvaluationBudget budget, string which)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters)
        {
            switch (which)
            {
                case "CheckContinuation": counters.ContinuationChecks++; break;
                case "ObserveToken": counters.TokenChecks++; break;
                case "ObserveCancellation": counters.CancellationChecks++; break;
                default: throw new ArgumentOutOfRangeException(nameof(which), which, "Unknown checkpoint");
            }
            if (InClassification) counters.ClassificationCheckpoints++;
        }
        if (InClassification)
            Add(budget, "CHECKPOINT", which, stack: true);
    }

    internal static void Classification(EvaluationBudget budget, string expression, bool result, bool skipped)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters)
        {
            counters.Classifications++;
            if (result) counters.ClassificationsTrue++;
        }
        Add(budget, "CLASSIFY", $"expr={expression} result={result} skipped={skipped}", stack: true);
    }

    internal static void Supply(EvaluationBudget budget, string expression, bool runtimeProjection, string suspension, bool mayReach)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters)
        {
            counters.Supplies++;
            if (runtimeProjection) counters.RuntimeProjectionSupplies++;
        }
        Add(budget, "SUPPLY", $"expr={expression} runtimeProjection={runtimeProjection} suspension={suspension} runMayReach={mayReach}", stack: false);
    }

    internal static void Demand(EvaluationBudget budget, Expr expression, string channel)
    {
        if (Enabled && expression is Expr.DotCall { Args: null, Target: Expr.Resolve("A"), Name: "D" })
            Add(budget, "DEMAND-A.D", channel, stack: false);
    }

    internal static void AliasCellAccess(EvaluationBudget budget, string access)
    {
        if (Enabled)
            Add(budget, "ALIAS-CELL", access, stack: false);
    }

    internal static void ProgramReach(EvaluationBudget budget, bool programMayReach, bool deferred)
    {
        if (!Enabled) return;
        var counters = Of(budget);
        lock (counters) counters.ProgramMayReach = programMayReach;
        Add(budget, "PREFLIGHT", $"programMayReachRuntimeAlias={programMayReach} deferredRegions={deferred}", stack: false);
    }

    // A short printed form of an expression for the trace.
    internal static string Show(Expr expression) => expression switch
    {
        Expr.Resolve(var name) => name,
        Expr.Param(var name) => "param " + name,
        Expr.DotCall { Args: null } dot => Show(dot.Target) + "." + dot.Name,
        Expr.DotCall dot => Show(dot.Target) + "." + dot.Name + "(...)",
        Expr.Call call => Show(call.Function) + "(...)",
        Expr.AlgorithmExpr => "{...}",
        _ => expression.GetType().Name,
    };

    internal static string ShowAlias(Algorithm current)
        => current is Algorithm.Alias alias ? $"{(alias.IsReference ? "ref" : "carrier")}->{Show(alias.Target)}" : current.GetType().Name;
}
