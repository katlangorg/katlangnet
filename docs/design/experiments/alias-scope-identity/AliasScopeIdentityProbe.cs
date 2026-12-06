// Alias scope identity experiment (docs/design/experiments/alias-scope-identity/README.md). reproduce.ps1 copies
// this file into a scratch copy of dotnet/src/KatLang, and instrument.py routes three decisions through it: the
// visited-set decision of AliasChaseMachine.AdvanceStep, the store lookup of AliasBindingCell and the read-only lookup
// of ValueViewCell, and it records where the static-end memo and settled route decisions skip a visit or a route
// navigation. Every hook returns the production answer unchanged. It is never built in the repository. The census
// writes the recorded events per run (csharp-events.tsv) for the per-decision comparison with the Lean trace.
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang;

public static partial class Evaluator
{
    internal static class AliasScopeIdentityProbe
    {
        internal static volatile bool Enabled;
        // Establishments that found a raced cell after a recorded miss (AliasBindingCell's second lookup).
        internal static int Races;
        private static readonly object Gate = new();
        private static List<Event> s_events = [];
        private static readonly Dictionary<object, Dictionary<object, (Algorithm.Alias Step, int Order)>> VisitMembers = new(ReferenceEqualityComparer.Instance);

        internal enum EventKind { Visit, Cell, ViewCell, Established, Jump, Reuse }
        internal readonly record struct VisitMember(object Key, Algorithm.Alias Wired);

        // One decision: its run, its kind, the wired alias (or value view), its production key, the decision (the
        // visited set took the key; the cell store already held it), the alias's own property (cells only) and the
        // chase visit key of the alias whose cell a lookup reads (cells only).
        internal sealed record Event(object Run, EventKind Kind, Algorithm Wired, object Key, bool Decision, Property? OwnProperty,
            VisitMember[]? Active = null, object? Chase = null);

        internal static List<Event> Drain()
        {
            lock (Gate)
            {
                var drained = s_events;
                s_events = [];
                VisitMembers.Clear();
                return drained;
            }
        }

        // The live set supplies membership. Keep the wired step of its last successful insertion so
        // a removed entry (including one removed by Unwind) is never compared with the next visit.
        internal static bool Visit<T>(EvaluationBudget run, Algorithm.Alias step, HashSet<T> visited, T key) where T : notnull
        {
            if (!Enabled) return visited.Add(key);
            lock (Gate)
            {
                if (!VisitMembers.TryGetValue(visited, out var members))
                    VisitMembers.Add(visited, members = []);
                // HashSet enumeration can reuse an unwound slot. The live members' insertion events give their path order.
                var active = visited.OrderBy(prior => members[prior].Order).Select(prior => new VisitMember(prior, members[prior].Step)).ToArray();
                var added = visited.Add(key);
                if (added) members[key] = (step, s_events.Count);
                s_events.Add(new Event(run, EventKind.Visit, step, key, added, null, active));
                return added;
            }
        }

        // AliasBindingCell and ValueViewCell: `found` is the store's answer for the production key.
        internal static void Cell(EventKind kind, Algorithm wired, EvalCtx ctx, ZeroArgPropertyCacheKey key, bool found)
        {
            if (Enabled)
                Add(new Event(ctx.Budget, kind, wired, key, found, AliasOwnProperty(wired, ctx.Budget), Chase: ChaseKey(wired)));
        }

        // The AliasChaseVisit of the alias whose cell a lookup reads: the alias itself, or the value view, which keeps
        // the alias's declaration and scope (AliasChaseVisit.Of on the alias).
        private static AliasChaseVisit ChaseKey(Algorithm wired)
            => new(wired.Declaration, StructuralOwnerIdentity.FromScope(wired.Parent), AliasMemoOwner(wired));

        // A decision C#'s memos skip at `at`: a remembered static end used instead of visiting it (Jump: ChaseAlias's
        // early exit, or AdvanceStep's jump before the visit), or its settled route decision reused (Reuse). Its key is
        // the visit key `at` would have.
        internal static void Skip(EventKind kind, EvaluationBudget run, Algorithm.Alias at)
        {
            if (Enabled)
                Add(new Event(run, kind, at, AliasChaseVisit.Of(at), true, null));
        }

        // The prelude every run is wired under: its lists are input lists too.
        internal static Algorithm.User Prelude => PreludeAlg;

        // The alias's own property, read after the run (the event trace of a visit). A run-local lookup.
        internal static Property? OwnProperty(Algorithm wired, EvaluationBudget run) => AliasOwnProperty(wired, run);

        // The binding-cell key of an alias wired into an owner view under a supplied invocation (the C3 control).
        internal static (Property? Binding, ZeroArgPropertyCacheKey Key) CellInView(
            Algorithm.User owner, Algorithm.Alias alias, ParameterActivation invocation, EvalCtx ctx)
        {
            var wired = alias with { Parent = AsScopeCtx(owner) with { Activation = invocation } };
            return (AliasOwnProperty(wired, ctx.Budget), AliasBindingCellKey(wired, ctx));
        }

        private static void Add(Event recorded)
        {
            lock (Gate)
                s_events.Add(recorded);
        }
    }
}
