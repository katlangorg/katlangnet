// Alias chase key experiment (docs/design/experiments/alias-chase-key/README.md). reproduce.ps1 copies this file
// into a scratch copy of dotnet/src/KatLang, and instrument.py routes the chase's two key decisions through it:
// the visited-set decision of AliasChaseMachine.AdvanceStep and the parked-chase comparison of TryResume. It is
// never built in the repository.
using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang;

public static partial class Evaluator
{
    internal static class AliasChaseKeyProbe
    {
        // The mutant arm. With ALIAS_CHASE_KEY_MODE=chain the chase's visited key also carries the activation of
        // every level of the declaring chain: Lean's component beside C#'s nearest activation. The pure memos keep
        // their nearest-activation owner in both arms.
        internal static readonly bool FullChain =
            string.Equals(Environment.GetEnvironmentVariable("ALIAS_CHASE_KEY_MODE"), "chain", StringComparison.Ordinal);

        internal static volatile bool Enabled;
        private static readonly object Gate = new();
        private static List<Visit> s_visits = [];
        private static List<Resume> s_resumes = [];

        // One visit: its run, its production key (declaration, structural scope, nearest activation), the activation
        // of every level of the declaring chain (innermost first), the step, and whether the visited set took it.
        internal sealed record Visit(object Run, object Key, ParameterActivation?[] Chain, Algorithm.Alias Step, bool Added);

        // One parked-chase comparison: the decision the arm took, the production key's answer and the chains' answer.
        internal sealed record Resume(bool Same, bool SameProductionKey, bool SameChain);

        // The whole activation chain as a key component, compared by reference level by level.
        internal sealed class ChainKey(ParameterActivation?[] chain) : IEquatable<ChainKey>
        {
            private readonly ParameterActivation?[] _chain = chain;

            public bool Equals(ChainKey? other) => other is not null && SameChain(_chain, other._chain);

            public override bool Equals(object? obj) => Equals(obj as ChainKey);

            public override int GetHashCode()
            {
                var hash = new HashCode();
                foreach (var activation in _chain)
                    hash.Add(activation is null ? 0 : RuntimeHelpers.GetHashCode(activation));
                return hash.ToHashCode();
            }
        }

        internal static (List<Visit> Visits, List<Resume> Resumes) Drain()
        {
            lock (Gate)
            {
                var drained = (s_visits, s_resumes);
                s_visits = [];
                s_resumes = [];
                return drained;
            }
        }

        // AdvanceStep: `added` is the visited set's answer for the arm's key; a false answer is a reported cycle.
        internal static bool Observe(EvaluationBudget run, Algorithm.Alias step, bool added)
        {
            if (Enabled)
            {
                var visit = new Visit(run, ProductionKey(step), ChainOf(step.Parent), step, added);
                lock (Gate)
                    s_visits.Add(visit);
            }
            return added;
        }

        // TryResume: the arm's comparison of the retried root alias with the parked one.
        internal static bool SameResumeKey(Algorithm.Alias alias, Algorithm.Alias root)
        {
            var same = AliasChaseVisit.Of(alias) == AliasChaseVisit.Of(root);
            if (Enabled)
            {
                var resume = new Resume(same, ProductionKey(alias).Equals(ProductionKey(root)),
                    SameChain(ChainOf(alias.Parent), ChainOf(root.Parent)));
                lock (Gate)
                    s_resumes.Add(resume);
            }
            return same;
        }

        // The production key, in either arm.
        internal static object ProductionKey(Algorithm.Alias step)
            => new AliasChaseVisit(step.Declaration, StructuralOwnerIdentity.FromScope(step.Parent), AliasMemoOwner(step));

        internal static ParameterActivation? Nearest(Algorithm.Alias step) => AliasMemoOwner(step);

        internal static (Property? Binding, ZeroArgPropertyCacheKey Key) CellInView(
            Algorithm.User owner, Algorithm.Alias alias, ParameterActivation invocation, EvalCtx ctx)
        {
            var wired = alias with { Parent = AsScopeCtx(owner) with { Activation = invocation } };
            return (AliasOwnProperty(wired, ctx.Budget), AliasBindingCellKey(wired, ctx));
        }

        internal static ParameterActivation?[] ChainOf(ScopeCtx? scope)
        {
            var chain = new List<ParameterActivation?>();
            for (var level = scope; level is not null; level = level.Parent)
                chain.Add(level.Activation);
            return [.. chain];
        }

        internal static bool SameChain(ParameterActivation?[] left, ParameterActivation?[] right)
        {
            if (left.Length != right.Length)
                return false;
            for (var index = 0; index < left.Length; index++)
            {
                if (!ReferenceEquals(left[index], right[index]))
                    return false;
            }
            return true;
        }

        internal enum ControlKind { Built, NoActivation, NoOuterLevel, HostLevelOnTheWay }

        internal readonly record struct Control(ControlKind Kind, bool ProductionKeyEqual, bool NearestSame, bool ChainDiffers,
            Algorithm.Alias? Step = null, bool ArmReportsCycle = false);

        // THE CONTROL. The same step with one OUTER activation changed: the activation of the next activated level
        // above the nearest one, or, when there is none, a fresh activation on the level right above the nearest.
        // Every level from the declaring scope up to the changed one is a record copy (an activated copy keeps its
        // activation), so the declaration, every level's lists and the nearest activation stay the same objects.
        // An ownerless host level on the way would change identity when copied, so such a step builds no control.
        // Call it after the run: key facts computed for the copies are published on the copies and on the
        // activations they carry.
        internal static Control ChangeOuterActivation(Algorithm.Alias step, long serial)
        {
            var levels = new List<ScopeCtx>();
            for (var level = step.Parent; level is not null; level = level.Parent)
                levels.Add(level);
            var nearest = levels.FindIndex(static level => level.Activation is not null);
            if (nearest < 0)
                return new(ControlKind.NoActivation, false, false, false);
            var outer = nearest + 1 < levels.Count ? levels.FindIndex(nearest + 1, static level => level.Activation is not null) : -1;
            if (outer < 0)
                outer = nearest + 1;
            if (outer >= levels.Count)
                return new(ControlKind.NoOuterLevel, false, false, false);
            for (var index = 0; index <= outer; index++)
            {
                if (levels[index].Owner is null)
                    return new(ControlKind.HostLevelOnTheWay, false, false, false);
            }

            var rebuilt = levels[outer] with { Activation = ParameterActivation.ProbeActivation(serial) };
            for (var index = outer - 1; index >= 0; index--)
                rebuilt = levels[index] with { Parent = rebuilt };
            var control = step with { Parent = rebuilt };
            var visited = new HashSet<AliasChaseVisit> { AliasChaseVisit.Of(step) };
            return new(ControlKind.Built,
                ProductionKey(control).Equals(ProductionKey(step)),
                ReferenceEquals(Nearest(control), Nearest(step)),
                !SameChain(ChainOf(control.Parent), ChainOf(step.Parent)),
                control, !visited.Add(AliasChaseVisit.Of(control)));
        }
    }
}
