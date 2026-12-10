using KatLang.Evaluation;

namespace KatLang;

/// <summary>
/// Budget chokepoint scopes: the ONE definition of each balanced dynamic-depth
/// protocol an evaluation strategy may enter around a re-entered algorithm body, and of
/// the running loop the loop-nesting limit counts (<see cref="ActiveLoop"/>).
/// Part of the <see cref="Evaluator"/> partial class.
///
/// <para>The loop planner replaces two generic invocation chokepoints: a zero-argument
/// PROPERTY ACCESS (<see cref="GetOrEvaluateZeroArgPropertyResult"/>: one invocation,
/// entered before the cache is consulted) and a USER CALL (<see cref="EvalUserCallCounted"/>:
/// one invocation). The loop optimizer replaces those constructs with planned nodes
/// (<c>LoopExprPlan.TempSlot</c>, <c>TempCall</c>) that never reach the generic sites, so
/// their charges used to be re-implemented — or, as the B3 review found, omitted — beside
/// them. Every such site, generic or planned, synchronous or async twin, now enters its
/// level through one of the two <c>TryEnter…</c> helpers below and releases it by disposing
/// the returned <see cref="BudgetLevel"/> from a <c>using</c>: the charge, the non-mutating
/// rejection, the limit-error span stamping, and the exactly-once release are defined once
/// and cannot drift apart. (The depth-only argument level is entered by the <c>.string</c>
/// receiver reads, the value-demand funnels that re-enter an algorithm body outside a dynamic
/// invocation; a builtin argument is a Model-C supply cell, such as a planned or generic
/// <c>if</c> argument, and adds none.) Every
/// budget is charged identically on every strategy — no strategy is ever selected to protect
/// a budget's verdict (Q-09b; <c>Evaluator.CreateRootCtx</c>, <c>BudgetCrossTalkMatrixTests</c>).</para>
///
/// <para>The helpers are deliberately NOT delegate-taking wrappers. A wrapper adds
/// frames to every user-call level, which raises the host-stack cost of every level of the
/// recursive spine and so moves the host-stack backstop
/// (<see cref="EvalError.EvaluationStackExhausted"/>) to a shallower recursion depth — two
/// extra Debug frames per level were once enough to turn a runaway recursion's deterministic
/// depth verdict (<see cref="EvaluationLimits.MaxSupportedDepth"/>) into a stack verdict on
/// an ordinary test thread. Where the backstop fires is host policy, not a language promise
/// (Q-09a), but keeping it clear of ordinary programs is still worth a frame. Entering
/// through a call that returns before the body runs, and releasing through a struct's
/// <c>Dispose</c>, leaves the calling frame the only frame on the spine — exactly the inline
/// <c>try</c>/<c>finally</c> it replaces.</para>
/// </summary>
public static partial class Evaluator
{
    /// <summary>
    /// One admitted budget level, released exactly once by <see cref="Dispose"/> — always
    /// from a <c>using</c>, so the release runs on success, structured failure, and
    /// exceptional unwind alike (in an async twin the <c>using</c> spans the await, so a
    /// suspended seam unwinds through it too). A level that was NOT admitted is the
    /// default value and releases nothing: a rejected enter mutated nothing, so there is
    /// nothing to undo.
    /// </summary>
    internal readonly struct BudgetLevel : IDisposable
    {
        private readonly EvaluationBudget? _budget;

        private BudgetLevel(EvaluationBudget budget) => _budget = budget;

        internal static BudgetLevel Admitted(EvaluationBudget budget) => new(budget);

        public void Dispose() => _budget?.ExitInvocation();
    }

    /// <summary>
    /// Enters ONE depth-only argument-evaluation level
    /// (<see cref="EvaluationBudget.TryEnterArgumentEvaluation"/>): the protocol of every
    /// value-demand funnel that re-enters an algorithm body outside a dynamic invocation
    /// (the <c>.string</c> receiver reads).
    /// Returns the structured limit error — UNSPANNED, with nothing mutated and
    /// <paramref name="level"/> empty — when the level is refused; otherwise <c>null</c>
    /// and the admitted level, which the caller MUST dispose from a <c>using</c>.
    /// </summary>
    internal static EvalError? TryEnterArgumentEvaluationLevel(EvalCtx ctx, out BudgetLevel level)
    {
        if (ctx.Budget.TryEnterArgumentEvaluation() is { } limitError)
        {
            level = default;
            return limitError;
        }

        level = BudgetLevel.Admitted(ctx.Budget);
        return null;
    }

    /// <summary>
    /// Enters ONE charged dynamic invocation (<see cref="EvaluationBudget.TryEnterInvocation"/>:
    /// one step, one depth level): the protocol of a user call and of a zero-argument
    /// property access (entered BEFORE the property cache is consulted, so a cache hit and
    /// a miss charge the same access). A refused enter is stamped with
    /// <paramref name="limitSpan"/> when it carries no span of its own
    /// (<see cref="AtSpanIfMissing"/>), mutates nothing, and leaves
    /// <paramref name="level"/> empty; an admitted invocation is returned as the level the
    /// caller MUST dispose from a <c>using</c>.
    /// </summary>
    internal static EvalError? TryEnterDynamicInvocation(EvalCtx ctx, SourceSpan? limitSpan, out BudgetLevel level)
    {
        if (ctx.Budget.TryEnterInvocation() is { } limitError)
        {
            level = default;
            return AtSpanIfMissing(limitError, limitSpan);
        }

        level = BudgetLevel.Admitted(ctx.Budget);
        return null;
    }

    /// <summary>
    /// One admitted RUNNING LOOP (<see cref="EvaluationBudget.TryEnterLoop"/>, Q-39), ended exactly
    /// once by <see cref="Dispose"/> — always from a <c>using</c>, so the loop stops counting on
    /// success, structured failure and exceptional unwind alike, and stays counted across every
    /// await the <c>using</c> spans (a stack hop, a genuine suspension, a step waiting for a lazy
    /// accumulator). A loop that was NOT admitted is the default value and ends nothing. A struct
    /// over the run's budget, like <see cref="BudgetLevel"/>: admitting and ending a loop allocate
    /// nothing.
    /// </summary>
    internal readonly struct ActiveLoop : IDisposable
    {
        private readonly EvaluationBudget? _budget;

        private ActiveLoop(EvaluationBudget budget) => _budget = budget;

        internal static ActiveLoop Admitted(EvaluationBudget budget) => new(budget);

        public void Dispose() => _budget?.ExitLoop();
    }

    /// <summary>
    /// Admits ONE loop that will run a round as a loop running at once
    /// (<see cref="EvaluationBudget.TryEnterLoop"/>): the loop-nesting limit's one site,
    /// <see cref="EvalNeedLoop"/>, for the generic and planned strategies on both routes. The
    /// returned loop is the operand of a <c>using</c> DECLARATION that spans everything the loop
    /// runs, so the scope is never copied. When the limit is reached, <paramref name="refusal"/>
    /// is the structured refusal — UNSPANNED like the loop's other limit refusals (the enclosing
    /// call boundary attaches the loop call's span) — nothing was mutated, and the returned loop
    /// is empty: the caller returns the refusal and its <c>using</c> ends nothing.
    /// </summary>
    internal static ActiveLoop EnterActiveLoop(EvalCtx ctx, out EvalError? refusal)
    {
        refusal = ctx.Budget.TryEnterLoop();
        return refusal is null ? ActiveLoop.Admitted(ctx.Budget) : default;
    }

    /// <summary>
    /// The span a REJECTED user-call enter is stamped with: the first written argument's
    /// span, or <c>null</c> for an argumentless call (the enclosing call-expression
    /// boundary then attaches the call's own span). Shared by
    /// <see cref="EvalUserCallCounted"/>, its async twin, and the planned temp call so the
    /// stamping rule exists once.
    /// </summary>
    internal static SourceSpan? UserCallLimitSpan(OutputBundle args)
        => FirstSpan(args);
}
