using System.Runtime.CompilerServices;
using KatLang.Evaluation;

namespace KatLang;

/// <summary>
/// THE SUPPLIED LINK RECEIVERS OF ONE RUN (test-only observation): the receiver cell a supplied <c>X.Algorithm</c> link
/// allocates for a written, argument-bearing dotted receiver whose path starts from a written name (<c>Box.Mk(0)</c> in
/// <c>A = Box.Mk(0).Algorithm</c>, <c>Lib.Box.Mk(0)</c>; <see cref="HeadNameOf"/>), registered when the link allocates it
/// (<see cref="NoteLinkReceiver"/>; Lean <c>NeedLink.receiverCell</c>, read back by <c>suppliedLinkReceivers</c>). The held
/// plan events (the test trace <c>HeldPlanEventTrace</c>, generated host-parent guard <c>heldPlanEvents</c>) leave such a
/// receiver out of the held plans (<see cref="IsLinkReceiver"/>).
/// <para>Internal, test-only C# instrumentation, never language semantics. Created only by a test that asks for it: an
/// ordinary run, or an observed run without it, records nothing and allocates nothing. Recording never influences
/// evaluation, and one instance belongs to one run; it is synchronized so a run's asynchronous continuations may record
/// from any thread. The registry uses weak keys and keeps at most <see cref="MaxReceivers"/> receivers; a receiver beyond
/// that bound sets <see cref="Overflowed"/>.</para>
/// </summary>
internal sealed class LinkReceiverObservations(int maxReceivers = 1024)
{
    private static readonly object Registered = new();
    private readonly Lock gate = new();
    private readonly ConditionalWeakTable<Evaluator.InvocationPlan, object> receivers = new();
    private int count;
    private bool overflowed;

    /// <summary>The most receivers the registry keeps.</summary>
    internal int MaxReceivers { get; } = maxReceivers;

    /// <summary>Whether a receiver was dropped because the registry reached <see cref="MaxReceivers"/>.</summary>
    internal bool Overflowed
    {
        get
        {
            lock (gate)
                return overflowed;
        }
    }

    /// <summary>
    /// Registers the receiver cell a SUPPLIED <c>X.Algorithm</c> link has just allocated for its written, non-parameter
    /// receiver (<c>Evaluator.LinkSuspension</c>) when that receiver is an argument-bearing dot edge whose receiver path
    /// starts from a written name and the cell is an invocation plan. Every other receiver is no held plan candidate.
    /// </summary>
    internal void NoteLinkReceiver(NeedCell receiver)
    {
        if (receiver.Source is not Expr.DotCall { Args: not null } edge || HeadNameOf(edge.Target) is null
            || receiver.Suspension is not Evaluator.InvocationPlan plan)
            return;

        lock (gate)
        {
            if (receivers.TryGetValue(plan, out _))
                return;
            if (count >= MaxReceivers)
            {
                overflowed = true;
                return;
            }
            receivers.Add(plan, Registered);
            count++;
        }
    }

    /// <summary>Whether <paramref name="plan"/> is a registered link receiver (<see cref="NoteLinkReceiver"/>).</summary>
    internal bool IsLinkReceiver(Evaluator.InvocationPlan plan)
    {
        lock (gate)
            return receivers.TryGetValue(plan, out _);
    }

    /// <summary>
    /// The written HEAD name of a receiver path: <paramref name="target"/> itself when it is a written name, or the name a chain of
    /// ARGUMENTLESS dot edges starts from (<c>Lib.Box</c>: <c>Lib</c>); null for every other receiver. The dot route resolves such a
    /// path head first (<c>Evaluator.ResolveDotReceiver</c>, Lean <c>resolveDotReceiver?</c>). Lean: <c>openHeadName?</c>.
    /// </summary>
    internal static string? HeadNameOf(Expr target)
    {
        while (target is Expr.DotCall { Args: null } edge)
            target = edge.Target;
        return target is Expr.Resolve(var name) ? name : null;
    }
}
