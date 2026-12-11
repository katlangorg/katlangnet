using System.Globalization;

namespace KatLang.Tests;

/// <summary>
/// The C# half of the R-1 OPEN-TARGET EVIDENCE comparison (ledger R-1, the <c>open</c>-target rule): the consumed
/// <c>open</c> selections of one run inside retained runtime-alias cells' computations
/// (<see cref="OpenSelectionObservations"/>), read at EIGHT compared sites, each normalized to the text a generated Lean
/// guard (<see cref="LeanDefinitions"/>) computes from the Lean model's own run:
/// <list type="bullet">
/// <item>the SUPPLIED-NAME PROJECTION (<c>openConsumptions</c>): a supplied written name's CALLABLE projection, in
/// consumption order;</item>
/// <item>the LINK RECEIVER'S CALLEE (<c>openReceiverConsumptions</c>): the callee lookup of a supplied
/// <c>X.Algorithm</c> link's receiver call (<c>A = Sel(1).Algorithm</c>: <c>Sel</c>), made by the receiver cell's
/// VALUE execution, in consumption order — which is the receivers' allocation order (<see cref="Normalize"/> checks
/// it), the order Lean reads the cells in;</item>
/// <item>the PLANNED INVOCATION'S RECEIVER (<c>openInvocationReceiverConsumptions</c>): the callee lookup of a planned
/// <c>.Algorithm</c> invocation's written receiver call (<c>Mk(k).Algorithm(5)</c>: <c>Mk</c>), made by the plan's
/// retained receiver cell's VALUE — the ordinary invocation receiver read — in consumption order, which is again the
/// receivers' allocation order; since December 2026 also a receiver that is a written NAME (<c>R.Algorithm(5)</c>: two
/// lookups of <c>R</c>, its identity and its value, under one receiver ordinal) and a DOTTED CALL from a written head
/// (<c>Box.Mk(k).Algorithm(5)</c>: the head's lookup inside the receiver's dot carrier);</item>
/// <item>the DOTTED RECEIVER'S HEAD (<c>openReceiverHeadConsumptions</c>): the head lookup of a supplied link's dotted
/// receiver (<c>A = Box.Mk(0).Algorithm</c>: <c>Box</c>; since December 2026 also through argumentless edges,
/// <c>Lib.Box.Mk(0)</c>: <c>Lib</c>), made by the receiver plan's route classification, the first
/// step of the receiver cell's VALUE, in consumption order, again the receivers' allocation order;</item>
/// <item>since the owner decision of 2026-12-05 (ledger R-1, the held member call), the SAME HEAD AGAIN at a member
/// route's execution (<c>openReceiverHeadRepeats</c>): the receiver cell's VALUE executes its member route right after
/// classifying it, and that execution's callee phase selects the member path again, in both engines, at the same receiver
/// ordinal, so in the receivers' allocation order;</item>
/// <item>since December 2026, a PLAIN SUPPLIED CALL'S CALLEE (<c>openPlainCallConsumptions</c>): the callee lookup of a
/// supplied call's plan that is no supplied link's receiver (<c>G</c> in <c>Pick(G(k), H(k))</c>), made by the plan's VALUE
/// execution, in consumption order — the DEMAND order, which such a cell does not share with its allocation order;</item>
/// <item>since December 2026, a PLAIN SUPPLIED DOTTED PLAN'S ROUTE HEAD (<c>openPlainRouteConsumptions</c>): the head lookup
/// of the route classification of a supplied dotted plan that is no supplied link's receiver (<c>R</c> in
/// <c>Use(R.Algorithm(5))</c>, <c>Box</c> in <c>Hold(Box.Mk(0))</c>), made by the plan's first route-dependent operation, in
/// consumption order — since owner decision C2-1 (2026-12-10) possibly a loop setup's selection, which records no route, so
/// the later classification consumes the head once more, uncompared. A name receiver's later receiver reads stay at the
/// planned-invocation receiver site.</item>
/// <item>since December 2026, EACH <c>Invoke()</c> EXECUTION'S CALLEE (<c>openInvokeCalleeConsumptions</c>): the fresh callee
/// lookup every execution of a plan by <c>R.Invoke()</c> makes in the plan's own context — a call plan's written callee
/// (<c>G</c> in <c>Twice(G(k))</c>), an extension-route plan's fallback (<c>F</c> in <c>V.F(k)</c>) — one entry per
/// execution, in execution order. The plan's route, its memoized VALUE and its callee cell are read once and stay at their
/// own sites.</item>
/// </list>
/// <para><b>Lean's demand order.</b> The final heap records allocation order only, so for the two plain sites the
/// generated Lean definitions OBSERVE the order: a replay of the plain run through the model's own fuel-indexed evaluator
/// with a breakpoint (<c>openBreakAt</c>, which until it stops IS <c>evalFuel</c> at the same fuel) stops at the first
/// recursive call whose call and entry state satisfy a predicate. Each compared cell has a monotone TRACE in the state — its VALUE
/// began (<c>NeedCell.state</c> left <c>suspended</c>, written only by <c>NeedDemand.step</c>), or for a route also its route
/// was recorded (<c>NeedCell.route</c>, written once by <c>NeedPlan.routeOf</c>). In these witnesses no other compared lookup
/// intervenes between the state change and its lookup. One replay per ordered pair asks whether some call boundary sees one
/// trace set and the other unset (<c>openDemandOrder</c>). Exactly one direction must hold. A suspended plain dotted plan
/// with an open-provided head and no route record makes the route comparison inconclusive. The invoke site's executions are
/// replays that stop at an <c>Invoke()</c> of one plan entered at one value of the run's <c>tick()</c> counter, which each
/// compared callee advances once per execution (<c>openInvokeCalleeConsumptions</c>). The replay and its kernel theorems —
/// its calls and states are the ordinary prefix through the first match — are the
/// maintained <c>lean/KatLangArityLaws/BreakpointReplay.lean</c>.</para>
/// <para><b>One entry per consumption</b>:
/// <c>record|name|provider|exposure@reads|step;step;…</c>, each step <c>frame:receiver.member[exposure]@reads</c> —
/// the alias whose cell's computation consumed the selection, the selected member, the providing <c>open</c>, the
/// member's exposure (<c>exported</c>, <c>captured(names)</c>, <c>conditional</c>) and the activations its admission
/// uses, then EVERY admitted target step in replay order: the earlier consulted levels' first, a remembered range
/// expanded in place, each step under the frame of the <c>open</c> whose target reached it.</para>
/// <para><b>Normalization, and what it keeps.</b> An activation is written as its RANK among the activations every
/// compared entry of the same list mentions, in recording order (C# serials, Lean activation indices): the rank keeps
/// which steps share an owner, which owner came first and every read's position, and drops only the engine-local
/// numbering. The C# remembered ranges (<c>OpenTargetAdmission.Repeat</c>) are expanded exactly as the production
/// replay expands them, so repetition is kept. Lookup occurrences and their steps keep their order, and two
/// occurrences with the same evidence stay two entries. The supplied-name multi-lookup witness projects its compared
/// cells in allocation order, the order Lean can recover from the final heap; every receiver cell of the three receiver
/// sites is allocated by the channel that demands it, so the receivers' allocation order IS the order their selections
/// were consumed, and so the order of their member routes' executions; the two plain sites are compared in the demand order,
/// and the invoke site in the execution order, that Lean's breakpoint replays observe. A plain plan's member route consumes
/// its head again at each execution (<see cref="Observation.PlainRouteRepeatNames"/>): recorded in execution order and counted
/// here; each execution's DECISION — its attachment, verdict and publications, in order beside the route's classification and
/// the callee cell's projection — and, since December 2026, the evidence each of those events consumed are compared by
/// <see cref="HeldPlanEventTrace"/> (<c>heldPlanEvents</c>, <c>heldPlanConsumptions</c>). Every other consuming site — a
/// list element's call, an alias step — is counted (<see cref="Observation.OtherNames"/>) and not compared; a held plan's
/// callee projection, counted there too, is compared with its events.</para>
/// <para><b>Independent checks.</b> Every observed consumption's production replay notes a prefix of its evidence, the
/// whole of it on a run that succeeded, each receiver consumes in allocation order (a name may consume twice), each
/// member route's execution consumes its head again only after its route consumed it, each plain plan's route and VALUE
/// consume once (a plan a loop's setup selected first consumes its head once more, with the same evidence, when its route
/// is classified), each <c>Invoke()</c> execution consumes once, and no link receiver ran outside an invocation plan, where
/// its lookup could not be attributed (<see cref="Normalize"/>); the three observed routes agree. The values, payloads and publication guards of
/// the case stay what they are: this comparison adds to them.</para>
/// </summary>
public static class OpenConsumptionTrace
{
    /// <summary>
    /// The compared entries of the eight sites, each list in consumption order — the supplied names' projections
    /// (<see cref="Entries"/>), the link receivers' callees (<see cref="ReceiverEntries"/>), the planned invocations'
    /// receivers (<see cref="InvocationReceiverEntries"/>), the dotted link receivers' heads
    /// (<see cref="ReceiverHeadEntries"/>) and the same heads again at their member routes' executions
    /// (<see cref="ReceiverHeadRepeatEntries"/>), the plain supplied calls' callees (<see cref="PlainCallEntries"/>) and the
    /// plain supplied dotted plans' route heads (<see cref="PlainRouteEntries"/>), the <c>Invoke()</c> executions' callees
    /// (<see cref="InvokeCalleeEntries"/>) — and, uncompared, the selected names of the consumptions at every other site
    /// (<see cref="OtherNames"/>), of the plain plans' member-route executions (<see cref="PlainRouteRepeatNames"/>) and of
    /// the route classifications of plain plans a loop's setup selected first (<see cref="PlainRouteReclassificationNames"/>),
    /// in consumption order.
    /// </summary>
    public sealed record Observation(
        IReadOnlyList<string> Entries,
        IReadOnlyList<string> ReceiverEntries,
        IReadOnlyList<string> OtherNames,
        IReadOnlyList<string> InvocationReceiverEntries,
        IReadOnlyList<string> ReceiverHeadEntries,
        IReadOnlyList<string> PlainCallEntries,
        IReadOnlyList<string> PlainRouteEntries,
        IReadOnlyList<string> InvokeCalleeEntries,
        IReadOnlyList<long> InvokeTicks,
        IReadOnlyList<string> ReceiverHeadRepeatEntries,
        IReadOnlyList<string> PlainRouteRepeatNames,
        IReadOnlyList<string> PlainRouteReclassificationNames)
    {
        /// <summary>The number of consumptions at other sites, which the comparison leaves out.</summary>
        public int OtherSites => OtherNames.Count;

        /// <summary>The number of plain plans' member-route executions, which the comparison leaves out too.</summary>
        public int PlainRouteRepeats => PlainRouteRepeatNames.Count;

        /// <summary>
        /// The number of route classifications of plain plans a loop's setup selected first, which the comparison leaves out
        /// as well (<see cref="WithoutReclassifications"/>).
        /// </summary>
        public int PlainRouteReclassifications => PlainRouteReclassificationNames.Count;
    }

    /// <summary>
    /// Normalizes <paramref name="observer"/>'s record of one run of <paramref name="caseId"/>, after checking it: no bound
    /// was reached, every consumption's noted steps are a prefix of its evidence (all of it when
    /// <paramref name="succeeded"/>), no supplied link's compared receiver ran outside an invocation plan, and at each
    /// receiver site the recorded ordinals increase, with one repeat allowed for a name's VALUE read; at the two plain plan
    /// sites the ordinals increase too, so no plain plan consumed twice — apart from the one classification of a plan a
    /// loop's setup selected first (<see cref="WithoutReclassifications"/>) — and at the invoke site, so no <c>Invoke()</c>
    /// execution consumed twice. Structural lookups can leave gaps. A member route's execution consumes its head again
    /// only after its own route consumed it (the same ordinal, earlier, at the route's site) and with the same evidence:
    /// a supplied link's receiver once, right after its route, so the repeats' ordinals increase too; a plain plan once per
    /// execution. A violation throws, naming the case.
    /// </summary>
    internal static Observation Normalize(string caseId, OpenSelectionObservations observer, bool succeeded)
    {
        Require(caseId, !observer.Overflowed, "the open-selection observation reached its bound");
        Require(caseId, observer.UnplannedLinkReceivers == 0,
            "a supplied link's compared receiver ran outside an invocation plan, so its consumption cannot be attributed");
        var consumptions = observer.Consumptions;
        foreach (var consumption in consumptions)
        {
            Require(caseId, consumption.Complete, "a consumption's evidence was cut short");
            Require(caseId, consumption.Noted.Count <= consumption.Steps.Count
                    && consumption.Noted.SequenceEqual(consumption.Steps.Take(consumption.Noted.Count)),
                $"the replay of {consumption.Name} noted [{Describe(consumption.Noted)}], not a prefix of its evidence [{Describe(consumption.Steps)}]");
            Require(caseId, !succeeded || consumption.Noted.Count == consumption.Steps.Count,
                $"a successful run's replay of {consumption.Name} noted {consumption.Noted.Count} of its {consumption.Steps.Count} steps");
        }

        RequireRepeatsFollowTheirRoutes(caseId, consumptions, OpenSelectionSite.ReceiverHead, OpenSelectionSite.ReceiverHeadRepeat);
        RequireRepeatsFollowTheirRoutes(caseId, consumptions, OpenSelectionSite.PlainRouteHead, OpenSelectionSite.PlainRouteRepeat);
        var (plainRoutes, reclassified) = WithoutReclassifications(caseId, consumptions);
        var attributed = consumptions.Where(c => c.Site == OpenSelectionSite.SuppliedName).ToList();
        var ranks = Ranks(attributed);
        return new(attributed.Select(c => Render(c, ranks)).ToList(),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.LinkReceiverCallee),
            consumptions.Where(c => c.Site == OpenSelectionSite.Other).Select(c => c.Name).ToList(),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.InvocationReceiver),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.ReceiverHead),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.PlainCallCallee),
            ReceiverSite(caseId, plainRoutes, OpenSelectionSite.PlainRouteHead),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.InvokeCallee),
            consumptions.Where(c => c.Site == OpenSelectionSite.InvokeCallee)
                .Select(c => c.InvokeTick ?? throw new InvalidOperationException($"{caseId}: missing invoke tick")).ToList(),
            ReceiverSite(caseId, consumptions, OpenSelectionSite.ReceiverHeadRepeat),
            consumptions.Where(c => c.Site == OpenSelectionSite.PlainRouteRepeat).Select(c => c.Name).ToList(),
            reclassified);
    }

    /// <summary>
    /// The plain route-head site's consumptions without the RECLASSIFICATIONS, and the names of those left out, in
    /// consumption order. A dotted plan a loop's setup selected (owner decision C2-1, 2026-12-10: <c>SelectLoopRoute</c>,
    /// Lean <c>NeedPlan.selectedViewCells</c>) recorded no route, so the first operation that needs its route classifies it
    /// and consumes the head again, under the plan's own ordinal: such a second consumption is admitted once per plan and
    /// only with the selection's evidence — name, provider, steps and member reads — and is left out of the compared
    /// entries, since Lean's plain route-head trace has one entry per plan, ordered by its first consumption
    /// (<c>openRouted</c>: the selection established the plan's callee cell). The held plan events
    /// (<see cref="HeldPlanEventTrace"/>) compare both consumptions, each a <c>route</c> event with its own verdict.
    /// </summary>
    private static (List<ObservedOpenSelection> Kept, List<string> Reclassified) WithoutReclassifications(
        string caseId, IReadOnlyList<ObservedOpenSelection> consumptions)
    {
        var kept = new List<ObservedOpenSelection>();
        var reclassified = new List<string>();
        var again = new HashSet<int>();
        foreach (var consumption in consumptions)
        {
            if (consumption.Site != OpenSelectionSite.PlainRouteHead || consumption.Receiver is not { } ordinal
                || kept.LastOrDefault(c => c.Site == OpenSelectionSite.PlainRouteHead && c.Receiver == ordinal) is not { } first)
            {
                kept.Add(consumption);
                continue;
            }

            Require(caseId, again.Add(ordinal) && first.Name == consumption.Name && first.Provider == consumption.Provider
                    && first.Steps.SequenceEqual(consumption.Steps) && first.MemberSerials.SequenceEqual(consumption.MemberSerials),
                $"the second {OpenSelectionSite.PlainRouteHead} consumption of {consumption.Name}#{ordinal} reclassifies no earlier selection of the same plan with the same evidence");
            reclassified.Add(consumption.Name);
        }

        return (kept, reclassified);
    }

    /// <summary>
    /// Every consumption at the member-route execution site <paramref name="repeat"/> repeats one its route made earlier at
    /// <paramref name="route"/> — the same plan's ordinal, name and evidence (ledger R-1: an execution selects the route's
    /// member path again, in the plan's own context).
    /// </summary>
    private static void RequireRepeatsFollowTheirRoutes(
        string caseId, IReadOnlyList<ObservedOpenSelection> consumptions, OpenSelectionSite route, OpenSelectionSite repeat)
    {
        for (var index = 0; index < consumptions.Count; index++)
        {
            var again = consumptions[index];
            if (again.Site != repeat)
                continue;
            var earlier = consumptions.Take(index).LastOrDefault(c => c.Site == route && c.Receiver == again.Receiver);
            Require(caseId, earlier is not null && again.Receiver is not null && earlier.Name == again.Name
                    && earlier.Provider == again.Provider && earlier.Steps.SequenceEqual(again.Steps)
                    && earlier.MemberSerials.SequenceEqual(again.MemberSerials),
                $"the {repeat} consumption of {again.Name}#{again.Receiver} repeats no earlier {route} consumption of the same plan");
        }
    }

    /// <summary>
    /// The rendered consumptions of the receiver or plain plan site <paramref name="site"/>, in consumption order, after
    /// checking that the ordinals of receivers that consumed an open selection strictly increase — except that a planned
    /// invocation's receiver that is a written NAME consumes its selection twice in a row, its identity resolution and then
    /// its value read (<see cref="OpenSelectionObservations.InvocationReceiverHead"/>), so at that site an ordinal may appear
    /// twice, consecutively, and never more. A plain plan's ordinal is assigned by its first attributed lookup
    /// (<see cref="OpenSelectionObservations.PlainPlanOrdinal"/>), so there the check is that no plain plan consumed twice
    /// once its reclassifications are left out (<see cref="WithoutReclassifications"/>). Each
    /// <c>Invoke()</c> execution takes its own ordinal (<see cref="OpenSelectionObservations.InvokeExecutionOrdinal"/>), so at the
    /// invoke site the check is that no execution consumed twice.
    /// </summary>
    private static List<string> ReceiverSite(string caseId, IReadOnlyList<ObservedOpenSelection> consumptions, OpenSelectionSite site)
    {
        var receivers = consumptions.Where(c => c.Site == site).ToList();
        int? previous = null;
        var repeated = false;
        foreach (var receiver in receivers)
        {
            var again = receiver.Receiver is { } same && same == previous;
            Require(caseId, receiver.Receiver is { } ordinal
                    && (previous is null || ordinal > previous || again && !repeated && site == OpenSelectionSite.InvocationReceiver),
                $"expected strictly increasing {site} receiver ordinals (a name receiver's two lookups excepted), observed [{string.Join(", ", receivers.Select(r => $"{r.Name}#{r.Receiver}"))}]");
            repeated = again;
            previous = receiver.Receiver;
        }

        var ranks = Ranks(receivers);
        return receivers.Select(c => Render(c, ranks)).ToList();
    }

    /// <summary>The activations the consumptions mention, ascending: an activation's rank is its index here.</summary>
    internal static IReadOnlyList<long> Ranks(IEnumerable<ObservedOpenSelection> consumptions)
        => consumptions.SelectMany(c => c.MemberSerials.Concat(c.Steps.SelectMany(step => step.Serials))).Distinct().Order().ToList();

    /// <summary>The entry text of <paramref name="consumption"/> under the activation ranks <paramref name="ranks"/>.</summary>
    internal static string Render(ObservedOpenSelection consumption, IReadOnlyList<long> ranks)
        => $"{consumption.Record}|{consumption.Name}|{consumption.Provider}|{Exposure(consumption.Exposure, consumption.Required)}@" +
            $"{Reads(consumption.MemberSerials, ranks)}|{string.Join(";", consumption.Steps.Select(step => RenderStep(step, ranks)))}";

    /// <summary>The text of one step under the activation ranks <paramref name="ranks"/>.</summary>
    internal static string RenderStep(ObservedOpenTargetStep step, IReadOnlyList<long> ranks)
        => $"{step.Frame}:{step.Receiver}.{step.Member}[{Exposure(step.Exposure, step.Required)}]@{Reads(step.Serials, ranks)}";

    private static string Exposure(PropertyExposure exposure, IReadOnlyList<string> required) => exposure switch
    {
        PropertyExposure.Exported => "exported",
        PropertyExposure.LocalOnlyCapturedAncestorParameters => $"captured({string.Join(",", required)})",
        PropertyExposure.LocalOnlyConditionalAlgorithm => "conditional",
        _ => throw new ArgumentOutOfRangeException(nameof(exposure), exposure, "Unknown property exposure."),
    };

    private static string Reads(IReadOnlyList<long> serials, IReadOnlyList<long> ranks)
        => string.Join(",", serials.Select(serial => RankOf(serial, ranks).ToString(CultureInfo.InvariantCulture)));

    private static int RankOf(long serial, IReadOnlyList<long> ranks)
    {
        for (var rank = 0; rank < ranks.Count; rank++)
        {
            if (ranks[rank] == serial)
                return rank;
        }

        throw new InvalidOperationException($"Activation {serial} has no rank.");
    }

    private static string Describe(IEnumerable<ObservedOpenTargetStep> steps)
        => string.Join("; ", steps.Select(step => $"{step.Frame}:{step.Receiver}.{step.Member}@{string.Join(",", step.Serials)}"));

    private static void Require(string caseId, bool condition, string what)
    {
        if (!condition)
            throw new InvalidOperationException($"Open-consumption observation of '{caseId}': {what}.");
    }

    /// <summary>The <c>#guard</c> comparing Lean's supplied-name trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's link-receiver trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string ReceiverGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openReceiverConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's planned-invocation receiver trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string InvocationReceiverGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openInvocationReceiverConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's dotted-receiver head trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string ReceiverHeadGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openReceiverHeadConsumptions", leanName, entries, equal);

    /// <summary>
    /// The <c>#guard</c> comparing Lean's second head lookups of the dotted receivers in <paramref name="leanName"/>
    /// (<c>openReceiverHeadRepeats</c>: their member routes' executions, whose callee phase selects the member path again;
    /// <see cref="OpenSelectionSite.ReceiverHeadRepeat"/>) with <paramref name="entries"/>.
    /// </summary>
    internal static string ReceiverHeadRepeatGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openReceiverHeadRepeats", leanName, entries, equal);

    /// <summary>
    /// The <c>#guard</c> pinning Lean's early-route plan states of <paramref name="leanName"/> (<c>openPlanRouteStates</c>, LEAN ONLY: each
    /// held dotted plan's recorded route and VALUE state) as <paramref name="states"/>.
    /// </summary>
    internal static string PlanRouteStateGuard(string leanName, IReadOnlyList<string> states, bool equal = true)
        => GuardOf("openPlanRouteStates", leanName, states, equal);

    /// <summary>
    /// The <c>#guard</c> comparing Lean's allocation order of <paramref name="leanName"/>'s plain supplied calls that
    /// consumed an <c>open</c> selection (<c>openPlainCallOrder</c>, Lean only: the order the final heap keeps, which the
    /// compared demand order reverses in its witnesses) with <paramref name="names"/>.
    /// </summary>
    internal static string PlainCallOrderGuard(string leanName, IReadOnlyList<string> names, bool equal = true)
        => GuardOf("openPlainCallOrder", leanName, names, equal);

    /// <summary>
    /// The <c>#guard</c> comparing Lean's allocation order of <paramref name="leanName"/>'s plain supplied dotted plans whose
    /// route consumed an <c>open</c> selection (<c>openPlainRouteOrder</c>, Lean only) with <paramref name="names"/>.
    /// </summary>
    internal static string PlainRouteOrderGuard(string leanName, IReadOnlyList<string> names, bool equal = true)
        => GuardOf("openPlainRouteOrder", leanName, names, equal);

    /// <summary>The <c>#guard</c> comparing Lean's plain-call trace of <paramref name="leanName"/>, in demand order, with <paramref name="entries"/>.</summary>
    internal static string PlainCallGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openPlainCallConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's plain route-head trace of <paramref name="leanName"/>, in demand order, with <paramref name="entries"/>.</summary>
    internal static string PlainRouteGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openPlainRouteConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's invoke trace of <paramref name="leanName"/>, in execution order, with <paramref name="entries"/>.</summary>
    internal static string InvokeCalleeGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openInvokeCalleeConsumptions", leanName, entries, equal);

    private static string GuardOf(string function, string leanName, IReadOnlyList<string> entries, bool equal)
        => $"#guard {function} {leanName} {(equal ? "==" : "!=")} some [{string.Join(", ", entries.Select(LeanAstEncoder.QuoteString))}]";

    /// <summary>
    /// The Lean half (emitted into <c>lean/CoreTests/HostParentDifferential.lean</c>): THE SAME OCCURRENCES, read from the
    /// Lean model's run. A supplied cell records its written expression and the context it was supplied in
    /// (<c>NeedSuspension.expression</c>). A supplied NAME's CALLABLE projection (<c>NeedProjection.step</c> over
    /// <c>EvalBody.projectNeedWritten</c>, memoized in <c>NeedCell.callable</c>) begins with the noted lookup
    /// <c>lookupLexicalPropertyNoted owner name caller</c> in that very context; so does the VALUE of a supplied link's
    /// receiver call of a written name (<c>NeedLink.receiverCell</c>, demanded at once; its plan's
    /// <c>NeedPlan.executeAlong</c>, whose callee phase is <c>resolveCalleeAlg</c> → <c>resolveAlg</c> →
    /// <c>lookupLexicalProperty</c>), the VALUE of a planned invocation's receiver cell over a call of a written name (the
    /// role <c>NeedInvocationRole.receiver</c>, demanded at once; <c>EvalBody.invocationReceiverValue</c>, whose call
    /// receiver has no identity, then the call's callee law), and the VALUE of a supplied link's dotted receiver over a
    /// written name (its route classification resolves that receiver first), each hop pinned by a definitional example.
    /// The lookup is state-free (<c>MemberSettled.lookup_admissions_everywhere</c>: a selection observed once carries the
    /// same admissions from every state), so evaluating <c>lookupLexicalPropertyRaw</c> there from the final state yields
    /// exactly the selection that consumption noted — its target admissions in order, then the member
    /// (<c>RetainedCellReuse.noteOpenAccess_order</c>). The model records no trace (<c>EvalState</c> has no observation
    /// field); nothing here changes a semantic step. The two PLAIN sites (a plain supplied call's callee, a plain supplied
    /// dotted plan's route head) read the same occurrences and order them by REPLAYING the plain run through the model's
    /// own evaluator with a breakpoint (<c>openBreakAt</c>, <c>openDemandOrder</c>), and the invoke site orders each
    /// <c>Invoke()</c> execution the same way: the replay only reads each recursive call and its entry state. The replay and its
    /// kernel theorems — at the same fuel it IS the ordinary run until it stops, and it stops exactly when no ordinary
    /// derivation avoids its stop points — are the maintained <c>lean/KatLangArityLaws/BreakpointReplay.lean</c>, which the
    /// generated artifact imports.
    /// </summary>
    internal const string LeanDefinitions = """
        /-- Pin the consumption site used by the reconstruction below. With this caller, the name projection
            begins with the noted lookup. The continuation handles the projection outcome after its notes. -/
        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            ∃ k : Except Error ResolvedProperty → EvalM (Option Algorithm),
              EvalBody.projectNeedWritten rec (.resolve name) caller =
                (evalAttempt (lookupLexicalPropertyNoted owner name caller) >>= k) := by
          simp only [EvalBody.projectNeedWritten, h]
          exact ⟨_, rfl⟩

        /-- Pin the RECEIVER site used by `openReceiverConsumptions`, one step of the evaluator at a time. (1) Both
            channels of a supplied link establish its receiver cell and demand that cell's VALUE at once, so the
            receivers' computations begin in the order the cells are allocated. -/
        example (classify : NeedPlan.CallShape → EvalM PlanRoute) (demand : Nat → EvalM CountedResult) (a : Nat) :
            ∃ k : Nat → CountedResult → EvalM Nat,
              NeedLink.decodeCallee classify demand a = (NeedLink.receiverCell a >>= fun r => demand r >>= k r) :=
          ⟨_, rfl⟩

        /-- (2) The VALUE of a suspended call whose callee is a written name is its plan's execution, whose route
            the classifier decides without a lookup. -/
        example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (rec : EvalRec) (demand : Nat → EvalM CountedResult)
            (a : Nat) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
            NeedDemand.suspendedValue ev rec.planRoute demand a (.expression (.call (.resolve name) args) caller values) =
              (do match ← withCtx (CtxMsg.call (.resolve name))
                      (NeedPlan.routeOf rec.planRoute.classify a ⟨.resolve name, args, caller, values, .call⟩) with
                  | .intrinsic => reCountValueBoundary <$> ev (.call (.resolve name) args) caller values
                  | r => NeedPlan.executeAlong rec.planRoute a ⟨.resolve name, args, caller, values, .call⟩ r) :=
          rfl

        example (rec : EvalRec) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
            rec.planRoute.classify ⟨.resolve name, args, caller, values, .call⟩ = pure .call :=
          rfl

        /-- (3) The execution's first phase is the callee law in the cell's own context; its name arm is the noted
            lookup. -/
        example (rec : EvalRec) (a : Nat) (shape : NeedPlan.CallShape) :
            ∃ k : Algorithm → EvalM CountedResult,
              NeedPlan.executeAlong rec.planRoute a shape .call =
                (withCtx shape.ctxMsg (rec.resolveCalleeAlg shape.callee shape.caller) >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) :
            EvalBody.resolveCalleeAlg rec (.resolve name) caller = rec.resolveAlg (.resolve name) caller :=
          rfl

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            EvalBody.resolveAlg rec (.resolve name) caller = rec.lookupLexical owner name caller := by
          simp only [EvalBody.resolveAlg, h]

        example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            ∃ k : ResolvedProperty → EvalM ResolvedProperty,
              EvalBody.lookupLexicalProperty rec owner name caller = (lookupLexicalPropertyNoted owner name caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            ∃ k : ResolvedProperty → EvalM Algorithm,
              rec.lookupLexical owner name caller = (rec.lookupLexicalProperty owner name caller >>= k) :=
          ⟨_, rfl⟩

        /-- Pin the PLANNED `.Algorithm` INVOCATION RECEIVER site used by `openInvocationReceiverConsumptions`, one step of
            the evaluator at a time. (1) A planned invocation's callee link (`NeedInvocationRole.link`) keeps the
            invocation receiver evaluator for a written receiver that is a call: it allocates ONE cell over its own edge,
            born `NeedInvocationRole.receiver` (`allocateNeedAs`, the only writer of a cell's role). -/
        example (source : Expr) (callee : Expr) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
            NeedLink.supplyReceiver .link source (.call callee args) caller values =
              allocateNeedAs .receiver (.expression source caller values) :=
          rfl

        /-- (2) Both readers that establish a link's receiver cell demand it at once: the link's own channels
            (`NeedLink.decodeCallee`, pinned above) and the plan's callee read, which reads the link cell and then demands
            the cell of a receiver that is a call. -/
        example (rec : EvalRec) (link : Nat) :
            ∃ k : Nat → NeedCell → Result → EvalM (Option Algorithm),
              EvalBody.plannedLinkCallable rec link =
                (show EvalM (Option Algorithm) from do
                  let cell ← NeedLink.receiverCell link
                  let some linkCell := (← get).needs[link]? | throw (Error.illegalInEval "invalid need address")
                  EvalBody.plannedReceiverValue rec linkCell cell >>= k cell linkCell) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (cell : Nat) (link : NeedCell) (callee : Expr) (args : OutputBundle) (fallback : Expr)
            (caller : EvalCtx) (values : ValEnv)
            (h : link.suspension = .expression (.dotMember (.call callee args) "Algorithm" fallback none) caller values) :
            EvalBody.plannedReceiverValue rec link cell = Prod.fst <$> rec.demandNeedRecursive cell := by
          simp only [EvalBody.plannedReceiverValue, h, linkEdge?]
          rfl

        /-- (3) The receiver cell's VALUE: an argumentless edge is no plan (`NeedPlan.callShape?`), so the cell's own edge
            goes to its evaluator, `EvalBody.evalSuppliedAt` at the cell's address, which reads a cell marked `receiver`
            through the invocation receiver read of the edge's receiver. -/
        example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
            (demand : Nat → EvalM CountedResult) (a : Nat) (receiver fallback : Expr) (caller : EvalCtx) (values : ValEnv) :
            NeedDemand.suspendedValue ev route demand a (.expression (.dotMember receiver "Algorithm" fallback none) caller values) =
              (reCountValueBoundary <$> ev (.dotMember receiver "Algorithm" fallback none) caller values) :=
          rfl

        example (rec : EvalRec) (a : Nat) (receiver fallback : Expr) (ctx : EvalCtx) (env : ValEnv) :
            EvalBody.evalSuppliedAt rec a (.dotMember receiver "Algorithm" fallback none) ctx env =
              (do if ← NeedLink.isInvocationReceiver a then
                    let value ← EvalBody.invocationReceiverValue rec receiver ctx env
                    pure (value, Result.valueCount value)
                  else if ← rec.algorithmIntrinsicRoute receiver ctx then rec.linkValue a
                  else rec.evalCounted (.dotMember receiver "Algorithm" fallback none) ctx env) :=
          rfl

        /-- (4) The invocation receiver read of a call: a call has no receiver identity — the identity attempt fails with
            `notAnAlgorithm` before it reads or writes state, which is `none` — so the call is evaluated, and the first
            step of a call of a written name is its callee law in the cell's own context (pinned above). -/
        example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
            ∃ k : Option Algorithm → EvalM Result,
              EvalBody.invocationReceiverValue rec receiver ctx env = (rec.resolveDotReceiver? receiver ctx >>= k) ∧
                k none = withNestedMissingOutput (rec.eval receiver ctx env) :=
          ⟨_, rfl, rfl⟩

        example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) :
            ∃ k : Except Error Algorithm → EvalM (Option Algorithm),
              EvalBody.resolveDotReceiver? rec (.call f args) ctx = (evalAttempt (rec.resolveAlg (.call f args) ctx) >>= k) ∧
                k (.error (Error.notAnAlgorithm "call expression")) = pure none :=
          ⟨_, rfl, rfl⟩

        example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) :
            EvalBody.resolveAlg rec (.call f args) ctx = .error (Error.notAnAlgorithm "call expression") :=
          rfl

        example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
            ∃ k : CountedResult → EvalM Result, rec.eval receiver ctx env = (rec.evalCounted receiver ctx env >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
            EvalBody.evalCounted rec (.call f args) ctx env = rec.evalCallCountedExpr f args ctx env :=
          rfl

        example (rec : EvalRec) (name : Ident) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
            ∃ k : Algorithm → EvalM CountedResult,
              EvalBody.evalCallCountedExpr rec (.resolve name) args ctx env =
                (withCtx (CtxMsg.call (.resolve name)) (rec.resolveCalleeAlg (.resolve name) ctx) >>= k) :=
          ⟨_, rfl⟩

        /-- Pin the DOTTED RECEIVER HEAD site used by `openReceiverHeadConsumptions`. (1) The VALUE of a supplied link's
            dotted receiver `X.M(args)` — a plan the link's channel allocates and demands at once (pinned above) — first
            decides the plan's route, and a member route (`.call`) then executes along it. -/
        example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
            (demand : Nat → EvalM CountedResult) (a : Nat) (name member : Ident) (fallback : Expr) (args : OutputBundle)
            (caller : EvalCtx) (values : ValEnv) :
            ∃ k : PlanRoute → EvalM CountedResult,
              NeedDemand.suspendedValue ev route demand a
                  (.expression (.dotMember (.resolve name) member fallback (some args)) caller values) =
                (withCtx (CtxMsg.dotCall (.resolve name) member)
                  (NeedPlan.routeOf route.classify a ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
                    .dot (.resolve name) member fallback⟩) >>= k) ∧
              k .call = NeedPlan.executeAlong route a ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
                .dot (.resolve name) member fallback⟩ .call :=
          ⟨_, rfl, rfl⟩

        theorem openGetRunState (s : EvalState) : (get : EvalM EvalState).runState s = (.ok s, s) := rfl

        /-- (2) A fresh cell's route is unrecorded, so it is classified (`InvocationPlan.routeOf_fresh`); a dot form's
            classification resolves its receiver first, and a written name receiver's resolution begins with the noted
            lookup in the cell's own context. -/
        example (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (shape : NeedPlan.CallShape) (s : EvalState)
            (cell : NeedCell) (h : s.needs[a]? = some cell) (hr : cell.route = none) :
            ∃ record : PlanRoute → EvalM PlanRoute,
              (NeedPlan.routeOf classify a shape).runState s = (classify shape >>= record).runState s := by
          refine ⟨fun r => show EvalM PlanRoute from do
            match ((← get).needs[a]?).bind NeedCell.route with
            | some recorded => pure recorded
            | none =>
              NeedPlan.setRoute a r
              pure r, ?_⟩
          simp only [NeedPlan.routeOf, EvalM.bind_runState, openGetRunState, h, hr]
          rfl

        example (rec : EvalRec) (name member : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
            (values : ValEnv) :
            ∃ k : Option Algorithm → EvalM PlanRoute,
              rec.planRoute.classify ⟨.dotMember (.resolve name) member fallback none, args, caller, values,
                  .dot (.resolve name) member fallback⟩ = (rec.resolveDotReceiver? (.resolve name) caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            ∃ k : ResolvedProperty → EvalM (Option Algorithm),
              EvalBody.resolveDotReceiver? rec (.resolve name) caller = (lookupLexicalPropertyNoted owner name caller >>= k) := by
          simp only [EvalBody.resolveDotReceiver?, h]
          exact ⟨_, rfl⟩

        /-- (3) On the member route the execution's callee phase (`NeedPlan.executeAlong`, pinned above) resolves the member
            path again, so it consumes the head's selection a second time, in the same context. C# does the same since the
            owner decision of 2026-12-05 (ledger R-1, the held member call; `Evaluator.ResolvePlannedMember`).
            `openReceiverHeadRepeats` reads these occurrences and is compared with C#. -/
        example (rec : EvalRec) (name member : Ident) (fallback : Expr) (caller : EvalCtx) :
            ∃ k : Option Algorithm → EvalM Algorithm,
              EvalBody.resolveCalleeAlg rec (.dotMember (.resolve name) member fallback none) caller =
                (rec.projectNeedStructuralMember (.dotMember (.resolve name) member fallback none) caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (name member : Ident) (fallback : Expr) (caller : EvalCtx) :
            ∃ k : Option Algorithm → EvalM (Option Algorithm),
              EvalBody.projectNeedStructuralMember rec (.dotMember (.resolve name) member fallback none) caller =
                (rec.projectNeedStructuralMember (.resolve name) caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            ∃ k : ResolvedProperty → EvalM (Option Algorithm),
              EvalBody.projectNeedStructuralMember rec (.resolve name) caller = (lookupLexicalPropertyNoted owner name caller >>= k) := by
          simp only [EvalBody.projectNeedStructuralMember, h]
          exact ⟨_, rfl⟩

        /-- (4) A HEAD REACHED THROUGH ARGUMENTLESS EDGES (`Lib.Box.Mk(0)`, December 2026): a dot form's classification
            resolves its WHOLE receiver path first, whatever its shape, and an argumentless edge resolves its own receiver
            first, so the path's first consuming step is its head's noted lookup (the `.resolve` pin above) in the cell's
            own context. The member route's callee phase projects the same path from its head again, in both engines. -/
        example (rec : EvalRec) (receiver : Expr) (member : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
            (values : ValEnv) :
            ∃ k : Option Algorithm → EvalM PlanRoute,
              rec.planRoute.classify ⟨.dotMember receiver member fallback none, args, caller, values,
                  .dot receiver member fallback⟩ = (rec.resolveDotReceiver? receiver caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (ctx : EvalCtx) :
            ∃ k : Option Algorithm → EvalM (Option Algorithm),
              EvalBody.resolveDotReceiver? rec (.dotMember o n fb none) ctx = (rec.resolveDotReceiver? o ctx >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (receiver : Expr) (member : Ident) (fallback : Expr) (caller : EvalCtx) :
            ∃ k : Option Algorithm → EvalM Algorithm,
              EvalBody.resolveCalleeAlg rec (.dotMember receiver member fallback none) caller =
                (rec.projectNeedStructuralMember (.dotMember receiver member fallback none) caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (ctx : EvalCtx) :
            ∃ k : Option Algorithm → EvalM (Option Algorithm),
              EvalBody.projectNeedStructuralMember rec (.dotMember o n fb none) ctx = (rec.projectNeedStructuralMember o ctx >>= k) :=
          ⟨_, rfl⟩

        /-- (5) A planned invocation's NAME receiver (`R.Algorithm(5)`): the receiver read resolves the name's identity
            first (pin (4) of the invocation receiver site, then the `.resolve` arm above), and an identified receiver is
            then READ — `referenceReceiverValue` ends with `evalDotStringReceiverValue`, whose `.resolve` arm begins with the
            same noted lookup; an unidentified one is evaluated, and a name's evaluation begins with it too. So a receiver
            read that succeeds consumed the name's selection TWICE, in the cell's own context, and so did C#. -/
        example (rec : EvalRec) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
            ∃ k : Option Algorithm → EvalM Result,
              EvalBody.invocationReceiverValue rec receiver ctx env = (rec.resolveDotReceiver? receiver ctx >>= k) ∧
                k none = withNestedMissingOutput (rec.eval receiver ctx env) ∧
                ∀ alg, k (some alg) = rec.referenceReceiverValue receiver alg ctx env :=
          ⟨_, rfl, rfl, fun _ => rfl⟩

        example (rec : EvalRec) (target : Expr) (alg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
            EvalBody.referenceReceiverValue rec target alg ctx env =
              (do
                let valueAlg := (← rec.resolveAliasValueTarget alg ctx).alg
                if !(← hasSuppliedParameterCell target ctx env) then
                  match zeroArgumentDemandError? (some target) valueAlg with
                  | some err => .error err
                  | none => pure ()
                rec.evalDotStringReceiverValue target alg ctx env) :=
          rfl

        example (rec : EvalRec) (n : Ident) (alg : Algorithm) (ctx : EvalCtx) (env : ValEnv) (owner : Algorithm)
            (rest : List Algorithm) (h : ctx.callStack = owner :: rest) :
            ∃ k : ResolvedProperty → EvalM Result,
              EvalBody.evalDotStringReceiverValue rec (.resolve n) alg ctx env =
                withNestedMissingOutput (lookupLexicalPropertyNoted owner n ctx >>= k) := by
          simp only [EvalBody.evalDotStringReceiverValue, h]
          exact ⟨_, rfl⟩

        example (rec : EvalRec) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
            rec.eval e ctx env = (rec.evalCounted e ctx env >>= fun out => pure out.fst) :=
          rfl

        example (rec : EvalRec) (n : Ident) (ctx : EvalCtx) (env : ValEnv) (owner : Algorithm) (rest : List Algorithm)
            (h : ctx.callStack = owner :: rest) :
            ∃ k : AliasTerminal → EvalM CountedResult,
              EvalBody.evalCounted rec (.resolve n) ctx env = (rec.lookupLexicalValueProperty owner n ctx >>= k) := by
          simp only [EvalBody.evalCounted, h]
          exact ⟨_, rfl⟩

        example (rec : EvalRec) (owner : Algorithm) (n : Ident) (ctx : EvalCtx) :
            ∃ k : ResolvedProperty → EvalM AliasTerminal,
              EvalBody.lookupLexicalValueProperty rec owner n ctx = (lookupLexicalPropertyNoted owner n ctx >>= k) :=
          ⟨_, rfl⟩

        /-- (6) A planned invocation's DOTTED-CALL receiver (`Box.Mk(k).Algorithm(5)`): an argument-bearing edge has the
            identity of its memberless dot CARRIER, built without a lookup (a fresh runtime declaration over the edge, wired
            to the caller), so the receiver is read as that carrier's zero-argument output: the body is entered — for this
            parameterless body with no members, `ctx.push carrier` — and its one row, the edge, is evaluated there as a dot
            call, which resolves its receiver path first. The first consuming step is the head's noted lookup one push below
            the cell's context; C# evaluates the same carrier (`Evaluator.ResolveDotCallAlgorithm`). `openCarrierLookup`
            enters a carrier exactly so; only its runtime declaration serial, which the final heap does not keep, comes
            from the final state, and a body with no members, opens or parameters selects and reads nothing by it. -/
        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (ctx : EvalCtx) :
            EvalBody.resolveDotReceiver? rec (.dotMember o n fb (some args)) ctx =
              (do
                match ← evalAttempt (rec.resolveAlg (.dotMember o n fb (some args)) ctx) with
                | .ok a => pure (some a)
                | .error (.notAnAlgorithm _) => pure none
                | .error err => .error err) :=
          rfl

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (ctx : EvalCtx) :
            EvalBody.resolveAlg rec (.dotMember o n fb (some args)) ctx =
              identifyRuntimeAlgorithm (wireToCaller ctx (Algorithm.ofExpr (.dotMember o n fb (some args)))) :=
          rfl

        example (ctx : EvalCtx) (e : Expr) (s : Nat) :
            ∃ p, (wireToCaller ctx (Algorithm.ofExpr e)).withDeclarationId (some (.runtime s)) =
              .mk p [] [] [] [e] (some (.runtime s)) := by
          unfold wireToCaller Algorithm.ofExpr
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (args : OutputBundle) (alg : Algorithm) (ctx : EvalCtx)
            (env : ValEnv) :
            EvalBody.evalDotStringReceiverValue rec (.dotMember o n fb (some args)) alg ctx env =
              withNestedMissingOutput (rec.evalZeroArgumentDemandOutput alg ctx env) :=
          rfl

        example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
            rec.evalZeroArgumentDemandOutput a ctx env =
              (rec.evalZeroArgumentDemandOutputCounted a ctx env >>= fun out => pure out.fst) :=
          rfl

        example (rec : EvalRec) (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef) (out : OutputBundle)
            (id : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) :
            EvalBody.evalZeroArgumentDemandOutputCounted rec (.mk p [] op pr out id) ctx env =
              rec.evalAlgOutputCounted (.mk p [] op pr out id) ctx env :=
          rfl

        example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
            rec.evalAlgOutputCounted a ctx env = rec.evalAlgOutputCountedCore a ctx env :=
          rfl

        example (rec : EvalRec) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
            EvalBody.evalAlgOutputCountedCore rec a ctx env =
              (rec.evalAlgOutputPreparedCore a ctx env >>= fun out => pure out.counted) :=
          rfl

        example (rec : EvalRec) (p : Option ScopeCtx) (e : Expr) (id : Option PropertyIdentity) (ctx : EvalCtx) (env : ValEnv) :
            ∃ k : EvalCtx → EvalM PreparedAlgorithmOutput,
              EvalBody.evalAlgOutputPreparedCore rec (.mk p [] [] [] [e] id) ctx env =
                (pure () >>= fun _ => pure () >>= fun _ => enterAlgorithmBody (.mk p [] [] [] [e] id) ctx env >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (e : Expr) (rowCtx : EvalCtx) (env : ValEnv) :
            ∃ k : CountedResult → EvalM PreparedAlgorithmOutput,
              EvalBody.evalOutputRowsPreparedCore rec [e] rowCtx env =
                (withNestedMissingOutput (rec.evalCounted e rowCtx env) >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
            (env : ValEnv) :
            EvalBody.evalCounted rec (.dotMember o n fb argsOpt) ctx env =
              withCtx (CtxMsg.dotCall o n) (rec.evalDotCallCounted o n fb argsOpt ctx env) :=
          rfl

        example (rec : EvalRec) (o : Expr) (n : Ident) (fb : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx)
            (env : ValEnv) :
            ∃ k : Option Algorithm → EvalM CountedResult,
              EvalBody.evalDotCallCounted rec o n fb argsOpt ctx env = (rec.resolveDotReceiver? o ctx >>= k) :=
          ⟨_, rfl⟩

        /-- R-1, THE OPEN-TARGET RULE'S EVIDENCE (`OpenConsumptionTrace`): a member's exposure as a consumption trace
            writes it. -/
        def openExposureText : PropExposure → String
          | .exported => "exported"
          | .localCapturedAncestorParams required => "captured(" ++ String.intercalate "," required ++ ")"
          | .localConditional => "conditional"

        /-- The display name of the `open` whose frame an admission's refusal carries (`OpenAdmission.underOpen`,
            `CtxMsg.openMsg`). -/
        def openFrameOf (msg : String) : String :=
          let pre := "while resolving open: "
          if msg.startsWith pre then (msg.drop pre.length).toString else msg

        /-- One admitted `open`-target step (`OpenAdmission`): its frame, the step's receiver as written and member,
            the member's exposure, and the activations the access used. -/
        structure OpenStepObservation where
          frame : String
          receiver : String
          member : String
          exposure : String
          reads : List Nat

        /-- One consumed `open` selection: the alias whose retained cell's computation consumed it (the name its reuse
            refusal carries, `aliasReuseRefusal`), the selected member, the providing `open`, the member's exposure and
            the activations its admission used (the evidence of `admitMember?` the selection carries,
            `ResolvedProperty.openAccess`), and the selection's target admissions in order
            (`ResolvedProperty.openAdmissions`). -/
        structure OpenConsumptionObservation where
          record : String
          name : String
          provider : String
          exposure : String
          reads : List Nat
          steps : List OpenStepObservation

        def openStepObservation (admission : OpenAdmission) : OpenStepObservation :=
          match admission.refusal with
          | .withContext msg (.localOnlyProperty receiver member exposure .exposure) =>
              { frame := openFrameOf msg, receiver := receiver, member := member,
                exposure := openExposureText exposure, reads := admission.reads }
          -- No resolution reports another shape (`openAdmissionOf` under `OpenAdmission.underOpen`); no C# step is
          -- written so, and a guard fails on it.
          | _ => { frame := "?", receiver := "?", member := "?", exposure := "?", reads := admission.reads }

        def openRecordName (state : EvalState) (address : Nat) : String :=
          match cellInputsAt? address state.cellInputs.records with
          | some record =>
              match record.refusal with
              | .localOnlyProperty _ name _ _ => name
              | _ => "?"
          | none => "?"

        /-- THE SELECTION ONE OCCURRENCE CONSUMED: the noted lookup of `name` at `caller` (whose call stack starts with
            `owner`) inside the computation of the retained cell `record`, recomputed from `state`. The lookup is
            state-free (`MemberSettled.lookup_admissions_everywhere`), so this is exactly the selection that occurrence
            noted. `some none` for a structural selection or a failed lookup; `none` (a failed guard) for an `open`
            selection of another member or with a refusal no C# step writes. -/
        def openConsumptionOf? (state : EvalState) (record : Nat) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            Option (Option OpenConsumptionObservation) :=
          match (lookupLexicalPropertyRaw owner name caller).runState state with
          | (.ok resolved, _) =>
              match resolved.openAccess with
              | none => some none
              | some ⟨reads, .localOnlyProperty provider member exposure .exposure⟩ =>
                  if member == name && resolved.openAdmissions.length ≤ 4096 then
                    some (some { record := openRecordName state record, name := member, provider := provider,
                                 exposure := openExposureText exposure,
                                 reads := reads,
                                 steps := resolved.openAdmissions.map openStepObservation })
                  else none
              | some _ => none
          | _ => some none

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED NAME'S PROJECTION, inside retained cells'
            computations: every cell of the final state whose suspension is a written name supplied in a context marked
            by a retained cell (`EvalCtx.inputRecord`) and whose CALLABLE projection ran, with the selection that
            projection consumed (`openConsumptionOf?`) when an `open` provided it. A structural selection, a failed lookup
            and a cell never projected give none. -/
        def openConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut entries := #[]
          for cell in state.needs do
            let .expression (.resolve name) caller _ := cell.suspension | continue
            let .projected _ := cell.callable | continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => entries := entries.push entry
          return entries.toList

        /-- The receiver cells of the SUPPLIED `X.Algorithm` links of a heap (`NeedLink.receiverCell`): links written as an
            argument or an alias row — not a planned invocation's callee link (`NeedInvocationRole.link`, whose receiver
            keeps the invocation receiver evaluator) — whose written receiver is no parameter, so each receiver cell was
            allocated for that link alone and holds the written receiver itself. -/
        def suppliedLinkReceivers (needs : Array NeedCell) : List Nat :=
          needs.toList.filterMap fun link =>
            match link.receiver, link.suspension with
            | some r, .expression source _ _ =>
                match linkEdge? source with
                | some (.param _, _) => none
                | some _ => if link.invocation == .link then none else some r
                | none => none
            | _, _ => none

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED LINK RECEIVER'S CALLEE, inside retained cells'
            computations: every receiver cell of a supplied link (`suppliedLinkReceivers`) whose suspension is a call of a
            written name, supplied in a context marked by a retained cell, and whose VALUE computation began — its plan's
            execution, whose first phase is the callee's noted lookup at the cell's own context (the pins above) — with
            the selection that lookup consumed (`openConsumptionOf?`) when an `open` provided it. The cells are read in
            allocation order, which is the order the receivers' computations began: each channel establishes its link's
            receiver and demands it at once. -/
        def openReceiverConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut entries := #[]
          for address in List.range state.needs.size do
            if !receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
            if let .suspended := cell.state then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => entries := entries.push entry
          return entries.toList

        /-- The written HEAD name of a receiver path: the name itself, or the name a chain of ARGUMENTLESS dot edges starts
            from (`Lib.Box`: `Lib`); none for every other receiver. Pins (4): the path's first consuming step is the
            head's noted lookup. C#: `OpenSelectionObservations.HeadNameOf`. -/
        def openHeadName? : Expr → Option Ident
          | .resolve name => some name
          | .dotMember receiver _ _ none => openHeadName? receiver
          | _ => none

        /-- The carrier a DOTTED-CALL receiver is read through, and the context its row is evaluated in (pins (6)): the
            identity attempt's fresh runtime declaration over the edge, wired to the caller, entered as the evaluator enters
            it. Only the runtime serial comes from `state` (the final heap keeps none); with the state after the entry. -/
        def openCarrierLookup (state : EvalState) (receiver : Expr) (caller : EvalCtx) (values : ValEnv) :
            Option (Algorithm × EvalCtx × EvalState) :=
          match (show EvalM (Algorithm × EvalCtx) from do
              let carrier ← identifyRuntimeAlgorithm (wireToCaller caller (Algorithm.ofExpr receiver))
              let entered ← enterAlgorithmBody carrier caller values
              pure (carrier, entered)).runState state with
          | (.ok (carrier, entered), after) => some (carrier, entered, after)
          | _ => none

        /-- THE BREAKPOINT REPLAYS of this artifact are the maintained `KatLang.BreakpointReplay` (`lean/KatLangArityLaws/
            BreakpointReplay.lean`): `openBreakAt stop` runs the model's fuel-indexed evaluator and ends the run with THE incomplete
            outcome at the first recursive call whose entry satisfies `stop call state`; `openRunStops expr stop` answers whether
            the replayed plain run of `expr` stops, for a zero-input root whose ordinary run completes (`openRunRoot?`). Its
            kernel theorems give its ordinary call and state prefix through the first match (`openBreakAt_ordered_prefix`),
            and identify the observed bit with that match in the ordinary run (`openRunStops_firstStop`);
            `runResultM_eq_openNameRun` pins the replayed run to the public entry for a received program that holds no
            activated host level, which the encoder never writes. -/
        example (program : Expr) (rows : RootRowInputs) (root : Algorithm)
            (incoming : program.holdsActivatedHostLevel = false)
            (identified : (identifyPropertyExpr program).run' 0 = .algorithmExpr root)
            (ready : Algorithm.acceptsZeroSuppliedArguments (wireToCaller { callStack := [preludeAlg] } root) = true) :
            runResultM program rows = openNameRun evalUnbounded root :=
          runResultM_eq_openNameRun program rows root incoming identified ready

        /-- The VALUE computation of the receiver cell at `address` begins with this call (pin (3)). -/
        def openSuppliedAt (address : Nat) (call : EvalCall) (_ : EvalState) : Bool :=
          match call with
          | .evalSuppliedAt a _ _ _ => a == address
          | _ => false

        /-- A name receiver's SECOND lookup, its VALUE read: the two continuations of `EvalBody.invocationReceiverValue` — a
            name with no identity enters `evalCounted`, an identified name passes the arity check in `referenceReceiverValue`
            and enters `evalDotStringReceiverValue` — are recursive calls over the written name, each starting with the noted
            lookup in the cell's own context (pins (5)). The breakpoint is the first such call entered while the receiver cell's
            VALUE is in flight (`NeedCell.state` evaluating, written only by `NeedDemand.step`); the identity resolution before
            it makes none. -/
        def openNameValueRead (address : Nat) (name : Ident) (call : EvalCall) (s : EvalState) : Bool :=
          (match s.needs[address]? with
           | some { state := .evaluating, .. } => true
           | _ => false) &&
          (match call with
           | .evalCounted (.resolve n) _ _ => n == name
           | .evalDotStringReceiverValue (.resolve n) _ _ _ => n == name
           | _ => false)

        /-- Whether the name receiver `name` at `address` reached its VALUE read, by breakpoint replays of the plain run, in
            runs that fail afterwards too: stopping at the cell's VALUE must interrupt the run, and the answer is whether
            stopping at its value read does (`openRunStops_spec` states both answers). -/
        def nameReceiverReachedValue (expr : Expr) (address : Nat) (name : Ident) : Option Bool := do
          guard (← openRunStops expr (openSuppliedAt address))
          openRunStops expr (openNameValueRead address name)

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A PLANNED `.Algorithm` INVOCATION'S RECEIVER, inside
            retained cells' computations: every cell marked `NeedInvocationRole.receiver` — the one receiver cell of a
            planned invocation's callee link, over the link's own edge — supplied in a context marked by a retained cell,
            whose VALUE computation began (the invocation receiver read), with the selection each of its consuming lookups
            consumed (`openConsumptionOf?`) when an `open` provided it:
            * a CALL of a written name (`Mk(k)`): its callee lookup, at the cell's own context, once;
            * a written NAME (`R`): its identity lookup at the cell's own context, followed by its value lookup when
              the evaluator reached it (pins (5), `nameReceiverReachedValue`), even if the value failed afterwards;
            * an argument-bearing DOTTED CALL over a written head path (`Box.Mk(k)`, `Lib.Box.Mk(k)`, December 2026): the
              head's lookup inside the receiver's dot carrier (pins (6), `openCarrierLookup`), once.
            The cells are read in allocation order, which is the order the receivers' computations began: each reader
            establishes the cell and demands it at once. -/
        def openInvocationReceiverConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut entries := #[]
          for address in List.range state.needs.size do
            let some cell := state.needs[address]? | failure
            if cell.invocation != .receiver then continue
            let .expression source caller values := cell.suspension | continue
            let some (receiver, _) := linkEdge? source | continue
            if let .suspended := cell.state then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match receiver with
            | .call (.resolve name) _ =>
                match openConsumptionOf? state record owner name caller with
                | none => failure
                | some none => continue
                | some (some entry) => entries := entries.push entry
            | .resolve name =>
                match openConsumptionOf? state record owner name caller with
                | none => failure
                | some none => continue
                | some (some entry) =>
                    entries := entries.push entry
                    if ← nameReceiverReachedValue c.expr address name then entries := entries.push entry
            | .dotMember path _ _ (some _) =>
                let some name := openHeadName? path | continue
                let some (carrier, entered, after) := openCarrierLookup state receiver caller values | failure
                match openConsumptionOf? after record carrier name entered with
                | none => failure
                | some none => continue
                | some (some entry) => entries := entries.push entry
            | _ => continue
          return entries.toList

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED LINK'S DOTTED RECEIVER'S HEAD, inside retained
            cells' computations: every receiver cell of a supplied link (`suppliedLinkReceivers`) whose suspension is an
            argument-bearing dot edge over a written head path `X.M(args)` — a name, or since December 2026 a name followed
            by argumentless edges (`Lib.Box.Mk(0)`, `openHeadName?`) — supplied in a context marked by a retained cell, and
            whose VALUE computation began — its route classification, whose first consuming step is the head's lookup at
            the cell's own context (the pins above, (4) for a path) — with the selection that lookup consumed
            (`openConsumptionOf?`) when an `open` provided it, in allocation order (the order the receivers' computations
            began). With `repeats`, only the cells whose recorded route is the member route `.call`: their execution's
            callee phase consumed the same selection AGAIN (pins (3) and (4) of the head site), right after the route. -/
        def openReceiverHeadConsumptionObservations (c : ProgramCase) (repeats : Bool) :
            Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut entries := #[]
          for address in List.range state.needs.size do
            if !receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.dotMember receiver _ _ (some _)) caller _ := cell.suspension | continue
            let some name := openHeadName? receiver | continue
            if let .suspended := cell.state then continue
            if repeats && cell.route != some .call then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => entries := entries.push entry
          return entries.toList

        def openInsertRead (read : Nat) : List Nat → List Nat
          | [] => [read]
          | other :: rest =>
              if read < other then read :: other :: rest
              else if read == other then other :: rest
              else other :: openInsertRead read rest

        def openReadRank (ranks : List Nat) (read : Nat) : Nat := (ranks.takeWhile (· != read)).length

        def openReadsText (ranks : List Nat) (reads : List Nat) : String :=
          String.intercalate "," (reads.map fun read => toString (openReadRank ranks read))

        /-- THE TRACE A GUARD COMPARES with the C# observation (`OpenConsumptionTrace`): one text per consumption —
            `record|name|provider|exposure@reads|step;…`, each step `frame:receiver.member[exposure]@reads` — every
            activation written as its rank among the activations the entries of the one list mention. -/
        def openTrace (observed : List OpenConsumptionObservation) : List String :=
          let ranks := observed.foldl (fun ranks entry =>
            (entry.reads ++ entry.steps.flatMap (·.reads)).foldl (fun ranks read => openInsertRead read ranks) ranks) []
          observed.map fun entry =>
            entry.record ++ "|" ++ entry.name ++ "|" ++ entry.provider ++ "|" ++ entry.exposure ++ "@"
              ++ openReadsText ranks entry.reads ++ "|"
              ++ String.intercalate ";" (entry.steps.map fun step =>
                step.frame ++ ":" ++ step.receiver ++ "." ++ step.member ++ "[" ++ step.exposure ++ "]@"
                  ++ openReadsText ranks step.reads)

        /-- The supplied-name trace, in cell order: the multi-lookup witness projects its cells in allocation order. -/
        def openConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openConsumptionObservations c)

        /-- The link-receiver trace, in receiver allocation order: the order the receivers' computations began. -/
        def openReceiverConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openReceiverConsumptionObservations c)

        /-- The planned-invocation receiver trace, in receiver allocation order: the order the receivers' reads began. -/
        def openInvocationReceiverConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openInvocationReceiverConsumptionObservations c)

        /-- The dotted-receiver head trace, in receiver allocation order: the route classifications' head lookups. -/
        def openReceiverHeadConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openReceiverHeadConsumptionObservations c false)

        /-- The member routes' second head lookups (their executions' callee phases), in receiver allocation order. -/
        def openReceiverHeadRepeats (c : ProgramCase) : Option (List String) := do
          return openTrace (← openReceiverHeadConsumptionObservations c true)

        def openRouteText : Option PlanRoute → String
          | some .call => "call"
          | some .algorithm => "algorithm"
          | some .extension => "extension"
          | some .intrinsic => "intrinsic"
          | none => "none"

        def openValueText : NeedState → String
          | .suspended => "suspended"
          | .evaluating => "evaluating"
          | .completed (.ok _) => "ok"
          | .completed (.error err) => "err " ++ errCategory err

        /-- LEAN ONLY — THE EARLY ROUTE'S EVIDENCE (HP-25, December 2026): every plan of an argument-bearing dot form over a
            written head path supplied in a context a retained cell marked, in allocation order, with the route its first
            route-dependent operation recorded (`NeedCell.route`; written once, and only by a classification that was
            admitted) and its VALUE state. A recorded member route `call` beside a VALUE refused at the head's step is the
            trace of the held member call's rule (ledger R-1, owner decision 2026-12-05): the classification consumed the head
            and was admitted, and the execution's callee phase (pin (3)) consumed it again and was refused. C# keeps no such
            heap; its own record of those consumptions is `OpenSelectionSite.PlainRouteRepeat`. -/
        def openPlanRouteStates (c : ProgramCase) : Option (List String) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut entries := #[]
          for cell in state.needs do
            let .expression (.dotMember receiver member _ (some _)) caller _ := cell.suspension | continue
            let some name := openHeadName? receiver | continue
            let some _ := caller.inputRecord | continue
            entries := entries.push (name ++ "." ++ member ++ " route=" ++ openRouteText cell.route ++ " value=" ++ openValueText cell.state)
          return entries.toList

        /-- THE PLAIN SITES AND THEIR DEMAND ORDER (December 2026). A PLAIN supplied plan — a supplied call or dotted plan that
            is no supplied link's receiver — is allocated when its consumer's supply is formed and demanded whenever that
            consumer needs it, so the final heap's allocation order is not the order of its consuming lookups (HP-24f:
            `Pick(G(k), H(k))` allocates `G(k)` first, `Pick(a, b) = b + a` demands `H(k)` first). The order is OBSERVED: the plain
            run is replayed through the model's own fuel-indexed evaluator with a breakpoint, and each compared cell carries a
            monotone TRACE in the state that flips at its consuming lookup. (P1) The VALUE trace: demanding a suspended cell
            marks it `evaluating` before its computation starts (`NeedDemand.step` is the only writer of `NeedCell.state`). For
            a call of a written name the computation's route needs no lookup and its execution's first phase is the callee's
            noted lookup (pins (2) and (3) of the receiver site), so no other cell's VALUE starts between the trace and the
            lookup. (P2) The ROUTE trace: a fresh plan's route is recorded right after its classification (pin (2) of the head
            site), and a dotted plan's classification begins with its head's noted lookup (pins (2) and (4) of the head site);
            a classification its plan's VALUE runs is preceded by that VALUE's trace instead. Between a written head's lookup
            and the record the classification demands no cell unless the head's binding is a runtime-target alias
            (`resolveAliasStructure`), which no compared witness selects. -/
        example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (route : NeedPlan.Route)
            (demand : Nat → EvalM CountedResult) (a : Nat) (s : EvalState) (cell : NeedCell)
            (h : s.needs[a]? = some cell) (hs : cell.state = .suspended) :
            ∃ k : Except Error CountedResult → EvalM CountedResult,
              (NeedDemand.step ev route demand a).runState s =
                (evalAttempt (NeedDemand.suspendedValue ev route demand a cell.suspension) >>= k).runState
                  { s with needs := s.needs.modify a (fun c => { c with state := .evaluating }) } := by
          refine ⟨fun outcome => show EvalM CountedResult from do
            modify fun s => { s with needs := s.needs.modify a (fun cell => { cell with state := .completed outcome }) }
            return ← outcome, ?_⟩
          simp only [NeedDemand.step, EvalM.bind_runState, openGetRunState, h, hs, EvalM.modify_runState]

        /-- (P1) Cell `a`'s VALUE began. -/
        def openBegun (a : Nat) (s : EvalState) : Bool :=
          match s.needs[a]? with
          | some { state := .suspended, .. } => false
          | some _ => true
          | none => false

        /-- (P2) Plan `a`'s route was classified: recorded, classified by its VALUE (which began first), or SELECTED by a
            loop setup whose step's supply depends on the selection (owner decision C2-1, `NeedPlan.selectedViewCells`).
            That selection consumes the head like a classification but records no route: it establishes the callee cell of
            a dotted plan that is no link (`NeedPlan.deferredCalleeCell`), which no other operation establishes without
            recording the route, and it prepares the bundle in between, which demands no cell. -/
        def openRouted (a : Nat) (s : EvalState) : Bool :=
          match s.needs[a]? with
          | some cell =>
            cell.route.isSome || openBegun a s
              || (cell.callee.isSome
                && match NeedPlan.ofSuspension? cell.suspension with
                  | some shape => (linkEdge? shape.callee).isNone
                  | none => false)
          | none => false

        /-- THE DEMAND ORDER of the compared `cells` (address and observation, in allocation order) of one run, by their
            traces and breakpoint replays of the plain run (`openRunStops`, `KatLang.BreakpointReplay`): for each pair one
            replay asks whether some call entry sees the first's trace set and the second's not, another the converse, and
            exactly one must hold — two traces that flip between the same two entries are refused (`none`). A replay that does
            not stop IS the ordinary run, and one that stops reaches the first matching ordinary entry
            (`openRunStops_firstStop`). The traces are monotone, and each flips next to its cell's consuming lookup — just before it
            (P1) or just after it (P2) — with no other compared flip between, so the order of the flips is the order of the
            lookups. Equal observations stay separate entries. -/
        def openDemandOrder {α : Type} (expr : Expr) (trace : Nat → EvalState → Bool) (cells : List (Nat × α)) :
            Option (List α) := do
          let n := cells.length
          let mut later := Array.replicate n 0
          for i in List.range n do
            for j in List.range n do
              if i < j then
                let some (a, _) := cells[i]? | failure
                let some (b, _) := cells[j]? | failure
                let aFirst ← openRunStops expr (fun _ s => trace a s && !trace b s)
                let bFirst ← openRunStops expr (fun _ s => trace b s && !trace a s)
                guard (aFirst != bFirst)
                later := if aFirst then later.modify j (· + 1) else later.modify i (· + 1)
          let mut ordered := #[]
          for rank in List.range n do
            let some i := (List.range n).find? (fun i => later[i]? == some rank) | failure
            let some (_, x) := cells[i]? | failure
            ordered := ordered.push x
          return ordered.toList

        /-- The PLAIN SUPPLIED CALLS of one plain run, in allocation order: every cell whose suspension is a call of a written
            name, no supplied link's receiver, supplied in a context a retained cell marked, whose VALUE began — its plan's
            execution, whose first consuming step is the callee's noted lookup — with the selection that lookup consumed
            (`openConsumptionOf?`) when an `open` provided it. -/
        def openPlainCallCells (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut cells := #[]
          for address in List.range state.needs.size do
            if receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
            if !openBegun address state then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => cells := cells.push (address, entry)
          return cells.toList

        /-- The PLAIN SUPPLIED DOTTED PLANS of one plain run, in allocation order: every cell whose suspension is an
            argument-bearing dot edge over a written head path (`openHeadName?`), no supplied link's receiver, supplied in a
            context a retained cell marked, whose route was classified or selected (`openRouted`) — a classification or
            selection whose first consuming step is the head's noted lookup — with the selection that lookup consumed when an
            `open` provided it. An open-provided head on a suspended cell with no recorded route and no selected callee is
            ambiguous: an early classification can consume its head and fail before recording the route. Refuse the
            comparison in this state. A member route's second head lookup belongs to its execution. -/
        def openPlainRouteCells (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut cells := #[]
          for address in List.range state.needs.size do
            if receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.dotMember receiver _ _ (some _)) caller _ := cell.suspension | continue
            let some name := openHeadName? receiver | continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) =>
              guard (openRouted address state)
              cells := cells.push (address, entry)
          return cells.toList

        /-- The plain-call trace, in the DEMAND order the breakpoint replays observe. -/
        def openPlainCallConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openDemandOrder c.expr openBegun (← openPlainCallCells c))

        /-- The plain route-head trace, in the order the classifications ran. -/
        def openPlainRouteConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openDemandOrder c.expr openRouted (← openPlainRouteCells c))

        /-- LEAN ONLY: the plain supplied calls' callee names in ALLOCATION order, the order the final heap keeps. -/
        def openPlainCallOrder (c : ProgramCase) : Option (List String) := do
          return (← openPlainCallCells c).map (·.2.name)

        /-- LEAN ONLY: the plain dotted plans' head names in ALLOCATION order. -/
        def openPlainRouteOrder (c : ProgramCase) : Option (List String) := do
          return (← openPlainRouteCells c).map (·.2.name)

        /-- THE INVOKE SITE (December 2026): the callee lookup that EACH `Invoke()` execution of a plan makes. `R.Invoke()`
            reaches `invokeCallReferenceValue` with R's VALUE, a call reference, and runs `NeedPlan.invoke`; every execution
            runs the plan's callee phase again (`NeedPlan.execute` → `NeedPlan.executeAlong` → `NeedPlan.calleeAlong`), which on
            a route that names its callee — the written callee on the call route, an extension's fallback — is the ordinary
            callee law (`route.target`, production `resolveCalleeAlg`), a fresh noted lookup in the plan's own context (pin (3) of
            the receiver site). Nothing else an execution reads is fresh: the route is classified once and recorded
            (`NeedPlan.routeOf`, pins below), the VALUE is memoized in the cell (`NeedDemand.step`) and never written by an
            invocation, and the callee cell is recorded once (`NeedPlan.calleeCell`) with its CALLABLE memoized. A member route's
            callee phase reads the receiver's HEAD again (in both engines, ledger R-1; not compared for a plain plan) and the
            `.Algorithm` route reads its callee cell, so neither plan is a candidate. C#: `OpenSelectionSite.InvokeCallee`. -/
        example (rec : EvalRec) (a : Nat) :
            EvalBody.invokeCallReferenceValue rec (.callRef a) = NeedPlan.invoke rec.planRoute ⟨a⟩ :=
          rfl

        example (route : NeedPlan.Route) (a : Nat) (shape : NeedPlan.CallShape) :
            ∃ k : PlanRoute → EvalM CountedResult,
              NeedPlan.execute route a shape = (withCtx shape.ctxMsg (NeedPlan.routeOf route.classify a shape) >>= k) ∧
                k .call = NeedPlan.executeAlong route a shape .call ∧
                k .extension = NeedPlan.executeAlong route a shape .extension :=
          ⟨_, rfl, rfl, rfl⟩

        example (route : NeedPlan.Route) (a : Nat) (eff : NeedPlan.CallShape) :
            NeedPlan.calleeAlong route a eff .call = route.target eff.callee eff.caller ∧
              NeedPlan.calleeAlong route a eff .extension = route.target eff.callee eff.caller :=
          ⟨rfl, rfl⟩

        example (receiver : Expr) (name : Ident) (fallback : Expr) (args : OutputBundle) (caller : EvalCtx)
            (values : ValEnv) :
            (NeedPlan.effective ⟨.dotMember receiver name fallback none, args, caller, values, .dot receiver name fallback⟩
              .extension).callee = fallback :=
          rfl

        /-- A recorded route is returned as it is: no execution after the first classifies again. -/
        example (classify : NeedPlan.CallShape → EvalM PlanRoute) (a : Nat) (shape : NeedPlan.CallShape) (s : EvalState)
            (cell : NeedCell) (r : PlanRoute) (h : s.needs[a]? = some cell) (hr : cell.route = some r) :
            (NeedPlan.routeOf classify a shape).runState s = (.ok r, s) := by
          simp only [NeedPlan.routeOf, EvalM.bind_runState, openGetRunState, h, hr]
          rfl

        /-- The callee name and context of a plan whose executions read their callee afresh: a call of a written name, or a
            dotted plan whose recorded route is the extension route and whose fallback is a written name. -/
        def openInvokeCallee? (cell : NeedCell) : Option (Ident × EvalCtx) :=
          match cell.suspension with
          | .expression (.call (.resolve name) _) caller _ => some (name, caller)
          | .expression (.dotMember _ _ (.resolve name) (some _)) caller _ =>
              if cell.route == some .extension then some (name, caller) else none
          | _ => none

        /-- Whether `call` is an `Invoke()` execution of plan `a` (C#: `Evaluator.InvokeCallReferenceValue` over a reference
            to that plan). -/
        def openInvokeOf (a : Nat) : EvalCall → Bool
          | .invokeCallReferenceValue (.callRef b) => b == a
          | _ => false

        /-- THE INVOKE TRACE: the callee lookups of the `Invoke()` executions of one plain run, one entry per execution, in
            the order the executions ran. Candidates are the plans `openInvokeCallee?` names, supplied in a context a retained
            cell marked, whose callee an `open` provided (`openConsumptionOf?` gives the evidence, the same for every execution
            of one plan: one context, one state-free lookup). The executions are OBSERVED by breakpoint replays of the plain
            run (`openRunStops`, `KatLang.BreakpointReplay`) that stop at an `Invoke()` of one plan entered while the run's
            `tick()` counter (`EvalState.tickCounter`, genuine language state, advanced only by `runTick`) has one value. The
            compared callees tick once in each body, after their callee lookup, so the counter numbers the executions in
            order: one replay per candidate and counter value decides which plan's `Invoke()` ran at that value, and two plans
            at one value are refused (`none`). Two executions of ONE plan at one value — the first ticking nothing — would
            merge into one entry; the case's tick guard and C#'s trace then disagree, so such a case fails rather than
            passes. -/
        def openInvokeExecutions (c : ProgramCase) : Option (List (Nat × OpenConsumptionObservation)) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut plans := #[]
          for address in List.range state.needs.size do
            let some cell := state.needs[address]? | continue
            let some (name, caller) := openInvokeCallee? cell | continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => plans := plans.push (address, entry)
          if plans.isEmpty then return []
          let root ← openRunRoot? c.expr
          let mut entries := #[]
          for tick in List.range (state.tickCounter + 1) do
            let mut found : Option OpenConsumptionObservation := none
            for (a, entry) in plans do
              if openReplayStops root (fun call s => openInvokeOf a call && s.tickCounter == tick) then
                guard found.isNone
                found := some entry
            if let some entry := found then entries := entries.push (tick, entry)
          return entries.toList

        def openInvokeCalleeConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace ((← openInvokeExecutions c).map Prod.snd)

        def openInvokeTicks (c : ProgramCase) : Option (List Nat) := do
          return (← openInvokeExecutions c).map Prod.fst
        """;
}
