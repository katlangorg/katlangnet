using System.Globalization;
using KatLang.Evaluation;
using KatLang.ParserFuzz;

namespace KatLang.Tests;

/// <summary>
/// The C# observation of one host-parent case, on the neutral channel shared with the generated
/// Lean artifact plus the zero-argument property cache's PUBLISHED entries per binding name. The
/// entries are kept beside a failure too (KL-06): a failed run still shows every entry a successful
/// owner published before it, and the generated guards compare them on failing cases as well.
/// A successful run also carries the <c>kl-struct-v1</c> identity of its typed value
/// (<see cref="MetamorphicStructuralIdentity.Encode"/>, KL-07), which the generated guards compare
/// with the Lean exporter's text: unlike <see cref="Neutral"/>, it never writes two values alike.
/// A case of an R-1 family (<see cref="HostParentDifferentialCorpus.ObservesOpenConsumptions"/>) also carries
/// the consumed <c>open</c> selections of its retained cells' computations at a supplied name's projection, at a
/// supplied link receiver's callee, at a planned <c>.Algorithm</c> invocation's receiver, at a supplied link's dotted
/// receiver's head and again at its member route's execution, at a plain supplied call's callee, at a plain supplied
/// dotted plan's route head and at each <c>Invoke()</c> execution's callee (<see cref="OpenConsumptionTrace"/>), which the
/// generated <c>openConsumptions</c>, <c>openReceiverConsumptions</c>, <c>openInvocationReceiverConsumptions</c>,
/// <c>openReceiverHeadConsumptions</c>, <c>openReceiverHeadRepeats</c>, <c>openPlainCallConsumptions</c>,
/// <c>openPlainRouteConsumptions</c> and <c>openInvokeCalleeConsumptions</c> guards compare with Lean's.
/// Every observation also carries the run's <c>tick()</c> count on each route that hands back its budget
/// (<see cref="Ticks"/>): the harness has already required the three counts to be equal, and the generator requires
/// them to be a case's reviewed tick count before it emits that case's <c>tickCounter</c> guard. A case whose routes
/// count a tick must have a reviewed count (<c>HostParentDifferentialTests.ReviewedTicks</c>).
/// </summary>
public sealed record HostParentObservation(
    string Neutral,
    SharedErrorPayload? ErrorPayload,
    CachePublications Publications,
    string? StructuralIdentity,
    OpenConsumptionTrace.Observation? OpenConsumptions = null)
{
    public bool IsSuccess => Neutral.StartsWith("ok ", StringComparison.Ordinal);
    public IReadOnlyDictionary<string, int> PublishedByName => Publications.ByName;
    public int PublishedTotal => Publications.Total;
    public int Published(string name) => Publications.Published(name);

    /// <summary>
    /// The number of <c>tick()</c> executions (<see cref="EvaluationBudget.TickCount"/>) on the three routes whose
    /// budget the harness reads: the observed counted runs with the generic strategies and with the optimizers
    /// enabled, and the suspending async twin (<see cref="ZeroArgPublicationObserver.Routes"/>). The plain and counted
    /// routes hand back no budget. The three counts are equal on every observation the harness reports
    /// (<see cref="HostParentDifferentialHarness.RequireTickAgreement"/>). Lean's counterpart is the final
    /// <c>EvalState.tickCounter</c> of the counted run.
    /// </summary>
    public required HostParentTickCounts Ticks { get; init; }
}

/// <summary>
/// The <c>tick()</c> count of one host-parent run on each route that hands back its budget: synchronous with the
/// generic strategies, synchronous with the optimizers enabled, and the suspending async twin.
/// </summary>
public sealed record HostParentTickCounts(long Generic, long Optimized, long Asynchronous)
{
    /// <summary>Whether the three routes ended with one count, whatever it is.</summary>
    public bool Agree => Generic == Optimized && Generic == Asynchronous;

    /// <summary>Whether every route counted exactly <paramref name="ticks"/>.</summary>
    public bool AllAre(long ticks) => Generic == ticks && Optimized == ticks && Asynchronous == ticks;

    /// <summary>Whether any route executed <c>tick()</c> at least once.</summary>
    public bool AnyRouteTicked => Generic != 0 || Optimized != 0 || Asynchronous != 0;

    public override string ToString()
        => $"generic {Generic.ToString(CultureInfo.InvariantCulture)}, optimized {Optimized.ToString(CultureInfo.InvariantCulture)}, " +
            $"suspending async {Asynchronous.ToString(CultureInfo.InvariantCulture)}";
}

/// <summary>
/// Runs a host-parent case's ONE program graph through every C# evaluator route — the plain
/// evaluator, the counted evaluator, the observed counted run with the generic strategies and with
/// the optimizers enabled, and the genuinely suspending async twin — and requires them to agree
/// exactly on value, emitted count and error category/payload. Sync routes also compare published
/// entries per name; the async route compares the published total and rejects synchronous access
/// (<see cref="ZeroArgPublicationObserver"/>, the cache-recording routes shared with the other corpora).
/// The three routes that hand back their budget — generic, optimized and suspending async — must also end with ONE
/// <c>tick()</c> count on every case, on success and on failure alike and whether or not the case has a reviewed count
/// (<see cref="RequireTickAgreement"/>).
/// A case of an R-1 family also observes, on those three routes, the <c>open</c> selections its retained cells'
/// computations consume (<see cref="OpenConsumptionTrace.Normalize"/>, which checks each route's record against its own
/// production replay), and the three must observe the same.
/// The harness reports one observation only after these checks. A disagreement throws, naming the case: the corpus can never
/// pin one route's behaviour as "the C# observation". The three routes' agreed <c>tick()</c> counts are reported side
/// by side (<see cref="HostParentObservation.Ticks"/>); the generator requires them to be the reviewed count of a case
/// that has one (<see cref="HostParentCase.ExpectedTickCount"/>).
/// </summary>
public static class HostParentDifferentialHarness
{
    public static HostParentObservation Observe(HostParentCase hostCase)
    {
        var id = hostCase.Id;
        var program = hostCase.Program;

        var plain = Evaluator.Run(program);
        var counted = Evaluator.RunCounted(program);

        // The cache-recording routes, shared with the other generated corpora (KL-06 pilots): they
        // must agree on the published entries before this harness compares them with plain/counted.
        // An R-1 family's case also observes its consumed open selections on each of them.
        var observesOpenConsumptions = HostParentDifferentialCorpus.ObservesOpenConsumptions(hostCase);
        var observed = ZeroArgPublicationObserver.Observe("Host-parent differential", id, program,
            observations: observesOpenConsumptions
                ? () => new EvaluationObservations { OpenSelections = new OpenSelectionObservations() }
                : null);
        var (generic, optimized, asynchronous, publications) = observed;

        var routes = new (string Name, EvalResult<Evaluator.CountedResult> Result)[]
        {
            ("counted", counted), ("generic", generic), ("optimized", optimized), ("async", asynchronous),
        };
        foreach (var (name, result) in routes)
        {
            Require(id, result.IsError == plain.IsError, $"plain and {name} routes disagree on success");
            if (plain.IsError)
                DifferentialErrors.RequireAgreement(id, plain.Error, result.Error);
            else
            {
                Require(id, Result.ValueComparer.Equals(plain.Value, result.Value.Value),
                    $"plain value {SemanticExplorerHarness.Neutral(plain.Value)} vs {name} {SemanticExplorerHarness.Neutral(result.Value.Value)}");
                Require(id, result.Value.EmittedCount == counted.Value.EmittedCount, $"{name} emitted count differs");
            }
        }

        // The final tick() count is compared like the value: on every case, with or without a reviewed count.
        var ticks = new HostParentTickCounts(
            observed.Budgets.Generic.TickCount, observed.Budgets.Optimized.TickCount, observed.AsynchronousBudget.TickCount);
        RequireTickAgreement(id, ticks);

        var openConsumptions = observesOpenConsumptions ? ObserveOpenConsumptions(id, observed, !plain.IsError) : null;
        if (plain.IsError)
        {
            var failure = DifferentialErrors.Observe(plain.Error);
            return new($"err {failure.Category}", failure.Payload, publications, StructuralIdentity: null, openConsumptions) { Ticks = ticks };
        }

        // KL-07: the identity of the TYPED value, encoded directly. Rebuilding it from the neutral
        // text would lose exactly the distinction it exists for (strings between unescaped quotes).
        return new($"ok raw={SemanticExplorerHarness.Neutral(counted.Value.Value)} n={counted.Value.EmittedCount}",
            null, publications, MetamorphicStructuralIdentity.Encode(counted.Value.Value), openConsumptions) { Ticks = ticks };
    }

    /// <summary>
    /// THE ROUTES END WITH ONE <c>tick()</c> COUNT: the generic and the optimized observed counted runs and the suspending
    /// async twin of one case must count the same number of <c>tick()</c> executions, as they must agree on value, emitted
    /// count and error payload. The requirement is independent of <see cref="HostParentCase.ExpectedTickCount"/>: it holds
    /// for a case with no reviewed count, a case that executes no <c>tick()</c> and a failed run alike. A disagreement
    /// throws, naming the case and every route's count.
    /// </summary>
    internal static void RequireTickAgreement(string caseId, HostParentTickCounts ticks)
        => Require(caseId, ticks.Agree, $"the routes ended with different tick() counts: {ticks}");

    /// <summary>
    /// The consumed <c>open</c> selections the three observed routes recorded (<see cref="OpenConsumptionTrace.Normalize"/>,
    /// which checks each route's record), required to be the same normalized observation on every route.
    /// </summary>
    private static OpenConsumptionTrace.Observation ObserveOpenConsumptions(
        string id, ZeroArgPublicationObserver.Routes routes, bool succeeded)
    {
        var (genericObservations, optimizedObservations, asyncObservations) = routes.Observations;
        var generic = OpenConsumptionTrace.Normalize(id, genericObservations!.OpenSelections!, succeeded);
        foreach (var (name, observations) in new[] { ("optimized", optimizedObservations), ("async", asyncObservations) })
        {
            var other = OpenConsumptionTrace.Normalize(id, observations!.OpenSelections!, succeeded);
            Require(id, generic.Entries.SequenceEqual(other.Entries, StringComparer.Ordinal)
                    && generic.ReceiverEntries.SequenceEqual(other.ReceiverEntries, StringComparer.Ordinal)
                    && generic.InvocationReceiverEntries.SequenceEqual(other.InvocationReceiverEntries, StringComparer.Ordinal)
                    && generic.ReceiverHeadEntries.SequenceEqual(other.ReceiverHeadEntries, StringComparer.Ordinal)
                    && generic.ReceiverHeadRepeatEntries.SequenceEqual(other.ReceiverHeadRepeatEntries, StringComparer.Ordinal)
                    && generic.PlainCallEntries.SequenceEqual(other.PlainCallEntries, StringComparer.Ordinal)
                    && generic.PlainRouteEntries.SequenceEqual(other.PlainRouteEntries, StringComparer.Ordinal)
                    && generic.InvokeCalleeEntries.SequenceEqual(other.InvokeCalleeEntries, StringComparer.Ordinal)
                    && generic.InvokeTicks.SequenceEqual(other.InvokeTicks)
                    && generic.OtherNames.SequenceEqual(other.OtherNames, StringComparer.Ordinal)
                    && generic.PlainRouteRepeatNames.SequenceEqual(other.PlainRouteRepeatNames, StringComparer.Ordinal)
                    && generic.PlainRouteReclassificationNames.SequenceEqual(other.PlainRouteReclassificationNames, StringComparer.Ordinal),
                $"generic and {name} routes observed different open consumptions: {Describe(generic)} vs {Describe(other)}");
        }

        return generic;
    }

    private static string Describe(OpenConsumptionTrace.Observation observed)
        => $"[{string.Join(", ", observed.Entries)}] receivers [{string.Join(", ", observed.ReceiverEntries)}] " +
            $"invocation receivers [{string.Join(", ", observed.InvocationReceiverEntries)}] " +
            $"receiver heads [{string.Join(", ", observed.ReceiverHeadEntries)}] again [{string.Join(", ", observed.ReceiverHeadRepeatEntries)}] " +
            $"plain calls [{string.Join(", ", observed.PlainCallEntries)}] " +
            $"plain routes [{string.Join(", ", observed.PlainRouteEntries)}] invoke callees [{string.Join(", ", observed.InvokeCalleeEntries)}] " +
            $"(+[{string.Join(", ", observed.OtherNames)}] at other sites, [{string.Join(", ", observed.PlainRouteRepeatNames)}] plain member-route executions, " +
            $"[{string.Join(", ", observed.PlainRouteReclassificationNames)}] plain route reclassifications)";

    private static void Require(string caseId, bool condition, string what)
    {
        if (!condition)
            throw new InvalidOperationException($"Host-parent differential route disagreement for '{caseId}': {what}.");
    }
}
