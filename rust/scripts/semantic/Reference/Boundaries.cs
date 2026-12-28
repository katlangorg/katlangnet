// Read the report counters on entry and exit of the production passes. The
// usual entry owns a private bag. Replay paths with later reports, pending
// directives or a loader using the same parser and module consumer.
// No reads of the retained list while anchors are still open. Program checks
// the result, traversal order and requests against the normal entry.
using System.Collections;
using System.Reflection;
using KatLang;

static class Boundaries
{
    const BindingFlags Methods = BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    static readonly Type Pipeline = typeof(FrontEndPipeline);
    static readonly Type Input = Pipeline.GetNestedType("ElaborationInput", BindingFlags.NonPublic)!;
    static readonly MethodInfo Parse = Input.GetMethods(Methods).Single(m =>
        m.Name == "Parse" && m.GetParameters().Length == 4);
    static readonly MethodInfo Sync = Pipeline.GetMethod("ProcessWithoutModuleElaboration", Methods)!;
    static readonly MethodInfo Async = Pipeline.GetMethod("ProcessWithModuleElaborationAsync", Methods)!;

    // Cumulative counters do not determine the origin of a report. A
    // pending dot miss can insert at a detector reservation in the
    // next pass, even displacing a previously retained diagnostic.
    const BindingFlags Fields = BindingFlags.Instance | BindingFlags.NonPublic;
    static readonly FieldInfo InPlace = typeof(DiagnosticBag).GetField("_inPlace", Fields)!;
    static readonly FieldInfo Anchor = typeof(DiagnosticBag).GetField("_anchors", Fields)!;
    static readonly FieldInfo Places = typeof(DiagnosticBag).GetField("_places", Fields)!;

    static long[] Place(object item) =>
        new[] { "InPlace", "Anchor", "Order" }.Select(name => Convert.ToInt64(
            item.GetType().GetProperty(name)!.GetValue(item))).ToArray();

    internal static async Task<(FrontEndResult, List<object>, object)> Replay(string source, RunOptions options)
    {
        var clock = new List<object>();
        var ct = options.SourceProcessingCancellationToken;
        var budget = new SourceProcessingBudget(options.SourceProcessingLimits);
        // The public entry reserves the root before it parses. A refused
        // root has no bag and the caller never attempts this replay.
        if (!budget.SourceLengthWithinLimit(source.Length) || !budget.TryReserveAggregate(source.Length))
            throw new InvalidDataException("replayed a pre-parse refusal");
        var bag = budget.CreateDiagnosticBag();
        var input = Parse.Invoke(null, [source, bag, null, ct]);
        var reservations = new List<long[]>();
        void Record(string k)
        {
            clock.Add(new object[] { k, bag.ReportedCount, bag.ReportedErrorCount });
            reservations.Add([(long)InPlace.GetValue(bag)!, (long)Anchor.GetValue(bag)!]);
        }
        bool? provisional = null;
        var observations = new FrontEndTraversalObservations {
            StageObserver = (name, begin) => {
                if (name == FrontEndPassStage.Admit && begin)
                {
                    var current = (Algorithm)Input.GetProperty("Current")!.GetValue(input)!;
                    provisional = LoadElaborationGuard.TryFindFirstUnresolvedLoad(current, out _);
                }
                if (FrontEndPassStage.IsPass(name)) Record((begin ? "+" : "-") + name);
            }
        };
        Record("syntax");
        var result = options.DownloadCode is { } fetch
            ? await (ValueTask<FrontEndResult>)Async.Invoke(null, [
                input, fetch, FrontEndPipeline.NormalizeHostAdmission(options.HostAdmission),
                budget, options.HostOperations, null, observations, ct])!
            : (FrontEndResult)Sync.Invoke(null, [
                input, options.HostOperations, budget.Limits, observations, ct])!;
        Record("end");
        if (!ReferenceEquals(bag, result.Diagnostics))
            throw new InvalidDataException("report stream changed");
        var kept = ((IEnumerable)Places.GetValue(bag)!).Cast<object>().Select(Place).ToArray();
        if (kept.Length != Math.Min(bag.Capacity, bag.ReportedCount))
            throw new InvalidDataException("retained report positions changed");
        return (result, clock, new { reservations, kept, provisional });
    }
}
