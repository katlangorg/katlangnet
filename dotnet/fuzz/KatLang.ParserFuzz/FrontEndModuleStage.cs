using System.Collections.Frozen;
using KatLang;

namespace KatLang.ParserFuzz;

/// <summary>
/// THE IN-MEMORY MODULES of the frontend target (<c>dotnet/fuzz/README.md</c>, Deferred branches). The
/// byte targets run the front end without a downloader, which defers nothing. Stages 8 and 9 of
/// <see cref="FrontEndInvariants"/> process the same source again with this FROZEN table behind
/// <see cref="RunOptions.DownloadCode"/>. A request selects a text by its exact URL, and any other URL
/// fails the way a missing file does. Nothing reads the network, the clock, a random source or the
/// environment, so an input replays from its bytes alone. Change an entry only deliberately: recorded
/// inputs observe what it holds.
/// </summary>
internal static class FrontEndModules
{
    /// <summary>Every served URL starts with this: <c>https</c> under the default allowed host.</summary>
    internal const string Prefix = "https://katlang.org/fuzz/";

    /// <summary>The served texts by URL, each a few lines long.</summary>
    internal static FrozenDictionary<string, string> Sources { get; } = new Dictionary<string, string>
    {
        // A value member.
        [Prefix + "a.kat"] = "public A = 1\n",
        // A callable member.
        [Prefix + "f.kat"] = "public Inc(x) = x + 1\n",
        // A member whose body declares a capture of the member's parameter.
        [Prefix + "n.kat"] = "public N(p) = {\n  public M = p + 1\n  M\n}\n",
        // Declarations held by an output row and by a call argument.
        [Prefix + "e.kat"] = "public E(x) = x + {\n  P = x + 1\n  P\n}\npublic Wrap(f) = f\npublic H(x) = Wrap({\n  Q = x * 2\n  Q\n})\n",
        // A load-bearing clause family of its own, deferred again wherever the module is spliced; its
        // branch declares a capture of the clause binder.
        [Prefix + "d.kat"] = "public D(0) = 0\npublic D(k) = {\n  open '" + Prefix + "a.kat'\n  Z = A + k\n  Z\n}\n",
        // A member that receives an enclosing `y` implicitly. A branch that loads it on demand inside an
        // owner of `y` is refused when selected (DeferredBranchForwardsEnclosingParameter).
        [Prefix + "y.kat"] = "public X = y * 10\n",
        // A module that loads itself: a load cycle.
        [Prefix + "cycle.kat"] = "public C = load('" + Prefix + "cycle.kat')\n",
        // Module source with a syntax error.
        [Prefix + "bad.kat"] = "public B = (\n",
    }.ToFrozenDictionary(StringComparer.Ordinal);
}

/// <summary>
/// The deterministic, offline downloader over <see cref="FrontEndModules"/>. Stages 8 and 9 create one per
/// input. Every request completes synchronously and is logged in order; the stages compare the log at the
/// fetch boundaries. The loader serializes its requests, so the log needs no lock.
/// </summary>
internal sealed class FrontEndModuleDownloader
{
    private readonly List<string> _log = [];

    /// <summary>Every URL requested so far, in request order, served or refused.</summary>
    public IReadOnlyList<string> Log => _log;

    /// <summary>The number of requests so far.</summary>
    public int Requests => _log.Count;

    /// <summary>The <see cref="RunOptions.DownloadCode"/> delegate.</summary>
    public ValueTask<string> Download(string url, CancellationToken cancellationToken)
    {
        _log.Add(url);
        return FrontEndModules.Sources.TryGetValue(url, out var source)
            ? ValueTask.FromResult(source)
            : ValueTask.FromException<string>(new KeyNotFoundException($"No in-memory module is served at '{url}'."));
    }
}

/// <summary>What stages 8 and 9 observed for one input (<see cref="FrontEndModuleStage.Run"/>).</summary>
/// <param name="Root">The tree with modules, its selected branches' bodies published on their regions.</param>
/// <param name="Selectable">The front end with modules reported no error, so an evaluation could select its branches.</param>
/// <param name="Regions">The deferred branch occurrences met: the eager tree's and those of every published body.</param>
/// <param name="Selected">The branches selected: <paramref name="Materialized"/> plus <paramref name="Refused"/>.</param>
/// <param name="Materialized">The selections that published a body.</param>
/// <param name="Refused">The selections refused with an evaluation error, which published nothing.</param>
/// <param name="Untaken">The branches left unselected: <paramref name="Regions"/> minus <paramref name="Selected"/>.</param>
/// <param name="EagerRequests">How many of <paramref name="Requested"/> the eager front end made: the first ones.</param>
/// <param name="Requested">Every URL requested, in request order, selections included.</param>
/// <param name="ProvisionalCaptures">The capture requirements the check read in the tree before any selection.</param>
/// <param name="FinalCaptures">The capture requirements the check read in the tree after the selections.</param>
internal sealed record FrontEndModuleReport(
    Algorithm.User Root,
    bool Selectable,
    int Regions,
    int Selected,
    int Materialized,
    int Refused,
    int Untaken,
    int EagerRequests,
    IReadOnlyList<string> Requested,
    int ProvisionalCaptures,
    int FinalCaptures);

/// <summary>
/// Stages 8 and 9 of the frontend target: DEFERRED BRANCHES. A source whose no-download front end kept a
/// <c>load</c> directive is processed again by the asynchronous front end with the in-memory modules
/// (<see cref="FrontEndModules"/>). A clause branch that owns a load is then a deferred region: its
/// placeholder carries a provisional body, and a selection materializes it. A source without a load
/// skips both stages, since a downloader never changes source that does not load (PV-02).
///
/// <para><b>Stage 8, the eager tree.</b> <see cref="FrontEndInvariants.WalkCaptureOwnerDepths"/>
/// checks the tree before any selection: every placeholder's provisional body and the captures the
/// family publishes for it. It also lists the regions in walk order. Every region must still be
/// unselected: no attempt, no published body, no waiting consumer. Reading the metadata makes no
/// request.</para>
///
/// <para><b>Stage 9, the selections.</b> Only a result without front-end errors is ever evaluated, so
/// only such a result has a branch selected; a recovery tree keeps its provisional check and every
/// branch untaken. The regions are taken in list order: the eager tree's, then those each published
/// body adds. Within each walk's regions the first and every second one after it are selected, at
/// most <see cref="MaxSelections"/> in all, through <see cref="DeferredModuleRegion.MaterializeAsync"/>,
/// the call an evaluation makes on selecting the branch; the others stay untaken. So a family of two
/// load-bearing clauses has one of each, and a body's own first deferred branch is selected too. A
/// selection makes exactly one attempt. A refused one (a missing or invalid module, a load cycle, an
/// error in the unit, an uncharged forwarding) publishes nothing. A successful one publishes the body
/// it returns, and selecting that branch again returns the same body with no attempt and no request.
/// Each published body is checked by itself before its regions join the list. After the last
/// selection every untaken region is still unselected. The whole tree is checked once more, and that
/// walk must reach exactly the bodies the selections published and the regions listed. The requests
/// never exceed <see cref="Limits"/>' module count.</para>
///
/// <para><b>Costs.</b> One more front-end run over the source and the modules it names, a walk of
/// the tree before and after the selections and one of each published body, and at most
/// <see cref="MaxSelections"/> unit compilations (each repeated selection is one cache read), under
/// limits that bound the requests to 16 and the import depth to 8. Nothing is sampled: every input
/// that loads pays this. A diagnostic-free no-download result skips even the search for a
/// load directive, since the pipeline reports every unavailable load.</para>
/// </summary>
internal static class FrontEndModuleStage
{
    /// <summary>The most branches one input selects.</summary>
    internal const int MaxSelections = 4;

    /// <summary>
    /// The source-processing limits of stages 8 and 9: the module count and the import depth lowered so one
    /// input requests at most 16 downloads, whatever it writes; every other ceiling is the default.
    /// </summary>
    internal static SourceProcessingLimits Limits { get; } = new() { MaxModuleCount = 16, MaxModuleDepth = 8 };

    /// <summary>
    /// Runs stages 8 and 9 for <paramref name="source"/>, whose no-download result is
    /// <paramref name="withoutModules"/>, advancing <paramref name="phase"/> before each. Returns
    /// <c>null</c>, having done nothing, when that result holds no load directive.
    /// </summary>
    internal static FrontEndModuleReport? Run(string source, FrontEndResult withoutModules, ref FrontEndPhase phase,
        Action<int, DeferredModuleRegion, EvalResult<Algorithm>>? recordSelection = null)
    {
        if (withoutModules.Diagnostics.Count == 0
            || !LoadElaborationGuard.TryFindFirstUnresolvedLoad(withoutModules.ElaboratedRoot, out _))
            return null;

        // ── 8. The eager tree ─────────────────────────────────────────────────
        phase = FrontEndPhase.ModuleProcess;
        var downloader = new FrontEndModuleDownloader();
        var loaded = Complete(FrontEndPipeline.ProcessAsync(source, new RunOptions
        {
            DownloadCode = downloader.Download,
            SourceProcessingLimits = Limits,
        }));
        var root = loaded.ElaboratedRoot;
        var eagerRequests = downloader.Requests;

        // Each walk's regions join the list in walk order, numbered from 0 among the regions it adds.
        var listed = new HashSet<DeferredModuleRegion>(ReferenceEqualityComparer.Instance);
        var pending = new Queue<(DeferredModuleRegion Region, int Position, int Depth)>();
        void Enlist(IReadOnlyList<DeferredModuleRegion> regions, int depth, string after)
        {
            var position = 0;
            foreach (var region in regions)
            {
                if (!listed.Add(region))
                    continue;
                RequireUnselected(region, after);
                pending.Enqueue((region, position++, depth));
            }
        }

        var provisional = FrontEndInvariants.WalkCaptureOwnerDepths(root, "module frontend");
        if (provisional.MaterializedBodies != 0)
            throw new FrontEndInvariantException(
                $"The eager front end published {provisional.MaterializedBodies} deferred branch body(ies) before any selection.");
        Enlist(provisional.Regions, 0, "the eager front end");
        if (downloader.Requests != eagerRequests)
            throw new FrontEndInvariantException("Reading the metadata of the eager tree requested a download.");

        // ── 9. The selections ─────────────────────────────────────────────────
        phase = FrontEndPhase.DeferredSelection;
        var selectable = !loaded.HasErrors;
        var untaken = new List<DeferredModuleRegion>();
        int selected = 0, materialized = 0, refused = 0;
        while (pending.TryDequeue(out var next))
        {
            var region = next.Region;
            if (!selectable || next.Position % 2 != 0 || selected == MaxSelections)
            {
                untaken.Add(region);
                continue;
            }

            selected++;
            var outcome = Select(region, downloader);
            recordSelection?.Invoke(next.Depth, region, outcome);
            if (outcome.IsError)
            {
                refused++;
                continue;
            }

            materialized++;
            Enlist(FrontEndInvariants.WalkCaptureOwnerDepths(outcome.Value, "materialized branch body").Regions, next.Depth + 1, "a published body");
        }

        foreach (var region in untaken)
            RequireUnselected(region, "the selection of another branch");

        var requestsBeforeFinalWalk = downloader.Requests;
        var final = FrontEndInvariants.WalkCaptureOwnerDepths(root, "module frontend after selection");
        if (downloader.Requests != requestsBeforeFinalWalk)
            throw new FrontEndInvariantException("Reading the metadata after branch selection requested a download.");
        if (final.MaterializedBodies != materialized || !listed.SetEquals(final.Regions))
            throw new FrontEndInvariantException(
                $"After the selections the tree reaches {final.MaterializedBodies} published body(ies) and {final.Regions.Count} region(s); " +
                $"expected {materialized} and the same {listed.Count} region(s) visited during selection.");
        if (downloader.Requests > Limits.MaxModuleCount)
            throw new FrontEndInvariantException(
                $"The run requested {downloader.Requests} downloads under a module count of {Limits.MaxModuleCount}.");

        return new FrontEndModuleReport(
            root, selectable, listed.Count, selected, materialized, refused, untaken.Count,
            eagerRequests, [.. downloader.Log], provisional.CapturesRead, final.CapturesRead);
    }

    /// <summary>
    /// Selects one branch as an evaluation would: one attempt, and on success a published body that a
    /// second selection returns again without an attempt or a request. Retains the first selection's outcome
    /// so replay can report a refusal without attempting the failed branch again.
    /// </summary>
    private static EvalResult<Algorithm> Select(DeferredModuleRegion region, FrontEndModuleDownloader downloader)
    {
        var outcome = Complete(region.MaterializeAsync(CancellationToken.None));
        if (region.MaterializationAttempts != 1)
            throw new FrontEndInvariantException(
                $"The first selection of a deferred branch made {region.MaterializationAttempts} materialization attempts.");
        if (outcome.IsError)
        {
            if (region.TryGetMaterialized(out _))
                throw new FrontEndInvariantException(
                    $"A selection refused with {outcome.Error.Code} published a body.");
            return outcome;
        }

        if (!region.TryGetMaterialized(out var body) || !ReferenceEquals(body, outcome.Value))
            throw new FrontEndInvariantException("A selection returned a body its region did not publish.");

        var requests = downloader.Requests;
        var again = Complete(region.MaterializeAsync(CancellationToken.None));
        if (again.IsError || !ReferenceEquals(again.Value, body)
            || region.MaterializationAttempts != 1 || downloader.Requests != requests)
            throw new FrontEndInvariantException(
                $"Selecting a materialized branch again did not return its published body unchanged: attempts={region.MaterializationAttempts}, " +
                $"requests {requests} -> {downloader.Requests}, {(again.IsError ? "error " + again.Error.Code : ReferenceEquals(again.Value, body) ? "same body" : "another body")}.");
        return outcome;
    }

    private static void RequireUnselected(DeferredModuleRegion region, string after)
    {
        if (region.IsMaterialized || region.MaterializationAttempts != 0 || region.InFlightConsumers != 0)
            throw new FrontEndInvariantException(
                $"After {after}, a deferred branch nothing selected has {region.MaterializationAttempts} materialization attempt(s), " +
                $"{(region.IsMaterialized ? "a published body" : "no body")} and {region.InFlightConsumers} waiting consumer(s).");
    }

    // The in-memory downloader completes synchronously, so these usually complete on the calling thread.
    // If the library moved work to another stack, the stage waits for it.
    private static T Complete<T>(ValueTask<T> pending)
        => pending.IsCompleted ? pending.GetAwaiter().GetResult() : pending.AsTask().GetAwaiter().GetResult();
}
