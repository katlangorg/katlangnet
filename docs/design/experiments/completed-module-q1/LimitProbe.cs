// Limits experiment (November 30, 2026), compiled only in the reproduction script's temporary tree. It asks whether the
// static-work charge of a later selection can decide between acceptance and refusal: it reads the bounds a ledger was
// created under and everything the ledger was charged, names the charge that a work-bound refusal stopped at, and can
// replace the work bound of one chosen ledger so that adjacent bounds can be compared. The replacement is a scratch
// seam. No host setting moves the work bound (StaticStructureAdmission: 16,384 + 1,024 per admitted node and edge).
namespace KatLang;

internal static partial class PropertyDependencyGraphBuilder
{
    /// <summary>
    /// One ledger of the run: the materialization attempt it was created in (-1 before the first: the eager parse), its
    /// ordinal among that attempt's ledgers and the work bound it enforces (admitted, except in a seam run).
    /// </summary>
    internal sealed record Q1LedgerCell(int Materialization, int Ordinal, long Bound);

    /// <summary>One work-bound refusal: what the ledger had charged, the units asked for, the bound, and the charge.</summary>
    internal sealed record Q1Refusal(int Materialization, int Ordinal, long Charged, long Requested, long Bound, string Stage,
        long Adapter, long Metadata, long Peak, long Storage);

    /// <summary>Keep each completed exposure run's numeric ledger until the probe reads its final counters.</summary>
    internal static readonly List<StaticQueryResourceBudget?> Q1Bounds = [];

    internal static readonly List<Q1Refusal> Q1Refusals = [];

    /// <summary>The work bound of one ledger, by materialization attempt and ordinal in it; null keeps the admitted bound.</summary>
    internal static Func<int, int, long?>? Q1WorkBoundPlan;

    /// <summary>Called when the n-th materialization attempt starts (0-based), before it loads or admits anything.</summary>
    internal static Action<int>? Q1MaterializationObserver;

    /// <summary>Called before every charge of exposure settlement, with the charge's name and its 1-based ordinal in the run.</summary>
    internal static Action<string, long>? Q1ChargeObserver;

    internal static int Q1Materializations;
    internal static long Q1Charges;
    private static int q1LedgersInMaterialization;
    private const string Q1OutsideSettlement = "static structure queries or metadata (outside exposure settlement)";
    private static string q1Stage = Q1OutsideSettlement;

    internal static void Q1LimitReset()
    {
        Q1Bounds.Clear();
        Q1Refusals.Clear();
        Q1WorkBoundPlan = null;
        Q1MaterializationObserver = null;
        Q1ChargeObserver = null;
        Q1Materializations = 0;
        Q1Charges = 0;
        q1LedgersInMaterialization = 0;
        q1Stage = Q1OutsideSettlement;
    }

    internal static void Q1MaterializationStarted()
    {
        var index = Q1Materializations++;
        q1LedgersInMaterialization = 0;
        Q1MaterializationObserver?.Invoke(index);
    }

    /// <summary>A new ledger's cell: the admitted work bound, replaced when the plan names this ledger.</summary>
    internal static Q1LedgerCell Q1LedgerCreated(long admitted)
    {
        var (materialization, ordinal) = (Q1Materializations - 1, q1LedgersInMaterialization++);
        return new Q1LedgerCell(materialization, ordinal, Q1WorkBoundPlan?.Invoke(materialization, ordinal) ?? admitted);
    }

    /// <summary>One charge of exposure settlement, named. The charge itself is the production call, unchanged.</summary>
    internal static void Q1Charge(StaticQueryResourceBudget? ledger, string stage, long units, CancellationToken cancellationToken = default)
    {
        // Counted whether or not anything observes it: a null-conditional call would skip the increment.
        var ordinal = ++Q1Charges;
        Q1ChargeObserver?.Invoke(stage, ordinal);
        var enclosing = q1Stage;
        q1Stage = stage;
        try { ledger?.Work(units, cancellationToken); }
        finally { q1Stage = enclosing; }
    }

    internal static void Q1WorkRefused(StaticQueryResourceBudget ledger, long requested)
    {
        var cell = ledger.Q1Cell;
        Q1Refusals.Add(new(cell.Materialization, cell.Ordinal, ledger.WorkCharged, requested, cell.Bound, q1Stage,
            ledger.AdapterWork, ledger.MetadataUnits, ledger.PeakStorageUnits, ledger.StorageUnits));
    }
}
