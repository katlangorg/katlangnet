namespace KatLang;

/// <summary>
/// Numeric operation ledger shared by the engine and its adapters. It retains no engine, syntax,
/// callback, exception or token. Storage units are conservative 64-byte bookkeeping slots, not
/// a claim about total process bytes; source/runtime/editor allocations retain their own policies.
/// </summary>
internal sealed class StaticQueryResourceBudget(StaticQueryLimits limits)
{
    private long _work;
    private long _persistent;
    private long _temporary;
    private const int SlotsPerCallbackEntry = 16;
    private int _callbackEntries;
    private int _heldEntries;
    // Both readings of a marked row have their own graph, but admission grants these bounds once.
    internal int Entries { get; private set; }
    internal long Reads { get; private set; }
    internal long AdapterWork { get; private set; }
    /// <summary>All work charged so far, against the work bound (an observation; it changes no charge).</summary>
    internal long WorkCharged => _work;
    internal long MetadataUnits { get; private set; }
    internal long PeakStorageUnits { get; private set; }
    internal long StorageUnits => _persistent + _temporary + (long)SlotsPerCallbackEntry * (_callbackEntries + _heldEntries);
    internal bool IsFailed { get; private set; }

    internal void EnsureUsable()
    {
        if (IsFailed) throw new InvalidOperationException("The static operation's resource ledger is failed.");
    }

    internal void Fail() => IsFailed = true;

    private void Check(CancellationToken cancellationToken)
    {
        EnsureUsable();
        try { cancellationToken.ThrowIfCancellationRequested(); }
        catch { Fail(); throw; }
    }

    private void CheckWork(long count)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(count);
        if (count <= limits.MaxEvaluations - _work) return;
        Fail();
        throw new StaticQueryLimitExceededException($"The static operation exceeded its work bound ({limits.MaxEvaluations}).", StaticQueryBoundKind.Work);
    }

    private void CheckStorage(long units)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(units);
        if (units <= limits.MaxStorageUnits - StorageUnits) return;
        Fail();
        throw new StaticQueryLimitExceededException($"The static operation exceeded its metadata storage bound ({limits.MaxStorageUnits} slots).");
    }

    internal void Work(long count = 1, CancellationToken cancellationToken = default)
    {
        Check(cancellationToken);
        CheckWork(count);
        _work += count;
    }

    internal void Metadata(long units, long work = 1, CancellationToken cancellationToken = default)
    {
        Check(cancellationToken);
        CheckWork(work);
        CheckStorage(units);
        _work += work;
        AdapterWork += work;
        _persistent += units;
        MetadataUnits += units;
        PeakStorageUnits = Math.Max(PeakStorageUnits, StorageUnits);
    }

    internal void Reserve(long units, CancellationToken cancellationToken = default)
    {
        Check(cancellationToken);
        CheckStorage(units);
        _persistent += units;
        PeakStorageUnits = Math.Max(PeakStorageUnits, StorageUnits);
    }

    internal void Release(long units) => _persistent -= units;

    internal void CountRead()
    {
        if (Reads >= limits.MaxReads)
            throw new StaticQueryLimitExceededException($"The static queries exceeded their read bound ({limits.MaxReads}).", StaticQueryBoundKind.Reads);
        Reads++;
    }

    internal void CountEntry()
    {
        if (Entries >= limits.MaxEntries - _heldEntries - _callbackEntries)
            throw new StaticQueryLimitExceededException($"The static queries exceeded their entry bound ({limits.MaxEntries}).", limits.EntryBound);
        Entries++;
    }

    internal void ObserveCallback(int liveEntries, CancellationToken cancellationToken = default)
    {
        if (liveEntries < 0 || liveEntries > limits.MaxEntries - Entries - _heldEntries)
            throw new StaticQueryLimitExceededException($"The static query callback graph exceeded its entry bound ({limits.MaxEntries}).", limits.EntryBound);
        Work(cancellationToken: cancellationToken);
        if (liveEntries > _callbackEntries) CheckStorage((long)SlotsPerCallbackEntry * (liveEntries - _callbackEntries));
        _callbackEntries = liveEntries;
        PeakStorageUnits = Math.Max(PeakStorageUnits, StorageUnits);
    }

    internal void EndCallback() => _callbackEntries = 0;

    /// <summary>
    /// Keeps the running callback's graph charged while its computation asks another reading of the same operation, whose
    /// own callbacks this ledger then observes. Disposing the result makes it the running callback again.
    /// </summary>
    internal HeldCallback HoldCallback()
    {
        var entries = _callbackEntries;
        _heldEntries += entries;
        _callbackEntries = 0;
        return new(this, entries);
    }

    internal readonly struct HeldCallback(StaticQueryResourceBudget budget, int entries) : IDisposable
    {
        public void Dispose()
        {
            budget._heldEntries -= entries;
            budget._callbackEntries = entries;
        }
    }

    internal Lease Temporary() => new(this);

    internal sealed class Lease(StaticQueryResourceBudget budget) : IDisposable
    {
        private long _units;
        public void Add(long units, CancellationToken cancellationToken = default)
        {
            budget.Check(cancellationToken);
            budget.CheckStorage(units);
            budget._temporary += units;
            _units += units;
            budget.PeakStorageUnits = Math.Max(budget.PeakStorageUnits, budget.StorageUnits);
        }
        public void Dispose()
        {
            budget._temporary -= _units;
            _units = 0;
        }
    }
}
