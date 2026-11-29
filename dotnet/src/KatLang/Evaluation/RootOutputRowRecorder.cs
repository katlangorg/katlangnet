namespace KatLang.Evaluation;

// The row loop carries one reference to its source across awaits. The ordinary value-type
// specialization can discard the recording branch entirely, including the read of the slot count.
internal interface IOutputRowSource
{
    IReadOnlyList<Expr> Rows { get; }
    void RecordRow(int row, int slotEnd);

    /// <summary>The failure that stops the loop on ENTRY to <paramref name="row"/>, before the row is evaluated; null to evaluate it.</summary>
    EvalError? RefusalBefore(int row);
}

internal readonly struct OrdinaryOutputRows(IReadOnlyList<Expr> rows) : IOutputRowSource
{
    public IReadOnlyList<Expr> Rows { get; } = rows;
    public void RecordRow(int row, int slotEnd) { }
    public EvalError? RefusalBefore(int row) => null;
}

/// <summary>
/// The root body's row source in its shared row loop: it records the physical slot deltas of the engine's root
/// body, and it carries the ROOT ROW GATE (Q-42): the one row a root with a missing inferred input stops at
/// (<see cref="StopBefore"/>), so the rows before it are the root's own ordered evaluation, in its one activation.
/// </summary>
internal sealed class RootOutputRowRecorder(IReadOnlyList<Expr> rows) : IOutputRowSource
{
    public IReadOnlyList<Expr> Rows { get; } = rows;
    private int[]? _counts;
    private int _recordedRows;
    private int _lastSlotEnd;
    private int _stopRow = -1;
    private EvalError? _stopRefusal;

    /// <summary>
    /// Arms the gate: the root's row loop returns <paramref name="refusal"/> on entry to <paramref name="row"/>,
    /// having evaluated every earlier row in written order. Set by the root-program contract before the body is entered.
    /// </summary>
    internal void StopBefore(int row, EvalError refusal)
    {
        _stopRow = row;
        _stopRefusal = refusal;
    }

    public EvalError? RefusalBefore(int row) => row == _stopRow ? _stopRefusal : null;

    // The budget offers the recorder only until the root enters its row loop. The claiming
    // invocation carries it as its row source. Even a nested call with identical rows sees null.
    internal static RootOutputRowRecorder? Claim(EvaluationBudget budget, IReadOnlyList<Expr> candidate)
    {
        var recorder = budget.RootOutputRows;
        if (recorder is null || !ReferenceEquals(recorder.Rows, candidate) || candidate.Count == 0)
            return null;

        budget.RootOutputRows = null;
        recorder._counts = new int[candidate.Count];
        return recorder;
    }

    public void RecordRow(int row, int slotEnd)
    {
        _counts![row] = slotEnd - _lastSlotEnd;
        _lastSlotEnd = slotEnd;
        _recordedRows = row + 1;
    }

    // The engine takes the array only after successful root evaluation.
    internal int[]? TakeSlotCounts()
    {
        var counts = _counts;
        _counts = null;
        return counts is not null && _recordedRows == counts.Length ? counts : null;
    }
}
