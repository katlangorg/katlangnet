namespace KatLang.Evaluation;

/// <summary>
/// INTERNAL TEST SEAM for the <c>tick()</c> counter's exhaustion boundary: a run whose budget is created
/// while a seam is active starts its counter at <see cref="InitialCount"/> instead of zero, so a test can
/// reach <see cref="EvaluationBudget.MaxTickCount"/> without executing 2^63 ticks. It is ambient per
/// asynchronous flow (like <see cref="InvocationPlanTestSeam"/>) and is read ONCE, when a budget is
/// created (<see cref="StartingCountForNewRun"/>), which also counts that run (<see cref="Runs"/>); the
/// counter itself lives on that budget alone. No production entry point activates it.
/// </summary>
internal sealed class TickCounterTestSeam
{
    private static readonly AsyncLocal<TickCounterTestSeam?> Ambient = new();

    private long _runs;

    private TickCounterTestSeam(long initialCount) => InitialCount = initialCount;

    /// <summary>The counter value a run created under this seam starts with.</summary>
    internal long InitialCount { get; }

    /// <summary>
    /// The runs whose budget was created under this seam. Every evaluator run creates exactly one budget, the only
    /// owner of a <c>tick()</c> counter, so while this stays zero no <c>tick()</c> has executed: a test reads it to
    /// prove that an operation never started evaluating.
    /// </summary>
    internal long Runs => Interlocked.Read(ref _runs);

    /// <summary>The seam a budget created in the current flow captures, if any.</summary>
    internal static TickCounterTestSeam? Current => Ambient.Value;

    /// <summary>
    /// The value the counter of a budget being created now starts with: zero, or under an active seam its
    /// <see cref="InitialCount"/>, counting the run on that seam.
    /// </summary>
    internal static long StartingCountForNewRun()
    {
        var seam = Ambient.Value;
        if (seam is null)
            return 0;

        Interlocked.Increment(ref seam._runs);
        return seam.InitialCount;
    }

    /// <summary>Starts every run created in this flow at <paramref name="initialCount"/> until disposed.</summary>
    internal static IDisposable Activate(long initialCount)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(initialCount);
        var previous = Ambient.Value;
        Ambient.Value = new TickCounterTestSeam(initialCount);
        return new Restore(previous);
    }

    private sealed class Restore(TickCounterTestSeam? previous) : IDisposable
    {
        public void Dispose() => Ambient.Value = previous;
    }
}
