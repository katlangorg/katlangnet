using System.Buffers;
using System.Diagnostics.Tracing;
using System.Numerics;
using System.Runtime.CompilerServices;
using KatLang.Optimizations.Loops;
using KatLang.Tests.AsyncEvaluation;
using KatLang.Tests.Formatting;

namespace KatLang.Tests;

/// <summary>
/// <c>range(start, stop)</c> places its values in ONE exactly sized array (<c>Evaluator.BuildInclusiveRange</c>,
/// implementation-only, December 2026) on the synchronous evaluator and on its async twin, so it rents nothing from
/// <c>ArrayPool</c> and no pool trim can change what a run that builds a range allocates. LINQ's <c>ToArray</c> over
/// the range's enumeration rented growing segments from <c>ArrayPool&lt;Result&gt;.Shared</c> (one at 16 items,
/// seven at 1,024, eight at 2,048) and copied them into the result. After a gen-2 collection under high memory
/// pressure had trimmed the pool, the next range allocated those segments again (16,424 bytes at 1,024 items, 32,832
/// at 2,048), so an in-process allocation window that built a range could differ by that much from one run to the
/// next. The values, their order and the list itself are unchanged, which the same runs check.
/// </summary>
[Collection(ArrayPoolTracingCollection.Name)]
public class RangeMaterializationPoolTests
{
    [Theory]
    [InlineData(1, 16)]
    [InlineData(1, 1024)]
    [InlineData(1, 2048)]
    [InlineData(2048, 1)]
    [InlineData(-1024, 1023)]
    public async Task ARange_RentsNoResultBufferFromArrayPool_OnEitherEvaluator(int start, int stop)
    {
        var program = AsyncEvaluationHarness.Ast($"range({start}, {stop})");
        // A first run of each evaluator, before counting.
        AssertRange(Evaluator.Run(program), start, stop);
        AssertRange(await Twin(program), start, stop);

        int syncRents, twinRents;
        EvalResult<Result> sync;
        EvalResult<Evaluator.CountedResult> twin;
        using (var rents = new PoolRents<Result>())
        {
            rents.CheckListener();
            sync = Evaluator.Run(program);
            syncRents = rents.Count;
        }

        using (var rents = new PoolRents<Result>())
        {
            rents.CheckListener();
            twin = await Twin(program);
            twinRents = rents.Count;
        }

        AssertRange(sync, start, stop);
        AssertRange(twin, start, stop);
        Assert.Equal(1, twin.Value.EmittedCount);
        Assert.Equal(0, syncRents);
        Assert.Equal(0, twinRents);
    }

    [Fact]
    public void PlanningAWideLiftedStep_RentsNoParameterPatternBuffer()
    {
        const int width = 16;
        var indices = Enumerable.Range(0, width).ToArray();
        var declarations = string.Join("\n", indices.Select(i => $"P{i} = a{i} + 1"));
        var rows = string.Join(", ", indices.Select(i => $"P{i} + 0"));
        var zeros = string.Join(", ", Enumerable.Repeat("0", width));
        var root = SourceProvenance.ParseValid($"{declarations}\nStep = {rows}\nStep({zeros}).repeat(2)").Root;
        var step = Assert.IsType<Algorithm.User>(root.Properties.Single(property => property.Name == "Step").Value);
        Assert.IsType<ImplicitSignatureTemplate>(step.ParameterPatterns);

        var program = new Expr.AlgorithmExpr(root);
        var loops = new LoopOptimizationDiagnostics();
        EvalResult<Evaluator.CountedResult> result;
        using (var rents = new PoolRents<ParameterPattern>())
        {
            rents.CheckListener();
            result = Evaluator.RunCountedObserved(program, loopDiagnostics: loops).Result;
            Assert.Equal(0, rents.Count);
        }

        Assert.True(result.IsOk);
        Assert.True(loops.GetSnapshot().OptimizedLoopHits > 0);
        var items = Assert.IsType<Result.SequenceValue>(result.Value.Value).Items;
        Assert.Equal(width, items.Count);
        Assert.All(items, item => Assert.Equal((Decimal128)2, Assert.IsType<Result.Atom>(item).Value));
    }

    // An async-capable cache routes the run through the async twin (AsyncEvaluationHarness).
    private static Task<EvalResult<Evaluator.CountedResult>> Twin(Expr program)
        => AsyncEvaluationHarness.Complete(Evaluator.RunCountedAsync(program, new PassThroughAsyncZeroArgPropertyResultCache()));

    private static void AssertRange(EvalResult<Evaluator.CountedResult> result, int start, int stop)
    {
        Assert.True(result.IsOk);
        AssertRange(EvalResult<Result>.Ok(result.Value.Value), start, stop);
    }

    private static void AssertRange(EvalResult<Result> result, int start, int stop)
    {
        Assert.True(result.IsOk);
        var items = Assert.IsType<Result.ListValue>(result.Value).Items;
        var step = start <= stop ? 1 : -1;
        Assert.Equal(Math.Abs(stop - start) + 1, items.Count);
        for (var index = 0; index < items.Count; index++)
            Assert.Equal((Decimal128)(start + step * index), Assert.IsType<Result.Atom>(items[index]).Value);
    }

    /// <summary>
    /// Counts the rents from <c>ArrayPool&lt;T&gt;.Shared</c> on any thread while it lives (the async twin may
    /// resume elsewhere). No other code rents that pool while this nonparallel collection runs. BufferRented is a
    /// Verbose event: while the listener asks for it, the runtime builds an event for every rent and return of every
    /// pool on every thread, so the listener exists only around one run and disposing it turns the events off.
    /// </summary>
    private sealed class PoolRents<T> : EventListener
    {
        private static readonly int PoolId = RuntimeHelpers.GetHashCode(ArrayPool<T>.Shared);
        private int _count;

        internal void CheckListener()
        {
            // A disabled provider or a changed event payload must not turn every assertion green.
            ArrayPool<T>.Shared.Return(ArrayPool<T>.Shared.Rent(1));
            Assert.Equal(1, Count);
            Interlocked.Exchange(ref _count, 0);
        }

        internal int Count => Volatile.Read(ref _count);

        protected override void OnEventSourceCreated(EventSource eventSource)
        {
            if (eventSource.Name == "System.Buffers.ArrayPoolEventSource")
                EnableEvents(eventSource, EventLevel.Verbose);
        }

        protected override void OnEventWritten(EventWrittenEventArgs eventData)
        {
            if (eventData.EventName == "BufferRented" && eventData.Payload is [_, _, int poolId, ..] && poolId == PoolId)
                Interlocked.Increment(ref _count);
        }
    }
}
