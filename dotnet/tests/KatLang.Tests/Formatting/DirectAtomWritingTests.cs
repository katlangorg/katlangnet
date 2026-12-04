using System.Diagnostics.Tracing;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using KatLang.Formatting;
using KatLang.Rendering;

namespace KatLang.Tests.Formatting;

[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class ArrayPoolTracingCollection
{
    // Verbose pool tracing allocates on every renting thread, including those measuring other tests.
    public const string Name = "ArrayPool tracing";
}

/// <summary>
/// Implementation-only allocation work in the rendering pipeline must not change a single
/// character of output. A canonical number is written to the sink from a stack buffer
/// (<see cref="ValueTextRenderer.AppendAtom"/>) and measured for layout without building its
/// text (<see cref="ValueTextRenderer.AtomLength"/>); every other number keeps the existing
/// <see cref="ValueTextRenderer.FormatAtom"/> rule, and canonical text longer than the buffer
/// uses its same fixed-point format's string path once. The value walk creates its continuation
/// stack only when it enters a nested structure, and the display writer charges strings, buffers, and repeated characters
/// through one limit check. Every expectation here is either FormatAtom's own text or written
/// out by hand, so the tests pin agreement, not a second implementation.
/// </summary>
[Collection(ArrayPoolTracingCollection.Name)]
public class DirectAtomWritingTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private static Decimal128 N(string literal) => literal switch
    {
        "NaN" => Decimal128.NaN,
        "Infinity" => Decimal128.PositiveInfinity,
        "-Infinity" => Decimal128.NegativeInfinity,
        _ => Decimal128.Parse(literal, CultureInfo.InvariantCulture),
    };

    private static DisplayOptions Places(int? min, int? max)
        => new(min, max, HostMinDecimalPlaces: null, HostMaxDecimalPlaces: null, MaxDisplayLength: int.MaxValue);

    // One spread root row supplies every output row the value presents for the emitted count.
    private static RunResult.Success SuccessOf(Result value, int emittedCount = 1)
        => HandBuiltSuccess.OfOneSpreadRow(value, emittedCount);

    // Canonical spellings on both sides of the stack buffer (63, 64, and 65 code units), the
    // fallback-only values (non-finite, and every decimal-places setting), signed zero, stored
    // trailing zeros, division-sized fractions, and the exponent extremes.
    private static readonly string[] Literals =
    [
        "0", "-0", "7", "-42", "1.50", "2.5000", "0.125", "-0.004", "99.995",
        "1e34", "1e-28", "0.3333333333333333333333333333333333",
        "1e62", "1e63", "-1e62", "1e64", "-1e63", "1e-61", "1e-62", "1e-63",
        "-1e-60", "-1e-61", "-1e-62", "0e6111", "-0e6111",
        "1234567890123456789012345678901234e32", "-1234567890123456789012345678901234e31",
        "1e300", "-1e-6176",
        "NaN", "Infinity", "-Infinity",
    ];

    private static readonly (int? Min, int? Max)[] PlaceSettings =
        [(null, null), (2, null), (null, 2), (1, 3), (0, 0), (40, 40)];

    public static TheoryData<string, int?, int?> AtomCases()
    {
        var data = new TheoryData<string, int?, int?>();
        foreach (var literal in Literals)
        {
            foreach (var (min, max) in PlaceSettings)
                data.Add(literal, min, max);
        }

        return data;
    }

    [Fact]
    public void BoundaryLiterals_StraddleTheStackBuffer()
    {
        // Without this the theory below could silently stop testing the fallback edge.
        var canonical = DisplayOptions.Canonical(int.MaxValue);
        Assert.Equal(ValueTextRenderer.AtomStackBufferLength - 1, ValueTextRenderer.FormatAtom(N("1e62"), canonical).Length);
        Assert.Equal(ValueTextRenderer.AtomStackBufferLength, ValueTextRenderer.FormatAtom(N("1e63"), canonical).Length);
        Assert.Equal(ValueTextRenderer.AtomStackBufferLength, ValueTextRenderer.FormatAtom(N("-1e62"), canonical).Length);
        Assert.Equal(ValueTextRenderer.AtomStackBufferLength + 1, ValueTextRenderer.FormatAtom(N("1e64"), canonical).Length);
        Assert.Equal(ValueTextRenderer.AtomStackBufferLength + 1, ValueTextRenderer.FormatAtom(N("-1e63"), canonical).Length);
        Assert.Equal("1" + new string('0', 63), ValueTextRenderer.FormatAtom(N("1e63"), canonical));
    }

    [Theory]
    [MemberData(nameof(AtomCases))]
    public void AppendAtom_WritesAndMeasuresExactlyFormatAtomText(string literal, int? min, int? max)
    {
        var value = N(literal);
        var options = Places(min, max);
        var expected = ValueTextRenderer.FormatAtom(value, options);

        // The display writer receives the same text and is charged its length.
        var writer = new BoundedDisplayWriter(int.MaxValue);
        Assert.True(ValueTextRenderer.AppendAtom(value, options, writer));
        Assert.Equal(expected, writer.ToString());
        Assert.Equal(expected.Length, writer.Checkpoint);

        // Layout measures the same length, and the width sink fits it exactly.
        Assert.Equal(expected.Length, ValueTextRenderer.AtomLength(value, options));
        var measure = new CappedWidthSink();
        measure.Reset(expected.Length);
        Assert.True(ValueTextRenderer.AppendAtom(value, options, measure));
        Assert.Equal(0, measure.RemainingCapacity);
        measure.Reset(expected.Length - 1);
        Assert.False(ValueTextRenderer.AppendAtom(value, options, measure));

        // One code unit short: refused before anything is written, and the refusal sticks.
        var tight = new BoundedDisplayWriter(expected.Length - 1);
        Assert.False(ValueTextRenderer.AppendAtom(value, options, tight));
        Assert.True(tight.LimitExceeded);
        Assert.Equal(string.Empty, tight.ToString());
        Assert.False(tight.Append("x"));

        // A diagnostic fragment cut inside the number keeps the same prefix as the string.
        foreach (var limit in new[] { 0, 1, expected.Length / 2, expected.Length - 1, expected.Length })
        {
            var fromString = new BoundedDiagnosticSink(limit);
            var fromAtom = new BoundedDiagnosticSink(limit);
            var stringAccepted = fromString.Append(expected);
            Assert.Equal(stringAccepted, ValueTextRenderer.AppendAtom(value, options, fromAtom));
            Assert.Equal(fromString.Truncated, fromAtom.Truncated);
            Assert.Equal(fromString.AppendAttempts, fromAtom.AppendAttempts);
            Assert.Equal(fromString.Finish(), fromAtom.Finish());
        }
    }

    [Fact]
    public void CanonicalNumbers_AreWrittenAndMeasuredWithoutBuildingTheirText()
    {
        // A coarse in-process bound, not a strict allocation assertion: the runtime formatter
        // may allocate internally, but writing or measuring a canonical number must allocate
        // clearly less than building its string first. That string is at least 32 bytes for
        // "12345", so 20,000 calls differ by hundreds of kilobytes — far above the one
        // background-GC allocation quantum this counter can misreport.
        const int Calls = 20_000;
        var value = N("12345");
        var canonical = DisplayOptions.Canonical(int.MaxValue);
        var sink = new CappedWidthSink();
        sink.Reset(int.MaxValue);
        long lengths = 0;

        for (var warm = 0; warm < 2; warm++)
        {
            ValueTextRenderer.AppendAtom(value, canonical, sink);
            lengths += ValueTextRenderer.AtomLength(value, canonical);
            sink.Append(ValueTextRenderer.FormatAtom(value, canonical));
        }

        var before = GC.GetAllocatedBytesForCurrentThread();
        for (var i = 0; i < Calls; i++)
            ValueTextRenderer.AppendAtom(value, canonical, sink);
        var written = GC.GetAllocatedBytesForCurrentThread() - before;

        before = GC.GetAllocatedBytesForCurrentThread();
        for (var i = 0; i < Calls; i++)
            lengths += ValueTextRenderer.AtomLength(value, canonical);
        var measured = GC.GetAllocatedBytesForCurrentThread() - before;

        before = GC.GetAllocatedBytesForCurrentThread();
        for (var i = 0; i < Calls; i++)
            sink.Append(ValueTextRenderer.FormatAtom(value, canonical));
        var viaText = GC.GetAllocatedBytesForCurrentThread() - before;

        Assert.Equal((Calls + 2L) * 5, lengths);
        var savedAtLeast = Calls * 16L;
        Assert.True(written <= viaText - savedAtLeast, $"AppendAtom allocated {written} bytes; via text {viaText}");
        Assert.True(measured <= viaText - savedAtLeast, $"AtomLength allocated {measured} bytes; via text {viaText}");
    }

    [Fact]
    public void OversizedCanonicalNumbers_DoNotPayForFormattingTwice()
    {
        const int Calls = 2_000;
        var value = N("1e-6176");
        var canonical = DisplayOptions.Canonical(int.MaxValue);
        var sink = new CappedWidthSink();
        sink.Reset(int.MaxValue);
        long lengths = 0;
        using var calls = new PoolQuietCalls(maxRepeated: Calls);
        for (var warm = 0; warm < 2; warm++)
        {
            ValueTextRenderer.AppendAtom(value, canonical, sink);
            lengths += ValueTextRenderer.AtomLength(value, canonical);
            sink.Append(ValueTextRenderer.FormatAtom(value, canonical));
        }

        // Formatting these 6,178 characters rents eight buffers from the shared pool on every path, char[64]
        // through char[8192]. A gen-2 collection under high memory pressure empties the thread's pooled buffers,
        // and the next call allocates them again: up to 32,832 bytes per collection, less whatever the pool's
        // shared stacks still supply. Such collections come in bursts when other tests force them, so no allowance
        // separates the refills from the cost under test: on 2026-12-03 the AtomLength pass read 105,120 bytes more
        // than the text pass, which four refills reproduce exactly, and four whole refills are 131,328 bytes. Each
        // pass therefore sums 2,000 calls during which the pool allocated nothing on this thread, and repeats every
        // other call.
        long written = 0, measured = 0, viaText = 0;
        for (var counted = 0; counted < Calls;)
        {
            calls.Begin();
            ValueTextRenderer.AppendAtom(value, canonical, sink);
            if (calls.End(ref written))
                counted++;
        }

        for (var counted = 0; counted < Calls;)
        {
            calls.Begin();
            var length = ValueTextRenderer.AtomLength(value, canonical);
            if (!calls.End(ref measured))
                continue;
            lengths += length;
            counted++;
        }

        for (var counted = 0; counted < Calls;)
        {
            calls.Begin();
            sink.Append(ValueTextRenderer.FormatAtom(value, canonical));
            if (calls.End(ref viaText))
                counted++;
        }

        output.WriteLine($"{RuntimeInformation.FrameworkDescription}: bytes in {Calls} calls: AppendAtom {written}, AtomLength {measured}, via text {viaText}; calls repeated after a pool allocation: {calls.Repeated}");

        Assert.Equal((Calls + 2L) * 6_178, lengths);

        // Rebuilding "6176" and "F6176" on fallback costs 64 bytes per call, or 128,000 bytes here, and the
        // allowance is half of that. It still has to absorb the in-process counter, which can add up to ~8 KiB to
        // a pass for each background collection that runs during it. Seven fit on either side:
        // 7 * 8,192 < 64,000 < 128,000 - 7 * 8,192.
        var allowance = Calls * 32L;
        Assert.True(written <= viaText + allowance, $"AppendAtom allocated {written} bytes; via text {viaText}; allowance {allowance}; calls repeated after a pool allocation: {calls.Repeated}");
        Assert.True(measured <= viaText + allowance, $"AtomLength allocated {measured} bytes; via text {viaText}; allowance {allowance}; calls repeated after a pool allocation: {calls.Repeated}");

        // A failed TryFormat writes the whole number into pooled buffers and can leave the byte totals unchanged.
        // Count rents after the byte passes. FormatAtom provides the one-format baseline on the same runtime.
        const int WorkCalls = 100;
        int writtenRents, measuredRents, viaTextRents;
        long workLengths = 0;
        using (calls.CountRents())
        {
            // One call of each path warms the rent events before they are counted.
            ValueTextRenderer.AppendAtom(value, canonical, sink);
            workLengths += ValueTextRenderer.AtomLength(value, canonical);
            sink.Append(ValueTextRenderer.FormatAtom(value, canonical));

            var rents = calls.Rents;
            for (var i = 0; i < WorkCalls; i++)
                ValueTextRenderer.AppendAtom(value, canonical, sink);
            writtenRents = calls.Rents - rents;

            rents = calls.Rents;
            for (var i = 0; i < WorkCalls; i++)
                workLengths += ValueTextRenderer.AtomLength(value, canonical);
            measuredRents = calls.Rents - rents;

            rents = calls.Rents;
            for (var i = 0; i < WorkCalls; i++)
                sink.Append(ValueTextRenderer.FormatAtom(value, canonical));
            viaTextRents = calls.Rents - rents;
        }

        output.WriteLine($"Pool rents in {WorkCalls} calls: AppendAtom {writtenRents}, AtomLength {measuredRents}, via text {viaTextRents}");
        Assert.Equal((WorkCalls + 1L) * 6_178, workLengths);
        Assert.True(viaTextRents >= WorkCalls, $"Formatting the text rented {viaTextRents} pooled arrays in {WorkCalls} calls, so rents no longer show the formatting work");
        Assert.True(writtenRents <= viaTextRents, $"AppendAtom rented {writtenRents} pooled arrays in {WorkCalls} calls; via text {viaTextRents}; bytes in {Calls} calls: {written}, via text {viaText}");
        Assert.True(measuredRents <= viaTextRents, $"AtomLength rented {measuredRents} pooled arrays in {WorkCalls} calls; via text {viaTextRents}; bytes in {Calls} calls: {measured}, via text {viaText}");
    }

    /// <summary>
    /// Sums the bytes the current thread allocates in calls during which no shared <c>ArrayPool</c> allocated a
    /// buffer on this thread. The pool raises its BufferAllocated event synchronously on the renting thread, so a
    /// call between <see cref="Begin"/> and <see cref="End"/> that had to replace a pooled buffer is known exactly:
    /// its bytes are left out and the caller makes it again. A workload that makes the pool allocate on every call
    /// never completes its count and fails at <paramref name="maxRepeated"/> repeated calls. Within
    /// <see cref="CountRents"/> it also counts the rents made on this thread (<see cref="Rents"/>). One instance serves
    /// one thread.
    /// </summary>
    private sealed class PoolQuietCalls(int maxRepeated) : EventListener
    {
        [ThreadStatic] private static int t_poolAllocations;
        [ThreadStatic] private static int t_poolRents;
        private EventSource? _poolEvents;
        private int _poolAllocationsBefore;
        private long _allocatedBefore;

        /// <summary>The calls left out so far.</summary>
        internal int Repeated { get; private set; }

        /// <summary>The rents this thread has made within <see cref="CountRents"/>.</summary>
        internal int Rents => t_poolRents;

        private EventSource PoolEvents
            => _poolEvents ?? throw new InvalidOperationException("The listener never saw the shared pools' event source.");

        internal void Begin()
        {
            _poolAllocationsBefore = t_poolAllocations;
            _allocatedBefore = GC.GetAllocatedBytesForCurrentThread();
        }

        /// <summary>Adds the call's bytes to <paramref name="total"/>, unless the pool allocated during the call.</summary>
        internal bool End(ref long total)
        {
            var allocated = GC.GetAllocatedBytesForCurrentThread() - _allocatedBefore;
            if (t_poolAllocations == _poolAllocationsBefore)
            {
                total += allocated;
                return true;
            }

            Repeated++;
            if (Repeated > maxRepeated)
                Assert.Fail($"The shared pool allocated a buffer during {Repeated} calls, more than the {maxRepeated} this measurement repeats.");
            return false;
        }

        /// <summary>
        /// Counts this thread's rents until the returned scope ends. The pool raises BufferRented synchronously on the
        /// renting thread for every rent, but only at the Verbose level, and while any listener asks for that level the
        /// runtime builds an event for every rent and return on every thread of the process, allocating on that thread
        /// (on .NET 11.0.0, 464 bytes for a rent and its return). Keep the scope short and out of byte measurements.
        /// </summary>
        internal RentCountScope CountRents()
        {
            EnableEvents(PoolEvents, EventLevel.Verbose);
            return new RentCountScope(this);
        }

        protected override void OnEventSourceCreated(EventSource eventSource)
        {
            if (eventSource.Name == "System.Buffers.ArrayPoolEventSource")
            {
                _poolEvents = eventSource;
                EnableEvents(eventSource, EventLevel.Informational);
            }
        }

        protected override void OnEventWritten(EventWrittenEventArgs eventData)
        {
            if (eventData.EventName == "BufferAllocated")
                t_poolAllocations++;
            else if (eventData.EventName == "BufferRented")
                t_poolRents++;
        }

        /// <summary>Returns the listener from <see cref="CountRents"/> to the allocation events alone.</summary>
        internal readonly struct RentCountScope(PoolQuietCalls calls) : IDisposable
        {
            // Lowering the level with EnableEvents would leave the runtime building the rent events for every thread:
            // it narrows the events it builds only when a listener disables them.
            public void Dispose()
            {
                calls.DisableEvents(calls.PoolEvents);
                calls.EnableEvents(calls.PoolEvents, EventLevel.Informational);
            }
        }
    }

    [Fact]
    public void DiagnosticSink_CutsAStackWrittenNumberAtTheBudget()
    {
        var sink = new BoundedDiagnosticSink(3);
        ValueTextRenderer.AppendValue(
            new Result.Atom(12345),
            DisplayOptions.Canonical(int.MaxValue),
            QuotedDiagnosticStringPolicy.Instance,
            sink);

        Assert.True(sink.Truncated);
        Assert.Equal("123" + DiagnosticValueRenderer.TruncationMarker, sink.Finish());
    }

    [Fact]
    public void DisplayWriter_ChargesEveryOverloadThroughOneLimit()
    {
        var writer = new BoundedDisplayWriter(6);
        Assert.True(writer.Append("ab"));
        Assert.True(writer.Append("cd".AsSpan()));
        Assert.True(writer.Append('e', 1));
        Assert.False(writer.Append("fg"));
        Assert.True(writer.LimitExceeded);

        // A refusal holds for every overload, even an append that would fit.
        Assert.False(writer.Append(string.Empty));
        Assert.False(writer.Append("f".AsSpan()));
        Assert.False(writer.Append('f', 0));
        Assert.Equal("abcde", writer.ToString());

        // Rewinding clears the refusal; an append exactly filling the limit is accepted.
        writer.RewindTo(4);
        Assert.False(writer.LimitExceeded);
        Assert.True(writer.Append("ef".AsSpan()));
        Assert.Equal(6, writer.Checkpoint);
        Assert.False(writer.Append('g', 1));
        Assert.Equal("abcdef", writer.ToString());
    }

    [Fact]
    public void ValueWalk_FlatNestedAndStoppedProbes_KeepTheirText()
    {
        var canonical = DisplayOptions.Canonical(int.MaxValue);
        Result flat = new Result.ListValue([new Result.Atom(1), new Result.Str("a b"), new Result.Bool(true)]);
        Result nested = new Result.ListValue(
        [
            new Result.Atom(1),
            new Result.SequenceValue([new Result.Atom(2), new Result.ListValue([new Result.Atom(3), new Result.SequenceValue([])])]),
            new Result.Atom(4),
        ]);

        Assert.Equal("[1, a b, true]", Render(flat));
        Assert.Equal("[1, (2, [3, ()]), 4]", Render(nested));

        // A width probe that stops inside a nested child, or exactly at a closer, reports
        // "does not fit" without completing the walk.
        var measure = new CappedWidthSink();
        foreach (var cap in new[] { 0, 1, 5, 9, 18 })
        {
            measure.Reset(cap);
            Assert.False(ValueTextRenderer.AppendValue(nested, canonical, RawStringTextPolicy.Instance, measure));
        }

        measure.Reset("[1, (2, [3, ()]), 4]".Length);
        Assert.True(ValueTextRenderer.AppendValue(nested, canonical, RawStringTextPolicy.Instance, measure));

        string Render(Result value)
        {
            var writer = new BoundedDisplayWriter(int.MaxValue);
            Assert.True(ValueTextRenderer.AppendValue(value, canonical, RawStringTextPolicy.Instance, writer));
            return writer.ToString();
        }
    }

    [Fact]
    public void LongAndShortNumbers_RenderIdenticallyThroughEveryFormatter()
    {
        var big = "1" + new string('0', 70);
        var negativeTiny = "-0." + new string('0', 79) + "1";
        Result value = new Result.ListValue(
        [
            new Result.Atom(N("1e70")),
            new Result.Atom(7),
            new Result.SequenceValue([new Result.Atom(N("-1e-80")), new Result.Atom(N("2.50"))]),
        ]);
        var success = SuccessOf(value);

        var exact = $"[{big}, 7, ({negativeTiny}, 2.50)]";
        Assert.Equal(exact, success.ToDisplayString());
        Assert.Equal(exact, OutputFormatters.Exact.Format(success));

        // Readable and concise lay the list out vertically: it is wider than the line.
        var options = new OutputFormattingOptions { NewLine = "\n" };
        var vertical = $"[\n  {big},\n  7,\n  ({negativeTiny}, 2.50)\n]";
        Assert.Equal(vertical, OutputFormatters.Readable.Format(success, options));
        Assert.Equal(vertical, OutputFormatters.Concise.Format(success, options));
    }

    [Theory]
    [InlineData("1e64", "7")]
    [InlineData("12345", "678")]
    public void ConciseSpaceJoin_FitsTheMeasuredNumbersExactly(string first, string second)
    {
        // The space-joined root line is chosen only when the rendered numbers and the one
        // separator fit the preferred width, so the measured lengths of the buffer-written and
        // the fallback numbers decide the layout at the exact boundary.
        var firstText = ValueTextRenderer.FormatNumberInvariant(N(first));
        var secondText = ValueTextRenderer.FormatNumberInvariant(N(second));
        var success = SuccessOf(new Result.SequenceValue([new Result.Atom(N(first)), new Result.Atom(N(second))]));
        var lineWidth = firstText.Length + 1 + secondText.Length;

        Assert.Equal(
            $"{firstText} {secondText}",
            OutputFormatters.Concise.Format(success, new OutputFormattingOptions { NewLine = "\n", PreferredLineWidth = lineWidth }));
        Assert.Equal(
            $"{firstText}\n{secondText}",
            OutputFormatters.Concise.Format(success, new OutputFormattingOptions { NewLine = "\n", PreferredLineWidth = lineWidth - 1 }));
    }

    [Fact]
    public void LargeNumericRows_OverflowExactlyAtTheLimit()
    {
        // 2,000 rows of canonical numbers: the rendering at its exact length completes, one
        // code unit less returns the bounded overflow response for every formatter.
        var items = new Result[2_000];
        for (var i = 0; i < items.Length; i++)
            items[i] = new Result.Atom(N(i % 2 == 0 ? (i * 7).ToString(CultureInfo.InvariantCulture) : "0.0" + i.ToString(CultureInfo.InvariantCulture)));

        var success = SuccessOf(new Result.SequenceValue(items), emittedCount: items.Length);
        var expected = string.Join(Environment.NewLine, items.Select(item => ValueTextRenderer.FormatNumberInvariant(((Result.Atom)item).Value)));
        Assert.Equal(expected, success.ToDisplayString());

        foreach (var formatter in OutputFormatters.All)
        {
            var options = new OutputFormattingOptions { RootOutputSpacing = 0 };
            var full = formatter.RenderDisplay(success, options);
            Assert.False(full.LimitExceeded);
            Assert.Equal(expected, full.Text);

            var exactFit = formatter.RenderDisplay(success, new OutputFormattingOptions { RootOutputSpacing = 0, MaxDisplayLength = expected.Length });
            Assert.False(exactFit.LimitExceeded);
            Assert.Equal(expected, exactFit.Text);

            var oneShort = formatter.RenderDisplay(success, new OutputFormattingOptions { RootOutputSpacing = 0, MaxDisplayLength = expected.Length - 1 });
            Assert.True(oneShort.LimitExceeded);
            Assert.Equal(oneShort.LimitError.Message, oneShort.Text);
        }
    }
}
