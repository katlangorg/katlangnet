using System.Numerics;
using KatLang.Formatting;

namespace KatLang.Tests.Hosting;

/// <summary>
/// THE HOST-ATOM PROJECTION IS A REQUEST (Constitution Q-40, first half; RUN-03, RUN-06).
/// A successful structured evaluation stays a <see cref="RunResult.Success"/> whatever the size
/// of its flattened value: <c>KatLangEngine.Run</c> and <c>RunAsync</c> build no flat numeric
/// list. A host asks for one with <see cref="RunResult.Success.TryGetHostAtoms"/>, and only that
/// request can be refused on the run's effective <see cref="EvaluationLimits.MaxCollectionItems"/>.
/// <para>Pinned here: the order and multiplicity of the projection, the exact bound and the first
/// excess item, the atomless value, the originating run's limit on every copy, that nothing is
/// evaluated again (a counting host operation), the caller's cancellation token during the walk
/// and at its end, the source-to-atoms conveniences' request under the run's evaluation token
/// (placed after the run by the operation observer's hook), that no record member or
/// presentation surface requests the projection, and that display settings and display limits
/// keep their own outcomes. The large default-limit reproducer and its source-to-atoms
/// conveniences are in <c>CollectionMaterializationLimitsTests</c>; the collector's shared-graph
/// work bound is in <c>AtomViewSharedValueGraphTests</c>; a consumer's view is in the non-friend
/// project (<c>HostAtomProjectionPublicContractTests</c>); the CLI, which prints the reproducer
/// whole and requests no atoms, is pinned in <c>HostAtomProjectionCliTests</c>.</para>
/// </summary>
public class HostAtomProjectionTests
{
    public enum Route
    {
        /// <summary><c>KatLangEngine.Run</c>.</summary>
        Sync,

        /// <summary><c>KatLangEngine.RunAsync</c> over a sync-only configuration.</summary>
        AsyncEntry,

        /// <summary><c>KatLangEngine.RunAsync</c> through the async twin path (an asynchronous host operation is configured).</summary>
        AsyncTwin,
    }

    public static TheoryData<Route> Routes => new() { Route.Sync, Route.AsyncEntry, Route.AsyncTwin };

    private static EvaluationLimits Items(int max) => new() { MaxCollectionItems = max };

    private static readonly HostOperations TwinOperations = HostOperations.Create(
        HostOperation.CreateAsync("Later", static (_, _) => new ValueTask<Result>(new Result.Atom(0))));

    private static async Task<RunResult> RunAsync(string source, Route route, EvaluationLimits? limits = null)
    {
        var options = new RunOptions
        {
            EvaluationLimits = limits,
            HostOperations = route == Route.AsyncTwin ? TwinOperations : null,
        };
        return route == Route.Sync
            ? KatLangEngine.Run(source, options)
            : await KatLangEngine.RunAsync(source, options);
    }

    private static async Task<RunResult.Success> SuccessAsync(string source, Route route, EvaluationLimits? limits = null)
        => Assert.IsType<RunResult.Success>(await RunAsync(source, route, limits));

    private static RunResult.Success Success(string source, EvaluationLimits? limits = null)
        => Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, new RunOptions { EvaluationLimits = limits }));

    private static void AssertRefusal(KatLangError? refusal, int limit)
    {
        Assert.NotNull(refusal);
        Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, refusal.Code);
        Assert.True(refusal.IsResourceLimit);
        Assert.Null(refusal.Span);
        Assert.Equal(
            "while projecting the result to host atoms (RunResult.Success.TryGetHostAtoms): "
            + $"Collection size limit of {limit} items was exceeded; requested {limit + 1L} items",
            refusal.Message);
        var frame = Assert.IsType<EvalError.WithContext>(refusal.Source);
        Assert.Equal(KatLangEngine.HostAtomProjectionContext, frame.Context);
        var inner = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(frame.Inner);
        Assert.Equal(limit, inner.Limit);
        Assert.Equal(limit + 1L, inner.Requested);
    }

    // ── Order, multiplicity and the exact bound ──────────────────────────────

    /// <summary>
    /// Five output rows over one shared list <c>P</c>: numbers, a string, a Boolean and a
    /// sequence. No collection the program builds has more than five item slots, while the flat
    /// numeric projection has eight entries: <c>P</c> contributes <c>1, 2, 3</c> at each of its
    /// two occurrences.
    /// </summary>
    private const string Mixed = "P = [1, 'a', true, (2, 3)]\nP, [P, 4], 'z', (), 5";

    private static readonly Decimal128[] MixedAtoms = [1, 2, 3, 1, 2, 3, 4, 5];

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task MixedNestedValue_ProjectsItsNumbersInOrder_WithEveryRepetition(Route route)
    {
        var success = await SuccessAsync(Mixed, route);

        Assert.True(success.TryGetHostAtoms(out var atoms, out var refusal));
        Assert.Null(refusal);
        Assert.Equal(MixedAtoms, atoms);

        // The structured value is what the host keeps reading: five rows, the strings and the
        // Boolean included, and the two occurrences of P are one value.
        Assert.Equal(5, success.OutputRows.Count);
        Assert.Equal("z", Assert.IsType<Result.Str>(success.OutputRows[2]).Value);
        var shared = Assert.IsType<Result.ListValue>(success.OutputRows[0]);
        Assert.Same(shared, Assert.IsType<Result.ListValue>(success.OutputRows[1]).Items[0]);
        Assert.Equal(new Result.Bool(true), shared.Items[2]);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ExactlyTheLimit_Succeeds_AndOneOver_IsRefused_WithoutAPartialList(Route route)
    {
        var atLimit = await SuccessAsync(Mixed, route, Items(MixedAtoms.Length));
        Assert.True(atLimit.TryGetHostAtoms(out var atoms, out var none));
        Assert.Null(none);
        Assert.Equal(MixedAtoms, atoms);

        foreach (var limit in new[] { MixedAtoms.Length - 1, 5 })
        {
            var over = await SuccessAsync(Mixed, route, Items(limit));
            Assert.False(over.TryGetHostAtoms(out var partial, out var refusal));
            Assert.Null(partial);
            AssertRefusal(refusal, limit);

            // The success is the one the fitting run returned: same value, same rows, same text.
            Assert.Equal(atLimit.Value, over.Value, Result.ValueComparer);
            Assert.Equal(atLimit.OutputRowCounts, over.OutputRowCounts);
            Assert.Equal(atLimit.ToDisplayString(), over.ToDisplayString());
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task ValueWithoutNumbers_ProjectsToAnEmptyList(Route route)
    {
        foreach (var source in new[] { "'a', true, [(), ['b', false]]", "()", "[]", "'only text'", "false" })
        {
            var success = await SuccessAsync(source, route, Items(3));

            Assert.True(success.TryGetHostAtoms(out var atoms, out var refusal));
            Assert.Null(refusal);
            Assert.NotNull(atoms);
            Assert.Empty(atoms);
        }
    }

    [Fact]
    public void EachRequest_ReturnsItsOwnCompleteReadOnlyList()
    {
        var success = Success(Mixed);

        Assert.True(success.TryGetHostAtoms(out var first, out _));
        Assert.True(success.TryGetHostAtoms(out var second, out _));

        Assert.Equal(first, second);
        Assert.NotSame(first, second);
        var writable = Assert.IsAssignableFrom<IList<Decimal128>>(first);
        Assert.True(writable.IsReadOnly);
        Assert.Throws<NotSupportedException>(() => writable[0] = 99);
        Assert.False(first is Decimal128[]);
        Assert.False(first is List<Decimal128>);
        Assert.Equal(MixedAtoms, first);
    }

    // ── The bound is the originating run's ───────────────────────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task Request_UsesTheEffectiveLimitOfTheRunThatProducedTheResult(Route route)
    {
        // Four numbers in two lists of two: no built collection exceeds three item slots.
        const string source = "[1, 2], [3, 4]";

        var defaults = await SuccessAsync(source, route);
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, defaults.HostAtomLimit);
        Assert.True(defaults.TryGetHostAtoms(out var atoms, out _));
        Assert.Equal([1m, 2m, 3m, 4m], atoms);

        // A lower limit the host configured for the run also bounds the projection of its result.
        var lowered = await SuccessAsync(source, route, Items(3));
        Assert.Equal(3, lowered.HostAtomLimit);
        Assert.False(lowered.TryGetHostAtoms(out _, out var refusal));
        AssertRefusal(refusal, 3);

        // A request above the supported ceiling is clamped for the projection as for the run.
        var raised = await SuccessAsync(source, route, Items(int.MaxValue));
        Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, raised.HostAtomLimit);
        Assert.True(raised.TryGetHostAtoms(out _, out _));

        // Two results of one program keep their own bounds.
        Assert.True(defaults.TryGetHostAtoms(out _, out _));
        Assert.False(lowered.TryGetHostAtoms(out _, out _));
    }

    [Fact]
    public void Copies_KeepTheBound_TheOutputRowMetadata_AndTheSharedValue()
    {
        var success = Success("MinDecimalPlaces = 1\n[1, 2], [3, 4]", Items(3));

        var copy = success with { };
        var reapplied = Assert.IsType<RunResult.Success>(success.WithHostDecimalPlaces(null, 2));
        var observed = success with { PropertyObservations = PropertyObservations.Empty };

        foreach (var other in new[] { copy, reapplied, observed })
        {
            Assert.NotSame(success, other);
            Assert.Same(success.Value, other.Value);
            Assert.Same(success.Root, other.Root);
            Assert.Equal(3, other.HostAtomLimit);
            Assert.Same(success.OutputRowCounts, other.OutputRowCounts);
            Assert.Equal(success.EmittedCount, other.EmittedCount);
            Assert.False(other.TryGetHostAtoms(out var atoms, out var refusal));
            Assert.Null(atoms);
            AssertRefusal(refusal, 3);
        }

        Assert.Equal(success, copy);
        Assert.Equal(success.GetHashCode(), copy.GetHashCode());
        Assert.Equal(success, observed);
        // The host settings are display configuration, and so part of the identity.
        Assert.NotEqual(success, reapplied);
    }

    [Fact]
    public void Success_StoresNoNumericList_AndDeconstructsToTheStructuredPair()
    {
        const System.Reflection.BindingFlags everyInstance =
            System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public
            | System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.DeclaredOnly;

        // No field of the record can hold a flat numeric list, so nothing can build one eagerly
        // and nothing can read one by equality, hashing or printing.
        Assert.DoesNotContain(
            typeof(RunResult.Success).GetFields(everyInstance),
            static field => typeof(IEnumerable<Decimal128>).IsAssignableFrom(field.FieldType));
        Assert.Null(typeof(RunResult.Success).GetProperty("Atoms"));

        var deconstruct = Assert.Single(typeof(RunResult.Success).GetMethods(), static method => method.Name == "Deconstruct");
        Assert.Equal(2, deconstruct.GetParameters().Length);

        var success = Success(Mixed);
        var (root, value) = success;
        Assert.Same(success.Root, root);
        Assert.Same(success.Value, value);
    }

    // ── Nothing is evaluated again ───────────────────────────────────────────

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task HostOperation_RunsOnce_AcrossEvaluationAndRepeatedProjections(bool asynchronous)
    {
        var calls = 0;
        Result Touch()
        {
            calls++;
            return new Result.Atom(7);
        }

        var operations = HostOperations.Create(asynchronous
            ? HostOperation.CreateAsync("Touch", (_, _) => new ValueTask<Result>(Touch()))
            : HostOperation.Create("Touch", (_, _) => Touch()));
        const string source = "[Touch(), 2], 7";

        async Task<RunResult> RunOnce(EvaluationLimits? limits)
        {
            var options = new RunOptions { HostOperations = operations, EvaluationLimits = limits };
            return asynchronous ? await KatLangEngine.RunAsync(source, options) : KatLangEngine.Run(source, options);
        }

        var success = Assert.IsType<RunResult.Success>(await RunOnce(limits: null));
        Assert.Equal(1, calls);

        for (var request = 0; request < 3; request++)
        {
            Assert.True(success.TryGetHostAtoms(out var atoms, out _));
            Assert.Equal([7m, 2m, 7m], atoms);
        }

        var reapplied = Assert.IsType<RunResult.Success>(success.WithHostDecimalPlaces(null, 1));
        Assert.True(reapplied.TryGetHostAtoms(out var reappliedAtoms, out _));
        Assert.Equal([7m, 2m, 7m], reappliedAtoms);
        Assert.Equal("[7, 2]" + Environment.NewLine + "7", success.ToDisplayString());
        Assert.Equal(1, calls);

        // A refused request repeats no effect either: the run evaluated once, and asking again
        // only walks the completed value.
        var refused = Assert.IsType<RunResult.Success>(await RunOnce(Items(2)));
        Assert.Equal(2, calls);
        for (var request = 0; request < 3; request++)
        {
            Assert.False(refused.TryGetHostAtoms(out _, out var refusal));
            AssertRefusal(refusal, 2);
        }

        Assert.Equal(2, calls);
        Assert.Equal(new Result.Atom(7), Assert.IsType<Result.ListValue>(refused.OutputRows[0]).Items[0]);

        // Each source-to-atoms convenience evaluates the source once, then projects once — also
        // when that one projection is refused.
        var fitting = new RunOptions { HostOperations = operations };
        var tight = new RunOptions { HostOperations = operations, EvaluationLimits = Items(2) };
        if (asynchronous)
        {
            Assert.Equal([7m, 2m, 7m], await KatLangEngine.EvaluateToAtomsAsync(source, fitting));
            Assert.Equal(3, calls);
            var thrown = await Assert.ThrowsAsync<KatLangException>(() => KatLangEngine.EvaluateToAtomsAsync(source, tight));
            AssertRefusal(Assert.Single(thrown.Errors), 2);
        }
        else
        {
            Assert.Equal([7m, 2m, 7m], KatLangEngine.EvaluateToAtoms(source, fitting));
            Assert.Equal(3, calls);
            var thrown = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(source, tight));
            AssertRefusal(Assert.Single(thrown.Errors), 2);
        }

        Assert.Equal(4, calls);
    }

    // ── Cancellation of a request ────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task CancelledRequest_ThrowsWithTheCallersToken_AndALaterRequestSucceeds(Route route)
    {
        // Three slot reads: no checkpoint inside the walk, so the token is observed at its end.
        var success = await SuccessAsync("1, [2, 3]", route);
        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();

        var thrown = Assert.Throws<OperationCanceledException>(
            () => { success.TryGetHostAtoms(out _, out _, cancelled.Token); });
        Assert.Equal(cancelled.Token, thrown.CancellationToken);

        // The cancelled request left the success as it was: a fresh token, and no token, both work.
        using var live = new CancellationTokenSource();
        Assert.True(success.TryGetHostAtoms(out var atoms, out var refusal, live.Token));
        Assert.Null(refusal);
        Assert.Equal([1m, 2m, 3m], atoms);
        Assert.True(success.TryGetHostAtoms(out atoms, out _));
        Assert.Equal([1m, 2m, 3m], atoms);
        Assert.Equal("1" + Environment.NewLine + "[2, 3]", success.ToDisplayString());

        // Cancelling a token after its request completed changes nothing that was returned.
        live.Cancel();
        Assert.Equal([1m, 2m, 3m], atoms);
    }

    [Fact]
    public void CancelledRequest_WinsOverARefusal_AndTheRefusalIsStillThereAfterwards()
    {
        var success = Success("[1, 2], [3, 4]", Items(3));
        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();

        var thrown = Assert.Throws<OperationCanceledException>(
            () => { success.TryGetHostAtoms(out _, out _, cancelled.Token); });
        Assert.Equal(cancelled.Token, thrown.CancellationToken);

        Assert.False(success.TryGetHostAtoms(out var atoms, out var refusal, CancellationToken.None));
        Assert.Null(atoms);
        AssertRefusal(refusal, 3);
    }

    [Fact]
    public void CancelledRequest_StopsDuringTheWalk_NotOnlyAtItsEnd()
    {
        // One list of 90,000 numbers. A request that observed its token only when the walk
        // completed would first build the whole list (90,000 sixteen-byte entries); observed
        // during the walk, it stops at the first checkpoint, 256 slot reads in.
        var success = Success("range(1, 90000)");
        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();

        void RequestCancelled()
        {
            var thrown = Assert.Throws<OperationCanceledException>(
                () => { success.TryGetHostAtoms(out _, out _, cancelled.Token); });
            Assert.Equal(cancelled.Token, thrown.CancellationToken);
        }

        int RequestComplete()
        {
            Assert.True(success.TryGetHostAtoms(out var atoms, out _));
            return atoms.Count;
        }

        // Warm both paths, then measure this thread's allocations; coarse bounds only.
        RequestCancelled();
        Assert.Equal(90_000, RequestComplete());

        var before = GC.GetAllocatedBytesForCurrentThread();
        RequestCancelled();
        var cancelledBytes = GC.GetAllocatedBytesForCurrentThread() - before;

        before = GC.GetAllocatedBytesForCurrentThread();
        Assert.Equal(90_000, RequestComplete());
        var completeBytes = GC.GetAllocatedBytesForCurrentThread() - before;

        Assert.True(completeBytes >= 90_000L * 16, $"A complete projection allocated only {completeBytes} bytes.");
        Assert.True(
            cancelledBytes < completeBytes / 10,
            $"A cancelled request allocated {cancelledBytes} bytes against {completeBytes} for a complete one: it built the list before stopping.");
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task SourceToAtomsConveniences_PropagateEvaluationCancellation_Unwrapped(bool asynchronous)
    {
        using var source = new CancellationTokenSource();
        var operations = HostOperations.Create(HostOperation.Create("Stop", (_, _) =>
        {
            source.Cancel();
            return new Result.Atom(1);
        }));
        var options = new RunOptions { HostOperations = operations, EvaluationCancellationToken = source.Token };

        // Ordinary cancellation is never a KatLangException and never a refusal.
        var thrown = asynchronous
            ? await Assert.ThrowsAsync<OperationCanceledException>(() => KatLangEngine.EvaluateToAtomsAsync("Stop(), 2", options))
            : Assert.Throws<OperationCanceledException>(() => { KatLangEngine.EvaluateToAtoms("Stop(), 2", options); });
        Assert.Equal(source.Token, thrown.CancellationToken);
    }

    public enum CancelledBeforeRequest
    {
        None,
        Evaluation,
        SourceProcessing,
    }

    public static TheoryData<Route, CancelledBeforeRequest, bool> ProjectionCases
    {
        get
        {
            var cases = new TheoryData<Route, CancelledBeforeRequest, bool>();
            foreach (var route in Enum.GetValues<Route>())
            foreach (var cancellation in Enum.GetValues<CancelledBeforeRequest>())
            {
                cases.Add(route, cancellation, false);
                cases.Add(route, cancellation, true);
            }

            return cases;
        }
    }

    [Theory]
    [MemberData(nameof(ProjectionCases))]
    public async Task SourceToAtomsConveniences_RequestUnderTheRunsEvaluationToken(
        Route route, CancelledBeforeRequest cancellation, bool exceedsLimit)
    {
        using var evaluation = new CancellationTokenSource();
        using var sourceProcessing = new CancellationTokenSource();
        var release = new TaskCompletionSource<Result>(TaskCreationOptions.RunContinuationsAsynchronously);
        var calls = 0;
        var requests = 0;
        var operation = route == Route.AsyncTwin
            ? HostOperation.CreateAsync("Touch", (_, _) =>
            {
                calls++;
                return new ValueTask<Result>(release.Task);
            })
            : HostOperation.Create("Touch", (_, _) =>
            {
                calls++;
                return new Result.Atom(7);
            });
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(operation),
            EvaluationLimits = exceedsLimit ? Items(2) : null,
            EvaluationCancellationToken = evaluation.Token,
            SourceProcessingCancellationToken = sourceProcessing.Token,
            TraversalObservations = new FrontEndTraversalObservations
            {
                BeforeHostAtomRequest = () =>
                {
                    Assert.Equal(1, calls);
                    requests++;
                    if (cancellation == CancelledBeforeRequest.Evaluation)
                        evaluation.Cancel();
                    else if (cancellation == CancelledBeforeRequest.SourceProcessing)
                        sourceProcessing.Cancel();
                },
            },
        };

        async Task<IReadOnlyList<Decimal128>> Project()
        {
            const string source = "[Touch(), 2], 7";
            if (route == Route.Sync)
                return KatLangEngine.EvaluateToAtoms(source, options);

            var pending = KatLangEngine.EvaluateToAtomsAsync(source, options);
            if (route == Route.AsyncTwin)
            {
                // Hold the host result until the convenience has returned an incomplete task.
                Assert.False(pending.IsCompleted);
                Assert.Equal(0, requests);
                release.SetResult(new Result.Atom(7));
            }
            else
            {
                Assert.True(pending.IsCompleted);
            }

            return await pending;
        }

        if (cancellation == CancelledBeforeRequest.Evaluation)
        {
            var thrown = await Assert.ThrowsAsync<OperationCanceledException>(Project);
            Assert.Equal(evaluation.Token, thrown.CancellationToken);
        }
        else if (exceedsLimit)
        {
            var thrown = await Assert.ThrowsAsync<KatLangException>(Project);
            AssertRefusal(Assert.Single(thrown.Errors), 2);
        }
        else
        {
            Assert.Equal([7m, 2m, 7m], await Project());
        }

        Assert.Equal(1, calls);
        Assert.Equal(1, requests);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task SourceToAtomsConveniences_FailedRunSkipsProjection(Route route)
    {
        var requests = 0;
        var options = new RunOptions
        {
            HostOperations = route == Route.AsyncTwin ? TwinOperations : null,
            TraversalObservations = new FrontEndTraversalObservations { BeforeHostAtomRequest = () => requests++ },
        };
        var failure = route == Route.Sync
            ? Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms("1 / 0", options))
            : await Assert.ThrowsAsync<KatLangException>(() => KatLangEngine.EvaluateToAtomsAsync("1 / 0", options));

        Assert.Equal(KatLangErrorCode.DivisionByZero, Assert.Single(failure.Errors).Code);
        Assert.Equal(0, requests);
    }

    // ── Record members and presentation never request the projection ─────────

    [Fact]
    public void RecordMembersAndRowInspection_DoNotWalkTheValue()
    {
        // The flattened value has 120,000 numbers: one request collects 100,000 of them before
        // it is refused. Equality, hashing, printing, copies, patterns and the row views must
        // not come anywhere near that work.
        var success = Success("L = range(1, 60000)\n[L, L]");
        var twin = success with { };

        long Members()
        {
            var checksum = 0L;
            checksum += success.Equals(twin) ? 1 : 0;
            checksum += success == twin ? 1 : 0;
            checksum += success.Equals((object)twin) ? 1 : 0;
            checksum += success.GetHashCode() == twin.GetHashCode() ? 1 : 0;
            checksum += success.ToString().Length > 0 ? 1 : 0;
            checksum += (success with { }).IsSuccess ? 1 : 0;
            checksum += success.WithHostDecimalPlaces(null, 2) is RunResult.Success ? 1 : 0;
            RunResult run = success;
            checksum += run is RunResult.Success(var root, var value) && root is not null && value is not null ? 1 : 0;
            var (deconstructedRoot, deconstructedValue) = success;
            checksum += deconstructedRoot is not null && deconstructedValue is not null ? 1 : 0;
            checksum += success.OutputRows.Count;
            checksum += success.OutputRowCounts.Count;
            return checksum;
        }

        long Request()
        {
            Assert.False(success.TryGetHostAtoms(out _, out var refusal));
            return refusal.Message.Length;
        }

        // Warm both paths, then measure this thread's allocations; coarse bounds only.
        Assert.Equal(11, Members());
        Assert.True(Request() > 0);

        var before = GC.GetAllocatedBytesForCurrentThread();
        Assert.Equal(11, Members());
        var memberBytes = GC.GetAllocatedBytesForCurrentThread() - before;

        before = GC.GetAllocatedBytesForCurrentThread();
        Assert.True(Request() > 0);
        var requestBytes = GC.GetAllocatedBytesForCurrentThread() - before;

        Assert.True(requestBytes >= 100_000L * 16, $"A refused request allocated only {requestBytes} bytes.");
        Assert.True(
            memberBytes < requestBytes / 10,
            $"The record members allocated {memberBytes} bytes against {requestBytes} for one projection request.");
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task FormattingAndRowInspection_AreIndependentOfTheProjectionBound(Route route)
    {
        const string source = "Price = 1.5\n[Price, 2], ['net', 3.25, 4]";
        var options = new OutputFormattingOptions { NewLine = "\n" };

        var open = await SuccessAsync(source, route);
        var tight = await SuccessAsync(source, route, Items(3));

        // Four numbers under a bound of three: the request is refused...
        Assert.False(tight.TryGetHostAtoms(out _, out var refusal));
        AssertRefusal(refusal, 3);
        Assert.True(open.TryGetHostAtoms(out var atoms, out _));
        Assert.Equal([1.5m, 2m, 3.25m, 4m], atoms);

        // ...and every presentation surface is exactly that of the run it fits.
        Assert.Equal(open.ToDisplayString(), tight.ToDisplayString());
        var rendering = tight.RenderDisplay();
        Assert.False(rendering.LimitExceeded);
        Assert.Equal("[1.5, 2]" + Environment.NewLine + "[net, 3.25, 4]", rendering.Text);
        foreach (var formatter in new[] { OutputFormatters.Exact, OutputFormatters.Readable, OutputFormatters.Concise })
            Assert.Equal(formatter.Format(open, options), formatter.Format(tight, options));
        Assert.Equal(open.OutputRowCounts, tight.OutputRowCounts);
        Assert.Equal(2, tight.OutputRows.Count);
        Assert.Equal(open.OutputRows, tight.OutputRows, Result.ValueComparer);
    }

    // ── Display limits and settings keep their own outcomes ──────────────────

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task DisplayLimit_AndProjectionBound_AreIndependentRefusals(Route route)
    {
        const string source = "[1, 2], [3, 4]";

        // A display limit refuses the rendering and nothing else.
        var narrow = await SuccessAsync(source, route, new EvaluationLimits { MaxDisplayLength = 3 });
        var rendering = narrow.RenderDisplay();
        Assert.True(rendering.LimitExceeded);
        Assert.Equal(KatLangErrorCode.DisplayLengthLimitExceeded, rendering.LimitError!.Code);
        Assert.True(narrow.TryGetHostAtoms(out var atoms, out _));
        Assert.Equal([1m, 2m, 3m, 4m], atoms);

        // A collection limit refuses the flat projection and nothing else.
        var tight = await SuccessAsync(source, route, Items(3));
        Assert.False(tight.RenderDisplay().LimitExceeded);
        Assert.False(tight.TryGetHostAtoms(out _, out var refusal));
        AssertRefusal(refusal, 3);

        // Both at once: two independent refusals on one success.
        var both = await SuccessAsync(source, route, new EvaluationLimits { MaxDisplayLength = 3, MaxCollectionItems = 3 });
        Assert.True(both.RenderDisplay().LimitExceeded);
        Assert.False(both.TryGetHostAtoms(out _, out refusal));
        AssertRefusal(refusal, 3);
        Assert.Equal(2, both.OutputRows.Count);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task InvalidDecimalPlacesSetting_StillFailsTheRun_WhateverTheProjectionWouldDo(Route route)
    {
        // The source setting is validated by the run as before; the projection that would be
        // refused under this bound is never reached, and never reported in its place.
        foreach (var source in new[] { "MaxDecimalPlaces = -1\n[1, 2], [3, 4]", "MinDecimalPlaces = 5\nMaxDecimalPlaces = 3\n[1, 2], [3, 4]" })
        {
            var failure = Assert.IsType<RunResult.EvalFailure>(await RunAsync(source, route, Items(3)));
            var error = Assert.Single(failure.Errors);
            Assert.Equal(KatLangErrorCode.IllegalInEval, error.Code);
            Assert.NotNull(error.Span);
            Assert.DoesNotContain("host atoms", error.Message, StringComparison.Ordinal);
        }

        var options = new RunOptions { EvaluationLimits = Items(3) };
        var thrown = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms("MaxDecimalPlaces = -1\n[1, 2], [3, 4]", options));
        Assert.Equal(KatLangErrorCode.IllegalInEval, Assert.Single(thrown.Errors).Code);
    }

    [Fact]
    public void ConflictingHostSettings_FailTheReapplication_AndTheOriginalStillProjects()
    {
        var success = Success("MinDecimalPlaces = 4\n[1, 2], [3, 4]");

        var conflict = Assert.IsType<RunResult.EvalFailure>(success.WithHostDecimalPlaces(null, 2));
        Assert.Equal(KatLangErrorCode.IllegalInEval, Assert.Single(conflict.Errors).Code);

        Assert.True(success.TryGetHostAtoms(out var atoms, out _));
        Assert.Equal([1m, 2m, 3m, 4m], atoms);
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task PropertyObservations_AreAttached_ToASuccessWhoseProjectionIsRefused(Route route)
    {
        var options = new RunOptions
        {
            EvaluationLimits = Items(3),
            ObservePropertyValues = true,
            HostOperations = route == Route.AsyncTwin ? TwinOperations : null,
        };
        const string source = "L = [1, 2]\n[L, L], [L, L]";
        var run = route == Route.Sync ? KatLangEngine.Run(source, options) : await KatLangEngine.RunAsync(source, options);

        var success = Assert.IsType<RunResult.Success>(run);
        Assert.False(success.TryGetHostAtoms(out _, out var refusal));
        AssertRefusal(refusal, 3);
        var observation = Assert.Single(success.PropertyObservations!);
        Assert.Equal("L", observation.Name);
        Assert.Equal([1, 1], success.OutputRowCounts);
    }
}
