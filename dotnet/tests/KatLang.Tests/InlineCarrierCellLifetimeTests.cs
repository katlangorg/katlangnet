using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using Xunit.Abstractions;

namespace KatLang.Tests;

/// <summary>
/// THE BINDING CELL OF AN INLINE CARRIER (owner decision 2026-12-17, option (a)): a forwarding carrier written
/// inline over a runtime row, such as <c>{ Mk(5).Algorithm }</c>, is no property of its declaring scope, so it has
/// no exposure and the PLACE it is written in decides its cell's lifetime (<c>Evaluator.AliasCellIsExported</c>,
/// Lean <c>aliasCellIsExported</c>).
/// <list type="bullet">
///   <item>Where no actual call owns that place, the RUN owns one cell per written occurrence, as FWD-04 gives an
///   exported alias. Every use shares every receiver demand, whoever reads it and whichever use comes first, and the
///   row starts with nothing inherited from its first reader (PROP-08).</item>
///   <item>Where a call owns the place, the row and structural member reads share that call's bindings
///   for both named and inline carriers (FWD-04, Option B, 2026-12-18).</item>
///   <item>A loaded module's root has one cell per module declaration per run (FWD-04, 2026-12-18).
///   See <see cref="ModuleIdentityTests"/> for canonical URLs and different readers.</item>
/// </list>
/// Before the decision the cell of a carrier that no call owns was keyed by the READER's binding context, so a
/// call through the carrier and a read of it ran the computed receiver once each.
/// <para>The source table runs on the six established routes (<see cref="SixRouteAgreement"/>: engine sync and async,
/// suspending async twin, generic, optimized, forced twin), on the ordinary and the planned invocation route
/// (<see cref="InvocationPlanTestSeam"/>). The host-built trees run synchronously and on the forced async twin. Lean: <c>KatLangArityLaws/RuntimeAlias.lean</c>
/// (<c>aliasBindingCellKey_inline_run_scoped</c>, <c>aliasBindingCellKey_inline_call_owned</c>,
/// <c>exported_row_ignores_reader_tiers</c>), <c>RuntimeAliasGuards.lean</c> § INLINE CARRIERS and the
/// <c>cache-inline-carrier-*</c> specification cases.</para>
/// </summary>
public sealed class InlineCarrierCellLifetimeTests(ITestOutputHelper output)
{
    // One evaluation of the receiver Mk(n) costs one tick and one call of its callee Only another, so the
    // last tick() of a program counts every execution of both.
    private const string Counted =
        "Capture(meta c) = c\nOnly(*xs) = tick() * 100\nMk(n) = if(tick() > 0, Capture(Only(n)), 0)\n";

    // The receiver takes no tick of its own, so the ticks count the calls of Only and the evaluations of a member.
    private const string QuietReceiver =
        "Capture(meta c) = c\nOnly(*xs) = tick() * 100\nMk(n) = if(n > 0, Capture(Only(n)), 0)\n";

    // trace(n) logs each evaluation of the receiver and nothing else; the callee's value is the constant 7.
    private const string Traced =
        "Capture(meta c) = c\nSeven(*xs) = 7\nMk(n) = if(trace(n) > 0, Capture(Seven(n)), 0)\n";

    private const string CallRead = "Both(f) = f(), f\n";
    private const string ReadCall = "Both(f) = f, f()\n";
    private const string TwoContexts = "Call(g) = g()\nTwo(f) = f(), Call(f)\n";

    // A receiver whose callee Z owns a cache entry, so a call through the carrier can establish it (PROP-06).
    private const string Publishing = "Z = tick() * 100\nMz(n) = if(tick() > 0, Capture(Z()), 0)\nCall(g) = g()\n";

    /// <summary>
    /// One program over <see cref="Counted"/>: the inline carrier, the bare link written in the same place, the named
    /// carrier where one declaration can stand for the written occurrences, the one required result and, where the
    /// decision changed it, the former result.
    /// </summary>
    public sealed record Row(string Id, string Inline, string Bare, string? Named, string Expected, string? Was = null)
    {
        public override string ToString() => Id;
    }

    private static readonly Row[] Table =
    [
        // ── No actual call owns the place: the six programs of the decision ──
        new("call, read",
            CallRead + "Both({ Mk(5).Algorithm }), tick()",
            CallRead + "Both(Mk(5).Algorithm), tick()",
            "B = { Mk(5).Algorithm }\n" + CallRead + "Both(B), tick()",
            "S[S[200, 200], 3]", Was: "S[S[200, 200], 4]"),
        new("read, call",
            ReadCall + "Both({ Mk(5).Algorithm }), tick()",
            ReadCall + "Both(Mk(5).Algorithm), tick()",
            "B = { Mk(5).Algorithm }\n" + ReadCall + "Both(B), tick()",
            "S[S[200, 300], 4]", Was: "S[S[200, 400], 5]"),
        new("calls from two contexts",
            TwoContexts + "Two({ Mk(5).Algorithm }), tick()",
            TwoContexts + "Two(Mk(5).Algorithm), tick()",
            "B = { Mk(5).Algorithm }\n" + TwoContexts + "Two(B), tick()",
            "S[S[200, 300], 4]", Was: "S[S[200, 400], 5]"),
        new("in a property's row, read",
            CallRead + "Use = Both({ Mk(5).Algorithm })\nUse, tick()",
            CallRead + "Use = Both(Mk(5).Algorithm)\nUse, tick()",
            "B = { Mk(5).Algorithm }\n" + CallRead + "Use = Both(B)\nUse, tick()",
            "S[S[200, 200], 3]", Was: "S[S[200, 200], 4]"),
        new("with a helper",
            CallRead + "Both({ Helper = 0\nMk(5).Algorithm }), tick()",
            CallRead + "Both(Mk(5).Algorithm), tick()",
            "B = { Helper = 0\nMk(5).Algorithm }\n" + CallRead + "Both(B), tick()",
            "S[S[200, 200], 3]", Was: "S[S[200, 200], 4]"),
        // Two written occurrences are two carriers, each with its own cell.
        new("two written occurrences",
            CallRead + "Both({ Mk(5).Algorithm }), Both({ Mk(5).Algorithm }), tick()",
            CallRead + "Both(Mk(5).Algorithm), Both(Mk(5).Algorithm), tick()",
            null,
            "S[S[200, 200], S[400, 200], 5]", Was: "S[S[200, 200], S[500, 200], 7]"),

        // ── An actual call owns the place: unchanged ──
        new("in a parameterized body",
            CallRead + "Use(k) = Both({ Mk(k).Algorithm })\nUse(5), tick()",
            CallRead + "Use(k) = Both(Mk(k).Algorithm)\nUse(5), tick()",
            CallRead + "Use(k) = { B = { Mk(k).Algorithm }\nBoth(B) }\nUse(5), tick()",
            "S[S[200, 200], 3]"),
        new("in a property's row, called",
            CallRead + "Use = Both({ Mk(5).Algorithm })\nUse(), tick()",
            CallRead + "Use = Both(Mk(5).Algorithm)\nUse(), tick()",
            CallRead + "Use = { B = { Mk(5).Algorithm }\nBoth(B) }\nUse(), tick()",
            "S[S[200, 200], 3]"),
        // Each owning call has its own cell: two receivers.
        new("in a parameterized body, called twice",
            CallRead + "Use(k) = Both({ Mk(k).Algorithm })\nUse(5), Use(5), tick()",
            CallRead + "Use(k) = Both(Mk(k).Algorithm)\nUse(5), Use(5), tick()",
            CallRead + "Use(k) = { B = { Mk(k).Algorithm }\nBoth(B) }\nUse(5), Use(5), tick()",
            "S[S[200, 200], S[400, 200], 5]"),

        // ── Publication: a call through a run-owned carrier establishes Z's empty entry, or leaves the one it finds.
        // The lookup of the target's binding and the call read one cell, whichever algorithm makes the call. ──
        Publication("publication, call, read", CallRead, "Both(X), Z, tick()", "S[S[200, 200], 200, 3]", "S[S[200, 200], 200, 4]"),
        Publication("publication, read, call", ReadCall, "Both(X), Z, tick()", "S[S[200, 300], 200, 4]", "S[S[200, 400], 200, 5]"),
        Publication("publication, call in another algorithm, read",
            "Both(f) = Call(f), f\n", "Both(X), Z, tick()", "S[S[200, 200], 200, 3]", "S[S[200, 200], 200, 4]"),
        Publication("publication, read, call in another algorithm",
            "Both(f) = f, Call(f)\n", "Both(X), Z, tick()", "S[S[200, 300], 200, 4]", "S[S[200, 400], 200, 5]"),
        Publication("publication, entry already established",
            CallRead, "Z, Both(X), Z, tick()", "S[100, S[300, 100], 100, 4]", "S[100, S[300, 100], 100, 5]"),
    ];

    private static Row Publication(string id, string both, string rows, string expected, string was)
        => new(id,
            Publishing + both + rows.Replace("X", "{ Mz(5).Algorithm }", StringComparison.Ordinal),
            Publishing + both + rows.Replace("X", "Mz(5).Algorithm", StringComparison.Ordinal),
            Publishing + both + "B = { Mz(5).Algorithm }\n" + rows.Replace("X", "B", StringComparison.Ordinal),
            expected, was);

    public static TheoryData<Row> Rows => new(Table);

    [Theory]
    [MemberData(nameof(Rows))]
    public async Task AnInlineCarrier_GivesTheBareLinksAndTheNamedCarriersOutcome_OnEveryRoute(Row row)
    {
        output.WriteLine($"{row.Id}: {row.Expected}{(row.Was is null ? "" : $" (was {row.Was})")}");
        string?[] forms = [row.Inline, row.Bare, row.Named];
        foreach (var source in forms.OfType<string>())
        {
            var outcome = await OnEveryRouteAsync(Counted + source);
            Assert.Equal("ok", outcome.Kind);
            Assert.Equal(row.Expected, outcome.Value);
        }
    }

    // ── Who reads first decides nothing ────────────────────────────────────────────────

    public static TheoryData<string> UseOrders
    {
        get
        {
            var orders = new TheoryData<string>();
            string[] uses = ["f()", "f", "Call(f)", "Read(f)"];
            foreach (var a in uses)
                foreach (var b in uses.Except([a]))
                    foreach (var c in uses.Except([a, b]))
                        orders.Add(string.Join(", ", (string[])[a, b, c, uses.Except([a, b, c]).Single()]));
            return orders;
        }
    }

    /// <summary>A call, a read, and a call and a read from another context: in all 24 orders the receiver runs once.</summary>
    [Theory]
    [MemberData(nameof(UseOrders))]
    public async Task EveryUseSharesOneReceiver_WhicheverComesFirst(string uses)
    {
        var outcome = await OnEveryRouteAsync(
            Traced + "Call(g) = g()\nRead(g) = g\nAll(f) = " + uses + "\nAll({ Mk(5).Algorithm })");
        Assert.Equal("ok", outcome.Kind);
        Assert.Equal("S[7, 7, 7, 7]", outcome.Value);
        Assert.Equal(["trace(5)"], outcome.HostCalls);
    }

    /// <summary>
    /// The row of a run-owned cell starts with nothing inherited from its first reader, and a member that the row and
    /// a later <c>f.Helper</c> both read has one entry, whichever comes first. <c>Helper</c> ticks once (1), the callee
    /// once per fresh evaluation (200), and the last <c>tick()</c> is 3.
    /// </summary>
    [Theory]
    // A bare read of a collecting-only algorithm is no call, so the run owns the carrier; formerly Helper ran twice.
    [InlineData("Coll(*xs)", "Coll", "count(xs) + tick()", "f, f.Helper", "S[S[200, 1], 3]")]
    [InlineData("Coll(*xs)", "Coll", "count(xs) + tick()", "f(), f.Helper", "S[S[200, 1], 3]")]
    [InlineData("Coll(*xs)", "Coll", "count(xs) + tick()", "f.Helper, f", "S[S[1, 200], 3]")]
    [InlineData("Coll(*xs)", "Coll", "count(xs) + tick()", "f.Helper, f()", "S[S[1, 200], 3]")]
    // A property-style read of a plain property: unchanged.
    [InlineData("Use", "Use", "tick()", "f, f.Helper", "S[S[200, 1], 3]")]
    [InlineData("Use", "Use", "tick()", "f(), f.Helper", "S[S[200, 1], 3]")]
    [InlineData("Use", "Use", "tick()", "f.Helper, f", "S[S[1, 200], 3]")]
    [InlineData("Use", "Use", "tick()", "f.Helper, f()", "S[S[1, 200], 3]")]
    public async Task TheRowAndAMemberReadShareOneEntry_WhicheverComesFirst(
        string owner, string read, string helper, string uses, string expected)
    {
        var outcome = await OnEveryRouteAsync(
            QuietReceiver + owner + " = {\nBoth(f) = " + uses + "\nBoth({ public Helper = " + helper
            + "\nMk(Helper).Algorithm })\n}\n" + read + ", tick()");
        Assert.Equal("ok", outcome.Kind);
        Assert.Equal(expected, outcome.Value);
    }

    /// <summary>
    /// The module's receiver runs once across the caller and the carrier's own row. The two calls of M and
    /// the two calls of the caller's Only are fresh, whichever reader comes first.
    /// </summary>
    [Theory]
    [InlineData("Plain(f), WithModule(f)", "S[S[300, S[400, 500]], 6]")]
    [InlineData("WithModule(f), Plain(f)", "S[S[S[200, 400], 500], 6]")]
    public async Task ACarrierRowAndItsReader_ShareTheModulesReceiver(string uses, string expected)
    {
        var definitions = Mixed + "Plain(f) = pause(f())\nWithModule(f) = M(), f()\n"
            + "Go(f) = " + uses + "\n";
        foreach (var suspending in new[] { false, true })
        {
            Assert.Equal(expected, await WithModuleAsync(definitions + "Go({ Mk3(M()).Algorithm }), tick()", suspending));
            Assert.Equal(expected, await WithModuleAsync(definitions + "C = { Mk3(M()).Algorithm }\nGo(C), tick()", suspending));
        }
    }

    private static string PassCarrier(bool named, string carrier) =>
        named ? $"B = {carrier}\nBoth(B)" : $"Both({carrier})";

    // The final tick counts both Helper and Only. Each use order starts a separate run.
    [Theory]
    [InlineData("f, f.Helper", "S[S[200, 1], 3]")]
    [InlineData("f(), f.Helper", "S[S[200, 1], 3]")]
    [InlineData("f.Helper, f", "S[S[1, 200], 3]")]
    [InlineData("f.Helper, f()", "S[S[1, 200], 3]")]
    [InlineData("f(), f.Helper, f(), f, f.Helper", "S[S[200, 1, 300, 200, 1], 4]")]
    public async Task CallOwnedRowAndMember_ShareTheDeclaringEntry(string uses, string expected)
    {
        const string carrier = "{ public Helper = k * 0 + tick()\nMk(Helper).Algorithm }";
        foreach (var named in new[] { false, true })
        {
            var source = QuietReceiver + "Use(k) = {\nBoth(f) = " + uses + "\n" + PassCarrier(named, carrier) + "\n}\nUse(5), tick()";
            var outcome = await OnEveryRouteAsync(source);
            Assert.Equal("ok", outcome.Kind);
            Assert.Equal(expected, outcome.Value);
            var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
            foreach (var asyncRoute in new[] { false, true })
            {
                var (result, budget) = await ObserveAsync(program, asyncRoute);
                Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
                Assert.Equal(expected, SixRouteAgreement.Neutral(result.Value.Value));
                Assert.Equal(1, budget.AliasBindingCells.AddedCount);
                Assert.Empty(budget.AliasBindingCells.RunWideValues);
            }
        }
    }

    // The inner consumer shadows k. Its calls run Only afresh while its member reads keep Use's k.
    // A second equal call starts over. A recursive call must leave the outer entry available on return.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task NestedConsumers_KeepTheLexicalInputAndSeparateOwningCalls(bool named)
    {
        const string carrier = "{ public Helper = trace(k) + tick()\nMk(Helper).Algorithm }";
        // Only a consumer inside Use can structurally read its local-only Helper (RES-08).
        string Owner(string body) => "Use(k) = {\nBoth(f) = " + body + "\n" + PassCarrier(named, carrier) + "\n}\n";
        var nested = QuietReceiver + "Take(g, k) = g(), g(), k\n" + Owner("Take(f, 99), f.Helper");
        var twice = await OnEveryRouteAsync(nested + "Use(5), Use(5), tick()");
        Assert.True(twice.Kind == "ok", twice.ToString());
        Assert.Equal("S[S[S[200, 300, 99], 6], S[S[500, 600, 99], 9], 7]", twice.Value);
        Assert.Equal(["trace(5)", "trace(5)"], twice.HostCalls);

        var recursive = QuietReceiver + Owner("f(), if(k > 1, Use(k - 1), 0), f.Helper") + "Use(2), tick()";
        var nestedCalls = await OnEveryRouteAsync(recursive);
        Assert.True(nestedCalls.Kind == "ok", nestedCalls.ToString());
        Assert.Equal("S[S[200, S[400, 0, 4], 3], 5]", nestedCalls.Value);
        Assert.Equal(["trace(2)", "trace(1)"], nestedCalls.HostCalls);

        var unused = await OnEveryRouteAsync(Traced + Owner("7") + "Use(5), tick()");
        Assert.Equal("S[7, 1]", unused.Value);
        Assert.Empty(unused.HostCalls);
        var member = await OnEveryRouteAsync(Traced + Owner("f.Helper") + "Use(5), tick()");
        Assert.Equal("S[6, 2]", member.Value);
        Assert.Equal(["trace(5)"], member.HostCalls);
    }

    // A read of Coll binds xs without starting a call. H contributes one tick per binding
    // and each explicit call of the selected Only contributes another.
    private const string CollectingCarrier = "{ public H = count(xs) + tick()\nMk(H).Algorithm }";

    [Theory]
    [InlineData("f, f.H", "Coll", "S[S[200, 1], 3]")]
    [InlineData("f.H, f", "Coll", "S[S[1, 200], 3]")]
    [InlineData("f(), f.H", "Coll", "S[S[200, 1], 3]")]
    [InlineData("f.H, f()", "Coll", "S[S[1, 200], 3]")]
    [InlineData("f(), f.H, f(), f.H", "Coll", "S[S[200, 1, 300, 1], 4]")]
    [InlineData("f(), f.H", "Coll, Coll", "S[S[200, 1], S[200, 1], 3]")]
    [InlineData("f(), f.H", "Coll(), Coll()", "S[S[200, 1], S[400, 3], 5]")]
    [InlineData("f.H, f()", "Coll(5), Coll(5)", "S[S[2, 200], S[4, 400], 5]")]
    public async Task CollectingOwner_SharesOnlyWithinTheDeclaringBinding(string uses, string rows, string expected)
    {
        foreach (var named in new[] { true, false })
        {
            var source = QuietReceiver + $"Coll(*xs) = {{\nBoth(f) = {uses}\n"
                + PassCarrier(named, CollectingCarrier) + $"\n}}\n{rows}, tick()";
            var outcome = await OnEveryRouteAsync(source);
            Assert.True(outcome.Kind == "ok", outcome.ToString());
            Assert.Equal(expected, outcome.Value);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task CollectingOwner_KeepsItsEmptyListAcrossShadowingReadersAndSeparateOuterCalls(bool named)
    {
        var source = QuietReceiver + "Take(g, xs) = g(), count(xs)\nOuter(xs) = {\nColl(*xs) = {\n"
            + "Both(f) = Take(f, [7, 8]), f.H\n" + PassCarrier(named, CollectingCarrier)
            + "\n}\nColl, count(xs)\n}\nOuter([5]), Outer([5]), tick()";
        var outcome = await OnEveryRouteAsync(source);
        Assert.True(outcome.Kind == "ok", outcome.ToString());
        Assert.Equal("S[S[S[S[200, 2], 1], 1], S[S[S[400, 2], 3], 1], 5]", outcome.Value);
    }

    // ── A receiver that fails ───────────────────────────────────────────────────────

    private const string Failing = "Capture(meta c) = c\nFail(n) = if(trace(n) > 0, 1 / 0, 0)\nCall(g) = g()\n";

    /// <summary>The receiver's failure is the program's, reported alike whichever use demands it first.</summary>
    [Theory]
    [InlineData("f(), f")]
    [InlineData("f, f()")]
    [InlineData("Call(f), f")]
    public async Task AFailingReceiver_RunsOnce_AndItsFailureIsTheOutcome_OnEveryRoute(string uses)
    {
        var carrier = await OnEveryRouteAsync(Failing + "Both(f) = " + uses + "\nBoth({ Fail(5).Algorithm })");
        Assert.Equal("err", carrier.Kind);
        Assert.StartsWith("DivisionByZero:", Assert.Single(carrier.Errors), StringComparison.Ordinal);
        Assert.Equal(["trace(5)"], carrier.HostCalls);
    }

    /// <summary>
    /// THE FAILURE IS KEPT. No surface program can continue after a failure, so the uses are captured unforced through
    /// the <see cref="InvocationPlanTestSeam"/> and demanded one after the other: a call and a read in <c>Use</c>, and a
    /// call in <c>Call</c>. Each one gives the failure of the first, and the receiver has run once.
    /// </summary>
    [Theory]
    [InlineData(false, "f(), Call(f), f")]
    [InlineData(false, "f, f(), Call(f)")]
    [InlineData(false, "Call(f), f, f()")]
    [InlineData(true, "f(), Call(f), f")]
    [InlineData(true, "f, f(), Call(f)")]
    [InlineData(true, "Call(f), f, f()")]
    public async Task AFailingReceiversFailure_IsKept_ForEveryLaterUse(bool asynchronous, string uses)
    {
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.Inline);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.Reference);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.Module);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.CallOwnedInline);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.CallOwnedNamed);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.CollectingInline);
        await CheckFailureReuseAsync(asynchronous, uses, FailingSource.CollectingNamed);
    }

    private enum FailingSource { Inline, Reference, Module, CallOwnedInline, CallOwnedNamed, CollectingInline, CollectingNamed }

    private static async Task CheckFailureReuseAsync(bool asynchronous, string uses, FailingSource source)
    {
        var receivers = new List<string>();
        NeedCell?[] demands = [];
        Result Trace(IReadOnlyList<Result> args)
        {
            lock (receivers)
                receivers.Add(SixRouteAgreement.Neutral(args[0]));
            return args[0];
        }
        var operations = HostOperations.Create(
            asynchronous
                ? HostOperation.CreateAsync("trace", async (args, _) => { await Task.Yield(); return Trace(args); }, "x")
                : HostOperation.Create("trace", (args, _) => Trace(args), "x"),
            HostOperation.Create("Hold", (_, _) => throw new InvalidOperationException("the seam must intercept Hold"), "a", "b", "c"));
        var seam = new InvocationPlanTestSeam(new Dictionary<string, Func<IReadOnlyList<NeedCell?>, Result>>
        {
            ["Hold"] = cells => { demands = [.. cells]; return new Result.Atom(0); },
        });
        var module = source == FailingSource.Module;
        // Call(f) reaches a second holder of the same declaration, in a different activation.
        var owned = source is FailingSource.CallOwnedInline or FailingSource.CallOwnedNamed;
        var collecting = source is FailingSource.CollectingInline or FailingSource.CollectingNamed;
        var caller = source switch
        {
            FailingSource.Module => $"A = load('{ModuleUrl}')\nB = load('{ModuleUrl}')\nCall(g) = B()\nUse(f) = Hold({uses})\nUse(A)",
            FailingSource.CallOwnedInline or FailingSource.CallOwnedNamed =>
                Failing + $"Both(f) = Hold({uses})\nUse(k) = {{\n"
                + PassCarrier(source == FailingSource.CallOwnedNamed, "{ public Helper = k + 0\nFail(Helper).Algorithm }")
                + "\n}\nUse(5)",
            FailingSource.CollectingInline or FailingSource.CollectingNamed =>
                Failing + $"Coll(*xs) = {{\nBoth(f) = Hold({uses})\n"
                + PassCarrier(source == FailingSource.CollectingNamed, "{ public H = count(xs) + tick()\nFail(H).Algorithm }")
                + "\n}\nColl",
            _ => Failing + $"Use(f) = Hold({uses})\nUse({{ Fail(5).Algorithm }})",
        };
        var options = module
            ? ModuleOptions(Failing + "Fail(5).Algorithm", operations)
            : new RunOptions { HostOperations = operations };
        var parsed = await SourceProvenance.ParseValidAsync(caller, options);
        var reference = source == FailingSource.Reference;
        var program = new Expr.AlgorithmExpr(module || owned || collecting ? parsed.Root : WithArgumentKind(parsed.Root, reference));

        EvaluationBudget budget;
        using (InvocationPlanTestSeam.Activate(seam))
        {
            var (result, run) = asynchronous
                ? await Evaluator.RunCountedObservedAsync(
                    program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), hostOperations: operations)
                : Evaluator.RunCountedObserved(program, hostOperations: operations);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
            budget = run;
        }
        Assert.Equal(3, demands.Length);
        Assert.Empty(receivers);

        var failures = new List<EvalError>();
        foreach (var demand in demands)
        {
            var outcome = asynchronous ? await demand!.DemandAsync() : demand!.Demand();
            Assert.True(outcome.IsError);
            failures.Add(Innermost(outcome.Error));
        }
        Assert.All(failures, failure => Assert.Same(failures[0], failure));
        Assert.IsType<EvalError.DivByZero>(failures[0]);
        Assert.Equal([collecting ? "1" : "5"], receivers);
        if (collecting) Assert.Equal(1, budget.TickCount);
        Assert.Equal(1, budget.AliasBindingCells.AddedCount);
        Assert.Equal(reference || owned || source == FailingSource.CollectingNamed ? 0 : 1, budget.AliasBindingCells.RunWideValues.Count);
    }

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    // ── Property-less host references and structural controls ────────────────────

    // Keep the braced argument exactly as parsed. The host variant replaces that argument alone
    // with a fresh transparent reference to the same target, using the public constructor default.
    private static Algorithm.User WithArgumentKind(Algorithm.User owner, bool reference)
    {
        var call = Assert.IsType<Expr.Call>(Assert.Single(owner.Output));
        var argument = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(call.Args));
        var carrier = Assert.IsType<Algorithm.Alias>(argument.Algorithm);
        Assert.False(carrier.IsReference);
        if (!reference) return owner;

        var alias = new Algorithm.Alias(null, [], [], carrier.Target);
        Assert.True(alias.IsReference);
        var hostCall = call with { Args = new OutputBundle([new Expr.AlgorithmExpr(alias)]) };
        return owner with { Output = new OutputBundle([hostCall]) };
    }

    private const string HostPrefix = "T = tick()\nC(meta c) = if(tick() > 0, c, 0)\n";

    // Both reach the same T. Only the braced argument has a run-wide cell (FWD-04, Option C).
    [Theory]
    [InlineData("f(), f", "S[2, 2]", 2)]
    [InlineData("f, f()", "S[2, 3]", 3)]
    [InlineData("f()", "2", 2)]
    [InlineData("f(), f, f(), f", "S[2, 2, 3, 2]", 3)]
    [InlineData("f, f(), f", "S[2, 3, 2]", 3)]
    public async Task HostReferenceAndBracedControl_KeepTheirOwnLifetimes(
        string uses, string expected, int ticks)
    {
        foreach (var forwarded in new[] { false, true })
        {
            var call = forwarded ? "Relay(g) = B(g)\nRelay({ C(T()).Algorithm })" : "B({ C(T()).Algorithm })";
            var root = SourceProvenance.ParseValid(HostPrefix + $"B(f) = {uses}\n{call}").Root;
            foreach (var reference in new[] { false, true })
            foreach (var asyncRoute in new[] { false, true })
            {
                var owner = WithArgumentKind(root, reference);
                var program = new Expr.AlgorithmExpr(owner);
                var sink = new RootPropertyObservationSink(owner);
                var sync = new RunScopedZeroArgPropertyResultCache(sink);
                var twin = new RunScopedAsyncZeroArgPropertyResultCache(sink);
                var (result, budget) = asyncRoute
                    ? await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: twin)
                    : Evaluator.RunCountedObserved(program, zeroArgPropertyResultCache: sync);
                Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
                Assert.Equal(expected, SixRouteAgreement.Neutral(result.Value.Value));
                Assert.Equal(ticks, budget.TickCount);
                Assert.Equal(1, budget.AliasBindingCells.AddedCount);
                Assert.Equal(reference ? 0 : 1, budget.AliasBindingCells.RunWideValues.Count);

                // In the call-only case no read can have populated T. In the read-first case
                // the later fresh invocation must leave the original publication intact.
                var published = Assert.Single(sink.Complete());
                Assert.Equal("T", published.Name);
                Assert.Equal(new Result.Atom(2), published.Value);
                Assert.Equal(1, published.EmittedCount);
                Assert.Equal(1, asyncRoute ? twin.PublishedCount : sync.GetSnapshot().Stores);
                if (!asyncRoute)
                    Assert.Equal(uses.StartsWith("f()", StringComparison.Ordinal) ? 1 : 0,
                        sync.GetSnapshot().GetAccessKind(ZeroArgPropertyAccessKind.Invocation).Stores);
            }
        }
    }

    // Trace C independently of the fresh calls of T. Only a transparent reference projects
    // T's Tag. A structural carrier has no Tag, so its read goes to the lexical extension.
    [Theory]
    [InlineData(true, "S[9, 1, 1]")]
    [InlineData(false, "S[99, 1, 1]")]
    public async Task MemberSelectionAndInvocation_ShareOneReceiver(bool reference, string expected)
    {
        const string source = """
            T = {
              public Tag = 9
              tick()
            }
            Tag(o) = 99
            C(meta c) = if(trace(7) > 0, c, 0)
            B(f) = f.Tag, f(), f
            B({ C(T()).Algorithm })
            """;
        foreach (var asyncRoute in new[] { false, true })
        {
            var receivers = new List<Result>();
            Result Trace(IReadOnlyList<Result> args)
            {
                receivers.Add(args[0]);
                return args[0];
            }
            var operations = HostOperations.Create(asyncRoute
                ? HostOperation.CreateAsync("trace", async (args, _) => { await Task.Yield(); return Trace(args); }, "x")
                : HostOperation.Create("trace", (args, _) => Trace(args), "x"));
            var parsed = await SourceProvenance.ParseValidAsync(source, new RunOptions { HostOperations = operations });
            var program = new Expr.AlgorithmExpr(WithArgumentKind(parsed.Root, reference));
            var (result, budget) = asyncRoute
                ? await Evaluator.RunCountedObservedAsync(
                    program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(), hostOperations: operations)
                : Evaluator.RunCountedObserved(program, hostOperations: operations);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
            Assert.Equal(expected, SixRouteAgreement.Neutral(result.Value.Value));
            Assert.Equal(new Result.Atom(7), Assert.Single(receivers));
            Assert.Equal(1, budget.TickCount);
            Assert.Equal(1, budget.AliasBindingCells.AddedCount);
        }
    }

    private static Expr WithNestedArgumentKind(string source, string ownerName, bool reference)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var property = root.Properties.Single(p => p.Name == ownerName);
        var owner = WithArgumentKind(Assert.IsType<Algorithm.User>(property.Value), reference);
        return new Expr.AlgorithmExpr(root with
        {
            Properties = [.. root.Properties.Select(p => p.Name == ownerName ? p with { Value = owner } : p)],
        });
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task ForwardedCalls_KeepEachOwnersTargetAndIgnoreTheConsumersT(bool reference)
    {
        const string source = """
            C(meta c) = if(tick() > 0, c, 0)
            B(f) = {
              T = 99
              f(), f
            }
            Relay(g) = B(g)
            Owner(n) = {
              T = n + tick()
              Relay({ C(T()).Algorithm })
            }
            Owner(10), Owner(20)
            """;
        var program = WithNestedArgumentKind(source, "Owner", reference);
        foreach (var asyncRoute in new[] { false, true })
        {
            var (result, budget) = await ObserveAsync(program, asyncRoute);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
            Assert.Equal("S[S[12, 12], S[24, 24]]", SixRouteAgreement.Neutral(result.Value.Value));
            Assert.Equal(4, budget.TickCount);
            Assert.Equal(2, budget.AliasBindingCells.AddedCount);
            Assert.Empty(budget.AliasBindingCells.RunWideValues);
        }
    }

    [Theory]
    [InlineData("f()", 0)]
    [InlineData("f, f()", 1)]
    public async Task PassedValueOnlyReference_HasNoCallableEvenAfterARead(string uses, int ticks)
    {
        var program = WithNestedArgumentKind(
            $"G(o) = tick()\nB(f) = {uses}\nOuter(*xs) = B({{ xs.G }})\nOuter()", "Outer", reference: true);
        foreach (var asyncRoute in new[] { false, true })
        {
            var (result, budget) = await ObserveAsync(program, asyncRoute);
            Assert.True(result.IsError);
            Assert.IsType<EvalError.NotAnAlgorithm>(Innermost(result.Error));
            Assert.Equal(ticks, budget.TickCount);
            Assert.Equal(1, budget.AliasBindingCells.AddedCount);
            Assert.Empty(budget.AliasBindingCells.RunWideValues);
        }
    }

    [Theory]
    [InlineData("f(), f")]
    [InlineData("f, f()")]
    public async Task FailingHostReceiver_KeepsTheFirstFailureInItsOwnPartition(string uses)
    {
        var root = SourceProvenance.ParseValid(
            $"Bad(n) = if(tick() > 0, 1 / 0, n)\nB(f) = {uses}\nB({{ Bad(1).Algorithm }})").Root;
        foreach (var reference in new[] { false, true })
        foreach (var asyncRoute in new[] { false, true })
        {
            var (result, budget) = await ObserveAsync(new Expr.AlgorithmExpr(WithArgumentKind(root, reference)), asyncRoute);
            Assert.True(result.IsError);
            Assert.IsType<EvalError.DivByZero>(Innermost(result.Error));
            Assert.Equal(1, budget.TickCount);
            Assert.Equal(1, budget.AliasBindingCells.AddedCount);
            Assert.Equal(reference ? 0 : 1, budget.AliasBindingCells.RunWideValues.Count);
        }
    }

    // A structural miss at xs.G leaves a value-only extension. Invoke the host declaration
    // directly: passing a transparent reference with no callable through f would lose callability.
    // The bare collector read owns no invocation. Each explicit call owns a fresh cell.
    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(false, false)]
    public async Task ValueView_InvokesTheOriginalCellOfEitherKind(bool reference, bool callFirst)
    {
        foreach (var invoked in new[] { false, true })
        {
            var source = "G(o) = tick()\nB(f) = f\nOuter(*xs) = B({ xs.G })\n"
                + (invoked ? "Outer(), Outer()" : "Outer");
            var root = SourceProvenance.ParseValid(source).Root;
            var outer = root.Properties.Single(p => p.Name == "Outer");
            var owner = WithArgumentKind(Assert.IsType<Algorithm.User>(outer.Value), reference);
            var argument = Assert.Single(Assert.IsType<Expr.Call>(Assert.Single(owner.Output)).Args);
            var invoke = new Expr.Call(argument, OutputBundle.Empty);
            var rows = callFirst ? new OutputBundle([invoke, argument, invoke]) : new OutputBundle([argument, invoke, invoke]);
            var changed = outer with { Value = owner with { Output = rows } };
            var program = new Expr.AlgorithmExpr(root with
            {
                Properties = [.. root.Properties.Select(p => p.Name == "Outer" ? changed : p)],
            });
            foreach (var asyncRoute in new[] { false, true })
            {
                var (result, budget) = await ObserveAsync(program, asyncRoute);
                Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
                Assert.Equal(invoked ? "S[S[1, 1, 1], S[2, 2, 2]]" : "S[1, 1, 1]", SixRouteAgreement.Neutral(result.Value.Value));
                Assert.Equal(invoked ? 2 : 1, budget.TickCount);
                Assert.Equal(invoked ? 2 : 1, budget.AliasBindingCells.AddedCount);
                Assert.Equal(reference || invoked ? 0 : 1, budget.AliasBindingCells.RunWideValues.Count);
            }
        }
    }

    private static async Task<(EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget)> ObserveAsync(
        Expr program, bool asyncRoute)
        => asyncRoute
            ? await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())
            : Evaluator.RunCountedObserved(program);

    // ── Storage follows lifetime ───────────────────────────────────────────────────

    private const int Rounds = 20_000;
    private const int MaxLivePartitions = 64;

    /// <summary>A carrier that no call owns is one run-wide cell, however many calls use it.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ARunOwnedCarrier_UsedInEveryRoundOfALoop_IsOneRunWideCell(bool enableOptimizations)
    {
        var (value, budget) = Run(
            "Cap(meta r) = r\nInc(v) = v + 1\nGo(f) = {\nStep(x) = f(x)\nStep(0).repeat(20000)\n}\nGo({ Cap(Inc(0)).Algorithm })",
            enableOptimizations);
        Assert.Equal("20000", value);
        Assert.Equal(1, budget.AliasBindingCells.AddedCount);
        Assert.Single(budget.AliasBindingCells.RunWideValues);
        Assert.Equal(0, budget.AliasBindingCells.LivePartitionCount());
    }

    /// <summary>A carrier written in a loop's step is the round's: one cell per round, none kept when the round is over.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ACallOwnedCarrier_WrittenInALoopsStep_DoesNotRetainFinishedRoundsCells(bool enableOptimizations)
    {
        var (value, budget) = Run(
            "Cap(meta r) = r\nInc(v) = v + 1\nAp(f, x) = f(x)\nStep(x) = Ap({ Cap(Inc(0)).Algorithm }, x)\nStep(0).repeat(20000)",
            enableOptimizations);
        ForceFullCollection();
        var live = budget.AliasBindingCells.LivePartitionCount();
        output.WriteLine($"optimizations {enableOptimizations}: cells {budget.AliasBindingCells.AddedCount}, live partitions {live}");
        Assert.Equal("20000", value);
        Assert.Equal(Rounds, budget.AliasBindingCells.AddedCount);
        Assert.Empty(budget.AliasBindingCells.RunWideValues);
        Assert.InRange(live, 0, MaxLivePartitions);
        GC.KeepAlive(budget);
    }

    // ── Loaded module roots (FWD-04, 2026-12-18) ──────────────────────────────────

    private const string ModuleUrl = "https://modules.example/carrier.kat";
    private const string Holder = $"M = load('{ModuleUrl}')\n";
    private const string Readers = CallRead + "Rev(f) = f, f()\n";
    private const string Mixed = Counted + "Mk3(v) = if(v > 0, Capture(Only(v)), 0)\n";

    // Each run starts with an empty store, even when it evaluates the same elaborated tree.
    // Receiver tick 1, first target tick 2. Subsequent calls leave that publication intact.
    [Theory]
    [InlineData(Holder + Readers + "M, M, tick()", "S[200, 200, 3]", 3)]
    [InlineData(Holder + Readers + "Both(M), tick()", "S[S[200, 200], 3]", 3)]
    [InlineData(Holder + Readers + "Rev(M), M, tick()", "S[S[200, 300], 200, 4]", 4)]
    [InlineData(Holder + ReadCall + "Both(M), tick()", "S[S[200, 300], 4]", 4)]
    [InlineData(Holder + "M(), M(), M, M(), M, tick()", "S[200, 300, 200, 400, 200, 5]", 5)]
    [InlineData($"A = load('{ModuleUrl}')\nB = load('{ModuleUrl}')\nA, B, tick()", "S[200, 200, 3]", 3)]
    [InlineData(Holder + Mixed + "M(), { Mk3(M()).Algorithm }, tick()", "S[200, 400, 5]", 5, 2)]
    [InlineData(Holder + "Ignore(f) = 7\nIgnore(M), tick()", "S[7, 1]", 1, 0)]
    public async Task ALoadedModulesRoot_SharesItsReceiverPerRun(string caller, string expected, int ticks, int cells = 1)
    {
        var parsed = await SourceProvenance.ParseValidAsync(caller, ModuleOptions(Counted + "Mk(5).Algorithm"));
        var program = new Expr.AlgorithmExpr(parsed.Root);
        foreach (var asyncRoute in new[] { false, true })
        {
            var (result, budget) = await ObserveAsync(program, asyncRoute);
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
            Assert.Equal(expected, SixRouteAgreement.Neutral(result.Value.Value));
            Assert.Equal(ticks, budget.TickCount);
            Assert.Equal(cells, budget.AliasBindingCells.AddedCount);
            Assert.Equal(cells, budget.AliasBindingCells.RunWideValues.Count);
            foreach (var cell in budget.AliasBindingCells.RunWideValues)
            {
                var row = Assert.IsType<Evaluator.LinkSuspension>(cell.Suspension);
                Assert.Empty(row.Caller.NeedEnv);
                Assert.Empty(row.Values);
                Assert.Same(row.Caller.NeedEnv, Evaluator.ValueEnvironmentCacheIdentity(row.Values));
            }
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task UnusedDeclarations_DoNotChangeTheCallFirstResult(bool suspending)
    {
        const string row = "Both(M), pause(tick())";
        Assert.Equal("S[S[200, 200], 3]", await WithModuleAsync(CallRead + row, suspending));
        Assert.Equal("S[S[200, 200], 3]", await WithModuleAsync(Mixed + Readers + row, suspending, CallRead));
    }

    // ── Harness ───────────────────────────────────────────────────────────────────

    // The observation all six routes agree on, on the ordinary and on the planned invocation route.
    private static async Task<SixRouteAgreement.Observation> OnEveryRouteAsync(string source)
    {
        var ordinary = await SixRouteAgreement.OnEveryRouteAsync(source);
        using (InvocationPlanTestSeam.Activate(new InvocationPlanTestSeam()))
        {
            var planned = await SixRouteAgreement.OnEveryRouteAsync(source);
            Assert.True(ordinary.AgreesWith(planned), $"ordinary: {ordinary}\nplanned: {planned}\n{source}");
        }
        return ordinary;
    }

    private static RunOptions ModuleOptions(string module, HostOperations? operations = null) =>
        new()
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (_, _) => ValueTask.FromResult(module),
            HostOperations = operations,
        };

    private static async Task<string> WithModuleAsync(string source, bool suspending, string extra = "")
    {
        var operations = HostOperations.Create(suspending
            ? HostOperation.CreateAsync("pause", static async (args, _) => { await Task.Yield(); return args[0]; }, "x")
            : HostOperation.Create("pause", static (args, _) => args[0], "x"));
        var result = await KatLangEngine.RunAsync(Holder + source, ModuleOptions(Counted + extra + "Mk(5).Algorithm", operations));
        return SixRouteAgreement.Neutral(Assert.IsType<RunResult.Success>(result).Value);
    }

    private static (string Value, EvaluationBudget Budget) Run(string source, bool enableOptimizations)
    {
        var parsed = SourceProvenance.ParseValid(source);
        var (result, budget) = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(parsed.Root), enableOptimizations: enableOptimizations);
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : "");
        return (SixRouteAgreement.Neutral(result.Value.Value), budget);
    }

    private static void ForceFullCollection()
    {
        GC.Collect(GC.MaxGeneration, GCCollectionMode.Forced, blocking: true);
        GC.WaitForPendingFinalizers();
        GC.Collect(GC.MaxGeneration, GCCollectionMode.Forced, blocking: true);
    }
}
