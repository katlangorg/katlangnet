using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// The property-cache key names the property that is read, never how the program reads it: an opened name, a member path
/// and a bare name that reach one property share one entry. <see cref="ZeroArgPropertyAccessKind"/> keeps describing the
/// read itself, so the statistics still tell the routes apart. Every program is parsed source.
/// Lean: <c>lean/CoreTests/PropertyCacheConsumers.lean</c> (<c>ZeroArgPropertyCacheKey</c>).
/// </summary>
public class PropertyCacheSharedEntryTests
{
    private const string OpenedLibrary = "open Lib\nLib = { public X = tick() }\n";

    /// <summary>Source, neutral observation, tick count, reads by opened or bare name, reads by member path, published entries.</summary>
    public static TheoryData<string, string, int, int, int, int> Programs => new()
    {
        // One property, read through both routes, in both orders. The last row shows that only one evaluation ticked.
        { OpenedLibrary + "X, Lib.X, X, tick()", "ok raw=S[1, 1, 1, 2] n=4", 2, 2, 1, 1 },
        { OpenedLibrary + "Lib.X, X, Lib.X, tick()", "ok raw=S[1, 1, 1, 2] n=4", 2, 1, 2, 1 },
        // An explicit call evaluates anew; the entry the first read established stays.
        { "A = tick()\nA, A(), A", "ok raw=S[1, 2, 1] n=3", 2, 2, 0, 1 },
        // Control: two declarations with equal bodies and one name are two properties.
        { "Lib = { public X = tick() }\nOther = { public X = tick() }\nLib.X, Other.X, Lib.X, Other.X", "ok raw=S[1, 2, 1, 2] n=4", 2, 0, 4, 2 },
        // Control: each call of F reads its own P.
        { "F(y) = {\n    P = tick()\n    P + P\n}\nF(1), F(2)", "ok raw=S[2, 4] n=2", 2, 4, 0, 2 },
    };

    [Theory]
    [MemberData(nameof(Programs))]
    public async Task OneProperty_HasOneEntry_WhateverRouteReadsIt(
        string source, string expected, int ticks, int nameReads, int memberReads, int entries)
    {
        var cache = new RunScopedZeroArgPropertyResultCache();
        var (sync, budget) = Evaluator.RunCountedObserved(AsyncEvaluationHarness.Ast(source), zeroArgPropertyResultCache: cache);
        Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(sync));
        Assert.Equal(ticks, budget.TickCount);

        var snapshot = cache.GetSnapshot();
        Assert.Equal(nameReads, snapshot.GetAccessKind(ZeroArgPropertyAccessKind.CountedLexical).Requests);
        Assert.Equal(memberReads, snapshot.GetAccessKind(ZeroArgPropertyAccessKind.CountedStructural).Requests);
        Assert.Equal(entries, snapshot.Stores);
        Assert.Equal(nameReads + memberReads - entries, snapshot.Hits);

        // The async twins, with a genuine suspension at every property access.
        var suspending = new SuspendingAsyncZeroArgPropertyResultCache();
        var (asynchronous, asyncBudget) = await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(AsyncEvaluationHarness.Ast(source), zeroArgPropertyResultCache: suspending));
        Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(asynchronous));
        Assert.Equal(ticks, asyncBudget.TickCount);
        Assert.Equal(nameReads + memberReads, suspending.AsyncAccesses);
        Assert.Equal(0, suspending.SyncAccesses);
    }
}
