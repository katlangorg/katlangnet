using System.Collections;
using System.Reflection;
using Xunit.Abstractions;

namespace KatLang.Tests;

public class RepeatedNameAdversarialReviewTests(ITestOutputHelper output)
{
    [Theory]
    [InlineData("P(*x, x) = x")]
    [InlineData("P(x, *x) = x")]
    [InlineData("P(x, *x, x) = x")]
    [InlineData("P(*x, (x)) = x")]
    public void CollectorsCannotShareANameWithOrdinaryCaptures(string declaration)
    {
        Assert.Contains(Parser.Parse(declaration + "\n0").Diagnostics,
            diagnostic => diagnostic.Code == DiagnosticCode.InvalidCollectingBinding);
    }

    [Theory]
    [InlineData("P(Bad, Missing(), 7)", "err BadIndex:", new[] { "trace(2)" })]
    [InlineData("P(Missing, Bad(), 7)", "err DivisionByZero:", new[] { "trace(1)" })]
    // The definition itself beside the value 7 is a mixture: neither body runs (NEED-04, Option C).
    [InlineData("P(Bad, Missing, 7)", "err TypeMismatch:", new string[0])]
    [InlineData("P(Missing, Bad, 7)", "err TypeMismatch:", new string[0])]
    public async Task RetainedFailures_KeepTheEstablishedSuffixBeforeCollectorOrder(string call, string expected, string[] effects)
    {
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(
            // `Missing` selects from a SEQUENCE value, which is evaluated whole before the selection
            // fails; a list would defer `trace(2)` and never run it (lazy collections, issue #204).
            "Bad = trace(1) / 0\nMissing = (trace(2), 0)[5]\nP(*r, x, x) = x\n" + call);
        Assert.StartsWith(expected, result.Outcome);
        Assert.Equal(effects, result.HostCalls);
    }

    [Fact]
    public async Task PrefixVerdict_PrecedesASuffixRepeatedNamesRetainedFailure()
    {
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(
            "Bad = trace(1) / 0\nP(x, x, *r, f, f) = 0\nP(1, 2, Bad, 7)");
        Assert.StartsWith("err ArityMismatch:", result.Outcome);
        Assert.Empty(result.HostCalls);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task UniqueValuelessCaptures_AreStillLegalBesideARepeatedName(bool collector)
    {
        var names = Enumerable.Range(0, 32).Select(i => $"a{i}").ToList();
        if (collector)
            names.Insert(16, "*rest");
        names.AddRange(["x", "x"]);
        var source = $"Inc(y) = y\nP({string.Join(", ", names)}) = x\n"
            + $"P({string.Join(", ", Enumerable.Repeat("Inc", 32))}, 7, 7)";
        Assert.Equal("ok 7", (await RepeatedNameConstraintTests.OnEveryRouteAsync(source)).Outcome);
    }

    [Theory]
    [InlineData("P(Pick(), 10)")]
    [InlineData("P(10, Pick())")]
    [InlineData("Same(Pick)")]
    [InlineData("Alias(Pick(), 10)")]
    [InlineData("Lifted(Pick)")]
    [InlineData("Wrap(Pick(), 10)")]
    public async Task RepeatedNames_CannotHealASeededFailure(string call)
    {
        // `Alias = P` is a callable alias (FWD-02): `Alias(Pick(), 10)` is `P(Pick(), 10)`. The formula
        // `Lifted = [P][0]` forwards by binding name: `Lifted(x) = [P(x, x)][0]`, like the written `Same`.
        // The failing selection is reached by the binder (the call `Pick()` beside the value 10) or by
        // the body (`Same(Pick)`: one reference twice matches by identity).
        const string source = "Pick = [10, 20][trace(randomInt(0, 3))]\nP(x, x) = x\n"
            + "Same(a) = P(a, a)\nAlias = P\nLifted = [P][0]\nWrap(a, b) = { Inner = P(a, b)\nInner }\n";
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(source + call, seed: 4);
        Assert.StartsWith("err BadIndex:", result.Outcome);
        Assert.Equal(["trace(2)"], result.HostCalls);
    }

    [Theory]
    [InlineData("P(Pick, 10)")]
    [InlineData("P(10, Pick)")]
    [InlineData("Alias(Pick, 10)")]
    [InlineData("Wrap(Pick, 10)")]
    public async Task ADefinitionBesideAValue_IsRefusedWithoutRunningIt(string call)
    {
        // NEED-04 (Option C): the definition `Pick` beside the plain value 10 is a mixture, directly,
        // through the callable alias and through the forwarding wrapper. Nothing is drawn or traced.
        const string source = "Pick = [10, 20][trace(randomInt(0, 3))]\nP(x, x) = x\n"
            + "Alias = P\nWrap(a, b) = { Inner = P(a, b)\nInner }\n";
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(source + call, seed: 4);
        Assert.StartsWith("err TypeMismatch:", result.Outcome);
        Assert.EndsWith("Repeated bind equality cannot mix a callable identity with a value", result.Outcome);
        Assert.Empty(result.HostCalls);
    }

    [Theory]
    [InlineData("P(Bad(), 7)", "err DivisionByZero:", new[] { "tock#1" })]
    [InlineData("P(7, Bad())", "err DivisionByZero:", new[] { "tock#1" })]
    [InlineData("Same(Bad)", "err DivisionByZero:", new[] { "tock#1" })]
    [InlineData("P(Each(), 7)", "err DivisionByZero:", new[] { "trace(1)" })]
    [InlineData("P(7, Each())", "err DivisionByZero:", new[] { "trace(1)" })]
    [InlineData("Same(Each)", "err DivisionByZero:", new[] { "trace(1)" })]
    [InlineData("Alias(Bad(), 7)", "err DivisionByZero:", new[] { "tock#1" })]
    [InlineData("Alias(Each(), 7)", "err DivisionByZero:", new[] { "trace(1)" })]
    [InlineData("Lifted(Bad)", "err DivisionByZero:", new[] { "tock#1" })]
    [InlineData("Lifted(Each)", "err DivisionByZero:", new[] { "trace(1)" })]
    // The definition itself beside the value 7 is a mixture: its stateful body never runs.
    [InlineData("P(Bad, 7)", "err TypeMismatch:", new string[0])]
    [InlineData("P(7, Bad)", "err TypeMismatch:", new string[0])]
    [InlineData("P(Each, 7)", "err TypeMismatch:", new string[0])]
    [InlineData("P(7, Each)", "err TypeMismatch:", new string[0])]
    [InlineData("Alias(Bad, 7)", "err TypeMismatch:", new string[0])]
    [InlineData("Alias(Each, 7)", "err TypeMismatch:", new string[0])]
    public async Task RetainedFailures_FromStatefulBodiesAndCallbacks_AreNotRetried(
        string call, string prefix, string[] effects)
    {
        // P reads x, so a failure is reached whether the binder demands it (an explicit call beside
        // the value 7) or the body does (`Same(a)`: one reference twice matches by identity).
        const string source = "Bad = if(tock() == 1, 1 / 0, 7)\n"
            + "Each = map([1, 2], {trace(x) / 0})\nP(x, x) = x\nSame(a) = P(a, a)\nAlias = P\nLifted = [P][0]\n";
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(source + call);
        Assert.StartsWith(prefix, result.Outcome);
        Assert.Equal(effects, result.HostCalls);
    }

    [Theory]
    [InlineData("Same(Bad)")]
    [InlineData("Same(Each)")]
    [InlineData("Lifted(Bad)")]
    [InlineData("Lifted(Each)")]
    [InlineData("P(Bad, Bad)")]
    public async Task OneReferenceTwice_MatchesWithoutRunningIt(string call)
    {
        // NEED-04: the same reference twice matches by identity, so a body that ignores the name
        // runs nothing at all — no tock, no trace (formerly the binder demanded the value).
        const string source = "Bad = if(tock() == 1, 1 / 0, 7)\n"
            + "Each = map([1, 2], {trace(x) / 0})\nP(x, x) = 0\nSame(a) = P(a, a)\nLifted = [P][0]\n";
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(source + call);
        Assert.Equal("ok 0", result.Outcome);
        Assert.Empty(result.HostCalls);
    }

    [Fact]
    public async Task EqualValues_DoNotEraseIndependentEffectsOrCallableIdentity()
    {
        var explicitCalls = await RepeatedNameConstraintTests.OnEveryRouteAsync(
            "A = trace(randomInt(0, 3))\nP(x, x) = x\nP(A(), A())", seed: 4);
        Assert.StartsWith("err ArityMismatch:", explicitCalls.Outcome);
        Assert.Equal(["trace(2)", "trace(0)"], explicitCalls.HostCalls);

        var cached = await RepeatedNameConstraintTests.OnEveryRouteAsync(
            "A = trace(randomInt(0, 3))\nP(x, x) = x\nP(A, A), randomInt(0, 3)", seed: 4);
        Assert.Equal("ok S[2, 0]", cached.Outcome);
        Assert.Equal(["trace(2)"], cached.HostCalls);

        // Two different identities conflict without any VALUE demand (NEED-04): neither trace runs
        // (formerly both values were demanded first).
        var different = await RepeatedNameConstraintTests.OnEveryRouteAsync(
            "A = trace(5)\nB = trace(5)\nP(x, x) = x\nP(A, B)");
        Assert.StartsWith("err TypeMismatch:", different.Outcome);
        Assert.Empty(different.HostCalls);
    }

    // Formula lifting is by binding name: each further nested repetition lifts ONE caller
    // binding per name (group shapes kept for the names that are new there — a sequence group
    // left with one binding IS that binding, a list group keeps its brackets), a callable alias
    // IS the callee (its repeated signature is P's own, never copied), and the explicit wrapper
    // with independent parameters stays an ordinary call.
    [Theory]
    [InlineData("P([[x]], x) = x", "[[x]]", new[] { "x" })]
    [InlineData("P(x, (a, x)) = a", "x, a", new[] { "x", "a" })]
    [InlineData("P((x, a), (x, b)) = a + b", "(x, a), b", new[] { "x", "a", "b" })]
    [InlineData("P((x, a), [x, b]) = a + b", "(x, a), [b]", new[] { "x", "a", "b" })]
    public void AdditionalNestedShapes_ForwardOneBindingPerNameAndExplicitCallsRemainLegal(
        string declaration, string lifted, string[] names)
    {
        var parsed = SourceProvenance.ParseValid(declaration + "\nLifted = [P][0]\nAlias = P\n0");
        var formula = Assert.IsType<Algorithm.User>(parsed.Root.Properties.Single(p => p.Name == "Lifted").Value);
        Assert.Equal(lifted, string.Join(", ", formula.ParameterPatterns.Select(static pattern => pattern.DisplayName)));
        Assert.Equal(names, formula.Params);
        var alias = Assert.IsType<Algorithm.Alias>(parsed.Root.Properties.Single(p => p.Name == "Alias").Value);
        var callee = Assert.IsType<Algorithm.User>(parsed.Root.Properties.Single(p => p.Name == "P").Value);
        Assert.Empty(alias.ParameterPatterns);
        Assert.Equal(
            string.Join(", ", callee.ParameterPatterns.Select(static pattern => pattern.DisplayName)),
            string.Join(", ", alias.ResolvedTarget!.Signature.Signature!.ParameterPatterns.Select(static pattern => pattern.DisplayName)));
        SourceProvenance.ParseValid(declaration + "\nW(a, b) = P(a, b)\n0");
    }

    // Count input visits, not elapsed time. These unrelated failed callable slots are legal
    // higher-order bindings; a repeated name at the end must not rescan them once per slot.
    [Theory]
    [InlineData(64, false)]
    [InlineData(256, false)]
    [InlineData(64, true)]
    [InlineData(256, true)]
    public void ValuelessUnrelatedCaptures_InspectThePatternLevelOnlyLinearly(int width, bool collector)
    {
        var items = Enumerable.Range(0, width)
            .Select(i => (ParameterPattern)new CaptureParameterPattern($"a{i}")).ToList();
        if (collector)
            items.Insert(width / 2, new CaptureParameterPattern("rest", Kind: ParameterKind.Collecting));
        items.Add(new CaptureParameterPattern("x"));
        items.Add(new CaptureParameterPattern("x"));
        var patterns = new CountingPatterns(items);

        var callee = new Algorithm.User(null, patterns, [], [], [new Expr.Num(7)]);
        var supplied = Enumerable.Range(0, width + 2)
            .Select(i => i < width ? (Expr)new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0)) : new Expr.Num(7)).ToArray();
        var program = new Expr.Call(new Expr.AlgorithmExpr(callee), OutputBundle.From(supplied));
        Assert.True(Evaluator.RunCounted(program).IsOk);
        patterns.Reset();
        var allocatedBefore = GC.GetAllocatedBytesForCurrentThread();
        var outcome = Evaluator.RunCounted(program);
        var allocated = GC.GetAllocatedBytesForCurrentThread() - allocatedBefore;
        output.WriteLine($"{items.Count} patterns, collector={collector}: {patterns.Reads} visits, {allocated} allocated bytes.");
        Assert.True(outcome.IsOk);
        Assert.True(patterns.Reads <= 20 * items.Count,
            $"{items.Count} patterns took {patterns.Reads} visits; repeated-name requirements must be indexed once per level.");
        Assert.InRange(allocated, 0, 4096L * items.Count + 65536);
    }

    /// <summary>
    /// FG-I1: groups of three callable contributions, the shape transitivity decides. Agreement reads
    /// the declaration, the declaring scope and the activation, never a value or a similar body, so
    /// the verdict must be the same in every written order of one multiset of contributions.
    /// </summary>
    private const string ThreeCallableProgram = """
        Same(f, f, f) = 0
        Inc(x) = x
        Twin(x) = x
        Ref = Inc
        Carrier = { Inc }
        One = 1
        Uno = 1
        Fwd(g) = Same(g, g, g)
        OneActivation(n) = {
            L(x) = n
            Same(L, L, L)
        }
        W(n, k) = {
            L(x) = n
            k(L)
        }
        TwoActivations(g) = {
            C(h) = Same(g, h, g)
            W(1, C)
        }
        Opened = {
            open { public F(x) = x }
            Same(F, F, F)
        }
        OpenedAgainstLocal = {
            open { public F(x) = x }
            Same(F, Inc, F)
        }
        Mid = {
            open Lib.Sub
            Lib = { public Sub = { public X(x) = x } }
            Inner = Same(X, X, X)
            Inner
        }

        """;

    [Theory]
    [InlineData("Fwd(Inc)", true)] // one retained declaration, forwarded, nothing evaluated
    [InlineData("OneActivation(1)", true)]
    [InlineData("W(1, TwoActivations)", false)] // one declaration, two activations, equal values
    [InlineData("Same(map, map, map)", true)]
    [InlineData("Opened", true)] // an anonymous ancestor below the opened block
    [InlineData("OpenedAgainstLocal", false)]
    [InlineData("Mid", true)] // a dotted open read from the anonymous lookup wrapper of a nested site
    public async Task CallableGroups_AgreeOnTheDeclarationAndItsActivation(string call, bool agrees)
    {
        var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(ThreeCallableProgram + call);
        if (agrees)
            Assert.Equal("ok 0", result.Outcome);
        else
            Assert.StartsWith("err TypeMismatch:", result.Outcome);
    }

    [Theory]
    [InlineData("Inc", "Inc", "Ref", true)] // a transparent reference is its target
    [InlineData("Ref", "Ref", "Ref", true)]
    [InlineData("Carrier", "Carrier", "Carrier", true)]
    [InlineData("Inc", "Inc", "Twin", false)] // equal bodies are distinct declarations
    [InlineData("Inc", "Inc", "Carrier", false)] // a carrier is its own declaration
    [InlineData("Ref", "Ref", "Carrier", false)]
    [InlineData("map", "map", "filter", false)]
    [InlineData("One", "One", "1", false)] // a value-only contribution beside a callable: a mixture, its VALUE equal or not
    [InlineData("One", "1", "Uno", false)] // nor does it hide a conflict between two identities
    [InlineData("One()", "1", "Uno()", true)] // explicit calls pass values: three value-only contributions, all 1
    [InlineData("One()", "1", "Inc(2)", false)] // …and unequal values are the ordinary ArityMismatch
    public async Task CallableGroups_AcceptOrRefuseEveryOrderOfOneMultiset(string a, string b, string c, bool agrees)
    {
        string[][] orders = [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]];
        foreach (var order in orders)
        {
            var result = await RepeatedNameConstraintTests.OnEveryRouteAsync(
                ThreeCallableProgram + $"Same({string.Join(", ", order)})");
            if (agrees)
                Assert.Equal("ok 0", result.Outcome);
            else if (c == "Inc(2)")
                Assert.StartsWith("err ArityMismatch:", result.Outcome);
            else
                Assert.StartsWith("err TypeMismatch:", result.Outcome);
        }
    }

    private sealed class CountingPatterns(IReadOnlyList<ParameterPattern> items) : IReadOnlyList<ParameterPattern>
    {
        public int Reads { get; private set; }
        public void Reset() => Reads = 0;
        public int Count => items.Count;
        public ParameterPattern this[int index] { get { Reads++; return items[index]; } }
        public IEnumerator<ParameterPattern> GetEnumerator()
        {
            for (var i = 0; i < Count; i++)
                yield return this[i];
        }
        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    }
}
