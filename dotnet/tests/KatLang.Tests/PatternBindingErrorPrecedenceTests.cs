using System.Numerics;
using System.Reflection;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// Model-C inspecting patterns visit the written head from left to right.
/// A repeated contribution is checked immediately and stops later patterns on failure.
/// Ordinary calls, callbacks and loop-state binding share the same rule.
/// </summary>
public class PatternBindingErrorPrecedenceTests
{
    private const string Definitions = "Bad = 1 / 0\nInc(y) = y + 1\n";

    /// <summary>
    /// Ordinary calls: the program, and the reason Lean reports (innermost payload plus the
    /// nested sequence-value groups it is attributed to).
    /// </summary>
    public static TheoryData<string, string> OrdinaryCalls => new()
    {
        // NEED-04: the second x is compared immediately, so the unequal repeated value is
        // reported before the later nested group is inspected. (Under the former D1 order a
        // later nested failure outranked it.)
        { "P((x, x, (a, b))) = a\nP((1, 2, 7))", "BadArity in []" },
        { "P((x, x, (a, b))) = a\nP((1, 2, (7, 8, 9)))", "BadArity in []" },
        { "P(x, x, (a, b)) = a\nP(1, 2, 7)", "BadArity in []" },
        { "P(x, x, (a, b)) = a\nP(1, 2, (7, 8, 9))", "BadArity in []" },
        // ...and before a later argument is demanded at all: Bad is never evaluated.
        { "P(x, x, (a, b)) = a\nP(1, 2, Bad)", "BadArity in []" },
        // A conflict INSIDE a nested group is part of binding that group.
        { "P((x, x), (a, b)) = a\nP((1, 2), 7)", "BadArity in []" },
        // Collecting lists, in written order: a prefix conflict comes before the suffix...
        { "P(x, x, *r, (a, b)) = a\nP(1, 2, 7)", "BadArity in []" },
        { "P(x, x, *r, (a, b)) = a\nP(1, 2, Bad)", "BadArity in []" },
        // ...a suffix occurrence is compared with the prefix as soon as it is visited...
        { "P(x, *r, x, (a, b)) = a\nP(1, 2, 7)", "BadArity in []" },
        { "P(x, *r, x, (a, b)) = a\nP(1, 2, (7, 8, 9))", "BadArity in []" },
        // ...and binding a collector demands none of its slice (NEED-07), so neither Bad nor
        // Inc is reached before the suffix x conflicts.
        { "P(x, *r, x) = x\nP(1, Bad, 2)", "BadArity in []" },
        { "P(x, *r, x) = x\nP(1, Inc, 2)", "BadArity in []" },
        // The first conflict in written order decides the kind (A and B are two callables
        // with the equal value 5). (Under the former D1 order the rightmost merge decided.)
        { Distinct + "P(x, x, f, f) = 0\nP(1, 2, A, B)", "BadArity in []" },
        { Distinct + "P(f, f, x, x) = 0\nP(A, B, 1, 2)", Identity },
        { Distinct + "P(x, x, (a, b), f, f) = 0\nP(1, 2, (3, 4), A, B)", "BadArity in []" },
        // A lone conflict is still the ordinary BadArity.
        { "P(x, x) = x\nP(1, 2)", "BadArity in []" },
        { "P(x, *r, x) = x\nP(1, 9, 2)", "BadArity in []" },
        // Across a collector, in written order: f's suffix occurrence is reached first, where
        // the identities A and B conflict (both x and f repeat across the collector)...
        { Distinct + "P(x, f, *r, f, x) = 0\nP(1, A, B, 2)", Identity },
        // ...and a callable-identity conflict across the collector is the type mismatch.
        { Distinct + "P(f, *r, f) = 0\nP(A, 9, B)", Identity },
        // NEED-04 (Option C): a repeated name's REFERENCE contributions are matched by identity
        // without any VALUE demand, so two references to Inc bind f and the unequal x is the
        // failure wherever it stands; a reference beside a value is the mixture, in either order
        // and across a collector, and the reference's VALUE is never demanded (formerly Bad's
        // division by zero and Inc's own value demand). The explicit call passes a value, so its
        // failure is the binding's.
        { "P(x, x, f, f) = 0\nP(1, 2, Inc, Inc)", "BadArity in []" },
        { "P(f, f, x, x) = 0\nP(Inc, Inc, 1, 2)", "BadArity in []" },
        { "P(x, x, (a, b), f, f) = 0\nP(1, 2, (3, 4), Inc, Inc)", "BadArity in []" },
        { "P(x, x, f, f) = 0\nP(1, 2, Bad, 7)", "BadArity in []" },
        { "P(f, f, (a, b)) = a\nP(7, Bad, 5)", Mixture },
        { "P(f, f, (a, b)) = a\nP(Bad, 7, 5)", Mixture },
        { "P(f, f, (a, b)) = a\nP(7, Bad(), 5)", "DivByZero in []" },
        { "P(x, f, *r, f, x) = 0\nP(1, Inc, Inc, 2)", "BadArity in []" },
        { "P(f, *r, f) = 0\nP(7, 9, Bad)", Mixture },
        { "P(f, *r, f) = 0\nP(7, 9, Bad())", "DivByZero in []" },
        { "P(f, *r, f) = 0\nP(Inc, 9, 7)", Mixture },
        // The first incompatibility in written order decides: the mixture of f precedes the unequal
        // x behind it, and the unequal x precedes the mixture of f behind it.
        { Distinct + "P(f, f, x, x) = 0\nP(A, 5, 1, 2)", Mixture },
        { Distinct + "P(x, x, f, f) = 0\nP(1, 2, A, 5)", "BadArity in []" },
    };

    /// <summary>
    /// NEED-04: a group of references to ONE callable matches by identity alone — no VALUE is
    /// demanded, so a body that ignores the name succeeds whatever the target's value would be
    /// (formerly each reference's own value demand failed the binding).
    /// </summary>
    [Theory]
    [InlineData("P(f, *r, f) = 0\nP(Inc, 9, Inc)")]
    [InlineData("P(*r, f, f) = 0\nP(Bad, Inc, Inc)")]
    [InlineData("P(f, f) = 0\nP(Bad, Bad)")]
    [InlineData("P(f, f, f) = 0\nP(Inc, Inc, Inc)")]
    public void ReferenceOnlyGroups_BindWithoutValueDemand(string program)
        => AssertDisplay(Definitions + program, "0");

    /// <summary>Two callables with the equal zero-argument value 5.</summary>
    private const string Distinct = "A = 5\nB = 5 + 0\n";

    /// <summary>
    /// The scalar 7 given to the sequence pattern <c>(a, b)</c>: the pattern's KIND mismatch
    /// (structural patterns open only their own kind; a scalar is never a one-item supply).
    /// </summary>
    private const string PairKindMismatch =
        "TypeMismatch(sequence pattern `(a, b)` expects a sequence value, but received numeric value 7) in []";

    private const string Identity = "TypeMismatch(Repeated bind equality requires the same callable identity) in []";

    /// <summary>A callable identity beside a value-only argument of one repeated name, in either order.</summary>
    private const string Mixture = "TypeMismatch(Repeated bind equality cannot mix a callable identity with a value) in []";

    /// <summary><c>Inc</c> passed bare: its own value demand, the arity rejection of <c>Inc(y)</c>.</summary>
    private const string IncValueDemand = "ArityMismatch(1, 0) in []";

    [Theory]
    [MemberData(nameof(OrdinaryCalls))]
    public void OrdinaryCalls_ReportTheFailureLeanReports(string program, string expectedReason)
    {
        var result = Run(Definitions + program);
        Assert.True(result.IsError, $"expected a binding failure for {program}");
        Assert.Equal(expectedReason, BindingReason(result.Error));
    }

    /// <summary>Callbacks bind through the counted binder in the same order.</summary>
    public static TheoryData<string, string> Callbacks => new()
    {
        { "P((x, x, (a, b))) = [a]\nmap([(1, 2, (7, 8, 9))], P)", "BadArity in []" },
        { "P((x, x, (a, b))) = [a]\n[(1, 2, 7)].map(P)", "BadArity in []" },
        { "P((x, x, (a, b))) = true\nfilter([(1, 2, 7)], P)", "BadArity in []" },
        { "R((x, x, (a, b)), acc) = acc\nreduce([(1, 2, 7)], R, 0)", "BadArity in []" },
        { "P((x, x), (a, b)) = [a]\nreduce([(1, 2)], P, 7)", "BadArity in []" },
        // The counted collecting list follows the same written-order inspection.
        { "P((x, *m, x, (a, b))) = [a]\nmap([(1, 9, 2, 7)], P)", "BadArity in []" },
        { "P((x, *m, x, (a, b))) = [a]\nmap([(1, 9, 2, (7, 8, 9))], P)", "BadArity in []" },
        { "P((x, x, *m, (a, b))) = [a]\nmap([(1, 2, 9, 7)], P)", "BadArity in []" },
        { "P((x, *m, x)) = [x]\nmap([(1, 9, 2)], P)", "BadArity in []" },
        // The reducer is an ordinary two-argument callback: a flat reducer needing three
        // items is the ordinary arity failure of `R(1, (9, 2, 7))`, while the reducer's
        // explicit accumulator pattern binds the accumulator's items through the same
        // order: the suffix x (2) conflicts with the prefix x (9) before (a, b) is visited.
        { "R(x, *m, x, (a, b)) = [a]\nreduce([1], R, (9, 2, 7))", "ArityMismatch(3, 2) in []" },
        { "R(e, (x, *m, x, (a, b))) = [a]\nreduce([1], R, (9, 3, 2, 7))", "BadArity in []" },
    };

    [Theory]
    [MemberData(nameof(Callbacks))]
    public void Callbacks_ReportTheFailureLeanReports(string program, string expectedReason)
    {
        var result = Run(Definitions + program);
        Assert.True(result.IsError, $"expected a binding failure for {program}");
        Assert.Equal(expectedReason, BindingReason(result.Error));
    }

    [Fact]
    public void LoopStateBinding_ReportsTheFailureLeanReports()
    {
        // Loop state binds through the ordinary binder: the unequal x of the first two state
        // slots is reported before the third slot's nested (a, b) is inspected.
        var result = Run("Step(x, x, (a, b)) = x, x, (a, b)\nrepeat(Step(1, 2, 7), 1)");
        Assert.True(result.IsError);
        Assert.Equal("BadArity in []", BindingReason(result.Error));
        var arity = Run("Step(x, x, (a, b)) = x, x, (a, b)\nrepeat(Step(1, 2, (7, 8, 9)), 1)");
        Assert.True(arity.IsError);
        Assert.Equal("BadArity in []", BindingReason(arity.Error));

        // The matching state binds; its three-slot final state is ONE loop result value (Q-26).
        AssertDisplay("Step(x, x, (a, b)) = x, x, (a, b)\nrepeat(Step(1, 1, (2, 3)), 1)", "(1, 1, (2, 3))");
    }

    [Fact]
    public void NestedGroupFailures_KeepTheirPatternWordingAndOuterFrames()
    {
        // The nested failure still renders against the WRITTEN group, and the call/callback
        // frames around it are unchanged.
        var direct = KatLangError.FromEvalError(Run("P((x, x, (a, b))) = a\nP((1, 1, (7, 8, 9)))").Error);
        Assert.Equal("Sequence pattern `(a, b)` expects 2 elements, but received 3 elements.", direct.Message);
        Assert.NotNull(direct.Span);

        var callback = Run("P((x, x, (a, b))) = [a]\nmap([(1, 1, (7, 8, 9))], P)");
        var frames = new List<string>();
        for (var current = callback.Error; current is EvalError.WithContext context; current = context.Inner)
            frames.Add(context.Context);
        Assert.Contains(frames, frame => frame.Contains("while evaluating map transform", StringComparison.Ordinal));
        Assert.Equal(direct.Message, KatLangError.FromEvalError(callback.Error).Message);

        // The demanded argument's own error keeps its location (the division in `Bad`).
        var retained = KatLangError.FromEvalError(Run(Definitions + "P(x, x, (a, b)) = a\nP(1, 1, Bad)").Error);
        var span = Assert.IsType<SourceSpan>(retained.Span);
        Assert.Equal(1, span.Start.Line);
    }

    // ── Retained one- and two-occurrence compatibility cases ────────────

    [Theory]
    [InlineData("P(x, x, (a, b)) = b\nP(1, 1, (2, 3))", "3")]
    [InlineData("P((x, x, (a, b))) = [x, a, b]\nP((1, 1, (2, 3)))", "[1, 2, 3]")]
    [InlineData("P(x, *r, x) = [x, r]\nP(1, 9, 1)", "[1, [9]]")]
    [InlineData("P(x, x, *r, (a, b)) = [x, r, a]\nP(1, 1, 5, 6, (7, 8))", "[1, [5, 6], 7]")]
    [InlineData("A = 5\nP(f, f) = f\nP(A, A)", "5")]
    [InlineData("A = 5\nP(f, f) = f()\nP(A, A)", "5")]
    [InlineData("Same((x, x)) = x\nmap([(1, 1), (2, 2)], Same)", "[1, 2]")]
    [InlineData("F((x, *m, x)) = m\nmap([(1, 9, 1)], F)", "[[9]]")]
    [InlineData("R((x, x), acc) = acc + x\nreduce([(1, 1), (2, 2)], R, 0)", "3")]
    [InlineData("Equal(x, x) = 1\nEqual(x, y) = 0\nEqual(1, 1), Equal(1, 2)", "1\n0")]
    [InlineData("R(e, (x, *m, x, (a, b))) = [a]\nreduce([1], R, (1, 9, 1, (7, 8)))", "[7]")]
    public void RepeatedEqualBinders_StillBind(string source, string expected)
        => AssertDisplay(source, expected);

    [Fact]
    public void RepeatedConflict_DemandsOnlyTheVisitedContributions()
    {
        // NEED-04 demands a contribution only when its pattern is visited: the second x
        // conflicts with the first, so the third argument is never demanded. (Formerly every
        // argument was evaluated, once each, left to right, before any pattern bound.)
        var ticks = new List<Decimal128>();
        var operations = HostOperations.Create(HostOperation.Create("Tick", (args, _) =>
        {
            ticks.Add(Assert.IsType<Result.Atom>(args[0]).Value);
            return args[0];
        }, "value"));
        var parsed = Parser.Parse("P(x, x, (a, b)) = a\nP(Tick(1), Tick(2), Tick(7))", new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors);
        var result = Evaluator.RunCounted(
            new Expr.AlgorithmExpr(parsed.Root), new RunScopedZeroArgPropertyResultCache(), hostOperations: operations);
        Assert.True(result.IsError);
        Assert.Equal("BadArity in []", BindingReason(result.Error));
        Assert.Equal([(Decimal128)1, 2], ticks);
    }

    [Theory]
    [InlineData("P((x, x, (a, b))) = [a]\nmap([(1, 2, (7, 8, 9))], P)")]
    [InlineData("P(x, x, (a, b)) = a\nP(1, 2, Bad)")]
    [InlineData("P(x, *r, x) = x\nP(1, Bad, 2)")]
    [InlineData("P(x, x, f, f) = 0\nP(1, 2, Inc, Inc)")]
    [InlineData("P(x, x) = x\nP(7, Bad)")]
    [InlineData("P(x, x) = x, x(5)\nP(1, Inc)")]
    [InlineData("K((x, x, (a, b))) = true\n[(1, 2, 7), (1, 1, (2, 3))].filter(K).count")]
    [InlineData("R(x, *m, x, (a, b)) = [a]\nreduce([1], R, (9, 2, 7))")]
    [InlineData("Step(x, x, (a, b)) = x, x, (a, b)\nrepeat(Step(1, 2, 7), 1)")]
    public async Task Precedence_AgreesAcrossGenericOptimizedAndAsyncExecution(string program)
    {
        var ast = AsyncEvaluationHarness.Ast(Definitions + program);
        var (generic, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: false);
        var (planned, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: true);
        var cache = new PassThroughAsyncZeroArgPropertyResultCache();
        var (asynchronous, _) = await AsyncEvaluationHarness
            .Complete(Evaluator.RunCountedObservedAsync(ast, zeroArgPropertyResultCache: cache));

        Assert.True(generic.IsError);
        var reason = BindingReason(generic.Error);
        Assert.Equal(reason, BindingReason(planned.Error));
        Assert.Equal(reason, BindingReason(asynchronous.Error));
        Assert.Equal(0, cache.SyncAccesses);
    }

    // ── Repeated-name satisfiability and ordered failure ────────────────────

    /// <summary>
    /// Argument multisets for one repeated name, with the ordered outcome of the listed spelling.
    /// NEED-04 (Option C): every occurrence projects its CALLABLE first, and the first occurrence
    /// chooses the comparison. References must carry the first one's identity and no VALUE is
    /// demanded; value-only arguments must equal the first one's value; an occurrence of the other
    /// kind is the mixture, before any VALUE of it is demanded. <c>Inc</c>, <c>Bad</c>,
    /// <c>A = 5</c> and <c>B = 6</c> are references (four different identities), <c>5</c>/<c>6</c>
    /// values only.
    /// </summary>
    public static TheoryData<string[], string> RepeatedNameMultisets => new()
    {
        // Inc beside a value is the mixture, and Inc's value is never demanded; beside A the two
        // identities conflict first.
        { ["Inc", "5", "A"], Mixture },
        { ["Inc", "A", "A"], Identity },
        { ["Inc", "5", "5", "A"], Mixture },
        // Unsatisfiable mixed sets: the ordered oracle below selects the first violated contract.
        { ["A", "B", "Inc"], Identity },
        { ["5", "6", "Inc"], "BadArity in []" },
        { ["5", "6", "Bad"], "BadArity in []" },
        // Never repaired, and never computed: a failing reference between two equal values.
        { ["5", "Inc", "5"], Mixture },
        { ["5", "Bad", "5"], Mixture },
        { ["A", "Bad", "A"], Identity },
        // Different identities before the value is reached.
        { ["A", "B", "5"], Identity },
        // A definition beside its own equal value: a mixture in every order (formerly bound to A).
        { ["A", "A", "5"], Mixture },
        { ["5", "5", "A"], Mixture },
        // Homogeneous groups bind in every order, and the body reads the first occurrence.
        { ["A", "A", "A"], "ok 5" },
        { ["5", "5", "5"], "ok 5" },
        { ["Bad", "Bad", "Bad"], "DivByZero in []" },
        { ["Inc", "Inc", "Inc"], IncValueDemand },
    };

    [Theory]
    [MemberData(nameof(RepeatedNameMultisets))]
    public void RepeatedNameVerdict_IsTheSameForEveryPermutation(string[] arguments, string expected)
    {
        // "Verdict" means success versus failure. The exact error below is checked against
        // written inspection order, rather than assumed equal across permutations.
        const string definitions = "A = 5\nB = 6\nBad = 1 / 0\nInc(y) = y + 1\n";
        var captures = string.Join(", ", Enumerable.Repeat("f", arguments.Length));
        Assert.Equal(expected, FirstConstraintOutcome(arguments));
        foreach (var permutation in Permutations(arguments))
        {
            var currentExpected = FirstConstraintOutcome(permutation);
            // Satisfiability is permutation invariant; the first failure and its category are not.
            Assert.Equal(expected == "ok 5", currentExpected == "ok 5");
            var call = $"P({string.Join(", ", permutation)})";
            Assert.Equal(currentExpected, Outcome(Run($"{definitions}P({captures}) = f\n{call}")));

            // The same multiset around a collecting parameter: the name spans the prefix and
            // the suffix, and each occurrence is compared when visited, in written order.
            var spread = $"P({permutation[0]}, 9, {string.Join(", ", permutation.Skip(1))})";
            var collecting = $"f, *r, {string.Join(", ", Enumerable.Repeat("f", arguments.Length - 1))}";
            Assert.Equal(currentExpected, Outcome(Run($"{definitions}P({collecting}) = f\n{spread}")));
        }
    }

    /// <summary>
    /// The ordered oracle: NEED-04's transitions over the written occurrences, then the body's read
    /// of the representative, which is the first occurrence.
    /// </summary>
    private static string FirstConstraintOutcome(string[] supplied)
    {
        static (string? Error, int Value) Demand(string item) => item switch
        {
            "Inc" => (IncValueDemand, 0),
            "Bad" => ("DivByZero in []", 0),
            "A" or "5" => (null, 5),
            _ => (null, 6),
        };
        static bool IsReference(string item) => item is "Inc" or "Bad" or "A" or "B";
        string? identity = null;
        int? anchor = null;
        foreach (var item in supplied)
        {
            if (IsReference(item))
            {
                // A reference in a value group: refused from its projection alone.
                if (anchor is not null) return Mixture;
                if (identity is { } earlier && earlier != item) return Identity;
                identity ??= item;
                continue;
            }

            // A value in a reference group: refused before its value is demanded.
            if (identity is not null) return Mixture;
            var value = Demand(item).Value;
            if (anchor is { } established && value != established) return "BadArity in []";
            anchor ??= value;
        }

        var read = Demand(supplied[0]);
        return read.Error ?? $"ok {read.Value}";
    }

    [Theory]
    [InlineData("P(x, x, *m, x, (a, b)) = a\nP(1, 2, 9, 1, 7)")]
    [InlineData("P(x, x, *m, x, (a, b)) = a\nP(1, 1, 9, 2, 7)")]
    [InlineData("P(x, x, *m, x, (a, b)) = a\nP(2, 1, 9, 1, 7)")]
    [InlineData("P((x, x, *m, x, (a, b))) = [a]\nmap([(1, 2, 9, 1, 7)], P)")]
    [InlineData("P((x, x, *m, x, (a, b))) = [a]\nmap([(1, 1, 9, 2, 7)], P)")]
    public void ThreeOccurrenceName_StopsAtTheFirstConflict(string program)
    {
        // Wherever the odd value stands, the first unequal occurrence of x is reported before
        // the later (a, b) — whose scalar 7 would be its kind mismatch — is ever inspected.
        var result = Run(program);
        Assert.True(result.IsError);
        Assert.Equal("BadArity in []", BindingReason(result.Error));
    }

    [Theory]
    [InlineData("P(f, f) = f\nP(Inc, A)", Identity)]
    [InlineData("P(f, f) = f\nP(A, Inc)", Identity)]
    // Two references to Inc match by identity; the BODY's read of f then demands Inc's value.
    [InlineData("P(f, f) = f\nP(Inc, Inc)", IncValueDemand)]
    [InlineData("P(f, f) = f\nP(A, A)", "ok 5")]
    [InlineData("P(f, f) = f\nP(A, 5)", Mixture)]
    [InlineData("P(f, f) = f\nP(5, A)", Mixture)]
    [InlineData("P(f, f) = f\nP(A(), 5)", "ok 5")]
    [InlineData("P(f, f) = f\nP(5, A())", "ok 5")]
    [InlineData("P(f, f) = f\nP(5, Inc)", Mixture)]
    [InlineData("P(f, f) = f\nP(Inc, 5)", Mixture)]
    // The binding itself fails, before the body runs: formerly (Inc, 5) was combined into
    // the value 5 with Inc's algorithm, so a body ignoring f gave 0 and `f(1)` invoked Inc.
    [InlineData("P(f, f) = 0\nP(Inc, 5)", Mixture)]
    [InlineData("P(f, f) = f(1)\nP(5, Inc)", Mixture)]
    [InlineData("P(f, f) = f()\nP(Inc, 5)", Mixture)]
    public void TwoOccurrenceNames_AgreeInOneKind(string program, string expected)
    {
        // A definition never agrees with a plain value, even its own (`P(A, 5)`, `P(5, A)`): the
        // other occurrence's value never completes it (Q-05), and since Option C it is not
        // compared with it either. The explicit call `A()` passes the value. Distinct callable
        // identities conflict without any value demand.
        Assert.Equal(expected, Outcome(Run("A = 5\nInc(y) = y + 1\n" + program)));
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    public void EqualValuesWithDifferentCallableIdentities_RejectEveryPermutation(int count)
    {
        // Both zero-argument values are 5. Invoking the first callable used to yield 5 or 6
        // according to argument order, even though the binding verdict was invariant. Every
        // permutation is refused by the first incompatibility it reaches: the two identities when
        // A and B lead, otherwise a callable beside the value 5.
        var arguments = new[] { "A", "B" }.Concat(Enumerable.Repeat("5", count - 2)).ToArray();
        var captures = string.Join(", ", Enumerable.Repeat("f", count));
        foreach (var permutation in Permutations(arguments))
        {
            var source = "A(*xs) = 5\nB(*xs) = 5 + xs.count\n"
                + $"P({captures}) = f(1)\nP({string.Join(", ", permutation)})";
            var result = Run(source);
            Assert.True(result.IsError, source);
            var expected = permutation[0] != "5" && permutation[1] != "5" ? Identity : Mixture;
            Assert.True(expected == BindingReason(result.Error), $"{source}\nexpected: {expected}\nactual:   {BindingReason(result.Error)}");
        }
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(8)]
    public void SuccessfulPermutations_PreserveValueCallableAndCallbackChannels(int count)
    {
        // A successful group is one callable throughout: B itself, with the transparent alias
        // spelling at no position and then at each one, the first included.
        var captures = string.Join(", ", Enumerable.Repeat("f", count));
        for (var aliased = -1; aliased < count; aliased++)
        {
            var arguments = Enumerable.Repeat("B", count).ToArray();
            if (aliased >= 0) arguments[aliased] = "Alias";
            AssertDisplay("B(*xs) = 5 + xs.count\nAlias = B\n"
                + $"P({captures}) = [f, f.count, f(1), map([7], f)]\nP({string.Join(", ", arguments)})",
                "[5, 1, 6, [6]]");
        }
    }

    [Theory]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(8)]
    public void CallablesBesideEqualValues_AreRefusedWhereverTheyStand(int count)
    {
        // Until Option C these groups bound B: its value 5 equals every plain 5. Every pair of
        // callable positions is now the mixture, whichever kind comes first.
        var captures = string.Join(", ", Enumerable.Repeat("f", count));
        var arguments = new string[count];
        for (var first = 0; first < count; first++)
        for (var second = first + 1; second < count; second++)
        {
            Array.Fill(arguments, "5");
            arguments[first] = arguments[second] = "B";
            var source = "B(*xs) = 5 + xs.count\n"
                + $"P({captures}) = [f, f.count, f(1), map([7], f)]\nP({string.Join(", ", arguments)})";
            var result = Run(source);
            Assert.True(result.IsError, source);
            Assert.True(Mixture == BindingReason(result.Error), $"{source}\nactual: {BindingReason(result.Error)}");
        }
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(8)]
    public void GenuineAliases_PreserveEveryChannelInEveryCallablePosition(int count)
    {
        var captures = string.Join(", ", Enumerable.Repeat("f", count));
        for (var first = 0; first < count; first++)
        for (var second = 0; second < count; second++)
        {
            if (first == second) continue;
            // Every other position holds one of the two spellings as well: a group is one kind.
            var supplied = Enumerable.Repeat((first + second) % 2 == 0 ? "A" : "Alias", count).ToArray();
            supplied[first] = "A";
            supplied[second] = "Alias";
            var root = EvaluatorTestSupport.ParseValidRoot("A(*xs) = 5 + xs.count\nAlias(*xs) = 5 + xs.count\n"
                + $"P({captures}) = [f, f.count, f(1), map([7], f)]\nP({string.Join(", ", supplied)})");
            var callable = root.Properties.Single(p => p.Name == "A").Value;
            // Host aliases share one declaration. This also tests a rebuilt view
            // of that declaration, rather than accidentally comparing one reference.
            root = root with { Properties = root.Properties.Select(p => p.Name == "Alias"
                ? p with { Value = callable with { } } : p).ToArray() };
            var result = Evaluator.RunCounted(new Expr.AlgorithmExpr(root));
            Assert.Equal("ok raw=L[5, 1, 6, L[6]] n=1", AsyncEvaluationHarness.NeutralOf(result));
        }
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(8)]
    public async Task ForwardedAliases_PreserveCompleteBindingAcrossExecutionStrategies(int count)
    {
        var captures = string.Join(", ", Enumerable.Repeat("f", count));
        // The middle occurrences are forwarded references too: a group is one kind.
        var middle = string.Concat(Enumerable.Repeat(", left", count - 2));
        var ast = AsyncEvaluationHarness.Ast("A(*xs) = 5 + xs.count\n"
            + $"P({captures}) = [f, f.count, f(1), map([7], f)]\n"
            + $"Both(left, right) = [P(left{middle}, right), P(right{middle}, left)]\n"
            + "Share(original) = Both(original, original)\nShare(A)");
        var (generic, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: false);
        var (optimized, _) = Evaluator.RunCountedObserved(ast);
        var asyncResult = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedAsync(
            ast, new PassThroughAsyncZeroArgPropertyResultCache()));
        const string expected = "ok raw=L[L[5, 1, 6, L[6]], L[5, 1, 6, L[6]]] n=1";
        Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(generic));
        Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(optimized));
        Assert.Equal(expected, AsyncEvaluationHarness.NeutralOf(asyncResult));
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    public void CountedBinder_RejectsEqualValuesWithDifferentCountsInEveryPosition(int count)
    {
        // Exercise the actual counted pattern binder with noncanonical host-side
        // inputs. Surface callback supply normally re-counts these values first.
        var bind = typeof(Evaluator).GetMethod("EvalResolvedCallbackCallCounted", BindingFlags.Static | BindingFlags.NonPublic)!;
        var patterns = Enumerable.Range(0, count).Select(_ => (ParameterPattern)new CaptureParameterPattern("f")).ToArray();
        for (var changed = 0; changed < count; changed++)
        {
            var inputs = new Evaluator.CountedResult[count];
            for (var index = 0; index < count; index++)
                inputs[index] = new Evaluator.CountedResult(new Result.Atom(5), index == changed ? 2 : 1);
            var callee = new Algorithm.User(null, patterns, [], [], [new Expr.Num(7)]);
            var result = (EvalResult<Evaluator.CountedResult>)bind.Invoke(null, [callee, inputs, Evaluator.EvalCtx.Empty,
                Array.Empty<(string Name, Result Value)>(), "P"])!;
            Assert.True(result.IsError);
            // NEED-04's value verdict: the binder's BadArity, under the context naming the
            // repeated parameter (wording only, Q-27).
            var context = Assert.IsType<EvalError.WithContext>(result.Error);
            Assert.IsType<EvalError.BadArity>(context.Inner);
            Assert.Equal("repeated parameter 'f' requires equal arguments: Bad arity", KatLangError.FromEvalError(result.Error).Message);
        }
    }

    [Theory]
    [InlineData("P(f, *r, f) = f(1)\nP(A, 9, B)", Identity)]
    [InlineData("P(f, *r, f) = f(1)\nP(B, 9, A)", Identity)]
    [InlineData("P(f, f, *r, f) = f(1)\nP(A, B, 9, 5)", Identity)]
    [InlineData("P(f, *r, f, f) = f(1)\nP(A, 9, B, 5)", Identity)]
    // A value leads: the first callable behind the collector is the mixture, before B meets A.
    [InlineData("P(f, *r, f, f) = f(1)\nP(5, 9, B, A)", Mixture)]
    [InlineData("P(f, *r, f, f) = f(1)\nP(A, 9, 5, B)", Mixture)]
    public async Task DifferentCallableIdentities_AreCheckedAcrossCollectorsAndAsync(string program, string expected)
    {
        var ast = AsyncEvaluationHarness.Ast("A(*xs) = 5\nB(*xs) = 5 + xs.count\n" + program);
        var (generic, _) = Evaluator.RunCountedObserved(ast, enableOptimizations: false);
        var (optimized, _) = Evaluator.RunCountedObserved(ast);
        var asyncResult = await AsyncEvaluationHarness.Complete(Evaluator.RunCountedAsync(
            ast, new PassThroughAsyncZeroArgPropertyResultCache()));
        Assert.Equal(expected, BindingReason(generic.Error));
        Assert.Equal(expected, BindingReason(optimized.Error));
        Assert.Equal(expected, BindingReason(asyncResult.Error));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void CallableIdentity_DistinguishesDeclarationsButPreservesRecordCopies(bool copy)
    {
        Algorithm.User Make() => new(null,
            [new CaptureParameterPattern("xs", Kind: ParameterKind.Collecting)], [], [], [new Expr.Num(5)]);
        var first = Make();
        var second = copy ? first with { } : Make();
        var repeated = new Algorithm.User(null,
            [new CaptureParameterPattern("f"), new CaptureParameterPattern("f")], [], [],
            [new Expr.Call(new Expr.Param("f"), [new Expr.Num(1)])]);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("A", first), new Property("B", second), new Property("P", repeated)],
            [new Expr.Call(new Expr.Resolve("P"), [new Expr.Resolve("A"), new Expr.Resolve("B")])])));
        if (copy)
            Assert.Equal(new Result.Atom(5), result.Value);
        else
            Assert.Equal("TypeMismatch(Repeated bind equality requires the same callable identity) in []",
                BindingReason(result.Error));
    }

    [Fact]
    public void SameNestedDeclaration_InDifferentActivations_IsNotTheSameCallable()
    {
        const string source = "P(f, f) = f(1)\nOuter(n, previous) = {\n"
            + "  Inner(*xs) = 5 + n * xs.count\n"
            + "  if(n == 1, Outer(2, Inner), P(previous, Inner))\n}\nOuter(1, 0)";
        var result = Run(source);
        Assert.Equal("TypeMismatch(Repeated bind equality requires the same callable identity) in []",
            BindingReason(result.Error));
    }

    [Fact]
    public void StructuralDotMember_SuppliesOneIdentity_DirectAndForwarded()
    {
        AssertDisplay("Obj = { public V = 5 }\nP(f, f) = f\nP(Obj.V, Obj.V)", "5");
        AssertDisplay("Obj = { public V = 5 }\nP(f, f) = f()\nPass(g) = P(g, g)\nPass(Obj.V)", "5");
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void LargeCollector_MaterializationLimitPrecedesOnlyCrossCollectorConflicts(bool prefixConflict)
    {
        var x = new CaptureParameterPattern("x");
        var r = new CaptureParameterPattern("r", Kind: ParameterKind.Collecting);
        var callee = new Algorithm.User(null, prefixConflict ? [x, x, r] : [x, r, x], [], [], [new Expr.Param("x")]);
        var middle = Enumerable.Repeat<Expr>(new Expr.Num(0), EvaluationLimits.MaxSupportedCollectionItems + 1);
        Expr[] arguments = prefixConflict
            ? [new Expr.Num(1), new Expr.Num(2), .. middle]
            : [new Expr.Num(1), .. middle, new Expr.Num(2)];
        var result = Evaluator.Run(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("P", callee)], [new Expr.Call(new Expr.Resolve("P"), arguments)])));
        Assert.True(result.IsError);
        var error = result.Error;
        while (error is EvalError.WithContext context)
            error = context.Inner;
        Assert.IsType<EvalError.BadArity>(error);
    }

    private static IEnumerable<string[]> Permutations(string[] items)
    {
        if (items.Length <= 1)
        {
            yield return items;
            yield break;
        }

        for (var index = 0; index < items.Length; index++)
        {
            var rest = items.Where((_, position) => position != index).ToArray();
            foreach (var tail in Permutations(rest))
                yield return [items[index], .. tail];
        }
    }

    private static string Outcome(EvalResult<Result> result)
        => result.IsError
            ? BindingReason(result.Error)
            : Result.ValueComparer.Equals(result.Value, new Result.Atom(5))
                ? "ok 5"
                : $"ok {AsyncEvaluationHarness.NeutralOf(result)}";

    // ── Host-built shapes the parser never produces ─────────────────────────

    [Fact]
    public void SecondCollectingCapture_IsIllegalBeforeEvaluation()
    {
        // Two collecting captures at one pattern level are a rejected signature (X-02,
        // ParameterPattern.FindSignatureViolation; Lean signatureViolation?): the parser rejects
        // the written shape, formula lifting an inferred one, and the pre-evaluation validation
        // this host-built one — before any argument binds, never a binder allocation around two
        // collectors (formerly the second one bound as an ordinary suffix pattern).
        var callee = new Algorithm.User(
            Parent: null,
            ParameterPatterns:
            [
                new SequenceValueParameterPattern([
                    new CaptureParameterPattern("a", Kind: ParameterKind.Collecting),
                    new CaptureParameterPattern("b", Kind: ParameterKind.Collecting)]),
            ],
            Opens: [],
            Properties: [],
            Output: [new Expr.ListLiteral([new Expr.Param("a")])]);

        foreach (var item in new Expr[] { new Expr.EmptySequence(0), new Expr.Capture([new Expr.Num(1), new Expr.Num(2)]), new Expr.Num(7) })
        {
            var illegal = Assert.IsType<EvalError.IllegalInEval>(RunHostMap(callee, item).Error);
            Assert.Equal("Only one collecting binding is allowed per pattern level.", illegal.Reason);
        }
    }

    // ── Helpers ─────────────────────────────────────────────────────────────

    private static EvalResult<Result> Run(string source)
        => Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));

    private static EvalResult<Result> RunHostMap(Algorithm.User callee, Expr item)
        => Evaluator.Run(new Expr.AlgorithmExpr(new Algorithm.User(
            Parent: null,
            ParameterPatterns: [],
            Opens: [],
            Properties: [new Property("P", callee)],
            Output: [new Expr.Call(new Expr.Resolve("map"), [new Expr.ListLiteral([item]), new Expr.Resolve("P")])])));

    private static void AssertDisplay(string source, string expected)
        => Assert.Equal(
            expected,
            Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).ToDisplayString().ReplaceLineEndings("\n"));

    /// <summary>
    /// The innermost error with its full structured payload, plus the nested sequence-value
    /// groups the failure is attributed to — everything but the outer call/callback frames.
    /// </summary>
    private static string BindingReason(EvalError error)
    {
        var groups = new List<string>();
        while (error is EvalError.WithContext context)
        {
            if (context.ErrorContext is SequenceValueParameterBindingContext group)
                groups.Add(group.PatternDisplayName);
            error = context.Inner;
        }

        var payload = error switch
        {
            EvalError.ArityMismatch arity => $"ArityMismatch({arity.Expected}, {arity.Actual})",
            EvalError.TypeMismatch mismatch => $"TypeMismatch({mismatch.Message})",
            EvalError.BadArity => "BadArity",
            EvalError.DivByZero => "DivByZero",
            _ => $"{error.GetType().Name}[{error.Code}]",
        };
        return $"{payload} in [{string.Join(", ", groups)}]";
    }
}
