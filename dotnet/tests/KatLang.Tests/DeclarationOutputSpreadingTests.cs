using KatLang.Evaluation.Caching;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// DECLARATION-LEVEL OUTPUT SPREADING, the static form (November 2026). A declaration written with a postfix
/// <c>*</c> after its name or parameter list (<c>A* = x, y</c>, <c>A(x, y)* = x, y</c>) changes no algorithm;
/// the front end spreads every eligible call that statically resolves to it, exactly where a written <c>*</c>
/// would stand. The oracle: a marked program elaborates to the SAME tree as its explicit counterpart — the
/// markers removed and <c>*</c> written after each eligible call — compared through the Lean encoding (which
/// ignores spans and the marker metadata); where the counterpart needs different source (lifted and forwarded
/// calls), value, rows, errors, <c>tick()</c> effects and step counts agree on the generic, optimized and async
/// routes instead. Behavioral cases run on every route (<see cref="SixRouteAgreement"/>).
/// </summary>
public class DeclarationOutputSpreadingTests
{
    private const string Shared = "A(x, y)* = x, y\nAdd(x, y) = x + y\nFib(a, b)* = b, a + b\n";

    /// <summary>The program with the shared declarations, placed after a leading <c>open</c> (the body's preamble).</summary>
    private static string WithShared(string program)
        => program.StartsWith("open ", StringComparison.Ordinal)
            ? program[..(program.IndexOf('\n') + 1)] + Shared + program[(program.IndexOf('\n') + 1)..]
            : Shared + program;

    private static string Summarize(SixRouteAgreement.Observation outcome)
        => outcome.Kind == "ok"
            ? $"ok {outcome.Value}"
            : $"{outcome.Kind} {string.Join(" | ", outcome.Errors.Select(static error => error[..error.IndexOf(':')]))}";

    private static async Task<string> SummaryOnEveryRoute(string source)
        => Summarize(await SixRouteAgreement.OnEveryRouteAsync(source));

    // ── The specified results (the task's table, every row) ──

    public static TheoryData<string, string> SpecifiedRows => new()
    {
        { "A(1, 2)\nA(3, 4)", "ok S[1, 2, 3, 4]" },
        { "B = A\nB(3, 4)", "ok S[3, 4]" },
        { "Add(A(1, 2))", "ok 3" },
        { "[A(1, 2), A(3, 4)]", "ok L[1, 2, 3, 4]" },
        { "(A(1, 2), 5)", "ok S[1, 2, 5]" },
        { "count([A(1, 2)])", "ok 2" },
        { "count(A(1, 2))", "err ArityMismatch" },
        { "if(true, A(1, 2), 0)", "err ArityMismatch" },
        { "A(1, 2)[0]", "ok 1" },
        { "first(A(1, 2))", "err ArityMismatch" },
        { "A(1, 2).first", "err ArityMismatch" },
        { "count((A(1, 2)))", "err ArityMismatch" },
        { "count({ A(1, 2) })", "ok 2" },
        { "Apply(f) = Add(f(1, 2))\nApply(A)", "err ArityMismatch" },
        { "W(x, y) = A(x, y)\nAdd(W(1, 2))", "err ArityMismatch" },
        { "V = A(1, 2)\nAdd(V)", "err ArityMismatch" },
        { "V = A(1, 2)\nAdd(V*)", "ok 3" },
        { "S = [A]\nS(1, 2)", "ok L[1, 2]" },
        { "C = count(A)\nC(1, 2)", "err ArityMismatch" },
        { "Fib(0, 1)\nFib(0, 1).repeat(10)", "err ArityMismatch" },
        { "F(a, b) = Fib(a, b)\nF(0, 1).repeat(10)", "ok S[55, 89]" },
        { "Step(a, b) = Fib(a, b)\nStep(0, 1).repeat(3)", "ok S[2, 3]" },
        { "{ Fib(0, 1) }.repeat(10)", "err NotAnAlgorithm" },
        { "Pair(x, y)* = [x, y]\nCall12(f) = f(1, 2)\nCall12(Pair)", "ok L[1, 2]" },
        { "open Lib\nLib = {\npublic Pair(x, y)* = x, y\n}\ncount(Pair(1, 2))", "err ArityMismatch" },
        { "D(x, y)* = x / y, y\nFirstOf(a, *rest) = a\nFirstOf(5, D(1, 0))", "err DivisionByZero" },
        { "G* = [[1, 2], [3]]\n[G()]\n(G(), 9)", "ok S[L[L[1, 2], L[3]], S[L[1, 2], L[3], 9]]" },
        { "Z(x)* = ()\n[Z(1), 7]", "ok L[7]" },
        { "R(a, b)* = range(a, b)\nR(1, 3)", "ok S[1, 2, 3]" },
    };

    [Theory]
    [MemberData(nameof(SpecifiedRows))]
    public async Task SpecifiedRow_HasItsResult_OnEveryRoute(string program, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(WithShared(program)));

    /// <summary>The same rows without any marker keep today's results: only the marker changes them.</summary>
    public static TheoryData<string, string> UnmarkedControls => new()
    {
        { "A(x, y) = x, y\nS = [A]\nS(1, 2)", "ok L[S[1, 2]]" },
        { "A(x, y) = x, y\nC = count(A)\nC(1, 2)", "ok 2" },
        { "Fib(a, b) = b, a + b\nStep(a, b) = Fib(a, b)\nStep(0, 1).repeat(3)", "err ArityMismatch" },
        { "open Lib\nLib = {\npublic Pair(x, y) = x, y\n}\ncount(Pair(1, 2))", "ok 2" },
        { "D(x, y) = x / y, y\nFirstOf(a, *rest) = a\nFirstOf(5, D(1, 0))", "ok 5" },
        { "A(x, y) = x, y\ncount(A(1, 2))", "ok 2" },
    };

    [Theory]
    [MemberData(nameof(UnmarkedControls))]
    public async Task UnmarkedControl_KeepsTodaysResult(string program, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(program));

    // ── The oracle: the explicit counterpart elaborates to the same tree ──

    public static TheoryData<string, string> ExplicitCounterparts => new()
    {
        // Whole output rows, an alias's call, argument slots of a user callee and a builtin, `if` included.
        { "A(x, y)* = x, y\nA(1, 2)\nA(3, 4)", "A(x, y) = x, y\nA(1, 2)*\nA(3, 4)*" },
        { "A(x, y)* = x, y\nB = A\nB(3, 4)", "A(x, y) = x, y\nB = A\nB(3, 4)*" },
        { "A(x, y)* = x, y\nB = A\nC = B\n[C(1, 2)]", "A(x, y) = x, y\nB = A\nC = B\n[C(1, 2)*]" },
        { "A(x, y)* = x, y\nAdd(x, y) = x + y\nAdd(A(1, 2))", "A(x, y) = x, y\nAdd(x, y) = x + y\nAdd(A(1, 2)*)" },
        { "A(x, y)* = x, y\ncount(A(1, 2))", "A(x, y) = x, y\ncount(A(1, 2)*)" },
        { "A(x, y)* = x, y\nif(true, A(1, 2), 0)", "A(x, y) = x, y\nif(true, A(1, 2)*, 0)" },
        // List and group elements, a block row, a selector slot, a deconstruction right-hand side.
        { "A(x, y)* = x, y\n[A(1, 2), A(3, 4)]", "A(x, y) = x, y\n[A(1, 2)*, A(3, 4)*]" },
        { "A(x, y)* = x, y\n(A(1, 2), 5)", "A(x, y) = x, y\n(A(1, 2)*, 5)" },
        { "A(x, y)* = x, y\ncount({ A(1, 2) })", "A(x, y) = x, y\ncount({ A(1, 2)* })" },
        { "A(x, y)* = x, y\nL = [10, 20, 30]\nL[A(0, 1)]", "A(x, y) = x, y\nL = [10, 20, 30]\nL[A(0, 1)*]" },
        { "A(x, y)* = x, y\na, b = A(1, 2)\na + b", "A(x, y) = x, y\na, b = A(1, 2)*\na + b" },
        // The operand of a written `*` (chained spread), and positions that stay one value.
        { "A(x, y)* = x, y\n[A(1, 2)*]", "A(x, y) = x, y\n[A(1, 2)**]" },
        { "A(x, y)* = x, y\nA(1, 2)[0]", "A(x, y) = x, y\nA(1, 2)[0]" },
        { "A(x, y)* = x, y\nA(1, 2) == A(1, 2)", "A(x, y) = x, y\nA(1, 2) == A(1, 2)" },
        { "A(x, y)* = x, y\nA(1, 2).string", "A(x, y) = x, y\nA(1, 2).string" },
        // The receiver of an extension-call edge is lowered as the parser lowers a written `R*.F(args)`.
        { "A(x, y)* = x, y\nA(1, 2).first", "A(x, y) = x, y\nA(1, 2)*.first" },
        { "A(x, y)* = x, y\nF(a, b, c) = a + b + c\nA(1, 2).F(3)", "A(x, y) = x, y\nF(a, b, c) = a + b + c\nA(1, 2)*.F(3)" },
        { "A(x, y)* = x, y\nAdd(x, y) = x + y\n5.Add(A(1, 2))", "A(x, y) = x, y\nAdd(x, y) = x + y\n5.Add(A(1, 2)*)" },
        // An extension call to a marked declaration is itself a call to it.
        { "Dup(x)* = x, x\n[3.Dup]", "Dup(x) = x, x\n[3.Dup*]" },
        // Member paths, opened members, families, zero-parameter declarations, carriers.
        { "Box = {\npublic P(x, y)* = x, y\n}\n[Box.P(1, 2), (Box.P)(3, 4)]", "Box = {\npublic P(x, y) = x, y\n}\n[Box.P(1, 2)*, (Box.P)(3, 4)*]" },
        { "open Lib\nLib = {\npublic P(x, y)* = x, y\n}\n[P(1, 2)]", "open Lib\nLib = {\npublic P(x, y) = x, y\n}\n[P(1, 2)*]" },
        { "F(0)* = 0, 0\nF(n)* = n, n * 10\n[F(0), F(2)]", "F(0) = 0, 0\nF(n) = n, n * 10\n[F(0)*, F(2)*]" },
        { "P* = 1, 2\n[P, P()]", "P = 1, 2\n[P, P()*]" },
        { "A(x, y)* = x, y\nB* = { A }\n[B(1, 2)]", "A(x, y) = x, y\nB = { A }\n[B(1, 2)*]" },
        { "A(x, y)* = x, y\nB = { A }\n[B(1, 2)]", "A(x, y) = x, y\nB = { A }\n[B(1, 2)]" },
        // Routes the front end cannot see never spread.
        { "A(x, y)* = x, y\nApply(f) = [f(1, 2)]\nApply(A)", "A(x, y) = x, y\nApply(f) = [f(1, 2)]\nApply(A)" },
        { "A(x, y)* = x, y\nUse(f) = {\nG = f\n[G(1, 2)]\n}\nUse(A)", "A(x, y) = x, y\nUse(f) = {\nG = f\n[G(1, 2)]\n}\nUse(A)" },
        // A marked call written inside an unmarked wrapper spreads where it stands; calls to the wrapper do not.
        { "A(x, y)* = x, y\nW(x, y) = A(x, y)\n[W(1, 2)]", "A(x, y) = x, y\nW(x, y) = A(x, y)*\n[W(1, 2)]" },
        // Nested and public declarations.
        { "Outer = {\npublic In(x)* = x, x\n[In(1)]\n}\nOuter", "Outer = {\npublic In(x) = x, x\n[In(1)*]\n}\nOuter" },
        // A spread slot makes the positions after it unknown to the argument roles, inserted or written alike: `Inc` in
        // `reduce`'s initial slot stays a callable after a spread collection (Codex review round 1), under a closed list, in
        // an inferring body (whose signature selection reads the same roles) and through a lowered receiver.
        {
            "P* = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH(x) = reduce(P(), Add, Inc)\nH(5)",
            "P = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH(x) = reduce(P()*, Add, Inc)\nH(5)"
        },
        {
            "P* = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = reduce(P(), Add, Inc)\n[H]",
            "P = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = reduce(P()*, Add, Inc)\n[H]"
        },
        {
            "P* = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = P().reduce(Add, Inc)\n[H]",
            "P = [[1]]\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = P()*.reduce(Add, Inc)\n[H]"
        },
    };

    [Theory]
    [MemberData(nameof(ExplicitCounterparts))]
    public async Task MarkedProgram_IsItsExplicitCounterpart(string marked, string explicitSpreads)
    {
        var markedRoot = SourceProvenance.ParseValid(marked).Root;
        var explicitRoot = SourceProvenance.ParseValid(explicitSpreads).Root;
        Assert.Equal(LeanAstEncoder.EncodeProgram(explicitRoot), LeanAstEncoder.EncodeProgram(markedRoot));

        // The same tree runs the same way on every route; only an error's wording may gain the marker's note.
        var markedOutcome = await SixRouteAgreement.OnEveryRouteAsync(marked);
        var explicitOutcome = await SixRouteAgreement.OnEveryRouteAsync(explicitSpreads);
        Assert.Equal(explicitOutcome.Kind, markedOutcome.Kind);
        Assert.Equal(explicitOutcome.Value, markedOutcome.Value);
        Assert.Equal(explicitOutcome.Errors.Select(WithoutNotes), markedOutcome.Errors.Select(WithoutNotes));
    }

    /// <summary>
    /// A rendered error (<c>Code: message @ span</c>) without the marker's note and without the span's END, which
    /// the written star of the explicit counterpart moves one column: the code, the message and the start remain.
    /// </summary>
    private static string WithoutNotes(string rendered)
    {
        var at = rendered.LastIndexOf(" @ ", StringComparison.Ordinal);
        var message = rendered[..at];
        var note = message.IndexOf("\nNote: `", StringComparison.Ordinal);
        if (note >= 0)
            message = message[..note];
        var span = rendered[(at + 3)..];
        var comma = span.IndexOf(',');
        return message + " @ " + (comma < 0 ? span : span[..comma]);
    }

    // ── Lifted and forwarded calls: the counterpart needs different source ──

    public static TheoryData<string, string> SynthesizedCounterparts => new()
    {
        // Formula lifting: a lifted call spreads like a written one.
        { "A(x, y)* = x, y\nS = [A]\nS(1, 2), S(3, 4)", "A(x, y) = x, y\nS(x, y) = [A(x, y)*]\nS(1, 2), S(3, 4)" },
        { "A(x, y)* = x, y\nC = count(A)\nC(1, 2)", "A(x, y) = x, y\nC(x, y) = count(A(x, y)*)\nC(1, 2)" },
        { "T(x)* = x, tick()\nU = [T, T]\nU(5), U(6)", "T(x) = x, tick()\nU(x) = [T(x)*, T(x)*]\nU(5), U(6)" },
        // Bare forwarding: the forwarded call is the body's row.
        { "A(x, y)* = x, y\nG(x, y) = A\nG(1, 2), [G(3, 4)]", "A(x, y) = x, y\nG(x, y) = A(x, y)*\nG(1, 2), [G(3, 4)]" },
        // An operand position stays one value whether the call is written or lifted.
        { "A(x, y)* = x, y\nH = [A][0]\nH(1, 2)", "A(x, y) = x, y\nH(x, y) = [A(x, y)*][0]\nH(1, 2)" },
    };

    [Theory]
    [MemberData(nameof(SynthesizedCounterparts))]
    public async Task SynthesizedCall_SpreadsLikeItsWrittenCounterpart(string marked, string explicitSpreads)
    {
        Assert.Equal(await SummaryOnEveryRoute(explicitSpreads), await SummaryOnEveryRoute(marked));
        foreach (var route in new[] { 0, 1, 2 })
        {
            var markedRun = await ObserveRoute(marked, route);
            var explicitRun = await ObserveRoute(explicitSpreads, route);
            Assert.Equal(explicitRun, markedRun);
        }
    }

    /// <summary>Value or error code, <c>tick()</c> count and consumed steps on the generic (0), optimized (1) or async (2) evaluator.</summary>
    private static async Task<string> ObserveRoute(string source, int route)
    {
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (result, budget) = route switch
        {
            0 => Evaluator.RunCountedObserved(program, enableOptimizations: false),
            1 => Evaluator.RunCountedObserved(program, enableOptimizations: true),
            _ => await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()),
        };
        var outcome = result.IsError ? $"err {result.Error.Code}" : $"ok {SixRouteAgreement.Neutral(result.Value.Value)}";
        return $"{outcome} ticks={budget.TickCount} steps={budget.ConsumedSteps}";
    }

    // ── The oracle for calls formula lifting creates (owner decision D2) ──
    // The counterpart of a lifted call writes `*` after the bare reference: `reduce(P*, Add, Inc)`.

    private const string Reducers = "Add(a, b) = a + b\nInc(x) = x + 1\nPos(x) = x > 0\n";

    private static string Encoding(string source) => LeanAstEncoder.EncodeProgram(SourceProvenance.ParseValid(source).Root);

    /// <summary>A rendered error without the marker's note and without its span (a counterpart's source shifts columns).</summary>
    private static string CodeAndMessage(string rendered)
    {
        var message = rendered[..rendered.LastIndexOf(" @ ", StringComparison.Ordinal)];
        var note = message.IndexOf("\nNote: `", StringComparison.Ordinal);
        return note < 0 ? message : message[..note];
    }

    /// <summary>The two programs elaborate to one tree (Lean encodings) and run alike on every route.</summary>
    private static async Task AssertOneProgram(string expected, string actual)
    {
        Assert.Equal(Encoding(expected), Encoding(actual));
        var expectedOutcome = await SixRouteAgreement.OnEveryRouteAsync(expected);
        var actualOutcome = await SixRouteAgreement.OnEveryRouteAsync(actual);
        Assert.Equal(expectedOutcome.Kind, actualOutcome.Kind);
        Assert.Equal(expectedOutcome.Value, actualOutcome.Value);
        Assert.Equal(expectedOutcome.Errors.Select(CodeAndMessage), actualOutcome.Errors.Select(CodeAndMessage));
    }

    /// <summary>
    /// The marked declaration, the formula with a BARE reference to it, and the outcome all three spellings share: the
    /// marked lifted form, the marked explicit call, and the unmarked explicit <c>*</c>. Every builtin whose slot roles
    /// depend on the position (a value slot of a builtin that also has a callable slot: <c>reduce</c>'s initial value, a
    /// surplus slot of <c>map</c> and <c>filter</c>, and loop control/surplus slots), <c>if</c> as the control, and the receiver spelling.
    /// </summary>
    public static TheoryData<string, string, string, string> LiftedCallFamily => new()
    {
        // `reduce`: after the spread collection, `Inc` in the initial slot is no value any more, so it is not lifted.
        { "P(x)* = [x]", "H = reduce(P, Add, Inc)\nH(1)", "P", "err ArityMismatch" },
        { "P(x)* = [x]", "H = P.reduce(Add, Inc)\nH(1)", "P", "err ArityMismatch" },
        // A literal initial value has no role to change: the reduction runs over the spread items.
        { "P(x)* = [x]", "H = reduce(P, Add, 10)\nH(1)", "P", "ok 11" },
        // A surplus slot after a callback is a value at a known position only.
        { "P(x)* = [x]", "H = map(P, Inc, Inc)\nH(1)", "P", "err ArityMismatch" },
        { "P(x)* = [x]", "H = filter(P, Pos, Inc)\nH(1)", "P", "err ArityMismatch" },
        // META steps stay callable; a spreading control/surplus slot still ends the known positions after it.
        { "P(x)* = [x]", "H = repeat(Inc(0), P, Inc)\nH(1)", "P", "err ArityMismatch" },
        { "P(x)* = [x]", "H = while(Inc(0), P, Inc)\nH(1)", "P", "err ArityMismatch" },
        // The control: every slot of `if` is a value at every position, so `Inc` is lifted either way.
        { "P(x)* = [x]", "H = if(P, Inc, Inc)\nH(1)", "P", "err TypeMismatch" },
        // The declaration's own INFERRED names require the argument too.
        { "P* = [x]", "H = reduce(P, Add, Inc)\nH(1)", "P", "err ArityMismatch" },
        // A transparent alias of a marked declaration, and a chain of them.
        { "P(x)* = [x]\nQ = P", "H = reduce(Q, Add, Inc)\nH(1)", "Q", "err ArityMismatch" },
        { "P(x)* = [x]\nQ = P\nR = Q", "H = R.reduce(Add, Inc)\nH(1)", "R", "err ArityMismatch" },
        // A member path: the dotted reference lifts like a name.
        { "Lib = {\npublic P(x)* = [x]\n}", "H = reduce(Lib.P, Add, Inc)\nH(1)", "Lib.P", "err ArityMismatch" },
        // Positions that stay one value, and rows, lists and selectors, lifted or written.
        { "P(x)* = [x]", "H = [P, P]\nH(1)", "P", "ok L[1, 1]" },
        { "P(x)* = [x]", "H = count(P)\nH(1)", "P", "ok 1" },
        { "P(x)* = x, x", "H = count(P)\nH(1)", "P", "err ArityMismatch" },
    };

    [Theory]
    [MemberData(nameof(LiftedCallFamily))]
    public async Task LiftedMarkedCall_IsItsExplicitCall_AndTheUnmarkedExplicitSpread(string declaration, string formula, string reference, string expected)
    {
        // Every bare occurrence of the reference in the formula's own row (never the trailing call of `H`).
        var row = formula[..formula.IndexOf('\n')];
        var bare = new System.Text.RegularExpressions.Regex(@"(?<![\w.])" + System.Text.RegularExpressions.Regex.Escape(reference) + @"(?![\w(])");
        string Rewritten(string replacement) => bare.Replace(row, replacement) + formula[row.Length..];

        var markedLifted = declaration + "\n" + Reducers + formula;
        var markedExplicitCall = declaration + "\n" + Reducers + Rewritten(reference + "(x)");
        var unmarkedExplicitSpread = declaration.Replace(")* =", ") =").Replace("P* =", "P =") + "\n" + Reducers + Rewritten(reference + "*");

        Assert.Equal(expected, await SummaryOnEveryRoute(markedLifted));
        // Lifting equals the explicit call for a marked callee (the formula-lifting law) ...
        await AssertOneProgram(markedExplicitCall, markedLifted);
        // ... and the marked program is its explicit-`*` counterpart (the oracle).
        await AssertOneProgram(unmarkedExplicitSpread, markedLifted);
    }

    /// <summary>
    /// A bare reference that static facts show is a READ is no call (R3): no spread, and the slots after it keep their
    /// known positions — the marker changes nothing, so the marked program is the unmarked one.
    /// </summary>
    public static TheoryData<string, string, string> ReadsThatChangeNoRole => new()
    {
        // A collecting-only declaration accepts zero supplied arguments: it is read.
        { "Only(*xs)* = [xs*]", "H = reduce(Only, Add, Inc)\nH(1)", "ok 2" },
        // A zero-parameter declaration with nothing to lift.
        { "G* = [1, 2]", "H = reduce(G, Add, Inc)\nH(1)", "ok 5" },
        { "G* = [1, 2]", "H = G.reduce(Add, Inc)\nH(1)", "ok 5" },
        // A zero-parameter declaration whose body only CALLS: nothing in it can be lifted.
        { "Two(a, b) = [a, b]\nG* = Two(1, 2)", "H = reduce(G, Add, Inc)\nH(1)", "ok 5" },
        // A reference to a closed zero-supply callable cannot lift either: the marked declaration stays a read.
        { "Values(*xs) = [1, 2]\nG* = [Values*]", "H = reduce(G, Add, Inc)\nH(1)", "ok 5" },
        { "Values(*xs) = [1, 2]\nAlias = Values\nG* = [Alias*]", "H = reduce(G, Add, Inc)\nH(1)", "ok 5" },
        { "Box = {\npublic Values(*xs) = [1, 2]\n}\nG* = [Box.Values*]", "H = reduce(G, Add, Inc)\nH(1)", "ok 5" },
        // Callbacks and neutral user arguments never lift their supplied references.
        { "G* = map([1, 2], Inc)", "H = reduce(G, Add, Inc)\nH(1)", "ok 7" },
        { "Use(f) = [f(1)]\nG* = Use(Inc)", "H = reduce(G, Add, Inc)\nH(1)", "ok 4" },
        // A slot that keeps the callable: the argument of a user algorithm, a callback slot.
        { "P(x)* = [x]", "Use(f, g) = f(1)\nH = Use(P, Inc)\nH", "ok L[1]" },
        { "P(x)* = x, x", "H = map([1, 2], P)\nH", "ok L[S[1, 1], S[2, 2]]" },
    };

    [Theory]
    [MemberData(nameof(ReadsThatChangeNoRole))]
    public async Task BareReferenceThatIsRead_NeverSpreads_AndChangesNoRole(string declaration, string formula, string expected)
    {
        var marked = declaration + "\n" + Reducers + formula;
        var unmarked = declaration.Replace(")* =", ") =").Replace("G* =", "G =") + "\n" + Reducers + formula;
        Assert.Equal(expected, await SummaryOnEveryRoute(marked));
        await AssertOneProgram(unmarked, marked);
    }

    [Theory]
    // A closed list that cannot supply the callee's parameter blocks the lift (PAR-04): the reference stays a read —
    // its run-time zero-argument demand — so it is no spread and changes no role, and the prediction says so.
    [InlineData("P(x)* = [x]\n" + Reducers + "H(y) = reduce(P, Add, Inc)\nH(1)", "err ArityMismatch")]
    [InlineData("P(x)* = [x]\n" + Reducers + "G(0) = 0\nG(n) = reduce(P, Add, 10)\nG(3)", "err ArityMismatch")]
    // A closed list, an enclosing parameter binding (Q-04) and a clause branch that supply it: lifted, and spread.
    [InlineData("P(x)* = [x]\n" + Reducers + "H(x) = reduce(P, Add, 10)\nH(1)", "ok 11")]
    [InlineData("P(x)* = [x]\n" + Reducers + "Outer(x) = {\nH = reduce(P, Add, 10)\nH\n}\nOuter(4)", "ok 14")]
    [InlineData("P(x)* = [x]\n" + Reducers + "G(0) = 0\nG(x) = reduce(P, Add, 10)\nG(3)", "ok 13")]
    // A marked carrier is read through to what it invokes: its lifted call spreads because the carrier is marked.
    [InlineData("A(x) = [x]\nB* = { A }\n" + Reducers + "H = reduce(B, Add, 10)\nH(1)", "ok 11")]
    // A marked family formula lifting cannot name is never lifted: the family's own report, no spread.
    [InlineData("F(0, a)* = [a]\nF(a, 0)* = [a]\n" + Reducers + "H = reduce(F, Add, Inc)\nH(1, 2)", "parse UnliftableClauseFamily")]
    public async Task LiftPrediction_FollowsTheClosedListAndTheCalleesSignature(string source, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(source));

    // ── A reference whose lift only selection decides (D2): the error, exactly where the elaboration depends on it ──

    private const string SelectionDependent = "Q(x) = [[x]]\nP* = Q[0]\n" + Reducers;

    [Theory]
    [InlineData("Mk(t) = t\nLink = Mk.Algorithm\nG* = [Link]\n")]
    [InlineData("Mk(t) = t\nBox = {\npublic Link = Mk.Algorithm\n}\nG* = [Box.Link]\n")]
    public void NoLiftCertificate_KeepsRuntimeProjectionDeclarationsConservative(string declarations)
    {
        // Q3's receiver reading has a runtime endpoint for a link, but the declaration's signature may still gain
        // Mk's parameter during selection. Treating that endpoint as absence incorrectly certifies G as a read.
        var source = declarations + Reducers + "H = reduce(G, Add, Inc)\n1";
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadReferenceNeedsCall, diagnostic.Code);
        Assert.Contains("whether `G` is called here", diagnostic.Message);
    }

    [Theory]
    // `reduce`'s initial slot holds a reference the value role lifts and the callable role keeps.
    [InlineData("H = reduce(P, Add, Inc)\nH(1)", 6, 12, "P")]
    [InlineData("H = P.reduce(Add, Inc)\nH(1)", 6, 5, "P")]
    // Under a closed list the rule is the same: the reference decides the roles there too.
    [InlineData("H(x) = reduce(P, Add, Inc)\nH(1)", 6, 15, "P")]
    // A surplus slot after a callback.
    [InlineData("H = map(P, Inc, Inc)\nH(1)", 6, 9, "P")]
    // Loop value and surplus positions follow the same rule as collection builtins.
    [InlineData("H = repeat(Inc(0), P, Inc)\nH(1)", 6, 20, "P")]
    [InlineData("H = while(Inc(0), P, Inc)\nH(1)", 6, 19, "P")]
    // Through a transparent alias the report names both.
    [InlineData("R = P\nH = reduce(R, Add, Inc)\nH(1)", 7, 12, "R")]
    // The dependence comes before the first certain spread boundary, which ends the check after it.
    [InlineData("Xs = [[5]]\nH = map(P, Inc, Inc, Xs*)\nH(1)", 7, 9, "P")]
    // One slot is both the witness and the boundary: a marked reference that is certainly lifted where its role depends
    // on the position. The witness test comes first, so it reports `P`.
    [InlineData("R(x)* = [x]\nH = map(P, Inc, R)\nH(1)", 7, 9, "P")]
    [InlineData("R(x)* = [x]\nH = reduce(P, Add, R)\nH(1)", 7, 12, "P")]
    public void SelectionDependentReference_IsReported_WhereALaterSlotDependsOnIt(string program, int line, int column, string reference)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(SelectionDependent + program);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadReferenceNeedsCall, diagnostic.Code);
        // Five header lines precede the program; the report spans exactly the bare reference.
        Assert.Equal(new SourcePosition(line, column), diagnostic.Span!.Value.Start);
        Assert.Equal(new SourcePosition(line, column + reference.Length), diagnostic.Span!.Value.End);
        Assert.Contains("only parameter inference decides whether `" + reference + "` is called here", diagnostic.Message);
        // Both spellings (follow-up E2): the call, which is spread, and the braced read.
        Assert.Contains("Write `" + reference + "(…)` to call it (its result is spread), or `{ " + reference + " }` to read it without arguments as one value.", diagnostic.Message);
        Assert.Contains(reference == "P" ? "`P` is declared with `*`" : "`R` is `P`, which is declared with `*`", diagnostic.Message);

        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(SelectionDependent + program));
        Assert.Equal(KatLangErrorCode.OutputSpreadReferenceNeedsCall, Assert.Single(failure.Errors).Code);
    }

    [Theory]
    // Nothing role-dependent later: a literal initial value, no later slot, a callback only.
    [InlineData("H = reduce(P, Add, 0)\nH(1)", "ok 1")]
    [InlineData("H = count(P)\nH(1)", "ok 1")]
    [InlineData("H = map(P, Inc)\nH(1)", "ok L[2]")]
    [InlineData("H = repeat(Inc(0), P)\nH(1)", "ok 1")]
    [InlineData("H = while(Inc(0), P)\nH(1)", "err ArityMismatch")]
    // `if`: every slot is a value at every position.
    [InlineData("H = if(count(P) == 1, Inc, Inc)\nH(1)", "ok 2")]
    // A user callable keeps its arguments as callables: `P` is not lifted there at all.
    [InlineData("Use(f, g, h) = h(1)\nH = Use(P, Add, Inc)\nH", "ok 2")]
    // The later slot holds a reference neither role lifts.
    [InlineData("Zero = 0\nH = reduce(P, Add, Zero)\nH(1)", "ok 1")]
    // The explicit call is what the message asks for.
    [InlineData("H = reduce(P(x), Add, 10)\nH(1)", "ok 11")]
    // A written spread already ended the known positions before the reference.
    [InlineData("Xs = [[5]]\nH = reduce(Xs*, P, Inc)\nH(1)", "err ArityMismatch")]
    // An earlier certain spread boundary conceals a later slot that would depend on the position: a written spread, and a
    // written call to a marked declaration (neither is itself a witness).
    [InlineData("Xs = [[5]]\nH = map(P, Inc, Xs*, Inc)\n1", "ok 1")]
    [InlineData("A(u, v)* = [u], [v]\nH = map(P, Inc, A(1, 2), Inc)\n1", "ok 1")]
    public async Task SelectionDependentReference_IsNoError_WhereNothingDependsOnIt(string program, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(SelectionDependent + program));

    [Theory]
    // A final signature decides the lift: a closed list, a clause family.
    [InlineData("P(x)* = [x]\n" + Reducers + "H = reduce(P, Add, Inc)\nH(1)")]
    [InlineData("P(0)* = [0]\nP(n)* = [n]\n" + Reducers + "H = reduce(P, Add, Inc)\nH(1)")]
    // The declaration's own inferred name requires the argument.
    [InlineData("Q(y) = [y]\nP* = Q + [x]\n" + Reducers + "H = reduce(P, Add, Inc)\nH(1, 2)")]
    // A declaration that lifts nothing is read.
    [InlineData("P* = [1]\n" + Reducers + "H = reduce(P, Add, Inc)\nH(1)")]
    // An unmarked declaration is no subject of the rule, whatever selection decides.
    [InlineData("Q(x) = [x]\nP = Q + 0\n" + Reducers + "H = reduce(P, Add, Inc)\nH(1)")]
    public void StaticallySettledReference_IsNeverReported(string source)
        => Assert.DoesNotContain(SourceProvenance.ParseAllowingDiagnostics(source).Diagnostics, d => d.Code == DiagnosticCode.OutputSpreadReferenceNeedsCall);

    // ── A CERTAIN READ: "can lift" is decided recursively (the follow-up's E1) ──

    private const string ZeroArgumentSource = "Q = [[1, 2], 3]\nP* = Q[0]";

    /// <summary>
    /// A marked declaration with no required parameter of its own whose rows reach nothing that could lift: no closed
    /// callee, no inferred name, no link. Selection can give it no parameter, so a bare reference to it is a READ (D2):
    /// accepted, elaborated as the unmarked program, with its result on every route.
    /// </summary>
    public static TheoryData<string, string, string> CertainReads => new()
    {
        // The host check's c01: `Q` takes nothing and holds nothing that lifts.
        { ZeroArgumentSource, "H = reduce(P, Add, Inc)\nH(-3)", "ok 1" },
        // A chain of open bodies, none of which can lift.
        { "P* = Q[0]\nQ = R[0]\nR = [[[1, 2], 3]]", "H = reduce(P, Add, Inc)\nH(-3)", "ok 1" },
        // A group of bodies that read only each other reaches no source, however long the cycle.
        { "P* = if(false, Q, [1, 2])\nQ = if(false, P, [3])", "H = reduce(P, Add, Inc)\nH(-3)", "ok 1" },
        { "P* = if(false, Q, [1, 2])\nQ = if(false, S, [3])\nS = if(false, P, [4])", "H = reduce(P, Add, Inc)\nH(-3)", "ok 1" },
        // A block in a row is a level of its own: what it holds is not this body's to lift.
        { "P* = [count({ 5, 6 }), 2]", "H = reduce(P, Add, Inc)\nH(-3)", "ok 2" },
        // The reference through a transparent alias, and through a member path.
        { ZeroArgumentSource + "\nR = P", "H = reduce(R, Add, Inc)\nH(-3)", "ok 1" },
        { "Lib = {\npublic Q = [[1, 2], 3]\npublic P* = Q[0]\n}", "H = reduce(Lib.P, Add, Inc)\nH(-3)", "ok 1" },
        // The other uses: no later slot, a literal initial value, the receiver spelling.
        { ZeroArgumentSource, "H = count(P)\nH", "ok 2" },
        { ZeroArgumentSource, "H = reduce(P, Add, 0)\nH", "ok 3" },
        { ZeroArgumentSource, "H = P.reduce(Add, Inc)\nH(-3)", "ok 1" },
    };

    [Theory]
    [MemberData(nameof(CertainReads))]
    public async Task CertainRead_IsAccepted_AsItsUnmarkedCounterpart(string declarations, string formula, string expected)
    {
        var marked = declarations + "\n" + Reducers + formula;
        var unmarked = marked.Replace("P* =", "P =");
        Assert.NotEqual(marked, unmarked);
        Assert.Equal(expected, await SummaryOnEveryRoute(marked));
        await AssertOneProgram(unmarked, marked);
    }

    [Theory]
    // An inferred source: `Q` infers `x`, a required parameter of its own.
    [InlineData("Q = [[x]]\nP* = Q[0]\n")]
    // A source two levels down.
    [InlineData("R(x) = [[[x]]]\nQ = R[0]\nP* = Q[0]\n")]
    // A group with one source.
    [InlineData("S(x) = [x]\nP* = if(false, Q, [1, 2])\nQ = if(false, P, S)\n")]
    // A builtin, and a link, which stays conservative.
    [InlineData("Q = [abs + 0]\nP* = Q[0]\n")]
    [InlineData("Mk(t) = [[t]]\nLink = Mk.Algorithm\nQ = Link[0]\nP* = Q[0]\n")]
    public void ReferenceThatCanLift_StaysASelectionResult(string declarations)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(declarations + Reducers + "H = reduce(P, Add, Inc)\n1");
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadReferenceNeedsCall, diagnostic.Code);
        Assert.Contains("whether `P` is called here", diagnostic.Message);
    }

    [Theory]
    [InlineData("H = reduce(P, Add, Inc)\nH(1)", "P", "`P` is declared with `*`")]
    [InlineData("R = P\nH = reduce(R, Add, Inc)\nH(1)", "R", "`R` is `P`, which is declared with `*`")]
    public void SelectionDependentReference_NamesBothSpellings_AndBothAreAccepted(string program, string reference, string subject)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(SelectionDependent + program);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(
            subject + ", and only parameter inference decides whether `" + reference + "` is called here, which also decides how the later arguments are treated." + Environment.NewLine
            + "Write `" + reference + "(…)` to call it (its result is spread), or `{ " + reference + " }` to read it without arguments as one value.",
            diagnostic.Message);

        // Each spelling the message offers is a program the front end accepts.
        var use = "reduce(" + reference + ", Add, Inc)";
        Assert.Contains(use, program);
        _ = SourceProvenance.ParseValid(SelectionDependent + program.Replace(use, "reduce(" + reference + "(1), Add, Inc)"));
        _ = SourceProvenance.ParseValid(SelectionDependent + program.Replace(use, "reduce({ " + reference + " }, Add, Inc)"));
    }

    // ── The dependence check is the role walk itself: one inspection per written slot ──

    [Theory]
    // Each waiting reference is reported by the first later slot that depends on the position — a waiting reference
    // included — in slot order; one still waiting where the known positions end, or at the last slot, is not.
    [InlineData("H = map(P, Inc, P, Inc)\n1", 6, new[] { 9, 17 })]
    [InlineData("H = map(P, Inc, P, P)\n1", 6, new[] { 9, 17 })]
    [InlineData("Xs = [[5]]\nH = map(P, Inc, P, Xs*, Inc)\n1", 7, new[] { 9 })]
    // A selected fallback's receiver is slot 0, so the argument after the callback is a surplus slot: the receiver is
    // reported first, by that argument, which is in turn reported by the next one.
    [InlineData("H = P.map(Inc, P, Inc)\n1", 6, new[] { 5, 16 })]
    public void WaitingReferences_AreReportedInSlotOrder_EachByALaterWitness(string program, int line, int[] columns)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(SelectionDependent + program);
        var errors = parsed.Diagnostics.Where(static d => d.Severity == DiagnosticSeverity.Error).ToArray();
        Assert.All(errors, static d => Assert.Equal(DiagnosticCode.OutputSpreadReferenceNeedsCall, d.Code));
        Assert.Equal(columns.Select(column => new SourceSpan(line, column, line, column + 1)), errors.Select(static d => d.Span!.Value));
    }

    /// <summary>
    /// A call of <paramref name="width"/> separately written references to <c>P</c>, a selection result when marked, and
    /// its explicit-<c>*</c> twin. Every slot of <c>if</c>, surplus slots included, is a value at a known and at an
    /// unknown position, so no slot is a witness and every marked reference waits to the end. <c>H</c> is never demanded,
    /// so the run-time arity of <c>if</c> plays no part.
    /// </summary>
    private static string SelectionResultsInEverySlot(int width, bool marked)
        => "Q(x) = [x]\n" + (marked ? "P* = Q[0]\n" : "P = Q[0]\n")
            + "H = if(" + string.Join(", ", Enumerable.Repeat(marked ? "P" : "P*", width)) + ")\n1";

    [Fact]
    public async Task DependenceCheck_InspectsEachWrittenSlotOnce_AsTheWidthDoubles()
    {
        long? half = null;
        foreach (var width in new[] { 16, 32, 64 })
        {
            var marked = SelectionResultsInEverySlot(width, marked: true);
            var explicitSpreads = SelectionResultsInEverySlot(width, marked: false);

            // Both parse cleanly, infer H(x), elaborate to one tree and give the root result.
            foreach (var source in new[] { marked, explicitSpreads })
            {
                Assert.Equal("H(x)", Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(source).Parsed).FindProperties("H")).DisplaySignature);
                Assert.Equal("ok 1", await SummaryOnEveryRoute(source));
            }

            Assert.Equal(Encoding(explicitSpreads), Encoding(marked));

            // Every later slot is inspected once for all the references waiting on it (a rescan of the suffix per
            // reference inspected N(N−1)/2), and a program without markers inspects none.
            var inspections = DependenceInspections(marked);
            Assert.InRange(inspections, 1, width);
            Assert.Equal(0, DependenceInspections(explicitSpreads));
            if (half is { } atHalfTheWidth)
                Assert.True(inspections <= 2 * atHalfTheWidth + 1, $"width {width}: {inspections} inspections after {atHalfTheWidth} at half the width");
            half = inspections;
        }
    }

    private static long DependenceInspections(string source)
    {
        var observations = new FrontEndTraversalObservations();
        var parsed = Parser.ParseObserved(source, options: null, observations);
        Assert.DoesNotContain(parsed.Diagnostics, static d => d.Severity == DiagnosticSeverity.Error);
        return observations.OutputSpreadDependenceSlotInspections;
    }

    [Theory]
    // The eager program and a deferred unit (a clause branch that loads a module, with the selection result its own body's
    // declaration) decide the report by the same walk: a witness reports each waiting reference, and an earlier certain
    // spread conceals a later slot.
    [InlineData("open '@'\nInc(x) = x + 1\nQ(x) = [[x]]\nP* = Q[0]\nH = map(P, Inc, P, Inc)\n1", "parse OutputSpreadReferenceNeedsCall@5:9 | OutputSpreadReferenceNeedsCall@5:17")]
    [InlineData("open '@'\nInc(x) = x + 1\nQ(x) = [[x]]\nP* = Q[0]\nH = map(P, Inc, Xs*, Inc)\n1", "ok 1")]
    // A deferred unit's run-time failure carries its first front-end error: the first reference's.
    [InlineData("Inc(x) = x + 1\nG(0) = 0\nG(n) = {\n    open '@'\n    Q(x) = [[x]]\n    P* = Q[0]\n    H = map(P, Inc, P, Inc)\n    1\n}\nG(1)", "err OutputSpreadReferenceNeedsCall@7:13")]
    [InlineData("Inc(x) = x + 1\nG(0) = 0\nG(n) = {\n    open '@'\n    Q(x) = [[x]]\n    P* = Q[0]\n    H = map(P, Inc, Xs*, Inc)\n    1\n}\nG(1)", "ok 1")]
    public async Task ModulesAndDeferredUnits_DecideTheDependenceByTheSameWalk(string program, string expected)
    {
        const string url = "https://katlang.org/needs-call.kat";
        var options = new RunOptions
        {
            DownloadCode = (requested, _) => requested == url
                ? ValueTask.FromResult("public Xs = [[5]]")
                : throw new InvalidOperationException($"404: {requested}"),
        };

        var result = await KatLangEngine.RunAsync(program.Replace("@", url), options);
        var outcome = result switch
        {
            RunResult.Success success => "ok " + SixRouteAgreement.Neutral(success.Value),
            RunResult.EvalFailure failure => "err " + string.Join(" | ", failure.Errors.Select(CodeAt)),
            RunResult.ParseFailure failure => "parse " + string.Join(" | ", failure.Errors.Select(CodeAt)),
            _ => result.GetType().Name,
        };
        Assert.Equal(expected, outcome);

        static string CodeAt(KatLangError error)
            => error.Code + (error.Span is { } span ? $"@{span.Start.Line}:{span.Start.Column}" : "");
    }

    // ── A refused marker decides nothing at its uses (the follow-up's E3) ──

    private const string RoleDependentUse = "H = reduce(P, Add, Inc)\n1";

    [Theory]
    // The parser's refusals: mixed clause markers, a deconstruction target.
    [InlineData("P(0)* = [0]\nP(n) = [n]\n" + Reducers + RoleDependentUse, DiagnosticCode.MixedOutputSpreadMarkers)]
    [InlineData("P*, Z = [1, 2], 3\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnDeconstructionTarget)]
    // A transparent alias: of a declaration that takes an argument, and of one that can lift one.
    [InlineData("Q(x) = [x]\nP* = Q\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnAlias)]
    [InlineData("S(x) = [[x]]\nQ = S[0]\nP* = Q\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnAlias)]
    // A runtime-target alias: the host check's l08 (only selection reveals it), a carrier of a runtime link, a parameter row.
    [InlineData("Mk = [7]\nP* = { Mk.Algorithm }\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnAlias)]
    [InlineData("Mk = [7]\nLink = Mk.Algorithm\nP* = { Link }\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnAlias)]
    [InlineData(Reducers + "Use(f) = {\nP* = f\n" + RoleDependentUse + "\n}\n1", DiagnosticCode.OutputSpreadMarkerOnAlias)]
    // A link that stays a calculation.
    [InlineData("Mk(t) = [t]\nP* = Mk.Algorithm\n" + Reducers + RoleDependentUse, DiagnosticCode.OutputSpreadMarkerOnAlias)]
    public void RefusedMarker_IsTheOneDiagnostic_AndItsUsesGetNone(string source, DiagnosticCode refusal)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(refusal, diagnostic.Code);
    }

    [Theory]
    [InlineData("P* = A\n", "H = reduce(P, Add, Inc)\n1")]
    [InlineData("P* = A\n", "H = P.reduce(Add, Inc)\n1")]
    [InlineData("Lib = { public P* = A }\n", "H = reduce(Lib.P, Add, Inc)\n1")]
    [InlineData("open Lib\nLib = { public P* = A }\n", "H = reduce(P, Add, Inc)\n1")]
    public void RefusedAliasMarker_GivesNoUseSiteReport_EvenWhenItsTargetIsMarked(string declarations, string use)
    {
        const string target = "Q(x) = [[x]]\nA* = Q[0]\n";
        var source = declarations + target + Reducers + use;
        var diagnostic = Assert.Single(SourceProvenance.ParseAllowingDiagnostics(source).Diagnostics);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnAlias, diagnostic.Code);
        Assert.Contains("'P' is an alias of 'A'", diagnostic.Message);
    }

    [Fact]
    public void RefusedAliasMarker_SuppressesOnlyItsOwnUses_RegardlessOfDeclarationOrder()
    {
        const string source = "Q(x) = [[x]]\nA* = Q[0]\n" + Reducers
            + "H = reduce(P, Add, Inc)\nJ = reduce(A, Add, Inc)\nP* = A\n1";
        var diagnostics = SourceProvenance.ParseAllowingDiagnostics(source).Diagnostics;
        Assert.Equal(2, diagnostics.Count);
        Assert.Single(diagnostics, d => d.Code == DiagnosticCode.OutputSpreadMarkerOnAlias);
        var genuine = Assert.Single(diagnostics, d => d.Code == DiagnosticCode.OutputSpreadReferenceNeedsCall);
        Assert.StartsWith("`A` is declared with `*`", genuine.Message);
    }

    [Fact]
    public async Task RefusedMarkerOnAModuleHolder_GivesNoReportAtItsUses()
    {
        // Only the corrected declaration can fetch. Compare recovery with the unmarked
        // provisional tree so a withheld use-site diagnostic cannot hide a retained marker.
        const string source = "P* = load('https://katlang.org/lib.kat')\n" + Reducers + RoleDependentUse;
        var downloads = 0;
        var options = new RunOptions
        {
            AllowedHosts = ["katlang.org"],
            DownloadCode = (url, cancellationToken) =>
            {
                Assert.Equal("https://katlang.org/lib.kat", url);
                downloads++;
                return ValueTask.FromResult("[1, 2]");
            },
        };
        var unmarked = source.Replace("P* =", "P  =", StringComparison.Ordinal);
        _ = await SourceProvenance.ParseValidAsync(unmarked, options);
        Assert.Equal(1, downloads);

        var parsed = await Parser.ParseAsync(source, options);
        Assert.Equal(1, downloads);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnAlias, diagnostic.Code);
        Assert.Equal(new SourceSpan(1, 2, 1, 3), diagnostic.Span);
        var control = SourceProvenance.ParseAllowingDiagnostics(unmarked);
        Assert.Equal(LeanAstEncoder.EncodeProgram(control.Root), LeanAstEncoder.EncodeProgram(parsed.Root));
    }

    [Theory]
    // A detached or repeated marker is a misspelled one: the declaration is marked, so a use-site report is genuine.
    [InlineData("Q(x) = [[x]]\nP * = Q[0]\n", DiagnosticCode.DetachedOutputSpreadMarker)]
    [InlineData("Q(x) = [[x]]\nP** = Q[0]\n", DiagnosticCode.RepeatedOutputSpreadMarker)]
    public void MisspelledMarker_Stands_SoItsUseSiteReportIsGenuine(string declarations, DiagnosticCode spelling)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(declarations + Reducers + RoleDependentUse);
        Assert.Equal(
            [spelling, DiagnosticCode.OutputSpreadReferenceNeedsCall],
            parsed.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).Select(d => d.Code).Order());
    }

    // ── The generated family: small dependency shapes, a source or none at each position ──

    /// <summary>What a body's own row holds beside the reference to the next body of its shape.</summary>
    public enum LiftSource
    {
        None,
        OwnInferredName,
        ClosedCallee,
        Builtin,
        ClauseFamily,
        AlgorithmLink,
        EnclosingParameter,
        ClosedZeroSupplyList,
    }

    // A source the certificate must find: selection can give its reader a parameter through it. An enclosing parameter
    // is a lexical capture and a closed collector-only list is a final zero-supply signature: neither can lift.
    private static bool CanLift(LiftSource source)
        => source is LiftSource.OwnInferredName or LiftSource.ClosedCallee or LiftSource.Builtin or LiftSource.ClauseFamily or LiftSource.AlgorithmLink;

    private static string SourceElement(LiftSource source, int body) => source switch
    {
        LiftSource.None => "7",
        LiftSource.OwnInferredName => $"v{body} + 0",
        LiftSource.ClosedCallee => "count(Closed)",
        LiftSource.Builtin => "abs + 0",
        LiftSource.ClauseFamily => "count(Fam)",
        LiftSource.AlgorithmLink => "count(Link)",
        LiftSource.EnclosingParameter => "p + 0",
        LiftSource.ClosedZeroSupplyList => "count(Zero)",
        _ => throw new ArgumentOutOfRangeException(nameof(source)),
    };

    private const string FamilyDeclarations =
        "Closed(x) = [x]\nFam(0) = [0]\nFam(n) = [n]\nMk(t) = [t]\nLink = Mk.Algorithm\nZero(*xs) = [7]\n" + Reducers;

    /// <summary>
    /// One generated program: the bodies <c>P</c>, <c>B1</c>, <c>B2</c> of a chain (the last reads nothing) or of a
    /// cycle (the last reads <c>P</c>), each holding its source element, then the use. Inside <c>Outer(p)</c> when a
    /// body reads the enclosing parameter.
    /// </summary>
    private static string GeneratedProgram(IReadOnlyList<LiftSource> sources, bool cycle, string use, bool marked)
    {
        var bodies = new System.Text.StringBuilder();
        for (var body = 0; body < sources.Count; body++)
        {
            var name = body == 0 ? (marked ? "P*" : "P") : $"B{body}";
            var next = body + 1 < sources.Count ? $"count(B{body + 1})" : cycle ? "count(P)" : "0";
            bodies.Append($"{name} = [{next}, {SourceElement(sources[body], body)}]\n");
        }
        var program = bodies + "H = " + use + "\n0\n";
        return FamilyDeclarations + (sources.Contains(LiftSource.EnclosingParameter)
            ? "Outer(p) = {\n" + program + "}\nOuter(5)\n"
            : program);
    }

    private static IEnumerable<(LiftSource[] Sources, bool Cycle)> GeneratedShapes()
    {
        var kinds = Enum.GetValues<LiftSource>().Where(kind => kind != LiftSource.None).ToArray();
        foreach (var (size, cycle) in new[] { (1, false), (2, false), (3, false), (2, true), (3, true) })
        {
            yield return (Enumerable.Repeat(LiftSource.None, size).ToArray(), cycle);
            for (var position = 0; position < size; position++)
                foreach (var kind in kinds)
                {
                    var sources = Enumerable.Repeat(LiftSource.None, size).ToArray();
                    sources[position] = kind;
                    yield return (sources, cycle);
                }
            // Something that cannot lift near the marked body must not hide a source farther away.
            if (size > 1)
            {
                var mixed = Enumerable.Repeat(LiftSource.None, size).ToArray();
                (mixed[0], mixed[^1]) = (LiftSource.EnclosingParameter, LiftSource.ClosedCallee);
                yield return (mixed, cycle);
            }
        }
    }

    [Fact]
    public void GeneratedDependencyShapes_AreReadOrReported_ExactlyAsReachabilityDecides()
    {
        var (programs, reads, reports, certainLifts) = (0, 0, 0, 0);
        foreach (var (sources, cycle) in GeneratedShapes())
            foreach (var use in new[] { "reduce(P, Add, Inc)", "count(P)", "reduce(P, Add, 0)" })
            {
                programs++;
                var label = $"{(cycle ? "cycle" : "chain")} [{string.Join(", ", sources)}] {use}";
                var marked = GeneratedProgram(sources, cycle, use, marked: true);
                // Elaboration never throws: a wrong "read" certificate is the prediction invariant's exception.
                var parsed = SourceProvenance.ParseAllowingDiagnostics(marked);
                var errors = parsed.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).ToArray();

                // The oracle, from the shape alone: every body of a chain or a cycle is reachable from P.
                var certainLift = sources[0] == LiftSource.OwnInferredName;
                var canLift = sources.Any(CanLift);
                if (!canLift)
                {
                    // A read: accepted, and the very tree of the unmarked program.
                    reads++;
                    Assert.True(errors.Length == 0, $"{label}: {string.Join(" | ", errors.Select(e => e.Code))}");
                    Assert.True(Encoding(GeneratedProgram(sources, cycle, use, marked: false)) == Encoding(marked), label);
                }
                else if (!certainLift && use == "reduce(P, Add, Inc)")
                {
                    // A selection result where a later slot depends on it: the one report, at the reference.
                    reports++;
                    Assert.True(errors.Length == 1 && errors[0].Code == DiagnosticCode.OutputSpreadReferenceNeedsCall,
                        $"{label}: {string.Join(" | ", errors.Select(e => e.Code))}");
                }
                else
                {
                    // Certainly lifted, or nothing later depends on the reference: no report.
                    if (certainLift) certainLifts++;
                    Assert.True(errors.Length == 0, $"{label}: {string.Join(" | ", errors.Select(e => e.Code))}");
                }
            }

        // 86 shapes by 3 uses; 27 shapes reach no source; 59 reach one, 5 of them through P's own inferred name.
        Assert.Equal((258, 81, 54, 15), (programs, reads, reports, certainLifts));
    }

    // ── A marked extension edge is the lowered call from parameter detection on (owner decision D1) ──

    public static TheoryData<string, string, string, string> LoweredReceiverFamily => new()
    {
        // An INFERRED member: the call's order, callee first (the reviewer's program).
        { "H = A(x, y).F(3)\nH(Add3, 1, 2)", "H = A(x, y)*.F(3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
        { "H = A(x, y).F(3)\nH(1, 2, Add3)", "H = A(x, y)*.F(3)\nH(1, 2, Add3)", "H(F, x, y)", "err NotAnAlgorithm" },
        // A RESOLVED member: nothing to order, the same call.
        { "H = A(x, y).Add3(3)\nH(1, 2)", "H = A(x, y)*.Add3(3)\nH(1, 2)", "H(x, y)", "ok 6" },
        // A receiver reached through a transparent alias, and through a member path.
        { "B = A\nH = B(x, y).F(3)\nH(Add3, 1, 2)", "B = A\nH = B(x, y)*.F(3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
        {
            "Lib = {\npublic P(x, y)* = x, y\n}\nH = Lib.P(x, y).F(3)\nH(Add3, 1, 2)",
            "Lib = {\npublic P(x, y) = x, y\n}\nH = Lib.P(x, y)*.F(3)\nH(Add3, 1, 2)",
            "H(F, x, y)", "ok 6"
        },
        // A receiver that is a call to a marked clause family, and to an opened member.
        {
            "Pair(0, b)* = 0, b\nPair(a, b)* = a, b\nH = Pair(x, y).F(3)\nH(Add3, 1, 2)",
            "Pair(0, b) = 0, b\nPair(a, b) = a, b\nH = Pair(x, y)*.F(3)\nH(Add3, 1, 2)",
            "H(F, x, y)", "ok 6"
        },
        // Both edges of a chain are marked calls: each is lowered, the outermost callee first.
        {
            "Swap(a, b, c)* = c, a + b\nH = A(x, y).Swap(3).G\nH(Add, 1, 2)",
            "Swap(a, b, c) = c, a + b\nH = A(x, y)*.Swap(3)*.G\nH(Add, 1, 2)",
            "H(G, x, y)", "ok 6"
        },
        // A chain: the inner edge is the call, the outer edge keeps its own receiver-first order.
        { "H = A(x, y).F(3).G(4)\nH(Add3, 1, 2, Add)", "H = A(x, y)*.F(3).G(4)\nH(Add3, 1, 2, Add)", "H(F, x, y, G)", "ok 10" },
        // The same chain where reading neither edge as the call and reading both as calls give ONE order, `H(F, M)`: only
        // the settled reading, the inner edge alone, gives `H(M, F)`. `Pair` is declared beside `H`, reached by path,
        // opened, called by extension, and followed by a third edge.
        {
            "Pair(x, f)* = x, f(x)\nInc(v) = v + 1\nH = Pair(5, F).M.F\nH(Add, Inc)",
            "Pair(x, f) = x, f(x)\nInc(v) = v + 1\nH = Pair(5, F)*.M.F\nH(Add, Inc)",
            "H(M, F)", "ok 12"
        },
        {
            "Lib = {\npublic Pair(x, f)* = x, f(x)\n}\nInc(v) = v + 1\nH = Lib.Pair(5, F).M.F\nH(Add, Inc)",
            "Lib = {\npublic Pair(x, f) = x, f(x)\n}\nInc(v) = v + 1\nH = Lib.Pair(5, F)*.M.F\nH(Add, Inc)",
            "H(M, F)", "ok 12"
        },
        {
            "Lib = {\npublic Pair(x, f)* = x, f(x)\n}\nInc(v) = v + 1\nBox = {\nopen Lib\npublic H = Pair(5, F).M.F\n}\nBox.H(Add, Inc)",
            "Lib = {\npublic Pair(x, f) = x, f(x)\n}\nInc(v) = v + 1\nBox = {\nopen Lib\npublic H = Pair(5, F)*.M.F\n}\nBox.H(Add, Inc)",
            "H(M, F)", "ok 12"
        },
        {
            "Pair(x, f)* = x, f(x)\nInc(v) = v + 1\nH = 5.Pair(F).M.F\nH(Add, Inc)",
            "Pair(x, f) = x, f(x)\nInc(v) = v + 1\nH = 5.Pair(F)*.M.F\nH(Add, Inc)",
            "H(M, F)", "ok 12"
        },
        {
            "Pair(x, f)* = x, f(x)\nInc(v) = v + 1\nH = Pair(5, F).M.F.F\nH(Add, Inc)",
            "Pair(x, f) = x, f(x)\nInc(v) = v + 1\nH = Pair(5, F)*.M.F.F\nH(Add, Inc)",
            "H(M, F)", "ok 13"
        },
        // A parenthesized receiver is the receiver.
        { "H = (A(x, y)).F(3)\nH(Add3, 1, 2)", "H = (A(x, y))*.F(3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
        // Grace: on the member (the callee occurrence's own) and on a name inside the receiver.
        { "H = A(x, y).~F(3)\nH(Add3, 1, 2)", "H = A(x, y)*.~F(3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
        { "H = A(x~, y).F(3)\nH(Add3, 2, 1)", "H = A(x~, y)*.F(3)\nH(Add3, 2, 1)", "H(F, y, x)", "ok 6" },
        // An argumentless edge, and an extension call that is itself the receiver.
        { "H = A(x, y).F\nH(Add, 1, 2)", "H = A(x, y)*.F\nH(Add, 1, 2)", "H(F, x, y)", "ok 3" },
        { "Dup(v)* = v, v\nH = 4.Dup.F\nH(Add)", "Dup(v) = v, v\nH = 4.Dup*.F\nH(Add)", "H(F)", "ok 8" },
        // Under a closed list nothing is inferred; the tree is the call's all the same.
        { "H(F, x, y) = A(x, y).F(3)\nH(Add3, 1, 2)", "H(F, x, y) = A(x, y)*.F(3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
    };

    [Theory]
    [MemberData(nameof(LoweredReceiverFamily))]
    public async Task MarkedExtensionEdge_IsTheLoweredCall_FromParameterDetectionOn(string marked, string explicitSpread, string signature, string expected)
    {
        const string helpers = "Add(a, b) = a + b\nAdd3(a, b, c) = a + b + c\n";
        var markedSource = "A(x, y)* = x, y\n" + helpers + marked;
        var explicitSource = "A(x, y) = x, y\n" + helpers + explicitSpread;

        Assert.Equal(expected, await SummaryOnEveryRoute(markedSource));
        Assert.Equal(signature, Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(markedSource).Parsed).FindProperties("H")).DisplaySignature);
        Assert.Equal(signature, Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(explicitSource).Parsed).FindProperties("H")).DisplaySignature);
        await AssertOneProgram(explicitSource, markedSource);
    }

    /// <summary>
    /// Every chain of up to three dot steps — two inferred names, a marked and an unmarked declared callable — from a marked
    /// and an unmarked receiver call. An edge is lowered exactly where its receiver is a call to a marked declaration, and
    /// then its member comes before the receiver's names (D1): the order is computed here from the chain alone, and the
    /// tree is the explicit counterpart's (SUP-08). Q7 meets a chain with every one of these verdicts still open, so the
    /// order may be published only when every combination of them gives it. The chains counted last are those on which
    /// "none lowered" and "all lowered" give one order that the settled verdicts do not.
    /// </summary>
    [Fact]
    public void EveryChainOfReceivers_OrdersItsNamesAsItsLoweredCalls()
    {
        (string Text, string[] Member, string[] Arguments, bool Marked)[] steps =
            [(".M", ["M"], [], false), (".F", ["F"], [], false), (".Dup(F)", [], ["F"], true), (".One(F)", [], ["F"], false)];
        var chains = new List<int[]> { Array.Empty<int>() };
        for (var from = 0; chains[from].Length < 3; from++)
            chains.AddRange(Enumerable.Range(0, steps.Length).Select(step => chains[from].Append(step).ToArray()));

        var (programs, neitherReading) = (0, 0);
        foreach (var (start, startMarked) in new[] { ("Dup(5, F)", true), ("One(5, F)", false) })
        {
            foreach (var chain in chains)
            {
                var (written, explicitSpreads, call) = (start, start, startMarked);
                foreach (var step in chain)
                {
                    written += steps[step].Text;
                    explicitSpreads += (call ? "*" : "") + steps[step].Text;
                    call = steps[step].Marked;
                }

                var marked = SourceProvenance.ParseValid($"Dup(x, f)* = x, f(x)\nOne(x, f) = x\nH = {written}\n0");
                var counterpart = $"Dup(x, f) = x, f(x)\nOne(x, f) = x\nH = {explicitSpreads}{(call ? "*" : "")}\n0";
                Assert.True(
                    Order(chain, startMarked, static lowered => lowered).SequenceEqual(Assert.Single(marked.Root.Properties, static p => p.Name == "H").Value.Params),
                    written);
                Assert.True(Encoding(counterpart) == LeanAstEncoder.EncodeProgram(marked.Root), written);

                programs++;
                var noneLowered = Order(chain, startMarked, static _ => false);
                if (noneLowered.SequenceEqual(Order(chain, startMarked, static _ => true))
                    && !noneLowered.SequenceEqual(Order(chain, startMarked, static lowered => lowered)))
                    neitherReading++;
            }
        }

        Assert.Equal((170, 8), (programs, neitherReading));

        // First occurrences, each edge read as the lowered call (its member before its receiver's names) or as written.
        string[] Order(int[] chain, bool startMarked, Func<bool, bool> reads)
        {
            string[] names = ["F"];
            var receiverIsMarkedCall = startMarked;
            foreach (var step in chain)
            {
                var (_, member, arguments, isMarked) = steps[step];
                names = reads(receiverIsMarkedCall) ? [.. member, .. names, .. arguments] : [.. names, .. member, .. arguments];
                receiverIsMarkedCall = isMarked;
            }

            return names.Distinct().ToArray();
        }
    }

    [Theory]
    // An edge that is no marked extension edge keeps the receiver-first order of every dot edge.
    [InlineData("A(x, y) = x, y\nH = A(x, y).F(3)", "H(x, y, F)")]
    [InlineData("A(x, y)* = x, y\nH = a.F(A(x, y))", "H(a, F, x, y)")]
    [InlineData("A(x, y)* = x, y\nH = A(x, y)[0].F(3)", "H(x, y, F)")]
    [InlineData("A(x, y)* = x, y\nW(x, y) = A(x, y)\nH = W(x, y).F(3)", "H(x, y, F)")]
    [InlineData("A(x, y)* = x, y\nB = { A }\nH = B(x, y).F(3)", "H(x, y, F)")]
    // Nor is a chain on the call of an unmarked declaration, beside a marked one it does not use.
    [InlineData("A(x, y)* = x, y\nPair(x, f) = x, f(x)\nH = Pair(5, F).M.F", "H(F, M)")]
    // An intrinsic edge is no extension edge: its receiver is one value.
    [InlineData("A(x, y)* = x, y\nH = A(x, y).string + t", "H(x, y, t)")]
    public void EveryOtherDotEdge_KeepsReceiverFirstOrder(string source, string signature)
        => Assert.Equal(signature, Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(source + "\n1").Parsed).FindProperties("H")).DisplaySignature);

    [Fact]
    public void LoweredReceiver_KeepsTheMemberTokensSite_AndCreatesNoneForTheSpread()
    {
        // The lowered call's callee is the edge's member token: the same site the written `A(1, 2)*.F(3)` has. Up to
        // the receiver's closing parenthesis the two sources share their columns.
        const string helpers = "A(x, y)* = x, y\nF(a, b, c) = a + b + c\n";
        var marked = SemanticModelBuilder.Build(SourceProvenance.ParseValid(helpers + "A(1, 2).F(3)").Parsed);
        var written = SemanticModelBuilder.Build(SourceProvenance.ParseValid(helpers.Replace(")* =", ") = ") + "A(1, 2)*.F(3)").Parsed);
        Assert.Equal(
            written.IdentifierOccurrences.Where(static occurrence => occurrence.Span.Start.Line == 3).Select(static occurrence => (occurrence.Name, occurrence.Kind)),
            marked.IdentifierOccurrences.Where(static occurrence => occurrence.Span.Start.Line == 3).Select(static occurrence => (occurrence.Name, occurrence.Kind)));
        var member = Assert.Single(marked.IdentifierOccurrences, static occurrence => occurrence.Name == "F" && occurrence.Span.Start.Line == 3);
        Assert.Equal(new SourceSpan(3, 9, 3, 10), member.Span);
        Assert.Equal("F(a, b, c)", marked.FindResolutionAt(new SourcePosition(3, 9))!.ResolvedProperty!.DisplaySignature);
        Assert.Equal("A(x, y)*", marked.FindResolutionAt(new SourcePosition(3, 1))!.ResolvedProperty!.DisplaySignature);

        // The elaborated tree is the call, with the front end's spread around the receiver (no marker span).
        var call = Assert.IsType<Expr.Call>(Assert.Single(SourceProvenance.ParseValid(helpers + "A(1, 2).F(3)").Root.Output));
        var spread = Assert.IsType<Expr.SequenceSpread>(call.Args[0]);
        Assert.Equal("A", spread.InsertedFor!.DeclarationName);
        Assert.Null(spread.SpreadMarkerSpan);
        Assert.Equal(new SourceSpan(3, 1, 3, 8), spread.Span);
        Assert.Equal(new SourceSpan(3, 1, 3, 13), call.Span);
    }

    // ── A closed body reports its undeclared names in the order of the lowered call (D1) ──

    /// <summary>
    /// The undeclared names of the last body of <paramref name="declarations"/>, as every public entry reports them: in
    /// order, each at its own token. No program here has another error, and none of them runs.
    /// </summary>
    private static async Task<string> Undeclared(string declarations, int? maxDiagnostics = null)
    {
        var source = declarations + "\n0";
        var options = maxDiagnostics is { } limit ? new RunOptions { SourceProcessingLimits = new() { MaxDiagnosticCount = limit } } : null;
        var row = declarations[(declarations.LastIndexOf('\n') + 1)..];
        var parsed = maxDiagnostics is null ? SourceProvenance.ParseAllowingDiagnostics(source).Parsed : Parser.Parse(source, options);
        var expected = parsed.Diagnostics;
        var names = new List<string>();
        foreach (var diagnostic in expected)
        {
            Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
            if (diagnostic.Code == DiagnosticCode.DiagnosticCountExceeded)
            {
                Assert.Null(diagnostic.Span);
                names.Add("…");
                continue;
            }

            Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
            var span = Assert.NotNull(diagnostic.Span);
            Assert.Equal((source.Count(static c => c == '\n'), span.Start.Line), (span.Start.Line, span.End.Line));
            var name = row[(span.Start.Column - 1)..(span.End.Column - 1)];
            Assert.Matches($"^(?:Identifier|Property) '{name}' ", diagnostic.Message);
            names.Add(name);
        }

        Assert.Equal(expected, (await Parser.ParseAsync(source, options)).Diagnostics);
        foreach (var run in new[] { KatLangEngine.Run(source, options), await KatLangEngine.RunAsync(source, options) })
            Assert.Equal(expected.Select(static d => (d.Code.ToString(), d.Span)), Assert.IsType<RunResult.ParseFailure>(run).Errors.Select(static e => (e.Code.ToString(), e.Span)));
        return string.Join(' ', names);
    }

    /// <summary>
    /// Columns: the declarations before the body; the body as an edge, with its spreads written, and as calls; the names in
    /// the order the calls read them.
    /// </summary>
    public static TheoryData<string, string, string, string, string> ClosedLoweredEdges => new()
    {
        { "A(x)* = x, x\n", "A(u).f(3)", "A(u)*.f(3)", "f(A(u)*, 3)", "f u" },
        // Nested, chained, and nested in every receiver: each marked receiver puts its member first.
        { "A(x)* = x, x\n", "A(A(u).g).f(3)", "A(A(u)*.g)*.f(3)", "f(A(g(A(u)*))*, 3)", "f g u" },
        { "A(x)* = x, x\n", "A(u).f(3).g(v)", "A(u)*.f(3).g(v)", "f(A(u)*, 3).g(v)", "f u g v" },
        { "A(x)* = x, x\n", "A(A(A(u).f).g).h(v)", "A(A(A(u)*.f)*.g)*.h(v)", "h(A(g(A(f(A(u)*))*))*, v)", "h g f u v" },
        // Several arguments; an operand; an argument; a list element.
        { "A(x, y)* = x, y\n", "A(u, v).f(w)", "A(u, v)*.f(w)", "f(A(u, v)*, w)", "f u v w" },
        { "A(x)* = x, x\n", "w + A(u).f(3)", "w + A(u)*.f(3)", "w + f(A(u)*, 3)", "w f u" },
        { "A(x)* = x, x\nAdd(a, b) = a + b\n", "Add(A(u).f(3), v)", "Add(A(u)*.f(3), v)", "Add(f(A(u)*, 3), v)", "f u v" },
        { "A(x)* = x, x\n", "[A(u).f(3), v]", "[A(u)*.f(3), v]", "[f(A(u)*, 3), v]", "f u v" },
        // The marked declaration through an alias, a member path, an extension call and a clause family.
        { "A(x)* = x, x\nB = A\n", "B(u).f(3)", "B(u)*.f(3)", "f(B(u)*, 3)", "f u" },
        { "Lib = { public A(x)* = x, x }\n", "Lib.A(u).f(3)", "Lib.A(u)*.f(3)", "f(Lib.A(u)*, 3)", "f u" },
        { "A(x)* = x, x\n", "4.A.f(u)", "4.A*.f(u)", "f(4.A*, u)", "f u" },
        { "A(0)* = 0, 0\nA(x)* = x, x\n", "A(u).f(3)", "A(u)*.f(3)", "f(A(u)*, 3)", "f u" },
        // A name keeps its first occurrence, and is reported once.
        { "A(x)* = x, x\n", "u, A(u).f(3)", "u, A(u)*.f(3)", "u, f(A(u)*, 3)", "u f" },
        { "A(x)* = x, x\n", "A(u).f(u) + A(f).u(3)", "A(u)*.f(u) + A(f)*.u(3)", "f(A(u)*, u) + u(A(f)*, 3)", "f u" },
        { "A(x)* = x, x\n", "A(f).f(3)", "A(f)*.f(3)", "f(A(f)*, 3)", "f" },
    };

    [Theory]
    [MemberData(nameof(ClosedLoweredEdges))]
    public async Task ClosedBody_ReportsTheLoweredCallsNames_CalleeFirst(string declarations, string edge, string spread, string call, string names)
    {
        foreach (var body in new[] { edge, spread, call })
        {
            // The same names, in the same order, under a closed list and in a literal clause ...
            Assert.Equal(names, await Undeclared($"{declarations}Closed() = {body}"));
            Assert.Equal(names, await Undeclared($"{declarations}Closed(true) = {body}"));
            // ... as the parameters an inferring body gets.
            var open = SourceProvenance.ParseValid($"{declarations}Open = {body}\n0").Root;
            Assert.Equal(names.Split(' '), Assert.Single(open.Properties, static p => p.Name == "Open").Value.Params);
        }
    }

    [Theory]
    [InlineData("A(u).f(3)")]
    [InlineData("A(u)*.f(3)")]
    [InlineData("f(A(u)*, 3)")]
    public async Task ClosedBody_AtTheDiagnosticLimit_KeepsTheCallee(string body)
    {
        // Without the lowered order the limit would keep the receiver's `u` of the edge, and `f` of its counterparts.
        Assert.Equal("f …", await Undeclared($"A(x)* = x, x\nClosed() = {body}", maxDiagnostics: 1));
        Assert.Equal("f u", await Undeclared($"A(x)* = x, x\nClosed() = {body}", maxDiagnostics: 2));
    }

    [Theory]
    [InlineData("*", 17)]
    [InlineData("", 14)]
    public void ClosedBody_RepeatedNameUsesItsFirstSemanticOccurrence(string marker, int column)
    {
        var source = $"A(x){marker} = x, x\nClosed() = A(f).f(3)\n0";
        var error = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error, new SourceSpan(2, column, 2, column + 1)),
            (error.Code, error.Severity, error.Span));
    }

    /// <summary>
    /// The same order in a body whose names are checked again as a whole after resolution: signature selection decides what
    /// the link <c>L</c> is, so only then is <c>g</c> certainly the callee of <c>L.g(v)</c>.
    /// </summary>
    [Theory]
    [InlineData("A(u).f(3), L.g(v)", "f u g v")]
    [InlineData("A(u)*.f(3), L.g(v)", "f u g v")]
    [InlineData("L.g(v), A(u).f(3)", "g v f u")]
    [InlineData("L.g(v), f(A(u)*, 3)", "g v f u")]
    [InlineData("A(L.g(v)).f(3)", "f g v")]
    [InlineData("A(L.g(v))*.f(3)", "f g v")]
    public async Task ClosedBodyCheckedAgainAfterResolution_ReportsTheLoweredOrder(string body, string names)
        => Assert.Equal(names, await Undeclared($"A(x)* = x, x\nMk(t) = t + 1\nL = Mk.Algorithm\nClosed() = {body}"));

    /// <summary>What a closed body reports elsewhere is unchanged: every edge that is no marked extension edge reads its receiver first.</summary>
    [Theory]
    // Without the declaration's marker the edge is an ordinary one, and its written spread the call.
    [InlineData("A(x) = x, x\nClosed() = A(u).f(3)", "u f")]
    [InlineData("A(x) = x, x\nClosed() = A(u)*.f(3)", "f u")]
    [InlineData("A(x) = x, x\nClosed(true) = A(u).f(3)", "u f")]
    [InlineData("A(x) = x, x\nClosed() = A(A(u).g).f(3)", "u g f")]
    // A member the receiver declares is no name of the body, and an intrinsic is none either; the marked edge beside them is lowered.
    [InlineData("A(x)* = x, x\nLib = { public f(a) = a }\nClosed() = Lib.f(u) + A(v).g(3)", "u g v")]
    [InlineData("A(x)* = x, x\nClosed() = A(u).string, A(v).g(3)", "u g v")]
    // A declared callee, marked receiver or not, is no undeclared name.
    [InlineData("A(x)* = x, x\nf(a, b, c) = a\nClosed() = A(u).f(v)", "u v")]
    // A fallback that only the running receiver decides is not judged here, so it has no place in the order.
    [InlineData("A(x)* = x, x\nClosed(r) = r.f(u)", "u")]
    // The property's plain name is a read, never spread; `A()` is a call of it. Neither holds a name the order could move.
    [InlineData("A* = 1, 2\nClosed() = A.f(u)", "f u")]
    [InlineData("A* = 1, 2\nClosed() = A().f(u)", "f u")]
    // A selection and a wrapper's call are no call to the marked declaration.
    [InlineData("A(x)* = x, x\nClosed() = A(u)[0].f(3)", "u f")]
    [InlineData("A(x)* = x, x\nW(x) = A(x)\nClosed() = W(u).f(3)", "u f")]
    public async Task ClosedBody_ReportsEveryOtherEdgeReceiverFirst(string declarations, string names)
        => Assert.Equal(names, await Undeclared(declarations));

    /// <summary>
    /// The same order where a module takes part. An opened module's marked declaration makes the edge the call, a module's own
    /// closed body is reported at its import, and a clause that opens a module is judged when a call selects it: the run then
    /// stops at the first report.
    /// </summary>
    [Theory]
    [InlineData("open '@'\nClosed() = P(u).f(3)\n0", "UndeclaredIdentifier f [2:17, 2:18) | UndeclaredIdentifier u [2:14, 2:15)", true)]
    [InlineData("M = load('@')\n0", "UndeclaredIdentifier f [1:1, 1:2) | UndeclaredIdentifier u [1:1, 1:2)", true, "public A(x)* = x, x\npublic C() = A(u).f(3)\n")]
    [InlineData("A(x)* = x, x\nG(0) = 0\nG(n) = { open '@'\nInner() = A(u).f(3)\nInner() }\nG(1)", "UndeclaredIdentifier f [4:16, 4:17)", false)]
    [InlineData("A(x)* = x, x\nG(0) = 0\nG(n) = { open '@'\nA(u).f(3) }\nG(1)", "UndeclaredIdentifier f [4:6, 4:7)", false)]
    [InlineData("G(0) = 0\nG(n) = { open '@'\nInner() = P(u).f(3)\nInner() }\nG(1)", "UndeclaredIdentifier f [3:16, 3:17)", false)]
    public async Task ClosedBodyOfALoadingProgram_ReportsTheLoweredOrder(string program, string expected, bool beforeRunning, string module = "public P(x)* = x, x\n")
    {
        const string url = "https://modules.example/spread.kat";
        var fetches = 0;
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = (requested, _) =>
            {
                fetches++;
                return requested == url ? ValueTask.FromResult(module) : throw new InvalidOperationException($"404: {requested}");
            },
        };
        var source = program.Replace("@", url, StringComparison.Ordinal);
        var parsed = await Parser.ParseAsync(source, options);
        Assert.Equal((beforeRunning, beforeRunning ? 1 : 0), (parsed.HasErrors, fetches));

        var run = await KatLangEngine.RunAsync(source, options);
        var errors = beforeRunning ? Assert.IsType<RunResult.ParseFailure>(run).Errors : Assert.IsType<RunResult.EvalFailure>(run).Errors;
        Assert.Equal(expected, string.Join(" | ", errors.Select(static error =>
            $"{error.Code} {System.Text.RegularExpressions.Regex.Match(error.Message, "(?:Identifier|Property) '(.*?)'").Groups[1].Value} {error.Span}")));
    }

    // ── The review's nine programs (the two findings of the 2026-11-14 review, with their controls) ──

    private const string ReducePrograms = "Add(a, b) = a + b\nInc(x) = x + 1\n";
    private const string ReceiverPrograms = "Add3(a, b, c) = a + b + c\n";

    public static TheoryData<string, string, string> ReviewPrograms => new()
    {
        // Finding 1 (D2): a lifted marked call is a spread for the later slots, like the explicit call and the written `*`.
        { "P(x)* = [x]\n" + ReducePrograms + "H = reduce(P, Add, Inc)\nH(1)", "H(x)", "err ArityMismatch" },
        { "P(x)* = [x]\n" + ReducePrograms + "H = reduce(P(x), Add, Inc)\nH(1)", "H(x)", "err ArityMismatch" },
        { "P(x) = [x]\n" + ReducePrograms + "H = reduce(P, Add, Inc)\nH(1)", "H(x)", "ok 3" },
        { "P(x) = [x]\n" + ReducePrograms + "H = reduce(P(x), Add, Inc)\nH(1)", "H(x)", "ok 3" },
        { "P(x) = [x]\n" + ReducePrograms + "H = reduce(P(x)*, Add, Inc)\nH(1)", "H(x)", "err ArityMismatch" },
        // Finding 2 (D1): a marked extension edge orders its names as the lowered call does.
        { "A(x, y)* = x, y\n" + ReceiverPrograms + "H = A(x, y).F(3)\nH(1, 2, Add3)", "H(F, x, y)", "err NotAnAlgorithm" },
        { "A(x, y) = x, y\n" + ReceiverPrograms + "H = A(x, y)*.F(3)\nH(1, 2, Add3)", "H(F, x, y)", "err NotAnAlgorithm" },
        { "A(x, y)* = x, y\n" + ReceiverPrograms + "H = F(A(x, y), 3)\nH(Add3, 1, 2)", "H(F, x, y)", "ok 6" },
        { "A(x, y) = x, y\n" + ReceiverPrograms + "H = A(x, y).F(3)\nH(1, 2, Add3)", "H(x, y, F)", "err ArityMismatch" },
    };

    [Theory]
    [MemberData(nameof(ReviewPrograms))]
    public async Task ReviewProgram_HasItsSignatureAndResult_OnEveryRoute(string source, string signature, string expected)
    {
        Assert.Equal(signature, Assert.Single(SemanticModelBuilder.Build(SourceProvenance.ParseValid(source).Parsed).FindProperties("H")).DisplaySignature);
        Assert.Equal(expected, await SummaryOnEveryRoute(source));
    }

    // ── Loaded modules and deferred units: the same two decisions where a unit is elaborated later ──

    [Theory]
    // D1: a marked module member as the receiver, in the importer and inside the module itself.
    [InlineData("open '@'\nAdd3(a, b, c) = a + b + c\nH = P(x, y).F(3)\nH(Add3, 1, 2)", "ok 6")]
    [InlineData("open '@'\nAdd3(a, b, c) = a + b + c\nHM(Add3, 1, 2)", "ok 6")]
    // D2: a lifted call to a marked module member ends the known positions.
    [InlineData("open '@'\nAdd(a, b) = a + b\nInc(x) = x + 1\nH = reduce(P1, Add, Inc)\nH(1)", "err ArityMismatch")]
    [InlineData("open '@'\nAdd(a, b) = a + b\nH = reduce(P1, Add, 10)\nH(1)", "ok 11")]
    // A deferred unit (a clause branch that loads the module) decides both when it materializes, for the module's
    // markers and for the eager program's.
    [InlineData("Add3(a, b, c) = a + b + c\nG(0) = 0\nG(n) = {\n    open '@'\n    H = P(x, y).F(3)\n    H(Add3, 1, 2)\n}\nG(1)", "ok 6")]
    [InlineData("A(x, y)* = x, y\nAdd3(a, b, c) = a + b + c\nG(0) = 0\nG(n) = {\n    open '@'\n    H = A(x, y).F(3)\n    H(Add3, 1, 2)\n}\nG(1)", "ok 6")]
    [InlineData("Add(a, b) = a + b\nInc(x) = x + 1\nG(0) = 0\nG(n) = {\n    open '@'\n    H = reduce(P1, Add, Inc)\n    H(1)\n}\nG(1)", "err ArityMismatch")]
    [InlineData("Add(a, b) = a + b\nG(0) = 0\nG(n) = {\n    open '@'\n    H = reduce(P1, Add, 10)\n    H(1)\n}\nG(1)", "ok 11")]
    public async Task ModulesAndDeferredUnits_LowerMarkedReceivers_AndSpreadLiftedCalls(string program, string expected)
    {
        const string url = "https://katlang.org/spread.kat";
        var options = new RunOptions
        {
            DownloadCode = (requested, _) => requested == url
                ? ValueTask.FromResult("public P(x, y)* = x, y\npublic P1(x)* = [x]\npublic HM = P(x, y).F(3)")
                : throw new InvalidOperationException($"404: {requested}"),
        };

        var result = await KatLangEngine.RunAsync(program.Replace("@", url), options);
        var outcome = result switch
        {
            RunResult.Success success => "ok " + SixRouteAgreement.Neutral(success.Value),
            RunResult.EvalFailure failure => "err " + string.Join(" | ", failure.Errors.Select(static error => error.Code)),
            RunResult.ParseFailure failure => "parse " + string.Join(" | ", failure.Errors.Select(static error => error.Code)),
            _ => result.GetType().Name,
        };
        Assert.Equal(expected, outcome);
    }

    // ── Timing (R6): a marked argument runs once, during supply formation, whether or not it is used ──

    [Fact]
    public async Task MarkedArgument_RunsOnceDuringFormation_EvenWhenUnused()
    {
        // The marked argument's ticks precede the call's body; an unmarked argument nothing demands never runs.
        Assert.Equal("ok S[7, 2]", await SummaryOnEveryRoute("T(x)* = x, tick()\nIgnore(*rest) = 7\nIgnore(T(0)), tick()"));
        Assert.Equal("ok S[7, 1]", await SummaryOnEveryRoute("T(x) = x, tick()\nIgnore(*rest) = 7\nIgnore(T(0)), tick()"));
        // Caching is unchanged: `P` is the cached read and never spreads, `P()` a fresh call that does.
        Assert.Equal("ok S[L[S[1, 2], 1, 3], 3]", await SummaryOnEveryRoute("P* = 1, tick() + 1\n[P, P()], tick()"));
    }

    // ── Families, zero-parameter declarations, aliases, carriers ──

    public static TheoryData<string, string> DeclarationKinds => new()
    {
        // A family marked on every clause spreads every call; an unmarked family none.
        { "F(0)* = 0, 0\nF(n)* = n, n * 10\n[F(0), F(2)]", "ok L[0, 0, 2, 20]" },
        { "F(0) = 0, 0\nF(n) = n, n * 10\n[F(0), F(2)]", "ok L[S[0, 0], S[2, 20]]" },
        // A zero-parameter declaration spreads only on an explicit call.
        { "P* = 1, 2\ncount(P)", "ok 2" },
        { "P* = 1, 2\n[P()]", "ok L[1, 2]" },
        { "P* = 1, 2\ncount(P())", "err ArityMismatch" },
        // A collector-only declaration is read bare and spread when called.
        { "Only(*xs)* = xs*\n[Only, Only(1, 2)]", "ok L[S[], 1, 2]" },
        // Aliases inherit the marker through a chain; a transparent alias of a zero-parameter declaration too.
        { "A(x, y)* = x, y\nB = A\nC = B\n[C(1, 2)]", "ok L[1, 2]" },
        { "P* = 1, 2\nQ = P\n[Q, Q()]", "ok L[S[1, 2], 1, 2]" },
        // A structural forwarding carrier is a declaration of its own: marked or not.
        { "A(x, y)* = x, y\nB = { A }\ncount(B(1, 2))", "ok 2" },
        { "A(x, y) = x, y\nB* = { A }\ncount(B(1, 2))", "err ArityMismatch" },
        // Explicit wrappers and bare-forwarding bodies are their own declarations.
        { "A(x, y)* = x, y\nW(x, y) = A(x, y)\ncount(W(1, 2))", "ok 2" },
        { "A(x, y)* = x, y\nG(x, y) = A\ncount(G(1, 2))", "ok 2" },
        // A nested public marked declaration, called through its member path and through `open`.
        { "Lib = {\npublic P(x, y)* = x, y\n}\n[Lib.P(1, 2)]", "ok L[1, 2]" },
        // A marked extension call: `3.Dup` is `Dup(3)`.
        { "Dup(x)* = x, x\n[3.Dup, 4.Dup()]", "ok L[3, 3, 4, 4]" },
    };

    [Theory]
    [MemberData(nameof(DeclarationKinds))]
    public async Task DeclarationKind_SpreadsAsSpecified(string program, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(program));

    // ── Routes that never spread (R3) ──

    public static TheoryData<string, string> NonSpreadingRoutes => new()
    {
        // A call through a parameter.
        { "A(x, y)* = x, y\nApply(f) = count(f(1, 2))\nApply(A)", "ok 2" },
        // A runtime-target alias (an enclosing parameter row).
        { "A(x, y)* = x, y\nUse(f) = {\nG = f\ncount(G(1, 2))\n}\nUse(A)", "ok 2" },
        // `.Algorithm` and `Invoke()` on a captured call.
        { "A(x, y)* = x, y\nBox(meta op) = count(op.Algorithm(1, 2))\nVia(f) = Box(f(0, 0))\nVia(A)", "ok 2" },
        { "A(x, y)* = x, y\nBox(meta op) = count(op.Invoke())\nVia(f) = Box(f(1, 2))\nVia(A)", "ok 2" },
        // A builtin's callback invocation.
        { "Dup(x)* = x, x\nmap([1, 2], Dup)", "ok L[S[1, 1], S[2, 2]]" },
        // A loop's step invocation: the documented workaround is an unmarked wrapper.
        { "Fib(a, b)* = b, a + b\nF(a, b) = Fib(a, b)\nF(0, 1).repeat(10)", "ok S[55, 89]" },
        { "Fib(a, b)* = b, a + b\nF(a, b) = Fib(a, b)\nF(0, 1).while", "err TypeMismatch" },
        // A read is not a call.
        { "P* = 1, 2\nX = P\ncount(X)", "ok 2" },
    };

    [Theory]
    [MemberData(nameof(NonSpreadingRoutes))]
    public async Task NonSpreadingRoute_PassesOneValue(string program, string expected)
        => Assert.Equal(expected, await SummaryOnEveryRoute(program));

    // ── Syntax: heads, attachment, line rules and recovery (R5) ──

    [Theory]
    [InlineData("A* = 1, 2\nA()", "A")]
    [InlineData("A(x, y)* = x, y\nA(1, 2)", "A")]
    [InlineData("public A* = 1\nA()", "A")]
    [InlineData("public A(x)* = x, x\nA(1)", "A")]
    [InlineData("F(0)* = 1\nF(n)* = n\nF(2)", "F")]
    [InlineData("public F(0)* = 1\npublic F(n)* = n\nF(2)", "F")]
    [InlineData("A(x, y)*=x, y\nA(1, 2)", "A")]
    [InlineData("A(x, y)* =\n  x, y\nA(1, 2)", "A")]
    public void MarkedHead_ParsesCleanly_AndMarksItsDeclaration(string source, string name)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        var declaration = Assert.Single(root.Properties, property => property.Name == name);
        var marker = Assert.IsType<OutputSpreadMarker>(declaration.Value.OutputSpread);
        Assert.Equal(name, marker.DeclarationName);
        Assert.NotNull(marker.Span);
    }

    [Fact]
    public void NestedMarkedDeclaration_IsMarkedInItsOwnBody()
    {
        var root = SourceProvenance.ParseValid("Lib = {\npublic P(x)* = x, x\nQ = 1\n}\nLib.P(1)").Root;
        var lib = Assert.IsType<Algorithm.User>(Assert.Single(root.Properties, property => property.Name == "Lib").Value);
        Assert.NotNull(Assert.Single(lib.Properties, property => property.Name == "P").Value.OutputSpread);
        Assert.Null(Assert.Single(lib.Properties, property => property.Name == "Q").Value.OutputSpread);
    }

    [Theory]
    // A detached marker: reported at the star; the declaration is kept, marked.
    [InlineData("A * = 1, 2\nA()", DiagnosticCode.DetachedOutputSpreadMarker, 1, 3, "A")]
    [InlineData("F(x) * = x, x\nF(1)", DiagnosticCode.DetachedOutputSpreadMarker, 1, 6, "F")]
    // A repeated marker: one report over the run; one marker kept.
    [InlineData("A** = 1, 2\nA()", DiagnosticCode.RepeatedOutputSpreadMarker, 1, 2, "A")]
    [InlineData("F(x)** = x, x\nF(1)", DiagnosticCode.RepeatedOutputSpreadMarker, 1, 5, "F")]
    // Some clauses marked: reported at the first clause that differs; the family recovers marked.
    [InlineData("F(0)* = 1, 2\nF(n) = n, n\nF(0)", DiagnosticCode.MixedOutputSpreadMarkers, 2, 1, "F")]
    [InlineData("F(0) = 1, 2\nF(n)* = n, n\nF(0)", DiagnosticCode.MixedOutputSpreadMarkers, 2, 1, "F")]
    public void MalformedMarker_IsReported_AndTheDeclarationIsKept(string source, DiagnosticCode code, int line, int column, string name)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(code, diagnostic.Code);
        Assert.Equal(new SourcePosition(line, column), diagnostic.Span!.Value.Start);
        Assert.NotNull(Assert.Single(parsed.Root.Properties, property => property.Name == name).Value.OutputSpread);
    }

    private const string GraceOnPropertyNameMessage = "Grace operator cannot be applied to property names.";

    /// <summary>
    /// Grace before a MARKED head (<c>~A* = …</c>, <c>~public A* = …</c>) is the invalid-grace property
    /// diagnostic, and the property is kept with its marker, exactly as for an unmarked head: the grace head
    /// scan reads the head after its marker run through the property lookaheads, which admit the
    /// output-spreading marker run. It used to admit none, so <c>~A* = 1</c> fell to stray-<c>=</c> recovery
    /// (an <c>UnexpectedToken</c> at the <c>=</c>, no property) and <c>~public A* = 1</c> to the lone-marker
    /// report (<c>Grace `~` can only be applied to a parameter or name occurrence.</c>). A malformed marker
    /// run keeps its own report beside the grace diagnostic. The complete diagnostic list is pinned, in
    /// reporting order, as <c>Code [span] Message</c>.
    /// </summary>
    [Theory]
    [InlineData("~A* = 1", false, "[1:3, 1:4)",
        "InvalidGraceMarker [1:1, 1:2) " + GraceOnPropertyNameMessage)]
    [InlineData("~public A* = 1", true, "[1:10, 1:11)",
        "InvalidGraceMarker [1:1, 1:2) " + GraceOnPropertyNameMessage)]
    [InlineData("~~A* = 1, 2\nA()", false, "[1:4, 1:5)",
        "InvalidGraceMarker [1:1, 1:3) " + GraceOnPropertyNameMessage)]
    [InlineData("~A * = 1, 2\nA()", false, "[1:4, 1:5)",
        "InvalidGraceMarker [1:1, 1:2) " + GraceOnPropertyNameMessage,
        "DetachedOutputSpreadMarker [1:4, 1:5) The output-spreading marker `*` must be directly attached to the declaration's name: write `A* = …`.")]
    [InlineData("~A** = 1, 2\nA()", false, "[1:3, 1:4)",
        "InvalidGraceMarker [1:1, 1:2) " + GraceOnPropertyNameMessage,
        "RepeatedOutputSpreadMarker [1:3, 1:5) A declaration takes exactly one output-spreading marker: write `A* = …`.")]
    [InlineData("~public A * = 1, 2\nA()", true, "[1:11, 1:12)",
        "InvalidGraceMarker [1:1, 1:2) " + GraceOnPropertyNameMessage,
        "DetachedOutputSpreadMarker [1:11, 1:12) The output-spreading marker `*` must be directly attached to the declaration's name: write `A* = …`.")]
    public void GraceOnAMarkedHead_IsTheInvalidGraceDiagnostic_AndKeepsTheMarkedProperty(
        string source, bool isPublic, string markerSpan, params string[] diagnostics)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);

        Assert.Equal(diagnostics, parsed.Diagnostics.Select(d => $"{d.Code} {d.Span} {d.Message}"));
        var declaration = Assert.Single(parsed.Root.Properties);
        Assert.Equal("A", declaration.Name);
        Assert.Equal(isPublic, declaration.IsPublic);
        var marker = Assert.IsType<OutputSpreadMarker>(declaration.Value.OutputSpread);
        Assert.Equal("A", marker.DeclarationName);
        Assert.Equal(markerSpan, marker.Span.ToString());
    }

    [Theory]
    [InlineData("a*, b = 1, 2\na", 1, 2)]
    [InlineData("x, y* = 1, 2\nx", 1, 5)]
    [InlineData("*xs* = 1, 2\nxs", 1, 4)]
    public void MarkerOnADeconstructionTarget_IsReported_AndDropped(string source, int line, int column)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnDeconstructionTarget, diagnostic.Code);
        Assert.Equal(new SourcePosition(line, column), diagnostic.Span!.Value.Start);
        Assert.All(parsed.Root.Properties, property => Assert.Null(property.Value.OutputSpread));
    }

    [Theory]
    // Heads are line-local: the marker and the `=` share the name's (or the `)`'s) line.
    [InlineData("A = 1, 2\nA*\n= 3")]
    [InlineData("F(x) = x, x\nF(1)*\n= 3")]
    [InlineData("A = 1, 2\n~A*\n= 3")]
    public void SplitHead_IsNoDeclaration(string source)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        Assert.Contains(parsed.Diagnostics, d => d.Code == DiagnosticCode.UnexpectedToken);
        Assert.All(parsed.Root.Properties, property => Assert.Null(property.Value.OutputSpread));
    }

    [Fact]
    public void DeclarationHead_IsNeverTheOperandOfADanglingStar()
    {
        // `X = 2 *` ends in a detached star — an incomplete multiplication — and the next line's marked head is a
        // declaration, never its operand (#9): one missing-operand report, and `A` keeps its scope and its marker.
        var parsed = SourceProvenance.ParseAllowingDiagnostics("X = 2 *\nA* = 3\nX");
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.UnexpectedToken, diagnostic.Code);
        Assert.Equal(new SourcePosition(1, 7), diagnostic.Span!.Value.Start);
        Assert.NotNull(Assert.Single(parsed.Root.Properties, property => property.Name == "A").Value.OutputSpread);
    }

    [Fact]
    public void AttachedLineFinalSpread_BeforeAMarkedHead_CompletesItsRow()
    {
        // `A*` at the end of its line is a spread row; the next line's head is a marked declaration.
        var root = SourceProvenance.ParseValid("A = 1, 2\nB = A*\nC* = 3\nB, C()").Root;
        Assert.NotNull(Assert.Single(root.Properties, property => property.Name == "C").Value.OutputSpread);
        Assert.Null(Assert.Single(root.Properties, property => property.Name == "B").Value.OutputSpread);
    }

    // ── Declarations the marker is not allowed on (R4) ──

    [Theory]
    [InlineData("A(x, y)* = x, y\nB* = A\nB(1, 2)", 2, 2, "B(x, y)* = A(x, y)")]
    [InlineData("P* = 1\nQ* = P\nQ()", 2, 2, "Q* = P()")]
    [InlineData("A(x, *ys)* = x, ys*\nB* = A\nB(1)", 2, 2, "B(x, *ys)* = A(x, ys*)")]
    public void MarkerOnATransparentAlias_IsReported_WithAMarkedWrapperSuggestion(string source, int line, int column, string suggestion)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnAlias, diagnostic.Code);
        Assert.Equal(new SourcePosition(line, column), diagnostic.Span!.Value.Start);
        Assert.Contains($"`{suggestion}`", diagnostic.Message);
    }

    [Theory]
    [InlineData("F(f) = {\nG* = f\nG(1)\n}\nF({ x + 1 })")]
    [InlineData("Mk(meta op) = op\nR = Mk(Inc(1))\nInc(x) = x + 1\nH* = R.Algorithm\nH(2)")]
    public void MarkerOnARuntimeTargetAlias_IsReported(string source)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnAlias, diagnostic.Code);
        Assert.Contains("runtime-target alias", diagnostic.Message);
    }

    [Fact]
    public void MarkerOnACalculationLink_IsReported()
    {
        // `A* = Mk.Algorithm` with `Mk(meta op)` lifts to the calculation `A(op)`: a call through a link is never spread.
        var parsed = SourceProvenance.ParseAllowingDiagnostics("Mk(meta op) = op\nA* = Mk.Algorithm\n1");
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.OutputSpreadMarkerOnAlias, diagnostic.Code);
        Assert.Contains("`.Algorithm` link", diagnostic.Message);
        Assert.Equal(new SourcePosition(2, 2), diagnostic.Span!.Value.Start);
    }

    [Theory]
    // A failed binding-pattern scan's memo also covers the postfix stars it tolerates, so a long same-line list of
    // spread-marked items costs linear lookahead (Codex review round 1).
    [InlineData("open ", "A*, ")]
    [InlineData("", "A*, ")]
    [InlineData("", "a* b, ")]
    public void PostfixStarRuns_KeepHeadLookaheadLinear(string prefix, string unit)
    {
        long previousSteps = 0;
        foreach (var length in new[] { 5_000, 10_000 })
        {
            var source = prefix + string.Concat(Enumerable.Repeat(unit, length)) + "Z\nGood=41\nGood";
            var observations = new ParserTraversalObservations();
            var parsed = Parser.ParseSyntaxObserved(source, observations);
            Assert.Single(parsed.Root.Properties, property => property.Name == "Good");
            Assert.True(observations.TokenSteps > 0);
            if (previousSteps > 0)
                Assert.True(observations.TokenSteps <= 2.5 * previousSteps, $"{unit}: {previousSteps} -> {observations.TokenSteps}");
            previousSteps = observations.TokenSteps;
        }
    }

    [Fact]
    public void MarkerOnAModuleHolder_IsReported()
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics("M* = load('https://katlang.org/lib.kat')\nM");
        var diagnostic = Assert.Single(parsed.Diagnostics, d => d.Code == DiagnosticCode.OutputSpreadMarkerOnAlias);
        Assert.Equal(new SourcePosition(1, 2), diagnostic.Span!.Value.Start);
    }

    [Fact]
    public void MarkerOnACarrier_IsAllowed()
        => _ = SourceProvenance.ParseValid("A(x, y) = x, y\nB* = { A }\nB(1, 2)");

    // ── Diagnostics: the note on the call's own failure ──

    [Theory]
    [InlineData("A(x, y)* = x, y\ncount(A(1, 2))", "Note: `A(1, 2)` supplies 2 arguments here because `A` is declared with `*` (line 1).")]
    [InlineData("A(x, y)* = x, y\nAdd(x, y) = x + y\n5.Add(A(1, 2))", "Note: `A(1, 2)` supplies 2 arguments here because `A` is declared with `*` (line 1).")]
    [InlineData("\nFib(a, b)* = b, a + b\nFib(0, 1).repeat(10)", "Note: `Fib(0, 1)` supplies 2 arguments here because `Fib` is declared with `*` (line 2).")]
    [InlineData("P* = 1, 2\nB = { P }\nQ = P\ncount(Q())", "Note: `Q()` supplies 2 arguments here because `P` is declared with `*` (line 1).")]
    [InlineData("A(x, y)* = x, y\nCap(meta op, x) = 1\nCap(A(1, 2))", "Note: `A(1, 2)` is spread into separate arguments here because `A` is declared with `*` (line 1).")]
    [InlineData("A(x, y)* = x, y\nB(x)* = x, x\nAdd(x, y) = x + y\nAdd(A(1, 2), B(3))", "Note: `B(3)` is spread into separate arguments here because `B` is declared with `*` (line 2).")]
    public async Task OwnFailure_NamesTheMarkedDeclaration(string source, string note)
    {
        var outcome = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", outcome.Kind);
        Assert.Contains(note + " To pass its output as one value, write `{ ", Assert.Single(outcome.Errors));
    }

    [Fact]
    public void OwnFailure_KeepsItsKindPayloadAndSpan()
    {
        var marked = SourceProvenance.ParseValid("A(x, y)* = x, y\ncount(A(1, 2))").Evaluate();
        var written = SourceProvenance.ParseValid("A(x, y) = x, y\ncount(A(1, 2)*)").Evaluate();
        Assert.True(marked.IsError && written.IsError);
        // Record equality ignores the note: the failure is the explicit counterpart's, kind and payload included,
        // under the same call frame, starting where the call starts (the written star only lengthens the call).
        Assert.Equal(Innermost(written.Error), Innermost(marked.Error));
        var markedFrame = Assert.IsType<EvalError.WithContext>(marked.Error);
        var writtenFrame = Assert.IsType<EvalError.WithContext>(written.Error);
        Assert.Equal(writtenFrame.Context, markedFrame.Context);
        Assert.Equal(writtenFrame.Span!.Value.Start, markedFrame.Span!.Value.Start);
        Assert.Null(Innermost(written.Error).OutputSpreadNotes);
        Assert.Single(Innermost(marked.Error).OutputSpreadNotes!);
        Assert.Equal(KatLangError.FromEvalError(written.Error).Code, KatLangError.FromEvalError(marked.Error).Code);
    }

    [Fact]
    public async Task CapturedCallFailure_NamesTheMarkedDeclaration_OnThePlannedRoute()
    {
        // The captured `count(P())` runs through its invocation plan (Codex review round 1).
        var outcome = await SixRouteAgreement.OnEveryRouteAsync("P* = 1, 2\nRun(meta op) = op.Invoke()\nRun(count(P()))");
        Assert.Equal("err", outcome.Kind);
        Assert.Contains("Note: `P()` supplies 2 arguments here because `P` is declared with `*` (line 1).", Assert.Single(outcome.Errors));
    }

    [Theory]
    // A failure from inside the callee is not the call's own: no note.
    [InlineData("A(x, y)* = x, y\nInner(x) = count(x, x)\nOuter(a, b) = Inner(a)\nOuter(A(1, 2))")]
    // No inserted spread: no note.
    [InlineData("A(x, y) = x, y\ncount(A(1, 2)*)")]
    // A META refusal of a WRITTEN argument is not the inserted spread's doing (Codex review round 1).
    [InlineData("P* = 7\nC(meta op, x) = 0\nC(5, P())")]
    public async Task OtherFailures_CarryNoNote(string source)
    {
        var outcome = await SixRouteAgreement.OnEveryRouteAsync(source);
        Assert.Equal("err", outcome.Kind);
        Assert.DoesNotContain("Note: `", Assert.Single(outcome.Errors));
    }

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    // ── Elaboration: the inserted node, its span, and sharing ──

    [Fact]
    public void InsertedSpread_TakesTheCallsSpan_AndNamesTheDeclaration()
    {
        var root = SourceProvenance.ParseValid("A(x, y)* = x, y\ncount([A(1, 2)])").Root;
        var call = Assert.IsType<Expr.Call>(Assert.Single(root.Output));
        var list = Assert.IsType<Expr.ListLiteral>(Assert.Single(call.Args));
        var spread = Assert.IsType<Expr.SequenceSpread>(Assert.Single(list.Items));
        Assert.Equal("A", spread.InsertedFor!.DeclarationName);
        Assert.Null(spread.SpreadMarkerSpan);
        Assert.Equal(spread.Operand.Span, spread.Span);
        Assert.Equal(new SourceSpan(2, 8, 2, 15), spread.Span);
    }

    [Fact]
    public void LiftedCalls_KeepSharingTheirOneImplicitArgumentBundle()
    {
        // FE-2: every lifted reference to one callee in one rewrite region shares ONE synthesized argument bundle;
        // spreading wraps the call node that holds it, never the bundle.
        var root = SourceProvenance.ParseValid("A(x, y)* = x, y\nS = [A, A]\nS(1, 2)").Root;
        var s = Assert.IsType<Algorithm.User>(Assert.Single(root.Properties, property => property.Name == "S").Value);
        var list = Assert.IsType<Expr.ListLiteral>(Assert.Single(s.Output));
        var calls = list.Items.Select(item => Assert.IsType<Expr.Call>(Assert.IsType<Expr.SequenceSpread>(item).Operand)).ToList();
        Assert.Equal(2, calls.Count);
        Assert.Same(calls[0].Args, calls[1].Args);
    }

    [Fact]
    public void ProgramWithoutMarkers_ElaboratesExactlyAsBefore()
    {
        // No admission met a marker, so no call is examined: the unmarked counterpart of a marked program keeps its
        // unspread calls.
        var root = SourceProvenance.ParseValid("A(x, y) = x, y\ncount(A(1, 2))").Root;
        var call = Assert.IsType<Expr.Call>(Assert.Single(root.Output));
        Assert.IsType<Expr.Call>(Assert.Single(call.Args));
    }

    // ── Loaded modules: a module's marked declaration spreads its importers' calls ──

    [Fact]
    public async Task ModuleMember_SpreadsTheImportersCalls_WithALocationlessNote()
    {
        const string url = "https://katlang.org/spread.kat";
        var options = new RunOptions
        {
            DownloadCode = (requested, _) => requested == url
                ? ValueTask.FromResult("public P(x, y)* = x, y\npublic Q(x) = [P(x, x)]")
                : throw new InvalidOperationException($"404: {requested}"),
        };

        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync($"open '{url}'\n[P(1, 2)], Q(3)", options));
        Assert.Equal("S[L[1, 2], L[3, 3]]", SixRouteAgreement.Neutral(success.Value));

        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync($"open '{url}'\ncount(P(1, 2))", options));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.ArityMismatch, error.Code);
        Assert.Contains("Note: `P(1, 2)` supplies 2 arguments here because `P` is declared with `*`. ", error.Message);

        // A deferred unit — a clause branch that loads the module — spreads its calls too: its operation inherits the
        // eager admission's marker fact and adds the loaded unit's own (Codex review round 1).
        var deferred = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(
            $"Add(x, y) = x + y\nF(0) = 0\nF(n) = {{\n    open '{url}'\n    Add(P(1, 2))\n}}\nF(1)", options));
        Assert.Equal("3", SixRouteAgreement.Neutral(deferred.Value));
        var inherited = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(
            $"A(x, y)* = x, y\nAdd(x, y) = x + y\nF(0) = 0\nF(n) = {{\n    open '{url}'\n    Add(A(1, 2))\n}}\nF(1)", options));
        Assert.Equal("3", SixRouteAgreement.Neutral(inherited.Value));
    }

    // ── The editor: the marker in signatures, no site for an inserted node ──

    [Fact]
    public void Signature_ShowsTheMarker_OnTheDeclarationAndItsAliases()
    {
        var parsed = SourceProvenance.ParseValid("A(x, y)* = x, y\nB = A\nP* = 1\nC = { A }\nW(x) = x\nW(A(1, 2))");
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        Assert.Equal("A(x, y)*", Assert.Single(model.FindProperties("A")).DisplaySignature);
        Assert.True(Assert.Single(model.FindProperties("A")).SpreadsOutput);
        Assert.Equal("B(x, y)*", Assert.Single(model.FindProperties("B")).DisplaySignature);
        Assert.Equal("P*", Assert.Single(model.FindProperties("P")).DisplaySignature);
        // A carrier is a declaration of its own, and this one is unmarked.
        Assert.False(Assert.Single(model.FindProperties("C")).SpreadsOutput);
        Assert.Equal("W(x)", Assert.Single(model.FindProperties("W")).DisplaySignature);
    }

    [Fact]
    public void InsertedSpreads_CreateNoSemanticSites()
    {
        var marked = SemanticModelBuilder.Build(SourceProvenance.ParseValid("A(x, y)* = x, y\n[A(1, 2), count({ A(3, 4) })]").Parsed);
        // The same columns, so occurrence spans compare directly.
        var plain = SemanticModelBuilder.Build(SourceProvenance.ParseValid("A(x, y) =  x, y\n[A(1, 2), count({ A(3, 4) })]").Parsed);
        Assert.Equal(
            plain.IdentifierOccurrences.Select(static occurrence => (occurrence.Name, occurrence.Span)),
            marked.IdentifierOccurrences.Select(static occurrence => (occurrence.Name, occurrence.Span)));
        Assert.Equal(
            plain.IdentifierResolutions.Select(static resolution => (resolution.Occurrence.Name, resolution.Occurrence.Span)),
            marked.IdentifierResolutions.Select(static resolution => (resolution.Occurrence.Name, resolution.Occurrence.Span)));
        var hover = marked.FindResolutionAt(new SourcePosition(2, 2));
        Assert.Equal("A(x, y)*", hover!.ResolvedProperty!.DisplaySignature);
    }
}
