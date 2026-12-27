using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// THE FIXED VERDICT (MOD-10; owner decisions of 2026-12-12, option (b), and of 2026-12-14, option (c)). Before a clause that
/// loads a module is selected, the front end reports every verdict that no module of the clause can change: one that reads
/// only written text no module of the clause can change. One condition decides it for every pass and every diagnostic, so no
/// list of kinds is kept: since 2026-12-14 the Grace and spread markers, collecting bindings, the output rule for inferred
/// parameters, A1's self-dependent inference, the forwarding verdicts that read an inferred list, local and prelude callees,
/// absent or missing open targets, the clause's own declarations and the written form of a <c>load</c> directive join by
/// the same condition. It acquires, fetches and elaborates nothing for this, and the report is the diagnostic selection
/// gives (code, message, severity, position). Every other verdict waits for selection, only for a reason MOD-10 names.
/// C# only: Lean has no deferred module form.
/// <para>Each kind's witness, beside <c>H(0) = 42</c>, is refused before anything runs and with nothing fetched by
/// <see cref="Parser.ParseAsync(string, RunOptions?)"/>, by <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>,
/// and by the asynchronous run a host operation forces onto the async twin; the forced twin evaluates a parsed tree and
/// starts only from a parse without errors, so it never starts either. The synchronous entries cannot load a module and
/// refuse a downloader before processing anything, so their witness is the EAGER TWIN, the same text with the module's
/// content written in place, which reports the same diagnostics. Each kind's control, in a form a module can change,
/// still runs to 42 unselected with nothing fetched, and is refused at selection after one fetch, differently under a
/// module that decides it.</para>
/// </summary>
public sealed class FixedVerdictTests
{
    private const string ModuleUrl = "https://katlang.org/fixed-verdicts/a.kat";
    private const string HeldUrl = "https://katlang.org/fixed-verdicts/held.kat";
    private const string NeutralModule = "public A = 1";
    private const string HeldModule = "public G(x) = {\n    public F(z) = z + x\n    0\n}";

    private sealed record Witness(string Program, DiagnosticCode Code, SourceSpan Span);

    /// <summary>
    /// The kinds, numbered as the owner decision of 2026-12-12 lists them, and the forms the owner decision of 2026-12-14
    /// (option (c)) joins by the same condition, marked (c). <c>$OPEN</c> is the clause's <c>open</c> of the module,
    /// <c>$MODULE</c> the module as one target of an <c>open</c> list, <c>$LOAD</c> a plain-value load of it, and
    /// <c>$HELD</c> a load the program itself performs (written last, so the eager twin keeps every position). A form
    /// beside a value load waits under an <c>open</c> of the module, which may supply a name its list reads (the controls).
    /// The rows without a mark concern a body with its own inferred input (2026-12-27).
    /// </summary>
    private static readonly Dictionary<string, Witness> Witnesses = new()
    {
        ["1: a bare load"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n + load\n}\nH(0)",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(4, 9, 4, 13)),
        ["1: a bare load on the edge of a written block"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B = { public V = 1 }\n    B.load\n}\nH(0)",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(5, 7, 5, 11)),
        // The decision's example: a load value supplies no bare name.
        ["2: an undeclared name beside a value load"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp + Missing\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 11, 4, 18)),
        ["2: an undeclared name in a written list"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    F(x) = x + Missing\n    F(n)\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 16, 4, 23)),
        ["3: a property beside a written parameter"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F(x) = {\n        x = 1\n        x\n    }\n    F(n)\n}\nH(0)",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(5, 9, 5, 10)),
        ["3: a property beside the clause's binder"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n = 5\n    n\n}\nH(0)",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(4, 5, 4, 6)),
        ["4: an open of the clause's binder"] = new("H(0) = 42\nH(n) = {\n    open n, $MODULE\n    n\n}\nH(0)",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(3, 10, 3, 11)),
        ["4: an open of a written parameter"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F(x) = {\n        open x\n        1\n    }\n    F(n)\n}\nH(0)",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(5, 14, 5, 15)),
        ["4: an open of an outside declaration that needs a call"] = new("F(x) = x\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open F\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(6, 14, 6, 15)),
        ["5: a step into a private member"] = new("L = {\n    P = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open L.P\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(9, 14, 9, 17)),
        ["5: a step into a branch-only member"] = new("F(0) = 0\nF(n) = {\n    public Box = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open F.Box\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(10, 14, 10, 19)),
        ["6: two written providers"] = new("A1 = { public X = 1 }\nB1 = { public X = 2 }\nH(0) = 42\nH(n) = {\n    $OPEN\n    C = {\n        open A1, B1\n        X\n    }\n    C\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(8, 9, 8, 10)),
        ["7: a callee forwarded as a row"] = new("F(x) = x * 2\nH(0) = 42\nH(n) = {\n    $OPEN\n    F\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6)),
        ["7: a callee forwarded into a written list"] = new("F(x) = x * 2\nH(0) = 42\nH(n) = {\n    $OPEN\n    G(y) = F\n    G(n)\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 12, 5, 13)),
        ["7: a clause family forwarded by name"] = new("S(1) = 1\nS(-1) = -1\nH(0) = 42\nH(n) = {\n    $OPEN\n    G(y) = S\n    G(n)\n}\nH(0)",
            DiagnosticCode.UnforwardableCallable, new SourceSpan(6, 12, 6, 13)),
        ["7: a clause family lifted into a formula"] = new("S(1) = 1\nS(-1) = -1\nH(0) = 42\nH(n) = {\n    $OPEN\n    T = S + 1\n    T(n)\n}\nH(0)",
            DiagnosticCode.UnliftableClauseFamily, new SourceSpan(6, 9, 6, 10)),
        ["8: a never-passing path through a module the program loads"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    E.G.F(n)\n}\nH(0)\nE = $HELD",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 13)),
        ["8: through a reference to a module the program loads"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    R.F(n)\n}\nH(0)\nR = E.G\nE = $HELD",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 11)),
        // The forms the owner decision of 2026-12-14 (option (c)) joins by the same condition, (c) below.
        ["(c): a Grace marker on the clause's binder"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    ~n + 1\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(4, 5, 4, 7)),
        ["(c): an inferred parameter list without an output, beside a value load"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    G = { a, b = x, 1 }\n    n\n}\nH(0)",
            DiagnosticCode.ExplicitParametersRequireOutput, new SourceSpan(4, 18, 4, 19)),
        ["(c): a self-dependent inference, beside a value load"] = new("H(0) = 42\nH(k) = {\n    Tmp = $LOAD\n    L = { public m = P.R }\n    L2 = { public n = { public m = 1 } }\n    P = {\n        public R = C\n        C = {\n            open L\n            public n = 1\n            m\n        }\n        N = {\n            open L2\n            public S = n\n            0\n        }\n        R.n + N.S.m\n    }\n    k\n}\nH(0)",
            DiagnosticCode.SelfDependentInferredParameters, new SourceSpan(6, 5, 6, 6)),
        ["(c): two collectors lifted into one list, beside a value load"] = new("C1(a, *p) = a\nC2(b, *q) = b\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    K = C1 + C2\n    n\n}\nH(0)",
            DiagnosticCode.InvalidCollectingBinding, new SourceSpan(6, 14, 6, 16)),
        ["(c): an output-spreading marker on an alias, beside a value load"] = new("A(x, y)* = x, y\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    B* = A\n    n\n}\nH(0)",
            DiagnosticCode.OutputSpreadMarkerOnAlias, new SourceSpan(5, 6, 5, 7)),
        ["(c): a marked reference whose call only inference decides, beside a value load"] = new("Q(x) = [x]\nP* = Q + 0\nAdd(a, b) = a + b\nInc(x) = x + 1\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    G = reduce(P, Add, Inc)\n    n\n}\nH(0)",
            DiagnosticCode.OutputSpreadReferenceNeedsCall, new SourceSpan(8, 16, 8, 17)),
        ["(c): a callee of the clause forwarded into a written list"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F(q) = q * 2\n    A(p) = F\n    n\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 12, 5, 13)),
        ["(c): a callee with an inferred list forwarded, beside a value load"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    G = y * 2\n    G\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6)),
        ["(c): forwarding a lone inferred name beside an unread holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = E\n    A\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6)),
        ["opening a body with its own inferred input beside an unread holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = x\n    B = { open A\n        1 }\n    B\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(5, 16, 5, 17)),
        // The input settles the receiver, so a certain fallback on such a body is fixed whichever diagnostic its name gets,
        // wherever the body is written, and through a reference no module can reach.
        ["a missing fallback on a body with its own inferred input, beside a module open in another block"] = new("H(0) = 42\nH(n) = {\n    B = {\n        $OPEN\n        5\n    }\n    A = x\n    G() = A.foo\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(8, 13, 8, 16)),
        ["a missing fallback on such a body written outside the clause, beside a read holder"] = new("A = x\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    U = Tmp.A\n    G() = A.foo\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 13, 6, 16)),
        ["a missing fallback through a reference to such a body, beside an unread holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = x\n    B = A\n    B.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 7, 6, 10)),
        ["a fallback two written providers supply on such a body, beside an unread holder"] = new("open M1, M2\nM1 = { public foo(v) = v }\nM2 = { public foo(v) = v }\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = x\n    G() = A.foo\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(8, 13, 8, 16)),
        ["a load fallback on such a body, beside an unread holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = x\n    G() = A.load\n    n\n}\nH(0)",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(5, 13, 5, 17)),
        ["(c): opening a reference beside an unread holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    L(x) = x\n    A = L\n    B = { open A\n        1 }\n    B\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(6, 16, 6, 17)),
        ["(c): intrinsic Grace on a fixed inferred parameter"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    K = x.~string\n    K(5)\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(4, 11, 4, 18)),
        ["(c): a prelude callee forwarded as a row"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    count\n}\nH(0)",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(4, 5, 4, 10)),
        ["(c): an open of a prelude callee"] = new("H(0) = 42\nH(n) = {\n    open count, $MODULE\n    n\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(3, 10, 3, 15)),
        ["(c): an open of a declaration of the clause that needs a call"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    S(p) = p\n    B = {\n        open S\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.IllegalInOpen, new SourceSpan(6, 14, 6, 15)),
        ["(c): an open head no level declares"] = new("H(0) = 42\nH(n) = {\n    open Q, $MODULE\n    n\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(3, 10, 3, 11)),
        ["(c): a step an outside declaration does not declare"] = new("L = { public X = 1 }\nH(0) = 42\nH(n) = {\n    open L.Nope, $MODULE\n    n\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(4, 10, 4, 16)),
        ["(c): a private step into a declaration of the clause"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    L = {\n        P = { public V = 1 }\n        0\n    }\n    B = {\n        open L.P\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(9, 14, 9, 17)),
        ["(c): a step an inline open block does not declare"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B = {\n        open { public X = 1 }.Nope\n        1\n    }\n    B\n}\nH(0)",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(5, 14, 5, 35)),
        // A module the clause opens in another block supplies nothing to this row.
        ["(c): an undeclared name beside a module open in another block"] = new("H(0) = 42\nH(n) = {\n    B = {\n        $OPEN\n        5\n    }\n    n + Missing\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(7, 9, 7, 16)),
    };

    public static TheoryData<string> WitnessNames => [.. Witnesses.Keys];

    private sealed record Control(string Program, DiagnosticCode Code, SourceSpan Span, string DecidingModule, string Decided, string RefusingModule = NeutralModule);

    /// <summary>
    /// The same kinds in forms a module of the clause can change. Each is refused at selection under its refusing module
    /// (<see cref="NeutralModule"/> unless it names another) with the kind's code at the given position, and gives
    /// <c>Decided</c> (a value, or another refusal's code) under the module that decides it. <c>$CALL</c> is the last row.
    /// </summary>
    private static readonly Dictionary<string, Control> Controls = new()
    {
        // `M.load` falls back to a bare load only if the module supplies M.
        ["1: a load fallback whose head the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    M.load\n}\n$CALL",
            DiagnosticCode.UnboundLoadReference, new SourceSpan(4, 7, 4, 11), NeutralModule, nameof(KatLangErrorCode.UndeclaredIdentifier), "public M = { public B = 1 }"),
        ["2: an undeclared name the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    n + Missing\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 16), "public Missing = 1", "2"),
        ["3: a property beside an inferred parameter the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    F = {\n        B = {\n            y = 1\n            y\n        }\n        y + B\n    }\n    n\n}\n$CALL",
            DiagnosticCode.ParameterPropertyCollision, new SourceSpan(6, 13, 6, 14), "public y = 1", "1"),
        ["4: an open of a declaration whose inferred list the module may empty"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    T = {\n        public V = y\n        y\n    }\n    B = {\n        open T\n        V\n    }\n    B\n}\n$CALL",
            DiagnosticCode.IllegalInOpen, new SourceSpan(9, 14, 9, 15), "public y = 1", "1"),
        ["4: the module may remove an inferred binding of the open head"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B = { open X\n        X }\n    n\n}\n$CALL",
            DiagnosticCode.OpenTargetIsParameter, new SourceSpan(4, 16, 4, 17), "public X = 2", nameof(KatLangErrorCode.UnresolvedOpenTarget)),
        ["5: a step through a load value"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    B = {\n        open Tmp.P\n        1\n    }\n    B\n}\n$CALL",
            DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(5, 14, 5, 19), "public P = { public V = 5 }", "1"),
        // The module's open level is nearer than the written one, so it may provide X first.
        ["6: two written providers farther out than the module"] = new("A1 = { public X = 1 }\nB1 = { public X = 2 }\nH(0) = 42\nH(n) = {\n    C = {\n        open A1, B1\n        D = {\n            $OPEN\n            X\n        }\n        D\n    }\n    C\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(9, 13, 9, 14), "public X = 3", "3"),
        // A module that supplies `x` with a member `foo` makes `A` a reference to it, and no fallback is needed.
        ["6: two written providers of a fallback whose receiver the module may change"] = new("open M1, M2\nM1 = { public foo(v) = v }\nM2 = { public foo(v) = v }\nH(0) = 42\nH(n) = {\n    $OPEN\n    A = x\n    G() = A.foo\n    G()\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(8, 13, 8, 16), "public x = { public foo = 7 }", "7"),
        ["7: a callee whose inferred list the module may empty"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    G = y * 2\n    G\n}\n$CALL",
            DiagnosticCode.UnforwardableParameter, new SourceSpan(5, 5, 5, 6), "public y = 3", "6"),
        ["8: a path through the clause's own load value"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Tmp.G.F(n)\n}\n$CALL",
            DiagnosticCode.LocalOnlyProperty, new SourceSpan(4, 5, 4, 15), "public G = {\n    public F(z) = z + 1\n    0\n}", "2", HeldModule),
        // A module that supplies `y` makes the marker name an opened property.
        ["(c): a Grace marker on a name the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    G = ~y + 1\n    n\n}\n$CALL",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(4, 9, 4, 11), NeutralModule, "1", "public y = 1"),
        ["(c): an inferred parameter list without an output, which the module may empty"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    G = { a, b = x, 1 }\n    n\n}\n$CALL",
            DiagnosticCode.ExplicitParametersRequireOutput, new SourceSpan(4, 18, 4, 19), "public x = 1", "1"),
        ["(c): a self-dependent inference the module may settle"] = new("H(0) = 42\nH(k) = {\n    $OPEN\n    L = { public m = P.R }\n    L2 = { public n = { public m = 1 } }\n    P = {\n        public R = C\n        C = {\n            open L\n            public n = 1\n            m\n        }\n        N = {\n            open L2\n            public S = n\n            0\n        }\n        R.n + N.S.m\n    }\n    k\n}\n$CALL",
            DiagnosticCode.SelfDependentInferredParameters, new SourceSpan(6, 5, 6, 6), "public n = 1", "1"),
        // A module that supplies a collecting callee `Cx` gives the lifted list a second collector.
        ["(c): a lifted collector the module may supply"] = new("C1(a, *p) = a\nH(0) = 42\nH(n) = {\n    $OPEN\n    K = C1 + Cx\n    n\n}\n$CALL",
            DiagnosticCode.InvalidCollectingBinding, new SourceSpan(5, 14, 5, 16), NeutralModule, "1", "public Cx(b, *q) = b"),
        // A module that supplies `Y` makes the marked `B` an alias.
        ["(c): a marked reference to a name the module may supply"] = new("H(0) = 42\nH(n) = {\n    $OPEN\n    B* = Y\n    n\n}\n$CALL",
            DiagnosticCode.OutputSpreadMarkerOnAlias, new SourceSpan(4, 6, 4, 7), NeutralModule, "1", "public Y(x) = x"),
        // Whether the clause's `Ref = P` is a reference at all is OD-D's verdict on a chase through `P`'s row `F` and the
        // names `F` reads: under a module that supplies `X`, `open Ref` provides nothing, and `Q` is `Other`'s alone.
        ["(c): a reference of the clause whose chase the module may change"] = new("H(0) = 42\nH(n) = {\n    open $MODULE, Back\n    Back = { public N = G.R }\n    G = {\n        public R = C\n        C = {\n            public X = Ref\n            N\n        }\n        0\n    }\n    F = {\n        open G.R\n        X\n    }\n    P = {\n        public Q = 42\n        F\n    }\n    Ref = P\n    Other = { public Q = 1 }\n    K = {\n        open Ref, Other\n        Q + 0\n    }\n    K\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(25, 9, 25, 10), "public X = 1", "1"),
    };

    public static TheoryData<string> ControlNames => [.. Controls.Keys];

    /// <summary>The program with a module reference, and its eager twin with <paramref name="module"/> written in place.</summary>
    private static (string Deferred, string Eager) Forms(string program, string module = NeutralModule) => (
        program.Replace("$OPEN", "open '" + ModuleUrl + "'", StringComparison.Ordinal)
            .Replace("$MODULE", "'" + ModuleUrl + "'", StringComparison.Ordinal)
            .Replace("$LOAD", "load('" + ModuleUrl + "')", StringComparison.Ordinal)
            .Replace("$HELD", "load('" + HeldUrl + "')", StringComparison.Ordinal),
        program.Replace("$OPEN", "open { " + module + " }", StringComparison.Ordinal)
            .Replace("$MODULE", "{ " + module + " }", StringComparison.Ordinal)
            .Replace("$LOAD", "{ " + module + " }", StringComparison.Ordinal)
            .Replace("$HELD", "{\n" + HeldModule + "\n}", StringComparison.Ordinal));

    /// <summary>A downloader that serves <paramref name="module"/> for the clause's module and records every fetch.</summary>
    private static RunOptions Serving(List<string> fetched, string module = NeutralModule, bool forceAsyncTwin = false) => new()
    {
        DownloadCode = (url, _) =>
        {
            lock (fetched) fetched.Add(url);
            return ValueTask.FromResult(url == HeldUrl ? HeldModule : module);
        },
        // An asynchronous host operation the program never calls: it forces the run onto the async twin.
        HostOperations = forceAsyncTwin
            ? HostOperations.Create(HostOperation.CreateAsync("unused", (_, _) => throw new InvalidOperationException("never called")))
            : null,
    };

    private static (KatLangErrorCode Code, SourceSpan? Span, string Message)[] Reports(IEnumerable<Diagnostic> diagnostics)
        => [.. diagnostics.Select(static diagnostic => (Enum.Parse<KatLangErrorCode>(diagnostic.Code.ToString()), diagnostic.Span, diagnostic.Message))];

    private static (KatLangErrorCode Code, SourceSpan? Span, string Message)[] Reports(IEnumerable<KatLangError> errors)
        => [.. errors.Select(static error => (error.Code, error.Span, error.Message))];

    [Theory]
    [InlineData("x", 0)]
    [InlineData("x", 1)]
    [InlineData("~x", 0)]
    [InlineData("~x", 1)]
    [InlineData("x~", 0)]
    [InlineData("x~", 1)]
    [InlineData("x + 1", 0)]
    [InlineData("x + 1", 1)]
    [InlineData("item", 0, true)]
    [InlineData("item", 1, true)]
    public async Task FixedOwnInput_RequiresTheMissingFallbackBeforeSelection(string row, int call, bool reversed = false)
    {
        var declarations = reversed ? $"G() = A.foo\n    A = {row}" : $"A = {row}\n    G() = A.foo";
        var (program, eager) = Forms($"H(0) = 42\nH(n) = {{\n    Tmp = $LOAD\n    {declarations}\n    n\n}}\nH({call})");
        Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
        Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
        var expected = Parser.Parse(eager).Diagnostics;
        MissingFoo(expected, reversed ? 4 : 5);

        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(program, Serving(fetched));
        var family = Assert.IsType<Algorithm.Conditional>(Assert.Single(parsed.Root.Properties).Value);
        var region = Assert.IsType<DeferredModuleRegion>(family.Branches[1].Body.DeferredRegion);
        Assert.Equal(0, region.Loader.SourceBudget.ModuleCount);
        Assert.Equal(program.Length, region.Loader.SourceBudget.AggregateSource);
        Assert.Equal(expected, parsed.Diagnostics);
        foreach (var force in new[] { false, true })
        {
            var run = await KatLangEngine.RunAsync(program, Serving(fetched, forceAsyncTwin: force));
            Assert.Equal(Reports(expected), Reports(Assert.IsType<RunResult.ParseFailure>(run).Errors));
        }
        Assert.Empty(fetched);
    }

    private static Diagnostic MissingFoo(IReadOnlyList<Diagnostic> diagnostics, int line)
    {
        var error = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error, new SourceSpan(line, 13, line, 16)),
            (error.Code, error.Severity, error.Span));
        Assert.Contains("'foo'", error.Message, StringComparison.Ordinal);
        return error;
    }

    [Theory]
    [InlineData("$OPEN\n    A = x", "public unrelated = 1", 5)]
    [InlineData("$OPEN\n    A = x", "public foo(v) = v", null)]
    [InlineData("$OPEN\n    A = x", "public x = { public foo = 7 }", null)]
    [InlineData("A = $LOAD", "public unrelated = 1", 4)]
    [InlineData("A = $LOAD", "public foo = 7", null)]
    public async Task ModuleMayDecideTheFallbackOrReceiver(string declarations, string module, int? missingAtLine)
    {
        foreach (var call in new[] { 0, 1 })
        {
            var (program, eager) = Forms($"H(0) = 42\nH(n) = {{\n    {declarations}\n    G() = A.foo\n    n\n}}\nH({call})", module);
            Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
            Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
            var expected = Parser.Parse(eager).Diagnostics;
            var missing = missingAtLine is { } line ? MissingFoo(expected, line) : null;
            if (missing is null) Assert.Empty(expected);

            var fetched = new List<string>();
            Assert.Empty((await Parser.ParseAsync(program, Serving(fetched, module))).Diagnostics);
            Assert.Empty(fetched);
            foreach (var force in new[] { false, true })
            {
                var run = await KatLangEngine.RunAsync(program, Serving(fetched, module, force));
                if (missing is not null && call == 1)
                {
                    var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                    Assert.Equal((KatLangErrorCode.UndeclaredIdentifier, missing.Span), (refusal.Code, refusal.Span));
                    Assert.EndsWith(missing.Message, refusal.Message, StringComparison.Ordinal);
                }
                else
                    Assert.Equal(call == 0 ? "42" : "1", Assert.IsType<RunResult.Success>(run).ToDisplayString());
                Assert.Equal(Enumerable.Repeat(ModuleUrl, call), fetched);
                fetched.Clear();
            }
        }
    }

    [Theory]
    [InlineData("foo(v) = v\n    A = x\n    G() = A.foo\n    n", "1")]
    [InlineData("Box = { public foo = 7 }\n    A = Box\n    G() = A.foo\n    G()", "7")]
    [InlineData("Box = { public foo = 7 }\n    G(p) = p.foo\n    G(Box)", "7")]
    [InlineData("Box = { public foo = 7 }\n    G(p) = { A = p\n        A.foo }\n    G(Box)", "7")]
    public async Task VisibleFallbackOrRuntimeMember_IsAdmitted(string body, string value)
    {
        var (program, eager) = Forms($"H(0) = 42\nH(n) = {{\n    Tmp = $LOAD\n    {body}\n}}\nH(1)");
        Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
        Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
        Assert.Empty(Parser.Parse(eager).Diagnostics);
        Assert.Equal(value, Assert.IsType<RunResult.Success>(KatLangEngine.Run(eager)).ToDisplayString());
        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(program, Serving(fetched))).Diagnostics);
        Assert.Empty(fetched);
        foreach (var force in new[] { false, true })
        {
            var run = await KatLangEngine.RunAsync(program, Serving(fetched, forceAsyncTwin: force));
            Assert.Equal(value, Assert.IsType<RunResult.Success>(run).ToDisplayString());
            Assert.Equal([ModuleUrl], fetched);
            fetched.Clear();
        }
    }

    [Fact]
    public async Task OnlyTheMissThatNeedsLifting_WaitsForSelection()
    {
        const string source = "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Mk(t) = t + 1\n    F(z) = z\n    B = Mk(F + 0).Algorithm\n    A = x\n    G() = $ROW\n    n\n}\n";
        // Only lifting F's z makes B a calculation. The detector already knows that A owns x.
        var (program, eager) = Forms(source.Replace("$ROW", "First + B.bar + A.foo + Last", StringComparison.Ordinal) + "H(0)");
        Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
        Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
        var all = Parser.Parse(eager).Diagnostics;
        Assert.Equal([new SourceSpan(8, 11, 8, 16), new SourceSpan(8, 21, 8, 24),
            new SourceSpan(8, 29, 8, 32), new SourceSpan(8, 35, 8, 39)], all.Select(d => d.Span));
        Assert.All(all, d => Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error), (d.Code, d.Severity)));
        var fetched = new List<string>();
        var fixedErrors = (await Parser.ParseAsync(program, Serving(fetched))).Diagnostics;
        Assert.Equal(new[] { all[0], all[2], all[3] }, fixedErrors);
        foreach (var force in new[] { false, true })
        {
            var run = await KatLangEngine.RunAsync(program, Serving(fetched, forceAsyncTwin: force));
            Assert.Equal(Reports(fixedErrors), Reports(Assert.IsType<RunResult.ParseFailure>(run).Errors));
        }
        Assert.Empty(fetched);

        var (only, twin) = Forms(source.Replace("$ROW", "B.bar", StringComparison.Ordinal));
        Assert.Empty(Parser.ParseSyntax(only + "H(0)").Diagnostics);
        Assert.Empty(Parser.ParseSyntax(only + "H(1)").Diagnostics);
        Assert.Empty(Parser.ParseSyntax(twin + "H(1)").Diagnostics);
        var error = Assert.Single(Parser.Parse(twin + "H(1)").Diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error, new SourceSpan(8, 13, 8, 16)),
            (error.Code, error.Severity, error.Span));
        Assert.Contains("'bar'", error.Message, StringComparison.Ordinal);
        Assert.Empty((await Parser.ParseAsync(only + "H(1)", Serving(fetched))).Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(only + "H(0)", Serving(fetched))).ToDisplayString());
        Assert.Empty(fetched);
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(only + "H(1)", Serving(fetched)));
        var selected = Assert.Single(failure.Errors);
        Assert.Equal((KatLangErrorCode.UndeclaredIdentifier, error.Span), (selected.Code, selected.Span));
        Assert.EndsWith(error.Message, selected.Message, StringComparison.Ordinal);
        Assert.Equal([ModuleUrl], fetched);
    }

    [Theory]
    [MemberData(nameof(WitnessNames))]
    public async Task Witness_IsRefusedBeforeSelection_WithWhatTheEagerTwinReports(string name)
    {
        var witness = Witnesses[name];
        var (deferred, eager) = Forms(witness.Program);
        var held = witness.Program.Contains("$HELD", StringComparison.Ordinal) ? 1 : 0;
        var fetched = new List<string>();

        var twin = Parser.Parse(eager);
        var first = Assert.Single(twin.Diagnostics);
        Assert.Equal((witness.Code, witness.Span, DiagnosticSeverity.Error), (first.Code, first.Span, first.Severity));

        var parsed = await Parser.ParseAsync(deferred, Serving(fetched));
        Assert.Equal(twin.Diagnostics, parsed.Diagnostics);
        Assert.NotNull(SemanticModelBuilder.Build(parsed));
        var expected = Reports(twin.Diagnostics);
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, Serving(fetched))).Errors));
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync(deferred, Serving(fetched, forceAsyncTwin: true))).Errors));
        Assert.Equal(expected, Reports(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(eager)).Errors));

        Assert.Throws<InvalidOperationException>(() => KatLangEngine.Run(deferred, Serving(fetched)));
        Assert.Throws<InvalidOperationException>(() => Parser.Parse(deferred, Serving(fetched)));
        // Nothing is fetched for the clause; a module the program loads itself is fetched once per parse, as always.
        Assert.Equal(Enumerable.Repeat(HeldUrl, 3 * held), fetched);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public async Task OnlyAnOpenInsideTheLoadingBranch_CanStillSupplyAMissingName(bool openAtRoot)
    {
        const string b = "https://katlang.org/lib/b.kat";
        const string c = "https://katlang.org/lib/c.kat";
        const string open = "open '" + b + "'\n";
        var source = (openAtRoot ? open : "") + "H(0) = 42\nH(n) = {\n" + (openAtRoot ? "" : "    " + open)
            + "    Tmp = load('" + c + "')\n    Tmp + Missing\n}\nH(0)";
        var fetched = new List<string>();
        var options = new RunOptions
        {
            AllowedHosts = ["katlang.org"],
            DownloadCode = (url, _) =>
            {
                fetched.Add(url);
                return ValueTask.FromResult(url switch
                {
                    b => "public B = 1",
                    c => "public C = 2",
                    _ => throw new InvalidOperationException(url),
                });
            },
        };

        var result = await KatLangEngine.RunAsync(source, options);
        if (openAtRoot)
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(result).Errors);
            Assert.Equal(KatLangErrorCode.UndeclaredIdentifier, error.Code);
            Assert.Equal(new SourceSpan(5, 11, 5, 18), error.Span);
            Assert.Equal([b], fetched);
        }
        else
        {
            Assert.Equal(new Result.Atom(42), Assert.IsType<RunResult.Success>(result).Value);
            Assert.Empty(fetched);
        }
    }

    [Theory]
    [MemberData(nameof(ControlNames))]
    public async Task Control_AModuleCanChange_WaitsForSelection(string name)
    {
        var control = Controls[name];
        var (unselected, _) = Forms(control.Program.Replace("$CALL", "H(0)", StringComparison.Ordinal));
        var (selected, _) = Forms(control.Program.Replace("$CALL", "H(1)", StringComparison.Ordinal));
        var fetched = new List<string>();

        var parsed = await Parser.ParseAsync(unselected, Serving(fetched));
        Assert.Empty(parsed.Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(unselected, Serving(fetched))).ToDisplayString());
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(unselected, Serving(fetched, forceAsyncTwin: true))).ToDisplayString());
        var (twin, budget) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(parsed.Root),
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal("42", SixRouteAgreement.Neutral(twin.Value.Value));
        Assert.Empty(fetched);

        var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(selected, Serving(fetched, control.RefusingModule))).Errors);
        Assert.Equal((Enum.Parse<KatLangErrorCode>(control.Code.ToString()), control.Span), (refusal.Code, refusal.Span));
        Assert.StartsWith("while evaluating call to H: ", refusal.Message, StringComparison.Ordinal);
        Assert.Equal([ModuleUrl], fetched);

        fetched.Clear();
        var selectedTree = await Parser.ParseAsync(selected, Serving(fetched, control.RefusingModule));
        Assert.Empty(selectedTree.Diagnostics);
        var (atSelection, _) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(selectedTree.Root),
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(atSelection.IsError);
        var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(atSelection.Error.UnwrapContext());
        Assert.Equal((control.Code, control.Span), (failure.Primary.Code, failure.Primary.Span));
        Assert.Equal([ModuleUrl], fetched);

        fetched.Clear();
        var decided = await KatLangEngine.RunAsync(selected, Serving(fetched, control.DecidingModule));
        Assert.Equal(control.Decided, decided is RunResult.Success success
            ? success.ToDisplayString()
            : Assert.Single(Assert.IsType<RunResult.EvalFailure>(decided).Errors).Code.ToString());
        Assert.Equal([ModuleUrl], fetched);
    }

    /// <summary>
    /// THE FORMS THAT WAITED UNTIL 2026-12-14. Under the owner decision of 2026-12-12 only the listed forms of eight kinds
    /// were judged before selection, so these waited for the selection although no module can change them (the decision
    /// of 2026-12-14, option (c), removes that entry from MOD-10 § What waits): an open head no level declares or a step a
    /// written declaration lacks, beside the module as an open target; a callee or clause family of the clause forwarded or
    /// lifted; a prelude callee forwarded or opened; an undeclared name beside a module open in another block. Each is now
    /// refused before selection, nothing fetched, with what its eager twin reports.
    /// </summary>
    [Theory]
    [InlineData("", "open Q, $MODULE\nn", DiagnosticCode.UnresolvedOpenTarget)]
    [InlineData("", "open M.P, $MODULE\nn", DiagnosticCode.UnresolvedOpenTarget)]
    [InlineData("L = { public X = 1 }\n", "open L.Nope, $MODULE\nn", DiagnosticCode.UnresolvedOpenTarget)]
    [InlineData("", "$OPEN\nA(x) = x\nA", DiagnosticCode.UnforwardableParameter)]
    [InlineData("", "$OPEN\nF(0) = 1\nF(1) = 2\nW(x) = F\nn", DiagnosticCode.UnforwardableCallable)]
    [InlineData("", "$OPEN\nF(0) = 1\nF(1) = 2\nW = F + 1\nn", DiagnosticCode.UnliftableClauseFamily)]
    [InlineData("", "$OPEN\ncount", DiagnosticCode.UnforwardableParameter)]
    [InlineData("", "open count, $MODULE\nn", DiagnosticCode.IllegalInOpen)]
    [InlineData("", "B = { $OPEN\n5 }\nn + Missing", DiagnosticCode.UndeclaredIdentifier)]
    public async Task AFormThatWaitedUntil20261214_IsRefusedBeforeSelection(string prefix, string body, DiagnosticCode expected)
    {
        var (program, eager) = Forms(prefix + "H(0) = 42\nH(n) = {\n" + body + "\n}\nH(0)");
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(program, Serving(fetched));
        Assert.Equal(expected, Assert.Single(parsed.Diagnostics).Code);
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(program, Serving(fetched))).Errors));
        Assert.Empty(fetched);
    }

    /// <summary>
    /// A VERDICT WAITS ONLY FOR A REASON MOD-10 NAMES. These read no text a module could change, but the test is made on
    /// names and lists, so they wait for the selection and are refused there after one fetch: an opened name behind a
    /// transparent reference (<c>R = G</c>, with <c>G</c> opened at the root); a reference whose target is a member path
    /// (<c>A = L.P</c>), which the owner walk does not follow; an <c>open</c> head no level declares in a body whose
    /// inferred list a module the clause opens can reach (a module may make the head an inferred parameter of a body that
    /// reads it, as the control <c>B = { open X ⏎ X }</c> shows); and a reference the clause writes (<c>T = S</c>), whose
    /// being a reference at all is OD-D's verdict on a chase a module may change (the control of a reference of the clause
    /// shows one).
    /// </summary>
    [Theory]
    [InlineData("open L\nL = { public G(x) = x }\nR = G\n", "$OPEN\nR", KatLangErrorCode.UnforwardableParameter)]
    [InlineData("L = { public P = { public V = 1 } }\nA = L.P\n", "$OPEN\nB = {\nopen A.Nope\n1\n}\nn", KatLangErrorCode.UnresolvedOpenTarget)]
    [InlineData("", "$OPEN\nB = {\nopen Q\n1\n}\nB", KatLangErrorCode.UnresolvedOpenTarget)]
    [InlineData("", "$OPEN\nS(1) = 1\nS(-1) = -1\nT = S\nG(y) = T\nG(n)", KatLangErrorCode.UnforwardableCallable)]
    public async Task AReasonMod10Names_KeepsTheVerdictWaiting(string prefix, string body, KatLangErrorCode expected)
    {
        var (program, _) = Forms(prefix + "H(0) = 42\nH(n) = {\n" + body + "\n}\n");
        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(program + "H(0)", Serving(fetched))).Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program + "H(0)", Serving(fetched))).ToDisplayString());
        Assert.Empty(fetched);
        var selected = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(program + "H(1)", Serving(fetched)));
        Assert.Equal(expected, Assert.Single(selected.Errors).Code);
        Assert.Equal([ModuleUrl], fetched);
    }

    /// <summary>
    /// A BODY OF THE CLAUSE THAT MAY BECOME A REFERENCE waits: provisionally <c>Tmp = M</c> reads a parameter its list
    /// infers, so <c>open Tmp.P</c> finds no member <c>P</c>; a module that supplies <c>M</c> makes <c>Tmp</c> a reference to
    /// an opened name, which an <c>open</c> target cannot follow (MOD-03), so the same code comes with another message.
    /// </summary>
    [Fact]
    public async Task ABodyThatMayBecomeAReference_WaitsForTheModuleThatDecidesIt()
    {
        const string program = "H(0) = 42\nH(n) = {\n    $OPEN\n    Tmp = M\n    B = {\n        open Tmp.P\n        1\n    }\n    B\n}\n";
        var (unselected, _) = Forms(program + "H(0)");
        var (selected, _) = Forms(program + "H(1)");
        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(unselected, Serving(fetched))).Diagnostics);
        Assert.Equal("42", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(unselected, Serving(fetched))).ToDisplayString());
        Assert.Empty(fetched);

        foreach (var (module, reason) in new[]
                 {
                     (NeutralModule, "'Tmp.P' cannot be opened because 'Tmp' has no property named 'P'."),
                     ("public M = { public P = { public V = 5 } }", "'Tmp.P' cannot be opened because 'Tmp' refers to an algorithm that no enclosing declaration"),
                 })
        {
            fetched.Clear();
            var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(selected, Serving(fetched, module))).Errors);
            Assert.Equal((KatLangErrorCode.UnresolvedOpenTarget, new SourceSpan(6, 14, 6, 19)), (refusal.Code, refusal.Span));
            Assert.Contains(reason, refusal.Message, StringComparison.Ordinal);
            Assert.Equal([ModuleUrl], fetched);
        }
    }

    /// <summary>
    /// THE WRITTEN FORM OF A DIRECTIVE is fixed: a <c>load</c> in a runtime position, with other than one argument, or with an
    /// argument that is no string literal is refused whatever the module holds (MOD-11), so a clause that writes one is
    /// refused before any clause is selected, with nothing fetched (owner decision of 2026-12-14, option (c)), at the place
    /// and with the diagnostic the same directive gets where it loads eagerly (a literal-free single clause, MOD-10's
    /// exceptions). A host's acceptance of the URL (<c>InvalidLoadUrl</c>), a cycle, a budget and the fetch itself are
    /// acquisition and admission, which happen only when the unit is required (MOD-10, Required source information).
    /// </summary>
    [Theory]
    [InlineData("load(123)", "load URL must be a literal (non-dynamic).")]
    [InlineData("load(U)", "load URL must be a literal (non-dynamic).")]
    [InlineData("load()", "load requires exactly 1 argument (a URL string literal).")]
    [InlineData("load($URL, 2)", "load requires exactly 1 argument (a URL string literal).")]
    [InlineData("1 + load($URL)", "load not allowed in runtime expression.")]
    public async Task ADirectiveFormNoModuleCanChange_IsRefusedBeforeSelection(string form, string message)
    {
        form = form.Replace("$URL", "'" + ModuleUrl + "'", StringComparison.Ordinal);
        var deferred = "H(0) = 42\nH(n) = {\n    X = " + form + "\n    n\n}\nH(0)";
        var eager = "G = 42\nH(n) = {\n    X = " + form + "\n    n\n}\nG";
        var fetched = new List<string>();

        var parsed = await Parser.ParseAsync(deferred, Serving(fetched));
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.InvalidLoadDirective, message, 3), (diagnostic.Code, diagnostic.Message, diagnostic.Span!.Value.Start.Line));
        Assert.Equal((await Parser.ParseAsync(eager, Serving(fetched))).Diagnostics, parsed.Diagnostics);
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(deferred, Serving(fetched))).Errors));
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync(deferred, Serving(fetched, forceAsyncTwin: true))).Errors));
        Assert.Empty(fetched);
    }

    [Fact]
    public async Task UnreadHolder_CannotChangeForwardingThroughAPreludeMember()
    {
        var (program, eager) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Math.Round\n}\nH(0)");
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(program, Serving(fetched, "public Math = { public Round = 1 }"));
        Assert.Equal([DiagnosticCode.UnforwardableParameter, DiagnosticCode.UnforwardableParameter],
            parsed.Diagnostics.Select(static d => d.Code));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(
            await KatLangEngine.RunAsync(program, Serving(fetched))).Errors));
        Assert.Empty(fetched);
    }

    [Fact]
    public void SharedExpression_BothUsesReachTheModuleWithoutExpandingEveryPath()
    {
        var load = new Expr.Call(new Expr.Resolve("load"), new OutputBundle([new Expr.StringLiteral(ModuleUrl)]));
        var holder = new Algorithm.User(null, [], [], [], [load]);
        Expr diamond = new Expr.Resolve("M");
        for (var depth = 0; depth < 40; depth++)
            diamond = new Expr.Binary(BinaryOp.Add, diamond, diamond);
        var first = new Algorithm.User(null, [], [], [], [diamond]);
        var second = new Algorithm.User(null, [], [diamond], [], []);
        var body = new Algorithm.User(null, [], [],
            [new Property("M", holder), new Property("A", first), new Property("B", second)], []);
        var facts = Assert.IsType<FixedVerdicts.Clause>(FixedVerdicts.Inspect(body, default));
        Assert.False(facts.UnusedHoldersOnly);
        Assert.True(facts.TryGetBody(first, out var output));
        Assert.Equal(new FixedVerdicts.Clause.Body(true, false), output);
        Assert.True(facts.TryGetBody(second, out var opened));
        Assert.Equal(new FixedVerdicts.Clause.Body(true, true), opened);
    }

    [Fact]
    public void SharedHostBody_DoesNotSupplyUniqueWrittenEvidence()
    {
        var shared = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var body = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("B", shared)], []);
        Assert.Null(FixedVerdicts.Inspect(body, default));
        Assert.NotNull(FixedVerdicts.Inspect(body with { Properties = [new Property("A", shared)] }, default));
    }

    [Fact]
    public async Task Materialization_DoesNotRejudgeAnInnerClausesWaitingVerdicts()
    {
        var (program, _) = Forms("H(0) = 42\nH(n) = { $OPEN\nR = {\nF(0) = 0\nF(k) = { $OPEN\nQ = 5\nQ + k }\nQ + F(1) }\nR(1,2) }\nH(1)");
        var fetched = new List<string>();
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(program, Serving(fetched)));
        Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(failure.Errors).Code);
        Assert.Equal([ModuleUrl], fetched);

        // A module the outer clause opens may supply Missing. Even when it does not, the inner
        // clause must still be selected before its own module and its remaining errors are due.
        (program, _) = Forms("H(0) = 42\nH(n) = { $OPEN\nF(0) = 7\nF(k) = { D = $HELD\nMissing + k }\nF(0) }\nH(1)");
        fetched.Clear();
        Assert.Equal("7", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program, Serving(fetched))).ToDisplayString());
        Assert.Equal([ModuleUrl], fetched);
    }

    /// <summary>
    /// SEVERAL FIXED ERRORS OF ONE CLAUSE are reported in the order the passes give the same clause without its load: each
    /// pass reports its fixed verdicts as it walks the clause's provisional text. The four below come from three passes,
    /// so they follow the pass order, not the source order. Under an <c>open</c>, the undeclared name waits (the module may
    /// supply it) and the others keep their order: the eager twin under a module that supplies the name reports exactly
    /// those.
    /// </summary>
    [Fact]
    public async Task SeveralFixedErrors_FollowThePassOrderOfTheClauseWithoutItsLoad()
    {
        const string program = "F(x) = x * 2\nL = {\n    P = { public V = 1 }\n    0\n}\nH(0) = 42\nH(n) = {\n    $CLAUSE\n    n = 5\n    B = {\n        open L.P\n        1\n    }\n    F + Missing + load + B\n}\nH(0)";
        var fetched = new List<string>();
        (DiagnosticCode, SourceSpan?)[] fixedErrors =
        [
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(14, 9, 14, 16)),
            (DiagnosticCode.UnboundLoadReference, new SourceSpan(14, 19, 14, 23)),
            (DiagnosticCode.ParameterPropertyCollision, new SourceSpan(9, 5, 9, 6)),
            (DiagnosticCode.UnresolvedOpenTarget, new SourceSpan(11, 14, 11, 17)),
        ];

        var (loading, eager) = Forms(program.Replace("$CLAUSE", "Tmp = $LOAD", StringComparison.Ordinal));
        var parsed = await Parser.ParseAsync(loading, Serving(fetched));
        Assert.Equal(fixedErrors, parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(loading, Serving(fetched))).Errors));

        var (opening, _) = Forms(program.Replace("$CLAUSE", "$OPEN", StringComparison.Ordinal));
        var (_, supplied) = Forms(program.Replace("$CLAUSE", "$OPEN", StringComparison.Ordinal), "public Missing = 1");
        var waiting = await Parser.ParseAsync(opening, Serving(fetched));
        Assert.Equal(fixedErrors[1..], waiting.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(supplied).Diagnostics, waiting.Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// Fixed errors of several clauses of one program follow the same pass order: the name pass reports both clauses' names
    /// before the signature pass reports the second clause's collision.
    /// </summary>
    [Fact]
    public async Task FixedErrorsOfSeveralClauses_FollowThePassOrder()
    {
        var (deferred, eager) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    n + Missing\n}\nK(0) = 7\nK(m) = {\n    Tmp = $LOAD\n    m = 1\n    m + Other\n}\nH(0) + K(0)");
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(deferred, Serving(fetched));
        (DiagnosticCode, SourceSpan?)[] expected =
        [
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 9, 4, 16)),
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(10, 9, 10, 14)),
            (DiagnosticCode.ParameterPropertyCollision, new SourceSpan(9, 5, 9, 6)),
        ];
        Assert.Equal(expected, parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span)));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// A MODULE CANNOT CHANGE A FIXED VERDICT. Each witness is written with modules that supply its own names in every form
    /// a module can give them (a value, a function, a value with an inferred parameter, a literal clause, a block, a block
    /// with the member a path selects), and the eager twin under each still reports the witness's diagnostic, at its
    /// position. The search is the corpus replay's module search (MOD-10's measurement) on the witnesses.
    /// </summary>
    [Theory]
    [MemberData(nameof(WitnessNames))]
    public void Witness_NoModuleChangesTheVerdict(string name)
    {
        var witness = Witnesses[name];
        var (_, neutral) = Forms(witness.Program);
        var verdict = Assert.Single(Parser.Parse(neutral).Diagnostics);
        var names = System.Text.RegularExpressions.Regex.Matches(witness.Program, "[A-Za-z_][A-Za-z0-9_]*")
            .Select(static match => match.Value)
            .Where(static identifier => identifier is not ("open" or "load" or "public"))
            .Distinct(StringComparer.Ordinal)
            .ToList();
        var modules = names.SelectMany(static identifier => new[]
        {
            $"public {identifier} = 1", $"public {identifier}(q) = q", $"public {identifier} = q + 1", $"public {identifier}(0) = 1",
            $"public {identifier} = {{ public V = 1 }}",
        }).Concat(System.Text.RegularExpressions.Regex.Matches(witness.Program, @"([A-Za-z_]\w*)\.([A-Za-z_]\w*)")
            .SelectMany(static match => new[]
            {
                $"public {match.Groups[1].Value} = {{ public {match.Groups[2].Value} = 1 }}",
                $"public {match.Groups[1].Value} = {{ public {match.Groups[2].Value}(q) = q }}",
            }));

        foreach (var module in modules)
        {
            var (_, eager) = Forms(witness.Program, module);
            Assert.Contains(verdict, Parser.Parse(eager).Diagnostics);
        }
    }

    /// <summary>
    /// A CHECK THAT WAITS ON A MISS. The closed-body check of a body with a dot edge whose miss only implicit-argument
    /// resolution decides (M4★) waits for that decision, which resolution makes once it has processed every body: for a
    /// loading clause's provisional text, at the selection. A miss decided certain adds the edge's fallback name and nothing
    /// else, so every other name is reported before selection, at the place and with the wording the eager twin gives it;
    /// the fallback name waits with the edge, also where it occurs on its own (`R`), although no module could supply it.
    /// </summary>
    [Fact]
    public async Task ACheckThatWaitsOnAMiss_ReportsItsOtherNamesBeforeSelection()
    {
        var fetched = new List<string>();
        var (single, singleTwin) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Box.R\n}\nH(0)");
        var parsed = await Parser.ParseAsync(single, Serving(fetched));
        Assert.Equal(Parser.Parse(singleTwin).Diagnostics, parsed.Diagnostics);
        var box = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 5, 4, 8)), (box.Code, box.Span));

        var (both, bothTwin) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    Box.R + R\n}\nH(0)");
        var twin = Parser.Parse(bothTwin).Diagnostics;
        Assert.Equal([new SourceSpan(4, 5, 4, 8), new SourceSpan(4, 13, 4, 14)], twin.Select(static diagnostic => diagnostic.Span));
        Assert.Equal(twin.Take(1), (await Parser.ParseAsync(both, Serving(fetched))).Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// A LOADING CLAUSE IN A MODULE THE PROGRAM LOADS is judged before its selection too, at the program's import site
    /// (module text has no positions of its own), as its eager twin is. A name the rows do not show at a position carries no
    /// edge, so it is fixed only when every edge it is the certain fallback of has a receiver the written text fixes:
    /// <c>S.X</c> on the clause's own load value waits for the module, and <c>Missing</c> is refused before selection.
    /// </summary>
    [Fact]
    public async Task ALoadingClauseInALoadedModule_IsJudgedAtTheImportSite()
    {
        const string outer = "https://katlang.org/fixed-verdicts/outer.kat";
        const string program = "O = load('" + outer + "')\nO.F(1)";
        static RunOptions Modules(List<string> fetched, string row, bool eager = false) => new()
        {
            DownloadCode = (url, _) =>
            {
                lock (fetched) fetched.Add(url);
                var load = eager ? "{ " + NeutralModule.Replace("A", "X", StringComparison.Ordinal) + " }" : "load('" + ModuleUrl + "')";
                return ValueTask.FromResult(url == outer
                    ? "public F(0) = 0\npublic F(k) = {\n    S = " + load + "\n    " + row + "\n}"
                    : NeutralModule.Replace("A", "X", StringComparison.Ordinal));
            },
        };

        var fetched = new List<string>();
        Assert.Empty((await Parser.ParseAsync(program, Modules(fetched, "S.X + k * 0"))).Diagnostics);
        Assert.Equal([outer], fetched);
        fetched.Clear();
        Assert.Equal("1", Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(program, Modules(fetched, "S.X + k * 0"))).ToDisplayString());
        Assert.Equal([outer, ModuleUrl], fetched);

        fetched.Clear();
        var refused = await Parser.ParseAsync(program, Modules(fetched, "Missing + k"));
        var diagnostic = Assert.Single(refused.Diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, new SourceSpan(1, 1, 1, 2)), (diagnostic.Code, diagnostic.Span));
        Assert.Equal([outer], fetched);
        Assert.Equal((await Parser.ParseAsync(program, Modules([], "Missing + k", eager: true))).Diagnostics, refused.Diagnostics);
    }
}
