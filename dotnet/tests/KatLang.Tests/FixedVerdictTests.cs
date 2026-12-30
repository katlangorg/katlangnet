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
/// gives (code, message, severity, position), with one exception for an undeclared name (below). Every other verdict waits
/// for selection, only for a reason MOD-10 names. C# only: Lean has no deferred module form.
/// <para>Each kind's witness, beside <c>H(0) = 42</c>, is refused before anything runs and with nothing fetched by
/// <see cref="Parser.ParseAsync(string, RunOptions?)"/>, by <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/>,
/// and by the asynchronous run a host operation forces onto the async twin; the forced twin evaluates a parsed tree and
/// starts only from a parse without errors, so it never starts either. The synchronous entries cannot load a module and
/// refuse a downloader before processing anything, so their witness is the EAGER TWIN, the same text with the module's
/// content written in place, which reports the same diagnostics. Each kind's control, in a form a module can change,
/// still runs to 42 unselected with nothing fetched, and is refused at selection after one fetch, differently under a
/// module that decides it.</para>
/// <para>AN ENCLOSING LIST (2026-12-28). A name a closed body misses, bare or as a dot fallback, may still become a parameter
/// that a list inferred around the body gains, when a module changes the route of one of that list's dot edges
/// (<see cref="AModuleThatMovesAnEnclosingInference_DecidesTheNameAClosedBodyReads"/>). Such a name waits; one that no
/// module can bind there, directly or through such a list, is still refused before selection. The same list decides a name two
/// nearer providers supply, since the owner walk finds a parameter before any <c>open</c>
/// (<see cref="AModuleThatMovesAnEnclosingInference_DecidesTheNameTwoProvidersSupply"/>): that ambiguity waits, and one no farther
/// list can gain is refused before selection.</para>
/// <para>THE FIRST CERTAIN USE (2026-12-28, option A). A closed body reports an undeclared name once. A module can decide which use
/// comes first although it can bind none of them. The report then stands at the first use that is certain now, and a use that waits
/// takes no place (<see cref="ANameIsReported_AtItsFirstCertainUse"/>). The loaded text may give the name an earlier use, so position,
/// wording and order can differ from the eager twin's. The name and the refusal cannot.</para>
/// <para>WHY A MARKER IS REFUSED (2026-12-29). The reason a Grace marker on an opened name is refused is that some <c>open</c> supplies
/// the name. Which one, and how many, is a question of its own: the ambiguity's. So the marker is refused before selection when one
/// supply lasts whatever the module holds, even if the module may supply the name first or beside it
/// (<see cref="AModuleThatCanOnlyChangeTheProvider_CannotChangeWhyAMarkerIsRefused"/>,
/// <see cref="TheAmbiguityOfAMarkedName_FollowsItsOwnRule"/>). It waits when the module may take the last supply away, or give the name
/// to a list farther out, whose parameter precedes every <c>open</c>
/// (<see cref="AModuleThatMovesAnEnclosingInference_DecidesWhyAMarkerIsRefused"/>).</para>
/// </summary>
public sealed class FixedVerdictTests
{
    private const string ModuleUrl = "https://katlang.org/fixed-verdicts/a.kat";
    private const string HeldUrl = "https://katlang.org/fixed-verdicts/held.kat";
    private const string InferenceUrl = "https://mods.test/inference.kat";
    private const string NeutralModule = "public A = 1";
    private const string HeldModule = "public G(x) = {\n    public F(z) = z + x\n    0\n}";
    private const string AnEnclosingParameter = "it already resolves to a parameter of an enclosing algorithm";
    private const string AnOpenedProperty = "it already resolves to an opened property";

    private sealed record Witness(string Program, DiagnosticCode Code, SourceSpan Span);

    // With X supplied, the reference chase returns to Ref (OD-D), so open Ref no longer supplies Q.
    // The rows of Outer and the other opens determine whether Outer can then infer Q.
    private static string ChangeableOpen(string use, string call, string extraOpen = "", string targets = "Ref") => $$"""
        H(0) = 42
        H(n) = {
            open $MODULE, Back{{extraOpen}}
            Back = { public N = G.R }
            G = {
                public R = C
                C = {
                    public X = Ref
                    N
                }
                0
            }
            F = {
                open G.R
                X
            }
            P = {
                public Q = 42
                F
            }
            Ref = P
            Known = { public Q = 3 }
            Stable = Known
            U = { public Q = 2 }
            V = { public Q = 3 }
            Outer = {
                open {{targets}}
                K() = {
                    open U, V
                    Q
                }
                K() + {{use}}
            }
            n
        }
        {{call}}
        """;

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
        // A computed value declares no member, and no module changes where the other receivers lead: a member of the program's own
        // `open`, a reference to a body that is none itself or back to itself, and a module the program loads (2026-12-28, option A).
        ["a missing fallback on a calculation"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    (Tmp + 1).foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 15, 4, 18)),
        ["a missing fallback on the result of a call"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A(a) = a\n    A(Tmp).foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(5, 12, 5, 15)),
        ["a missing fallback on an element of a list"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    [Tmp, 2][0].foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 17, 4, 20)),
        ["a missing fallback on an intrinsic result"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = 5\n    A.string.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(5, 14, 5, 17)),
        ["a missing fallback on an opened receiver no module can displace"] = new("open { public k = 5 }\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    k.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(5, 7, 5, 10)),
        ["a missing fallback through a reference of the clause to a body that is none"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = 5\n    B = A\n    B.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 7, 6, 10)),
        ["a missing fallback on a reference that leads back to itself"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = B\n    B = A\n    A.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 7, 6, 10)),
        ["a missing fallback on such a reference through a body with members, beside a read holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = B\n    B = {\n        public X = 1\n        A\n    }\n    Tmp + A.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(9, 13, 9, 16)),
        ["a missing fallback on a reference to its own member, beside a read holder"] = new("R(v) = 0\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = A.R\n    Tmp + A.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 13, 6, 16)),
        // Nothing reads the holder, so no module enters a chain, whatever its shape.
        ["a missing fallback past a path into a reference cycle, beside an unread holder"] = new("X(v) = 0\nH(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = B\n    B = {\n        public X = D\n        A\n    }\n    D = {\n        public Q = 7\n        A.X\n    }\n    F = { public R = D }\n    E = F.R\n    E.Q\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(16, 7, 16, 8)),
        // `A` has no member `Q`, so `B` infers `Q` for itself and is no reference, wherever the cycle under its receiver leads.
        ["a missing fallback on a body with an own input, past a reference cycle and beside a read holder"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    A = D\n    D = {\n        public Q = 1\n        A\n    }\n    B = A.Q\n    Tmp + B.foo\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(10, 13, 10, 16)),
        ["a missing fallback on a module the program loads"] = new("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    E.foo\n}\nH(0)\nE = $HELD",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, 7, 4, 10)),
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
        // A list inferred around the body cannot gain the name either: it reaches no module, or it reads one but none of its
        // edges that could fall back to the name can change its route. In the second form each edge selects the member of a
        // written body: named, opened, reached by a path, inline, or through a reference, whose chase ends at that body or
        // leaves the clause (`Far`).
        ["an undeclared name under an enclosing list no module can reach"] = new("H(0) = 42\nH(n) = {\n    B = {\n        $OPEN\n        5\n    }\n    Outer = {\n        Z = 3\n        D = { public foo = 1\n            Z }\n        R = D\n        G() = foo\n        G() + R.foo + x\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(12, 15, 12, 18)),
        ["an undeclared name under an enclosing list that reads the module, whose edges all keep their routes"] = new("open P\nP = { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    Outer = {\n        B = {\n            $OPEN\n            public W = { public foo = 1 }\n            public U = 5\n            0\n        }\n        Known = { public foo = 1 }\n        R = Known\n        S = B.W\n        D = { public foo = 1\n            public W = { public foo = 1 }\n            Known }\n        T = D.W\n        V = Far\n        G() = foo\n        G() + Known.foo + k.foo + D.foo + T.foo + V.foo + P.k.foo + B.W.foo + R.foo + S.foo + { public foo = 1 }.foo + B.U\n    }\n    n\n}\nH(0)\nFar = { public foo = 1\n    P }",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(20, 15, 20, 18)),
        ["a missing fallback under such an enclosing list"] = new("H(0) = 42\nH(n) = {\n    A = x\n    Outer = {\n        B = {\n            $OPEN\n            public U = 5\n            0\n        }\n        Known = { public foo = 1 }\n        G() = A.foo\n        G() + Known.foo + B.U\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(11, 17, 11, 20)),
        ["an undeclared name beside a member of a module the program loads"] = new("H(0) = 42\nH(n) = {\n    Outer = {\n        B = {\n            $OPEN\n            public U = 5\n            0\n        }\n        Q() = G\n        Q() + E.G(1) + B.U\n    }\n    n\n}\nH(0)\nE = $HELD",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(9, 15, 9, 16)),
        // The reference reaches a body whose own row is no reference, so no module can decide whether it forms (OD-D).
        ["an undeclared name beside a reference no module can undo"] = new("H(0) = 42\nH(n) = {\n    W = {\n        open $MODULE, Back\n        Back = { public N = G.R }\n        G = {\n            public R = C\n            C = {\n                public X = Ref\n                N\n            }\n            0\n        }\n        F = {\n            open G.R\n            X\n        }\n        P = {\n            public Q = 42\n            F + 0\n        }\n        public Ref = P\n        0\n    }\n    K = {\n        C2() = Q\n        C2() + W.Ref.Q\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(26, 16, 26, 17)),
        // A lone member path over a runtime value infers no name (PAR-03), and each head stays a parameter: `p` is written,
        // and a row reads `x` directly whatever `T.x` selects.
        ["an undeclared name beside a lone member path over a written parameter"] = new("H(0) = 42\nH(n) = {\n    Outer(p) = {\n        Inner = {\n            T = $LOAD\n            U = T.V\n            G() = foo\n            p.foo\n        }\n        Inner\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(7, 19, 7, 22)),
        ["an undeclared name beside a lone member path over an inferred parameter a row reads directly"] = new("H(0) = 42\nH(n) = {\n    Outer = {\n        T = $LOAD\n        Inner = {\n            G() = foo\n            x.foo\n        }\n        Inner + T.x + x\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 19, 6, 22)),
        // The module can change the list without affecting this name. Follow the carrier's reference row to the
        // constant, and the farther list's edge to a certain hit (j stays opened) or miss (x stays a parameter).
        ["a reference to a carrier whose lone row names a constant"] = new("H(0) = 42\nH(n) = {\n    Outer = {\n        T = $LOAD\n        Z = 3\n        D = { public foo = 1\n            Z }\n        R = D\n        G() = foo\n        R.foo + T.x\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(9, 15, 9, 18)),
        ["an opened receiver a farther list cannot gain"] = new("Lib = { public j = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    Far = {\n        T = $LOAD\n        Near = {\n            open Lib\n            G() = foo\n            G() + j.foo\n        }\n        Near + { public j = 1 }.j + T.x\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(8, 19, 8, 22)),
        ["a parameter a farther list cannot lose because its edge always misses"] = new("H(0) = 42\nH(n) = {\n    Far = {\n        T = $LOAD\n        Near = {\n            G() = foo\n            x.foo\n        }\n        Near + { 1 }.x + T.y\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(6, 19, 6, 22)),
        ["one certain miss keeps a parameter even if the other edge can hit"] = new("H(0) = 42\nH(n) = {\n    Far = {\n        T = $LOAD\n        K(a) = a\n        Near = {\n            G() = foo\n            x.foo\n        }\n        Near + T.x + K.x\n    }\n    n\n}\nH(0)",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(7, 19, 7, 22)),
        // An enclosing list outranks two providers only through a name it can gain (2026-12-28). None of these can.
        ["6: two written providers, beside a list that may gain another name"] = new("open P\nP = {\n    public k = {\n        public other = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    A = x\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            foo\n        }\n        G() + Y.X.other\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(22, 13, 22, 16)),
        ["6: a fallback two written providers supply, beside a list that may gain another name"] = new("open P\nP = {\n    public k = {\n        public other = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    A = x\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            A.foo\n        }\n        G() + Y.X.other\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(22, 15, 22, 18)),
        ["6: two written providers inside a written list"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer(q) = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            foo\n        }\n        G() + Y.X.foo + q\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(21, 13, 21, 16)),
        ["6: two written providers, beside a nested body's edge"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            foo\n        }\n        Z = Y.X.foo\n        G() + Z\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(21, 13, 21, 16)),
        ["6: two written providers at the level whose own edge the module moves"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        open U, V\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = foo\n        G() + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(20, 15, 20, 18)),
        ["6: two written providers opened around the clause"] = new("open P, U, V\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nU = { public foo = 2 }\nV = { public foo = 3 }\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = foo\n        G() + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(19, 15, 19, 18)),
        // A module's open on the outer level supplies names there. It cannot move an edge whose receiver the level declares.
        ["6: two written providers under a module's open beside edges that keep their routes"] = new("H(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        $OPEN\n        Known = { public foo = 1 }\n        G() = {\n            open U, V\n            foo\n        }\n        G() + Known.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(10, 13, 10, 16)),
        // The outer level's own open keeps binding the name, so its list never gains it (PAR-03), also through a reference.
        ["6: two written providers inside a list whose own open supplies the name"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nQ = { public foo = 9 }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        open Q\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            foo\n        }\n        G() + foo + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(23, 13, 23, 16)),
        ["6: two written providers inside a list whose own open supplies the name through a reference"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nQ = { public Sub = { public foo = 9 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Ref = Q.Sub\n    Outer = {\n        open Ref\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            foo\n        }\n        G() + foo + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(24, 13, 24, 16)),
        ["6: two written providers, beside an opened receiver a farther list cannot gain"] = new("R = { public other = { public foo = 4 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Far = {\n        $OPEN\n        Known = { public other = 1 }\n        Near = {\n            open R\n            G() = {\n                open U, V\n                foo\n            }\n            G() + other.foo\n        }\n        Near + Known.other\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(13, 17, 13, 20)),
        // The module may undo the reference `Ref` (OD-D), but `P.Q` finds its member either way, so no use can bring `Q` in.
        ["6: two written providers inside a list whose own open may go but whose only use is a certain member"] = new(ChangeableOpen("P.Q", "H(0)"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        ["6: a fixed member through a reference even if the outer open goes"] = new(ChangeableOpen("Stable.Q", "H(0)"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        ["6: a farther open still supplies the name if the outer open goes"] = new(ChangeableOpen("Q", "H(0)", ", Known"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        ["6: a farther reference supplies the name even if the outer open and member both go"] = new(ChangeableOpen("Ref.Q", "H(0)", ", Stable"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        // Both targets reach P. Its direct spelling keeps Q bound in either order if Ref stops reaching P.
        ["6: a fixed path to the same provider follows the changeable one"] = new(ChangeableOpen("Q", "H(0)", targets: "Ref, P"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        ["6: a fixed path to the same provider precedes the changeable one"] = new(ChangeableOpen("Q", "H(0)", targets: "P, Ref"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14)),
        // An inline open block is a region at the prelude: the owner walk of its rows never reaches `Outer`.
        ["6: two written providers in an inline open block"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open {\n                open { public foo = 2 }, { public foo = 3 }\n                public Z = foo\n                0\n            }\n            Z\n        }\n        G() + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(20, 28, 20, 31)),
        // The reason a marker is refused (2026-12-29) is fixed: the provider stays, and no list farther out can gain the name.
        ["(c): a Grace marker on an opened name, in a body with its own input under a module's open farther out"] = new("H(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer = {\n        $OPEN\n        G = {\n            open U\n            ~foo + z\n        }\n        G(1)\n    }\n    n\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(8, 13, 8, 17)),
        ["(c): a Grace marker on an opened name, beside a list that may gain another name"] = new("open P\nP = { public k = { public other = 1 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n        }\n        G() = {\n            open U\n            foo~\n        }\n        G() + Y.X.other\n    }\n    n\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(13, 13, 13, 17)),
        ["(c): a Grace marker on an opened name inside a written list"] = new("open P\nP = { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer(y) = {\n        Y = {\n            $OPEN\n            public X = k\n        }\n        G() = {\n            open U\n            ~foo\n        }\n        G() + y\n    }\n    n\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(13, 13, 13, 17)),
        ["(c): a Grace marker on an opened name inside a list whose own open supplies it too"] = new("open P\nP = { public k = { public foo = 1 } }\nQ = { public foo = 9 }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer = {\n        open Q\n        Y = {\n            $OPEN\n            public X = k\n        }\n        G() = {\n            open U\n            ~foo\n        }\n        G() + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(15, 13, 15, 17)),
        ["(c): a Grace marker on a written enclosing parameter a nearer open supplies too"] = new("open P\nP = { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer(foo) = {\n        Y = {\n            $OPEN\n            public X = k\n        }\n        G() = {\n            open U\n            ~foo\n        }\n        G() + Y.X.foo\n    }\n    n\n}\nH(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(13, 13, 13, 17)),
        // Unmarked, `A` forwards the parameter of `Z` and leaves `G` a branch-only member (LocalOnlyProperty). The marked row is
        // a calculation, so the marker is the one error.
        ["(c): a Grace marker that keeps a row from being a reference to an opened name"] = new("F(p) = {\n    public G(0) = 1\n    public G(n) = {\n        $OPEN\n        L = { public Z(p) = p * 2 }\n        In = {\n            open L\n            A = ~Z\n            A + 1\n        }\n        In\n    }\n    0\n}\nF.G(0)",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(8, 17, 8, 19)),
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
        // Under a module that supplies `X`, `Ref` is no reference (OD-D) and supplies nothing, so `K` infers `Q` and the marker is valid.
        ["(c): a Grace marker on an opened name whose provider the module may take away"] = new("H(0) = 42\nH(n) = {\n    open $MODULE, Back\n    Back = { public N = G.R }\n    G = {\n        public R = C\n        C = {\n            public X = Ref\n            N\n        }\n        0\n    }\n    F = {\n        open G.R\n        X\n    }\n    P = {\n        public Q = 42\n        F\n    }\n    Ref = P\n    K = {\n        open Ref\n        ~Q + 0\n    }\n    K(7)\n}\n$CALL",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(24, 9, 24, 11), "public X = 1", "7"),
        // The same, but no row of `K` itself reads `Q`. The marker waits for the supply, not for the list of `K`.
        ["(c): a Grace marker below the level whose provider the module may take away"] = new("H(0) = 42\nH(n) = {\n    open $MODULE, Back\n    Back = { public N = G.R }\n    G = {\n        public R = C\n        C = {\n            public X = Ref\n            N\n        }\n        0\n    }\n    F = {\n        open G.R\n        X\n    }\n    P = {\n        public Q = 42\n        F\n    }\n    Ref = P\n    K = {\n        open Ref\n        T = { ~Q + 0 }\n        T(7)\n    }\n    K\n}\n$CALL",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(24, 15, 24, 17), "public X = 1", "7"),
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
        // A list inferred around the body may gain the name (2026-12-28): `Y.X` is `P.k`, which has the member, unless the
        // module supplies a nearer `k`; then `Y.X.foo` falls back to `foo`, which `Outer` infers and the closed body captures.
        ["2: a name an enclosing list may gain, with other names and in another order"] = new("open Lib\nLib = {\n    public j = {\n        public bar = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Wrap = {\n        Q() = bar * 2\n        Z = {\n            $OPEN\n            public V = j\n            0\n        }\n        Z.V.bar + Q()\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(12, 15, 12, 18), "public j = 5", "1"),
        ["2: a name an enclosing list may gain, through closed bodies between"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        M(a) = {\n            G() = {\n                I() = foo\n                I()\n            }\n            G() + a\n        }\n        M(1) + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(19, 23, 19, 26), "public k = 5", "1"),
        ["2: a name a farther list may gain, past a nearer one"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Far = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Near = {\n            G() = foo\n            G() + z\n        }\n        Near + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(18, 19, 18, 22), "public k = 5", "1"),
        ["2: a name an enclosing list may gain, in a clause body"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        F(0) = foo\n        F(m) = m\n        F(0) + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(17, 16, 17, 19), "public k = 5", "1"),
        ["2: a name an enclosing list may gain, through a reference to what the module may supply"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        R = Y.X\n        G() = foo\n        G() + R.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(18, 15, 18, 18), "public k = 5", "1"),
        ["2: a name an enclosing list may gain, through an opened provider that leads to the module"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Lib = {\n            Y = {\n                $OPEN\n                public X = k\n                0\n            }\n            public j = Y.X\n            0\n        }\n        Near = {\n            open Lib\n            G() = foo\n            G() + j.foo\n        }\n        Near\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(23, 19, 23, 22), "public k = 5", "1"),
        // `j` is `Lib`'s and has the member, until `Y.X.j` misses and the farther `Far` infers `j`, which the owner walk finds
        // before any `open`: `j.foo` then has a runtime receiver, so `Near` infers `foo`.
        ["2: a name an enclosing list may gain, after a farther one gains the head of the edge"] = new("open P\nP = {\n    public k = {\n        public j = 2\n        0\n    }\n    0\n}\nLib = { public j = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    Far = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Near = {\n            open Lib\n            G() = foo\n            G() + j.foo\n        }\n        Near + Y.X.j\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(20, 19, 20, 22), "public k = 5", "1"),
        // The lone path `x.foo` infers `foo` only when `x` is `Inner`'s own input, so once a module's `k` has a member `x`.
        ["2: a name an enclosing list may gain, once a farther one loses the head of a lone member path"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Inner = {\n            G() = foo\n            x.foo\n        }\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Inner + Y.X.x\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(13, 19, 13, 22), "public k = { public x = 3 }", "1"),
        // The other way round: before selection `T` has no member, so `Outer` infers `foo`; a module with the member takes the
        // name away.
        ["2: a name an enclosing list may lose to a member of the clause's load value"] = new("H(0) = 42\nH(n) = {\n    Outer = {\n        T = $LOAD\n        G() = foo\n        G() + T.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(5, 15, 5, 18), NeutralModule, "1", "public foo = 7"),
        ["2: a name an enclosing list may gain, through a marked fallback"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = foo\n        G() + Y.X.~foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(17, 15, 17, 18), "public k = 5", "1"),
        // The module itself may supply `Q`, but it cannot be asked: without it `Ref` is the one supply, and a module that supplies `X`
        // takes it away.
        ["(c): a Grace marker on an opened name whose one lasting supply could be the module's"] = new("H(0) = 42\nH(n) = {\n    open $MODULE, Back\n    Back = { public N = G.R }\n    G = {\n        public R = C\n        C = {\n            public X = Ref\n            N\n        }\n        0\n    }\n    F = {\n        open G.R\n        X\n    }\n    P = {\n        public Q = 42\n        F\n    }\n    Ref = P\n    K = {\n        open Ref, $MODULE\n        ~Q + 0\n    }\n    K(7)\n}\n$CALL",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(24, 9, 24, 11), "public X = 1", "7"),
        // An inline `open` block starts at the prelude, so the `foo` of `U` is not in reach there and `~foo` is the block's own input.
        ["(c): a Grace marker in an inline open block, on a name only the enclosing text supplies"] = new("H(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    W = {\n        open U\n        In = {\n            open { open $MODULE\n                public A = ~foo + 1 }\n            A(4)\n        }\n        In\n    }\n    W\n}\n$CALL",
            DiagnosticCode.InvalidGraceMarker, new SourceSpan(8, 28, 8, 32), NeutralModule, "5", "public foo = 5"),
        // OD-D's chase goes on through the row `F` of `P`: under a module that supplies `X` it does not return, and `Ref` is
        // no reference, so `W.Ref.Q` falls back to `Q`.
        ["2: a name an enclosing list may gain, once the module undoes a reference"] = new("H(0) = 42\nH(n) = {\n    W = {\n        open $MODULE, Back\n        Back = { public N = G.R }\n        G = {\n            public R = C\n            C = {\n                public X = Ref\n                N\n            }\n            0\n        }\n        F = {\n            open G.R\n            X\n        }\n        P = {\n            public Q = 42\n            F\n        }\n        public Ref = P\n        0\n    }\n    K = {\n        C2() = Q\n        C2() + W.Ref.Q\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(26, 16, 26, 17), "public X = 1", "1"),
        // The marker is refused either way, for another reason and with another diagnostic beside it.
        ["(c): a Grace marker on a name an enclosing list may gain"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = ~foo\n        G() + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.UndeclaredIdentifier, new SourceSpan(17, 16, 17, 19), "public k = 5", nameof(KatLangErrorCode.InvalidGraceMarker)),
        // `Ref` keeps `Q` out of the list of `Outer` only while it is a reference. A module that supplies `X` undoes it (OD-D):
        // `open Ref` then provides nothing, and `Outer` infers `Q` from a row that reads it, directly or as a certain fallback.
        ["6: two written providers of a name an enclosing list may gain, once the module undoes the reference its open follows"] = new(ChangeableOpen("Q", "$CALL"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14), "public X = 1", "1"),
        ["6: two written providers of a name an enclosing list may gain, by a certain fallback once its open goes"] = new(ChangeableOpen("1.Q", "$CALL"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14), "public X = 1", "1"),
        ["6: the outer open and member both go with no farther provider"] = new(ChangeableOpen("Ref.Q", "$CALL"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14), "public X = 1", "1"),
        ["6: repeating a changeable target still lets the outer list gain the name"] = new(ChangeableOpen("Q", "$CALL", targets: "Ref, Ref"),
            DiagnosticCode.AmbiguousOpen, new SourceSpan(30, 13, 30, 14), "public X = 1", "1"),
        // Two providers near the use decide the name only while no list farther out has it as a parameter (2026-12-28).
        ["6: two written providers of a name an enclosing list may gain, through a closed body between"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Mid(q) = {\n            G() = {\n                open U, V\n                foo\n            }\n            G() + q\n        }\n        Mid(1) + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(22, 17, 22, 20), "public k = 5", "1"),
        ["6: two written providers of a name an enclosing list may gain, in a clause body"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        F(0) = {\n            open U, V\n            foo\n        }\n        F(m) = m\n        F(0) + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(21, 13, 21, 16), "public k = 5", "1"),
        // The open of `Near` keeps `foo` out of its list. The owner walk goes on to `Far`, which that open does not serve.
        ["6: two written providers of a name a farther list may gain, past a nearer open that supplies it"] = new("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nQ = { public foo = 9 }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Far = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Near = {\n            open Q\n            G() = {\n                open U, V\n                foo\n            }\n            G() + foo\n        }\n        Near + Y.X.foo\n    }\n    n\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(24, 17, 24, 20), "public k = 5", "1"),
        ["6: two written providers of a name an enclosing list may gain, after a farther one gains the head of the edge"] = new("open P\nP = {\n    public k = {\n        public other = 1\n        0\n    }\n    0\n}\nR = { public other = { public foo = 4 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n    Far = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        Near = {\n            open R\n            G() = {\n                open U, V\n                foo\n            }\n            G() + other.foo\n        }\n        Near + Y.X.other\n    }\n    n\n}\n$CALL",
            DiagnosticCode.AmbiguousOpen, new SourceSpan(24, 17, 24, 20), "public k = 5", "1"),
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
        HostOperations = AsyncTwin(forceAsyncTwin),
    };

    // An asynchronous host operation the program never calls: it forces the run onto the async twin.
    private static HostOperations? AsyncTwin(bool force) => force
        ? HostOperations.Create(HostOperation.CreateAsync("unused", (_, _) => throw new InvalidOperationException("never called")))
        : null;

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
    [InlineData(null, 0)]
    [InlineData(null, 1)]
    public async Task FixedOwnInput_RequiresTheMissingFallbackBeforeSelection(string? row, int call, bool reversed = false)
    {
        // Without a receiver the closed body reads the bare name (2026-12-28): the same absence, reported alike.
        var declarations = row is null ? "G() = foo" : reversed ? $"G() = A.foo\n    A = {row}" : $"A = {row}\n    G() = A.foo";
        var (program, eager) = Forms($"H(0) = 42\nH(n) = {{\n    Tmp = $LOAD\n    {declarations}\n    n\n}}\nH({call})");
        Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
        Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
        var expected = Parser.Parse(eager).Diagnostics;
        MissingFoo(expected, reversed || row is null ? 4 : 5, row is null ? 11 : 13);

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

    private static Diagnostic Ambiguous(IReadOnlyList<Diagnostic> diagnostics, string name, string providers, int line, int column)
    {
        var error = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.AmbiguousOpen, DiagnosticSeverity.Error, new SourceSpan(line, column, line, column + name.Length)),
            (error.Code, error.Severity, error.Span));
        Assert.StartsWith($"'{name}' is ambiguous: 2 different opened algorithms provide it at the same open level ({providers}), ", error.Message, StringComparison.Ordinal);
        return error;
    }

    // The one error of a refused marker on `foo`. The reason and the guidance are written out here, not taken from the twin.
    private static Diagnostic RefusedMarker(IReadOnlyList<Diagnostic> diagnostics, string reason, int line, int column)
    {
        var error = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.InvalidGraceMarker, DiagnosticSeverity.Error, new SourceSpan(line, column, line, column + 4)),
            (error.Code, error.Severity, error.Span));
        Assert.Equal($"Grace cannot reorder 'foo' because {reason}. Grace `~` only reorders the parameters an algorithm infers from its own free names; remove the marker.",
            error.Message);
        return error;
    }

    private static Diagnostic MissingFoo(IReadOnlyList<Diagnostic> diagnostics, int line, int column = 13)
    {
        var error = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error, new SourceSpan(line, column, line, column + 3)),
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

    /// <summary>
    /// THE MODULE OF A SIBLING BLOCK DECIDES THE NAME. The closed <c>G</c> can infer nothing, and the module opened in <c>Y</c>
    /// supplies nothing to it. But <c>Y.X</c> is <c>P.k</c>, which has the member <c>foo</c>, only until the module supplies a
    /// nearer <c>k</c>: then <c>Y.X.foo</c> misses and falls back to <c>foo</c>, <c>Outer</c> infers it, and <c>G</c> captures
    /// it. So the name waits, bare and as the fallback of a receiver with its own input, whichever clause runs, and nothing is
    /// fetched for it. Selection then gives exactly what the eager twin gives: the same completed bodies, or the same errors.
    /// Neither module exports <c>foo</c>.
    /// </summary>
    [Theory]
    [InlineData(null, "public k = 5", true)]
    [InlineData(null, "public unrelated = 1", false)]
    [InlineData("x", "public k = 5", true)]
    [InlineData("x", "public unrelated = 1", false)]
    [InlineData("~x", "public k = 5", true)]
    [InlineData("~x", "public unrelated = 1", false)]
    [InlineData("x~", "public k = 5", true)]
    [InlineData("x~", "public unrelated = 1", false)]
    public Task AModuleThatMovesAnEnclosingInference_DecidesTheNameAClosedBodyReads(string? receiver, string module, bool binds)
        => SelectionDecides("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n"
            + (receiver is null ? "" : $"    A = {receiver}\n")
            + "    Outer = {\n        Y = {\n            open $MODULE\n            public X = k\n            0\n        }\n        G() = "
            + (receiver is null ? "foo" : "A.foo") + "\n        G() + Y.X.foo\n    }\n    n\n}\n",
            module, binds ? null : twin => MissingFoo(twin, receiver is null ? 17 : 18, receiver is null ? 15 : 17), receiver is not null);

    /// <summary>
    /// THE SAME MODULE DECIDES A NAME TWO NEARER PROVIDERS SUPPLY (2026-12-28). <c>U</c> and <c>V</c> both supply <c>foo</c>
    /// to <c>G</c>, and no module can change them. But the owner walk finds a parameter on any level before it reads an
    /// <c>open</c>, so once <c>Outer</c> infers <c>foo</c>, <c>G</c> captures it and the providers are never read. The
    /// ambiguity therefore waits, bare and as the fallback of a receiver with its own input in either Grace spelling. With
    /// the module that moves the inference the completed <c>G</c> holds the captured parameter, not merely the same value.
    /// With the other one selection gives the eager twin's <see cref="DiagnosticCode.AmbiguousOpen"/>.
    /// </summary>
    [Theory]
    [InlineData("x", "foo", "public k = 5", true)]
    [InlineData("x", "foo", "public unrelated = 1", false)]
    [InlineData("x", "A.foo", "public k = 5", true)]
    [InlineData("x", "A.foo", "public unrelated = 1", false)]
    [InlineData("~x", "A.foo", "public k = 5", true)]
    [InlineData("~x", "A.foo", "public unrelated = 1", false)]
    [InlineData("x~", "A.foo", "public k = 5", true)]
    [InlineData("x~", "A.foo", "public unrelated = 1", false)]
    public Task AModuleThatMovesAnEnclosingInference_DecidesTheNameTwoProvidersSupply(string receiver, string row, string module, bool binds)
        => SelectionDecides("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n"
            + $"    A = {receiver}\n    U = {{ public foo = 2 }}\n    V = {{ public foo = 3 }}\n"
            + "    Outer = {\n        Y = {\n            open $MODULE\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            "
            + row + "\n        }\n        G() + Y.X.foo\n    }\n    n\n}\n",
            module, binds ? null : twin => Ambiguous(twin, "foo", "U, V", 22, row == "foo" ? 13 : 15), row != "foo");

    /// <summary>
    /// THE SAME MODULE DECIDES WHY A MARKER IS REFUSED (owner decision of 2026-12-29). <c>U</c> supplies <c>foo</c> to the closed
    /// <c>G</c>, so no module can make the marker valid. But once <c>Outer</c> infers <c>foo</c>, the owner walk finds that parameter
    /// before any <c>open</c>, and the parameter is why the marker is refused. So the diagnostic waits, in both spellings and as the
    /// fallback of a clause binder's edge, and selection gives the reason its module makes true. It waits alike when <c>G</c> opens the
    /// module too: <c>U</c> then supplies the name whatever the module holds, and that is still no reason once <c>Outer</c> has it.
    /// </summary>
    [Theory]
    [InlineData("~foo", 1, "public k = 5", AnEnclosingParameter)]
    [InlineData("~foo", 1, "public Other = 5", AnOpenedProperty)]
    [InlineData("foo~", 1, "public k = 5", AnEnclosingParameter)]
    [InlineData("foo~", 1, "public Other = 5", AnOpenedProperty)]
    [InlineData("n.~foo", 3, "public k = 5", AnEnclosingParameter)]
    [InlineData("n.~foo", 3, "public Other = 5", AnOpenedProperty)]
    [InlineData("~foo", 1, "public k = 5", AnEnclosingParameter, "U, $MODULE")]
    [InlineData("~foo", 1, "public Other = 5", AnOpenedProperty, "U, $MODULE")]
    [InlineData("foo~", 1, "public k = 5", AnEnclosingParameter, "$MODULE, U")]
    [InlineData("foo~", 1, "public Other = 5", AnOpenedProperty, "$MODULE, U")]
    [InlineData("n.~foo", 3, "public k = 5", AnEnclosingParameter, "U, $MODULE")]
    [InlineData("n.~foo", 3, "public Other = 5", AnOpenedProperty, "U, $MODULE")]
    public Task AModuleThatMovesAnEnclosingInference_DecidesWhyAMarkerIsRefused(string row, int column, string module, string reason, string targets = "U")
        => SelectionDecides($$"""
            open P
            P = { public k = { public foo = 1 }
            0 }
            H(0) = 42
            H(n) = {
            U = { public foo = 2 }
            Outer = {
            Y = { open $MODULE
            public X = k
            0 }
            G() = { open {{targets}}
            {{row}}
            }
            G() + Y.X.foo
            }
            n
            }

            """, module, twin => RefusedMarker(twin, reason, 12, column), fallback: null, url: ModuleUrl);

    /// <summary>
    /// A FARTHER OPEN CANNOT CHANGE THE REASON. <c>open U</c> is the first level that supplies <c>foo</c>, so a module opened around
    /// it does not displace <c>U</c> even when it exports the name (RES-03), and no list around <c>G</c> can gain it. The marker is
    /// refused before selection, whichever clause is called, with nothing fetched or charged.
    /// </summary>
    [Theory]
    [InlineData("~foo", 1)]
    [InlineData("foo~", 1)]
    [InlineData("n.~foo", 3)]
    public async Task AFartherModuleOpen_CannotChangeWhyAMarkerIsRefused(string row, int column)
    {
        var source = $$"""
            H(0) = 42
            H(n) = {
            U = { public foo = 2 }
            Outer = {
            open $MODULE
            G() = { open U
            {{row}}
            }
            G()
            }
            n
            }

            """;
        foreach (var module in new[] { "public foo = 5", "public Other = 5" })
        {
            await RefusedBeforeSelection(source, module, (errors, eager) =>
            {
                Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
                RefusedMarker(errors, AnOpenedProperty, 7, column);
                Assert.Equal(Parser.Parse(eager).Diagnostics, errors);
            }, url: ModuleUrl);
        }
    }

    /// <summary>
    /// The programs of <see cref="AModuleThatCanOnlyChangeTheProvider_CannotChangeWhyAMarkerIsRefused"/>: <c>$MARK</c> is the marked
    /// <c>foo</c>, which stands at the given position.
    /// </summary>
    private static readonly Dictionary<string, (string Program, int Line, int Column)> LastingSupplies = new()
    {
        ["the module nearer than the provider"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nOuter = {\nopen U\nG() = { open $MODULE\n$MARK\n}\nG()\n}\nOuter\n}\n", 7, 1),
        ["the module after the provider"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nG() = { open U, $MODULE\n$MARK\n}\nG()\n}\n", 5, 1),
        ["the module before the provider"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nG() = { open $MODULE, U\n$MARK\n}\nG()\n}\n", 5, 1),
        ["a provider the program opens around the clause"] = ("open U\nU = { public foo = 2 }\nH(0) = 42\nH(n) = { open $MODULE\nG() = $MARK\nG()\n}\n", 5, 7),
        // `G` infers `z`, so a marker on `foo` could be valid there if nothing supplied it.
        ["an algorithm that infers its own list"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nG = { open U, $MODULE\n$MARK - ~z\n}\nG(1)\n}\n", 5, 1),
        ["a written list"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nG(y) = { open U, $MODULE\n$MARK + y\n}\nG(1)\n}\n", 5, 1),
        ["a clause of a family"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nOuter = { open U, $MODULE\nF(0) = $MARK\nF(m) = m\nF(0) }\nOuter\n}\n", 5, 8),
        ["the receiver of an edge"] = ("H(0) = 42\nH(n) = {\nU = { public foo = { public bar = 2 } }\nG() = { open U, $MODULE\n$MARK.bar\n}\nG()\n}\n", 5, 1),
        ["a callee"] = ("H(0) = 42\nH(n) = {\nU = { public foo(v) = v }\nG() = { open U, $MODULE\n$MARK(7)\n}\nG()\n}\n", 5, 1),
        ["an inline block as the provider"] = ("H(0) = 42\nH(n) = {\nG() = { open { public foo = 2 }, $MODULE\n$MARK\n}\nG()\n}\n", 4, 1),
        ["inside an inline open block"] = ("H(0) = 42\nH(n) = {\nW = { open { open L, $MODULE\nL = { public foo = 2 }\npublic A = $MARK }\nA + 1 }\nW\n}\n", 5, 12),
        ["a member path to the provider"] = ("H(0) = 42\nH(n) = {\nLib = { public Sub = { public foo = 2 } }\nG() = { open Lib.Sub, $MODULE\n$MARK\n}\nG()\n}\n", 5, 1),
        ["a reference to the provider"] = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nR = U\nG() = { open R, $MODULE\n$MARK\n}\nG()\n}\n", 6, 1),
        // A module that supplies `y` empties the list of `U`. A provider that needs a call supplies the name all the same.
        ["a provider whose own list the module decides"] = ("H(0) = 42\nH(n) = {\nopen $MODULE\nU = { public foo = 2\ny }\nG() = { open U, $MODULE\n$MARK\n}\nG()\n}\n", 7, 1),
        // A module that supplies `X` undoes the reference `Ref` (OD-D). `P` supplies `foo` by its own path all the same, and a
        // farther provider supplies it once the nearer one is gone.
        ["two paths to one provider, of which the module may undo one"] = (UndoableReference + "K = { open Ref, P\n$MARK + 0 }\nK\n}\n", 15, 1),
        ["the same two paths in the other order"] = (UndoableReference + "K = { open P, Ref\n$MARK + 0 }\nK\n}\n", 15, 1),
        ["a provider farther out than one the module may take away"] = (UndoableReference + "Known = { public foo = 3 }\nOuter = { open Known\nK = { open Ref\n$MARK + 0 }\nK }\nOuter\n}\n", 17, 1),
        ["a provider beside one the module may take away"] = (UndoableReference + "Known = { public foo = 3 }\nK = { open Ref, Known\n$MARK + 0 }\nK\n}\n", 16, 1),
        ["a clause nested in the clause"] = ("H(0) = 42\nH(n) = {\nT = $LOAD\nI(0) = 7\nI(m) = {\nG() = { open { public foo = 2 }, $MODULE\n$MARK\n}\nG()\n}\nI(n - 1)\n}\n", 7, 1),
    };

    // `Ref` is a reference to `P`, which has `foo`, unless the module supplies `X`. The rows of the clause go on at line 14.
    private const string UndoableReference = "H(0) = 42\nH(n) = {\nopen $MODULE, Back\nBack = { public N = G.R }\nG = { public R = C\nC = { public X = Ref\nN }\n0 }\nF = { open G.R\nX }\nP = { public foo = 42\nF }\nRef = P\n";

    public static TheoryData<string, string> LastingSupplyMarkers
    {
        get
        {
            var cases = new TheoryData<string, string>();
            foreach (var form in LastingSupplies.Keys)
                foreach (var marked in new[] { "~foo", "foo~" })
                    cases.Add(form, marked);
            return cases;
        }
    }

    /// <summary>
    /// A MODULE THAT CAN ONLY CHANGE THE PROVIDER LEAVES THE REASON ALONE (the second owner decision of 2026-12-29). In each program some
    /// <c>open</c> supplies <c>foo</c> whatever the module holds, and no list around the marker can gain the name. The module may
    /// supply it first, supply it beside the provider, or undo the reference one of several supplies follows. The marker is refused
    /// before selection all the same, whichever clause is called, with nothing fetched or charged. Under each module the eager twin
    /// gives that refusal first. What it adds follows from the provider that module leaves: an ambiguity, or the parameters it has.
    /// The pending program claims none of it.
    /// </summary>
    [Theory]
    [MemberData(nameof(LastingSupplyMarkers))]
    public async Task AModuleThatCanOnlyChangeTheProvider_CannotChangeWhyAMarkerIsRefused(string form, string marked)
    {
        var (program, line, column) = LastingSupplies[form];
        var source = program.Replace("$MARK", marked, StringComparison.Ordinal);
        foreach (var module in new[] { "public unrelated = 1", "public foo = 5", "public foo(v) = v", "public U = { public foo = 5 }", "public X = 1", "public y = 1" })
        {
            await RefusedBeforeSelection(source, module, (errors, eager) =>
            {
                Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
                var refusal = RefusedMarker(errors, AnOpenedProperty, line, column);
                var twin = Parser.Parse(eager).Diagnostics;
                Assert.Equal(refusal, twin[0]);
                Assert.All(twin.Skip(1), static d => Assert.Contains(d.Code,
                    new[] { DiagnosticCode.AmbiguousOpen, DiagnosticCode.UnforwardableParameter, DiagnosticCode.IllegalInOpen }));
            }, url: ModuleUrl);
        }
    }

    /// <summary>
    /// EACH MARKER IS JUDGED FROM ITS OWN PLACE. <c>A</c> opens a provider that lasts, so its marker is refused before selection.
    /// <c>B</c> reads what <c>L</c> supplies through <c>Ref</c>, which a module with <c>X</c> undoes, so its marker waits and is then
    /// valid. No row of <c>L</c> reads <c>foo</c>: that no module gives its list the name says nothing about its supply.
    /// </summary>
    [Theory]
    [InlineData("A = { open Known\n~foo + 0 }\nB = { ~foo + 0 }", 17, 18)]
    [InlineData("B = { ~foo + 0 }\nA = { open Known\n~foo + 0 }", 18, 16)]
    public async Task TwoMarkersOnOneName_AreJudgedApart(string bodies, int line, int waitingLine)
    {
        var source = UndoableReference + "Known = { public foo = 3 }\nL = { open Ref\n" + bodies + "\nA + B(7) }\nL\n}\n";
        foreach (var module in new[] { "public X = 1", "public unrelated = 1" })
            await RefusedBeforeSelection(source, module, (errors, eager) =>
            {
                var refusal = RefusedMarker(errors, AnOpenedProperty, line, 1);
                var twin = Parser.Parse(eager).Diagnostics;
                Assert.Contains(refusal, twin);
                var others = twin.Where(d => d != refusal).ToList();
                if (module == "public X = 1") Assert.Empty(others);
                else RefusedMarker(others, AnOpenedProperty, waitingLine, 7);
            }, url: ModuleUrl);
    }

    /// <summary>
    /// THE AMBIGUITY OF A MARKED NAME IS A QUESTION OF ITS OWN. It reads which providers the deciding level has. With no module among
    /// the opens up to that level both errors are given before selection, the marker's first and the providers in the order of their
    /// targets. A module beside them could add a provider, so there the ambiguity waits and the marker does not. Two paths to one
    /// provider are no ambiguity.
    /// </summary>
    [Theory]
    [InlineData("U, V", "U, V", true)]
    [InlineData("V, U", "V, U", true)]
    [InlineData("U, V, $MODULE", "U, V", false)]
    [InlineData("$MODULE, V, U", "V, U", false)]
    [InlineData("U, R", null, true)]
    [InlineData("R, U", null, true)]
    [InlineData("U, $MODULE, R", null, false)]
    [InlineData("R, $MODULE, U", null, false)]
    public async Task TheAmbiguityOfAMarkedName_FollowsItsOwnRule(string targets, string? providers, bool decided)
    {
        foreach (var (marked, name) in new[] { ("~foo", 2), ("foo~", 1) })
        foreach (var module in new[] { "public unrelated = 1", "public foo = 5" })
        {
            var source = "H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nV = { public foo = 3 }\nR = U\nY = { open $MODULE\npublic X = 1\n0 }\nG() = { open "
                + targets + "\n" + marked + "\n}\nG() + Y.X\n}\n";
            await RefusedBeforeSelection(source, module, (errors, eager) =>
            {
                var refusal = RefusedMarker(errors.Take(1).ToList(), AnOpenedProperty, 10, 1);
                if (decided && providers is not null) Ambiguous(errors.Skip(1).ToList(), "foo", providers, 10, name);
                else Assert.Single(errors);

                var twin = Parser.Parse(eager).Diagnostics;
                Assert.Equal(refusal, twin[0]);
                if (decided) Assert.Equal(twin, errors);
                else if (module == "public foo = 5")
                    Assert.Equal((DiagnosticCode.AmbiguousOpen, new SourceSpan(10, name, 10, name + 3)), (Assert.Single(twin.Skip(1)).Code, twin[1].Span));
                else if (providers is not null) Ambiguous(twin.Skip(1).ToList(), "foo", providers, 10, name);
                else Assert.Single(twin);
            });
        }
    }

    /// <summary>
    /// WHAT WAITS TAKES NO PLACE BESIDE A FIXED REASON. <c>bar</c> has two providers and <c>missing</c> none, and the module opened beside
    /// the providers could change either verdict. The markers and the reference to <c>load</c> are refused before selection, in the
    /// eager twin's order and at their own positions, and a diagnostic limit keeps the first of them.
    /// </summary>
    [Theory]
    [InlineData("bar + missing + ~foo + load", "InvalidGraceMarker foo 8:17", "UnboundLoadReference load 8:24")]
    [InlineData("load + missing + foo~ + bar", "UnboundLoadReference load 8:1", "InvalidGraceMarker foo 8:18")]
    [InlineData("bar~ + ~foo + missing", "InvalidGraceMarker bar 8:1", "InvalidGraceMarker foo 8:8")]
    [InlineData("n.~foo + bar + foo~ + ~foo", "InvalidGraceMarker foo 8:3", "InvalidGraceMarker foo 8:16", "InvalidGraceMarker foo 8:23")]
    public async Task AFixedReason_IsReportedWithoutTheErrorsThatWait(string row, params string[] fixedErrors)
    {
        static string Name(Diagnostic d) => $"{d.Code} {d.Message.Split('\'')[1]} {d.Span!.Value.Start.Line}:{d.Span.Value.Start.Column}";
        foreach (var module in new[] { "public unrelated = 1", "public foo = 5", "public bar = 5", "public missing = 5" })
        {
            await RefusedBeforeSelection("H(0) = 42\nH(n) = {\nU = { public foo = 2\npublic bar = 2 }\nV = { public bar = 3 }\nG() = {\nopen U, V, $MODULE\n" + row + "\n}\nG()\n}\n",
                module, (errors, eager) =>
                {
                    Assert.Equal(fixedErrors, errors.Select(Name));
                    var twin = Parser.Parse(eager).Diagnostics;
                    Assert.Equal(errors, twin.Where(d => fixedErrors.Contains(Name(d))));
                    Assert.NotEqual(errors.Count, twin.Count);
                });
        }
    }

    /// <summary>
    /// A RECEIVER THE MODULE DECIDES KEEPS THE MARKER WAITING, although <c>U</c> supplies <c>foo</c> whatever the module holds. With
    /// a <c>k</c> that has the member, the edge never reads the opened name, and that is the reason to report.
    /// </summary>
    [Theory]
    [InlineData("public k = { public foo = 1 }", "the member 'foo' always resolves structurally on its receiver, so this occurrence never joins the implicit parameters")]
    [InlineData("public Other = 5", AnOpenedProperty)]
    [InlineData("public k = { public foo = 1 }", "the member 'foo' always resolves structurally on its receiver, so this occurrence never joins the implicit parameters", "U, $MODULE")]
    [InlineData("public Other = 5", AnOpenedProperty, "U, $MODULE")]
    public Task AReceiverAModuleDecides_KeepsAMarkerOnAnOpenedNameWaiting(string module, string reason, string targets = "U")
        => SelectionDecides("open P\nP = { public k = 5 }\nH(0) = 42\nH(n) = {\n    U = { public foo(v) = v }\n    Y = {\n        open $MODULE\n        public X = k\n    }\n    G() = {\n        open " + targets + "\n        Y.X.~foo\n    }\n    G()\n}\n",
            module, twin => RefusedMarker(twin, reason, 12, 13), fallback: null);

    /// <summary>
    /// A FIXED RECEIVER LEAVES THE PROVIDER'S CHANGE WITHOUT EFFECT TOO. <c>n</c> is a binder, whatever the module holds, so its edge
    /// may read <c>foo</c>, which <c>U</c> supplies in any case.
    /// </summary>
    [Theory]
    [InlineData("U, $MODULE")]
    [InlineData("$MODULE, U")]
    public async Task AFixedReceiver_RefusesItsMarkedFallbackBeforeSelection(string targets)
    {
        var source = "H(0) = 42\nH(n) = {\nU = { public foo(v) = v }\nG() = { open " + targets + "\nn.~foo\n}\nG()\n}\n";
        foreach (var module in new[] { "public unrelated = 1", "public foo(v) = 5", "public n = { public foo = 1 }" })
            await RefusedBeforeSelection(source, module, (errors, eager) =>
            {
                RefusedMarker(errors, AnOpenedProperty, 5, 3);
                Assert.Equal(Parser.Parse(eager).Diagnostics, errors);
            });
    }

    /// <summary>
    /// A MARKER THAT WAITS HOLDS NOTHING BACK. <c>U</c> and <c>V</c> both supply <c>foo</c>, whose marker and ambiguity wait together
    /// for the module that may give <c>Outer</c> the name. Nothing can give it <c>bar</c> or <c>missing</c>, so those errors are given
    /// before selection, in the twin's place and order, and a waiting error uses none of a diagnostic limit. Without the edge that
    /// could bring in <c>foo</c> nothing waits.
    /// </summary>
    [Theory]
    [InlineData("~foo + missing", "UndeclaredIdentifier missing", "InvalidGraceMarker foo", "AmbiguousOpen foo")]
    [InlineData("~foo + bar~", "InvalidGraceMarker foo", "AmbiguousOpen foo", "InvalidGraceMarker bar")]
    [InlineData("bar~ + foo~ + ~bar", "InvalidGraceMarker bar", "InvalidGraceMarker foo", "AmbiguousOpen foo", "InvalidGraceMarker bar")]
    public async Task AMarkerThatWaits_DoesNotHoldBackAFixedError(string row, params string[] all)
    {
        static string Name(Diagnostic d) => $"{d.Code} {d.Message.Split('\'')[1]}";
        foreach (var (rows, waits) in new[] { ("G() + Y.X.foo", true), ("G() + Y.X", false) })
        foreach (var module in new[] { "public unrelated = 1", "public k = 5" })
        {
            var source = "open P\nP = { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    U = { public foo = 2\n        public bar = 2 }\n    V = { public foo = 3 }\n    Outer = {\n        Y = {\n            open $MODULE\n            public X = k\n        }\n        G() = {\n            open U, V\n            "
                + row + "\n        }\n        " + rows + "\n    }\n    n\n}\n";
            var twin = Parser.Parse(Pending(source, module).Eager + "H(0)").Diagnostics;
            // Under `k = 5` the list has the name, so the providers are never read and only the marker is refused.
            var bound = waits && module == "public k = 5";
            Assert.Equal(all.Where(name => !bound || name != "AmbiguousOpen foo"), twin.Select(Name));
            var expected = twin.Where(d => !waits || Name(d) is not ("InvalidGraceMarker foo" or "AmbiguousOpen foo")).ToList();
            Assert.NotEmpty(expected);
            await RefusedBeforeSelection(source, module, (errors, _) => Assert.Equal(expected, errors));
        }
    }

    /// <summary>
    /// A MARKER ON THE BODY'S OWN INPUT IS VALID and never reported, beside an opened name and under a module's open alike: <c>z</c>
    /// goes before <c>y</c>, so <c>G(1, 43)</c> is 43 - 1 + 2.
    /// </summary>
    [Theory]
    [InlineData("public foo = 5")]
    [InlineData("public Other = 5")]
    public Task AMarkerOnAnOwnInput_IsNeverRefused(string module)
        => SelectionDecides("H(0) = 42\nH(n) = {\n    U = { public foo = 2 }\n    Outer = {\n        open $MODULE\n        G = {\n            open U\n            y - ~z + foo\n        }\n        G(1, 43)\n    }\n    Outer\n}\n",
            module, refused: null, fallback: null, value: "44");

    /// <summary>
    /// Runs <c>H(0)</c> and <c>H(1)</c> over <paramref name="source"/>, whose clause loads the module (<see cref="Pending"/>).
    /// Neither call reports or fetches anything before selection. <c>H(0)</c> never selects the clause. <c>H(1)</c> fetches
    /// the module once and gives what the eager twin gives: the diagnostic <paramref name="refused"/> checks, or, when it is
    /// null, <paramref name="value"/>. With <paramref name="fallback"/>, that clause has an <c>Outer</c> that infers <c>foo</c> and
    /// a <c>G</c> that captures it, as the fallback of an edge or in a bare row.
    /// </summary>
    private static async Task SelectionDecides(string source, string module, Func<IReadOnlyList<Diagnostic>, Diagnostic>? refused,
        bool? fallback, string value = "1", string url = InferenceUrl)
    {
        foreach (var call in new[] { 0, 1 })
        {
            var (program, eager) = Pending(source, module, url);
            (program, eager) = (program + $"H({call})", eager + $"H({call})");
            Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
            Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
            var twin = Parser.Parse(eager);
            var refusal = refused?.Invoke(twin.Diagnostics);
            if (refusal is null) Assert.Empty(twin.Diagnostics);
            Dictionary<string, int> requests = call == 0 ? [] : new() { [url] = 1 };

            var served = new ModuleRouteAgreement.Modules((url, module));
            var parsed = await Parser.ParseAsync(program, PendingOptions(served, url));
            Assert.Empty(parsed.Diagnostics);
            Assert.Empty(served.Fetches);
            var region = Assert.IsType<DeferredModuleRegion>(LoadingClause(parsed).DeferredRegion);
            Assert.Equal((0, program.Length), (region.Loader.SourceBudget.ModuleCount, region.Loader.SourceBudget.AggregateSource));

            var (result, budget) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(parsed.Root),
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
            Assert.True(budget.IsAsynchronousRun);
            Assert.Equal(requests, served.Fetches);
            // One fetch. A completed clause is charged for every use of the module, a refused one for the fetched text alone.
            var uses = refusal is null ? System.Text.RegularExpressions.Regex.Count(source, @"\$(MODULE|LOAD)") : 1;
            Assert.Equal((call, program.Length + call * uses * module.Length),
                (region.Loader.SourceBudget.ModuleCount, region.Loader.SourceBudget.AggregateSource));
            Assert.Equal(call == 1 && refusal is null, region.TryGetMaterialized(out var completed));
            if (refusal is not null && call == 1)
                Assert.Equal(twin.Diagnostics, Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(result.Error.UnwrapContext()).Diagnostics);
            else
                Assert.Equal(call == 0 ? "42" : value, SixRouteAgreement.Neutral(result.Value.Value));
            foreach (var body in refusal is null && fallback is not null ? new[] { completed, LoadingClause(twin) } : [])
            {
                if (body is null) continue; // the clause was not selected
                var outer = Assert.IsType<Algorithm.User>(Assert.Single(body.Properties, static p => p.Name == "Outer").Value);
                Assert.Equal(["foo"], outer.Params);
                var closed = Assert.IsType<Algorithm.User>(Assert.Single(outer.Properties, static p => p.Name == "G").Value);
                Assert.Empty(closed.Params);
                var row = Assert.Single(closed.Output);
                Assert.Equal("foo", Assert.IsType<Expr.Param>(fallback == true ? Assert.IsType<Expr.DotCall>(row).EffectiveLexicalFallback : row).Name);
                var edge = Assert.IsType<Expr.DotCall>(Assert.IsType<Expr.Binary>(Assert.Single(outer.Output)).Right);
                Assert.Equal("foo", Assert.IsType<Expr.Param>(edge.EffectiveLexicalFallback).Name);
            }

            foreach (var force in new[] { false, true })
            {
                served = new ModuleRouteAgreement.Modules((url, module));
                var run = await KatLangEngine.RunAsync(program, PendingOptions(served, url, force));
                if (refusal is not null && call == 1)
                {
                    var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                    Assert.Equal((Enum.Parse<KatLangErrorCode>(refusal.Code.ToString()), refusal.Span, "while evaluating call to H: " + refusal.Message),
                        (error.Code, error.Span, error.Message));
                }
                else
                    Assert.Equal(call == 0 ? "42" : value, Assert.IsType<RunResult.Success>(run).ToDisplayString());
                Assert.Equal(requests, served.Fetches);
            }
        }
    }

    // A program and its eager twin: `$MODULE` is an open target and `$LOAD` a load value, and the twin has the module's text in place.
    private static (string Program, string Eager) Pending(string source, string module, string url = InferenceUrl) => (
        source.Replace("$MODULE", $"'{url}'", StringComparison.Ordinal).Replace("$LOAD", $"load('{url}')", StringComparison.Ordinal),
        source.Replace("$MODULE", "{ " + module + " }", StringComparison.Ordinal).Replace("$LOAD", "{ " + module + " }", StringComparison.Ordinal));

    private static RunOptions PendingOptions(ModuleRouteAgreement.Modules served, string url, bool force = false, int? limit = null) => new()
    {
        DownloadCode = served.Download,
        AllowedHosts = [new Uri(url).Host],
        HostOperations = AsyncTwin(force),
        SourceProcessingLimits = limit is int max ? new SourceProcessingLimits { MaxDiagnosticCount = max } : null,
    };

    // The clause H(n): its written body and, before selection, its region.
    private static Algorithm LoadingClause(ParseResult parsed)
        => Assert.IsType<Algorithm.Conditional>(Assert.Single(parsed.Root.Properties, static p => p.Name == "H").Value).Branches[1].Body;

    /// <summary>
    /// A NAME THAT WAITS HOLDS NOTHING BACK. <c>missing</c> occurs beside the waiting <c>foo</c> in one closed body and no
    /// route can bind it, so it is refused before selection, whichever comes first and whichever clause runs: the errors are
    /// the ones the eager twin gives under a module that binds <c>foo</c>. Under one that does not, the twin adds the waiting
    /// name in the place its occurrence gives it.
    /// </summary>
    [Theory]
    [InlineData("missing + foo", "missing", "foo")]
    [InlineData("foo + missing", "foo", "missing")]
    [InlineData("missing + A.foo", "missing", "foo")]
    public async Task ANameThatWaits_DoesNotHoldBackAFixedError(string row, params string[] all)
    {
        foreach (var call in new[] { 0, 1 })
        {
            var source = "open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    A = x\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = " + row + $"\n        G() + Y.X.foo\n    }}\n    n\n}}\nH({call})";
            var (program, bound) = Forms(source, "public k = 5");
            var (_, unbound) = Forms(source);
            static string[] Names(ParseResult parsed)
            {
                Assert.All(parsed.Diagnostics, static d => Assert.Equal(DiagnosticCode.UndeclaredIdentifier, d.Code));
                return [.. parsed.Diagnostics.Select(static d => d.Message.Split('\'').First(static part => part is "missing" or "foo"))];
            }

            Assert.Equal(all, Names(Parser.Parse(unbound)));
            var fetched = new List<string>();
            var parsed = await Parser.ParseAsync(program, Serving(fetched));
            Assert.Equal(["missing"], Names(parsed));
            Assert.Equal(Parser.Parse(bound).Diagnostics, parsed.Diagnostics);
            foreach (var force in new[] { false, true })
                Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(
                    await KatLangEngine.RunAsync(program, Serving(fetched, forceAsyncTwin: force))).Errors));
            Assert.Empty(fetched);
        }
    }

    /// <summary>
    /// A FARTHER OPEN CANNOT DISPLACE NEARER PROVIDERS, not even a module that exports the very name: open lookup stops at the
    /// first level that supplies it (RES-03). No list around <c>C</c> infers a parameter, so the ambiguity is fixed and refuses
    /// both calls before anything is fetched or charged.
    /// </summary>
    [Theory]
    [InlineData("        G() = X\n        G()\n", 15)]
    [InlineData("        G() = 1.X\n        G()\n", 17)]
    [InlineData("        X\n", 9)]
    public async Task AFartherModuleOpen_CannotDisplaceTwoNearerProviders(string rows, int column)
    {
        foreach (var module in new[] { "public X = 3", "public Other = 1" })
        foreach (var call in new[] { 0, 1 })
        {
            var source = "A1 = { public X = 1 }\nB1 = { public X = 2 }\nH(0) = 42\nH(n) = {\n    open $MODULE\n    C = {\n        open A1, B1\n"
                + rows + $"    }}\n    C\n}}\nH({call})";
            var program = source.Replace("$MODULE", $"'{InferenceUrl}'", StringComparison.Ordinal);
            var eager = source.Replace("$MODULE", "{ " + module + " }", StringComparison.Ordinal);
            Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
            Assert.Empty(Parser.ParseSyntax(eager).Diagnostics);
            var expected = Ambiguous(Parser.Parse(eager).Diagnostics, "X", "A1, B1", 8, column);

            var served = new ModuleRouteAgreement.Modules((InferenceUrl, module));
            var parsed = await Parser.ParseAsync(program, served.Options());
            Assert.Equal([expected], parsed.Diagnostics);
            var budget = Assert.IsType<DeferredModuleRegion>(LoadingClause(parsed).DeferredRegion).Loader.SourceBudget;
            Assert.Equal((0, program.Length), (budget.ModuleCount, budget.AggregateSource));
            foreach (var force in new[] { false, true })
                Assert.Equal(Reports([expected]), Reports(Assert.IsType<RunResult.ParseFailure>(
                    await KatLangEngine.RunAsync(program, served.Options(AsyncTwin(force)))).Errors));
            Assert.Empty(served.Fetches);
        }
    }

    /// <summary>
    /// AN AMBIGUITY THAT WAITS HOLDS NOTHING BACK. <c>U</c> and <c>V</c> also supply <c>bar</c>, which no edge around
    /// <c>G</c> can bring into a list, and nothing supplies <c>missing</c>. Those errors are given before selection, in the
    /// place and order the eager twin gives them under a module that binds <c>foo</c>. Under one that does not, the twin adds
    /// the ambiguity of <c>foo</c>, in its own place, and changes nothing else.
    /// </summary>
    [Theory]
    [InlineData("foo + bar", "AmbiguousOpen foo", "AmbiguousOpen bar")]
    [InlineData("bar + foo", "AmbiguousOpen bar", "AmbiguousOpen foo")]
    [InlineData("bar + A.foo + bar", "AmbiguousOpen bar", "AmbiguousOpen foo", "AmbiguousOpen bar")]
    [InlineData("foo + missing", "UndeclaredIdentifier missing", "AmbiguousOpen foo")]
    public async Task AnAmbiguityThatWaits_DoesNotHoldBackAFixedError(string row, params string[] all)
    {
        foreach (var call in new[] { 0, 1 })
        {
            var source = "open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n    A = x\n    U = { public foo = 2\n        public bar = 2 }\n    V = { public foo = 3\n        public bar = 3 }\n    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n            0\n        }\n        G() = {\n            open U, V\n            "
                + row + $"\n        }}\n        G() + Y.X.foo\n    }}\n    n\n}}\nH({call})";
            var (program, bound) = Forms(source, "public k = 5");
            var (_, unbound) = Forms(source);
            static string Name(Diagnostic d) => $"{d.Code} {d.Message.Split('\'')[1]}";
            var twin = Parser.Parse(unbound).Diagnostics;
            Assert.Equal(all, twin.Select(Name));

            var fetched = new List<string>();
            var parsed = await Parser.ParseAsync(program, Serving(fetched));
            Assert.NotEmpty(parsed.Diagnostics);
            Assert.Equal(twin.Where(static d => Name(d) != "AmbiguousOpen foo"), parsed.Diagnostics);
            Assert.Equal(Parser.Parse(bound).Diagnostics, parsed.Diagnostics);
            foreach (var force in new[] { false, true })
                Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(
                    await KatLangEngine.RunAsync(program, Serving(fetched, forceAsyncTwin: force))).Errors));
            Assert.Empty(fetched);
        }
    }

    /// <summary>
    /// A RECEIVER TWO WRITTEN PROVIDERS OFFER is refused whatever the modules hold, so its edge falls back to nothing and the
    /// list gains no name: both errors are given before selection, in the eager twin's order.
    /// </summary>
    [Fact]
    public async Task AnEdgeOnAnAmbiguousReceiver_LeavesTheNameFixed()
    {
        var (program, eager) = Forms("open M1, M2\nM1 = { public j = { public foo = 1 } }\nM2 = { public j = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    Outer = {\n        T = $LOAD\n        G() = foo\n        G() + j.foo + T.A\n    }\n    n\n}\nH(0)");
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(program, Serving(fetched));
        Assert.Equal([(DiagnosticCode.UndeclaredIdentifier, new SourceSpan(8, 15, 8, 18)), (DiagnosticCode.AmbiguousOpen, new SourceSpan(9, 15, 9, 16))],
            parsed.Diagnostics.Select(static d => (d.Code, d.Span!.Value)));
        Assert.Equal(Parser.Parse(eager).Diagnostics, parsed.Diagnostics);
        Assert.Empty(fetched);
    }

    /// <summary>
    /// EACH CLAUSE'S NAME WAITS FOR THE CLAUSE THAT DECIDES IT. In the first form the inner clause <c>I(m)</c> opens the module
    /// that moves the inference around <c>G</c>; in the second the outer clause does, and <c>I(m)</c> holds <c>G</c> and an
    /// unread load of its own. Selecting <c>H(n)</c> loads its module and reports nothing about <c>I(m)</c>, whose text the
    /// outer clause already examined; the name is refused, or bound, when <c>I(m)</c> is selected in its turn. A name two
    /// written providers supply waits alike. So does a marker on an opened name, for the reason it is refused.
    /// </summary>
    [Theory]
    [InlineData("    T = load('$OUTER')\n    I(0) = 7\n    I(m) = {\n        Outer = {\n            Y = {\n                open '$INNER'\n                public X = k\n                0\n            }\n            G() = foo\n            G() + Y.X.foo\n        }\n        m\n    }\n    I(n - 1)\n", true, KatLangErrorCode.UndeclaredIdentifier, 20, 19)]
    [InlineData("    Outer = {\n        Y = {\n            open '$OUTER'\n            public X = k\n            0\n        }\n        public I(0) = 7\n        public I(m) = {\n            T = load('$INNER')\n            G() = foo\n            m\n        }\n        1 + Y.X.foo\n    }\n    Outer.I(n - 1)\n", false, KatLangErrorCode.UndeclaredIdentifier, 20, 19)]
    [InlineData("    T = load('$OUTER')\n    I(0) = 7\n    I(m) = {\n        Outer = {\n            Y = {\n                open '$INNER'\n                public X = k\n                0\n            }\n            G() = {\n                    open { public foo = 2 }, { public foo = 3 }\n                    foo\n                }\n            G() + Y.X.foo\n        }\n        m\n    }\n    I(n - 1)\n", true, KatLangErrorCode.AmbiguousOpen, 22, 21)]
    [InlineData("    T = load('$OUTER')\n    I(0) = 7\n    I(m) = {\n        Outer = {\n            Y = {\n                open '$INNER'\n                public X = k\n                0\n            }\n            G() = {\n                    open { public foo = 2 }\n                    ~foo\n                }\n            G() + Y.X.foo\n        }\n        m\n    }\n    I(n - 1)\n", true, KatLangErrorCode.InvalidGraceMarker, 22, 21)]
    [InlineData("    Outer = {\n        Y = {\n            open '$OUTER'\n            public X = k\n            0\n        }\n        public I(0) = 7\n        public I(m) = {\n            T = load('$INNER')\n            G() = {\n                    open { public foo = 2 }, { public foo = 3 }\n                    foo\n                }\n            m\n        }\n        1 + Y.X.foo\n    }\n    Outer.I(n - 1)\n", false, KatLangErrorCode.AmbiguousOpen, 22, 21)]
    [InlineData("    Outer = {\n        Y = {\n            open '$OUTER'\n            public X = k\n            0\n        }\n        public I(0) = 7\n        public I(m) = {\n            T = load('$INNER')\n            G() = {\n                    open { public foo = 2 }\n                    ~foo\n                }\n            m\n        }\n        1 + Y.X.foo\n    }\n    Outer.I(n - 1)\n", false, KatLangErrorCode.InvalidGraceMarker, 22, 21)]
    public async Task ANestedClausesName_WaitsForItsOwnSelection(string body, bool innerDecides, KatLangErrorCode code, int line, int column)
    {
        const string outer = "https://mods.test/outer.kat", inner = "https://mods.test/inner.kat";
        var marked = code == KatLangErrorCode.InvalidGraceMarker;
        var source = "open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\nH(0) = 42\nH(n) = {\n"
            + body.Replace("$OUTER", outer, StringComparison.Ordinal).Replace("$INNER", inner, StringComparison.Ordinal) + "}\n";
        foreach (var (module, binds) in new[] { ("public k = 5", true), ("public unrelated = 1", false) })
        foreach (var (call, fetches) in new (int, string[])[] { (0, []), (1, [outer]), (2, [outer, inner]) })
        foreach (var force in new[] { false, true })
        {
            var program = source + $"H({call})";
            var served = new ModuleRouteAgreement.Modules((outer, innerDecides ? NeutralModule : module), (inner, innerDecides ? module : NeutralModule));
            Assert.Empty((await Parser.ParseAsync(program, served.Options())).Diagnostics);
            Assert.Empty(served.Fetches);
            var run = await KatLangEngine.RunAsync(program, served.Options(AsyncTwin(force)));
            Assert.Equal(fetches.ToDictionary(static url => url, static _ => 1), served.Fetches);
            if (call == 2 && (marked || !binds))
            {
                var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal((code, new SourceSpan(line, column, line, column + (marked ? 4 : 3))), (refusal.Code, refusal.Span));
                Assert.Contains(marked ? $"'foo' because {(binds ? AnEnclosingParameter : AnOpenedProperty)}. " : "'foo'", refusal.Message, StringComparison.Ordinal);
            }
            else
                Assert.Equal(call switch { 0 => "42", 1 => "7", _ => "1" }, Assert.IsType<RunResult.Success>(run).ToDisplayString());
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
        // What selection reports is what the eager twin reports, in its order, up to the pass that refused. A module of several
        // lines moves the twin's later positions.
        var (_, eager) = Forms(control.Program.Replace("$CALL", "H(1)", StringComparison.Ordinal), control.RefusingModule);
        var twinErrors = Parser.Parse(eager).Diagnostics.Take(failure.Diagnostics.Count).ToList();
        Assert.Equal(twinErrors.Select(static d => (d.Code, d.Message)), failure.Diagnostics.Select(static d => (d.Code, d.Message)));
        if (!control.RefusingModule.Contains('\n', StringComparison.Ordinal))
            Assert.Equal(twinErrors, failure.Diagnostics);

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

    /// <summary>
    /// WHAT THE ROWS OF AN INFERRING BODY WRITE ABOUT A NAME: whether an occurrence reads it whatever the dot edges select, and
    /// how many edges fall back to it. The text of a nested body, an intrinsic edge and a body with a written list give none.
    /// </summary>
    [Theory]
    [InlineData("A = {\nfoo\n}", "foo", true, 0)]
    [InlineData("A = {\n1 + ~foo\n}", "foo", true, 0)]
    [InlineData("A = {\nP.k(foo)\n}", "foo", true, 0)]
    [InlineData("A = {\nfoo.k\n}", "foo", true, 0)]
    [InlineData("A = {\nP.k.foo\n}", "foo", false, 1)]
    [InlineData("A = {\nP.~foo + P.foo(1)\n}", "foo", false, 2)]
    [InlineData("A = {\nP.foo + foo\n}", "foo", true, 1)]
    [InlineData("A = {\nP.string + P.Algorithm\n}", "string", false, 0)]
    [InlineData("A = {\nB = foo\nB\n}", "foo", false, 0)]
    [InlineData("A(p) = {\nP.foo + foo\n}", "foo", false, 0)]
    public void WrittenUses_SeparateDirectReadsFromFallbacks(string source, string name, bool direct, int fallbacks)
    {
        var parsed = Parser.ParseSyntax(source + "\nA");
        Assert.Empty(parsed.Diagnostics);
        var queries = new StaticStructureQueries(parsed.Root, StaticQueryLimits.Default);
        var uses = queries.WrittenUses(queries.BodyIn(queries.Root, parsed.Root.Properties[0].Value), name);
        Assert.Equal((direct, fallbacks), (uses.Direct, uses.Fallbacks.Count));
        Assert.All(uses.Fallbacks, edge => Assert.Equal(name, edge.Name));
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
    /// before the signature pass reports the second clause's collision. A name keeps its check's place when an earlier use in the
    /// check waits for the module, here one that has the member.
    /// </summary>
    [Theory]
    [InlineData("n + Missing", 9, NeutralModule)]
    [InlineData("Tmp.Missing + Missing", 19, "public Missing = 1")]
    public async Task FixedErrorsOfSeveralClauses_FollowThePassOrder(string row, int column, string module)
    {
        var (deferred, eager) = Forms("H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    " + row + "\n}\nK(0) = 7\nK(m) = {\n    Tmp = $LOAD\n    m = 1\n    m + Other\n}\nH(0) + K(0)", module);
        var fetched = new List<string>();
        var parsed = await Parser.ParseAsync(deferred, Serving(fetched, module));
        (DiagnosticCode, SourceSpan?)[] expected =
        [
            (DiagnosticCode.UndeclaredIdentifier, new SourceSpan(4, column, 4, column + 7)),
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
    /// loading clause's provisional text, at the selection. Only that edge waits. Every name with another use no module can
    /// change is reported before selection, also the edge's own fallback name where it occurs on its own (`R`). Here the
    /// receiver stays undeclared, so resolution never adds the edge, and the eager twin gives the same reports.
    /// </summary>
    [Fact]
    public async Task ACheckThatWaitsOnAMiss_ReportsItsOtherNamesBeforeSelection()
    {
        foreach (var (row, uses) in new (string, string[])[] { ("Box.R", ["4:5 Box"]), ("Box.R + R", ["4:5 Box", "4:13 R"]) })
        {
            var source = "H(0) = 42\nH(n) = {\n    Tmp = $LOAD\n    " + row + "\n}\n";
            var early = await RefusedBeforeSelection(source, NeutralModule, uses);
            Assert.Equal(Parser.Parse(Pending(source, NeutralModule).Eager + "H(0)").Diagnostics, early);
        }
    }

    // Three clauses in which the route of `Y.X.foo` waits for the module: the edge has its member now, or it misses now, and in both the
    // module can supply a nearer `k`; or `X` is the load value itself. The edge has its member under `Hit` and none under `Miss`. No module
    // can bind a bare name of the row, which stands on line 8.
    private static readonly (string Member, string X, string Hit, string Miss)[] WaitingEdges =
    [
        ("foo", "open $MODULE\n        public X = k", "public unrelated = 1", "public k = 5"),
        ("bar", "open $MODULE\n        public X = k", "public k = { public foo = 7 }", "public unrelated = 1"),
        ("bar", "public Z = 1\n        public X = $LOAD", "public foo = 7", "public unrelated = 1"),
    ];

    private static string WaitingEdge(string member, string x, string row)
        => $"open {{ public k = {{ public {member} = 1 }} }}\nH(0) = 42\nH(n) = {{\n    Y = {{\n        {x}\n    }}\n    {row}\n}}\n";

    /// <summary>
    /// What the report of an undeclared name says about the use it stands at: its position, the name, the receiver of a dot edge and the
    /// member it suggests. A bare use has neither, and the span is the written name.
    /// </summary>
    private static string Use(Diagnostic diagnostic)
    {
        Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error), (diagnostic.Code, diagnostic.Severity));
        var name = diagnostic.Message.Split('\'')[1];
        var start = diagnostic.Span!.Value.Start;
        Assert.Equal(new SourceSpan(start.Line, start.Column, start.Line, start.Column + name.Length), diagnostic.Span);
        var edge = System.Text.RegularExpressions.Regex.Match(diagnostic.Message, "^Property '.+?' was not found on `(.+?)`, so `");
        var member = System.Text.RegularExpressions.Regex.Match(diagnostic.Message, "Did you mean '(.+?)'");
        Assert.NotEqual(edge.Success, diagnostic.Message.StartsWith($"Identifier '{name}' is used in ", StringComparison.Ordinal));
        return $"{start.Line}:{start.Column} {name}" + (edge.Success ? $" on {edge.Groups[1].Value}" : "") + (member.Success ? $", or {member.Groups[1].Value}" : "");
    }

    /// <summary>
    /// Requires exactly <paramref name="uses"/> before selection (<see cref="Use"/>), whichever clause of <c>H</c> is called. Gives the errors.
    /// </summary>
    private static Task<IReadOnlyList<Diagnostic>> RefusedBeforeSelection(string source, string module, params string[] uses)
        => RefusedBeforeSelection(source, module, (errors, _) => Assert.Equal(uses, errors.Select(Use)));

    /// <summary>
    /// Requires the errors <paramref name="check"/> accepts before selection, whichever clause of <c>H</c> is called: from the parse an
    /// editor reads and from both engines, with nothing fetched or charged. A diagnostic limit keeps the first of them and adds its
    /// notice. Gives the errors.
    /// </summary>
    private static async Task<IReadOnlyList<Diagnostic>> RefusedBeforeSelection(string source, string module,
        Action<IReadOnlyList<Diagnostic>, string> check, string url = InferenceUrl)
    {
        IReadOnlyList<Diagnostic> errors = [];
        foreach (var call in new[] { 0, 1 })
        {
            var (program, eager) = Pending(source, module, url);
            program += $"H({call})";
            Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
            var served = new ModuleRouteAgreement.Modules((url, module));
            var parsed = await Parser.ParseAsync(program, PendingOptions(served, url));
            errors = parsed.Diagnostics;
            check(errors, eager + $"H({call})");
            Assert.NotNull(SemanticModelBuilder.Build(parsed));
            var budget = Assert.IsType<DeferredModuleRegion>(LoadingClause(parsed).DeferredRegion).Loader.SourceBudget;
            Assert.Equal((0, program.Length), (budget.ModuleCount, budget.AggregateSource));
            Assert.Empty(served.Fetches);
            foreach (var force in new[] { false, true })
            {
                served = new ModuleRouteAgreement.Modules((url, module));
                var run = await KatLangEngine.RunAsync(program, PendingOptions(served, url, force));
                Assert.Equal(Reports(errors), Reports(Assert.IsType<RunResult.ParseFailure>(run).Errors));
                Assert.Empty(served.Fetches);
            }
            for (var limit = 1; limit <= errors.Count; limit++)
            {
                served = new ModuleRouteAgreement.Modules((url, module));
                var limited = (await Parser.ParseAsync(program, PendingOptions(served, url, limit: limit))).Diagnostics;
                AssertLimited(errors, limited, limit);
                Assert.Empty(served.Fetches);
            }
        }

        return errors;
    }

    private static void AssertLimited(IReadOnlyList<Diagnostic> errors, IReadOnlyList<Diagnostic> limited, int limit)
    {
        Assert.Equal(errors.Take(limit), limited.Take(limit));
        Assert.Equal(errors.Count <= limit ? [] : [(DiagnosticCode.DiagnosticCountExceeded, DiagnosticSeverity.Error, (SourceSpan?)null)],
            limited.Skip(limit).Select(static d => (d.Code, d.Severity, d.Span)));
    }

    /// <summary>
    /// A CLOSED BODY REPORTS A NAME AT ITS FIRST CERTAIN USE (owner decision of 2026-12-28). In each clause the route of
    /// <c>Y.X.foo</c> waits for the module, but no module can bind a bare <c>foo</c> or <c>missing</c>. So both calls are refused
    /// before selection, once for each name, at its first use that is certain now and in the order the check meets those uses. A
    /// waiting edge takes no place in that order, consumes no diagnostic and lends no wording. The eager twin reports the same
    /// errors when the module gives the edge its member. When it leaves a miss, the edge is a use too, and the twin gives
    /// <paramref name="missed"/>: the same names, some at an earlier use, so another error can survive a limit of one.
    /// </summary>
    [Theory]
    [InlineData("Y.X.foo + foo", "8:15 foo", "8:9 foo on Y.X")]
    [InlineData("foo + Y.X.foo", "8:5 foo", "8:5 foo")]
    [InlineData("Y.X.foo + foo + foo", "8:15 foo", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo + Y.X.foo + foo", "8:25 foo", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo + 5.foo", "8:17 foo on 5", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo + 5.foo + foo", "8:17 foo on 5", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo(foo)", "8:13 foo", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo + missing + foo", "8:15 missing|8:25 foo", "8:9 foo on Y.X|8:15 missing")]
    [InlineData("missing + Y.X.foo + foo", "8:5 missing|8:25 foo", "8:5 missing|8:19 foo on Y.X")]
    public async Task ANameIsReported_AtItsFirstCertainUse(string row, string uses, string missed)
    {
        foreach (var (member, x, hit, miss) in WaitingEdges)
        {
            var source = WaitingEdge(member, x, row);
            foreach (var module in new[] { hit, miss })
            {
                var errors = await RefusedBeforeSelection(source, module, uses.Split('|'));
                var eager = Pending(source, module).Eager + "H(1)";
                var twin = Parser.Parse(eager).Diagnostics;
                if (module == hit)
                    Assert.Equal(twin, errors);
                else
                    Assert.Equal(missed.Split('|'), twin.Select(Use));
                var kept = (await Parser.ParseAsync(eager, new RunOptions { SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = 1 } })).Diagnostics;
                AssertLimited(twin, kept, 1);
            }
        }
    }

    /// <summary>
    /// A FIXED RECEIVER MAKES THE EDGE A CERTAIN USE. <c>Y</c> declares <c>X</c> itself, so the module it opens cannot change where
    /// <c>Y.X</c> leads. The edge then carries the report as the first use, with its own wording and before <c>missing</c>, and only a
    /// bare use before it comes first. Both eager twins report the same.
    /// </summary>
    [Theory]
    [InlineData("Y.X.foo + foo", "8:9 foo on Y.X")]
    [InlineData("Y.X.foo + missing + foo", "8:9 foo on Y.X|8:15 missing")]
    [InlineData("foo + Y.X.foo", "8:5 foo")]
    public async Task AFixedReceiver_MakesItsMissTheFirstCertainUse(string row, string uses)
    {
        var source = WaitingEdge("foo", "open $MODULE\n        public X = 5", row);
        foreach (var module in new[] { "public k = 5", "public unrelated = 1" })
            Assert.Equal(Parser.Parse(Pending(source, module).Eager + "H(1)").Diagnostics, await RefusedBeforeSelection(source, module, uses.Split('|')));
    }

    /// <summary>
    /// THE OTHER FORMS OF AN UNCERTAIN USE give way to a later certain one alike: the clause's load value itself, whose module may
    /// export a <c>string</c> of its own too, a receiver whose miss only implicit-argument resolution decides (<c>B.foo</c>), a receiver
    /// the runtime decides (<c>n.foo</c>), in a clause and in a body with a written list, and before a marked extension, whose callee is
    /// met before the names of its receiver. The result of a call declares no member, whichever member the module gives the call. The
    /// eager twin gives <paramref name="eagerUses"/> according to the members supplied by the module.
    /// </summary>
    [Theory]
    [InlineData("T.foo + foo", "4:13 foo", "4:7 foo on T")]
    [InlineData("T.foo + foo", "4:13 foo", "4:13 foo", "public foo = 7")]
    [InlineData("T.string.foo + foo", "4:20 foo", "4:14 foo on T.string")]
    [InlineData("T.foo(1).foo + foo", "4:14 foo on T.foo(...)", "4:7 foo on T")]
    [InlineData("n.foo + foo", "4:13 foo", "4:13 foo")]
    [InlineData("G(p) = T.foo + p.foo + foo\n    G(n)", "4:28 foo", "4:14 foo on T")]
    [InlineData("Mk(t) = t + 1\n    F(z) = z\n    B = Mk(F + 0).Algorithm\n    B.foo + foo", "7:13 foo", "7:7 foo on B")]
    [InlineData("Pair(a, b)* = a, b\n    T.missing + Pair(missing, 2).foo(other) + foo",
        "5:34 foo on Pair(...)|5:22 missing|5:38 other", "5:7 missing on T|5:34 foo on Pair(...)|5:38 other")]
    public async Task AnUncertainUseOfAnyKind_GivesWayToACertainOne(string rows, string uses, string eagerUses, string module = "public unrelated = 1")
    {
        var source = "H(0) = 42\nH(n) = {\n    T = $LOAD\n    " + rows + "\n}\n";
        await RefusedBeforeSelection(source, module, uses.Split('|'));
        Assert.Equal(eagerUses.Split('|'), Parser.Parse(Pending(source, module).Eager + "H(1)").Diagnostics.Select(Use));
    }

    /// <summary>
    /// THE REPORT IS WORDED AS THE USE IT STANDS AT. The eager twin stands at the waiting edge and suggests the member of its
    /// receiver. The bare use says nothing of a receiver, and a certain edge suggests a member of its own. The edges that wait use up
    /// none of the suggestions one check may offer, however many they are.
    /// </summary>
    [Theory]
    [InlineData("Y.X.foo + foo", "9:15 foo", "9:9 foo on Y.X, or Y.X.food")]
    [InlineData("Y.X.foo + S.foo + foo", "9:17 foo on S, or S.fool", "9:9 foo on Y.X, or Y.X.food")]
    [InlineData("Y.X.foo$MANY + S.foo", "9:1105 foo on S, or S.fool", "9:9 foo on Y.X, or Y.X.food")]
    public async Task TheReport_IsWordedAsTheUseItStandsAt(string row, string use, string twin)
    {
        row = row.Replace("$MANY", string.Concat(Enumerable.Range(100, NameSuggestions.MaxSuggestionsPerBody).Select(static i => $" + Y.X.missing{i}")), StringComparison.Ordinal);
        const string module = "public k = { public food = 1 }";
        var source = "open { public k = { public food = 1 } }\nS = { public fool = 1 }\nH(0) = 42\nH(n) = {\n    Y = {\n        open $MODULE\n        public X = k\n    }\n    " + row + "\n}\n";
        var error = Assert.Single(await RefusedBeforeSelection(source, module, use));
        if (use == "9:15 foo")
            Assert.Equal("Identifier 'foo' is used in conditional branch 'H', but it is not declared in the branch pattern.\n"
                + "If you want to use a parameter, declare it in the pattern, for example: `A(y) = y`.", error.Message.ReplaceLineEndings("\n"));
        Assert.Equal(twin, Use(Parser.Parse(Pending(source, module).Eager + "H(0)").Diagnostics[0]));
    }

    /// <summary>
    /// WITHOUT A CERTAIN USE THE NAME WAITS, whichever clause runs, and selection gives what the eager twin gives. The only use is an
    /// edge on the load value, on a member it may export, or on the directive itself; or the module the clause opens can supply the
    /// bare name as well.
    /// </summary>
    [Theory]
    [InlineData("T = $LOAD\n    T.foo", "public foo = 7", null, "7")]
    [InlineData("T = $LOAD\n    T.foo", "public unrelated = 1", "4:7 foo on T")]
    [InlineData("T = $LOAD\n    T.string.foo", "public string = { public foo = 7 }", null, "7")]
    [InlineData("T = $LOAD\n    T.string.foo", "public unrelated = 1", "4:14 foo on T.string")]
    [InlineData("$LOAD.foo", "public foo = 7", null, "7")]
    [InlineData("$LOAD.foo", "public unrelated = 1", "3:45 foo on {...}")]
    [InlineData("open $MODULE\n    T = $LOAD\n    T.foo + foo", "public foo = 7", null, "14")]
    [InlineData("open $MODULE\n    T = $LOAD\n    T.foo + foo", "public unrelated = 1", "5:7 foo on T")]
    public Task WithoutACertainUse_TheNameWaits(string rows, string module, string? refused, string value = "")
        => SelectionDecides("H(0) = 42\nH(n) = {\n    " + rows + "\n}\n",
            // As long in place as its directive, so the twin keeps every column.
            module.PadRight($"load('{InferenceUrl}')".Length - "{  }".Length), refused is null ? null : twin => Refusal(twin, refused), fallback: null, value);

    private static Diagnostic Refusal(IReadOnlyList<Diagnostic> diagnostics, string use)
    {
        Assert.Equal([use], diagnostics.Select(Use));
        return diagnostics[0];
    }

    /// <summary>
    /// The edge of <see cref="ANameIsReported_AtItsFirstCertainUse"/> alone waits in every clause of <see cref="WaitingEdges"/>.
    /// </summary>
    [Fact]
    public async Task AWaitingEdgeAlone_GivesWhatItsModuleDecides()
    {
        foreach (var (member, x, hit, miss) in WaitingEdges)
        {
            var source = WaitingEdge(member, x, "Y.X.foo");
            await SelectionDecides(source, hit, null, fallback: null, member == "foo" ? "1" : "7");
            await SelectionDecides(source, miss, static twin => Refusal(twin, "8:9 foo on Y.X"), fallback: null);
        }
    }

    /// <summary>
    /// A REFERENCE BACK TO ITSELF, directly or through a member path, is an ordinary property without members (FWD-03). No module changes
    /// where its links lead, so the miss of <c>A.foo</c> is the first certain use, even beside a module that can change the list of
    /// <c>Outer</c>. Under both modules that is the eager twin's report.
    /// </summary>
    [Theory]
    [InlineData("B = A", "11:17 foo on A")]
    [InlineData("B = D.R\n        D = { public R = A }", "12:17 foo on A")]
    public async Task AReferenceBackToItself_HasNoMemberAModuleCanSupply(string link, string use)
    {
        var source = "open { public k = { public bar = 1 } }\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            open $MODULE\n            public X = k\n        }\n        A = B\n        " + link + "\n        G() = A.foo + foo\n        G() + Y.X.bar\n    }\n    n\n}\n";
        foreach (var module in new[] { "public k = 5", "public unrelated = 1" })
            Assert.Equal(Parser.Parse(Pending(source, module).Eager + "H(1)").Diagnostics, await RefusedBeforeSelection(source, module, use));
    }

    /// <summary>
    /// A PATH INTO A REFERENCE CYCLE. <c>E</c> is a reference to <c>D</c> unless the chase through the row of <c>D</c> returns there (OD-D).
    /// That row reads <c>X</c> through a reference whose own chain returns, or leads into one that does. Such a reference forms none and
    /// has no member <c>X</c>, but the chase still follows it to the <c>X</c> of <c>B</c>. There <c>Nm</c> leads back to <c>D</c>, unless
    /// the module supplies a nearer one. So <c>E.foo</c> waits: under a module with <c>Nm</c> the program is valid.
    /// </summary>
    [Theory]
    [InlineData("A = B", "A.X", "19:13 foo on E")]
    [InlineData("F = B\n    A = C\n    C = A", "F.X", "21:13 foo on E")]
    public async Task APathIntoAReferenceCycle_WaitsForTheMemberItReads(string links, string path, string refused)
    {
        var source = "X(v) = 0\nH(0) = 42\nH(n) = {\n    open P0\n    P0 = { public Nm = D }\n    " + links + "\n    B = {\n        public X = {\n            open $MODULE\n            Nm\n        }\n        A\n    }\n    D = {\n        public foo = 7\n        "
            + path + "\n    }\n    E = D\n    G() = E.foo\n    G()\n}\n";
        await SelectionDecides(source, "public Nm = 5", null, fallback: null, "7");
        await SelectionDecides(source, "public unrelated = 1", twin => Refusal(twin, refused), fallback: null);
    }

    /// <summary>
    /// A PROOF THAT FAILS LEAVES NO ANSWER BEHIND. <c>Outer</c> infers <c>Nm</c> from <c>Y.X.Nm</c>, and <c>R</c> reads that parameter. A
    /// module whose <c>k</c> has <c>Nm</c> takes it away. Then <c>Nm</c> is <c>Outer.D</c>, the chains of <c>D</c> and <c>T</c> return,
    /// and <c>In</c> infers <c>baz</c> and <c>foo</c>: the program is valid. The question about <c>baz</c> follows <c>T</c> through <c>D</c>
    /// back to <c>A</c> before it meets <c>Nm</c> and fails. What it met on the way must not answer the question about <c>foo</c>.
    /// </summary>
    [Fact]
    public async Task AProofThatFails_LeavesNoAnswerBehind()
    {
        const string source = "open { public k = { public other = 1 } }\nR(v) = 0\nH(0) = 42\nH(n) = {\n    Y = {\n        open $MODULE\n        public X = k\n    }\n    P0 = { public Nm = Outer.D }\n    Outer = {\n        public D = S\n        S = {\n            public foo = 7\n            public R = {\n                open P0\n                Nm\n            }\n            A\n        }\n        A = D.R\n        T = Q\n        Q = {\n            public baz = 7\n            A\n        }\n        In = {\n            G() = baz + foo\n            G() + T.baz + D.foo\n        }\n        Y.X.Nm\n    }\n    n\n}\n";
        await SelectionDecides(source, "public k = { public Nm = 5 }", null, fallback: null);
        Assert.Equal(["27:19 baz", "27:25 foo"], Parser.Parse(Pending(source, "public unrelated = 1").Eager + "H(1)").Diagnostics.Select(Use));
    }

    /// <summary>
    /// A CYCLE THROUGH AN INFERRED NAME PROVES NOTHING. Where <c>E</c> leads depends on the row of <c>A</c>, which reads <c>bar</c>, and
    /// <c>Outer</c> infers <c>bar</c> only from <c>E.bar</c>. A module can reach the list of <c>Outer</c>, so <c>bar</c> is provisional and
    /// <c>E.foo</c> waits (reason 2), although no module changes its answer. It holds back no later use.
    /// </summary>
    [Fact]
    public async Task ACycleThroughAnInferredName_IsNoEvidence()
    {
        static string Source(string row) => "H(0) = 42\nH(n) = {\n    T = $LOAD\n    Outer = {\n        A = {\n            public a = 1\n            bar\n        }\n        E = A\n        G() = "
            + row + "\n        G() + E.bar + T\n    }\n    n\n}\n";
        const string module = "public unrelated = 1";
        await SelectionDecides(Source("E.foo"), module, static twin => Refusal(twin, "10:17 foo on E"), fallback: null);
        await RefusedBeforeSelection(Source("E.foo + foo"), module, "10:23 foo");
    }

    /// <summary>
    /// A CALLEE MET BEFORE ITS RECEIVER. <c>N</c> is marked, so <c>Y.X.N.foo(foo)</c> is written for the call <c>foo(Y.X.N*, foo)</c>, whose
    /// callee is met first. A module can supply a <c>k</c> whose <c>N</c> has that member, so the callee waits: it gives <c>foo</c> neither
    /// its position nor a place before <c>missing</c>. No module gives <c>(missing + 5).N</c> a member. There the callee is certain, and it
    /// is reported before the receiver's name.
    /// </summary>
    [Theory]
    [InlineData("Y.X.N.foo(foo)", "public k = { public N = { public foo(v) = v } }", "9:15 foo", "9:15 foo")]
    [InlineData("Y.X.N.foo(missing) + foo", "public unrelated = 1", "9:15 missing|9:26 foo", "9:11 foo on Y.X.N|9:15 missing")]
    [InlineData("(missing + 5).N.foo(foo)", "public unrelated = 1", "9:21 foo on (missing + 5).N|9:6 missing", "9:21 foo on (missing + 5).N|9:6 missing")]
    public async Task TheCalleeOfAMarkedReceiver_IsReportedOnlyWhereNoModuleGivesItsMember(string row, string module, string uses, string twin)
    {
        var source = "open { public k = { public bar = 1 } }\nN(v)* = v, 2\nH(0) = 42\nH(n) = {\n    Y = {\n        open $MODULE\n        public X = k\n    }\n    " + row + "\n}\n";
        await RefusedBeforeSelection(source, module, uses.Split('|'));
        Assert.Equal(twin.Split('|'), Parser.Parse(Pending(source, module).Eager + "H(1)").Diagnostics.Select(Use));
    }

    /// <summary>
    /// A NAME AN ENCLOSING LIST CAN GAIN WAITS AT EVERY USE. Under <c>public k = 5</c> each <c>Y.X.foo</c> falls back to <c>foo</c>,
    /// <c>Outer</c> infers it, and both uses in <c>G</c> read that parameter. So the later bare use is no more certain than the edge
    /// before it. The other module leaves the edge its member, and the bare use is refused at selection.
    /// </summary>
    [Theory]
    [InlineData("public k = 5", null)]
    [InlineData("public unrelated = 1", "10:25 foo")]
    public Task ABareUseAnEnclosingListCanBind_IsNotCertain(string module, string? refused)
        => SelectionDecides("open { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n    Outer = {\n        Y = {\n            open $MODULE\n            public X = k\n            0\n        }\n        G() = Y.X.foo + foo\n        G() + Y.X.foo\n    }\n    n\n}\n",
            module, refused is null ? null : twin => Refusal(twin, refused), fallback: null, "1");

    /// <summary>
    /// A REFERENCE A MODULE CAN UNDO (OD-D). <c>W.Ref</c> leads to <c>P</c> until a module's <c>X</c> closes its chase, so the route of
    /// <c>W.Ref.foo</c> waits, whether <c>P</c> has the member <c>foo</c> or not. No module changes where <c>W.Fixed</c> leads: its miss
    /// is certain, as a later bare use is.
    /// </summary>
    [Fact]
    public async Task AnEdgeThroughAReferenceAModuleCanUndo_WaitsAndTheNextUseDoesNot()
    {
        static string Source(string member, string row) => "H(0) = 42\nH(n) = {\n    W = {\n        open $MODULE, Back\n        Back = { public N = G.R }\n        G = {\n            public R = C\n            C = {\n                public X = Ref\n                N\n            }\n            0\n        }\n        F = { open G.R\n            X }\n        P = { public "
            + member + " = 7\n            F }\n        public Ref = P\n        Five = 5\n        public Fixed = Five\n        0\n    }\n    " + row + "\n}\n";
        foreach (var (member, module, hit) in new[] { ("foo", "public unrelated = 1", true), ("foo", "public X = 1", false), ("bar", "public unrelated = 1", false) })
        {
            await SelectionDecides(Source(member, "W.Ref.foo"), module, hit ? null : static twin => Refusal(twin, "23:11 foo on W.Ref"), fallback: null, "7");
            await RefusedBeforeSelection(Source(member, "W.Ref.foo + foo"), module, "23:17 foo");
            await RefusedBeforeSelection(Source(member, "W.Ref.foo + W.Fixed.foo + foo"), module, "23:25 foo on W.Fixed");
        }
    }

    /// <summary>
    /// A LOADED MODULE'S CLAUSE KEEPS THE SAME ORDER (MOD-06). Every report stands at the program's import site and names the module, so
    /// the spans are equal and only the order tells the uses apart: <c>missing</c>, then the bare <c>foo</c>. The waiting edge before
    /// them takes no place, and alone it waits. The outer module is fetched once, and the clause's own module never.
    /// </summary>
    [Theory]
    [InlineData("foo")]
    [InlineData("bar")]
    public async Task InALoadedModule_TheFirstCertainUsesKeepTheirOrder(string member)
    {
        const string outer = "https://mods.test/outer.kat";
        foreach (var (row, names) in new (string, string[])[] { ("Y.X.foo + missing + foo", ["missing", "foo"]), ("Y.X.foo + foo", ["foo"]), ("Y.X.foo", []) })
        foreach (var call in new[] { 0, 1 })
        {
            var module = WaitingEdge(member, "open $MODULE\n        public X = k", row).Replace("$MODULE", $"'{InferenceUrl}'", StringComparison.Ordinal)
                .Replace("\nH(", "\npublic H(", StringComparison.Ordinal);
            var program = $"O = load('{outer}')\nO.H({call})";
            foreach (var limit in new int?[] { null, 1 })
            {
                var served = new ModuleRouteAgreement.Modules((outer, module));
                var errors = (await Parser.ParseAsync(program, new RunOptions
                {
                    DownloadCode = served.Download, AllowedHosts = ["mods.test"],
                    SourceProcessingLimits = new SourceProcessingLimits { MaxDiagnosticCount = limit },
                })).Diagnostics;
                Assert.Equal(new Dictionary<string, int> { [outer] = 1 }, served.Fetches);
                if (limit < names.Length)
                {
                    Assert.Equal((DiagnosticCode.DiagnosticCountExceeded, DiagnosticSeverity.Error, null), (errors[^1].Code, errors[^1].Severity, errors[^1].Span));
                    errors = [.. errors.SkipLast(1)];
                }

                Assert.Equal(names.Take(limit ?? names.Length), errors.Select(static d => d.Message.Split('\'')[1]));
                Assert.All(errors, d =>
                {
                    Assert.Equal((DiagnosticCode.UndeclaredIdentifier, DiagnosticSeverity.Error, new SourceSpan(1, 1, 1, 2)), (d.Code, d.Severity, d.Span));
                    Assert.Equal(new RelatedModuleLocation(outer, null, null), d.RelatedModule);
                    Assert.StartsWith($"[while loading {outer}] Identifier '", d.Message, StringComparison.Ordinal);
                });
            }

            foreach (var force in names.Length == 0 ? [] : new[] { false, true })
            {
                var served = new ModuleRouteAgreement.Modules((outer, module));
                var failure = Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(program, served.Options(AsyncTwin(force))));
                Assert.Equal(names, failure.Errors.Select(static e => e.Message.Split('\'')[1]));
                Assert.Equal(new Dictionary<string, int> { [outer] = 1 }, served.Fetches);
            }
        }
    }

    /// <summary>
    /// A CLAUSE INSIDE A LOADING CLAUSE. Its certain use refuses the program before either clause is selected when the outer clause
    /// only holds a load value, which binds no name. An outer <c>open</c> can supply the name: it then waits for its own clause,
    /// through the selection of the outer one, and is reported where the loaded text first uses it.
    /// </summary>
    [Theory]
    [InlineData("T = load('$OUTER')", null)]
    [InlineData("open '$OUTER'", "public unrelated = 1")]
    [InlineData("open '$OUTER'", "public foo = 6")]
    public async Task ANestedClausesCertainUse_IsRefusedUnlessTheOuterModuleMayBindIt(string load, string? supplied)
    {
        const string outer = "https://mods.test/outer.kat", inner = "https://mods.test/inner.kat";
        var source = "open { public k = { public bar = 1 } }\nH(0) = 42\nH(n) = {\n    " + load.Replace("$OUTER", outer, StringComparison.Ordinal)
            + $"\n    I(0) = 7\n    I(m) = {{\n        Y = {{\n            open '{inner}'\n            public X = k\n        }}\n        Y.X.foo + foo\n    }}\n    I(n - 1)\n}}\n";
        foreach (var (module, misses) in new[] { ("public k = { public foo = 1 }", false), ("public other = 1", true) })
        foreach (var (call, fetches) in new (int, string[])[] { (0, []), (1, [outer]), (2, [outer, inner]) })
        foreach (var force in new[] { false, true })
        {
            var program = source + $"H({call})";
            Assert.Empty(Parser.ParseSyntax(program).Diagnostics);
            var served = new ModuleRouteAgreement.Modules((outer, supplied ?? NeutralModule), (inner, module));
            var parsed = await Parser.ParseAsync(program, served.Options());
            Assert.Equal(supplied is null ? ["11:19 foo"] : [], parsed.Diagnostics.Select(Use));
            Assert.Empty(served.Fetches);
            served = new ModuleRouteAgreement.Modules((outer, supplied ?? NeutralModule), (inner, module));
            var run = await KatLangEngine.RunAsync(program, served.Options(AsyncTwin(force)));
            if (supplied is null)
            {
                Assert.Equal(Reports(parsed.Diagnostics), Reports(Assert.IsType<RunResult.ParseFailure>(run).Errors));
                Assert.Empty(served.Fetches);
                continue;
            }

            Assert.Equal(fetches.ToDictionary(static url => url, static _ => 1), served.Fetches);
            if (call == 2 && supplied == "public unrelated = 1")
            {
                var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal((KatLangErrorCode.UndeclaredIdentifier, misses ? new SourceSpan(11, 13, 11, 16) : new SourceSpan(11, 19, 11, 22)), (refusal.Code, refusal.Span));
            }
            else if (call == 2 && misses)
                Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors).Code);
            else
                Assert.Equal(call == 0 ? "42" : "7", Assert.IsType<RunResult.Success>(run).ToDisplayString());
        }
    }

    /// <summary>
    /// ONE WALK FINDS EVERY NAME'S FIRST CERTAIN USE. The row reads many names, each first through an edge and then on its own. The edge's
    /// receiver is the load value, or a long chain that ends at a number, at the load value or at its own first link. Another entry may
    /// read the load value. Twice as many names over a chain twice as long take at most twice the work.
    /// </summary>
    [Theory]
    [InlineData("T", "5", ", T", false)]
    [InlineData("R1", "5", "", true)]
    [InlineData("R1", "5", ", T", true)]
    [InlineData("R1", "T", ", T", false)]
    [InlineData("R1", "R1", ", T", true)]
    public async Task ManyNamesOverOneReceiver_TakeLinearWork(string receiver, string end, string entry, bool certain)
    {
        async Task<long> Work(int n)
        {
            var links = string.Concat(Enumerable.Range(1, n - 1).Select(static i => $"R{i} = R{i + 1}\n"));
            var row = string.Join(", ", Enumerable.Range(1, n).Select(i => $"{receiver}.foo{i}").Concat(Enumerable.Range(1, n).Select(static i => $"foo{i}")));
            var observations = new FrontEndTraversalObservations();
            var fetched = new List<string>();
            var parsed = await FrontEndPipeline.ProcessAsync($"H(0) = []\nH(n) = {{\nT = load('{ModuleUrl}')\n{links}R{n} = {end}\n[{row}{entry}]\n}}\nH(0)", Serving(fetched), comparisonObservations: null, observations);
            Assert.Equal(Enumerable.Range(1, n).Select(static i => $"foo{i}"), parsed.Diagnostics.Select(static d => d.Message.Split('\'')[1]));
            Assert.All(parsed.Diagnostics, d => Assert.Equal(certain, Use(d).EndsWith(" on " + receiver, StringComparison.Ordinal)));
            Assert.Empty(fetched);
            return observations.DetectorCollectExpansions + observations.DetectorSpanSearchExpansions + observations.StaticQueryReads;
        }

        var (small, large) = (await Work(40), await Work(80));
        Assert.InRange(large, small, 2 * small);
    }

    /// <summary>
    /// A LOADING CLAUSE IN A MODULE THE PROGRAM LOADS is judged before its selection too, at the program's import site
    /// (module text has no positions of its own), as its eager twin is. A use needs no position to be judged:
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

    /// <summary>
    /// THE SAME RULE HOLDS IN IMPORTED TEXT: a name a list around the closed body may gain waits for the clause's selection,
    /// and one no list can gain is refused before it, both at the program's import site. So does a name two written providers
    /// supply, and the reason a marker on an opened name is refused.
    /// </summary>
    [Theory]
    [InlineData("foo", DiagnosticCode.UndeclaredIdentifier)]
    [InlineData("A.foo", DiagnosticCode.UndeclaredIdentifier)]
    [InlineData("{\n            open { public foo = 2 }, { public foo = 3 }\n            foo\n        }", DiagnosticCode.AmbiguousOpen)]
    [InlineData("{\n            open { public foo = 2 }, { public foo = 3 }\n            A.foo\n        }", DiagnosticCode.AmbiguousOpen)]
    [InlineData("{\n            open { public foo = 2 }\n            ~foo\n        }", DiagnosticCode.InvalidGraceMarker)]
    [InlineData("{\n            open { public foo = 2 }, '" + InferenceUrl + "'\n            ~foo\n        }", DiagnosticCode.InvalidGraceMarker)]
    public async Task ANameOfALoadingClauseInALoadedModule_WaitsOnlyForAnInferenceItsModuleCanMove(string row, DiagnosticCode code)
    {
        const string outer = "https://mods.test/outer.kat";
        string Module(string receiver) => "open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\npublic F(0) = 42\npublic F(n) = {\n    A = x\n    Outer = {\n        Y = {\n            open '"
            + InferenceUrl + "'\n            public X = k\n            0\n        }\n        G() = " + row + "\n        G() + " + receiver + ".foo + Y\n    }\n    n\n}";
        var site = new SourceSpan(1, 6, 1, 6 + outer.Length + 2);
        var marked = code == DiagnosticCode.InvalidGraceMarker;
        foreach (var (call, module, value) in new[] { (0, "public k = 5", "42"), (0, NeutralModule, "42"), (1, "public k = 5", marked ? null : "1"), (1, NeutralModule, null) })
        {
            var program = $"open '{outer}'\nF({call})";
            var served = new ModuleRouteAgreement.Modules((outer, Module("Y.X")), (InferenceUrl, module));
            Assert.Empty((await Parser.ParseAsync(program, served.Options())).Diagnostics);
            Assert.Equal([outer], served.Fetches.Keys);
            served.Fetches.Clear();
            var run = await KatLangEngine.RunAsync(program, served.Options());
            Assert.Equal(call == 0 ? [outer] : [outer, InferenceUrl], served.Fetches.Keys);
            if (value is not null)
                Assert.Equal(value, Assert.IsType<RunResult.Success>(run).ToDisplayString());
            else
            {
                var refusal = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
                Assert.Equal((Enum.Parse<KatLangErrorCode>(code.ToString()), site), (refusal.Code, refusal.Span));
                Assert.Contains(marked ? $"'foo' because {(module == NeutralModule ? AnOpenedProperty : AnEnclosingParameter)}. " : "'foo'", refusal.Message, StringComparison.Ordinal);
            }

            var kept = new ModuleRouteAgreement.Modules((outer, Module("k")), (InferenceUrl, module));
            var error = Assert.Single((await Parser.ParseAsync(program, kept.Options())).Diagnostics);
            Assert.Equal((code, site), (error.Code, error.Span));
            Assert.Equal([outer], kept.Fetches.Keys);
        }
    }

    /// <summary>
    /// THE WORK OF THE DECISION IS LINEAR. Many edges share one chain of references, and many closed bodies miss one name
    /// under one list: each reference is followed once and each list is asked about a name once, so the program twice as large
    /// reads at most twice as many facts. Nothing is fetched. The bodies miss the name, read it from two providers, or mark it,
    /// also beside a module, where the supply that lasts is <c>U</c> or stands at the end of the whole chain.
    /// </summary>
    [Theory]
    [InlineData(false, DiagnosticCode.UndeclaredIdentifier, "foo")]
    [InlineData(true, DiagnosticCode.UndeclaredIdentifier, "foo")]
    [InlineData(false, DiagnosticCode.AmbiguousOpen, "{ open U, V\nfoo }")]
    [InlineData(true, DiagnosticCode.AmbiguousOpen, "{ open U, V\nfoo }")]
    [InlineData(false, DiagnosticCode.InvalidGraceMarker, "{ open U\n~foo }")]
    [InlineData(true, DiagnosticCode.InvalidGraceMarker, "{ open U\n~foo }")]
    [InlineData(false, DiagnosticCode.InvalidGraceMarker, "{ open U, '" + ModuleUrl + "'\n~foo }")]
    [InlineData(true, DiagnosticCode.InvalidGraceMarker, "{ open U, '" + ModuleUrl + "'\n~foo }")]
    [InlineData(false, DiagnosticCode.InvalidGraceMarker, "{ open R1, '" + ModuleUrl + "'\n~foo }")]
    [InlineData(true, DiagnosticCode.InvalidGraceMarker, "{ open R1, '" + ModuleUrl + "'\n~foo }")]
    public async Task ManyEdgesOverOneChainOfReferences_TakeLinearWork(bool manyBodies, DiagnosticCode code, string body)
    {
        async Task<long> Reads(int n)
        {
            var links = string.Concat(Enumerable.Range(1, n - 1).Select(static i => $"R{i} = R{i + 1}\n"));
            var bodies = string.Concat(Enumerable.Range(1, manyBodies ? n : 1).Select(i => $"G{i}() = {body}\n"));
            var edges = string.Concat(Enumerable.Range(1, n).Select(static i => $"R{i}.foo\n"));
            var program = $"P = {{ public k = {{ public foo = 1 }} }}\nU = {{ public foo = 2 }}\nV = {{ public foo = 3 }}\nH(0) = 42\nH(n) = {{\nOuter = {{\nY = {{ open '{ModuleUrl}'\npublic X = 1\n0 }}\n{links}R{n} = P.k\n{bodies}{edges}Y.X\n}}\nn\n}}\nH(0)";
            var fetched = new List<string>();
            var observations = new FrontEndTraversalObservations();
            var parsed = await FrontEndPipeline.ProcessAsync(program, Serving(fetched), comparisonObservations: null, observations);
            Assert.Equal(Enumerable.Repeat(code, manyBodies ? n : 1), parsed.Diagnostics.Select(static d => d.Code));
            Assert.Empty(fetched);
            return observations.StaticQueryReads;
        }

        var (small, large) = (await Reads(40), await Reads(80));
        Assert.InRange(large, small, 2 * small);
    }
}
