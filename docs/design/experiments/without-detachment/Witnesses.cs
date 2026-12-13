namespace KatLang.Tests;

/// <summary>
/// THE NEW WITNESSES of the without-detachment comparison (December 2026): programs built to break the candidate rule's
/// key soundness (claim C1 of <c>docs/design/evaluation-without-detachment-model-2026-12.md</c>) and the misclassification
/// shapes of claim C5. Copied into a scratch copy of <c>KatLang.Tests</c> by <c>reproduce.ps1</c>; never built in the
/// repository. The survey samples long permutations. The counterexample replay checks both reader orders.
/// </summary>
internal static class WithoutDetachmentWitnesses
{
    /// <summary>
    /// One witness: a source and how its tree is built (default: the clean front end), or a host-built tree. <c>Kind</c>
    /// says what the tree is (B1 (ii) measurement, 2026-12-13): <c>source</c> (the front end's tree of the source, modules
    /// included), <c>forced</c> (that tree with an exposure flag forced) or <c>host</c> (a tree no front end produced).
    /// </summary>
    internal sealed record Witness(string Group, string Id, string Note, string Source,
        Func<string, Task<Expr>>? Build = null, Func<Expr>? Tree = null, string Kind = "source");

    private const string Mods = "https://mods.test/";

    private static Func<string, Task<Expr>> Forced(params string[] paths)
        => source => Task.FromResult(DetachedExportedEvaluationTests.MisExposed(source, paths));

    private static Task<Expr> Host(string source)
        => Task.FromResult<Expr>(new Expr.AlgorithmExpr(DetachedExportedEvaluationTests.HostTree(source)));

    private static Func<string, Task<Expr>> WithModules(params (string Url, string Source)[] modules)
        => async source =>
        {
            var server = new ModuleRouteAgreement.Modules(modules);
            return new Expr.AlgorithmExpr((await SourceProvenance.ParseValidAsync(source, server.Options())).Root);
        };

    // ── C1: key soundness ───────────────────────────────────────────────────────────────────────────────

    /// <summary>A structural read <c>F.P</c> (run-scoped key) beside reads inside two invocations (one key each).</summary>
    private const string StructuralAndInvocations = """
        Cap(meta r) = r
        F(y) = {
          P = X.Algorithm(0) + 0
          Sel(k) = {
            Q = y + 1
            Get(j) = Q + j
            if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          }
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        C = F(5).Algorithm
        X = B(0)
        B(1), C(1), F.P, X.Algorithm(0)

        """;

    /// <summary>NESTED OWNERS: the exported <c>Q</c> of <c>G</c> (keyed by each call of G) reaches the input of F(1).</summary>
    private const string NestedOwners = """
        Cap(meta r) = r
        F(y) = {
          G(z) = {
            Q = X.Algorithm(5) + 0
            Sel2(k) = if(k == 1, Q, z)
            Cap(Sel2(0))
          }
          Get(j) = y + j
          Sel(k) = if(k == 0, Cap(Get(0)), G(k).Algorithm(1))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        D = F(10).Algorithm
        X = B(0)
        B(1), B(2), D(1), D(2), F.G(3).Algorithm(1)

        """;

    /// <summary>RETURNED CALLABLES OF ANOTHER INVOCATION: P of every invocation calls the Get of F(2).</summary>
    private const string OtherInvocation = """
        Cap(meta r) = r
        F(y) = {
          P = W.Algorithm(0) + 0
          Get(j) = y + j
          Sel(k) = if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B1 = F(1).Algorithm
        B2 = F(2).Algorithm
        W = B2(0)
        B1(1), B2(1), F.P, W.Algorithm(0)

        """;

    /// <summary>
    /// AN OPEN PROVIDER: the exported <c>A</c> reads <c>Q</c> through <c>open Lib</c>, and <c>Q</c> reaches the input of
    /// F(1) through the returned <c>Get</c>. (A runtime reference opened, <c>open L</c> over <c>L = y</c>, provides nothing:
    /// it is its own empty namespace, OD-C.)
    /// </summary>
    private const string OpenProvider = """
        Cap(meta r) = r
        F(y) = {
          open Lib
          Lib = { public Q = X.Algorithm(0) + 0 }
          A = Q + 0
          Get(j) = y + j
          Sel(k) = if(k == 0, Cap(Get(0)), if(k == 1, A, 7))
          Cap(Sel(0))
        }
        B1 = F(1).Algorithm
        B2 = F(2).Algorithm
        X = B1(0)

        """;

    /// <summary>A HELD MEMBER CALL of F(1), executed by the exported P of F(1) and of F(2).</summary>
    private const string HeldMemberCall = """
        Cap(meta r) = r
        Hold(meta c) = c
        F(y) = {
          Box = { public Mk(k) = y + k }
          P = H.Invoke() + 0
          Sel(k) = if(k == 0, Hold(Box.Mk(5)), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B1 = F(1).Algorithm
        B2 = F(2).Algorithm
        H = B1(0)
        B1(1), B2(1), H.Invoke()

        """;

    /// <summary>PLANNED LOOPS: an exported property of each call made by a round (one tick per call).</summary>
    private const string LoopCalls = """
        F(y) = {
          P = tick() * 0 + 7
          P + y
        }
        Step(a, n) = { a + F(n), n + 1 }
        Step(0, 1).repeat(4), tick()

        """;

    /// <summary>PLANNED LOOPS: an exported temp of the step itself (one tick per round).</summary>
    private const string LoopTemp = """
        Step(a, n) = {
          T = tick() * 0 + 2
          a + T, n + 1
        }
        Step(0, 0).repeat(3), tick()

        """;

    /// <summary>PLANNED LOOPS: the Option K case read by every round.</summary>
    private const string LoopOptionK = """
        Cap(meta r) = r
        F(y) = {
          G(k) = if(k == 0, y, P)
          P = B(0) + 0
          Cap(G(0))
        }
        B = F(1).Algorithm
        Step(a, n) = { a + B(1), n + 1 }
        Step(0, 0).repeat(3), B(1)

        """;

    /// <summary>A DEFERRED BRANCH: an exported T declared in a load-bearing clause, read through two invocations of G.</summary>
    private const string DeferredBranch = """
        Cap(meta r) = r
        G(y) = {
          F(0) = 0
          F(n) = {
            open 'https://mods.test/u.kat'
            T = Inc(X) + 0
            T + n
          }
          R = F(1) + 0
          Sel(k) = if(k == 1, R, y)
          Cap(Sel(0))
        }
        B1 = G(1).Algorithm
        B2 = G(2).Algorithm
        B1(1), B2(1), G.R, B1(5)

        """;

    /// <summary>A LOADED MODULE: an exported member of each call of the module's G, over the module's run-scoped T.</summary>
    private const string LoadedModule = """
        L = load('https://mods.test/lib.kat')
        F(y) = L.G(y) + L.T
        F(1), F(2), L.T, L.G(3)

        """;

    private const string LibModule = """
        public T = tick()
        public G(z) = {
          public Q = T * 10
          Q + z
        }

        """;

    internal static IEnumerable<Witness> KeySoundness()
    {
        yield return new("C1", "C1-structural", "F.P and P of F(1) and F(5) call the Get of F(1)'s Sel(0)", StructuralAndInvocations);
        yield return new("C1", "C1-nested", "the exported Q of each call of G reaches the input of F(1)", NestedOwners);
        yield return new("C1", "C1-other-invocation", "P of every invocation calls the Get of F(2)", OtherInvocation);
        yield return new("C1", "C1-open", "an open-provided Q read by A of F(1) and F(2)", OpenProvider + "B1(1), B2(1), X.Algorithm(0)\n");
        yield return new("C1", "C1-open-outside", "the same A read from outside every call", OpenProvider + "B1(1), F.A\n");
        yield return new("C1", "C1-held", "a held Box.Mk(5) of F(1) executed by P of F(1) and F(2)", HeldMemberCall);
        yield return new("C1", "C1-loop-calls", "an exported P of each call a round makes", LoopCalls);
        yield return new("C1", "C1-loop-temp", "an exported temp of the step", LoopTemp);
        yield return new("C1", "C1-loop-optionk", "Option K's case read by every round", LoopOptionK);
        yield return new("C1", "C1-deferred", "an exported T of a load-bearing clause", DeferredBranch,
            WithModules((Mods + "u.kat", "public X = 3\npublic Inc(v) = v + 1\n")));
        yield return new("C1", "C1-module", "an exported member of each call of a module's G", LoadedModule,
            WithModules((Mods + "lib.kat", LibModule)));
    }

    // ── C5: misclassification ───────────────────────────────────────────────────────────────────────────

    /// <summary>The audit's inline-block head (2026-11-14): <c>A</c> reads <c>y</c> through <c>{ … }.Sub.Q</c>.</summary>
    private const string InlineBlockHead = """
        F(y) = {
          A = { Sub = { Q = y + 1 } }.Sub.Q + 0
          A
        }

        """;

    /// <summary>The audit's transparent-reference target path: <c>A = L.Q</c> over <c>L = Lib.Sub</c>.</summary>
    private const string ReferenceTargetPath = """
        F(y) = {
          Lib = { Sub = { Q = y + 1 } }
          L = Lib.Sub
          A = L.Q + 0
          A
        }

        """;

    /// <summary>The audit's deferred-branch forwarding, eager twin: the holder declared at the root and opened in the branch.</summary>
    private const string ForwardingEagerTwin = """
        U = {
          public X = y * 10
        }
        G(y) = {
          F(0) = 0
          F(n) = {
            open U
            X
          }
          R = F(1)
          R
        }

        """;

    /// <summary>The audit's deferred-branch forwarding itself: the module, which forwards y, loaded in the branch.</summary>
    private const string ForwardingDeferred = """
        G(y) = {
          F(0) = 0
          F(n) = {
            open 'https://mods.test/x10.kat'
            X
          }
          R = F(1)
          R
        }
        G(1), G(2)

        """;

    /// <summary>
    /// A false flag that changes cache SHARING (an unactivated chain): <c>F.P</c> read by two calls of G. The input
    /// <c>y</c> is written in a branch never taken, inside a computation (a bare <c>y</c> argument would be transported,
    /// and refused, when the supply is formed).
    /// </summary>
    private const string SharingOnUnactivatedChain = """
        F(y) = {
          P = if(true, tick(), y + 0)
          P
        }
        G(k) = F.P + k

        """;

    internal static IEnumerable<Witness> Misclassification()
    {
        yield return new("C5", "C5-inline-head", "A forced exported, two invocations", InlineBlockHead + "F(1), F(2)\n", Forced("F.A"), Kind: "forced");
        yield return new("C5", "C5-inline-head-outside", "A forced exported, read from outside", InlineBlockHead + "F(1), F.A\n", Forced("F.A"), Kind: "forced");
        yield return new("C5", "C5-inline-head-correct", "control: the front end's classification", InlineBlockHead + "F(1), F(2)\n");
        yield return new("C5", "C5-reference-path", "A forced exported, two invocations", ReferenceTargetPath + "F(1), F(2)\n", Forced("F.A"), Kind: "forced");
        yield return new("C5", "C5-reference-path-outside", "A forced exported, read from outside", ReferenceTargetPath + "F(1), F.A\n", Forced("F.A"), Kind: "forced");
        yield return new("C5", "C5-reference-path-correct", "control: the front end's classification", ReferenceTargetPath + "F(1), F(2)\n");
        yield return new("C5", "C5-forwarding-eager", "R forced exported, two invocations", ForwardingEagerTwin + "G(1), G(2)\n", Forced("G.R"), Kind: "forced");
        yield return new("C5", "C5-forwarding-eager-outside", "R forced exported, read from outside", ForwardingEagerTwin + "G(1), G.R\n", Forced("G.R"), Kind: "forced");
        yield return new("C5", "C5-forwarding-eager-correct", "control: the front end's classification", ForwardingEagerTwin + "G(1), G(2)\n");
        yield return new("C5", "C5-forwarding-deferred", "the deferred route as the front end handles it today", ForwardingDeferred,
            WithModules((Mods + "x10.kat", "public X = y * 10\n")));
        yield return new("C5", "C5-sharing-forced", "P forced exported: one run-scoped entry", SharingOnUnactivatedChain + "G(1), G(2), tick()\n", Forced("F.P"), Kind: "forced");
        yield return new("C5", "C5-sharing-local", "P local-only (host tree): access refused before evaluation", SharingOnUnactivatedChain + "G(1), G(2), tick()\n", Host, Kind: "host");
        yield return new("C5", "C5-host-free-exported", "host-built: a free x read by an Exported P", "G(7), G(9) over P = x (Exported)",
            Tree: () => FreeParameterTree(PropertyExposure.Exported, invoke: false), Kind: "host");
        yield return new("C5", "C5-host-free-local", "control: the same P local-only on x (DetachedExportedEvaluationTests)",
            "G(7), G(9) over P = x (LocalOnly, requires x)", Tree: () => FreeParameterTree(PropertyExposure.LocalOnlyCapturedAncestorParameters, invoke: false), Kind: "host");
        yield return new("C5", "C5-host-free-invoked", "host-built: the Exported P invoked as P()", "G(7), G(9) over G(x) = P()",
            Tree: () => FreeParameterTree(PropertyExposure.Exported, invoke: true), Kind: "host");
        yield return new("C5", "C5-host-sharing-exported", "host-built: a ticking root T Exported, read by G(7), G(9)",
            "G(7), G(9), tick() over T = tick() (Exported)", Tree: () => TickingRootTree(PropertyExposure.Exported), Kind: "host");
        yield return new("C5", "C5-host-sharing-local", "host-built: the same T local-only", "G(7), G(9), tick() over T = tick() (LocalOnly)",
            Tree: () => TickingRootTree(PropertyExposure.LocalOnlyCapturedAncestorParameters), Kind: "host");
    }

    /// <summary>
    /// The host-built free-parameter tree of <c>DetachedExportedEvaluationTests.FreeParameter_WithNoLexicalOwner_…</c>: a
    /// property <c>P = x</c> (or a reader <c>G(x) = P()</c>) on a root level that names no parameter, read by <c>G(7)</c>
    /// and <c>G(9)</c>, with the given exposure flag.
    /// </summary>
    internal static Expr FreeParameterTree(PropertyExposure exposure, bool invoke, bool reverse = false)
    {
        var member = new Property("P", new Algorithm.User(null, [], [], [], new OutputBundle([new Expr.Param("x")])),
            IsPublic: false, exposure) { RequiredAncestorParameters = exposure == PropertyExposure.Exported ? [] : ["x"] };
        Expr read = invoke ? new Expr.Call(new Expr.Resolve("P"), new OutputBundle([])) : new Expr.Resolve("P");
        var reader = new Property("G", new Algorithm.User(null, [new CaptureParameterPattern("x")], [], [],
            new OutputBundle([read])), IsPublic: true);
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [member, reader],
            new OutputBundle([
                new Expr.Call(new Expr.Resolve("G"), new OutputBundle([new Expr.Num(reverse ? 9 : 7)])),
                new Expr.Call(new Expr.Resolve("G"), new OutputBundle([new Expr.Num(reverse ? 7 : 9)])),
            ])));
    }

    /// <summary>A host-built root level with <c>T = tick()</c> under the given flag, read by <c>G(k) = T + k</c>.</summary>
    private static Expr TickingRootTree(PropertyExposure exposure)
    {
        var tick = new Expr.Call(new Expr.Resolve("tick"), new OutputBundle([]));
        var member = new Property("T", new Algorithm.User(null, [], [], [], new OutputBundle([tick])),
            IsPublic: false, exposure) { RequiredAncestorParameters = [] };
        var reader = new Property("G", new Algorithm.User(null, [new CaptureParameterPattern("k")], [], [],
            new OutputBundle([new Expr.Binary(BinaryOp.Add, new Expr.Resolve("T"), new Expr.Param("k"))])), IsPublic: true);
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [member, reader],
            new OutputBundle([
                new Expr.Call(new Expr.Resolve("G"), new OutputBundle([new Expr.Num(7)])),
                new Expr.Call(new Expr.Resolve("G"), new OutputBundle([new Expr.Num(9)])),
                new Expr.Call(new Expr.Resolve("tick"), new OutputBundle([])),
            ])));
    }
}
