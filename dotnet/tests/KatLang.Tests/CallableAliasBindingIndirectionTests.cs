using KatLang.Evaluation;
using KatLang.Semantics;
using Xunit.Abstractions;

namespace KatLang.Tests;

/// <summary>
/// CALLABLE ALIASES ARE BINDING INDIRECTION (FWD-02; decided October 1 2026; M4★ whole-algorithm
/// transport, ALIAS-UNIFY-1, October 2026). A non-root open body whose ONE written row is a reference to
/// an algorithm — at ANY arity since M4★ — is an ALIAS (<see cref="Algorithm.Alias"/>): unbraced, a
/// TRANSPARENT REFERENCE whose structure, members, open provider, invocation and bare VALUE are its
/// target's; braced, a STRUCTURAL FORWARDING CARRIER that keeps its own members and forwards explicit
/// invocation. The alias keeps its own BINDING — declaration, exposure, editor symbol — but owns NO
/// zero-argument cache entry (OD-E): a bare read is the terminal binding's read. Every CALLABLE use is the
/// target's own, resolved once in the alias's declaration scope. No wrapper, no copied signature, no
/// invocation.
///
/// <para>THE DIRECT-CALL ORACLE: for <c>A = F</c>, every invocation through <c>A</c> (and through
/// <c>B = A</c>, <c>C = B</c>) is the direct invocation of <c>F</c> with the same supply — the same value
/// or failure, the same host effects in the same order, on every execution route — up to the written
/// name in its frames. Pinned below over EVERY builtin of the registry, the user callable shapes,
/// Math members (alias, canonical and opened spellings), host operations, opened and dotted members,
/// nameable and unnameable families. Then the key witnesses: callable identity, cache separation, the
/// zero-parameter boundary, roles (X-45), the narrowed Q-77, navigation and <c>open</c>, the target fixed
/// in the declaration scope, negative controls, recursion, resource accounting, diagnostics, the editor
/// model, long chains and host-built cycles.</para>
/// </summary>
public class CallableAliasBindingIndirectionTests(ITestOutputHelper output)
{
    private static Task<RepeatedNameConstraintTests.Observation> OnEveryRoute(string source, long? seed = null)
        => RepeatedNameConstraintTests.OnEveryRouteAsync(source, seed);

    private static async Task<string> Outcome(string source, long? seed = null)
        => RepeatedNameConstraintTests.Rendered(await OnEveryRoute(source, seed));

    /// <summary>The written callee names a chain uses, replaced by the target's name for the oracle.</summary>
    private static readonly string[] ChainNames = ["AliasThree", "AliasTwo", "AliasOne"];

    /// <summary>
    /// The alias outcome with each written alias name replaced by the name the direct call writes in
    /// the same message: a user or Math callee's signature is displayed under the WRITTEN callee name
    /// (`Callable `A(x)``), and a dotted target under its member name (`Callable `Round(value, digits)``).
    /// </summary>
    private static string AsDirect(string outcome, string target)
    {
        var written = target[(target.LastIndexOf('.') + 1)..];
        foreach (var name in ChainNames)
            outcome = outcome.Replace(name, written, StringComparison.Ordinal);
        return outcome;
    }

    /// <summary>
    /// THE DIRECT-CALL ORACLE over one supply: <c>A(supply)</c>, <c>B(supply)</c> and <c>C(supply)</c> through
    /// a three-link chain over <paramref name="target"/> each have <c>target(supply)</c>'s outcome and host
    /// log on every route, the written names aside.
    /// </summary>
    private static async Task AssertAliasIsTheDirectCall(string declarations, string target, string supply)
    {
        var chain = $"AliasOne = {target}\nAliasTwo = AliasOne\nAliasThree = AliasTwo\n";
        var direct = await Outcome($"{declarations}{target}({supply})");
        foreach (var alias in ChainNames)
        {
            var through = await Outcome($"{declarations}{chain}{alias}({supply})");
            Assert.True(
                direct == AsDirect(through, target),
                $"{alias}({supply}) through `{target}`\n  direct: {direct}\n  alias:  {through}\ndeclarations:\n{declarations}");
        }
    }

    // ── 1. Every builtin of the registry ─────────────────────────────────────────────────

    private const string Vocabulary =
        "Inc(x) = trace(x) + 1\nAcc(item, acc) = item + acc\nIsBig(x) = x > 1\nBad = trace(0) / 0\n"
        + "Step(s) = s + 1\nCont(s) = s + 1, s < 3\n";

    /// <summary>Supplies that exercise every builtin's adapter, laziness, callbacks, loops and failures.</summary>
    private static readonly string[] BuiltinSupplies =
    [
        "", "[3, 1, 2]", "[3, 1, 2], 2", "[3, 1, 2], 7", "[1, 2, 3], Inc", "[1, 2, 3], IsBig", "[1, 2], Acc, 0",
        "true, 1, Bad", "false, Bad, 2", "Step, 3, 0", "Cont, 0", "1, 4", "[], Bad", "[[1, 2], 3]", "Bad", "(1, 2)*",
        "[[1], [1, 2]], count",
    ];

    public static TheoryData<string> EveryBuiltin()
    {
        var data = new TheoryData<string>();
        foreach (var builtin in Enum.GetValues<BuiltinId>())
            data.Add(builtin.ToString());
        return data;
    }

    [Theory]
    [MemberData(nameof(EveryBuiltin))]
    public async Task EveryBuiltin_ThroughAnAliasChain_IsTheBuiltinItself(string builtin)
    {
        Assert.Equal(22, Enum.GetValues<BuiltinId>().Length);
        foreach (var supply in BuiltinSupplies)
            await AssertAliasIsTheDirectCall(Vocabulary, builtin, supply);
    }

    /// <summary>The §33 witnesses, pinned verbatim.</summary>
    [Theory]
    [InlineData("C = count\nC([1, 2, 3])", "ok 3")]
    [InlineData("I = if\nI(true, 1, 1 / 0)", "ok 1")]
    [InlineData("Bad(x) = trace(x) / 0\nM = map\nM([], Bad)", "ok L[]")]
    [InlineData("Inc(x) = x + 1\nR = repeat\nR(Inc)",
        "err ArityMismatch: Callable `repeat(meta step, count)` expects 2 arguments, but was called with 1 argument.")]
    [InlineData("Fact(0) = 1\nFact(n) = n * Fact(n - 1)\nF = Fact\nF(1, 2)",
        "err ArityMismatch: Property 'F' expects 1 parameter, but was called with 2 arguments.")]
    [InlineData("Inc(x) = x + 1\nA = abs\nK = A(Inc)\nK(-5)", "ok 4")]
    [InlineData("C = count\nW(collection) = C\nW([1, 2])", "ok 2")]
    [InlineData("C = count\nK = C + 1\nK([1, 2])", "ok 3")]
    [InlineData("S(1) = 1\nS(-1) = -1\nSA = S\nSA(-1), SA(1)", "ok S[-1, 1]")]
    public async Task KeyRegressionWitnesses(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Theory]
    // OD-E (M4★): every link of the chain reads the ONE entry of the opened member it denotes.
    [InlineData("open Lib\nLib = {\n    public Only(*xs) = tock()\n}\nA = Only\nB = A\nC = B\nC, Lib.Only, A, B, C",
        "ok S[1, 1, 1, 1, 1] [tock#1]")]
    [InlineData("F = y + 1\nLib = {\n    public A = F\n}\nG = {\n    W(x) = Lib.A\n    W(1) + y\n}\nG(10)", "ok 21")]
    [InlineData("I = if\nB = I\nApply(f) = f(true, trace(1), trace(2) / 0)\nApply(B)", "ok 1 [trace(1)]")]
    [InlineData("Inc(x) = trace(x) + 1\nR = repeat\nB = R\nApply(f) = f(Inc(0), 3)\nApply(B)", "ok 3 [trace(0),trace(1),trace(2)]")]
    [InlineData("U((0, x)) = x\nU([x, 0]) = x\nA = U\nB = A\nmap([(0, 4), [5, 0]], B)", "ok L[4, 5]")]
    // NEED-04: the alias and its target are ONE callable identity, so they match by
    // identity without reading either value, and `f()` runs Only once (formerly both bare values
    // were demanded and disagreed: `[tock#1,tock#2]`).
    [InlineData("Only(*xs) = tock()\nA = Only\nP(f, f) = f()\nP(A, Only)", "ok 1 [tock#1]")]
    // M4★: the carrier A keeps its own M; the reference B and the passed A are the carrier's structure.
    [InlineData("F(x) = {\n    M = 2\n    x\n}\nA = {\n    M = 1\n    F\n}\nB = A\nM(v) = 9\nNavigate(f) = f.M\nA.M, F.M, B.M, Navigate(A)", "ok S[1, 2, 1, 1]")]
    [InlineData("K = C + 1\nC = B\nB = A\nA = F\nF = Inc + 1\nInc(x) = x + 1\nK(3)", "ok 6")]
    [InlineData("C = count\nC(trace(1) / 0, trace(2))",
        "err ArityMismatch: Callable `count(collection)` expects 1 argument, but was called with 2 arguments.")]
    public async Task HostileCompositionWitnesses(string source, string expected)
        => Assert.Equal(expected, await Outcome(source, seed: 7));

    // ── 2. User callables, Math members, host operations, members, families ─────────────────

    public static TheoryData<string, string, string> UserShapes => new()
    {
        // declarations, target, supplies (separated by `|`)
        { "F(x) = trace(x) * 10\n", "F", "7|7, 8||(1, 2)|[1, 2]" },
        { "F(x, y) = x - y\n", "F", "10, 3|10|(10, 3)|10, 3, 1" },
        { "F(*xs) = xs\n", "F", "|1|1, 2|(1, 2)|[1, 2]*|()" },
        { "F(a, *m, z) = [a, m, z]\n", "F", "1, 2|1, 2, 3, 4|1|" },
        { "F((a, b)) = a + b\n", "F", "(2, 3)|[2, 3]|2, 3|" },
        { "F([a, *r]) = [a, r]\n", "F", "[1, 2, 3]|[1]|[]|1" },
        { "F(([a, b], c)) = a + b + c\n", "F", "([1, 2], 3)|((1, 2), 3)" },
        { "Bad = trace(0) / 0\nF(x, x) = x\n", "F", "7, 7|7, 8|Bad, 7|7, Bad" },
        { "F((), []) = 1\n", "F", "(), []|[], ()|" },
        { "F = x * y + z\n", "F", "1, 2, 3|1, 2" },
        { "G(x) = trace(x) + 1\nF = G * 2\n", "F", "5|" },
        { "Inc(x) = x + 1\nF(f, v) = f(v)\n", "F", "Inc, 4|4, Inc" },
        { "F(n) = if(n == 0, 0, n + F(n - 1))\n", "F", "4|0" },
        { "F(x) = trace(x) + trace(x + 1)\n", "F", "3" },
        { "Fact(0) = 1\nFact(n) = n * Fact(n - 1)\n", "Fact", "4|0|1, 2|" },
        { "S(1) = 1\nS(-1) = -1\n", "S", "1|-1|0|" },
        { "", "trace", "5||5, 6" },
        { "", "sin", "0||0, 1" },
        { "", "Math.Sin", "0|" },
        { "", "Math.Round", "2.567, 1|2.5" },
        { "", "atan2", "1, 2" },
        { "Lib = {\n    public F(x) = x + 1\n}\n", "Lib.F", "5||5, 6" },
        { "Lib = {\n    public Inner = {\n        public F(x) = x * 3\n    }\n}\n", "Lib.Inner.F", "5" },
        { "open Lib\nLib = {\n    public F(x) = x + 1\n}\n", "F", "5|" },
        { "open Math\n", "Sin", "0" },
    };

    [Theory]
    [MemberData(nameof(UserShapes))]
    public async Task EveryCallableShape_ThroughAnAliasChain_IsTheDirectCall(string declarations, string target, string supplies)
    {
        foreach (var supply in supplies.Split('|'))
            await AssertAliasIsTheDirectCall(declarations, target, supply);
    }

    [Fact]
    public async Task LoadedModuleMember_IsAliasedLikeADocumentCallable()
    {
        static RunOptions Serving(string module) => new() { DownloadCode = (_, _) => ValueTask.FromResult(module) };
        const string Module = "public F(x) = x * 3\npublic A = F\npublic Fam(0) = 0\npublic Fam(n) = n + 1";
        const string Document = "M = load('https://katlang.org/aliases/module.kat')\nB = M.F\nC = M.A\nD = M.Fam\nB(2), C(3), M.A(4), D(0), D(5)";
        var result = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Document, Serving(Module)));
        Assert.Equal([6m, 9m, 12m, 0m, 6m], result.HostAtoms());
    }

    // ── 3. Callable identity, caching and the zero-parameter boundary ────────────────────────

    [Theory]
    [InlineData("P(f, f) = f(7)\nOnly(*xs) = 0\nA = Only\nP(A, Only)", "ok 0")]
    [InlineData("P(f, f) = f(7)\nOnly(*xs) = 0\nA = Only\nB = A\nP(B, Only), P(Only, B), P(A, B)", "ok S[0, 0, 0]")]
    [InlineData("P(f, f) = f(1)\nP(count, C)\nC = count", "ok 1")]
    public async Task CallableIdentity_IsTheTargets(string source, string expected)
    {
        // The last row: a bare `count` passed as an argument and `C`, an alias, are both count's
        // callable — ONE identity, so they match by identity without demanding count's value (a
        // value-less builtin) and `f(1)` is count(1). (Until NEED-04's identity rule of October 2026 the two
        // value demands were made first and the binding failed.)
        Assert.Equal(expected, await Outcome(source));
    }

    [Theory]
    // OD-E (M4★): an alias owns no entry — a bare read of it is its TARGET's bare read (formerly each
    // alias binding had its own entry: S[1, 2, 1] and S[1, 2, 1, 3]).
    [InlineData("Only(*xs) = tock()\nA = Only\nA, Only, A", "ok S[1, 1, 1] [tock#1]")]
    // An explicit call is fresh; CACHE-PUB-1: on an EMPTY entry it establishes the TARGET's entry, which
    // the bare reads reuse.
    [InlineData("Only(*xs) = tock()\nA = Only\nA(), A, A", "ok S[1, 1, 1] [tock#1]")]
    [InlineData("Only(*xs) = tock()\nA = Only\nA, A(), A", "ok S[1, 2, 1] [tock#1,tock#2]")]
    // Every link of a chain reads the terminal binding.
    [InlineData("Only(*xs) = tock()\nA = Only\nB = A\nB, A, B, Only", "ok S[1, 1, 1, 1] [tock#1]")]
    // A ZERO-PARAMETER target is aliased the same way (M4★): one entry, Z's.
    [InlineData("Z = tock()\nA = Z\nA, Z, A", "ok S[1, 1, 1] [tock#1]")]
    [InlineData("Z = tock()\nA = Z\nB = A\nB, A, Z", "ok S[1, 1, 1] [tock#1]")]
    [InlineData("Z = tock()\nA = Z\nA(), A, Z(), Z", "ok S[1, 1, 2, 1] [tock#1,tock#2]")]
    public async Task Caching_FollowsTheTerminalBinding_NeverTheAlias(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Fact]
    public void ZeroParameterAndCollectorOnlyTargets_AreBothTransparentReferences()
    {
        var root = SourceProvenance.ParseValid("Z = 3\nOnly(*xs) = 0\nA = Z\nB = Only\nC = { Z }\n0").Root;
        Algorithm.Alias Alias(string name) => Assert.IsType<Algorithm.Alias>(root.Properties.Single(p => p.Name == name).Value);
        Assert.Equal("Z", Assert.IsType<Expr.Resolve>(Alias("A").Target).Name);
        Assert.True(Alias("A").IsReference);
        Assert.Equal("Only", Assert.IsType<Expr.Resolve>(Alias("B").Target).Name);
        Assert.True(Alias("B").IsReference);
        // The written braces make a structural forwarding carrier.
        Assert.False(Alias("C").IsReference);
    }

    [Fact]
    public async Task Randomness_DrawsFollowTheCallAndTheBinding()
    {
        // `random(start, end)` is a parameterized Math member: `R = random` is an alias, and every CALL
        // through it draws afresh, exactly as a direct call does.
        Assert.Equal("ok S[false, false]", await Outcome("R = random\nR(0, 1) == R(0, 1), random(0, 1) == random(0, 1)", seed: 7));
        // A collector-only random wrapper behind an alias: its BARE reads are the target's one cached
        // read (OD-E, M4★; formerly one draw for B and another for A: S[true, false, true]).
        Assert.Equal("ok S[true, true, true]", await Outcome("A(*xs) = random(0, 1)\nB = A\n(B == B), (B == A), (A == A)", seed: 7));
    }

    // ── 4. Roles, lifting and forwarding read the normalized target ──────────────────────────

    [Theory]
    // X-45: an argument of a call through an alias takes the TARGET's role.
    [InlineData("Inc(x) = x + 1\nA = abs\nK = A(Inc)\nK(-5)", "ok 4")]
    [InlineData("Inc(x) = x + 1\nA = Math.Abs\nB = A\nK = B(Inc)\nK(-5)", "ok 4")]
    [InlineData("Inc(x) = x + 1\nI = if\nK = I(c, Inc, 0)\nK(true, 4)", "ok 5")]
    [InlineData("Pair(x) = x, x\nC = count\nK = C(Pair)\nK(1)", "ok 2")]
    // A callback slot keeps the callable: through an alias of map, Inc is called per element.
    [InlineData("Inc(x) = x + 1\nM = map\nK = M([1, 2], Inc)\nK", "ok L[2, 3]")]
    // A user callee's argument stays neutral through an alias of it.
    [InlineData("Inc(x) = x + 1\nApply(f) = f(10)\nA = Apply\nA(Inc)", "ok 11")]
    // Formula lifting through an alias chain reads the target's lifting signature.
    [InlineData("C = count\nB = C\nK = B + 1\nK([1, 2, 3])", "ok 4")]
    [InlineData("F(x, y) = x * y\nA = F\nK = A * 2\nK(3, 4)", "ok 24")]
    // Bare forwarding through an alias chain reads the target's contract.
    [InlineData("C = count\nB = C\nW(collection) = B\nW([1, 2])", "ok 2")]
    [InlineData("F(x) = x + 1\nA = F\nW(x) = A\nW(4)", "ok 5")]
    public async Task RolesLiftingAndForwarding_ReadTheNormalizedTarget(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Theory]
    [InlineData("Apply(f) = f(-5)\nApply({ abs })", "ok 5")]
    [InlineData("Apply(f) = f([1, 2])\nApply({ count })", "ok 2")]
    [InlineData("Apply(f) = f(true, 1, 1 / 0)\nApply({ if })", "ok 1")]
    [InlineData("E(0) = 0\nE(n) = n\nApply(f) = f(2)\nApply({ E })", "ok 2")]
    public async Task InlineAliasesOnTheCallableChannel_AreTargets(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    /// <summary>
    /// X-45's closed-list half under Model C (Q-15): under a closed list that cannot supply Inc's
    /// <c>y</c>, a call through an alias of a Math member is the same run-time demand the direct
    /// spelling is — the same <c>ArityMismatch</c> payload — through a chain, the canonical member, a
    /// dotted alias member and the must-selected dot fallback <c>Inc.A</c>. (Until Q-15 was decided,
    /// 2026-10-02, both spellings were the same front-end diagnostic.)
    /// </summary>
    [Theory]
    [InlineData("A = abs\nK(z) = A(Inc)", "K(z) = abs(Inc)")]
    [InlineData("A = abs\nB = A\nK(z) = B(Inc)", "K(z) = abs(Inc)")]
    [InlineData("A = abs\nB = A\nC = B\nK(z) = C(Inc)", "K(z) = abs(Inc)")]
    [InlineData("A = Math.Abs\nK(z) = A(Inc)", "K(z) = Math.Abs(Inc)")]
    [InlineData("A = abs\nK(z) = Inc.A", "K(z) = Inc.abs")]
    [InlineData("Lib = {\n    public A = abs\n}\nK(z) = Lib.A(Inc)", "K(z) = abs(Inc)")]
    [InlineData("A = abs\nK(z) = A(Inc + 0)", "K(z) = abs(Inc + 0)")]
    [InlineData("open Math\nA = Abs\nK(z) = A(Inc)", "open Math\nK(z) = Abs(Inc)")]
    [InlineData("open Math\nA = Abs\nB = A\nC = B\nK(z) = C(Inc)", "open Math\nK(z) = Abs(Inc)")]
    [InlineData("Lib = {\n    public Inner = {\n        public A = Math.Abs\n        public B = A\n        public C = B\n    }\n}\nK(z) = Lib.Inner.C(Inc)", "K(z) = Math.Abs(Inc)")]
    [InlineData("K(z) = C(Inc)\nC = B\nB = A\nA = abs", "K(z) = abs(Inc)")]
    public void ClosedListValueDemand_FollowsTheAliasTargetAtRuntime(string throughAlias, string direct)
    {
        static EvalError Demand(string program)
        {
            var open = program.StartsWith("open ", StringComparison.Ordinal) ? program[..(program.IndexOf('\n') + 1)] : "";
            var source = open + "Inc(y) = y + 1\n" + program[open.Length..] + "\nK(1)";
            var root = SourceProvenance.ParseValid(source).Root;
            var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
            Assert.True(result.IsError);
            return EvaluatorTestSupport.Innermost(result.Error);
        }
        var expected = Assert.IsType<EvalError.ArityMismatch>(Demand(direct));
        var actual = Assert.IsType<EvalError.ArityMismatch>(Demand(throughAlias));
        Assert.Equal((1, 0), (expected.Expected, expected.Actual));
        Assert.Equal((expected.Expected, expected.Actual), (actual.Expected, actual.Actual));
    }

    /// <summary>
    /// The negative controls: a host operation's arguments are values but never strict, and a user
    /// callee's argument is neutral — through an alias, as directly, a closed list that cannot supply
    /// Inc's <c>y</c> parses and fails at run time with the target's own outcome.
    /// </summary>
    [Theory]
    [InlineData("", "trace")]
    [InlineData("F(x) = x\n", "F")]
    public async Task ClosedListWithoutAStrictTarget_KeepsTheDirectRunTimeOutcome(string declarations, string target)
    {
        var program = "Inc(y) = y + 1\n" + declarations;
        var direct = await Outcome(program + $"K(z) = {target}(Inc)\nK(1)");
        Assert.StartsWith("err ", direct);
        Assert.Equal(direct, AsDirect(await Outcome(program + $"AliasOne = {target}\nK(z) = AliasOne(Inc)\nK(1)"), target));
    }

    [Fact]
    public void UnnameableFamily_IsAliasable_ButNeitherLiftableNorForwardable()
    {
        const string Sign = "S(1) = 1\nS(-1) = -1\nSA = S\n";
        Assert.IsType<Algorithm.Alias>(SourceProvenance.ParseValid(Sign + "SA(1)").Root.Properties.Single(p => p.Name == "SA").Value);

        // A formula over the alias is the family's own UnliftableClauseFamily ...
        var lifting = Assert.Single(SourceProvenance.ExpectFrontEndError(Sign + "K = SA + 1\n0"));
        Assert.Equal(DiagnosticCode.UnliftableClauseFamily, lifting.Code);

        // ... and a CLOSED lone row is the narrowed Q-77 front-end error: positioned at the written
        // callee, naming it, explaining the missing parameter names, with no internal terminology.
        const string Closed = Sign + "W(x) = SA\n\nW(1)";
        var rejection = Assert.Single(SourceProvenance.ExpectFrontEndError(Closed));
        Assert.Equal(DiagnosticCode.UnforwardableCallable, rejection.Code);
        Assert.Equal(new SourcePosition(4, 8), Assert.NotNull(rejection.Span).Start);
        Assert.Contains("'SA'", rejection.Message, StringComparison.Ordinal);
        Assert.Contains("has no parameter names to forward by", rejection.Message, StringComparison.Ordinal);
        Assert.DoesNotContain("contract", rejection.Message, StringComparison.OrdinalIgnoreCase);
        Assert.DoesNotContain("lifting signature", rejection.Message, StringComparison.OrdinalIgnoreCase);
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Closed));
        Assert.Equal(KatLangErrorCode.UnforwardableCallable, Assert.Single(failure.Errors).Code);

        // The same through the family directly and through a chain.
        Assert.Equal(DiagnosticCode.UnforwardableCallable, Assert.Single(SourceProvenance.ExpectFrontEndError("S(1) = 1\nS(-1) = -1\nW(x) = S\n0")).Code);
        Assert.Equal(DiagnosticCode.UnforwardableCallable, Assert.Single(SourceProvenance.ExpectFrontEndError(Sign + "SB = SA\nW(x) = SB\n0")).Code);
        // A clause branch is a closed body too.
        Assert.Equal(DiagnosticCode.UnforwardableCallable, Assert.Single(SourceProvenance.ExpectFrontEndError(Sign + "W(0) = 0\nW(n) = SA\n0")).Code);
    }

    // ── 5. Navigation and open ───────────────────────────────────────────────────────────

    private const string LibWithMember = "Lib(x) = {\n    K = 5\n    x\n}\nA = Lib\nNavigate(f) = f.K\n";

    [Fact]
    public async Task WrittenMemberAccess_ThroughAReference_IsTheTargets_AndSoIsACallablePassedThroughOne()
    {
        Assert.Equal("ok 5", await Outcome(LibWithMember + "Lib.K"));
        Assert.Equal("ok 5", await Outcome(LibWithMember + "Navigate(Lib)"));
        Assert.Equal("ok 5", await Outcome(LibWithMember + "Navigate(A)"));
        // M4★ whole-algorithm transport: A's members are Lib's (formerly A declared no K, so the dot fell
        // back to a lexical K that nothing declares: UnresolvedImplicitParams).
        Assert.Equal("ok 5", await Outcome(LibWithMember + "A.K"));
    }

    [Theory]
    // M4★ OD-C: an open through a reference opens its TARGET, so it is refused by the target's own
    // provider rule (formerly every alias was refused as "a callable alias, not a namespace").
    [InlineData("Lib(x) = x\nA = Lib\nB = {\n    open A\n    1\n}\nB", "open providers must have an empty effective parameter list")]
    [InlineData("Lib = {\n    public F(x) = x\n}\nA = Lib.F\nB = {\n    open A\n    1\n}\nB", "open providers must have an empty effective parameter list")]
    [InlineData("Only(*xs) = 0\nA = Only\nB = {\n    open A\n    1\n}\nB", "open providers must have an empty effective parameter list")]
    [InlineData("C = count\nB = {\n    open C\n    1\n}\nB", "it is a builtin callable")]
    public void OpenThroughAReference_IsRefusedByTheTargetsProviderRule(string source, string reason)
    {
        var rejection = Assert.Single(SourceProvenance.ExpectFrontEndError(source), d => d.Code == DiagnosticCode.IllegalInOpen);
        Assert.Contains(reason, rejection.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Lib = {\n    public F(x) = x + 1\n}\nA = Lib.F\nA(1)")]
    [InlineData("open Lib\nLib = {\n    public F(x) = x + 1\n}\nA = F\nA(1)")]
    [InlineData("Lib = {\n    public F(x) = x + 1\n}\nOuter = {\n    open Lib\n    A = F\n    A(1)\n}\nOuter")]
    public async Task OpenedOrDottedSpellingOfTheTarget_ChangesNothing(string source)
        => Assert.Equal("ok 2", await Outcome(source));

    // ── 6. The target is fixed in the alias's declaration scope ─────────────────────────────

    [Theory]
    // A later nearer F never re-resolves the alias.
    [InlineData("F(x) = x + 1\nA = F\nOuter = {\n    F(x) = x * 100\n    A(5)\n}\nOuter", "ok 6")]
    // Nor does a parameter named F at the use site.
    [InlineData("F(x) = x + 1\nA = F\nG(F) = A(3)\nTen(x) = 10\nG(Ten)", "ok 4")]
    // An opened target stays the one the alias's scope selected.
    [InlineData("Lib = {\n    public F(x) = x + 1\n}\nOuter = {\n    open Lib\n    A = F\n    Inner = {\n        F(x) = 0\n        A(1)\n    }\n    Inner\n}\nOuter", "ok 2")]
    // A captured owner: the alias of a member that captures `k` is resolved per activation.
    [InlineData("Make(k) = {\n    Add(x) = x + k\n    A = Add\n    A(1)\n}\nMake(10), Make(20)", "ok S[11, 21]")]
    [InlineData("Make(k) = {\n    Add(x) = x + k\n    A = Add\n    map([1, 2], A)\n}\nMake(10), Make(20)", "ok S[L[11, 12], L[21, 22]]")]
    // A private member reached through the alias's own scope.
    [InlineData("Lib = {\n    Hidden(x) = x * 2\n    public A = Hidden\n}\nLib.A(4)", "ok 8")]
    public async Task TheTarget_IsFixedInTheAliasDeclarationScope(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Fact]
    public async Task RecursiveActivations_EachResolveTheirOwnAliasTarget()
    {
        // Every activation of Walk declares an alias of its own Step, which captures that activation's
        // n: a memo that ignored activations would hand every level the first level's Step.
        const string source = "Walk(n) = {\n    Step(x) = x + n\n    A = Step\n    if(n == 0, 0, A(Walk(n - 1)))\n}\nWalk(4)";
        Assert.Equal("ok 10", await Outcome(source));
    }

    [Fact]
    public async Task AliasTargetMemo_UsesTheDeclaringActivation_BeneathAShadowingCaller()
    {
        const string source = "Make(k) = {\n    Add(x) = trace(x + k)\n    A = Add\n    B = A\n    Use(k) = map([1, 2], B)\n    Use(100)\n}\nMake(10), Make(20)";
        Assert.Equal("ok S[L[11, 12], L[21, 22]] [trace(11),trace(12),trace(21),trace(22)]", await Outcome(source));
    }

    [Fact]
    public async Task ParsedAliasTree_CanBeReusedAcrossConcurrentAsyncRuns()
    {
        var operations = HostOperations.Create(HostOperation.CreateAsync("touch", async (args, _) =>
        {
            await Task.Yield();
            return args[0];
        }, "x"));
        const string source = "Make(k) = {\n    Add(x) = touch(x + k)\n    A = Add\n    B = A\n    map([1, 2], B)\n}\nMake(10), Make(20)";
        var parsed = Parser.Parse(source, new RunOptions { HostOperations = operations });
        Assert.False(parsed.HasErrors, string.Join("\n", parsed.Diagnostics));
        var program = new Expr.AlgorithmExpr(parsed.Root);
        var expected = new Result.SequenceValue([new Result.ListValue([new Result.Atom(11), new Result.Atom(12)]),
            new Result.ListValue([new Result.Atom(21), new Result.Atom(22)])]);
        var runs = Enumerable.Range(0, 16).Select(async _ =>
        {
            var result = await Evaluator.RunAsync(program, hostOperations: operations,
                zeroArgPropertyResultCache: new KatLang.Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.Equal<Result>(expected, result.Value, Result.ValueComparer);
        });
        await Task.WhenAll(runs);
    }

    [Fact]
    public async Task LoadedModuleRoot_ThatIsAnAlias_KeepsItsCallableAndDocumentBinding()
    {
        const string source = "M = load('https://katlang.org/aliases/root.kat')\nM([1, 2]), map([[1], [1, 2]], M)";
        var options = new RunOptions { DownloadCode = (_, _) => ValueTask.FromResult("count") };
        var parsed = await Parser.ParseAsync(source, options);
        Assert.False(parsed.HasErrors, string.Join("\n", parsed.Diagnostics));
        Assert.IsType<Algorithm.Alias>(parsed.Root.Properties.Single(property => property.Name == "M").Value);
        var model = SemanticModelBuilder.Build(parsed);
        var use = model.FindResolutionAt(new SourcePosition(2, 1));
        var declaration = use?.ResolvedDeclaration;
        Assert.NotNull(declaration);
        Assert.Equal(new SourcePosition(1, 1), declaration.Span.Start);
        var result = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        Assert.Equal([2m, 1m, 2m], result.HostAtoms());
    }

    [Fact]
    public async Task DeferredModuleAliasChain_ReadsItsTargetsEntry_AcrossBranchActivations()
    {
        var ticks = 0;
        var downloads = 0;
        var operations = HostOperations.Create(HostOperation.CreateAsync("tock", async (_, _) =>
        {
            await Task.Yield();
            return new Result.Atom(Interlocked.Increment(ref ticks));
        }));
        var options = new RunOptions
        {
            HostOperations = operations,
            DownloadCode = async (_, _) =>
            {
                await Task.Yield();
                Interlocked.Increment(ref downloads);
                return "public Only(*xs) = tock()";
            },
        };
        const string source = "Pick(0) = 0\nPick(n) = {\n    M = load('https://katlang.org/aliases/deferred.kat')\n    A = M.Only\n    B = A\n    (B, M.Only, B)\n}\nPick(0), Pick(1), Pick(2)";
        var result = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        // OD-E (M4★): B and A are references to the module member Only, so all three reads are Only's
        // one run-wide entry (formerly B kept a binding entry of its own: [0, 1, 2, 1, 1, 2, 1], 2 ticks).
        Assert.Equal([0m, 1m, 1m, 1m, 1m, 1m, 1m], result.HostAtoms());
        Assert.Equal(1, ticks);
        Assert.Equal(1, downloads);
    }

    // ── 7. Negative controls: no STATIC alias without one static target identity ────────────

    [Fact]
    public void RuntimeOnlyAmbiguousAndUnresolvedNames_AreNeverStaticAliases()
    {
        // A callable PARAMETER is known only at run time: a RUNTIME-TARGET alias (META-S3-2), never a
        // static one — no recorded target, no fabricated signature.
        var parameter = SourceProvenance.ParseValid("Apply(f) = {\n    A = f\n    A\n}\nInc(x) = x + 1\nApply(Inc)").Root;
        var apply = Assert.IsType<Algorithm.User>(parameter.Properties.Single(p => p.Name == "Apply").Value);
        var runtime = Assert.IsType<Algorithm.Alias>(apply.Properties.Single(p => p.Name == "A").Value);
        Assert.True(runtime.HasRuntimeTarget);
        Assert.Null(runtime.ResolvedTarget);
        Assert.IsType<Expr.Param>(runtime.Target);

        // An ambiguous open selects nothing.
        var ambiguous = SourceProvenance.ParseAllowingDiagnostics(
            "open L1, L2\nL1 = {\n    public F(x) = x\n}\nL2 = {\n    public F(x) = x\n}\nA = F\nA(1)").Root;
        Assert.IsNotType<Algorithm.Alias>(ambiguous.Properties.Single(p => p.Name == "A").Value);

        // An unresolved name is the alias's own implicit parameter, never a target.
        var unresolved = SourceProvenance.ParseValid("A = Q\nA(5)").Root;
        var a = Assert.IsType<Algorithm.User>(unresolved.Properties.Single(p => p.Name == "A").Value);
        Assert.Equal(["Q"], a.Params);

        // A member only a runtime receiver can provide is a RUNTIME member reference (OD-B, M4★): a
        // runtime-target alias, never a static one.
        var runtimeMember = SourceProvenance.ParseValid("G(r) = {\n    A = r.F\n    A\n}\nG(5)").Root;
        var g = Assert.IsType<Algorithm.User>(runtimeMember.Properties.Single(p => p.Name == "G").Value);
        var member = Assert.IsType<Algorithm.Alias>(g.Properties.Single(p => p.Name == "A").Value);
        Assert.True(member.HasRuntimeTarget);
        Assert.Null(member.ResolvedTarget);
    }

    // ── 8. Recursion ─────────────────────────────────────────────────────────────────────

    [Theory]
    // Recursion inside the target refers to the target's own declaration.
    [InlineData("Fact(0) = 1\nFact(n) = n * Fact(n - 1)\nF = Fact\nF(5)", "ok 120")]
    // Recursion written through the alias reaches the same target.
    [InlineData("F(n) = if(n == 0, 1, n * A(n - 1))\nA = F\nA(4)", "ok 24")]
    // Mutual recursion through aliases.
    [InlineData("Even(n) = if(n == 0, true, OddA(n - 1))\nOdd(n) = if(n == 0, false, EvenA(n - 1))\nEvenA = Even\nOddA = Odd\nEvenA(10), OddA(7)", "ok S[true, true]")]
    // Family recursion through an alias.
    [InlineData("Sum(0) = 0\nSum(n) = n + S(n - 1)\nS = Sum\nS(4)", "ok 10")]
    // An alias declared inside a recursive body.
    [InlineData("F(n) = {\n    A = G\n    if(n == 0, 0, A(n - 1) + 1)\n}\nG(m) = F(m)\nF(5)", "ok 5")]
    // An alias declared after its use.
    [InlineData("A(3)\nA = F\nF(x) = x * 2", "ok 6")]
    public async Task Recursion_ThroughAndInsideAliases(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    // ── 9. Resource accounting: an alias is no invocation ───────────────────────────────────

    [Fact]
    public void ThirtyAliases_ChargeExactlyTheDirectTargetCalls()
    {
        var chain = string.Concat(Enumerable.Range(1, 30).Select(i => $"A{i} = A{i - 1}\n"));
        var aliased = "F(x) = x * 2\nA0 = F\n" + chain + "A30(1), A30(2)";
        const string direct = "F(x) = x * 2\nF(1), F(2)";
        foreach (var optimized in new[] { false, true })
        {
            var (aliasResult, aliasBudget) = Evaluator.RunCountedObserved(
                new Expr.AlgorithmExpr(SourceProvenance.ParseValid(aliased).Root), enableOptimizations: optimized);
            var (directResult, directBudget) = Evaluator.RunCountedObserved(
                new Expr.AlgorithmExpr(SourceProvenance.ParseValid(direct).Root), enableOptimizations: optimized);
            Assert.False(aliasResult.IsError);
            Assert.False(directResult.IsError);
            Assert.Equal(directBudget.ConsumedSteps, aliasBudget.ConsumedSteps);
            Assert.Equal(directBudget.PeakDepth, aliasBudget.PeakDepth);
        }
    }

    [Theory]
    [InlineData(2)]
    [InlineData(10)]
    [InlineData(100)]
    public void DottedAliasChain_FirstNormalization_RemembersEveryBinding(int length)
    {
        var libraries = string.Concat(Enumerable.Range(0, length).Select(index =>
            $"Lib{index} = {{\n    public A = {(index == 0 ? "F" : $"Lib{index - 1}.A")}\n}}\n"));
        var source = "F(x) = x + 1\n" + libraries + $"Alias = Lib{length - 1}.A\nAlias(1), Alias(2)";
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (result, budget) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        Assert.Equal(length + 1, budget.AliasTargets.Count);
    }

    // ── 10. Diagnostics: the target's semantics, the written call's frame ──────────────────

    [Theory]
    // One frame, naming the written alias — never a synthetic `call to F` beneath it.
    [InlineData("F(x, y) = x / y\nA = F\nA(1, 0)", "err DivisionByZero: while evaluating call to A: Division by zero")]
    [InlineData("F(x, y) = x / y\nA = F\nB = A\nB(1, 0)", "err DivisionByZero: while evaluating call to B: Division by zero")]
    // The target's arity category, against the target's own signature.
    // (A user target's signature is shown under the WRITTEN callee name, with the target's parameters.)
    [InlineData("F(x, y) = x - y\nA = F\nA(1)", "err ArityMismatch: Callable `A(x, y)` expects 2 arguments, but was called with 1 argument.")]
    [InlineData("C = count\nC()", "err ArityMismatch: Callable `count(collection)` expects 1 argument, but was called with 0 arguments.")]
    // An argument failure is the argument's.
    [InlineData("Bad = trace(0) / 0\nF(x) = x\nA = F\nA(Bad)", "err DivisionByZero: while evaluating call to A: Division by zero [trace(0)]")]
    public async Task Diagnostics_KeepTheTargetsKind_UnderTheWrittenFrame(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Fact]
    public void TheAliasCallSpan_IsTheWrittenCall()
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("F(x, y) = x / y\nA = F\nA(1, 0)"));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.DivisionByZero, error.Code);
        Assert.Equal(1, Assert.NotNull(error.Span).Start.Line);
    }

    // ── 11. The editor model ────────────────────────────────────────────────────────────

    [Theory]
    [InlineData("F(x) = x\nA = F", "A", "A(x)", "F", "F(x)")]
    [InlineData("C = count", "C", "C(collection)", "count", "count(collection)")]
    [InlineData("I = if", "I", "I(condition, whenTrue, whenFalse)", "if", "if(condition, whenTrue, whenFalse)")]
    [InlineData("R = repeat", "R", "R(meta step, count)", "repeat", "repeat(meta step, count)")]
    // A family displays its first clause's positions (`Fact(0)` names none: `value`), alias and target alike.
    [InlineData("Fact(0) = 1\nFact(n) = n * Fact(n - 1)\nF = Fact", "F", "F(value)", "Fact", "Fact(value)")]
    [InlineData("U(1) = 1\nU(-1) = -1\nUA = U", "UA", "UA(value)", "U", "U (clause family without nameable positions)")]
    [InlineData("Single([x]) = x\nA = Single\nB = A", "B", "B([x])", "Single", "Single([x])")]
    public void Editor_ShowsTheAliasUnderItsOwnName_AndNamesItsTarget(
        string source, string alias, string signature, string targetName, string targetSignature)
    {
        var model = SemanticModelBuilder.Build(SourceProvenance.ParseValid(source + "\n0").Parsed);
        var property = Assert.Single(model.FindProperties(alias));
        Assert.Equal(signature, property.DisplaySignature);
        Assert.NotNull(property.AliasTarget);
        Assert.Equal(targetName, property.AliasTarget.QualifiedName);
        Assert.Equal(targetSignature, property.AliasTarget.DisplaySignature);
        // The alias symbol is its own declaration.
        Assert.NotNull(property.Declaration);
    }

    [Fact]
    public void Editor_AliasRowResolvesToTheTarget_AndAUseResolvesToTheAlias()
    {
        const string source = "F(x) = x * 2\nA = F\nA(3)";
        var model = SemanticModelBuilder.Build(SourceProvenance.ParseValid(source).Parsed);
        // `F` in the alias row: go-to-definition reaches F.
        var row = model.FindResolutionAt(new SourcePosition(2, 5));
        Assert.NotNull(row?.ResolvedDeclaration);
        Assert.Equal(new SourcePosition(1, 1), row.ResolvedDeclaration.Span.Start);
        // `A` at the use site: the alias's own declaration.
        var use = model.FindResolutionAt(new SourcePosition(3, 1));
        Assert.NotNull(use?.ResolvedDeclaration);
        Assert.Equal(new SourcePosition(2, 1), use.ResolvedDeclaration.Span.Start);
    }

    // ── 12. Long chains: no host recursion, no re-chase per call ───────────────────────────

    private static T OnOneMebibyteStack<T>(Func<T> work)
        => AstStructuralDepthProcessTests.RunOnThreadWithStack(1024 * 1024, work);

    private static string Chain(int length, string head, string target)
        => $"{head}0 = {target}\n" + string.Concat(Enumerable.Range(1, length - 1).Select(i => $"{head}{i} = {head}{i - 1}\n"));

    /// <summary>
    /// (length, target declarations, target, the call through the last link, its value) — a user callable,
    /// a builtin, `if`, a nameable and an unnameable family. Each chain is its own program to isolate
    /// target-category coverage. Large property lists use the run-local name index; its complexity
    /// and exact first-binding identity are pinned separately by PropertyBindingIndexTests.
    /// </summary>
    public static TheoryData<int, string, string, string, decimal> ChainCases()
    {
        var data = new TheoryData<int, string, string, string, decimal>();
        foreach (var length in new[] { 2, 10, 100, 1_000, 10_000 })
        {
            data.Add(length, "Inc(x) = x + 1\n", "Inc", "(1)", 2m);
            data.Add(length, "", "count", "([1, 2])", 2m);
            data.Add(length, "", "if", "(false, 1, 2)", 2m);
            data.Add(length, "", "abs", "(-5)", 5m);
            data.Add(length, "", "hostInc", "(1)", 2m);
            data.Add(length, "Fact(0) = 1\nFact(n) = n * Fact(n - 1)\n", "Fact", "(4)", 24m);
            data.Add(length, "U(1) = 1\nU(-1) = -1\n", "U", "(-1)", -1m);
        }

        return data;
    }

    [Theory]
    [MemberData(nameof(ChainCases))]
    [Trait("Tier", "Slow")]
    public void AliasChains_NormalizeOnAOneMebibyteStack(int length, string declarations, string target, string call, decimal expected)
        => AssertAliasChainNormalizesOnAOneMebibyteStack(length, declarations, target, call, expected);

    /// <summary>The per-pull-request slice of the theory above: every target at every length below 10,000 links.</summary>
    [Theory]
    [MemberData(nameof(ChainCasesUpToAThousandLinks))]
    public void AliasChains_NormalizeOnAOneMebibyteStack_UpToAThousandLinks(int length, string declarations, string target, string call, decimal expected)
        => AssertAliasChainNormalizesOnAOneMebibyteStack(length, declarations, target, call, expected);

    public static TheoryData<int, string, string, string, decimal> ChainCasesUpToAThousandLinks()
    {
        var data = new TheoryData<int, string, string, string, decimal>();
        foreach (var row in ChainCases())
        {
            if ((int)row[0] < 10_000)
                data.Add((int)row[0], (string)row[1], (string)row[2], (string)row[3], (decimal)row[4]);
        }

        return data;
    }

    private static void AssertAliasChainNormalizesOnAOneMebibyteStack(int length, string declarations, string target, string call, decimal expected)
    {
        // The first call chases the chain once (iteratively — a 1 MiB thread survives any length) and
        // remembers every link; a thousand further calls through the last link, as a callback, reuse it.
        var last = $"A{length - 1}";
        var source = declarations + Chain(length, "A", target) + $"{last}{call}, map(range(1, 1000), {{ v * 0 + {last}{call} }}).count";
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("hostInc",
                static (args, _) => new Result.Atom(Assert.IsType<Result.Atom>(args[0]).Value + 1), "x")),
        };
        var success = Assert.IsType<RunResult.Success>(OnOneMebibyteStack(() => KatLangEngine.Run(source, options)));
        Assert.Equal([expected, 1000m], success.HostAtoms());
    }

    [Theory]
    [InlineData("abs", "-5", "ok S[5, 5]")]
    [InlineData("trace", "5", "ok S[5, 5] [trace(5),trace(5)]")]
    public async Task LongMathAndHostAliasChains_AgreeOnEveryRoute(string target, string supply, string expected)
    {
        var source = Chain(1_000, "A", target) + $"A999({supply}), A500({supply})";
        Assert.Equal(expected, await Outcome(source));
    }

    [Fact]
    public async Task LongAliasChain_IsEquivalentOnTheAsyncRoutesToo()
    {
        var source = "Inc(x) = x + 1\n" + Chain(1_000, "A", "Inc") + "map(range(1, 20), A999).sum, A999(1)";
        Assert.Equal("ok S[230, 2]", await Outcome(source));
    }

    private const string BoxDeclaration = "Box = {\n  public M = Box\n  public V = 7\n}\n";

    /// <summary>
    /// <c>A{length} = Box</c>, then <c>A{i} = A{i+1}.M</c> down to <c>A1</c> — or, <paramref name="mixed"/>,
    /// every even link a plain name <c>A{i} = A{i+1}</c> — and <c>A1.V</c>: every member link's receiver is the
    /// next ALIAS, read through its static structure. The direct spelling <c>Box.M.M…M.V</c> is refused by the
    /// structural depth gate, whose advice (named intermediate properties) is exactly this chain.
    /// </summary>
    private static string MemberPathChain(int length, bool mixed)
        => BoxDeclaration + $"A{length} = Box\n"
            + string.Concat(Enumerable.Range(1, length - 1).Reverse().Select(i =>
                mixed && i % 2 == 0 ? $"A{i} = A{i + 1}\n" : $"A{i} = A{i + 1}.M\n"))
            + "A1.V";

    public static TheoryData<int, bool> MemberPathChainCases()
    {
        var data = new TheoryData<int, bool>();
        foreach (var length in new[] { 2, 10, 100, 1_000, 10_000 })
        {
            data.Add(length, false);
            data.Add(length, true);
        }

        return data;
    }

    /// <summary>
    /// The ASYNC TWIN itself (<see cref="Evaluator.RunCountedObservedAsync"/> with a run-scoped async property
    /// cache, as the route matrix's forced-twin route runs it). The default async entry dispatches a program
    /// with no asynchronous host operation to the SYNCHRONOUS evaluator, so calling it alone never enters the
    /// twin; the returned budget's <see cref="EvaluationBudget.IsAsynchronousRun"/> says which evaluator ran.
    /// </summary>
    private static (EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) OnForcedAsyncTwin(Expr program)
    {
        var run = Evaluator.RunCountedObservedAsync(program,
            zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        // These programs have no asynchronous host work: finish inline on the constrained-stack thread.
        Assert.True(run.IsCompletedSuccessfully);
        return run.GetAwaiter().GetResult();
    }

    /// <summary>
    /// A member-path link's ALIAS receiver is chased on the chase's own explicit stack, never as a nested host
    /// frame (before: about 480 links exhausted the host stack on every route, aliases charging no depth), and
    /// its static end is remembered under the binding that selected it — so the first read remembers every link.
    /// Every route runs on a 1 MiB thread: the engine, its default async entry (which dispatches these programs
    /// to the synchronous evaluator, as its budget shows), the generic evaluator and the forced async twin.
    /// </summary>
    [Theory]
    [MemberData(nameof(MemberPathChainCases))]
    [Trait("Tier", "Slow")]
    public void MemberPathAliasChains_NormalizeOnAOneMebibyteStack(int length, bool mixed)
        => AssertMemberPathAliasChainNormalizesOnAOneMebibyteStack(length, mixed);

    /// <summary>The per-pull-request slice of the theory above: both forms at every length below 10,000 links.</summary>
    [Theory]
    [MemberData(nameof(MemberPathChainCasesUpToAThousandLinks))]
    public void MemberPathAliasChains_NormalizeOnAOneMebibyteStack_UpToAThousandLinks(int length, bool mixed)
        => AssertMemberPathAliasChainNormalizesOnAOneMebibyteStack(length, mixed);

    public static TheoryData<int, bool> MemberPathChainCasesUpToAThousandLinks()
    {
        var data = new TheoryData<int, bool>();
        foreach (var row in MemberPathChainCases())
        {
            if ((int)row[0] < 10_000)
                data.Add((int)row[0], (bool)row[1]);
        }

        return data;
    }

    private static void AssertMemberPathAliasChainNormalizesOnAOneMebibyteStack(int length, bool mixed)
    {
        var source = MemberPathChain(length, mixed);
        var engine = OnOneMebibyteStack(() => KatLangEngine.Run(source));
        Assert.Equal([7m], Assert.IsType<RunResult.Success>(engine).HostAtoms());
        var engineAsync = OnOneMebibyteStack(() => KatLangEngine.RunAsync(source).GetAwaiter().GetResult());
        Assert.Equal([7m], Assert.IsType<RunResult.Success>(engineAsync).HostAtoms());

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (dispatched, dispatchedBudget) = OnOneMebibyteStack(() => Evaluator.RunCountedObservedAsync(program).AsTask().GetAwaiter().GetResult());
        Assert.False(dispatched.IsError, dispatched.IsError ? dispatched.Error.ToString() : null);
        Assert.False(dispatchedBudget.IsAsynchronousRun);

        var (generic, budget) = OnOneMebibyteStack(() => Evaluator.RunCountedObserved(program, enableOptimizations: false));
        Assert.False(generic.IsError, generic.IsError ? generic.Error.ToString() : null);
        Assert.Equal(new Result.Atom(7), generic.Value.Value);
        // Every receiver binding A2…A{length}, and Box's M: one static end per link, all from the first read.
        Assert.Equal(length, budget.AliasTargets.Count);

        var (twin, twinBudget) = OnOneMebibyteStack(() => OnForcedAsyncTwin(program));
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.False(twin.IsError, twin.IsError ? twin.Error.ToString() : null);
        Assert.Equal(new Result.Atom(7), twin.Value.Value);
        Assert.Equal(length, twinBudget.AliasTargets.Count);
    }

    /// <summary>
    /// Linear work: the structure context is ONE visited set with an undo log (never a copy per nested receiver)
    /// and each receiver's end is remembered once, so doubling the chain at most doubles the chase's visits.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void MemberPathAliasChains_ChaseInLinearWork(bool mixed)
    {
        (long Visits, int Targets) Measure(int length)
        {
            var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(MemberPathChain(length, mixed)).Root);
            var (result, budget) = OnOneMebibyteStack(() => Evaluator.RunCountedObserved(program, enableOptimizations: false));
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            return (budget.AliasChaseVisits, budget.AliasTargets.Count);
        }

        var half = Measure(5_000);
        var full = Measure(10_000);
        Assert.True(full.Visits < 2.5 * half.Visits, $"visits: 5,000 links {half.Visits}, 10,000 links {full.Visits}");
        Assert.True(full.Targets < 2.5 * half.Targets, $"alias targets: 5,000 links {half.Targets}, 10,000 links {full.Targets}");
        Assert.True(full.Visits <= 2 * 10_000, $"visits: {full.Visits} for 10,000 links");
    }

    /// <summary>
    /// <c>A{length} = Box</c> (whose output fails with an arity mismatch), then <c>A{i} = A{i+1}.Algorithm</c>.
    /// <c>Box</c> declares no member <c>Algorithm</c>, so every link is a RUNTIME step (owner decision C2-1,
    /// 2026-12-10): its route decision reads the next alias's STATIC structure on the chase's own stack and
    /// projects nothing, and using <c>A1</c> projects each link's binding cell inside the previous link's — one
    /// nested evaluation per link, in the order Lean evaluates them. The bare read <c>A1</c> reports the
    /// receiver's failure through the last link.
    /// </summary>
    private static string AlgorithmLinkChain(int length)
        => "Box = {\n  public M = Box\n  public V = 7\n  V(1)\n}\n" + $"A{length} = Box\n"
            + string.Concat(Enumerable.Range(1, length - 1).Reverse().Select(i => $"A{i} = A{i + 1}.Algorithm\n"))
            + "A1";

    private const string AlgorithmLinkChainOutcome
        = "err ArityMismatch: while evaluating dotCall .Algorithm of A2: Callable `V` expects 0 arguments, but was called with 1 argument.";

    private const int OneMebibyte = 1024 * 1024;

    private static T OnStack<T>(int stackBytes, Func<T> work)
        => AstStructuralDepthProcessTests.RunOnThreadWithStack(stackBytes, work);

    private static string RenderedFailure(EvalResult<Evaluator.CountedResult> result)
    {
        Assert.True(result.IsError);
        var error = KatLangError.FromEvalError(result.Error);
        return $"err {error.Code}: {error.Message}";
    }

    /// <summary>
    /// An <c>.Algorithm</c>-link chain's outcome is the 3-link chain's on every route, at every length its thread
    /// has the stack for (owner decision 2026-12-11, option (c)). Using the chain projects each link's binding cell
    /// inside the previous link's, so a synchronous route needs host stack in proportion to the chain's length, as
    /// nested calls do: the 3- and 40-link chains run on a 1 MiB thread, inside the envelope of ordinary recursion
    /// there, and the 1,000-link chain on a 64 MiB thread. Every route runs on that thread: the engine, its default
    /// async entry (which dispatches these programs to the synchronous evaluator), the generic evaluator and the
    /// forced async twin, which completes inline. The 3-link chain also runs on the route matrix.
    /// </summary>
    [Theory]
    [InlineData(3, OneMebibyte)]
    [InlineData(40, OneMebibyte)]
    [InlineData(1_000, 64 * OneMebibyte)]
    public async Task AlgorithmLinkChains_ReportTheSameArityMismatchOnEveryRoute(int length, int stackBytes)
    {
        var source = AlgorithmLinkChain(length);
        if (length == 3)
            Assert.Equal(AlgorithmLinkChainOutcome, await Outcome(source));

        var engine = Assert.IsType<RunResult.EvalFailure>(OnStack(stackBytes, () => KatLangEngine.Run(source)));
        Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(engine.Errors).Code);
        var engineAsync = Assert.IsType<RunResult.EvalFailure>(
            OnStack(stackBytes, () => KatLangEngine.RunAsync(source).GetAwaiter().GetResult()));
        Assert.Equal(KatLangErrorCode.ArityMismatch, Assert.Single(engineAsync.Errors).Code);

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (generic, genericBudget) = OnStack(stackBytes, () => Evaluator.RunCountedObserved(program, enableOptimizations: false));
        Assert.False(genericBudget.IsAsynchronousRun);
        Assert.Equal(AlgorithmLinkChainOutcome, RenderedFailure(generic));
        var (twin, twinBudget) = OnStack(stackBytes, () => OnForcedAsyncTwin(program));
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.Equal(AlgorithmLinkChainOutcome, RenderedFailure(twin));
    }

    /// <summary>
    /// THE HOST-STACK LIMIT (owner decision 2026-12-11, option (c)). A chain with more links than its thread has
    /// stack for stops on every synchronous route with the terminal
    /// <see cref="KatLangErrorCode.EvaluationStackExhausted"/> resource limit, as recursion that deep does: never a
    /// host stack overflow, and never another outcome. A 1 MiB thread holds about 70 links in a Debug build, so
    /// 1,000 links exceed it in every build. (Before owner decision C2-1 the route decisions projected the chain
    /// innermost-first, so no projection nested and 10,000 links reported the arity mismatch there.) The asynchronous
    /// twin started on the same thread continues on a fresh stack whenever the host stack is low
    /// (<see cref="AsyncEvaluation.StackHopTests"/>), so it reports the chain's own failure.
    /// </summary>
    [Fact]
    public void AlgorithmLinkChains_LongerThanTheHostStack_StopAtTheStackLimit()
    {
        var source = AlgorithmLinkChain(1_000);
        static void AssertStackLimit(RunResult run)
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.EvaluationStackExhausted, error.Code);
            Assert.True(error.IsResourceLimit);
        }

        AssertStackLimit(OnOneMebibyteStack(() => KatLangEngine.Run(source)));
        AssertStackLimit(OnOneMebibyteStack(() => KatLangEngine.RunAsync(source).GetAwaiter().GetResult()));

        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (generic, genericBudget) = OnOneMebibyteStack(() => Evaluator.RunCountedObserved(program, enableOptimizations: false));
        Assert.False(genericBudget.IsAsynchronousRun);
        Assert.True(generic.IsError);
        var genericError = KatLangError.FromEvalError(generic.Error);
        Assert.Equal(KatLangErrorCode.EvaluationStackExhausted, genericError.Code);
        Assert.True(genericError.IsResourceLimit);

        // The twin leaves the constrained thread when it hops, so the thread waits for it instead of requiring an
        // inline completion (OnForcedAsyncTwin).
        var (twin, twinBudget) = OnOneMebibyteStack(() => Evaluator.RunCountedObservedAsync(program,
            zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache()).AsTask().GetAwaiter().GetResult());
        Assert.True(twinBudget.IsAsynchronousRun);
        Assert.Equal(AlgorithmLinkChainOutcome, RenderedFailure(twin));
    }

    /// <summary>
    /// LINEAR TOTAL WORK, separately on the generic evaluator and on the forced async twin. The chase work counter
    /// (<see cref="EvaluationBudget.AliasChaseVisits"/>) counts every alias step visited and every route decision
    /// navigated or reused, on a chase's stack and by each binding cell's own projection. Each link's binding cell
    /// re-decides its own route in a fresh chase, and the twin's resolution is retried once per link, so without
    /// settled route decisions the work is quadratic; with them it is a few units per link (5 on the generic
    /// evaluator and 8 on the twin when this was written). Measured at 500 and 1,000 links on a 64 MiB thread, which
    /// holds the nested projections of both (owner decision 2026-12-11, option (c)).
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void AlgorithmLinkChains_ChaseInLinearWork(bool forcedAsyncTwin)
    {
        (long Work, long Retries, int Targets) Measure(int length)
        {
            var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(AlgorithmLinkChain(length)).Root);
            var (result, budget) = OnStack(64 * OneMebibyte, () => forcedAsyncTwin
                ? OnForcedAsyncTwin(program)
                : Evaluator.RunCountedObserved(program, enableOptimizations: false));
            Assert.Equal(forcedAsyncTwin, budget.IsAsynchronousRun);
            Assert.True(result.IsError);
            Assert.Equal(KatLangErrorCode.ArityMismatch, KatLangError.FromEvalError(result.Error).Code);
            return (budget.AliasChaseVisits, budget.ResolutionRetries, budget.AliasTargets.Count);
        }

        var half = Measure(500);
        var full = Measure(1_000);
        var detail = $"work: 500 links {half.Work}, 1,000 links {full.Work}; retries: {half.Retries}, {full.Retries}; "
            + $"alias targets: {half.Targets}, {full.Targets}";
        output.WriteLine($"{(forcedAsyncTwin ? "forced async twin" : "generic")}: {detail}");
        Assert.True(full.Work < 2.5 * half.Work, detail);
        Assert.True(full.Work <= 16 * 1_000, detail);
        // The twin's resolution really is retried once per link — since owner decision C2-1 each retry walks its
        // alias's short chase again, for a route decision projects nothing and so nothing parks; the generic
        // evaluator never retries.
        Assert.True(forcedAsyncTwin ? full.Retries >= 1_000 - 1 : full.Retries == 0, detail);
    }

    private const string CallADemandCycle =
        "err DemandCycle: while evaluating call to A: Demand cycle: the argument depends on its own value while it is being evaluated.";
    private const string CapturedAbs = "Cap(meta r) = r\nR = Cap(abs(1))\n";

    /// <summary>
    /// C# only. Each row pins the outcome on every route and the retries and resumes on the forced async twin
    /// with and without suspension. A resolution awaits one pending step at a time and retries its resolver after
    /// each. Only the second and later attempts have a record on which to park. The earlier step may be a VALUE
    /// demand before selecting a captured call's route, a projection in the same chase through a carrier, or
    /// the projection of an earlier receiver on a member path. The tainted control walks its chase again on
    /// every retry.
    /// </summary>
    public static TheoryData<string, string, int, int> ParkedChaseCases() => new()
    {
        // The smallest cycle found. Once R's VALUE is known, selecting the captured call's route projects A again.
        // On the retry that chase resumes and sees the cycle. The same happens with a prelude name.
        { "C(meta r) = r\nR = C(A.C())\nA = R.Algorithm\nA()", CallADemandCycle, 3, 1 },
        { "Cap(meta r) = r\nR = Cap(A.abs())\nA = R.Algorithm\nA()", CallADemandCycle, 3, 1 },
        // Two consecutive .Algorithm links, as in HP-31. Here the captured call leads back to A after
        // a VALUE demand in the same resolution, so the chase of A can park.
        { "Cap(meta r) = r\nR = Cap(A.abs())\nB = R.Algorithm\nA = B.Algorithm\nA()", CallADemandCycle, 4, 1 },
        // The same route without the cycle: `B.abs` reads the runtime alias B after Q's VALUE.
        { CapturedAbs + "B = R.Algorithm\nQ = Cap(B.abs())\nA = Q.Algorithm\nA(-5)", "ok 5", 4, 1 },
        // A's projected identity is the carrier C, whose own row is the next runtime link.
        { CapturedAbs + "C = { R.Algorithm }\nQ = Cap(C())\nA = Q.Algorithm\nA(-5)", "ok 5", 4, 1 },
        // `A.M` reads A, then A's member M, a second runtime alias.
        { CapturedAbs + "M(x) = x\nBox = {\n  public M = R.Algorithm\n  1\n}\nQ = Cap(Box())\nA = Q.Algorithm\n(A.M)(-5)", "ok 5", 4, 1 },
        // The carrier program with the captured call in A's own row: the route decision over a computed receiver is
        // never settled.
        { CapturedAbs + "C = { R.Algorithm }\nA = Cap(C()).Algorithm\nA(-5)", "ok 5", 4, 0 },
    };

    [Theory]
    [MemberData(nameof(ParkedChaseCases))]
    public async Task ParkedChases_ResumeOnTheForcedAsyncTwin(string source, string expected, int retries, int resumes)
    {
        Assert.Equal(expected, await Outcome(source));
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (_, generic) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        Assert.Equal((0L, 0), (generic.ResolutionRetries, generic.ParkedChaseResumes));
        var (result, twin) = OnForcedAsyncTwin(program);
        Assert.True(twin.IsAsynchronousRun);
        Assert.Equal((retries, resumes), (twin.ResolutionRetries, twin.ParkedChaseResumes));

        var cache = new AsyncEvaluation.SuspendingAsyncZeroArgPropertyResultCache();
        var (suspended, budget) = await Evaluator.RunCountedObservedAsync(program, zeroArgPropertyResultCache: cache);
        Assert.True(budget.IsAsynchronousRun);
        Assert.True(cache.AsyncAccesses > 0);
        Assert.Equal((retries, resumes), (budget.ResolutionRetries, budget.ParkedChaseResumes));
        Assert.Equal(result.IsError, suspended.IsError);
        if (result.IsError)
        {
            Assert.Equal(expected, RenderedFailure(suspended));
            Assert.Equal(result.Error.Span, suspended.Error.Span);
        }
        else
            Assert.Equal(result.Value, suspended.Value);
    }

    /// <summary>
    /// What parking saves. <c>C{i} = { A{i-1} }</c> is a carrier, so the chase of <c>A{length}(-5)</c> goes on past every
    /// projected identity and ONE resolution determines all the links' projections, one per retry. Every retry after the
    /// first resumes the parked chase at the next link, so the twin's chase work is a few units per link (6 when this was
    /// written), like the generic evaluator's. Walking the chain again on every retry would be quadratic.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void CarrierChains_ChaseInLinearWork(bool forcedAsyncTwin)
    {
        (long Work, int Resumes) Measure(int length)
        {
            var source = CapturedAbs + "A0 = R.Algorithm\n"
                + string.Concat(Enumerable.Range(1, length).Select(i => $"C{i} = {{ A{i - 1} }}\nR{i} = Cap(C{i}())\nA{i} = R{i}.Algorithm\n"))
                + $"A{length}(-5)";
            var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
            var (result, budget) = OnOneMebibyteStack(() => forcedAsyncTwin
                ? OnForcedAsyncTwin(program)
                : Evaluator.RunCountedObserved(program, enableOptimizations: false));
            Assert.Equal(forcedAsyncTwin, budget.IsAsynchronousRun);
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.Equal(new Result.Atom(5), result.Value.Value);
            return (budget.AliasChaseVisits, budget.ParkedChaseResumes);
        }

        var half = Measure(500);
        var full = Measure(1_000);
        var detail = $"work: 500 links {half.Work}, 1,000 links {full.Work}; resumes: {half.Resumes}, {full.Resumes}";
        output.WriteLine($"{(forcedAsyncTwin ? "forced async twin" : "generic")}: {detail}");
        Assert.True(full.Work < 2.5 * half.Work, detail);
        Assert.True(full.Work <= 16 * 1_000, detail);
        Assert.Equal(forcedAsyncTwin ? (500, 1_000) : (0, 0), (half.Resumes, full.Resumes));
    }

    /// <summary>
    /// C# only. AN ORDINARY PROGRAM PARKS once its admitted tree holds a deferred module region, selected or not. The region's
    /// modules are unknown, so each new reference cell here gets a runtime projection
    /// (<see cref="EvaluationBudget.HasDeferredModuleRegions"/>), and the innermost <c>A</c> forwards through the carrier
    /// <c>A = { f }</c> of every call. The program is the specification's
    /// <c>carrier-of-a-parameter-in-every-activation</c>, which captures nothing. Its chase parks once per recursive call,
    /// and resuming keeps its work linear in the depth. Without the loading clause nothing is pending. The clause is never
    /// selected, so nothing is downloaded.
    /// </summary>
    [Theory]
    [InlineData(1)]
    [InlineData(60)]
    public async Task ForwardedCarriers_ParkBesideADeferredModule(int depth)
    {
        const string LoadingClause = "Fam(0) = 0\nFam(n) = load('https://modules.example/m.kat').X\n";
        var recursion = $"Inc(x) = x + 1\nF(f, n) = {{\n    A = {{ f }}\n    if(n == 0, A(5), F(A, n - 1))\n}}\n\nF(Inc, {depth})";
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = static (url, _) => throw new InvalidOperationException($"Unexpected download: {url}"),
        };
        async Task<EvaluationBudget> RunOnTheTwin(string source)
        {
            var program = new Expr.AlgorithmExpr((await SourceProvenance.ParseValidAsync(source, options)).Root);
            var (result, budget) = await Evaluator.RunCountedObservedAsync(program,
                zeroArgPropertyResultCache: new Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
            // After a stack hop the await can resume deep on the completing thread. Give the
            // next independent parse its own turn so it starts outside the stack reserve.
            await Task.Yield();
            Assert.True(budget.IsAsynchronousRun);
            Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
            Assert.Equal(new Result.Atom(6), result.Value.Value);
            return budget;
        }

        var alone = await RunOnTheTwin(recursion);
        Assert.Equal((0L, 0), (alone.ResolutionRetries, alone.ParkedChaseResumes));
        var deferred = await RunOnTheTwin(LoadingClause + recursion);
        Assert.Equal((depth + 1, depth), (deferred.ResolutionRetries, deferred.ParkedChaseResumes));
        Assert.InRange(deferred.AliasChaseVisits, depth, 4 * (depth + 1));
        var run = await KatLangEngine.RunAsync(LoadingClause + recursion, options);
        if (run is RunResult.ParseFailure failure)
            Assert.Fail(string.Join('\n', failure.Errors.Select(error => $"{error.Code}: {error.Message}")));
        Assert.Equal([6m], Assert.IsType<RunResult.Success>(run).HostAtoms());
    }

    /// <summary>
    /// SETTLED ROUTE DECISIONS are recorded only for a clean navigation — never for one that met an alias cycle or
    /// a flow-local <see cref="EvalError.DemandCycle"/> — on the generic evaluator and the forced async twin alike;
    /// every route reports the outcome the evaluator reported before decisions were settled.
    /// </summary>
    public static TheoryData<string, string, int> RouteDecisionCases() => new()
    {
        // Every link of a clean chain settles its decision (A1…A9), reading sticky, published failures.
        { AlgorithmLinkChain(10), AlgorithmLinkChainOutcome, 9 },
        // Cycles through route decisions settle nothing.
        { "A = A.Algorithm\nA", DemandCycleThrough("A"), 0 },
        { "A = B.Algorithm\nB = A\nB, A", DemandCycleThrough("B"), 0 },
        { "C3 = C1.Algorithm\nC2 = C3.Algorithm\nC1 = C2.Algorithm\nC1, C2", DemandCycleThrough("C2"), 0 },
    };

    private static string DemandCycleThrough(string receiver)
        => $"err DemandCycle: while evaluating dotCall .Algorithm of {receiver}: Demand cycle: the argument depends on its own value while it is being evaluated.";

    [Theory]
    [MemberData(nameof(RouteDecisionCases))]
    public async Task AlgorithmRouteDecisions_SettleOnlyCleanNavigations(string source, string expected, int settled)
    {
        Assert.Equal(expected, await Outcome(source));
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var (_, generic) = Evaluator.RunCountedObserved(program, enableOptimizations: false);
        Assert.Equal(settled, generic.AliasRouteDecisions.Count);
        var (_, twin) = OnForcedAsyncTwin(program);
        Assert.True(twin.IsAsynchronousRun);
        Assert.Equal(settled, twin.AliasRouteDecisions.Count);
    }

    private const string DeclaredAlgorithmBox = "Box = {\n  public M = Box\n  public Algorithm = 5\n  public V = 7\n}\n";

    private const string DeclaredAlgorithmChain = DeclaredAlgorithmBox + "A4 = Box\nA3 = A4.Algorithm\nA2 = A3.Algorithm\nA1 = A2.Algorithm\n";

    private const string NotACallReference = "Type mismatch: `Algorithm` requires a call reference, got numeric value 5";

    /// <summary>
    /// Reused decisions keep DECLARED <c>Algorithm</c> member precedence (<c>A3</c> selects the member, a static
    /// step; the links above take the intrinsic), repeated and aliased reads, and an activation's own
    /// aliases (the decision lives on the activation), on every route — the outcomes of the evaluator before
    /// route decisions were settled.
    /// </summary>
    public static TheoryData<string, string> RouteReuseCases() => new()
    {
        { DeclaredAlgorithmChain + "A1", $"err TypeMismatch: while evaluating dotCall .Algorithm of A2: {NotACallReference}" },
        { DeclaredAlgorithmChain + "A1, A1, A2", $"err TypeMismatch: while evaluating dotCall .Algorithm of A2: {NotACallReference}" },
        { DeclaredAlgorithmChain + "A1(2)", $"err TypeMismatch: while evaluating call to A1: {NotACallReference}" },
        { DeclaredAlgorithmChain + "B = A1\nB, A1", $"err TypeMismatch: while evaluating dotCall .Algorithm of A2: {NotACallReference}" },
        { DeclaredAlgorithmChain + "A4.Algorithm, A1.Algorithm", $"err TypeMismatch: while evaluating dotCall .Algorithm of A1: {NotACallReference}" },
        { DeclaredAlgorithmBox + "W(k) = {\n  A2 = Box\n  A1 = A2.Algorithm\n  A1\n}\nW(1), W(2)", "ok S[5, 5]" },
    };

    [Theory]
    [MemberData(nameof(RouteReuseCases))]
    public async Task AlgorithmRouteDecisions_ReuseKeepsEveryOutcome(string source, string expected)
        => Assert.Equal(expected, await Outcome(source));

    [Fact]
    public void AlgorithmRouteDecisions_RetryRechecksAnUnpublishedEarlierOutcome()
    {
        // A resolution's recorded re-entry failure loses to a later published outcome (NEED-09).
        // If another projection was pending in between, the retry must not keep anything based on that
        // failure. Compare its retry with a fresh walk of the same facts.
        var ctx = Evaluator.EvalCtx.Empty;
        ctx.Budget.DecideRuntimeAliasReach(true, false);
        var declared = new Algorithm.User(null, [], [], [], [new Expr.Num(7)]);
        var receiver = new Algorithm.User(null, [], [], [new Property("Algorithm", declared)], [new Expr.Num(0)]);
        var supplied = NeedCell.WithRuntimeProjection(
            () => throw new InvalidOperationException("No VALUE demand"),
            () => throw new InvalidOperationException("No VALUE demand"),
            () => EvalResult<Algorithm?>.Ok(receiver),
            () => new(EvalResult<Algorithm?>.Ok(receiver)), budget: ctx.Budget);
        ctx = ctx.WithNeedEnv([("f", supplied)]);
        var head = new Algorithm.Alias(null, [], [], new Expr.Param("f"));
        var link = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("H"), "Algorithm"));
        var parent = new ScopeCtx(null, [], [new Property("H", head)], ["f"])
        {
            Activation = ParameterActivation.Capture(["f"], ctx, []),
        };
        link = link with { Parent = parent };
        var resolve = typeof(Evaluator).GetMethod("ResolveAliasTarget",
            System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.NonPublic)!;
        EvalResult<Algorithm> Chase()
            => (EvalResult<Algorithm>)resolve.Invoke(null, [link, ctx, null])!;
        var record = new NeedCell.ResolutionRecord();
        record.RecordCallable(supplied, new EvalError.DemandCycle());
        var scope = NeedCell.EnterObservation(record);
        try
        {
            var pending = Chase();
            Assert.True(pending.IsError && NeedCell.IsObservationPending(pending.Error));
            Assert.Same(Evaluator.AliasBindingCell(link, ctx), scope.Pending);
        }
        finally { NeedCell.ExitObservation(scope); }

        // Since owner decision C2-1 a route decision reads the receiver's static structure and projects
        // nothing: H ends at the runtime parameter f, so the first walk settles a runtime route before any
        // projection, and the recorded failure cannot shape it.
        var settled = Assert.Single(parent.Activation.AliasRouteDecisions).Value;
        Assert.True(settled.IsRuntime);
        Assert.False(settled.ReadProjections);
        // The hand-set record lets the walk park on the link's projection. It has yet to project f.
        Assert.NotNull(record.ParkedChase);

        // Simulate the earlier flight completing before the pending projection's retry.
        Assert.Same(receiver, supplied.ProjectCallable().Value);
        var cell = Evaluator.AliasBindingCell(link, ctx);
        record.RecordCallable(cell, cell.ProjectCallable());
        scope = NeedCell.EnterObservation(record);
        EvalResult<Algorithm> retried;
        try { retried = Chase(); }
        finally { NeedCell.ExitObservation(scope); }
        record.ParkedChase = null;
        scope = NeedCell.EnterObservation(record);
        EvalResult<Algorithm> fresh;
        try { fresh = Chase(); }
        finally { NeedCell.ExitObservation(scope); }
        // The walk selects the receiver's declared `Algorithm` member (rule 1 of C2-1), now that the
        // row's `.Algorithm` spelling no longer refuses the runtime route.
        Assert.False(fresh.IsError);
        Assert.Same(declared.Output, Assert.IsType<Algorithm.User>(fresh.Value).Output);
        Assert.Equal(fresh, retried);
        Assert.Equal(settled, Assert.Single(parent.Activation.AliasRouteDecisions).Value);
    }

    /// <summary>
    /// A host-built 2,000-hop chain (no front end): the evaluator normalizes it iteratively, once per
    /// binding scope, and the pre-evaluation gate rejects a host-built CYCLE structurally.
    /// </summary>
    [Fact]
    public void HostBuiltChains_NormalizeAndHostBuiltCycles_AreRejectedStructurally()
    {
        const int Hops = 2_000;
        static Algorithm.User Root(IEnumerable<Property> aliases, Expr output)
            => new(
                null,
                [],
                [],
                [new Property("F", new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Binary(BinaryOp.Mul, new Expr.Param("x"), new Expr.Num(3))])),
                    .. aliases],
                [output]);

        var chain = Enumerable.Range(0, Hops).Select(i => new Property(
            $"A{i}", new Algorithm.Alias(null, [], [], new Expr.Resolve(i == 0 ? "F" : $"A{i - 1}"))));
        var call = new Expr.Call(new Expr.Resolve($"A{Hops - 1}"), [new Expr.Num(5)]);
        var normalized = OnOneMebibyteStack(() => Evaluator.Run(new Expr.AlgorithmExpr(Root(chain, call))));
        Assert.False(normalized.IsError, normalized.IsError ? normalized.Error.ToString() : null);

        // A cycle closed at the far end of the same chain.
        var cyclic = Enumerable.Range(0, Hops).Select(i => new Property(
            $"A{i}", new Algorithm.Alias(null, [], [], new Expr.Resolve(i == 0 ? $"A{Hops - 1}" : $"A{i - 1}"))));
        var rejected = OnOneMebibyteStack(() => Evaluator.Run(new Expr.AlgorithmExpr(Root(cyclic, call))));
        Assert.True(rejected.IsError);
        var illegal = Assert.IsType<EvalError.IllegalInEval>(rejected.Error);
        Assert.Equal(Evaluator.AliasCycleMessage, illegal.Reason);

        // A target that is no static path is rejected the same way.
        var notStatic = Evaluator.Run(new Expr.AlgorithmExpr(Root(
            [new Property("A", new Algorithm.Alias(null, [], [], new Expr.Num(1)))],
            new Expr.Call(new Expr.Resolve("A"), []))));
        Assert.IsType<EvalError.IllegalInEval>(notStatic.Error);
    }

    [Fact]
    public void HostBuiltCycleThroughAnOpen_IsCaughtByTheRuntimeChase()
    {
        // The static gate follows names and declared members only; a cycle closed through an `open`
        // is caught when the chase revisits an alias in the same resolving scope — never a hang.
        var lib = new Algorithm.User(null, [], [], [new Property("X", new Algorithm.Alias(null, [], [], new Expr.Resolve("A")), IsPublic: true)], []);
        var root = new Algorithm.User(
            null,
            [],
            [new Expr.Resolve("Lib")],
            [new Property("Lib", lib), new Property("A", new Algorithm.Alias(null, [], [], new Expr.Resolve("X")))],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(1)])]);
        var result = OnOneMebibyteStack(() => Evaluator.Run(new Expr.AlgorithmExpr(root)));
        Assert.True(result.IsError);
        var error = result.Error;
        while (error is EvalError.WithContext withContext)
            error = withContext.Inner;
        Assert.Equal(Evaluator.AliasCycleMessage, Assert.IsType<EvalError.IllegalInEval>(error).Reason);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task SharedHostAlias_CycleValidationDependsOnItsScope_NotVisitOrder(bool cyclicFirst)
    {
        var span = new SourceSpan(7, 3, 7, 4);
        var shared = new Algorithm.Alias(null, [], [], new Expr.Resolve("F") { Span = span });
        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var safe = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("F", terminal)], []);
        var cyclic = new Algorithm.User(null, [], [],
            [new Property("A", shared), new Property("F", new Algorithm.Alias(null, [], [], new Expr.Resolve("A") { Span = span }))], []);
        Property[] owners = cyclicFirst
            ? [new Property("Cyclic", cyclic), new Property("Safe", safe)]
            : [new Property("Safe", safe), new Property("Cyclic", cyclic)];
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], owners, [new Expr.Num(99)]));

        var sync = Evaluator.Run(program);
        Assert.True(sync.IsError);
        var rejection = Assert.IsType<EvalError.IllegalInEval>(sync.Error);
        Assert.Equal(Evaluator.AliasCycleMessage, rejection.Reason);
        Assert.Equal(span, rejection.Span);

        var asyncResult = await Evaluator.RunAsync(program, zeroArgPropertyResultCache: new KatLang.Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(asyncResult.IsError);
        Assert.Equal(rejection, asyncResult.Error);
    }

    [Fact]
    public async Task SharedHostAlias_RevisitedInADifferentScope_IsNotACycle()
    {
        var shared = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var lib = new Algorithm.User(null, [], [], [new Property("A", shared), new Property("F", terminal)], []);
        var indirect = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("Lib"), "A", null));
        var root = new Algorithm.User(null, [], [],
            [new Property("A", shared), new Property("F", indirect), new Property("Lib", lib)],
            [new Expr.Call(new Expr.Resolve("A"), [new Expr.Num(5)])]);
        var program = new Expr.AlgorithmExpr(root);

        var sync = Evaluator.Run(program);
        Assert.False(sync.IsError, sync.IsError ? sync.Error.ToString() : null);
        Assert.Equal(new Result.Atom(5), sync.Value);
        var asyncResult = await Evaluator.RunAsync(program, zeroArgPropertyResultCache: new KatLang.Evaluation.Caching.RunScopedAsyncZeroArgPropertyResultCache());
        Assert.False(asyncResult.IsError, asyncResult.IsError ? asyncResult.Error.ToString() : null);
        Assert.Equal(sync.Value, asyncResult.Value);
    }

    [Fact]
    public void SharedHostAlias_InsideSharedContainers_IsValidatedInEachScope()
    {
        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var left = new Algorithm.User(null, [], [],
            [new Property("A", new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("F"), "B", null)))], []);
        var right = new Algorithm.User(null, [], [],
            [new Property("B", new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("Left"), "A", null)))], []);
        var safeTarget = new Algorithm.User(null, [], [], [new Property("B", terminal)], []);
        var safe = new Algorithm.User(null, [], [],
            [new Property("Left", left), new Property("Right", right), new Property("F", safeTarget)], []);
        var cyclic = new Algorithm.User(null, [], [],
            [new Property("Left", left), new Property("Right", right), new Property("F", right)], []);
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("Safe", safe), new Property("Cyclic", cyclic)], [new Expr.Num(99)]));

        var result = Evaluator.Run(program);
        Assert.True(result.IsError);
        Assert.Equal(Evaluator.AliasCycleMessage, Assert.IsType<EvalError.IllegalInEval>(result.Error).Reason);
    }

    [Theory]
    [InlineData(9)]
    [InlineData(18)]
    [InlineData(30)]
    public void SharedHostAlias_UnrelatedScopeDeclarations_DoNotMultiplyValidationPaths(int depth)
    {
        Algorithm shared = new Algorithm.Alias(null, [], [], new Expr.Resolve("F"));
        for (var level = 0; level < depth; level++)
        {
            var block = new Expr.AlgorithmExpr(shared);
            var left = new Algorithm.User(null, [], [], [new Property("LeftMarker", new Algorithm.User(null, [], [], [], [new Expr.Num(1)]))], [block]);
            var right = new Algorithm.User(null, [], [], [new Property("RightMarker", new Algorithm.User(null, [], [], [], [new Expr.Num(2)]))], [block]);
            shared = new Algorithm.User(null, [], [], [new Property("Left", left), new Property("Right", right)], []);
        }

        var terminal = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], [new Expr.Param("x")]);
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
            [new Property("F", terminal), new Property("Diamond", shared)], [new Expr.Num(99)]));
        var observations = new FrontEndTraversalObservations();
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(program, observations));
        Assert.InRange(observations.WalkerAlgorithmExpansions, 1, 12 * depth);
    }
}
