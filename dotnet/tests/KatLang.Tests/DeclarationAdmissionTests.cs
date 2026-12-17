using System.Globalization;
using System.Numerics;
using KatLang.Evaluation.Caching;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE ONE DECLARATION RULE (owner decision of 2026-12-10, option B-2) at the public admission of a host-submitted
/// program: ONE DECLARATION IDENTITY (<see cref="Algorithm.Declaration"/>) IS ONE WRITTEN DECLARATION
/// (<see cref="WrittenDeclarations"/>). A host that copies an algorithm (<c>with</c>, which keeps the identity) and
/// changes anything written, wherever the copy is declared, is refused before evaluation with a message naming the
/// first differing part and the correction; the same program with the changed algorithm constructed anew runs.
/// <para>ONE TABLE, keyed by the differing part (<see cref="DeclarationField"/>; <c>null</c> for an admitted control):
/// every row runs on every prebuilt-AST entry, synchronous and asynchronous (<see cref="Route"/>), which must agree;
/// a refused row charges no evaluation step and is the validation entry's violation of its field. The rows hold the
/// review's witnesses under their ids (<c>docs/design/rule-consolidation-review-2026-12.md</c>: Review-B1, B-T1…B-T6,
/// B-C1…B-C4, B-W1, B-V1…B-V4, X-B1…X-B5), the SYN variants of the source report and the field witnesses of
/// HP-34, HP-36, HP-37, HP-38 and HP-42.</para>
/// <para>A BODY THAT JOINS THE PROGRAM AFTER ADMISSION, a deferred branch's materialization (B2c; owner decision of
/// 2026-12-09, option 1), is compared by the same rule where it joins, with the same messages
/// (<c>DeclarationAdmissionJoiningBodyTests.cs</c>, this class): those cases are no rows, because only the asynchronous
/// entries evaluate a program with deferred regions (the synchronous ones refuse it before evaluating anything) and the
/// comparison runs at the branch's selection, not at admission.</para>
/// Lean: <c>CoreTests/AliasDeclarationIdentity.lean</c>, <c>CoreTests/DeclarationIdentityCoherence.lean</c> and
/// <c>CoreTests/DeclarationStructure.lean</c>; the differential rows are HP-34, HP-36, HP-37, HP-38 and HP-42.
/// </summary>
public sealed partial class DeclarationAdmissionTests
{
    // ----- routes ------------------------------------------------------------------------------

    /// <summary>
    /// The entries a prebuilt AST is run through: the public synchronous ones (<c>Run</c>, <c>RunFlat</c>, the
    /// cancellable <c>Run</c>), the public asynchronous ones (<c>RunAsync</c>, <c>RunFlatAsync</c>), the counted funnels
    /// they share (generic and optimized, and the top-level-property funnel the source engine evaluates through), and
    /// the asynchronous twin, forced and suspending.
    /// </summary>
    internal enum Route { Plain, Flat, Generic, Optimized, TopLevel, Cancellable, Async, FlatAsync, ForcedTwin, SuspendingTwin }

    internal static readonly Route[] AllRoutes = Enum.GetValues<Route>();

    internal static string Describe(EvalResult<Result> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value) : DescribeError(result.Error);

    private static string Describe(EvalResult<Evaluator.CountedResult> result)
        => result.IsOk ? "ok " + SemanticExplorerHarness.Neutral(result.Value.Value) : DescribeError(result.Error);

    private static string DescribeError(EvalError error)
        => error is EvalError.IllegalInEval illegal
            ? "illegal " + illegal.Reason
            : "err " + SemanticExplorerHarness.ErrorCategory(error);

    /// <summary>The outcome on <paramref name="route"/>, and the evaluation steps the run charged (null: not observed).</summary>
    internal static async Task<(string Outcome, long? Steps)> Run(Route route, Expr expr)
    {
        switch (route)
        {
            case Route.Plain:
                return (Describe(Evaluator.Run(expr)), null);
            case Route.Flat:
            {
                var flat = Evaluator.RunFlat(expr);
                return (flat.IsOk ? "ok-flat" : DescribeError(flat.Error), null);
            }
            case Route.Generic or Route.Optimized:
            {
                var (result, budget) = Evaluator.RunCountedObserved(expr, enableOptimizations: route is Route.Optimized);
                return (Describe(result), budget.ConsumedSteps);
            }
            case Route.TopLevel:
            {
                var result = Evaluator.RunCountedWithTopLevelProperties(expr, ["A"], UncachedZeroArgPropertyResultCache.Instance);
                return (result.IsOk ? "ok-top" : DescribeError(result.Error), null);
            }
            case Route.Cancellable:
            {
                using var cancellation = new CancellationTokenSource();
                return (Describe(Evaluator.Run(expr, limits: null, cancellation.Token)), null);
            }
            case Route.Async:
                return (Describe(await Evaluator.RunAsync(expr)), null);
            case Route.FlatAsync:
            {
                var flat = await Evaluator.RunFlatAsync(expr);
                return (flat.IsOk ? "ok-flat" : DescribeError(flat.Error), null);
            }
            default:
            {
                IZeroArgPropertyResultCache cache = route is Route.SuspendingTwin
                    ? new SuspendingAsyncZeroArgPropertyResultCache()
                    : new RunScopedAsyncZeroArgPropertyResultCache();
                var (result, budget) = await AsyncEvaluationHarness.Complete(
                    Evaluator.RunCountedObservedAsync(expr, zeroArgPropertyResultCache: cache));
                return (Describe(result), budget.ConsumedSteps);
            }
        }
    }

    /// <summary>What <paramref name="route"/> shows of <paramref name="outcome"/>: the flat and top-level entries show
    /// that a run succeeded, and every entry shows a failure alike.</summary>
    internal static string Expected(Route route, string outcome)
        => !outcome.StartsWith("ok ", StringComparison.Ordinal) ? outcome
            : route switch { Route.Flat or Route.FlatAsync => "ok-flat", Route.TopLevel => "ok-top", _ => outcome };

    // ----- the refusals, word for word (Lean `declarationConflictMessage`) ------------------------

    internal static string AliasTargetMessage(string first, string second)
        => $"callable aliases with targets {first} and {second} share one declaration identity; "
            + "give the changed copy a fresh declaration identity (construct a new alias instead of copying one and changing its target)";

    private static string AliasMessage(string target, string difference, string change)
        => $"callable aliases with target {target} share one declaration identity but differ in "
            + $"{difference}; give the changed copy a fresh declaration identity "
            + $"(construct a new alias instead of copying one and changing {change})";

    private static string AlgorithmMessage(string difference, string change)
        => $"algorithms that share one declaration identity differ in {difference}; one algorithm declaration must "
            + "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm "
            + $"instead of copying one and changing {change})";

    internal static readonly string SynMessage = AliasTargetMessage("R.m", "C");

    internal static string AliasKindMessage(string target, bool firstIsReference = true)
        => AliasMessage(target, firstIsReference
            ? "kind (the first is a transparent reference, the other a structural forwarding carrier)"
            : "kind (the first is a structural forwarding carrier, the other a transparent reference)", "its kind");

    internal static string AliasOpensMessage(string target) => AliasMessage(target, "their open targets", "its open targets");

    internal static string AliasDeclarationsMessage(string target) => AliasMessage(target, "their own declarations", "its declarations");

    internal static string KindMessage(string first, string second)
        => AlgorithmMessage($"kind (the first is {first}, the other {second})", "its kind");

    internal static readonly string ParametersMessage = AlgorithmMessage("their parameters", "its parameters");

    internal static readonly string OutputMessage = AlgorithmMessage("their output rows", "its output rows");

    internal static readonly string BranchesMessage = AlgorithmMessage("their branches", "its branches");

    internal static readonly string OpensMessage = AlgorithmMessage("their open targets", "its open targets");

    internal static readonly string DeclarationsMessage = AlgorithmMessage("their own declarations", "its declarations");

    // ----- builders ----------------------------------------------------------------------------

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr Dot(Expr target, string member) => new Expr.DotCall(target, member);
    private static Expr Add(Expr left, Expr right) => new Expr.Binary(BinaryOp.Add, left, right);
    private static Expr Call(string name, params Expr[] args) => new Expr.Call(R(name), OutputBundle.From(args));
    private static Expr Tick() => new Expr.Call(R("tick"), []);
    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], OutputBundle.From(rows));
    private static Algorithm.User Level(IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], [], properties, OutputBundle.From(rows));
    private static Algorithm.User Opening(IReadOnlyList<Expr> opens, IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], opens, properties, OutputBundle.From(rows));
    private static Expr Root(IReadOnlyList<Property> properties, params Expr[] rows) => new Expr.AlgorithmExpr(Level(properties, rows));
    private static Algorithm.Alias AliasTo(Expr target) => new(null, [], [], target);
    private static Property Public(string name, Algorithm value) => new(name, value, IsPublic: true);
    private static Decimal128 Literal(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);

    // ── the SYN witnesses (the source report): A = R.m, and R a copy of A with the target C ──

    /// <summary><c>{ public q = 7 ⏎ 5 }</c>.</summary>
    private static Algorithm.User Five() => Level([Public("q", Body(N(7)))], N(5));

    /// <summary><c>C = { public m = … ⏎ 0 }</c>.</summary>
    private static Algorithm.User Holder(Algorithm member, params Property[] more) => Level([Public("m", member), .. more], N(0));

    private static Algorithm.User FiveHolder() => Holder(Five());

    /// <summary>A member <c>m</c> that is a structural carrier <c>{ G }</c> of an outputless <c>G</c>.</summary>
    private static Algorithm.User CarrierHolder()
        => Holder(new Algorithm.Alias(null, [], [], R("G")) { IsReference = false },
            Public("G", new Algorithm.User(null, [], [], [new Property("X", Body(N(1)))], [])));

    private static Algorithm.User TickHolder() => Holder(Body(Tick()));

    /// <summary><c>A = R.m</c> and <c>R = C</c>, a record copy of <c>A</c> (SYN_W) or constructed anew (SYN_C1).</summary>
    private static (Algorithm.Alias A, Algorithm.Alias R) Syn(bool fresh)
    {
        var a = AliasTo(Dot(R("R"), "m"));
        return (a, fresh ? AliasTo(R("C")) : a with { Target = R("C") });
    }

    private static Expr SynRoot(bool fresh, Algorithm c, params Expr[] rows)
    {
        var (a, r) = Syn(fresh);
        return Root([new("A", a), new("R", r), new("C", c)], rows);
    }

    /// <summary>The level as the body of <c>F(y)</c>, called once, with a property <c>P = A</c> read detached.</summary>
    private static Expr SynInF(bool fresh, Expr row)
    {
        var (a, r) = Syn(fresh);
        var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [],
            [new("A", a), new("R", r), new("C", FiveHolder()), new("P", Body(R("A")))], [row]) { HasExplicitParameterList = true };
        return Root([new("F", body)], Call("F", N(1)));
    }

    // ── the alias fields: aliases of the written target G ──

    /// <summary><c>{ public X = v ⏎ 0 }</c>.</summary>
    private static Algorithm.User GWith(int v) => Level([Public("X", Body(N(v)))], N(0));

    /// <summary><c>{ public G = { public X = v ⏎ 0 } ⏎ 0 }</c>, a library an alias can open.</summary>
    private static Algorithm.User Library(int v) => Level([Public("G", GWith(v))], N(0));

    private static Expr ReadX(string alias) => Dot(R(alias), "X");

    /// <summary>A reference <c>A = G</c>.</summary>
    private static Algorithm.Alias Reference(params Expr[] opens) => new(null, opens, [], R("G"));

    /// <summary>A carrier <c>A = { G }</c> with the own declarations <paramref name="members"/>.</summary>
    private static Algorithm.Alias Carrier(params Property[] members) => new(null, [], members, R("G")) { IsReference = false };

    private static Property PublicX(int v) => Public("X", Body(N(v)));

    /// <summary>The level holding <c>G = { public X = 1 }</c>, <c>A</c> and <c>B</c>, reading <c>A.X</c> and <c>B.X</c>.</summary>
    private static Expr KindLevel(Algorithm a, Algorithm b, params Expr[] firstRows)
        => Root([new("G", GWith(1)), new("A", a), new("B", b)], [.. firstRows, ReadX("A"), ReadX("B")]);

    /// <summary>The level holding the libraries <c>L1</c> and <c>L2</c>, <c>A</c> and <c>B</c>, but no <c>G</c>.</summary>
    private static Expr OpenLevel(Algorithm a, Algorithm b)
        => Root([new("L1", Library(1)), new("L2", Library(2)), new("A", a), new("B", b)], ReadX("A"), ReadX("B"));

    // ── numbers in a target ──

    /// <summary><c>R.m</c> whose dot edge falls back to the literal <paramref name="fallback"/>: a static target holding a number.</summary>
    private static Expr.DotCall MemberOr(Decimal128 fallback) => new(R("R"), "m") { LexicalFallback = new Expr.Num(fallback) };

    private static Decimal128 FromBits(ulong upper, ulong lower = 0)
        => System.Runtime.CompilerServices.Unsafe.BitCast<UInt128, Decimal128>(new UInt128(upper, lower));

    private static Decimal128 QuietNaN() => FromBits(0x7C00_0000_0000_0000);

    private static Decimal128 QuietNaNWithPayload() => FromBits(0x7C00_0000_0000_0000, 1);

    /// <summary>The level holding <c>A</c>, <c>B</c> and <c>R = { public m = … }</c>, reading <c>A + B</c>.</summary>
    private static Expr LiteralLevel(Algorithm.Alias a, Algorithm.Alias b)
        => Root([new("A", a), new("B", b), new("R", FiveHolder())], Add(R("A"), R("B")));

    // ── standalone algorithms: A = 10, and B a copy of A that returns 20 ──

    private static (Algorithm.User A, Algorithm.User B) Bodies(bool fresh)
    {
        var a = Body(N(10));
        return (a, fresh ? Body(N(20)) : a with { Output = OutputBundle.From([N(20)]) });
    }

    private static Algorithm.User Function(string parameter, Expr row)
        => new(null, Algorithm.NormalParameters([parameter]), [], [], OutputBundle.From([row]));

    // A host scope that declares V = value.
    private static ScopeCtx Host(int value) => new(null, [], [new Property("V", Body(N(value)))]);

    // A block with the public member Run = V, pre-wired under a host scope that declares V = value.
    private static Algorithm.User PreWiredBlock(int value) => new(Host(value), [], [], [Public("Run", Body(R("V")))], OutputBundle.Empty);

    // HP-42j/l: A opens a block pre-wired under V = 10 and reads its Run through Y; B is A's copy (or, fresh, a new
    // declaration) that opens `other` of that block instead. The rows read A and B.
    private static Expr PreWiredOpens(bool fresh, Func<Algorithm.User, Algorithm.User> other)
    {
        var block = PreWiredBlock(10);
        var reader = Opening([new Expr.AlgorithmExpr(block)], [new("Y", Body(R("Run")))], R("Y"));
        IReadOnlyList<Expr> opens = [new Expr.AlgorithmExpr(other(block))];
        var copy = fresh ? Opening(opens, [new("Y", Body(R("Run")))], R("Y")) : reader with { Opens = opens };
        return Root([new("A", reader), new("B", copy)], R("A"), R("B"));
    }

    // HP-42k: A holds the member Z = 5 pre-wired under V = 10; B is A's copy (or, fresh, a new declaration) whose Z is the
    // member's copy pre-wired under V = 20. Z reads nothing of its parent.
    private static Expr PreWiredMember(bool fresh)
    {
        var z = new Algorithm.User(Host(10), [], [], [], OutputBundle.From([N(5)]));
        var owner = Level([new("Z", z)], R("Z"));
        IReadOnlyList<Property> rewired = [new("Z", z with { Parent = Host(20) })];
        return Root([new("A", owner), new("B", fresh ? Level(rewired, R("Z")) : owner with { Properties = rewired })], R("A"), R("B"));
    }

    // ----- THE TABLE -----------------------------------------------------------------------------

    /// <summary>
    /// One row: a host-built program, the part of the written declaration its changed copy differs in (null: the
    /// program is admitted) and the outcome, the refusal's message or the admitted run's result.
    /// </summary>
    internal sealed record Row(DeclarationField? Field, Func<Expr> Program, string Outcome);

    internal static readonly Dictionary<string, Row> Table = BuildTable();

    private static Dictionary<string, Row> BuildTable()
    {
        var table = new Dictionary<string, Row>();
        void Refused(string name, DeclarationField field, string message, Func<Expr> program)
            => table.Add(name, new(field, program, "illegal " + message));
        void Admitted(string name, string outcome, Func<Expr> program) => table.Add(name, new(null, program, outcome));
        // A program for a copied (refused) or newly constructed (admitted) second algorithm.
        void Pair(string name, DeclarationField field, string message, string fresh, Func<bool, Expr> program)
        {
            Refused(name, field, message, () => program(false));
            Admitted(name + ", constructed anew", fresh, () => program(true));
        }

        // ── The scope a written block is pre-wired under (owner decision 2026-12-11) ─────────────────
        // A block a declaration writes is compared by its declaration and by the ScopeCtx object a host pre-wired it
        // under, or none (WrittenDeclarations.SameBlock; Lean `sameBlockWiring`), in every part that writes a block. The
        // evaluator keeps a pre-wired `open` target's parent and no key reads it apart from the declaration that writes
        // the block, so before the decision the copy of HP-42j shared A's cached Y and read (10, 10) where Lean read
        // (10, 20) (the Codex review's finding 1). The copy's own parent stays wiring (B-W1, HP-42g, HP-42i).
        Pair("HP-42j: open target pre-wired under another host parent", DeclarationField.Opens, OpensMessage, "ok S[10, 20]",
            fresh => PreWiredOpens(fresh, block => block with { Parent = Host(20) }));
        Refused("open target pre-wired in the first copy only", DeclarationField.Opens, OpensMessage,
            () => PreWiredOpens(false, block => block with { Parent = null }));
        Admitted("HP-42l: open target's record copy under the same host parent object", "ok S[10, 10]",
            () => PreWiredOpens(false, block => block with { }));
        Pair("HP-42k: member pre-wired under another host parent", DeclarationField.Declarations, DeclarationsMessage, "ok S[5, 5]",
            PreWiredMember);
        Refused("block row pre-wired under another host parent", DeclarationField.Output, OutputMessage, () =>
        {
            var block = PreWiredBlock(10);
            var writer = Body(new Expr.AlgorithmExpr(block));
            return Root([new("A", writer), new("B", writer with { Output = OutputBundle.From([new Expr.AlgorithmExpr(block with { Parent = Host(20) })]) })],
                N(0));
        });
        Refused("branch body pre-wired under another host parent", DeclarationField.Branches, BranchesMessage, () =>
        {
            var body = PreWiredBlock(10) with { Output = OutputBundle.From([R("V")]) };
            var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), body)]);
            return Root([new("F", family), new("G", family with { Branches = [new CondBranch(new Pattern.Bind("x"), body with { Parent = Host(20) })] })],
                Call("F", N(0)), Call("G", N(0)));
        });
        Refused("alias's own open target pre-wired under another host parent", DeclarationField.AliasOpens, AliasOpensMessage("Run"), () =>
        {
            var block = PreWiredBlock(10);
            var alias = new Algorithm.Alias(null, [new Expr.AlgorithmExpr(block)], [], R("Run"));
            return Root([new("A", alias), new("B", alias with { Opens = [new Expr.AlgorithmExpr(block with { Parent = Host(20) })] })], N(0));
        });

        // ── AliasTarget ───────────────────────────────────────────────────────────────────────────
        // SYN_W / SYN_C1: before the rule a bare read of A returned 5 with the copy, while Lean reported an alias cycle.
        Pair("SYN: bare A", DeclarationField.AliasTarget, SynMessage, "ok 5", fresh => SynRoot(fresh, FiveHolder(), R("A")));
        Pair("SYN: A()", DeclarationField.AliasTarget, SynMessage, "ok 5",
            fresh => SynRoot(fresh, FiveHolder(), new Expr.Call(R("A"), [])));
        Pair("SYN: A.q", DeclarationField.AliasTarget, SynMessage, "ok 7", fresh => SynRoot(fresh, FiveHolder(), Dot(R("A"), "q")));
        Pair("SYN: A + 1", DeclarationField.AliasTarget, SynMessage, "ok 6", fresh => SynRoot(fresh, FiveHolder(), Add(R("A"), N(1))));
        // The chase ends at a structural carrier: read bare and spread.
        Pair("SYN: carrier A", DeclarationField.AliasTarget, SynMessage, "err missingOutput",
            fresh => SynRoot(fresh, CarrierHolder(), R("A")));
        Pair("SYN: carrier [A*]", DeclarationField.AliasTarget, SynMessage, "err missingOutput",
            fresh => SynRoot(fresh, CarrierHolder(), new Expr.ListLiteral([new Expr.SequenceSpread(R("A"))])));
        // Publication-sensitive: `A(), C.m` over a ticking member publishes one owner when admitted.
        Pair("SYN: tick A(), C.m", DeclarationField.AliasTarget, SynMessage, "ok S[1, 1]",
            fresh => SynRoot(fresh, TickHolder(), new Expr.Call(R("A"), []), Dot(R("C"), "m")));
        // Inside an activation: attached (a row reads A) and detached (the property P = A).
        Pair("SYN: F attached", DeclarationField.AliasTarget, SynMessage, "ok 5", fresh => SynInF(fresh, R("A")));
        Pair("SYN: F detached", DeclarationField.AliasTarget, SynMessage, "ok 5", fresh => SynInF(fresh, R("P")));
        // B-T2: two aliases of one declaration in one level.
        Pair("B-T2: alias target in one level", DeclarationField.AliasTarget, AliasTargetMessage("F", "G"), "ok S[1, 2]", fresh =>
        {
            var a = AliasTo(R("F"));
            return Root([new("F", Body(N(1))), new("G", Body(N(2))), new("A", a), new("B", fresh ? AliasTo(R("G")) : a with { Target = R("G") })],
                R("A"), R("B"));
        });
        // Review-B1: L and R each declare A and return it; the second A is a copy with another target. The two are
        // declared in two levels: before the rule the rows gave (1, 2), since only one level's aliases were compared.
        Pair("Review-B1: alias target across two declaring levels", DeclarationField.AliasTarget, AliasTargetMessage("One", "Two"),
            "ok S[1, 2]", fresh =>
            {
                var a = AliasTo(R("One"));
                var copy = fresh ? AliasTo(R("Two")) : a with { Target = R("Two") };
                return Root([new("One", Body(N(1))), new("Two", Body(N(2))),
                    new("L", Level([new("A", a)], R("A"))), new("R", Level([new("A", copy)], R("A")))], R("L"), R("R"));
            });
        Pair("alias target in a nested level", DeclarationField.AliasTarget, AliasTargetMessage("C", "D"), "ok 14", fresh =>
        {
            var a = AliasTo(R("C"));
            var nested = Level([new("A", fresh ? AliasTo(R("D")) : a with { Target = R("D") })], R("A"));
            return Root([new("A", a), new("C", Five()), new("D", Body(N(9))), new("L", nested)], Add(R("A"), R("L")));
        });
        // B-T6 in a target: the stored representation of a number is part of what is written.
        Refused("B-T6: static target, copy's fallback 1 written as 1.0", DeclarationField.AliasTarget, AliasTargetMessage("R.m", "R.m"), () =>
        {
            var a = AliasTo(MemberOr(1));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1.0")) });
        });
        Refused("B-T6: static target, copy's fallback 1000 written as 1e3", DeclarationField.AliasTarget, AliasTargetMessage("R.m", "R.m"), () =>
        {
            var a = AliasTo(MemberOr(Literal("1000")));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1e3")) });
        });
        Admitted("static target, copy's fallback rebuilt in one representation", "ok 10", () =>
        {
            var a = AliasTo(MemberOr(1));
            return LiteralLevel(a, a with { Target = MemberOr(Literal("1")) });
        });
        Admitted("static target, alias constructed anew with the fallback 1.0", "ok 10",
            () => LiteralLevel(AliasTo(MemberOr(1)), AliasTo(MemberOr(Literal("1.0")))));
        // A literal target, which the walk refuses as no static path: the conflict precedes the walk, and a pair that is
        // one written declaration (one representation), or two declarations, still reaches the walk's refusal.
        Refused("literal target, copy's 1 written as 1.0", DeclarationField.AliasTarget, AliasTargetMessage("(num)", "(num)"), () =>
        {
            var a = AliasTo(new Expr.Num(1));
            return LiteralLevel(a, a with { Target = new Expr.Num(Literal("1.0")) });
        });
        Refused("literal target, copy's 0 written as -0", DeclarationField.AliasTarget, AliasTargetMessage("(num)", "(num)"), () =>
        {
            var a = AliasTo(new Expr.Num(Decimal128.Zero));
            return LiteralLevel(a, a with { Target = new Expr.Num(Decimal128.NegativeZero) });
        });
        Refused("literal target, copy's NaN with another payload", DeclarationField.AliasTarget, AliasTargetMessage("(num)", "(num)"), () =>
        {
            var a = AliasTo(new Expr.Num(QuietNaN()));
            return LiteralLevel(a, a with { Target = new Expr.Num(QuietNaNWithPayload()) });
        });
        Admitted("literal target, copy's 1 rebuilt in one representation",
            "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1)), () =>
            {
                var a = AliasTo(new Expr.Num(1));
                return LiteralLevel(a, a with { Target = new Expr.Num(Literal("1")) });
            });
        Admitted("literal target, copy's identical NaN",
            "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(QuietNaN())), () =>
            {
                var a = AliasTo(new Expr.Num(QuietNaN()));
                return LiteralLevel(a, a with { Target = new Expr.Num(QuietNaN()) });
            });
        Admitted("literal target, alias constructed anew with 1.0",
            "illegal " + Evaluator.AliasTargetNotStaticPathMessage(new Expr.Num(1)),
            () => LiteralLevel(AliasTo(new Expr.Num(1)), AliasTo(new Expr.Num(Literal("1.0")))));
        // Consistent reuse (B-C2, B-C3): one object twice, an unchanged copy, a copy whose target is written alike.
        foreach (var (name, second) in new (string, Func<Algorithm.Alias, Algorithm>)[]
                 {
                     ("one alias object twice", a => a),
                     ("B-C2: unchanged alias copy", a => a with { }),
                     ("B-C3: alias copy with its target rebuilt alike", a => a with { Target = R("C") }),
                 })
        {
            Admitted(name, "ok 10", () =>
            {
                var a = AliasTo(R("C"));
                return Root([new("A", a), new("B", second(a)), new("C", Five())], Add(R("A"), R("B")));
            });
        }
        // Each activation of one level is its own binding: its C ticks once and A + A reads it twice (1 + 1, then 2 + 2).
        Admitted("one level in two activations", "ok 6", () =>
        {
            var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [],
                [new("A", AliasTo(R("C"))), new("C", Body(Tick()))], [Add(R("A"), R("A"))]) { HasExplicitParameterList = true };
            return Root([new("F", body)], Add(Call("F", N(1)), Call("F", N(2))));
        });
        // Source positions are no part of what is written: two declarations share a target position and a spelling, and
        // a copy's target moved only in position.
        Admitted("shared source positions and a moved target", "ok 19", () =>
        {
            var span = new SourceSpan(new SourcePosition(1, 5), new SourcePosition(1, 6));
            var other = new SourceSpan(new SourcePosition(7, 1), new SourcePosition(7, 2));
            var first = AliasTo(new Expr.Resolve("C") { Span = span });
            var second = AliasTo(new Expr.Resolve("D") { Span = span });
            var moved = first with { Target = new Expr.Resolve("C") { Span = other } };
            return Root([new("A", first), new("B", second), new("E", moved), new("C", Five()), new("D", Body(N(9)))],
                Add(Add(R("A"), R("B")), R("E")));
        });

        // ── AliasKind (B-T3): the kind decides where A.X looks for X ──────────────────────────────
        Refused("B-T3: reference copied into a carrier", DeclarationField.AliasKind, AliasKindMessage("G"), () =>
        {
            var a = Reference();
            return KindLevel(a, a with { IsReference = false });
        });
        Refused("B-T3: carrier copied into a reference", DeclarationField.AliasKind, AliasKindMessage("G", firstIsReference: false), () =>
        {
            var a = Carrier();
            return KindLevel(a, a with { IsReference = true });
        });
        // Refused before evaluation and publication although a row would tick first.
        Refused("alias kind behind a tick", DeclarationField.AliasKind, AliasKindMessage("G"), () =>
        {
            var a = Reference();
            return KindLevel(a, a with { IsReference = false }, Tick());
        });
        // The carrier copy declared in a nested level: before the rule another binding, (1, 2).
        Pair("alias kind in a nested level", DeclarationField.AliasKind, AliasKindMessage("G"), "ok S[1, 2]", fresh =>
        {
            var a = Reference();
            var nested = Level([new("G", GWith(1)), new("B", fresh ? Carrier(PublicX(2)) : a with { IsReference = false, Properties = [PublicX(2)] })],
                ReadX("B"));
            return Root([new("G", GWith(1)), new("A", a), new("L", nested)], ReadX("A"), R("L"));
        });
        Admitted("carrier constructed anew, without X", "err unknownName", () => KindLevel(Reference(), Carrier()));
        Admitted("carrier constructed anew, with its own X", "ok S[1, 2]", () => KindLevel(Reference(), Carrier(PublicX(2))));
        Admitted("alias kind set to its own value", "ok S[1, 1]", () =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { IsReference = false });
        });
        Admitted("one reference object twice", "ok S[1, 1]", () =>
        {
            var a = Reference();
            return KindLevel(a, a);
        });
        Admitted("unchanged reference copy", "ok S[1, 1]", () =>
        {
            var a = Reference();
            return KindLevel(a, a with { });
        });

        // ── AliasOpens (B-T4): the alias's own open decides which G its target names ──────────────
        Pair("B-T4: alias open changed", DeclarationField.AliasOpens, AliasOpensMessage("G"), "ok S[1, 2]", fresh =>
        {
            var a = Reference(R("L1"));
            return OpenLevel(a, fresh ? Reference(R("L2")) : a with { Opens = [R("L2")] });
        });
        Refused("B-T4: alias open added", DeclarationField.AliasOpens, AliasOpensMessage("G"), () =>
        {
            var a = Reference(R("L1"));
            return OpenLevel(a, a with { Opens = [R("L1"), R("L2")] });
        });
        Admitted("alias open list rebuilt alike", "ok S[1, 1]", () =>
        {
            var a = Reference(R("L1"));
            return OpenLevel(a, a with { Opens = [R("L1")] });
        });

        // ── AliasDeclarations (B-T5): a carrier's own declarations are its members ────────────────
        Pair("B-T5: alias member replaced", DeclarationField.AliasDeclarations, AliasDeclarationsMessage("G"), "ok S[1, 2]", fresh =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, fresh ? Carrier(PublicX(2)) : a with { Properties = [PublicX(2)] });
        });
        Refused("B-T5: alias member made private", DeclarationField.AliasDeclarations, AliasDeclarationsMessage("G"), () =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { IsPublic = false }] });
        });
        Refused("B-T5: alias member renamed", DeclarationField.AliasDeclarations, AliasDeclarationsMessage("G"), () =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { Name = "Y" }] });
        });
        Refused("B-T5: alias member added", DeclarationField.AliasDeclarations, AliasDeclarationsMessage("G"), () =>
        {
            var a = Carrier();
            return KindLevel(a, a with { Properties = [PublicX(2)] });
        });
        // A member built anew with the same contents is another declaration (a nested declaration compares its identity).
        Refused("alias member list rebuilt around a holder constructed anew", DeclarationField.AliasDeclarations, AliasDeclarationsMessage("H.N"), () =>
        {
            static Algorithm.User HolderOfLib() => Level([Public("N", Level([Public("X", Body(N(1)))]))]);
            var a = new Algorithm.Alias(null, [], [new Property("H", HolderOfLib())], Dot(R("H"), "N"));
            return new Expr.AlgorithmExpr(Opening([R("A"), R("B")],
                [new("A", a), new("B", a with { Properties = [new Property("H", HolderOfLib())] })], R("X")));
        });
        Admitted("alias member list rebuilt from record copies", "ok S[1, 1]", () =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { }] });
        });
        Admitted("alias member algorithm copied with its declaration", "ok S[1, 1]", () =>
        {
            var a = Carrier(PublicX(1));
            return KindLevel(a, a with { Properties = [a.Properties[0] with { Value = (Algorithm.User)a.Properties[0].Value with { } }] });
        });
        Admitted("unused capture requirements on an exported alias member", "ok S[1, 1]", () =>
        {
            var a = Carrier(PublicX(1));
            var moved = a.Properties[0] with { CaptureRequirements = [new CapturedParameterRequirement("unused", 3)] };
            return KindLevel(a, a with { Properties = [moved] });
        });
        Admitted("alias copy differing in positions only", "ok S[1, 1]", () =>
        {
            var span = new SourceSpan(new SourcePosition(4, 1), new SourcePosition(4, 2));
            var a = Carrier(PublicX(1)) with { Opens = [R("L1")] };
            var moved = a with
            {
                Target = new Expr.Resolve("G") { Span = span },
                Opens = [new Expr.Resolve("L1") { Span = span }],
                Properties = [a.Properties[0] with { DeclarationSpans = [span] }],
            };
            return Root([new("G", GWith(1)), new("L1", Library(1)), new("A", a), new("B", moved)], ReadX("A"), ReadX("B"));
        });
        // B-V3 (HP-38c): an alias copy whose own-declaration list is rebuilt around the same member, both opened. Before
        // the rule the two were two providers of X (AmbiguousOpen); an equal rebuilt list is the same declaration.
        Admitted("B-V3: alias copy with a rebuilt list holding the same member, both opened", "ok 1", () =>
        {
            var holder = Level([Public("N", Level([Public("X", Body(N(1)))], N(0)))]);
            var a = new Algorithm.Alias(null, [], [new Property("H", holder)], Dot(R("H"), "N"));
            return new Expr.AlgorithmExpr(Opening([R("A"), R("B")],
                [new("A", a), new("B", a with { Properties = [new Property("H", holder)] })], R("X")));
        });

        // ── Parameters (B-T1p) ───────────────────────────────────────────────────────────────────
        Pair("B-T1p: parameters", DeclarationField.Parameters, ParametersMessage, "ok S[1, 2]", fresh =>
        {
            var f = Function("x", new Expr.Param("x"));
            var g = fresh ? Function("y", Add(new Expr.Param("y"), N(1)))
                : f with { ParameterPatterns = Algorithm.NormalParameters(["y"]), Output = OutputBundle.From([Add(new Expr.Param("y"), N(1))]) };
            return Root([new("F", f), new("G", g)], Call("F", N(1)), Call("G", N(1)));
        });

        // ── Output (B-T1): before the rule both engines returned (10, 20) while every identity built from B named A ──
        Pair("B-T1: output rows, bare A, B", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            return Root([new("A", a), new("B", b)], R("A"), R("B"));
        });
        Pair("B-T1: output rows, A(), B()", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            return Root([new("A", a), new("B", b)], Call("A"), Call("B"));
        });
        // B-T1u: nothing reads the copy. The rule judges the program, not what a run reads.
        Pair("B-T1u: output rows, nothing reads the copy", DeclarationField.Output, OutputMessage, "ok 10", fresh =>
        {
            var (a, b) = Bodies(fresh);
            return Root([new("A", a), new("B", b)], R("A"));
        });
        Pair("output rows, the copy in a nested level", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            return Root([new("A", a), new("L", Level([new("B", b)], R("B")))], R("A"), R("L"));
        });
        Pair("output rows, inside an activation of F", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            var body = new Algorithm.User(null, Algorithm.NormalParameters(["y"]), [], [new("A", a), new("B", b)], OutputBundle.From([R("A"), R("B")]))
            {
                HasExplicitParameterList = true,
            };
            return Root([new("A", a), new("F", body)], Call("F", N(1)));
        });
        // The copy is a member of the pre-wired host level of an opened block, whose public Run reads it.
        Pair("output rows, the copy in a host-supplied parent level", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            var opened = new Algorithm.User(new ScopeCtx(null, [], [new Property("B", b)]), [], [], [Public("Run", Body(R("B")))], OutputBundle.Empty);
            return new Expr.AlgorithmExpr(Opening([new Expr.AlgorithmExpr(opened)], [new("A", a)], R("A"), R("Run")));
        });
        Pair("output rows, the copy a clause family's branch body", DeclarationField.Output, OutputMessage, "ok S[10, 20]", fresh =>
        {
            var (a, b) = Bodies(fresh);
            var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), b)]);
            return Root([new("A", a), new("K", family)], R("A"), Call("K", N(0)));
        });
        // B-T6 in a row: 1.5 and 1.50 are two written literals, which `.string` shows.
        Pair("B-T6: output row 1.5 rewritten as 1.50", DeclarationField.Output, OutputMessage, "ok S['1.5', '1.50']", fresh =>
        {
            static Expr Text(string literal) => new Expr.DotCall(new Expr.Num(Literal(literal)), "string", null);
            var a = Body(Text("1.5"));
            return Root([new("A", a), new("B", fresh ? Body(Text("1.50")) : a with { Output = OutputBundle.From([Text("1.50")]) })], R("A"), R("B"));
        });
        // B-C1…B-C3: one body under one declaration.
        Admitted("one body object twice", "ok S[10, 10]", () =>
        {
            var a = Body(N(10));
            return Root([new("A", a), new("B", a)], R("A"), R("B"));
        });
        Admitted("B-C2: unchanged body copy", "ok S[10, 10]", () =>
        {
            var a = Body(N(10));
            return Root([new("A", a), new("B", a with { })], R("A"), R("B"));
        });
        Admitted("B-C3: a row rebuilt alike", "ok S[10, 10]", () =>
        {
            var a = Body(N(10));
            return Root([new("A", a), new("B", a with { Output = OutputBundle.From([N(10)]) })], R("A"), R("B"));
        });
        // B-C4: the rule decides admission only. `1 == 1.0` is true at run time, in a body and in its unchanged copy.
        Admitted("B-C4: 1 == 1.0 is true at run time", "ok S[true, true]", () =>
        {
            var a = Body(new Expr.Comparison(new Expr.Num(Literal("1")), [new ComparisonLink(ComparisonOp.Eq, new Expr.Num(Literal("1.0")))]));
            return Root([new("A", a), new("B", a with { })], R("A"), R("B"));
        });
        // B-W1: wiring is no part of what is written. One body S = V runs under two parents, V = 10 and V = 20.
        Admitted("B-W1: one body under two parents", "ok S[10, 20]", () =>
        {
            var s = Body(R("V"));
            return Root([new("A", Level([new("V", Body(N(10))), new("S", s)], R("S"))),
                new("B", Level([new("V", Body(N(20))), new("S", s)], R("S")))], R("A"), R("B"));
        });
        Admitted("a copy under another pre-wired parent", "ok S[11, 11]", () =>
        {
            var a = new Algorithm.User(null, [], [], [new Property("P", Body(N(1)))], OutputBundle.From([Add(R("P"), R("Q"))]));
            return Root([new("A", a), new("B", a with { Parent = new ScopeCtx(null, [], [new Property("Q", Body(N(100)))]) }),
                new("Q", Body(N(10)))], R("A"), R("B"));
        });
        Admitted("a copy whose rows moved only in position", "ok S[11, 11]", () =>
        {
            var span = new SourceSpan(new SourcePosition(2, 1), new SourcePosition(2, 3));
            var a = new Algorithm.User(null, [], [], [new Property("P", Body(N(1)))], OutputBundle.From([Add(R("P"), R("Q"))]));
            return Root([new("A", a), new("B", a with { Output = OutputBundle.From([Add(new Expr.Resolve("P") { Span = span }, R("Q"))]) }),
                new("Q", Body(N(10)))], R("A"), R("B"));
        });

        // ── Branches ─────────────────────────────────────────────────────────────────────────────
        Pair("branches: a clause family's branch list", DeclarationField.Branches, BranchesMessage, "ok S[10, 30]", fresh =>
        {
            var family = new Algorithm.Conditional(null, [],
                [new CondBranch(new Pattern.LitInt(0), Body(N(10))), new CondBranch(new Pattern.Bind("x"), Body(N(20)))]);
            IReadOnlyList<CondBranch> changed = [new CondBranch(new Pattern.Bind("x"), Body(N(30)))];
            return Root([new("F", family), new("G", fresh ? new Algorithm.Conditional(null, [], changed) : family with { Branches = changed })],
                Call("F", N(0)), Call("G", N(0)));
        });
        // A branch whose pattern changed while its body stayed the same declaration.
        Refused("branches: a branch pattern", DeclarationField.Branches, BranchesMessage, () =>
        {
            var family = new Algorithm.Conditional(null, [],
                [new CondBranch(new Pattern.LitInt(0), Body(N(10))), new CondBranch(new Pattern.Bind("x"), Body(N(20)))]);
            var repatterned = family with { Branches = [new CondBranch(new Pattern.LitInt(1), family.Branches[0].Body), family.Branches[1]] };
            return Root([new("F", family), new("G", repatterned)], Call("F", N(0)));
        });

        // ── Opens (B-V2): before the rule a copy that opened another provider was another view, (10, 20) ──
        Pair("B-V2: G opening L and its copy H opening another provider", DeclarationField.Opens, OpensMessage, "ok S[10, 20]", fresh =>
        {
            var g = Opening([R("L")], [], R("X"));
            return Root([new("L", Level([Public("X", Body(N(10)))])), new("M", Level([Public("X", Body(N(20)))])),
                new("G", g), new("H", fresh ? Opening([R("M")], [], R("X")) : g with { Opens = [R("M")] })], R("G"), R("H"));
        });
        Admitted("an algorithm's open list rebuilt alike", "ok S[10, 10]", () =>
        {
            var g = Opening([R("L")], [], R("X"));
            return Root([new("L", Level([Public("X", Body(N(10)))])), new("G", g), new("H", g with { Opens = [R("L")] })], R("G"), R("H"));
        });

        // ── Declarations (B-V1, X-B1, X-B1r, X-B2): before the rule a copy with other own declarations was another view ──
        Pair("B-V1: A = P with its own P = 1 and its copy with its own P = 2", DeclarationField.Declarations, DeclarationsMessage, "ok S[1, 2]", fresh =>
        {
            static Algorithm.User Reads(int value) => Level([new("P", Body(N(value)))], R("P"));
            var a = Reads(1);
            return Root([new("A", a), new("B", fresh ? Reads(2) : a with { Properties = [new Property("P", Body(N(2)))] })], R("A"), R("B"));
        });
        // Two namespaces of one declaration with different X, opened together: before the rule 1, or 2 with the targets reversed.
        foreach (var (name, reversed) in new[] { ("X-B1: A = { public X = 1 } and its copy with X = 2, open A, B", false),
                     ("X-B1r: the same, open B, A", true) })
        {
            Pair(name, DeclarationField.Declarations, DeclarationsMessage, "err ambiguousOpen", fresh =>
            {
                var a = Level([PublicX(1)], N(0));
                var b = fresh ? Level([PublicX(2)], N(0)) : a with { Properties = [PublicX(2)] };
                return new Expr.AlgorithmExpr(Opening(reversed ? [R("B"), R("A")] : [R("A"), R("B")], [new("A", a), new("B", b)], R("X")));
            });
        }
        // The same two, read through dot edges: before the rule (1, 2).
        Pair("X-B2: the same, read as A.X, B.X", DeclarationField.Declarations, DeclarationsMessage, "ok S[1, 2]", fresh =>
        {
            var a = Level([PublicX(1)], N(0));
            return Root([new("A", a), new("B", fresh ? Level([PublicX(2)], N(0)) : a with { Properties = [PublicX(2)] })], ReadX("A"), ReadX("B"));
        });
        // B-V4: a namespace copy whose list is rebuilt around the same member, both opened: one provider, before and after.
        Admitted("B-V4: namespace copy with a rebuilt list holding the same member, both opened", "ok 1", () =>
        {
            var x = Body(N(1));
            var a = Level([Public("X", x)], N(0));
            return new Expr.AlgorithmExpr(Opening([R("A"), R("B")], [new("A", a), new("B", a with { Properties = [Public("X", x)] })], R("X")));
        });
        // X-B4: one property X = tick() in separately rebuilt owner lists. Equal lists are one declaration for the cache
        // too: X is evaluated once. Before the rule the two lists were two cache views, (1, 2).
        Admitted("X-B4: one property X = tick() in separately rebuilt owner lists", "ok S[1, 1]", () =>
        {
            var x = Public("X", Body(Tick()));
            var a = Level([x], N(0));
            return Root([new("A", a), new("B", a with { Properties = [x] })], ReadX("A"), ReadX("B"));
        });
        // X-B5: the same owner object under two names.
        Admitted("X-B5: one owner object holding X = tick() under two names", "ok S[1, 1]", () =>
        {
            var a = Level([Public("X", Body(Tick()))], N(0));
            return Root([new("A", a), new("B", a)], ReadX("A"), ReadX("B"));
        });
        return table;
    }

    public static TheoryData<string> Rows => new(Table.Keys);

    public static TheoryData<string> RefusedRows => new(Table.Where(row => row.Value.Field is not null).Select(row => row.Key));

    // ----- every row on every entry ----------------------------------------------------------------

    [Theory]
    [MemberData(nameof(Rows))]
    public async Task Row_HasItsOutcomeOnEveryEntry(string name)
    {
        var row = Table[name];
        foreach (var route in AllRoutes)
        {
            var (outcome, steps) = await Run(route, row.Program());
            Assert.True(Expected(route, row.Outcome) == outcome, $"{name} on {route}: {outcome}");
            // Refused before evaluation: nothing was charged, so nothing was evaluated or published.
            if (row.Outcome.StartsWith("illegal ", StringComparison.Ordinal) && steps is { } charged)
                Assert.True(charged == 0, $"{name} on {route} charged {charged} steps");
        }
    }

    [Theory]
    [MemberData(nameof(RefusedRows))]
    public void RefusedRow_IsTheValidationViolationOfItsField_WithItsPublicError(string name)
    {
        var row = Table[name];
        var program = row.Program();
        var violation = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(program));
        Assert.Equal(row.Field, violation.Field);
        Assert.Same(violation.First.Declaration, violation.Conflicting.Declaration);
        Assert.Equal(row.Field, WrittenDeclarations.Difference(violation.First, violation.Conflicting));
        var message = Evaluator.DeclarationConflictMessage(violation.Field, violation.First, violation.Conflicting);
        Assert.Equal(row.Outcome, "illegal " + message);

        var result = Evaluator.Run(program);
        var error = Assert.IsType<EvalError.IllegalInEval>(result.Error);
        Assert.Equal(message, error.Reason);
        var publicError = KatLangError.FromEvalError(result.Error);
        Assert.Equal(KatLangErrorCode.IllegalInEval, publicError.Code);
        Assert.Equal("Illegal in eval: " + message, publicError.Message);
    }

    [Fact]
    public void AdmittedRows_AreNoViolationOfTheRule()
    {
        foreach (var (name, row) in Table.Where(row => row.Value.Field is null))
            Assert.True(WrittenDeclarations.FindConflict(row.Program()) is null, name);
    }

    /// <summary>
    /// Every part of a written declaration has a refused row, but the standalone kind: a record copy keeps its
    /// variant, so no C# program holds an algorithm with output rows, a clause family or an alias under one identity
    /// (Lean's raw identity tokens can, <c>CoreTests/DeclarationStructure.lean</c> § 4). The comparison and the message
    /// still decide it.
    /// </summary>
    [Fact]
    public void EveryField_HasARefusedRow_AndTheKindIsDecidedByTheComparison()
    {
        var covered = Table.Values.Select(row => row.Field).OfType<DeclarationField>().ToHashSet();
        Assert.Equal(Enum.GetValues<DeclarationField>().Where(field => field != DeclarationField.Kind).Order(), covered.Order());

        var user = Body(N(1));
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), Body(N(1)))]);
        var alias = AliasTo(R("G"));
        Assert.Equal(DeclarationField.Kind, WrittenDeclarations.Difference(user, family));
        Assert.Equal(DeclarationField.Kind, WrittenDeclarations.Difference(family, alias));
        Assert.Equal(DeclarationField.Kind, WrittenDeclarations.Difference(alias, user));
        Assert.Equal(KindMessage("an algorithm with output rows", "a clause family"),
            Evaluator.DeclarationConflictMessage(DeclarationField.Kind, user, family));
        Assert.Equal(KindMessage("a clause family", "a callable alias"),
            Evaluator.DeclarationConflictMessage(DeclarationField.Kind, family, alias));
        Assert.Equal(KindMessage("a callable alias", "an algorithm with output rows"),
            Evaluator.DeclarationConflictMessage(DeclarationField.Kind, alias, user));
    }

    // ----- the order, pinned once -------------------------------------------------------------------

    /// <summary>
    /// THE ADMISSION ORDER of a program that holds several violations, the order of the admission checks the rule
    /// replaced. The declaration rule reports, of all its differences, the one of the lowest rank
    /// (<see cref="WrittenDeclarations.Rank"/>): an alias target wherever it is; then an alias's kind, opens or
    /// declarations; then a standalone algorithm's own declarations; then its own opens; then its kind, parameters, rows
    /// or branches; within a rank the first in admission order, and within one pair the comparison's own order (target,
    /// kind, opens, declarations; declarations, opens, parameters, rows). The rule precedes the duplicate name rule,
    /// which precedes the validation walk.
    /// </summary>
    [Fact]
    public void TheAdmissionOrder_IsPinnedOnce()
    {
        static PreEvaluationAstViolation? First(Expr program) => AlgorithmValidation.FindFirstPreEvaluationViolation(program);
        static DeclarationField Field(Expr program) => Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(First(program)).Field;
        static string Message(Expr program) => Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(program).Error).Reason;
        static Expr Programs(params Expr[] programs) => new Expr.ListLiteral(programs);

        // One program per rank, each refused alone.
        Expr Target() => Table["B-T2: alias target in one level"].Program();
        Expr AliasField() => Table["B-T4: alias open changed"].Program();
        Expr BodyRows() => Table["B-T1: output rows, bare A, B"].Program();
        Expr OwnList() => Table["B-V1: A = P with its own P = 1 and its copy with its own P = 2"].Program();
        Expr OwnOpens() => Table["B-V2: G opening L and its copy H opening another provider"].Program();
        var ranked = new (DeclarationField Field, Func<Expr> Program)[]
        {
            (DeclarationField.AliasTarget, Target), (DeclarationField.AliasOpens, AliasField),
            (DeclarationField.Declarations, OwnList), (DeclarationField.Opens, OwnOpens), (DeclarationField.Output, BodyRows),
        };
        Assert.Equal([0, 1, 2, 3, 4], ranked.Select(rank => WrittenDeclarations.Rank(rank.Field)));

        // The lower rank is reported wherever the two stand.
        for (var low = 0; low < ranked.Length; low++)
        {
            for (var high = low + 1; high < ranked.Length; high++)
            {
                Assert.Equal(ranked[low].Field, Field(Programs(ranked[low].Program(), ranked[high].Program())));
                Assert.Equal(ranked[low].Field, Field(Programs(ranked[high].Program(), ranked[low].Program())));
            }
        }

        // Within a rank: the first in admission order.
        Assert.Equal(AliasKindMessage("G"), Message(Programs(Table["B-T3: reference copied into a carrier"].Program(), AliasField())));
        Assert.Equal(AliasOpensMessage("G"), Message(Programs(AliasField(), Table["B-T3: reference copied into a carrier"].Program())));
        Assert.Equal(ParametersMessage, Message(Programs(Table["B-T1p: parameters"].Program(), BodyRows())));
        Assert.Equal(OutputMessage, Message(Programs(BodyRows(), Table["B-T1p: parameters"].Program())));

        // Within a level: the first algorithm of the identity is the reference, and the first later one that differs is reported.
        var a = AliasTo(R("F"));
        Assert.Equal(AliasTargetMessage("F", "G"), Message(Root(
            [new("A", a), new("B", a with { }), new("C", a with { Target = R("G") }), new("D", a with { Target = R("H") })], N(0))));
        var body = Body(N(10));
        Assert.Equal(OutputMessage, Message(Root([new("A", body), new("C", body with { }),
            new("B", body with { Output = OutputBundle.From([N(20)]) }), new("D", body with { Output = OutputBundle.From([N(30)]) })], R("A"))));

        // Within one pair: the comparison's own order.
        var alias = new Algorithm.Alias(null, [R("L1")], [PublicX(1)], R("G"));
        Assert.Equal(DeclarationField.AliasTarget, WrittenDeclarations.Difference(alias,
            alias with { Target = R("H"), IsReference = false, Opens = [R("L2")], Properties = [PublicX(2)] }));
        Assert.Equal(DeclarationField.AliasKind, WrittenDeclarations.Difference(alias,
            alias with { IsReference = false, Opens = [R("L2")], Properties = [PublicX(2)] }));
        Assert.Equal(DeclarationField.AliasOpens, WrittenDeclarations.Difference(alias, alias with { Opens = [R("L2")], Properties = [PublicX(2)] }));
        Assert.Equal(DeclarationField.AliasDeclarations, WrittenDeclarations.Difference(alias, alias with { Properties = [PublicX(2)] }));
        Assert.Null(WrittenDeclarations.Difference(alias, alias with { Opens = [R("L1")] }));
        var two = alias with { Opens = [R("L1"), R("L2")] };
        Assert.Equal(DeclarationField.AliasOpens, WrittenDeclarations.Difference(two, two with { Opens = [R("L2"), R("L1")] }));
        var user = new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [R("L1")], [PublicX(1)], OutputBundle.From([new Expr.Param("x")]));
        Assert.Equal(DeclarationField.Declarations, WrittenDeclarations.Difference(user, user with
        {
            ParameterPatterns = Algorithm.NormalParameters(["y"]), Output = OutputBundle.From([N(1)]), Opens = [R("L2")], Properties = [PublicX(2)],
        }));
        Assert.Equal(DeclarationField.Opens, WrittenDeclarations.Difference(user,
            user with { ParameterPatterns = Algorithm.NormalParameters(["y"]), Output = OutputBundle.From([N(1)]), Opens = [R("L2")] }));
        Assert.Equal(DeclarationField.Parameters, WrittenDeclarations.Difference(user,
            user with { ParameterPatterns = Algorithm.NormalParameters(["y"]), Output = OutputBundle.From([N(1)]) }));
        Assert.Equal(DeclarationField.Output, WrittenDeclarations.Difference(user, user with { Output = OutputBundle.From([N(1)]) }));

        // The duplicate name rule after the declaration rule, and the validation walk after both: an explicit parameter
        // list without output and an alias whose target is no static path stand FIRST in the program.
        var noOutput = new Expr.AlgorithmExpr(new Algorithm.User(null, Algorithm.NormalParameters(["x"]), [], [], []) { HasExplicitParameterList = true });
        var badTarget = Root([new("Bad", AliasTo(N(1)))], N(0));
        var duplicate = Root([new("D", Body(N(1))), new("D", Body(N(2)))], N(0));
        foreach (var (field, program) in ranked)
            Assert.Equal(field, Field(Programs(noOutput, badTarget, duplicate, program())));
        Assert.IsType<PreEvaluationAstViolation.DuplicateProperty>(First(Programs(noOutput, badTarget, duplicate)));
        Assert.IsType<PreEvaluationAstViolation.ExplicitParametersWithoutOutput>(First(Programs(noOutput, badTarget)));
    }

    // ----- where an occurrence stands ---------------------------------------------------------------

    /// <summary>
    /// Occurrences are compared wherever they stand: the rows of a level, a clause family's branch bodies, a
    /// host-supplied parent scope's members, raw expressions outside any level, the rows of a copy of one owner,
    /// independent <c>open</c> lists, an <c>open</c> head against a property, and under different host-supplied
    /// parents. The declaring scope takes no part.
    /// </summary>
    [Fact]
    public async Task OccurrencesAreCompared_WhereverTheyAreDeclared()
    {
        var expected = "illegal " + AliasTargetMessage("C", "D");
        static (Algorithm.Alias A, Algorithm.Alias Copy) Witness()
        {
            var a = AliasTo(R("C"));
            return (a, a with { Target = R("D") });
        }
        static Expr Holds(Algorithm alias, bool open) => new Expr.AlgorithmExpr(open
            ? Opening([new Expr.AlgorithmExpr(alias)], [], N(0))
            : Level([new("A", alias)], N(0)));
        static Expr Pair(Expr a, Expr b) => new Expr.ListLiteral([a, b]);

        var programs = new List<(string Name, Expr Program)>();
        {
            var (a, copy) = Witness();
            programs.Add(("inline alias blocks of one level's rows",
                Root([new("C", Five()), new("D", Body(N(9)))], new Expr.AlgorithmExpr(a), new Expr.AlgorithmExpr(copy))));
            programs.Add(("a clause family's branch bodies", Root([new("C", Five()), new("D", Body(N(9))),
                new("K", new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.LitInt(0), a), new CondBranch(new Pattern.LitInt(1), copy)]))], N(0))));
            programs.Add(("a host-supplied parent scope's members", new Expr.AlgorithmExpr(
                new Algorithm.User(new ScopeCtx(null, [], [new Property("A", a), new Property("B", copy)]), [], [], [], [N(1)]))));
            programs.Add(("raw expressions", Pair(new Expr.AlgorithmExpr(a), new Expr.AlgorithmExpr(copy))));
            var owner = Body(new Expr.AlgorithmExpr(a));
            programs.Add(("the rows of an owner and of a copy of it",
                Pair(new Expr.AlgorithmExpr(owner), new Expr.AlgorithmExpr(owner with { Output = [new Expr.AlgorithmExpr(copy)] }))));
            programs.Add(("the rows of two owners constructed apart",
                Pair(new Expr.AlgorithmExpr(owner), new Expr.AlgorithmExpr(Body(new Expr.AlgorithmExpr(copy))))));
            programs.Add(("independent open lists", Pair(Holds(a, true), Holds(copy, true))));
            programs.Add(("an open head and a property of the opener",
                new Expr.AlgorithmExpr(Opening([new Expr.AlgorithmExpr(a)], [new("R", copy)], N(0)))));
            var host = new ScopeCtx(null, [], []);
            programs.Add(("open heads under one host-supplied parent",
                Pair(Holds(a with { Parent = host }, true), Holds(copy with { Parent = host }, true))));
            programs.Add(("open heads under two host-supplied parents", new Expr.AlgorithmExpr(Opening(
                [new Expr.AlgorithmExpr(a with { Parent = host }), new Expr.AlgorithmExpr(copy with { Parent = host with { } })], [], N(0)))));
            var module = a with { IsModuleElaborated = true };
            programs.Add(("module-elaborated aliases", Pair(Holds(module, false), Holds(module with { Target = copy.Target }, false))));
        }

        foreach (var (name, program) in programs)
        {
            foreach (var route in AllRoutes)
                Assert.True(expected == (await Run(route, program)).Outcome, $"{name} on {route}");
        }

        // Two evaluations each holding one of the two are two programs.
        var (first, second) = Witness();
        foreach (var route in AllRoutes)
        {
            Assert.Equal(Expected(route, "ok 5"), (await Run(route, Root([new("A", first), new("C", Five())], R("A")))).Outcome);
            Assert.Equal(Expected(route, "ok 9"), (await Run(route, Root([new("A", second), new("D", Body(N(9)))], R("A")))).Outcome);
        }
    }

    /// <summary>
    /// A host-supplied parent scope that an algorithm owns (<see cref="ScopeCtx.Owner"/>, which only the evaluator's
    /// own code can set) is an occurrence of its owner, presented with the scope's own lists: lists that differ from
    /// the owner's are refused, and lists built again alike are the same declaration.
    /// </summary>
    [Fact]
    public void AnOwnedParentScope_IsAnOccurrenceOfItsOwner()
    {
        var x = Public("X", Body(N(1)));
        var owner = Level([x], N(0));
        Expr Under(ScopeCtx scope) => new Expr.ListLiteral([new Expr.AlgorithmExpr(owner),
            new Expr.AlgorithmExpr(new Algorithm.User(scope, [], [], [], [N(1)]))]);

        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Under(new ScopeCtx(null, owner.Opens, owner.Properties) { Owner = owner })));
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(Under(new ScopeCtx(null, [], [x]) { Owner = owner })));
        var changed = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(
            Under(new ScopeCtx(null, [], [Public("X", Body(N(2)))]) { Owner = owner })));
        Assert.Equal(DeclarationField.Declarations, changed.Field);
        var opened = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(AlgorithmValidation.FindFirstPreEvaluationViolation(
            Under(new ScopeCtx(null, [R("L")], [x]) { Owner = owner })));
        Assert.Equal(DeclarationField.Opens, opened.Field);
    }

    // ----- the admission walk's pairs ----------------------------------------------------------------

    private static AstStructuralPreflight.AdmittedProgramFacts AdmissionFacts(Expr program, KatLang.Evaluation.PropertyBindingIndexCache bindings)
    {
        // As a run's admission walks it: with the run's per-list verdict table, so the walk answers the duplicate name rule.
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(program, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeSpreadChains, out var facts, propertyBindings: bindings));
        return facts;
    }

    /// <summary>
    /// The run's admission walk proves by objects what it can and leaves the rest as PAIRS, an algorithm with the first
    /// one of its identity (<see cref="DeclarationGate.Pairs"/>); the validation compares those pairs alone and scans
    /// the graph only when one differs (<see cref="WrittenDeclarations.PairsAgree"/>). The pairs are a shorter route
    /// to the scan's answer, never another rule: on every row of the table the two give one verdict and the same
    /// reported conflict.
    /// </summary>
    [Theory]
    [MemberData(nameof(Rows))]
    public void TheAdmissionWalksPairs_GiveTheScansVerdict(string name)
    {
        var program = Table[name].Program();
        var bindings = new KatLang.Evaluation.PropertyBindingIndexCache();
        var facts = AdmissionFacts(program, bindings);
        Assert.True(facts.DeclarationPairs is null || !facts.DeclarationsAgree, name);

        var scanned = AlgorithmValidation.FindFirstPreEvaluationViolation(program, observations: null);
        var paired = AlgorithmValidation.FindFirstPreEvaluationViolation(program, observations: null,
            facts.NodeCount, tables: null, facts.IsAliasFree, facts.DeclarationsAgree, facts.DeclaresEachNameOnce,
            facts.RepeatedNamesDecided, bindings, declarationPairs: facts.DeclarationPairs);

        Assert.Equal(Table[name].Field, (scanned as PreEvaluationAstViolation.DeclarationConflict)?.Field);
        Assert.Equal(scanned?.GetType(), paired?.GetType());
        if (scanned is PreEvaluationAstViolation.DeclarationConflict conflict)
        {
            var reported = Assert.IsType<PreEvaluationAstViolation.DeclarationConflict>(paired);
            Assert.Equal(conflict.Field, reported.Field);
            Assert.Same(conflict.First, reported.First);
            Assert.Same(conflict.Conflicting, reported.Conflicting);
            // A differing pair decides nothing by itself: the pairs only say that the scan has something to report.
            if (facts.DeclarationPairs is { } pairs)
                Assert.False(WrittenDeclarations.PairsAgree(pairs, work: null));
            return;
        }

        if (facts.DeclarationPairs is { } agreeing)
            Assert.True(WrittenDeclarations.PairsAgree(agreeing, work: null));
    }

    /// <summary>The table exercises the pairs both ways: rows the walk leaves to them that are admitted, and that are refused.</summary>
    [Fact]
    public void TheTable_HoldsAdmittedAndRefusedRowsThatTheWalkLeavesToThePairs()
    {
        int admitted = 0, refused = 0, proved = 0;
        foreach (var row in Table.Values)
        {
            var facts = AdmissionFacts(row.Program(), new KatLang.Evaluation.PropertyBindingIndexCache());
            if (facts.DeclarationsAgree)
                proved++;
            else if (facts.DeclarationPairs is not null)
                _ = row.Field is null ? admitted++ : refused++;
        }

        Assert.True(admitted >= 3, $"admitted by pairs: {admitted}");
        Assert.True(refused >= 10, $"refused after pairs: {refused}");
        Assert.True(proved >= 1, $"proved by objects: {proved}");
    }

    /// <summary>
    /// A graph whose owners are each held twice, the second time with the member list built again, is admitted by
    /// comparing the pairs: the validation reads the two lists of each pair and does not walk the graph a second time.
    /// The work is counted in the validation's cancellation blocks (one per
    /// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> units of work): the pairs add what reading the
    /// compared lists costs, and the scan adds a walk of every node besides.
    /// </summary>
    [Fact]
    public void RebuiltOwnerLists_AreComparedAsPairs_NotByASecondWalkOfTheGraph()
    {
        const int owners = 64, members = 256;
        var properties = new List<Property>();
        var firsts = new List<Algorithm.User>();
        var seconds = new List<Algorithm.User>();
        for (var owner = 0; owner < owners; owner++)
        {
            var list = Enumerable.Range(0, members).Select(member => new Property("M" + member, Body(N(member)))).ToArray();
            var first = Level(list, N(owner));
            var second = first with { Properties = list.ToArray() };
            firsts.Add(first);
            seconds.Add(second);
            properties.Add(new("A" + owner, first));
            properties.Add(new("B" + owner, second));
        }

        var program = Root(properties, N(5));
        var bindings = new KatLang.Evaluation.PropertyBindingIndexCache();
        var facts = AdmissionFacts(program, bindings);
        Assert.False(facts.DeclarationsAgree);
        Assert.True(facts.DeclaresEachNameOnce);
        Assert.Equal(owners, Assert.IsAssignableFrom<IReadOnlyList<DeclarationPair>>(facts.DeclarationPairs).Count);
        Assert.True(facts.NodeCount > owners * members * 2);

        using var live = new CancellationTokenSource();
        long Blocks(bool declarationsAgree, IReadOnlyList<DeclarationPair>? pairs)
        {
            var observations = new FrontEndTraversalObservations();
            Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(program, observations, facts.NodeCount,
                tables: null, facts.IsAliasFree, declarationsAgree, facts.DeclaresEachNameOnce, facts.RepeatedNamesDecided,
                bindings, pairs, live.Token));
            return observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock);
        }

        // The validation walk alone (the rule skipped, only to count the walk), the pairs, and the scan.
        var walk = Blocks(declarationsAgree: true, pairs: null);
        var paired = Blocks(declarationsAgree: false, facts.DeclarationPairs);
        var scanned = Blocks(declarationsAgree: false, pairs: null);
        var edges = AstStructuralPreflight.CancellationCheckpointEdges;
        // The pairs: one unit per pair and per compared member.
        Assert.InRange(paired - walk, 0, (owners * members + owners) / edges + 1);
        // The scan: at least one more unit per node of the graph.
        Assert.True(scanned - paired >= facts.NodeCount / edges - 2, $"walk {walk}, pairs {paired}, scan {scanned}, nodes {facts.NodeCount}");

        // The keys read no list: each owner's two copies are one owner level, and no two owners' are.
        for (var owner = 0; owner < owners; owner++)
            Assert.Equal(StructuralOwnerIdentity.FromOwner(firsts[owner]), StructuralOwnerIdentity.FromOwner(seconds[owner]));
        Assert.NotEqual(StructuralOwnerIdentity.FromOwner(firsts[0]), StructuralOwnerIdentity.FromOwner(seconds[1]));

        // The run takes the pairs: it is admitted, and its result is the root's row.
        Assert.Equal("ok 5", Describe(Evaluator.Run(program)));
    }

    /// <summary>
    /// The scan walks a shared argument tail ONCE. FE-3 gives the lifted calls of K owners argument bundles of their own
    /// over ONE shared L-wide tail: <c>Q_i = P_i + 0</c> calls <c>P_i(c_i, a_1, …, a_L)</c>, a head of one slot over the
    /// tail of <c>P_0</c>'s inputs. Pushing every bundle's slots cost K * L units of work (509 blocks of
    /// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> at K = L = 500, 1,996 at 1,000, 7,898 at
    /// 2,000); the scan reads a bundle's tail as one node, as the structural preflight does, and its work is then a
    /// bounded multiple of the graph's nodes at every size. The walk visits the same nodes in the same order, so the
    /// verdict is the same: none.
    /// </summary>
    [Theory]
    [InlineData(500)]
    [InlineData(1000)]
    public void TheScan_WalksASharedArgumentTailOnce(int owners)
    {
        // P_0 adds its 50-name blocks T_k, so no line holds a deep operator chain.
        var blocks = Enumerable.Range(0, owners / 50)
            .Select(k => $"T{k} = " + string.Join(" + ", Enumerable.Range(50 * k + 1, 50).Select(i => $"a{i}")) + "\n");
        var source = string.Concat(blocks)
            + "P0 = " + string.Join(" + ", Enumerable.Range(0, owners / 50).Select(k => $"T{k}")) + "\n"
            + string.Concat(Enumerable.Range(1, owners).Select(i => $"P{i} = c{i} + P0\n"))
            + string.Concat(Enumerable.Range(1, owners).Select(i => $"Q{i} = P{i} + 0\n"))
            + "5\n";
        var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);
        var facts = AdmissionFacts(program, new KatLang.Evaluation.PropertyBindingIndexCache());

        // The shape: every Q_i's call bundle holds one head slot over the one tail of P_0's inputs.
        var tails = new HashSet<OutputBundle>(ReferenceEqualityComparer.Instance);
        var bundles = 0;
        var pending = new Stack<object>([program]);
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        while (pending.TryPop(out var node))
        {
            if (!seen.Add(node))
                continue;
            if (node is OutputBundle { Tail: { } tail, Head.Count: 1 })
            {
                bundles++;
                tails.Add(tail);
            }
            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                pending.Push(child);
        }
        Assert.True(bundles >= owners, $"{bundles} bundles of one head slot");
        Assert.Single(tails);
        Assert.Equal(owners, tails.Single().Count);

        using var live = new CancellationTokenSource();
        var observations = new FrontEndTraversalObservations();
        Assert.Null(WrittenDeclarations.FindFirstConflict(program, new ValidationWork(observations, live.Token), facts.NodeCount));
        var units = observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorValidationBlock);
        Assert.True(units <= 8L * facts.NodeCount / AstStructuralPreflight.CancellationCheckpointEdges + 1,
            $"{units} blocks for {facts.NodeCount} nodes");
    }

    // ----- the span ---------------------------------------------------------------------------------

    [Fact]
    public void AnAliasRefusal_CarriesTheConflictingTargetsSpan_AndAnAlgorithmRefusalNone()
    {
        var span = new SourceSpan(new SourcePosition(3, 5), new SourcePosition(3, 6));
        var a = AliasTo(Dot(R("R"), "m"));
        var target = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(
            Root([new("A", a), new("R", a with { Target = new Expr.Resolve("C") { Span = span } }), new("C", FiveHolder())], R("A"))).Error);
        Assert.Equal(SynMessage, target.Reason);
        Assert.Equal(span, target.Span);

        var reference = Reference();
        var kind = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(
            KindLevel(reference, reference with { IsReference = false, Target = new Expr.Resolve("G") { Span = span } })).Error);
        Assert.Equal(AliasKindMessage("G"), kind.Reason);
        Assert.Equal(span, kind.Span);

        var rows = Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(Table["B-T1: output rows, bare A, B"].Program()).Error);
        Assert.Equal(OutputMessage, rows.Reason);
        Assert.Null(rows.Span);
    }

    // ----- loaded modules (the measurement that preceded the rule) ------------------------------------

    public static TheoryData<string, string, string, string, int, int, string> LoadedModulePrograms => new()
    {
        // One module loaded at two sites: one member entry, read through both holders.
        { "LM-1", "M1 = load('https://katlang.org/lib.kat')\nM2 = load('https://katlang.org/lib.kat')\nM1.Inc(1) + M2.Inc(2)",
            "public Inc(x) = x + Step\nStep = 1\n", "5", 1, 2, "Step=1" },
        // One module opened and loaded by name.
        { "LM-2", "open load('https://katlang.org/lib.kat')\nM = load('https://katlang.org/lib.kat')\nInc(1), M.Inc(2)",
            "public Inc(x) = x + Step\nStep = 1\n", "S[2, 3]", 2, 2, "Step=1" },
        // A module whose members are a clause family and a deconstruction, read from two holders.
        { "LM-3", "A = {\n    public L = load('https://katlang.org/lib.kat')\n}\nB = {\n    public L = load('https://katlang.org/lib.kat')\n}\nA.L.F(3), B.L.F(0), A.L.P",
            "public F(0) = 1\npublic F(n) = n * F(n - 1)\na, b = 3, 4\npublic P = a + b\n", "S[6, 1, 7]", 3, 2,
            "$deconstruct$0=1 P=1 a=1 b=1" },
        // A module whose root is a callable alias, held under one name by two holders: one written member under two
        // declaring levels, whose alias target the module resolves alike for both.
        { "LM-4", "A = {\n    public L = load('https://katlang.org/lib.kat')\n}\nB = {\n    public L = load('https://katlang.org/lib.kat')\n}\nA.L([1, 2]), B.L([1, 2, 3])",
            "count", "S[2, 3]", 2, 2, "" },
    };

    /// <summary>
    /// LOADED MODULES hold each declaration once. The program the front end publishes for a source that loads one
    /// module at several sites presents the module's view at every site as ONE object (<paramref name="presentations"/>
    /// edges reach it, a holder's value or an <c>open</c> target, and it is the only algorithm reached by more than one
    /// edge), and holds no declaration identity in two algorithm objects, counting the owner of every owned scope as an
    /// occurrence of its owner (a deferred placeholder aside, which is no occurrence); so the rule compares nothing in
    /// it and its value is what it was
    /// before the rule. The generic, optimized and asynchronous routes publish the same cache entries, exactly
    /// <paramref name="cache"/> (a module member read through two holders is one entry), and the public entry returns
    /// the same value.
    /// </summary>
    [Theory]
    [MemberData(nameof(LoadedModulePrograms))]
    public async Task LoadedModuleProgram_HoldsEachDeclarationOnce_AndRunsUnchanged(
        string id, string source, string module, string expected, int emitted, int presentations, string cache)
    {
        var options = new RunOptions { DownloadCode = (_, _) => ValueTask.FromResult(module) };
        var compiled = await FrontEndPipeline.ProcessAsync(source, options);
        Assert.Empty(compiled.Diagnostics);

        var holders = new Dictionary<DeclarationIdentity, Algorithm>();
        var presented = new Dictionary<Algorithm, int>(ReferenceEqualityComparer.Instance);
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance) { compiled.ElaboratedRoot };
        var pending = new Stack<object>([compiled.ElaboratedRoot]);
        while (pending.TryPop(out var node))
        {
            var occurrence = node switch
            {
                Algorithm { DeferredRegion: null, Declaration: not null } algorithm => algorithm,
                ScopeCtx { Owner: { DeferredRegion: null, Declaration: not null } owner } => owner,
                _ => null,
            };
            if (occurrence is not null && !holders.TryAdd(occurrence.Declaration!, occurrence)
                && !ReferenceEquals(holders[occurrence.Declaration!], occurrence))
                Assert.Fail($"{id}: one declaration identity is held by two algorithm objects");
            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
            {
                if (child is Algorithm target)
                    presented[target] = presented.GetValueOrDefault(target) + 1;
                if (seen.Add(child)) pending.Push(child);
            }
        }

        Assert.NotEmpty(holders);
        var view = Assert.Single(presented, entry => entry.Value > 1);
        Assert.Equal(presentations, view.Value);
        Assert.Same(view.Key, holders[view.Key.Declaration!]);
        Assert.Null(WrittenDeclarations.FindConflict(new Expr.AlgorithmExpr(compiled.ElaboratedRoot)));

        ZeroArgPublicationObserver.ObservePilotCase("loaded-modules", id, compiled.ElaboratedRoot,
            $"ok raw={expected} n={emitted.ToString(CultureInfo.InvariantCulture)}", CachePublicationExpectation.Parse(cache));
        var run = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source, options));
        Assert.Equal(expected, SemanticExplorerHarness.Neutral(run.Value));
    }
}
