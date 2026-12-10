using System.Numerics;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.TestInfrastructure;
using KatLang.Tests.AsyncEvaluation;

namespace KatLang.Tests;

/// <summary>
/// THE DUPLICATE NAME RULE (owner decision of 2026-12-10, option A-1): a submitted program in which any level — the
/// declarations of an algorithm or of a host-supplied parent scope (<see cref="ScopeCtx"/>) — declares a name twice is
/// refused with <see cref="EvalError.DuplicateProperty"/> for the first repeated name before any row runs
/// (<see cref="DuplicatePropertyNames"/>; Lean <c>duplicateNameViolation?</c> in <c>checkProgramAdmission</c>). ONE
/// admission check replaces the refusals the lookup routes made (body entry, the structural parent search, a direct
/// member selection, an <c>open</c> target's steps, loop-step bodies), so no route is tested for it any more: this
/// table runs every program through every entry instead.
/// <list type="bullet">
/// <item><see cref="Refused"/>: the witnesses of the rule consolidation review § 2.4 (A-U1 … A-U14, A-U7c/p/q, X-A1,
/// X-A2: programs that RETURNED A VALUE before the rule, noted on each row), the programs a route already refused, and
/// every further shape — both declaration orders, every mix of public and private, host-supplied parent levels, an
/// alias's own declarations, clause families, loop-step bodies, wide and nameless lists. Each is refused on every
/// public prebuilt-AST entry, synchronous and asynchronous, and on the counted internal entries, where no step is
/// charged.</item>
/// <item><see cref="Admitted"/>: the positive controls — unique names, a clause group, one name in two levels, a list
/// two levels share — keep their values.</item>
/// <item>The verdict's order, its place among the admission checks, its message and location (the parser's), a body
/// materialized after admission, and source programs, which the parser refuses unchanged.</item>
/// </list>
/// The same programs run on the Lean evaluator in <c>KatLangArityLaws/DuplicateNameAdmission.lean</c> and
/// <c>ValidationFrameGuards.lean</c>; the differential rows are the host-parent families HP-33, HP-40, HP-41 and HP-43.
/// </summary>
public sealed class DuplicateNameAdmissionTests
{
    // ── Fixtures (public constructors only) ────────────────────────────────────────────────────

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr X(string name) => new Expr.Param(name);
    private static Expr Add(Expr a, Expr b) => new Expr.Binary(BinaryOp.Add, a, b);
    private static Expr Div(Expr a, Expr b) => new Expr.Binary(BinaryOp.Div, a, b);
    private static OutputBundle Rows(params Expr[] rows) => new(rows);
    private static Expr Dot(Expr target, string name) => new Expr.DotCall(target, name, null);
    private static Expr Call(Expr callee, params Expr[] args) => new Expr.Call(callee, Rows(args));
    private static Expr Block(Algorithm algorithm) => new Expr.AlgorithmExpr(algorithm);
    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], Rows(rows));
    private static Algorithm.User With(IReadOnlyList<Property> properties, params Expr[] rows) => new(null, [], [], properties, Rows(rows));
    private static Algorithm.User Opening(Expr[] opens, IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], opens, properties, Rows(rows));
    private static Algorithm.User Under(ScopeCtx parent, IReadOnlyList<Property> properties, params Expr[] rows)
        => new(parent, [], [], properties, Rows(rows));

    private static Algorithm.User Fn(string[] parameters, IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, Algorithm.NormalParameters(parameters), [], properties, Rows(rows)) { HasExplicitParameterList = true };

    private static Property Prop(string name, Algorithm value) => new(name, value);
    private static Property Public(string name, Algorithm value) => new(name, value, IsPublic: true);
    private static Property Const(string name, int value) => Prop(name, Body(N(value)));
    private static Property PublicConst(string name, int value) => Public(name, Body(N(value)));
    private static Property Inc(string name, int delta, bool isPublic = false)
        => new(name, Fn(["x"], [], Add(X("x"), N(delta))), isPublic);

    /// <summary><c>Mid = { members / 0 }</c>.</summary>
    private static Property Mid(params Property[] members) => Prop("Mid", With(members, N(0)));
    private static Property[] TwoD() => [Const("D", 1), Const("D", 2)];
    private static ScopeCtx Scope(ScopeCtx? parent, params Property[] properties) => new(parent, [], properties);

    /// <summary>The root program: declare <paramref name="properties"/>, give <paramref name="rows"/>.</summary>
    private static Expr Program(IReadOnlyList<Property> properties, params Expr[] rows) => Block(With(properties, rows));

    /// <summary>The root opens a block whose pre-wired parent is the host level <paramref name="scope"/> and gives its
    /// public <c>Run</c>, declared beside <paramref name="members"/>.</summary>
    private static Expr OpenedThrough(ScopeCtx scope, Expr[] rows, params Property[] members)
        => Block(Opening([Block(Under(scope, [Public("Run", Body(rows)), .. members]))], [], R("Run")));

    /// <summary><c>Fam(0) = 1</c> / <c>Fam(n) = { D = 1 / D = 2 / n }</c>, or with one <c>D</c>.</summary>
    private static Property Family(bool duplicated)
        => Prop("Fam", new Algorithm.Conditional(null, [],
        [
            new CondBranch(new Pattern.LitInt(0), Body(N(1))),
            new CondBranch(new Pattern.Bind("n"), With(duplicated ? TwoD() : [Const("D", 1)], X("n"))),
        ]));

    /// <summary>A loop step <c>Step(s) = { declarations / s + 1 }</c> (a <c>while</c> step also gives <c>s &lt; 3</c>),
    /// run by the raw loop builtin.</summary>
    private static Expr Loop(BuiltinId loop, IReadOnlyList<Property> declarations, int rounds = 3)
    {
        var next = Add(X("s"), N(1));
        var step = new Algorithm.User(null, [new CaptureParameterPattern("s")], [], declarations, loop == BuiltinId.@while
            ? Rows(next, new Expr.Comparison(X("s"), [new ComparisonLink(ComparisonOp.Lt, N(3))]))
            : Rows(next));
        var start = Call(R("Step"), N(0));
        return Program([Prop("Step", step)], Call(Block(new Algorithm.Builtin(loop)), loop == BuiltinId.@while ? [start] : [start, N(rounds)]));
    }

    /// <summary>A level of <paramref name="width"/> filler names with <paramref name="placed"/> at their indexes.</summary>
    private static Property[] Wide(int width, params (int Index, Property Property)[] placed)
    {
        var properties = Enumerable.Range(0, width).Select(i => Const($"P{i}", i)).ToArray();
        foreach (var (index, property) in placed)
            properties[index] = property;
        return properties;
    }

    /// <summary>A refused program and the name its refusal carries (null: a nameless pair).</summary>
    private sealed record RefusedRow(Func<Expr> Build, string? Name);

    private static RefusedRow Row(string? name, Func<Expr> build) => new(build, name);

    private static readonly Dictionary<string, RefusedRow> Refused = Rows();

    private static Dictionary<string, RefusedRow> Rows()
    {
        var rows = new Dictionary<string, RefusedRow>
        {
            // ── Review § 2.4: programs that returned a value before the rule (the former outcome after "was"). ──
            // Mid = { D = 1 / D = 2 / 0 } / 5: nothing reads Mid. Was 5.
            ["A-U1"] = Row("D", () => Program([Mid(TwoD())], N(5))),
            ["A-U1 reversed"] = Row("D", () => Program([Mid(Const("D", 2), Const("D", 1))], N(5))),
            // Mid = { D = 1 / D = 2 / E = 5 / 0 } / Mid.E: a unique member beside the duplicate. Was 5.
            ["A-U2"] = Row("D", () => Program([Mid([.. TwoD(), Const("E", 5)])], Dot(R("Mid"), "E"))),
            // D(r) = 999 / Mid = { E = 1 / E = 2 / 0 } / Mid.D: a miss beside a duplicate took the extension. Was 999.
            ["A-U3"] = Row("E", () => Program([Mid(Const("E", 1), Const("E", 2)), Prop("D", Fn(["r"], [], N(999)))], Dot(R("Mid"), "D"))),
            // F(a, b) = b / F(Mid.D, 5): the selection is never demanded. Was 5.
            ["A-U4"] = Row("D", () => Program([Mid(TwoD()), Prop("F", Fn(["a", "b"], [], X("b")))], Call(R("F"), Dot(R("Mid"), "D"), N(5)))),
            // F(x) = { D = 1 / D = 2 / x } never called / 5. Was 5.
            ["A-U5"] = Row("D", () => Program([Prop("F", Fn(["x"], TwoD(), X("x")))], N(5))),
            // A host level { W = 1 / V = 5 / W = 2 }; a child reads V. Was 5.
            ["A-U6"] = Row("W", () => OpenedThrough(Scope(null, Const("W", 1), Const("V", 5), Const("W", 2)), [R("V")])),
            // Mid = { public D = 1 / public D = 2 } / Inner = { open Mid / D }: an opened provider. Was 1; reversed, 2.
            ["A-U7"] = Row("D", () => Program([Mid(PublicConst("D", 1), PublicConst("D", 2)), Prop("Inner", Opening([R("Mid")], [], R("D")))], R("Inner"))),
            ["A-U7 reversed"] = Row("D", () => Program([Mid(PublicConst("D", 2), PublicConst("D", 1)), Prop("Inner", Opening([R("Mid")], [], R("D")))], R("Inner"))),
            // The same with D(x) declared twice, called D(3). Was 13, the first declaration.
            ["A-U7c"] = Row("D", () => Program([Mid(Inc("D", 10, isPublic: true), Inc("D", 20, isPublic: true)),
                Prop("Inner", Opening([R("Mid")], [], Call(R("D"), N(3))))], R("Inner"))),
            // Only the second is public. Was 2.
            ["A-U7p"] = Row("D", () => Program([Mid(Const("D", 1), PublicConst("D", 2)), Prop("Inner", Opening([R("Mid")], [], R("D")))], R("Inner"))),
            // Only the first is public. Was 1.
            ["A-U7q"] = Row("D", () => Program([Mid(PublicConst("D", 1), Const("D", 2)), Prop("Inner", Opening([R("Mid")], [], R("D")))], R("Inner"))),
            // The opened provider duplicates another name; the reader reads E. Was 5.
            ["A-U8"] = Row("D", () => Program([Mid(PublicConst("D", 1), PublicConst("D", 2), PublicConst("E", 5)),
                Prop("Inner", Opening([R("Mid")], [], R("E")))], R("Inner"))),
            // A clause family whose unselected branch body holds the duplicate: Fam(0). Was 1.
            ["A-U10"] = Row("D", () => Program([Family(duplicated: true)], Call(R("Fam"), N(0)))),
            // Rows (1 / 0), Mid.D over two D: admission precedes every row. Was DivisionByZero.
            ["A-U11"] = Row("D", () => Program([Mid(TwoD())], Div(N(1), N(0)), Dot(R("Mid"), "D"))),
            // An alias with two own X that nothing reads. Was 5.
            ["A-U13"] = Row("X", () => Program([Mid(Const("D", 1)),
                Prop("A", new Algorithm.Alias(null, [], [Const("X", 1), Const("X", 2)], R("Mid")))], N(5))),
            // A host level with a duplicate that the child's own declaration shadows. Was 7.
            ["A-U14"] = Row("V", () => OpenedThrough(Scope(null, Const("V", 1), Const("V", 2)), [R("V")], Const("V", 7))),
            // The root opens a provider declaring D twice and reads D. Was 1.
            ["X-A1"] = Row("D", () => Block(Opening([R("Mid")], [Prop("Mid", With([PublicConst("D", 1), PublicConst("D", 2)], N(0)))], R("D")))),
            // A host level opens a provider declaring D twice; a child reads D. Was 1.
            ["X-A2"] = Row("D", () =>
            {
                var scope = new ScopeCtx(null, [Block(With([PublicConst("D", 1), PublicConst("D", 2)], N(0)))], []);
                return Block(Opening([Block(Under(scope, [Public("Run", Body(R("D")))]))], [], R("Run")));
            }),

            // ── Programs a lookup route refused before the rule: refused still, now before any row. ──
            ["dot read Mid.D"] = Row("D", () => Program([Mid(TwoD())], Dot(R("Mid"), "D"))),
            ["dot read Mid.D, reversed"] = Row("D", () => Program([Mid(Const("D", 2), Const("D", 1))], Dot(R("Mid"), "D"))),
            ["the value of Mid"] = Row("D", () => Program([Mid(TwoD())], R("Mid"))),
            ["a root with two D"] = Row("D", () => Program([.. TwoD(), Const("E", 5)], R("E"))),
            ["a host level read through the parent search"] = Row("V", () => OpenedThrough(Scope(null, Const("V", 1), Const("V", 2)), [R("V")])),
            ["an open Mid.D step"] = Row("D", () => Program(
                [Mid(Public("D", With([PublicConst("P", 1)])), Public("D", With([PublicConst("P", 2)]))),
                    Prop("Inner", Opening([Dot(R("Mid"), "D")], [], R("P")))], R("Inner"))),
            ["a called F whose body holds a duplicate"] = Row("D", () => Program([Prop("F", Fn(["x"], TwoD(), X("x")))], Call(R("F"), N(3)))),
            ["a host level declaring F(x) twice, called"] = Row("F", () => OpenedThrough(Scope(null, Inc("F", 10), Inc("F", 20)), [Call(R("F"), N(3))])),
            ["a selected clause body"] = Row("D", () => Program([Family(duplicated: true)], Call(R("Fam"), N(7)))),
            ["a carrier alias read by A.X"] = Row("X", () => Program([Const("G", 0),
                Prop("A", new Algorithm.Alias(null, [], [PublicConst("X", 1), PublicConst("X", 2)], R("G")) { IsReference = false })], Dot(R("A"), "X"))),
            ["Mid.Arguments over two members named Arguments"] = Row("Arguments", () => Program(
                [Mid(Const("Arguments", 1), Const("Arguments", 2))], Dot(R("Mid"), "Arguments"))),
            // Rows tick(), Mid.D: the tick is never charged.
            ["a tick before the read"] = Row("D", () => Program([Mid(TwoD())], Call(R("tick")), Dot(R("Mid"), "D"))),

            // ── Visibility takes no part. ─────────────────────────────────────────────────────────
            ["public twice, unread"] = Row("D", () => Program([Mid(PublicConst("D", 1), PublicConst("D", 2))], N(5))),
            ["public then private, unread"] = Row("D", () => Program([Mid(PublicConst("D", 1), Const("D", 2))], N(5))),
            ["private then public, unread"] = Row("D", () => Program([Mid(Const("D", 1), PublicConst("D", 2))], N(5))),
            ["local-only then exported"] = Row("D", () => Program([Mid(
                new Property("D", Body(N(1)), IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters), Const("D", 2))], N(5))),

            // ── An alias's own declarations, a transparent reference's and a carrier's, read or not. ──
            ["a transparent alias with two own X, read"] = Row("X", () => Program([Mid(Const("D", 1)),
                Prop("A", new Algorithm.Alias(null, [], [Const("X", 1), Const("X", 2)], R("Mid")))], R("A"))),
            ["a carrier alias with two own X, unread"] = Row("X", () => Program([Const("G", 0),
                Prop("A", new Algorithm.Alias(null, [], [Const("X", 1), Const("X", 2)], R("G")) { IsReference = false })], N(5))),

            // ── Clause families: every branch body, selected or not. ──────────────────────────────
            ["a family never called"] = Row("D", () => Program([Family(duplicated: true)], N(5))),
            ["a family's first branch body"] = Row("D", () => Program([Prop("Fam", new Algorithm.Conditional(null, [],
                [new CondBranch(new Pattern.LitInt(0), With(TwoD(), N(1))), new CondBranch(new Pattern.Bind("n"), Body(X("n")))]))],
                Call(R("Fam"), N(7)))),

            // ── Loop-step bodies, on the planned and on the generic loop, run or not. ─────────────
            ["a repeat step body"] = Row("D", () => Loop(BuiltinId.@repeat, TwoD())),
            ["a repeat step body, zero rounds"] = Row("D", () => Loop(BuiltinId.@repeat, TwoD(), rounds: 0)),
            ["a while step body"] = Row("D", () => Loop(BuiltinId.@while, TwoD())),

            // ── Host-supplied parent levels: any level of the chain, its opens and its declarations' own levels. ──
            ["a grandparent host level"] = Row("G", () => OpenedThrough(Scope(Scope(null, Const("G", 1), Const("G", 2)), Const("V", 5)), [R("V")])),
            ["a host level's declaration's own level"] = Row("D", () => OpenedThrough(Scope(null, Const("V", 5), Mid(TwoD())), [R("V")])),
            ["a host level of a declaration nothing reads"] = Row("H", () => Program(
                [Prop("Far", Under(Scope(null, Const("H", 1), Const("H", 2)), [], N(0)))], N(5))),

            // ── Wherever a block is written: a row, a call argument, an open target, a nested declaration. ──
            ["a block written in a row"] = Row("D", () => Program([], Add(N(1), Block(With(TwoD(), N(1)))))),
            ["a block written as a call argument"] = Row("D", () => Program([Prop("F", Fn(["a", "b"], [], X("b")))],
                Call(R("F"), Block(With(TwoD(), N(1))), N(5)))),
            ["a block written as an open target"] = Row("D", () => Block(Opening([Block(With(TwoD()))], [], N(5)))),
            ["three levels down"] = Row("D", () => Program([Prop("A", With([Prop("B", With([Prop("C", With(TwoD(), N(0)))], N(0)))], N(0)))], N(5))),

            // ── Wide lists (the hashed verdict above 16 names) and host-built nameless or empty names. ──
            ["a wide level, the last name repeats the first"] = Row("P0", () => Program([Prop("Wide", With(Wide(40, (39, Const("P0", 99))), N(0)))], N(5))),
            ["a level of 17 names"] = Row("P3", () => Program([Prop("Wide", With(Wide(17, (16, Const("P3", 99))), N(0)))], N(5))),
            ["a level of 16 names"] = Row("P3", () => Program([Prop("Wide", With(Wide(16, (15, Const("P3", 99))), N(0)))], N(5))),
            ["a wide host level"] = Row("P7", () => OpenedThrough(Scope(null, Wide(64, (40, Const("P7", 99)))), [R("P1")])),
            ["two nameless declarations"] = Row(null, () => Program([Mid(Const(null!, 1), Const(null!, 2))], N(5))),
            ["a nameless pair before a named pair"] = Row(null, () => Program([Mid(Const(null!, 1), Const("D", 1), Const(null!, 2), Const("D", 2))], N(5))),
            ["a named pair before a nameless pair"] = Row("D", () => Program([Mid(Const(null!, 1), Const("D", 1), Const("D", 2), Const(null!, 2))], N(5))),
            ["the empty name twice"] = Row("", () => Program([Mid(Const("", 1), Const("", 2))], N(5))),
        };

        // The structural parent search's host chains with both declarations of a name in one level: the value route, an
        // open target's head and a static reference's head, with and without a nearer declaration that shadows them.
        foreach (var (id, build, name) in StructuralParentLookupTests.DuplicatedScenarios())
            rows.Add("parent search: " + id, Row(name, build));
        return rows;
    }

    /// <summary>The positive controls: every level declares each name once. Each gives one atom.</summary>
    private static readonly Dictionary<string, (Func<Expr> Build, int Value)> Admitted = new()
    {
        ["unique names"] = (() => Program([Mid(Const("D", 1), Const("E", 2))], Add(Dot(R("Mid"), "D"), Dot(R("Mid"), "E"))), 3),
        // F(0) = 1 / F(n) = n: a clause group is ONE declaration of F.
        ["a clause group, F(0)"] = (() => Program([Prop("F", new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.LitInt(0), Body(N(1))), new CondBranch(new Pattern.Bind("n"), Body(X("n")))]))], Call(R("F"), N(0))), 1),
        ["a clause group, F(7)"] = (() => Program([Prop("F", new Algorithm.Conditional(null, [],
            [new CondBranch(new Pattern.LitInt(0), Body(N(1))), new CondBranch(new Pattern.Bind("n"), Body(X("n")))]))], Call(R("F"), N(7))), 7),
        ["one name in two levels"] = (() => Program([Prop("A", With([Const("D", 1)], N(0))), Prop("B", With([Const("D", 2)], N(0)))],
            Add(Dot(R("A"), "D"), Dot(R("B"), "D"))), 3),
        ["a nested level declares its parent's name"] = (() => Program([Const("D", 1), Prop("M", With([Const("D", 2)], R("D")))], Add(R("D"), R("M"))), 3),
        ["one list shared by two levels"] = (() =>
        {
            Property[] shared = [Const("D", 1), Const("E", 2)];
            return Program([Prop("A", With(shared, N(0))), Prop("B", With(shared, N(0)))], Add(Dot(R("A"), "D"), Dot(R("B"), "E")));
        }, 3),
        ["names that differ in case"] = (() => Program([Mid(Const("d", 1), Const("D", 2))], Add(Dot(R("Mid"), "d"), Dot(R("Mid"), "D"))), 3),
        ["one nameless declaration and one empty name"] = (() => Program([Mid(Const(null!, 1), Const("", 2), Const("D", 3))], Dot(R("Mid"), "D")), 3),
        ["a wide level of unique names"] = (() => Program([Prop("Wide", With(Wide(40), N(0)))], Dot(R("Wide"), "P7")), 7),
        ["a host level and a child that shadows it"] = (() => OpenedThrough(Scope(null, Const("V", 1), Const("W", 2)), [R("V")], Const("V", 7)), 7),
        ["a host level's opened provider"] = (() =>
        {
            var scope = new ScopeCtx(null, [Block(With([PublicConst("D", 1), PublicConst("E", 2)], N(0)))], []);
            return Block(Opening([Block(Under(scope, [Public("Run", Body(R("D")))]))], [], R("Run")));
        }, 1),
        ["a family whose branch bodies declare one name each"] = (() => Program([Family(duplicated: false)], Call(R("Fam"), N(7))), 7),
        ["an alias with one own declaration"] = (() => Program([Mid(Const("D", 1)),
            Prop("A", new Algorithm.Alias(null, [], [Const("X", 1)], R("Mid")))], N(5)), 5),
        ["a repeat step body"] = (() => Loop(BuiltinId.@repeat, [Const("D", 1)]), 3),
        ["a while step body"] = (() => Loop(BuiltinId.@while, [Const("D", 1)]), 3),
    };

    public static TheoryData<string> RefusedIds => new(Refused.Keys);
    public static TheoryData<string> AdmittedIds => new(Admitted.Keys);

    // ── Entries ─────────────────────────────────────────────────────────────────────────────

    /// <summary>One run: its error, or its one atom; the steps it charged where the entry observes them.</summary>
    private readonly record struct Observed(EvalError? Error, string? Value, long? Steps = null);

    private sealed record Entry(string Name, Func<Expr, HostOperations, Task<Observed>> Run);

    private static Observed Of(EvalResult<Result> result)
        => result.IsOk ? new(null, SemanticExplorerHarness.Neutral(result.Value)) : new(result.Error, null);

    private static Observed Of(EvalResult<IReadOnlyList<Decimal128>> result)
        => result.IsOk ? new(null, string.Join(", ", result.Value.Select(atom => SemanticExplorerHarness.Neutral(new Result.Atom(atom))))) : new(result.Error, null);

    private static Observed Of((EvalResult<Evaluator.CountedResult> Result, EvaluationBudget Budget) run)
        => run.Result.IsOk
            ? new(null, SemanticExplorerHarness.Neutral(run.Result.Value.Value), run.Budget.ConsumedSteps)
            : new(run.Result.Error, null, run.Budget.ConsumedSteps);

    private static Entry Sync(string name, Func<Expr, HostOperations, Observed> run)
        => new(name, (program, operations) => Task.FromResult(run(program, operations)));

    /// <summary>
    /// EVERY public entry that evaluates a prebuilt AST — the five overloads each of <see cref="Evaluator.Run(Expr)"/>,
    /// <see cref="Evaluator.RunFlat(Expr)"/>, <see cref="Evaluator.RunAsync(Expr)"/> and
    /// <see cref="Evaluator.RunFlatAsync(Expr)"/> — then the counted internal entries, which report the charged steps:
    /// the generic and the optimized synchronous run, the top-level property run and the asynchronous twin with a
    /// completing and with a suspending cache.
    /// </summary>
    private static readonly Entry[] Entries =
    [
        Sync("Run(expr)", (e, _) => Of(Evaluator.Run(e))),
        Sync("Run(expr, limits)", (e, _) => Of(Evaluator.Run(e, limits: null))),
        Sync("Run(expr, limits, token)", (e, _) => Of(Evaluator.Run(e, null, CancellationToken.None))),
        Sync("Run(expr, limits, seed, token)", (e, _) => Of(Evaluator.Run(e, null, 7L, CancellationToken.None))),
        Sync("Run(expr, operations, limits, seed, token)", (e, operations) => Of(Evaluator.Run(e, operations, null, null, CancellationToken.None))),
        Sync("RunFlat(expr)", (e, _) => Of(Evaluator.RunFlat(e))),
        Sync("RunFlat(expr, limits)", (e, _) => Of(Evaluator.RunFlat(e, limits: null))),
        Sync("RunFlat(expr, limits, token)", (e, _) => Of(Evaluator.RunFlat(e, null, CancellationToken.None))),
        Sync("RunFlat(expr, limits, seed, token)", (e, _) => Of(Evaluator.RunFlat(e, null, 7L, CancellationToken.None))),
        Sync("RunFlat(expr, operations, limits, seed, token)", (e, operations) => Of(Evaluator.RunFlat(e, operations, null, null, CancellationToken.None))),
        new("RunAsync(expr)", async (e, _) => Of(await Evaluator.RunAsync(e))),
        new("RunAsync(expr, limits)", async (e, _) => Of(await Evaluator.RunAsync(e, limits: null))),
        new("RunAsync(expr, limits, token)", async (e, _) => Of(await Evaluator.RunAsync(e, null, CancellationToken.None))),
        new("RunAsync(expr, limits, seed, token)", async (e, _) => Of(await Evaluator.RunAsync(e, null, 7L, CancellationToken.None))),
        new("RunAsync(expr, operations, limits, seed, token)", async (e, operations) => Of(await Evaluator.RunAsync(e, operations, null, null, CancellationToken.None))),
        new("RunFlatAsync(expr)", async (e, _) => Of(await Evaluator.RunFlatAsync(e))),
        new("RunFlatAsync(expr, limits)", async (e, _) => Of(await Evaluator.RunFlatAsync(e, limits: null))),
        new("RunFlatAsync(expr, limits, token)", async (e, _) => Of(await Evaluator.RunFlatAsync(e, null, CancellationToken.None))),
        new("RunFlatAsync(expr, limits, seed, token)", async (e, _) => Of(await Evaluator.RunFlatAsync(e, null, 7L, CancellationToken.None))),
        new("RunFlatAsync(expr, operations, limits, seed, token)", async (e, operations) => Of(await Evaluator.RunFlatAsync(e, operations, null, null, CancellationToken.None))),
        Sync("counted, generic", (e, _) => Of(Evaluator.RunCountedObserved(e, enableOptimizations: false))),
        Sync("counted, optimized", (e, _) => Of(Evaluator.RunCountedObserved(e, enableOptimizations: true))),
        Sync("counted, top-level properties", (e, _) =>
        {
            var result = Evaluator.RunCountedWithTopLevelProperties(e, ["Mid"], UncachedZeroArgPropertyResultCache.Instance);
            return result.IsOk ? new(null, SemanticExplorerHarness.Neutral(result.Value.Output.Value)) : new(result.Error, null);
        }),
        new("counted, asynchronous twin", async (e, _) => Of(await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(e, zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())))),
        new("counted, suspending twin", async (e, _) => Of(await AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedObservedAsync(e, zeroArgPropertyResultCache: new SuspendingAsyncZeroArgPropertyResultCache())))),
    ];

    private sealed class Probe
    {
        public int Calls;
        public HostOperations Operations { get; }

        public Probe() => Operations = HostOperations.Create(HostOperation.Create("Probe", (_, _) =>
        {
            Calls++;
            return new Result.Atom(1);
        }));
    }

    // ── The table ───────────────────────────────────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(RefusedIds))]
    public async Task ALevelThatDeclaresANameTwice_IsRefusedOnEveryEntry_BeforeAnyRow(string id)
    {
        var row = Refused[id];
        foreach (var entry in Entries)
        {
            var probe = new Probe();
            var observed = await entry.Run(row.Build(), probe.Operations);
            Assert.True(observed.Error is not null, $"{id} on {entry.Name}: returned {observed.Value}");
            // The admission's own error, with no evaluation frame around it.
            var refusal = observed.Error as EvalError.DuplicateProperty;
            Assert.True(refusal is not null, $"{id} on {entry.Name}: {observed.Error}");
            Assert.True(row.Name == refusal.Name, $"{id} on {entry.Name}: names '{refusal.Name}'");
            // A host-built tree records no location.
            Assert.Null(refusal.Span);
            // Before any row: nothing was charged, so nothing was evaluated, called or published.
            if (observed.Steps is { } steps)
                Assert.True(steps == 0, $"{id} on {entry.Name} charged {steps} steps");
            Assert.Equal(0, probe.Calls);
        }
    }

    [Theory]
    [MemberData(nameof(AdmittedIds))]
    public async Task ALevelThatDeclaresEachNameOnce_KeepsItsValueOnEveryEntry(string id)
    {
        var (build, value) = Admitted[id];
        foreach (var entry in Entries)
        {
            var observed = await entry.Run(build(), new Probe().Operations);
            Assert.True(observed.Error is null, $"{id} on {entry.Name}: {observed.Error}");
            Assert.True(SemanticExplorerHarness.Neutral(new Result.Atom(value)) == observed.Value, $"{id} on {entry.Name}: {observed.Value}");
        }
    }

    /// <summary>The table holds every witness of the rule consolidation review § 2.4.</summary>
    [Fact]
    public void TheTable_HoldsEveryReviewWitness()
    {
        string[] witnesses =
        [
            "A-U1", "A-U2", "A-U3", "A-U4", "A-U5", "A-U6", "A-U7", "A-U7c", "A-U7p", "A-U7q", "A-U8", "A-U10", "A-U11",
            "A-U13", "A-U14", "X-A1", "X-A2",
        ];
        Assert.All(witnesses, id => Assert.Contains(id, Refused.Keys));
        Assert.Equal(14, StructuralParentLookupTests.DuplicatedScenarios().Count());
    }

    // ── Nothing runs: no host operation, in rows before the duplicate's level is ever read ─────────

    [Fact]
    public async Task AHostOperationInAnEarlierRow_IsNeverCalled_AndIsCalledOnceWithoutTheDuplicate()
    {
        // Rows Probe(), Mid.D.
        Expr Build(bool duplicated)
            => Program([Mid(duplicated ? TwoD() : [Const("D", 1)])], Call(R("Probe")), Dot(R("Mid"), "D"));

        foreach (var entry in Entries.Where(entry => entry.Name.Contains("operations", StringComparison.Ordinal)))
        {
            var refused = new Probe();
            var observed = await entry.Run(Build(duplicated: true), refused.Operations);
            Assert.Equal("D", Assert.IsType<EvalError.DuplicateProperty>(observed.Error).Name);
            Assert.Equal(0, refused.Calls);

            var admitted = new Probe();
            var control = await entry.Run(Build(duplicated: false), admitted.Operations);
            Assert.True(control.Error is null, $"{entry.Name}: {control.Error}");
            Assert.Equal(1, admitted.Calls);
        }
    }

    // ── The verdict: the first level in input order, and in it the first repeated declaration ───────

    private static Property[] Twice(string name) => [Const(name, 1), Const(name, 2)];

    public static TheoryData<string, string> FirstInOrder => new()
    {
        // In one level: the first declaration whose name an earlier one already has.
        { "[A, B, B, A]", "B" },
        { "[A, B, A, B]", "A" },
        // Across levels, depth first: a level, its open targets, its declarations, its rows, then its parent scope.
        { "level, open, declaration, row, parent", "L" },
        { "open, declaration, row, parent", "O" },
        { "declaration, row, parent", "P" },
        { "row, parent", "R" },
        { "parent", "H" },
        // A declaration's own levels come before the next declaration's.
        { "two declarations", "X" },
        // A host level's opens and declarations come before its parent level.
        { "host level, then its parent", "N" },
    };

    private static Expr FirstInOrderProgram(string id)
    {
        Expr Levels(bool level, bool open, bool declaration, bool row)
            => Block(new Algorithm.User(Scope(null, Twice("H")), [],
                [Block(With(open ? Twice("O") : [], N(0)))],
                [.. level ? Twice("L") : [], Prop("M", With(declaration ? Twice("P") : [], N(0)))],
                Rows(Block(With(row ? Twice("R") : [], N(5))))));
        return id switch
        {
            "[A, B, B, A]" => Program([Mid(Const("A", 1), Const("B", 2), Const("B", 3), Const("A", 4))], N(5)),
            "[A, B, A, B]" => Program([Mid(Const("A", 1), Const("B", 2), Const("A", 3), Const("B", 4))], N(5)),
            "level, open, declaration, row, parent" => Levels(true, true, true, true),
            "open, declaration, row, parent" => Levels(false, true, true, true),
            "declaration, row, parent" => Levels(false, false, true, true),
            "row, parent" => Levels(false, false, false, true),
            "parent" => Levels(false, false, false, false),
            "two declarations" => Program([Prop("A", With([Prop("In", With(Twice("X"), N(0)))], N(0))), Prop("B", With(Twice("Y"), N(0)))], N(5)),
            "host level, then its parent" => OpenedThrough(new ScopeCtx(Scope(null, Twice("F")), [], [Prop("Near", With(Twice("N"), N(0)))]), [N(5)]),
            _ => throw new ArgumentOutOfRangeException(nameof(id), id, null),
        };
    }

    [Theory]
    [MemberData(nameof(FirstInOrder))]
    public async Task TheRefusal_NamesTheFirstRepeatedName_InInputOrder(string id, string name)
    {
        foreach (var entry in Entries)
        {
            var observed = await entry.Run(FirstInOrderProgram(id), new Probe().Operations);
            Assert.True(observed.Error is EvalError.DuplicateProperty refusal && refusal.Name == name, $"{id} on {entry.Name}: {observed.Error}");
        }
    }

    // ── The rule's place among the admission checks ─────────────────────────────────────────────

    /// <summary>
    /// Which error wins when a program breaks two admission rules, whichever of the two is declared first: the
    /// structural preflight, the alias declaration rule and the algorithm body rule win against the duplicate, and the
    /// duplicate wins against every violation of the validation walk and against every run-time error (A-U11).
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task AmongTheAdmissionChecks_TheDuplicateComesAfterTheDeclarationRules_AndBeforeTheWalk(bool duplicateFirst)
    {
        Expr Beside(params Property[] other)
            => Program(duplicateFirst ? [Mid(TwoD()), .. other] : [.. other, Mid(TwoD())], N(5));

        // The structural preflight: a cycle.
        var members = new List<Property>();
        var cyclic = new Algorithm.User(null, [], [], members, Rows(N(1)));
        members.Add(new Property("Self", cyclic));
        // The alias declaration rule: a copy of A with another target.
        var alias = new Algorithm.Alias(null, [], [], Dot(R("Holder"), "m"));
        // The algorithm body rule: a copy of Ten with other rows.
        var ten = Body(N(10));

        foreach (var entry in Entries)
        {
            async Task<EvalError?> Error(Expr program) => (await entry.Run(program, new Probe().Operations)).Error;

            Assert.IsType<EvalError.AstCycleDetected>(await Error(Beside(Prop("Cyclic", cyclic))));
            Assert.IsType<EvalError.IllegalInEval>(await Error(Beside(
                Prop("A", alias), Prop("Copy", alias with { Target = R("Holder") }), Prop("Holder", With([PublicConst("m", 5)], N(0))))));
            Assert.IsType<EvalError.IllegalInEval>(await Error(Beside(Prop("Ten", ten), Prop("Copy", ten with { Output = Rows(N(20)) }))));

            // The walk's violations: written parameters without output, and an alias whose target is no static path.
            Assert.IsType<EvalError.DuplicateProperty>(await Error(Beside(Prop("G", Fn(["x"], [])))));
            Assert.IsType<EvalError.DuplicateProperty>(await Error(Beside(Prop("A", new Algorithm.Alias(null, [], [], Add(N(1), N(2)))))));
        }

        // The controls: each neighbour alone is its own refusal.
        Assert.IsType<EvalError.ExplicitParametersRequireOutput>(Evaluator.Run(Program([Prop("G", Fn(["x"], []))], N(5))).Error);
        Assert.IsType<EvalError.IllegalInEval>(Evaluator.Run(Program([Prop("A", new Algorithm.Alias(null, [], [], Add(N(1), N(2))))], N(5))).Error);
    }

    [Fact]
    public void TheRefusal_IsTheValidationViolation_FoundAfterTheBodyRuleAndBeforeTheWalk()
    {
        var violation = Assert.IsType<PreEvaluationAstViolation.DuplicateProperty>(
            AlgorithmValidation.FindFirstPreEvaluationViolation(Program([Mid(TwoD()), Prop("G", Fn(["x"], []))], N(5))));
        Assert.Equal("D", violation.Name);
        Assert.Null(violation.Span);

        // The admission walk proves the rule for a program that holds it, so validation makes no scan of its own.
        var admitted = Program([Mid(Const("D", 1), Const("E", 2))], N(5));
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(admitted, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts, propertyBindings: new PropertyBindingIndexCache()));
        Assert.True(facts.DeclaresEachNameOnce);
        Assert.False(facts.RepeatedNamesDecided);
        // A walk that met a duplicate asked every level all the same, and says so: the ordered scan reads its verdicts.
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(Refused["A-U1"].Build(), EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out var refusedFacts, propertyBindings: new PropertyBindingIndexCache()));
        Assert.False(refusedFacts.DeclaresEachNameOnce);
        Assert.True(refusedFacts.RepeatedNamesDecided);
        // Without the run's verdict table the walk asks nothing and proves nothing: validation asks the levels.
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(admitted, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out var unasked));
        Assert.False(unasked.DeclaresEachNameOnce);
        Assert.False(unasked.RepeatedNamesDecided);
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(admitted));
    }

    // ── The validation entry without a run: the same verdicts, with no traversal of its own ─────────

    private static PreEvaluationAstViolation? Gate(Expr program) => AlgorithmValidation.FindFirstPreEvaluationViolation(program);

    /// <summary>
    /// The public validation entry has no admission walk, so its algorithm body scan asks the levels and the ordered
    /// scan reads what it stored. On every row of the table its verdict is the run's, and it is the verdict of the
    /// ordered scan deciding every list by itself (a private table, nothing stored beforehand).
    /// </summary>
    [Fact]
    public void TheValidationEntry_GivesTheRunsVerdict_OnEveryRowOfTheTable()
    {
        foreach (var (id, row) in Refused)
        {
            var violation = Gate(row.Build()) as PreEvaluationAstViolation.DuplicateProperty;
            Assert.True(violation is not null && violation.Name == row.Name, $"{id}: {Gate(row.Build())}");
            var alone = DuplicatePropertyNames.FindFirst(row.Build(), work: null);
            Assert.True(alone is not null && alone.Name == row.Name, $"{id}, the ordered scan alone: {alone}");
        }

        foreach (var (id, (build, _)) in Admitted)
        {
            Assert.True(Gate(build()) is null, $"{id}: {Gate(build())}");
            Assert.Null(DuplicatePropertyNames.FindFirst(build(), work: null));
        }

        foreach (var row in FirstInOrder)
        {
            var (id, name) = ((string)row[0], (string)row[1]);
            Assert.Equal(name, Assert.IsType<PreEvaluationAstViolation.DuplicateProperty>(Gate(FirstInOrderProgram(id))).Name);
            Assert.Equal(name, DuplicatePropertyNames.FindFirst(FirstInOrderProgram(id), work: null)!.Name);
        }

        // The rules before it keep their precedence on this entry too, whichever is declared first.
        var ten = Body(N(10));
        Property[] conflict = [Prop("Ten", ten), Prop("Copy", ten with { Output = Rows(N(20)) })];
        Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(Gate(Program([Mid(TwoD()), .. conflict], N(5))));
        Assert.IsType<PreEvaluationAstViolation.AlgorithmBodyConflict>(Gate(Program([.. conflict, Mid(TwoD())], N(5))));
    }

    /// <summary>
    /// No list is decided twice in one admission. The walk — the admission walk of a run, or the body scan of the
    /// validation entry — asks every level once and stores the verdict of each list that repeats a name; the ordered
    /// scan that reports the refusal reads those verdicts and reads no declaration list for a verdict again.
    /// </summary>
    [Fact]
    public void TheOrderedScan_ReadsTheVerdictsTheWalkStored_AndDecidesNoListAgain()
    {
        // Mid = { D = 1 / E = 2 / D = 3 / 0 } / 5, the level's list counting its reads. A short list and a wide one.
        foreach (var members in new Property[][] { [Const("D", 1), Const("E", 2), Const("D", 3)], Wide(40, (39, Const("P0", 99))) })
        {
            var counted = new FrameReadCountingList<Property>(members);
            var program = Program([Prop("Mid", With(counted, N(0)))], N(5));
            var bindings = new PropertyBindingIndexCache();
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts, propertyBindings: bindings));
            Assert.True(facts.RepeatedNamesDecided);
            Assert.Equal(1, bindings.DuplicateVerdictCount);
            Assert.Same(members[^1], bindings.DecidedFirstDuplicate(counted));

            // The ordered scan over the walk's table: the verdict, without one read of the list.
            counted.Reads = 0;
            var read = DuplicatePropertyNames.FindFirst(program, work: null, bindings: bindings, levelsDecided: true);
            Assert.Equal(members[^1].Name, read!.Name);
            Assert.Equal(0, counted.Reads);

            // The control: a scan that may not rely on the walk decides the list itself.
            var decided = DuplicatePropertyNames.FindFirst(program, work: null, bindings: new PropertyBindingIndexCache());
            Assert.Equal(members[^1].Name, decided!.Name);
            Assert.True(counted.Reads > 0);

            // A private table holds no verdict of an earlier walk, whatever the caller claims.
            counted.Reads = 0;
            Assert.Equal(members[^1].Name, DuplicatePropertyNames.FindFirst(program, work: null, levelsDecided: true)!.Name);
            Assert.True(counted.Reads > 0);
        }

        // A whole admission reads the short list for the traversals of its rules and for ONE scan of its names;
        // the ordered scan that reports the refusal adds no read.
        static (FrameReadCountingList<Property> List, Expr Program) Refusing()
        {
            var counted = new FrameReadCountingList<Property>([Const("D", 1), Const("E", 2), Const("D", 3)]);
            return (counted, Program([Prop("Mid", With(counted, N(0)))], N(5)));
        }

        // One scan of the level reads each of its three declarations once.
        var (scan, _) = Refusing();
        Assert.NotNull(AlgorithmAccessors.FirstDuplicateProperty(scan));
        Assert.Equal(3, scan.Reads);

        // A run: the admission walk follows the level's edges and asks it once; the algorithm body scan, whose rule
        // is judged first, visits it; the ordered scan stops at the level with the stored verdict.
        var (edges, edgesProgram) = Refusing();
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(edgesProgram, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out _));
        var (walk, walkProgram) = Refusing();
        Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(walkProgram, EvaluationLimits.MaxSupportedAstDepth,
            AstConsumerProfile.EvaluatorIterativeJoinSpines, out _, propertyBindings: new PropertyBindingIndexCache()));
        Assert.Equal(edges.Reads + scan.Reads, walk.Reads);
        var (bodies, bodiesProgram) = Refusing();
        Assert.Null(AlgorithmDeclarationBodies.FindFirstConflict(bodiesProgram, work: null, nodeCountHint: 0));
        var (run, runProgram) = Refusing();
        Assert.Equal("D", Assert.IsType<EvalError.DuplicateProperty>(Evaluator.Run(runProgram).Error).Name);
        Assert.Equal(walk.Reads + bodies.Reads, run.Reads);

        // The validation entry has no admission walk: its alias scan visits the level, its body scan visits it
        // and asks it once, and the ordered scan reads the stored verdict.
        var (aliases, aliasesProgram) = Refusing();
        Assert.Null(AliasDeclarationTargets.FindFirstConflict(aliasesProgram, work: null, nodeCountHint: 0));
        var (asking, askingProgram) = Refusing();
        Assert.Null(AlgorithmDeclarationBodies.FindFirstConflictAskingLevels(
            askingProgram, work: null, nodeCountHint: 0, new PropertyBindingIndexCache(), out var someLevelRepeatsName));
        Assert.True(someLevelRepeatsName);
        Assert.Equal(bodies.Reads + scan.Reads, asking.Reads);
        var (gate, gateProgram) = Refusing();
        Assert.Equal("D", Assert.IsType<PreEvaluationAstViolation.DuplicateProperty>(Gate(gateProgram)).Name);
        Assert.Equal(aliases.Reads + asking.Reads, gate.Reads);
    }

    // ── The diagnostic: the parser's message, at the second declaration when the tree records it ────

    private const string Source = "Mid = {\n  D = 1\n  D = 2\n  0\n}\n5";

    [Fact]
    public void TheDiagnostic_IsTheParsers_Code_Message_AndLocation()
    {
        var parsed = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(Source));
        var written = Assert.Single(parsed.Errors);
        Assert.Equal(KatLangErrorCode.DuplicateProperty, written.Code);
        Assert.Equal("Property 'D' is already defined.", written.Message);
        var location = Assert.NotNull(written.Span);
        Assert.Equal(new SourcePosition(3, 3), location.Start);

        // The host-built twin, its second declaration located where the source wrote it.
        Expr Twin(bool firstLocated, bool secondLocated)
        {
            var first = Const("D", 1) with { DeclarationSpans = firstLocated ? [new SourceSpan(new(2, 3), new(2, 4))] : [] };
            var second = Const("D", 2) with { DeclarationSpans = secondLocated ? [location] : [] };
            return Program([Mid(first, second)], N(5));
        }

        var refusal = Assert.IsType<EvalError.DuplicateProperty>(Evaluator.Run(Twin(firstLocated: true, secondLocated: true)).Error);
        Assert.Equal(location, refusal.Span);
        var reported = KatLangError.FromEvalError(refusal);
        Assert.Equal(written.Code, reported.Code);
        Assert.Equal(written.Message, reported.Message);
        Assert.Equal(written.Span, reported.Span);

        // The location is the SECOND declaration's: a tree that locates only the first reports none.
        Assert.Null(Assert.IsType<EvalError.DuplicateProperty>(Evaluator.Run(Twin(firstLocated: true, secondLocated: false)).Error).Span);
        Assert.Equal(location, Assert.IsType<EvalError.DuplicateProperty>(Evaluator.Run(Twin(firstLocated: false, secondLocated: true)).Error).Span);
    }

    public static TheoryData<string, int, int> RefusedSources => new()
    {
        { Source, 3, 3 },
        { "Mid = {\n  D = 1\n  D = 2\n  0\n}\nMid.D", 3, 3 },
        { "D = 1\nD = 2\n5", 2, 1 },
        { "F(x) = {\n  D = 1\n  D = 2\n  x\n}\n5", 3, 3 },
        { "Mid = {\n  public D = 1\n  D = 2\n  0\n}\n5", 3, 3 },
        { "Mid = {\n  D = 1\n  public D = 2\n  0\n}\n5", 3, 10 },
    };

    /// <summary>A written program keeps the parser's refusal, on every source entry: nothing reaches the evaluator.</summary>
    [Theory]
    [MemberData(nameof(RefusedSources))]
    public async Task ASourceProgram_KeepsTheParsersRefusal_OnEverySourceEntry(string source, int line, int column)
    {
        void AssertRefused(IReadOnlyList<KatLangError> errors)
        {
            var error = Assert.Single(errors);
            Assert.Equal(KatLangErrorCode.DuplicateProperty, error.Code);
            Assert.Equal("Property 'D' is already defined.", error.Message);
            Assert.Equal(new SourcePosition(line, column), Assert.NotNull(error.Span).Start);
        }

        AssertRefused(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source)).Errors);
        AssertRefused(Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source)).Errors);
        AssertRefused(Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(source)).Errors);
        AssertRefused((await Assert.ThrowsAsync<KatLangException>(() => KatLangEngine.EvaluateToAtomsAsync(source))).Errors);
    }

    [Fact]
    public async Task ASourceClauseGroup_IsOneDeclaration_OnEverySourceEntry()
    {
        const string source = "F(0) = 1\nF(n) = n\nF(0)";
        Assert.Equal(new Result.Atom(1), Assert.IsType<RunResult.Success>(KatLangEngine.Run(source)).Value);
        Assert.Equal(new Result.Atom(1), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source)).Value);
        Assert.Equal([(Decimal128)1], KatLangEngine.EvaluateToAtoms(source));
        Assert.Equal([(Decimal128)1], await KatLangEngine.EvaluateToAtomsAsync(source));
    }

    // ── A body that does not exist at admission ─────────────────────────────────────────────────

    private const string ModuleUrl = "https://katlang.org/duplicate/module.kat";

    private static RunOptions Modules(string module, List<string> fetches) => new()
    {
        AllowedHosts = ["katlang.org"],
        DownloadCode = (url, _) =>
        {
            fetches.Add(url);
            return ValueTask.FromResult(module);
        },
    };

    /// <summary>
    /// A deferred module body is produced when its branch is selected, from module TEXT: the parser refuses a module
    /// that declares a name twice, so no body holding a duplicate is produced, and the loader reports the module at
    /// the selection boundary as it reports any module that does not parse. A run that never selects the branch never
    /// fetches the module and keeps its value. Unchanged by the rule.
    /// </summary>
    [Fact]
    public async Task ADeferredModuleThatDeclaresANameTwice_IsRefusedByItsParser_WhenItsBranchIsSelected()
    {
        static string Family(string output) => $"F(0) = 42\nF(n) = {{ open '{ModuleUrl}'\nX }}\n{output}";
        const string duplicated = "public X = 1\npublic X = 2\n";

        var fetches = new List<string>();
        Assert.Equal(new Result.Atom(42), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Family("F(0)"), Modules(duplicated, fetches))).Value);
        Assert.Empty(fetches);

        var refused = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(Family("F(1)"), Modules(duplicated, fetches)));
        var error = Assert.Single(refused.Errors);
        Assert.Equal(KatLangErrorCode.InvalidLoadedSource, error.Code);
        Assert.Contains($"load: cannot load '{ModuleUrl}': the downloaded content is not valid KatLang source.", error.Message, StringComparison.Ordinal);
        Assert.Single(fetches);

        var control = new List<string>();
        Assert.Equal(new Result.Atom(1), Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(Family("F(1)"), Modules("public X = 1\n", control))).Value);
        Assert.Single(control);
    }

    /// <summary>
    /// The evaluator's own boundary for a materialized body (<see cref="DeferredBodyAdmission"/>) does not rely on the
    /// parser: a body that reaches it with a level declaring a name twice is refused before the evaluator enters it, the
    /// refusal is terminal for the run, and it is located at the second declaration, otherwise at the region's import site.
    /// </summary>
    [Fact]
    public void AMaterializedBodyThatDeclaresANameTwice_IsRefusedAtTheRunsBoundary_BeforeItIsUsed()
    {
        var raw = Body(N(1));
        var loader = new ModuleLoader(new DiagnosticBag(), (_, _) => ValueTask.FromResult("public X = 1"));
        DeferredModuleRegion Region() => new(loader, raw, ModuleLoader.LoadContext.PropertyDef, 0, 0, null, []);
        var (first, second, third) = (Region(), Region(), Region());
        var root = Block(raw with
        {
            Properties = [Prop("F0", raw with { DeferredRegion = first }), Prop("F1", raw with { DeferredRegion = second }),
                Prop("F2", raw with { DeferredRegion = third })],
        });

        // The placeholders hold no duplicate: the program is admitted.
        Assert.Null(AlgorithmValidation.FindFirstPreEvaluationViolation(root));

        var budget = EvaluationBudget.Create(null);
        budget.RecordDeferredBodyAdmission(root, EvaluationLimits.MaxSupportedAstDepth);
        // A body that holds the rule is admitted, a wide list included.
        Assert.Null(budget.AdmitDeferredBody(first, With([Prop("Module", With(Wide(40), N(0)))], N(1))));
        Assert.Null(budget.CheckContinuation());

        // A nested level of the body declares D twice.
        var located = new SourceSpan(new(4, 2), new(4, 3));
        var body = With([Prop("Module", With([Const("D", 1), Const("D", 2) with { DeclarationSpans = [located] }], N(0)))], N(1));
        var refusal = Assert.IsType<EvalError.DuplicateProperty>(budget.AdmitDeferredBody(second, body));
        Assert.Equal("D", refusal.Name);
        Assert.Equal(located, refusal.Span);
        // Terminal, like the run's own admission.
        Assert.Same(refusal, budget.CheckContinuation());

        // A fresh run: the same shape without a recorded location is reported at the region's import site (none here),
        // and a level that an earlier body of the run shares is still refused in a later body.
        var next = EvaluationBudget.Create(null);
        next.RecordDeferredBodyAdmission(root, EvaluationLimits.MaxSupportedAstDepth);
        var shared = With(Wide(40, (39, Const("P0", 99))), N(0));
        var unlocated = Assert.IsType<EvalError.DuplicateProperty>(next.AdmitDeferredBody(third, With([Prop("Module", shared)], N(1))));
        Assert.Equal("P0", unlocated.Name);
        Assert.Equal(third.ImportSite, unlocated.Span);
    }

    // ── The run's per-list verdict ──────────────────────────────────────────────────────────────

    /// <summary>
    /// A wide list is decided once per run, however many levels share it; a <c>with</c> copy that replaces the list has
    /// its own verdict, and a list of at most 16 names stores none.
    /// </summary>
    [Fact]
    public void AWideListSharedByManyLevels_IsDecidedOncePerRun()
    {
        var shared = Wide(40);
        var levels = Enumerable.Range(0, 50).Select(i => Prop($"L{i}", With(shared, N(i)))).ToArray();
        var (result, budget) = Evaluator.RunCountedObserved(Program(levels, Dot(R("L7"), "P3")));
        Assert.Equal(new Result.Atom(3), result.Value.Value);
        // The shared wide list, and the root's own 50 declarations.
        Assert.Equal(2, budget.PropertyBindings.DuplicateVerdictCount);

        var copy = With(shared, N(0)) with { Properties = Wide(40) };
        var (_, copied) = Evaluator.RunCountedObserved(Program([Prop("A", With(shared, N(0))), Prop("B", copy)], N(5)));
        Assert.Equal(2, copied.PropertyBindings.DuplicateVerdictCount);

        var (_, narrow) = Evaluator.RunCountedObserved(Program([Prop("A", With(Wide(16), N(0)))], N(5)));
        Assert.Equal(0, narrow.PropertyBindings.DuplicateVerdictCount);
    }

    /// <summary>A run judges the lists as they are when it is admitted: a host's edit between runs is observed.</summary>
    [Fact]
    public async Task AHostEditOfAListBetweenRuns_IsJudgedByTheNextRun()
    {
        var members = new List<Property>(Wide(40));
        var program = Program([Prop("Wide", With(members, N(0)))], Dot(R("Wide"), "P7"));
        foreach (var entry in Entries)
        {
            Assert.Equal("7", (await entry.Run(program, new Probe().Operations)).Value);
            members.Add(Const("P7", 99));
            Assert.Equal("P7", Assert.IsType<EvalError.DuplicateProperty>((await entry.Run(program, new Probe().Operations)).Error).Name);
            members.RemoveAt(members.Count - 1);
            Assert.Equal("7", (await entry.Run(program, new Probe().Operations)).Value);
        }
    }

    // The reference verdict: a set over the names in declaration order, answering the PROPERTY that repeats a name
    // rather than the name, which is null for a host-built nameless property.
    private static Property? ReferenceFirstDuplicate(IReadOnlyList<Property> properties)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal);
        foreach (var property in properties)
        {
            if (!seen.Add(property.Name))
                return property;
        }
        return null;
    }

    private static List<Property> Constants(int count, string prefix = "P")
        => Enumerable.Range(0, count).Select(i => Const(prefix + i, i)).ToList();

    public static TheoryData<int> VerdictLengths =>
    [
        0, 1, 2, 3, DuplicateNameScan.PairwiseNames, DuplicateNameScan.PairwiseNames + 1,
        AlgorithmAccessors.LinearDuplicatePropertyScanLimit, AlgorithmAccessors.LinearDuplicatePropertyScanLimit + 1, 31, 32, 40,
        DuplicateNameScan.StackTableNames, DuplicateNameScan.StackTableNames + 1, 1000,
    ];

    /// <summary>
    /// The verdict admission asks of every list
    /// (<see cref="PropertyBindingIndexCache.FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/>) is the
    /// ordered set scan's at every length: on both sides of the pairwise limit, of the limit above which a run stores a
    /// verdict, and of the limit above which the key table is borrowed instead of taken from the stack. ONE run-local
    /// table answers many lists — unique ones, a repeated pair at many positions, two pairs, names differing only in
    /// case, the null name and the empty one — asked twice each and interleaved, so neither the last-verdict shortcut
    /// nor the table hands one list another's verdict. Each list is asked as the list type it is and as an array and a
    /// read-only view of it, which the scan reads by different routes.
    /// </summary>
    [Theory]
    [MemberData(nameof(VerdictLengths))]
    public void TheVerdictOfAList_IsTheOrderedSetScans_AndOneRunAnswersEveryListByItsOwn(int length)
    {
        var cache = new PropertyBindingIndexCache();
        var lists = new List<List<Property>> { Constants(length) };
        lists.Add(Enumerable.Range(0, length).Select(i => Const(i % 2 == 0 ? "n" + i : "N" + i, i)).ToList());
        if (length >= 2)
        {
            foreach (var (earlier, later) in new[] { (0, 1), (0, length - 1), (length / 2, length - 1), (length - 2, length - 1) })
            {
                if (earlier >= later) continue;
                var duplicated = Constants(length);
                duplicated[later] = Const(duplicated[earlier].Name, -1);
                lists.Add(duplicated);
            }
            var cased = Constants(length);
            cased[^1] = Const(cased[0].Name.ToLowerInvariant(), -1);
            lists.Add(cased);
            // A host-built list can carry a null name; two of them are a duplicate like any other.
            var withNull = Constants(length);
            withNull[0] = Const(null!, 0);
            lists.Add(withNull);
            var twoNulls = Constants(length);
            twoNulls[0] = Const(null!, 0);
            twoNulls[^1] = Const(null!, 1);
            lists.Add(twoNulls);
            // The empty name is an ordinary name, distinct from null: one of each is no duplicate, two empty names are.
            var nullAndEmpty = Constants(length);
            nullAndEmpty[0] = Const(null!, 0);
            nullAndEmpty[^1] = Const("", 1);
            lists.Add(nullAndEmpty);
            var twoEmpty = Constants(length);
            twoEmpty[0] = Const("", 0);
            twoEmpty[^1] = Const("", 1);
            lists.Add(twoEmpty);
        }
        if (length >= 4)
        {
            // Two repeated pairs: the first met in declaration order wins.
            var twoPairs = Constants(length);
            twoPairs[^1] = Const(twoPairs[0].Name, -1);
            twoPairs[2] = Const(twoPairs[1].Name, -1);
            lists.Add(twoPairs);
            // The same with a nameless pair first and a named one after it, and the other way round.
            var namelessPairFirst = Constants(length);
            namelessPairFirst[0] = Const(null!, 0);
            namelessPairFirst[1] = Const(null!, 1);
            namelessPairFirst[^1] = Const(namelessPairFirst[2].Name, -1);
            lists.Add(namelessPairFirst);
            var namedPairFirst = Constants(length);
            namedPairFirst[2] = Const(namedPairFirst[0].Name, -1);
            namedPairFirst[1] = Const(null!, 1);
            namedPairFirst[^1] = Const(null!, -1);
            lists.Add(namedPairFirst);
        }

        var work = default(DuplicateScanWork);
        foreach (var round in new[] { 0, 1 })
        {
            foreach (var list in round == 0 ? lists : Enumerable.Reverse(lists))
            {
                var expected = ReferenceFirstDuplicate(list);
                Assert.Same(expected, cache.FirstDuplicate(list));
                Assert.Same(expected, cache.FirstDuplicate(list));
                // What the run stored is what the ordered scan reads: the verdict of every list that repeats a name.
                Assert.Same(expected, cache.DecidedFirstDuplicate(list));
                Assert.Same(expected, AlgorithmAccessors.FirstDuplicateProperty(list));
                Assert.Same(expected, AlgorithmAccessors.FirstDuplicateProperty(list.ToArray()));
                Assert.Same(expected, AlgorithmAccessors.FirstDuplicateProperty(new FrameReadCountingList<Property>(list)));
                Assert.Equal(expected?.Name, AlgorithmAccessors.FirstDuplicatePropertyName(list));
                // The admission's question of a level, for an algorithm and for a host-supplied parent scope.
                Assert.Equal(expected is not null, DuplicatePropertyNames.LevelHoldsDuplicate(With(list, N(0)), cache, ref work));
                Assert.Equal(expected is not null, DuplicatePropertyNames.LevelHoldsDuplicate(new ScopeCtx(null, [], list), cache, ref work));
                Assert.Equal(expected is not null, DuplicatePropertyNames.ListHoldsDuplicate(list, cache, ref work));
            }
        }

        // The nameless verdicts are properties, never the "no duplicate" null their null names would read as.
        if (length >= 2)
        {
            Assert.Null(cache.FirstDuplicate(lists.Single(list => list[0].Name is null && list[^1].Name == "")));
            Assert.Same(lists.Single(list => list[0].Name is null && list[^1].Name is null)[^1],
                cache.FirstDuplicate(lists.Single(list => list[0].Name is null && list[^1].Name is null)));
            Assert.Equal("", cache.FirstDuplicate(lists.Single(list => list[0].Name == "" && list[^1].Name == ""))!.Name);
        }
        if (length >= 4)
        {
            Assert.Same(lists[^2][1], cache.FirstDuplicate(lists[^2]));
            Assert.Same(lists[^1][2], cache.FirstDuplicate(lists[^1]));
        }

        // One verdict per WIDE list of the run, decided once however often it was asked. A short list is scanned each
        // time it is asked, and stores its verdict only when it repeats a name.
        var wide = length > AlgorithmAccessors.LinearDuplicatePropertyScanLimit;
        Assert.Equal(wide ? lists.Count : lists.Count(list => ReferenceFirstDuplicate(list) is not null), cache.DuplicateVerdictCount);
    }

    /// <summary>
    /// A wide list is read for its FIRST verdict only. One that repeats no name is read once: each declaration by the
    /// key table. One that repeats a name is read twice up to the repeat: by the key table, which finds that some name
    /// met its own key, and by the ordered set scan, which gives the verdict.
    /// </summary>
    [Fact]
    public void AWideList_IsReadOnlyForItsFirstVerdict()
    {
        var first = new FrameReadCountingList<Property>(Constants(32));
        var properties = Constants(32);
        properties[17] = properties[3];
        var second = new FrameReadCountingList<Property>(properties);
        var cache = new PropertyBindingIndexCache();
        for (var round = 0; round < 10; round++)
        {
            Assert.Null(cache.FirstDuplicate(first));
            Assert.Same(properties[17], cache.FirstDuplicate(second));
            Assert.Same(properties[17], cache.FirstDuplicate(second));
        }
        Assert.Equal(32, first.Reads);
        Assert.Equal(2 * 18, second.Reads);
    }

    // ── The scan: its verdict never depends on the keys, and its work is linear whatever they are ────

    /// <summary>Every name has one key: the first two names already meet, so every list goes to the set scan.</summary>
    private readonly struct OneKey : DuplicateNameScan.INameKey
    {
        public static ulong Of(string name) => 0x0123_4567_89AB_CDEFUL;
    }

    /// <summary>Different names keep different keys with ONE home slot: the keys crowd the table.</summary>
    private readonly struct OneHome : DuplicateNameScan.INameKey
    {
        public static ulong Of(string name) => DuplicateNameScan.NameKey.Of(name) & 0xFFFF_FFFF_0000_0000UL;
    }

    /// <summary>The key is the name's length: different names of one length meet as one key.</summary>
    private readonly struct LengthKey : DuplicateNameScan.INameKey
    {
        public static ulong Of(string name) => ((ulong)name.Length << 32) | (uint)name.Length;
    }

    private static Property? Scan<TKey>(IReadOnlyList<Property> properties) where TKey : struct, DuplicateNameScan.INameKey
    {
        var work = default(DuplicateScanWork);
        return DuplicateNameScan.FirstDuplicate<TKey>(properties, ref work);
    }

    private static IEnumerable<List<Property>> ScanLists(int length)
    {
        yield return Constants(length);
        if (length < 2)
            yield break;
        foreach (var (earlier, later) in new[] { (0, 1), (0, length - 1), (length / 2, length - 1), (length - 2, length - 1) })
        {
            if (earlier >= later) continue;
            var duplicated = Constants(length);
            duplicated[later] = Const(duplicated[earlier].Name, -1);
            yield return duplicated;
        }
        var twoNulls = Constants(length);
        twoNulls[0] = Const(null!, 0);
        twoNulls[^1] = Const(null!, 1);
        yield return twoNulls;
        var nullAndEmpty = Constants(length);
        nullAndEmpty[0] = Const(null!, 0);
        nullAndEmpty[^1] = Const("", 1);
        yield return nullAndEmpty;
    }

    /// <summary>
    /// The verdict is a property of the list alone. Under a key function that gives every name one key, one that gives
    /// every name one home slot, and one under which different names share a key, the scan answers what the ordered set
    /// scan answers: a key table can only say "no name is repeated" when that is proved, and everything else is decided
    /// by the set.
    /// </summary>
    [Theory]
    [MemberData(nameof(VerdictLengths))]
    public void TheVerdict_IsTheSame_UnderEveryKeyFunction(int length)
    {
        foreach (var list in ScanLists(length))
        {
            var expected = ReferenceFirstDuplicate(list);
            Assert.Same(expected, Scan<DuplicateNameScan.NameKey>(list));
            Assert.Same(expected, Scan<OneKey>(list));
            Assert.Same(expected, Scan<OneHome>(list));
            Assert.Same(expected, Scan<LengthKey>(list));
            Assert.Same(expected, Scan<OneHome>(list.ToArray()));
            Assert.Same(expected, Scan<LengthKey>(new FrameReadCountingList<Property>(list)));
        }
    }

    /// <summary>
    /// The scan's work is linear in the names for every input and every key function, measured in reads and in table
    /// steps, never in time: a list is read at most twice (the key table, then the set), and keys that crowd the table
    /// end the table pass after <see cref="DuplicateNameScan.ProbeAllowance"/> steps instead of walking a chain per
    /// name.
    /// </summary>
    [Theory]
    [InlineData(100)]
    [InlineData(1_000)]
    [InlineData(20_000)]
    public void TheScan_ReadsAListAtMostTwice_WhateverTheKeys(int length)
    {
        static int Reads<TKey>(List<Property> names) where TKey : struct, DuplicateNameScan.INameKey
        {
            var counted = new FrameReadCountingList<Property>(names);
            Assert.Null(Scan<TKey>(counted));
            return counted.Reads;
        }

        var unique = Constants(length);
        // The keys of ordinary names spread: one pass, no set.
        Assert.Equal(length, Reads<DuplicateNameScan.NameKey>(unique));
        // One key for all: the second name ends the table pass, and the set reads the list once.
        Assert.Equal(2 + length, Reads<OneKey>(unique));
        // One home for all: name k steps over k slots. The table pass places the names whose chains fit the
        // allowance of eight steps a name and stops at the one that exhausts it, far short of the list; the set
        // then reads the list once.
        var placed = (long)Reads<OneHome>(unique) - length - 1;
        var allowance = DuplicateNameScan.ProbeAllowance(length);
        Assert.True(placed * (placed - 1) / 2 <= allowance && allowance < placed * (placed + 1) / 2,
            $"the table pass placed {placed} of {length} names");
        Assert.InRange(placed, 1, length / 2);

        // A repeat at the very end: both passes read the whole list, and no more.
        var late = Constants(length);
        late[^1] = Const(late[0].Name, -1);
        var lateReads = new FrameReadCountingList<Property>(late);
        Assert.Same(late[^1], Scan<DuplicateNameScan.NameKey>(lateReads));
        Assert.Equal(2 * length, lateReads.Reads);
    }

    /// <summary>
    /// The key of a name depends on its characters alone. Names of at most three characters never share a key —
    /// their length and characters reach the key's last, one-to-one step apart, so <c>b</c> and a NUL followed by
    /// <c>a</c> differ — and the names a program is likely to hold keep apart.
    /// </summary>
    [Fact]
    public void TheKeyOfAName_IsAFunctionOfItsCharacters_AndSpreadsOrdinaryNames()
    {
        Assert.Equal(DuplicateNameScan.NameKey.Of("Total"), DuplicateNameScan.NameKey.Of(new string("Total".ToCharArray())));

        char[] alphabet = ['\0', '\u0001', '\u0002', '\u0003', 'a', 'b', 'c', 'A', 'ÿ', 'Ā', '￿'];
        string[] one = [.. alphabet.Select(c => c.ToString())];
        string[] two = [.. one.SelectMany(a => one.Select(b => a + b))];
        string[] shortNames = ["", .. one, .. two, .. two.SelectMany(ab => one.Select(c => ab + c))];
        Assert.Equal(1 + 11 + 121 + 1331, shortNames.Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(shortNames.Length, shortNames.Select(DuplicateNameScan.NameKey.Of).Distinct().Count());

        string[] names =
        [
            "abcd", "abcde", "abcdefgh", "abcdefghi", "\0\0\0\0", "\0\0\0\0\0", "a\0\0\0\0", "\0\0\0\0a",
            .. Enumerable.Range(0, 20_000).Select(i => "P" + i), .. Enumerable.Range(0, 20_000).Select(i => "Property" + i),
            .. Enumerable.Range(4, 2_000).Select(i => new string('x', i)),
        ];
        Assert.Equal(names.Length, names.Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(names.Length, names.Select(DuplicateNameScan.NameKey.Of).Distinct().Count());
    }

    // ── Cancellation: the names read are counted with the walk's edges ───────────────────────────────

    /// <summary>
    /// A stable list that cancels a run's token on its first indexed read once armed, and counts the indexed reads
    /// that still happen before the cancellation escapes.
    /// </summary>
    private sealed class CancellingList(IReadOnlyList<Property> items, CancellationTokenSource cancellation) : IReadOnlyList<Property>
    {
        public bool Armed { get; set; }
        public int ReadsAfterCancellation { get; private set; }
        public int Count => items.Count;

        public Property this[int index]
        {
            get
            {
                if (cancellation.IsCancellationRequested)
                    ReadsAfterCancellation++;
                else if (Armed)
                    cancellation.Cancel();
                return items[index];
            }
        }

        public IEnumerator<Property> GetEnumerator()
        {
            for (var index = 0; index < Count; index++)
                yield return this[index];
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    public static TheoryData<string, int, string> CancelledShapes
    {
        get
        {
            var data = new TheoryData<string, int, string>();
            foreach (var route in new[] { "sync", "async", "twin" })
            {
                foreach (var width in new[] { 600, 1_000, 5_000, 100_000 })
                {
                    data.Add("the root's own list", width, route);
                    data.Add("an unread level", width, route);
                    data.Add("an unread level, its last name repeats its first", width, route);
                    data.Add("a host level", width, route);
                }
                data.Add("many levels sharing a short list", 16, route);
                data.Add("many levels sharing a short list", 4, route);
            }
            return data;
        }
    }

    /// <summary>
    /// The duplicate name check keeps the admission walk's cancellation bound: after a cancellation, a run reads at
    /// most <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> more declarations — names and edges
    /// together — before it stops, however wide a list is and however many short lists follow one another, on the
    /// synchronous route, the asynchronous fast path and the asynchronous twin. The run's token is the one thrown.
    /// </summary>
    [Theory]
    [MemberData(nameof(CancelledShapes))]
    public async Task ACancelledAdmission_ReadsAtMostOneBlockOfDeclarationsMore(string shape, int width, string route)
    {
        using var cancellation = new CancellationTokenSource();
        var members = Constants(width);
        if (shape.Contains("repeats", StringComparison.Ordinal))
            members[^1] = Const(members[0].Name, -1);
        var counted = new CancellingList(members, cancellation);
        var program = shape switch
        {
            "the root's own list" => Program(counted, N(5)),
            "a host level" => OpenedThrough(new ScopeCtx(null, [], counted), [N(5)]),
            "many levels sharing a short list" => Program(
                [.. Enumerable.Range(0, 20_000).Select(i => Prop("L" + i, With(counted, N(i))))], N(5)),
            _ => Program([Prop("Mid", With(counted, N(0)))], N(5)),
        };
        // Armed at the walk's first checkpoint, so the cancellation falls inside the admission walk.
        var traversal = new FrontEndTraversalObservations
        {
            CheckpointReached = (kind, ordinal) =>
            {
                if (kind == FrontEndCancellationCheckpoint.EvaluatorPreflight && ordinal == 1)
                    counted.Armed = true;
            },
        };
        var observations = new EvaluationObservations { PreEvaluationTraversal = traversal };
        var error = route switch
        {
            "sync" => Assert.ThrowsAny<OperationCanceledException>(() => Evaluator.RunCountedObserved(program,
                observations: observations, cancellationToken: cancellation.Token)),
            "async" => await Assert.ThrowsAnyAsync<OperationCanceledException>(async () => await Evaluator.RunCountedObservedAsync(program,
                observations: observations, cancellationToken: cancellation.Token)),
            _ => await Assert.ThrowsAnyAsync<OperationCanceledException>(async () => await Evaluator.RunCountedObservedAsync(program,
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                observations: observations, cancellationToken: cancellation.Token)),
        };
        Assert.Equal(cancellation.Token, error.CancellationToken);
        Assert.InRange(counted.ReadsAfterCancellation, 0, AstStructuralPreflight.CancellationCheckpointEdges);
    }

    /// <summary>
    /// The names read never move the walk's OBSERVED checkpoints: one before the first edge and one after every
    /// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> edges, on a program of wide levels as on the
    /// same walk that asks no level, and a walk cancelled at a checkpoint has followed exactly the blocks before it.
    /// </summary>
    [Theory]
    [InlineData(40, 300)]
    [InlineData(3, 5_000)]
    [InlineData(700, 16)]
    [InlineData(2_000, 3)]
    public void TheNamesRead_LeaveTheWalksObservedCheckpointsWhereTheyWere(int levels, int width)
    {
        const int block = AstStructuralPreflight.CancellationCheckpointEdges;
        var program = Program([.. Enumerable.Range(0, levels).Select(i => Prop("L" + i, With(Constants(width), N(i))))], N(5));

        long Checkpoints(PropertyBindingIndexCache? bindings, out long edges)
        {
            using var live = new CancellationTokenSource();
            var traversal = new FrontEndTraversalObservations();
            Assert.Null(AstStructuralPreflight.CheckAdmittedProgram(program, EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.EvaluatorIterativeJoinSpines, out var facts, observations: traversal, propertyBindings: bindings,
                cancellationToken: live.Token));
            Assert.Equal(bindings is not null, facts.DeclaresEachNameOnce);
            edges = traversal.StructuralPreflightEdges;
            return traversal.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorPreflight);
        }

        var asking = Checkpoints(new PropertyBindingIndexCache(), out var edges);
        Assert.Equal(1 + edges / block, asking);
        Assert.Equal(asking, Checkpoints(bindings: null, out var plainEdges));
        Assert.Equal(edges, plainEdges);
        Assert.InRange(edges, 3L * block, long.MaxValue);

        foreach (var ordinal in new long[] { 2, 3 })
        {
            using var cancellation = new CancellationTokenSource();
            var traversal = new FrontEndTraversalObservations
            {
                CheckpointReached = (kind, count) =>
                {
                    if (kind == FrontEndCancellationCheckpoint.EvaluatorPreflight && count == ordinal)
                        cancellation.Cancel();
                },
            };
            var error = Assert.ThrowsAny<OperationCanceledException>(() => Evaluator.RunCountedObserved(program,
                observations: new EvaluationObservations { PreEvaluationTraversal = traversal }, cancellationToken: cancellation.Token));
            Assert.Equal(cancellation.Token, error.CancellationToken);
            Assert.Equal((ordinal - 1) * block, traversal.StructuralPreflightEdges);
            Assert.Equal(ordinal, traversal.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.EvaluatorPreflight));
        }
    }

    /// <summary>
    /// The countdown itself: names are announced in blocks, edges one at a time; the token is read before a block of
    /// names that would pass the bound and at the edge that reaches it, and the observed checkpoint is due after every
    /// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> EDGES whatever names came between.
    /// </summary>
    [Fact]
    public void TheCountdown_BoundsNamesAndEdgesTogether_AndKeepsTheEdgeCheckpointsExact()
    {
        const int block = AstStructuralPreflight.CancellationCheckpointEdges;
        var random = new Random(20261210);
        for (var trial = 0; trial < 500; trial++)
        {
            using var cancellation = new CancellationTokenSource();
            var work = new DuplicateScanWork(cancellation.Token);
            var cancelAt = random.Next(0, 6 * block);
            var namesOneInThree = trial % 2 == 0;
            long reads = 0, edges = 0, readsAtCancellation = -1, observed = 0;
            var stopped = false;
            while (!stopped && reads < 12 * block)
            {
                if (readsAtCancellation < 0 && reads >= cancelAt)
                {
                    cancellation.Cancel();
                    readsAtCancellation = reads;
                }

                try
                {
                    if (random.Next(namesOneInThree ? 3 : 40) == 0)
                    {
                        var names = random.Next(1, DuplicateScanWork.ReadBlock + 1);
                        work.BeforeReading(names);
                        reads += names;
                    }
                    else
                    {
                        // The walk reads the child, then counts the edge; at its observed checkpoint it reads the token.
                        reads++;
                        edges++;
                        if (work.AfterEdge())
                        {
                            observed++;
                            Assert.Equal(0, edges % block);
                            Assert.Equal(edges / block, observed);
                            cancellation.Token.ThrowIfCancellationRequested();
                        }
                    }
                }
                catch (OperationCanceledException error)
                {
                    Assert.Equal(cancellation.Token, error.CancellationToken);
                    stopped = true;
                }
            }

            Assert.True(stopped, $"trial {trial}: never stopped");
            Assert.InRange(reads - readsAtCancellation, 0, block);
        }
    }


    /// <summary>The level's verdict is Lean's total accessor <c>Algorithm.findDuplicatePropName</c> on every algorithm kind.</summary>
    [Fact]
    public void TheVerdictOfALevel_IsTheTotalLeanAccessor_OnEveryAlgorithmKind()
    {
        var narrowDuplicate = Constants(5);
        narrowDuplicate[4] = Const("P1", 9);
        var wideDuplicate = Constants(40);
        wideDuplicate[33] = Const("P7", 9);
        Algorithm[] algorithms =
        [
            With(Constants(40), N(1)),
            With(wideDuplicate, N(1)),
            With(narrowDuplicate, N(1)),
            Body(N(1)),
            new Algorithm.Alias(null, [], wideDuplicate, R("P0")),
            new Algorithm.Alias(null, [], Constants(40), R("P0")),
            new Algorithm.Alias(null, [], narrowDuplicate, R("P0")),
            new Algorithm.Builtin(BuiltinId.sum),
            new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), Body(N(1)))]),
        ];
        var cache = new PropertyBindingIndexCache();
        var work = default(DuplicateScanWork);
        foreach (var algorithm in algorithms)
        {
            Assert.Equal(algorithm.FindDuplicatePropName(), cache.FirstDuplicate(algorithm.Properties)?.Name);
            Assert.Same(AlgorithmAccessors.FirstDuplicateProperty(algorithm.Properties), cache.FirstDuplicate(algorithm.Properties));
            Assert.Equal(algorithm.FindDuplicatePropName() is not null, DuplicatePropertyNames.LevelHoldsDuplicate(algorithm, cache, ref work));
        }
        Assert.Same(wideDuplicate[33], cache.FirstDuplicate(algorithms[1].Properties));
        Assert.Same(narrowDuplicate[4], cache.FirstDuplicate(algorithms[2].Properties));
        Assert.Same(wideDuplicate[33], cache.FirstDuplicate(algorithms[4].Properties));
    }

    /// <summary>
    /// A wide body called many times, written by a host and parsed from source: the run decides its list once, at
    /// admission, however often the body is entered.
    /// </summary>
    [Fact]
    public async Task AWideBodyEnteredManyTimes_IsDecidedOncePerRun_OnEveryCountedEngine()
    {
        static async Task<int[]> Verdicts(Func<Expr> build, string expected)
        {
            var generic = Evaluator.RunCountedObserved(build(), enableOptimizations: false);
            var optimized = Evaluator.RunCountedObserved(build(), enableOptimizations: true);
            var twin = await AsyncEvaluationHarness.Complete(
                Evaluator.RunCountedObservedAsync(build(), zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache()));
            Assert.All(new[] { generic, optimized, twin }, run =>
                Assert.Equal(expected, string.Join(", ", run.Result.Value.Value.ToHostAtoms())));
            return [generic.Budget.PropertyBindings.DuplicateVerdictCount, optimized.Budget.PropertyBindings.DuplicateVerdictCount,
                twin.Budget.PropertyBindings.DuplicateVerdictCount];
        }

        // F(a) = a + P39 over 40 declarations, called 25 times: one wide list; the root's one declaration is a short list.
        var body = new Algorithm.User(null, [new CaptureParameterPattern("a")], [], Constants(40), Rows(Add(X("a"), R("P39"))));
        var called = await Verdicts(
            () => Program([Prop("F", body)], [.. Enumerable.Range(1, 25).Select(i => Call(R("F"), N(i)))]),
            string.Join(", ", Enumerable.Range(1, 25).Select(i => i + 39)));
        Assert.Equal(new[] { 1, 1, 1 }, called);

        // A source-parsed wide body reached through a callback.
        var source = "B(x) = {\n" + string.Concat(Enumerable.Range(1, 40).Select(i => $"  P{i} = x + {i}\n")) + "  P1 + P40\n}\nrange(1, 30).map(B).sum\n";
        var parsed = SourceProvenance.ParseValid(source).Root;
        var sourced = await Verdicts(() => Block(parsed), Enumerable.Range(1, 30).Sum(x => 2 * x + 41).ToString(System.Globalization.CultureInfo.InvariantCulture));
        Assert.Equal(new[] { 1, 1, 1 }, sourced);
    }

    private static long Bytes(Action action)
    {
        var before = GC.GetAllocatedBytesForCurrentThread();
        action();
        return GC.GetAllocatedBytesForCurrentThread() - before;
    }

    [Fact]
    public void AListThatRepeatsNoName_IsDecidedWithoutAllocating_GcIsolatedChild()
    {
        // The scan of a list that repeats no name allocates nothing at any length: pairwise for a few names, a key
        // table on the stack up to 256, a key table borrowed from the shared pool above. A short list allocates
        // nothing even when it repeats a name. A run's verdict of a wide list
        // is decided once — its first decision stores one table entry — and every later ask, the last verdict or
        // another list's, reads it.
        if (!GcIsolatedAllocation.EnterChild())
            return;

        var few = Constants(DuplicateNameScan.PairwiseNames);
        var narrow = Constants(AlgorithmAccessors.LinearDuplicatePropertyScanLimit);
        var first = Constants(64);
        var second = Constants(64, "Q");
        var onStack = Constants(DuplicateNameScan.StackTableNames);
        var pooled = Constants(5_000);
        Property[] array = [.. pooled];
        Property? found = first[0];
        void ScanAll()
        {
            found = AlgorithmAccessors.FirstDuplicateProperty(few);
            found ??= AlgorithmAccessors.FirstDuplicateProperty(narrow);
            found ??= AlgorithmAccessors.FirstDuplicateProperty(first);
            found ??= AlgorithmAccessors.FirstDuplicateProperty(onStack);
            found ??= AlgorithmAccessors.FirstDuplicateProperty(pooled);
            found ??= AlgorithmAccessors.FirstDuplicateProperty(array);
        }

        ScanAll(); // the pool's table is rented once and stays in the pool
        var scanned = Bytes(() =>
        {
            for (var i = 0; i < 100; i++)
                ScanAll();
        });
        Assert.Null(found);
        Assert.Equal(0, scanned);

        // A list of at most 16 names allocates nothing even when it repeats a name: where its key table proves
        // nothing, its names are compared in order from the stack.
        foreach (var length in new[] { 2, DuplicateNameScan.PairwiseNames, 5, DuplicateNameScan.PairwiseFallbackNames })
        {
            var repeating = Constants(length);
            repeating[^1] = Const(repeating[0].Name, -1);
            Assert.Same(repeating[^1], AlgorithmAccessors.FirstDuplicateProperty(repeating));
            Assert.Equal(0, Bytes(() => found = AlgorithmAccessors.FirstDuplicateProperty(repeating)));
            Assert.Same(repeating[^1], found);
        }

        found = null;
        var cache = new PropertyBindingIndexCache();
        _ = cache.FirstDuplicate(narrow);
        _ = cache.FirstDuplicate(first);
        _ = cache.FirstDuplicate(second);
        _ = cache.FirstDuplicate(first);
        var reused = Bytes(() =>
        {
            for (var i = 0; i < 100; i++)
            {
                found = cache.FirstDuplicate(first);   // the last verdict
                found ??= cache.FirstDuplicate(first);
                found ??= cache.FirstDuplicate(second); // the table
                found ??= cache.FirstDuplicate(narrow); // a short list: scanned again
                found ??= cache.FirstDuplicate(few);
            }
        });
        Assert.Null(found);
        Assert.Equal(0, reused);
        Assert.Equal(2, cache.DuplicateVerdictCount);
        GcIsolatedAllocation.Complete();
    }

    // ── Nothing the evaluator adds can repeat a name ─────────────────────────────────────────────

    /// <summary>
    /// The prelude is the evaluator's own level, not part of the submitted program: it declares each name once, a host
    /// operation cannot take a prelude name or another operation's, and so the prelude a run evaluates under declares
    /// each name once whatever the host configures.
    /// </summary>
    [Fact]
    public void ThePrelude_WithOrWithoutHostOperations_DeclaresEachNameOnce()
    {
        var prelude = BuiltinRegistry.CreateRuntimePreludeAlgorithm();
        Assert.Null(AlgorithmAccessors.FirstDuplicateProperty(prelude.Properties));
        Assert.Null(prelude.FindDuplicatePropName());
        foreach (var member in prelude.Properties)
            Assert.Null(member.Value.FindDuplicatePropName());

        static Result One(IReadOnlyList<Result> arguments, CancellationToken cancellationToken) => new Result.Atom(1);
        Assert.Throws<ArgumentException>(() => HostOperations.Create(HostOperation.Create("Twice", One), HostOperation.Create("Twice", One)));
        foreach (var member in prelude.Properties)
            Assert.Throws<ArgumentException>(() => HostOperation.Create(member.Name, One));

        var extended = HostOperations.Create(HostOperation.Create("First", One), HostOperation.Create("Second", One)).RuntimePreludeAlgorithm;
        Assert.Equal(prelude.Properties.Count + 2, extended.Properties.Count);
        Assert.Null(AlgorithmAccessors.FirstDuplicateProperty(extended.Properties));
    }
}
