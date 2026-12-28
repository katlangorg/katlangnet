// Additional host-built programs for the admission comparison. Named witnesses pin
// locations that the canonical host corpora leave out. The seeded programs are small,
// share nodes and scopes freely and can hold several violations at once, so the
// order of the checks is observable. A second family puts expressions of every shape
// where a message has to spell them. A third holds chains of aliases that are shared
// between owners. No verdict is chosen here.
using System.Globalization;
using System.Numerics;
using System.Runtime.CompilerServices;
using KatLang;

internal sealed class HostPrograms(int seed)
{
    static readonly string[] Names = ["A", "B", "C", "D", "string"];
    static readonly string[] Values = ["x", "y", "z"];
    static readonly string[] Numbers = ["0", "-0", "1", "1.0", "1000", "1E+3", "2"];

    readonly Random random = new(seed);
    readonly List<Algorithm> algorithms = [];
    readonly List<Expr> expressions = [];
    readonly List<ScopeCtx> scopes = [];
    int line = 1;
    bool copies, duplicates, malformed, families;

    bool Chance(int percent) => random.Next(100) < percent;
    T Pick<T>(IReadOnlyList<T> list) => list[random.Next(list.Count)];

    // Every written position is distinct. Some nodes have none, as a host may leave them out.
    SourceSpan? Position()
    {
        if (Chance(12)) return null;
        line++;
        var column = 1 + random.Next(9);
        return new SourceSpan(line, column, line, column + 1 + random.Next(4));
    }

    static Decimal128 Number(string text) => Decimal128.Parse(text, NumberStyles.Float, CultureInfo.InvariantCulture);

    static Expr Placed(Expr e, SourceSpan? at) => at is { } span ? e with { Span = span } : e;

    ParameterPattern Formal(int depth)
    {
        if (depth > 0 && Chance(22))
        {
            var items = Formals(depth - 1, random.Next(malformed ? 4 : 3), top: false);
            return random.Next(3) switch
            {
                0 => new SequenceValueParameterPattern(items),
                1 => new ListValueParameterPattern(items),
                _ => new UnpackingParameterPattern(items),
            };
        }
        var kind = malformed && Chance(16) ? ParameterKind.Meta
            : Chance(malformed ? 30 : 10) ? ParameterKind.Collecting : ParameterKind.Normal;
        return new CaptureParameterPattern(Pick(Values), Position(), kind);
    }

    IReadOnlyList<ParameterPattern> Formals(int depth, int count, bool top)
        => Enumerable.Range(0, count).Select(_ => Formal(top ? 2 : depth)).ToArray();

    Pattern Binder(int depth)
    {
        if (depth > 0 && Chance(25))
        {
            var items = Enumerable.Range(0, random.Next(malformed ? 4 : 3)).Select(_ => Binder(depth - 1)).ToArray();
            return Chance(50) ? new Pattern.SequenceValue(items) : new Pattern.ListValue(items);
        }
        return random.Next(6) switch
        {
            0 => new Pattern.LitInt(Number(Pick(Numbers))),
            1 => new Pattern.LitString(Pick(Names)),
            2 => new Pattern.LitBool(Chance(50)),
            _ => new Pattern.Bind(Pick(Values))
            {
                ParameterKind = malformed && Chance(14) ? ParameterKind.Meta
                    : Chance(malformed ? 25 : 8) ? ParameterKind.Collecting : ParameterKind.Normal,
                NameSpan = Position(),
            },
        };
    }

    Expr Path(int depth)
    {
        Expr path = Chance(18) && algorithms.Count > 0
            ? new Expr.DotCall(new Expr.AlgorithmExpr(Pick(algorithms)), Pick(Names))
            : new Expr.Resolve(Pick(Names));
        for (var i = random.Next(depth + 1); i > 0; i--)
            path = new Expr.DotCall(Placed(path, Position()), Pick(Names));
        return path;
    }

    Expr Target()
    {
        var target = !malformed || Chance(94)
            ? Chance(10) ? new Expr.Param(Pick(Values)) : Path(2)
            : random.Next(4) switch
            {
                0 => new Expr.Num(Number(Pick(Numbers))),
                1 => new Expr.Call(new Expr.Resolve(Pick(Names)), new List<Expr>()),
                2 => new Expr.DotCall(new Expr.Resolve(Pick(Names)), Pick(Names), new List<Expr>()),
                _ => algorithms.Count > 0 ? new Expr.AlgorithmExpr(Pick(algorithms)) : new Expr.EmptySequence(),
            };
        return Placed(target, Position());
    }

    Expr Row(int depth)
    {
        if (expressions.Count > 0 && Chance(25)) return Pick(expressions);
        List<Expr> Rows(int most) => Enumerable.Range(0, random.Next(most + 1)).Select(_ => Row(depth - 1)).ToList();
        Expr e = depth <= 0
            ? random.Next(6) switch
            {
                0 => new Expr.Num(Number(Pick(Numbers))),
                1 => new Expr.StringLiteral(Pick(Names)),
                2 => new Expr.BoolLiteral(Chance(50)),
                3 => new Expr.EmptySequence(),
                4 => new Expr.Param(Pick(Values)),
                _ => new Expr.Resolve(Pick(Names)),
            }
            : random.Next(12) switch
            {
                0 => new Expr.Unary(Chance(50) ? UnaryOp.Minus : UnaryOp.Not, Row(depth - 1)),
                1 => new Expr.Binary(Pick(Enum.GetValues<BinaryOp>()), Row(depth - 1), Row(depth - 1)),
                2 => new Expr.Comparison(Row(depth - 1), Enumerable.Range(0, 1 + random.Next(2))
                    .Select(_ => new ComparisonLink(Pick(Enum.GetValues<ComparisonOp>()), Row(depth - 1))).ToArray()),
                3 => new Expr.Index(Row(depth - 1), Rows(2)),
                4 => new Expr.SequenceSpread(Row(depth - 1)),
                5 => new Expr.ListLiteral(Rows(2)),
                6 => new Expr.Capture(Rows(3)),
                7 => new Expr.Call(Row(depth - 1), Rows(2)),
                8 => new Expr.DotCall(Row(depth - 1), Pick(Names), Chance(50) ? (OutputBundle)Rows(2) : null),
                _ => algorithms.Count > 0 ? new Expr.AlgorithmExpr(Pick(algorithms)) : new Expr.Resolve(Pick(Names)),
            };
        e = Placed(e, Position());
        expressions.Add(e);
        return e;
    }

    IReadOnlyList<Property> Members(int most)
    {
        var count = random.Next(most + 1);
        var names = Names.OrderBy(_ => random.Next()).ToArray();
        return Enumerable.Range(0, Math.Min(count, names.Length)).Select(i =>
        {
            var name = duplicates && i > 0 && Chance(12) ? names[random.Next(i)] : names[i];
            var at = Position();
            return new Property(name, Pick(algorithms), IsPublic: Chance(50))
            { DeclarationSpans = at is { } span ? [span] : [] };
        }).ToArray();
    }

    IReadOnlyList<Expr> Opens() => Enumerable.Range(0, Chance(18) ? 1 + random.Next(2) : 0).Select(_ => Placed(Path(1), Position())).ToArray();
    ScopeCtx? Parent() => scopes.Count > 0 && Chance(22) ? Pick(scopes) : null;
    OutputBundle Output(int least) => Enumerable.Range(0, least + random.Next(2)).Select(_ => Row(random.Next(3))).ToList();

    Algorithm Changed(Algorithm original) => original switch
    {
        // Each copy keeps the identity of the original. Unchanged copies are legal.
        Algorithm.Alias a => random.Next(6) switch
        {
            0 => a with { Target = Target() },
            1 => a with { Opens = Opens() },
            2 => a with { Properties = Members(2) },
            3 => a with { IsReference = !a.IsReference },
            4 => a with { Parent = Parent() },
            _ => a with { Target = a.Target with { } },
        },
        Algorithm.User u => random.Next(7) switch
        {
            0 => u with { Output = Output(0) },
            1 => u with { Opens = Opens() },
            2 => u with { Properties = Members(2) },
            3 => u with { ParameterPatterns = Formals(1, random.Next(3), top: true) },
            4 => u with { Parent = Parent(), HasExplicitParameterList = !u.HasExplicitParameterList },
            5 => u with { Output = u.Output.Select(e => e with { }).ToList() },
            _ => u with { Properties = u.Properties.ToArray() },
        },
        Algorithm.Conditional c => random.Next(4) switch
        {
            0 => c with { Opens = Opens() },
            1 => c with { Branches = c.Branches.Skip(1).ToArray() },
            2 => c with { Parent = Parent() },
            _ => c with { Branches = c.Branches.Select(b => new CondBranch(b.Pattern, b.Body)).ToArray() },
        },
        _ => original,
    };

    Algorithm.User Plain(int parameters) => new(Parent(), Formals(1, parameters, top: true), Opens(), Members(3), Output(malformed ? 0 : 1))
    { HasExplicitParameterList = Chance(50) };

    Algorithm Next()
    {
        if (copies && algorithms.Count > 0 && Chance(20)) return Changed(Pick(algorithms));
        var roll = random.Next(100);
        if (roll < 46) return new Algorithm.Alias(Parent(), Opens(), Members(3), Target()) { IsReference = Chance(60) };
        if (families && roll < 66)
        {
            var width = 1 + random.Next(2);
            var body = Plain(0);
            var branches = Enumerable.Range(0, 1 + random.Next(3)).Select(i =>
            {
                var head = Enumerable.Range(0, malformed && Chance(10) ? random.Next(3) : width).Select(_ => Binder(2)).ToArray();
                Pattern pattern = head.Length == 1 && Chance(50) ? head[0] : new Pattern.SequenceValue(head);
                Algorithm chosen = i > 0 && Chance(40) ? body
                    : Chance(15) && algorithms.Count > 0 ? Pick(algorithms)
                    : Plain(malformed && Chance(10) ? 1 : 0) with { Output = Chance(90) ? body.Output : Output(1) };
                return new CondBranch(pattern, chosen);
            }).ToArray();
            return new Algorithm.Conditional(Parent(), Opens(), branches);
        }
        if (roll < 69) return new Algorithm.Builtin(BuiltinId.@tick);
        return Plain(random.Next(3));
    }

    Expr Build()
    {
        copies = Chance(35);
        duplicates = Chance(25);
        malformed = Chance(45);
        families = Chance(60);
        algorithms.Add(new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.Num(Number("1")) }));
        for (var left = 3 + random.Next(9); left > 0; left--)
        {
            if (Chance(22))
            {
                scopes.Add(new ScopeCtx(scopes.Count > 0 && Chance(60) ? Pick(scopes) : null, Opens(), Members(4),
                    Chance(30) ? [Pick(Values)] : []));
            }
            algorithms.Add(Next());
        }
        var root = new Algorithm.User(null, [], [], Members(5), Output(1));
        return Chance(90) ? new Expr.AlgorithmExpr(root) : Row(3);
    }

    // Text a written literal or identifier could not hold is legal in a host-built tree.
    string Text()
    {
        string[] units = ["a", "B", "_", "'", "\"", "\\", " ", "\n", "\t", "\u001b", "\u0000", "é", "\u0301", "\u202e", "名", "😀", "…"];
        var length = Chance(4) ? 240 + random.Next(300) : random.Next(7);
        return string.Concat(Enumerable.Range(0, length).Select(_ => Pick(units)));
    }

    string Word() => Chance(70) ? Pick(Names) : Text();

    Decimal128 Stored()
    {
        // Any 128 bits are a stored value, including payloads and coefficients no operation returns.
        if (Chance(20)) return Unsafe.BitCast<UInt128, Decimal128>(new UInt128(
            (ulong)random.NextInt64(long.MinValue, long.MaxValue), (ulong)random.NextInt64(long.MinValue, long.MaxValue)));
        if (Chance(8)) return Pick(new[] { Decimal128.NaN, -Decimal128.NaN, Decimal128.PositiveInfinity, Decimal128.NegativeInfinity });
        var digits = string.Concat(Enumerable.Range(0, 1 + random.Next(34)).Select(_ => random.Next(10)));
        var exponent = Chance(50) ? 0 : Chance(80) ? random.Next(-40, 40) : random.Next(-6176, 6112);
        return Number($"{(Chance(40) ? "-" : "")}{digits}E{exponent.ToString(CultureInfo.InvariantCulture)}");
    }

    OutputBundle Slots(int depth)
    {
        var count = Chance(2) ? 300 + random.Next(300) : random.Next(4);
        return Enumerable.Range(0, count).Select(_ => Shape(count > 4 ? 0 : depth - 1)).ToList();
    }

    Expr Shape(int depth) => depth <= 0
        ? random.Next(7) switch
        {
            0 or 1 => new Expr.Num(Stored()),
            2 => new Expr.StringLiteral(Text()),
            3 => new Expr.BoolLiteral(Chance(50)),
            4 => new Expr.EmptySequence(),
            5 => new Expr.Param(Word()),
            _ => (Expr)new Expr.Resolve(Word()),
        }
        : random.Next(13) switch
        {
            0 or 1 => new Expr.Unary(Chance(50) ? UnaryOp.Minus : UnaryOp.Not, Shape(depth - 1)),
            2 or 3 => new Expr.Binary(Pick(Enum.GetValues<BinaryOp>()), Shape(depth - 1), Shape(depth - 1)),
            4 => new Expr.Comparison(Shape(depth - 1), Enumerable.Range(0, random.Next(3))
                .Select(_ => new ComparisonLink(Pick(Enum.GetValues<ComparisonOp>()), Shape(depth - 1))).ToArray()),
            5 => new Expr.Index(Shape(depth - 1), Slots(depth)),
            6 => new Expr.SequenceSpread(Shape(depth - 1)),
            7 => new Expr.ListLiteral(Slots(depth)),
            8 => new Expr.Capture(Slots(depth)),
            9 => new Expr.Call(Shape(depth - 1), Slots(depth)),
            10 or 11 => new Expr.DotCall(Shape(depth - 1), Word(), Chance(40) ? Slots(depth) : null),
            _ => (Expr)new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.EmptySequence() })),
        };

    // A path of names, where one edge may carry arguments.
    Expr Dotted()
    {
        Expr path = Chance(80) ? new Expr.Resolve(Word()) : new Expr.Param(Word());
        for (var i = random.Next(4); i > 0; i--)
            path = new Expr.DotCall(path, Word(), Chance(15) ? (OutputBundle)new List<Expr>() : null);
        return path;
    }

    Expr Spelled()
    {
        var first = new Algorithm.Alias(null, [], [], Chance(70) ? Dotted() : Shape(3));
        if (Chance(50)) return Program(new Property("A", new Algorithm.Alias(null, [], [], Placed(Shape(1 + random.Next(5)), Position()))));
        return Program(new Property("A", first), new Property("B", first with { Target = Placed(Chance(70) ? Dotted() : Shape(3), Position()) }));
    }

    // Few names and few owners, so one alias is often reached through several of them. Some owners
    // declare no name at which a target starts and some declare nothing. Each target has a position.
    Expr Chained()
    {
        string[] starts = ["A", "B", "C"], others = ["X", "Y"];
        string[] every = [.. starts, .. others];
        SourceSpan Line() => new(++line, 1, line, 2);
        Expr Chain()
        {
            Expr path = Chance(12)
                ? new Expr.DotCall(new Expr.AlgorithmExpr(Pick(algorithms)), Pick(every))
                : new Expr.Resolve(Pick(starts));
            for (var i = random.Next(3); i > 0; i--) path = new Expr.DotCall(path, Pick(every));
            return path with { Span = Line() };
        }
        IReadOnlyList<Property> Held(string[] names, int least)
            => names.OrderBy(_ => random.Next()).Take(least + random.Next(names.Length - least + 1))
                .Select(n => new Property(n, Pick(algorithms))).ToArray();
        IReadOnlyList<Property> Some() => random.Next(3) switch { 0 => [], 1 => Held(others, 1), _ => Held(every, 1) };
        OutputBundle Blocks() => Enumerable.Range(0, random.Next(3)).Select(_ => (Expr)new Expr.AlgorithmExpr(Pick(algorithms))).ToList();

        algorithms.Add(new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.Num(Number("1")) }));
        for (var left = 4 + random.Next(8); left > 0; left--)
        {
            if (Chance(12)) scopes.Add(new ScopeCtx(scopes.Count > 0 && Chance(60) ? Pick(scopes) : null, [], Some()));
            var parent = scopes.Count > 0 && Chance(12) ? Pick(scopes) : null;
            algorithms.Add(random.Next(10) switch
            {
                < 5 => new Algorithm.Alias(parent, [], Chance(15) ? Held(others, 1) : [], Chain()) { IsReference = Chance(60) },
                < 9 => new Algorithm.User(parent, [], [], Some(), Blocks()),
                _ => new Algorithm.Conditional(parent, [], [new CondBranch(new Pattern.Bind("x"), Pick(algorithms) is Algorithm.User { Output.Count: 0 } u
                    ? u : new Algorithm.User(null, [], [], [], []))]),
            });
        }
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], Held(every, 3), Blocks()));
    }

    // Long acyclic chains around the structural limit. Each step uses one edge kind.
    static Expr Tall(int kind, int steps)
    {
        Expr e = new Expr.Num(Number("1"));
        for (var i = 0; i < steps; i++)
        {
            var at = new SourceSpan(i + 1, 1, i + 1, 2);
            e = kind switch
            {
                0 => (Expr)new Expr.Unary(UnaryOp.Minus, e),
                1 => new Expr.Binary(BinaryOp.Add, new Expr.Num(Number("2")), e),
                2 => new Expr.ListLiteral(new List<Expr> { e }),
                3 => new Expr.Capture(new List<Expr> { e, e }),
                4 => new Expr.Call(new Expr.Resolve("A"), new List<Expr> { e }),
                5 => new Expr.DotCall(e, "A", new List<Expr>()),
                6 => new Expr.Index(e, new List<Expr> { new Expr.Num(Number("0")) }),
                7 => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [], new List<Expr> { e })),
                8 => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("A", new Algorithm.User(null, [], [], [], new List<Expr> { e }))], [])),
                9 => new Expr.AlgorithmExpr(new Algorithm.User(new ScopeCtx(null, [e], []), [], [], [], [])),
                10 => new Expr.SequenceSpread(new Expr.Unary(UnaryOp.Not, e)),
                11 => new Expr.Comparison(e, [new ComparisonLink(ComparisonOp.Lt, new Expr.Num(Number("3")))]),
                12 => new Expr.AlgorithmExpr(new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), new Algorithm.User(null, [], [], [], new List<Expr> { e }))])),
                _ => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [e], [], [])),
            } with { Span = at };
        }
        return e;
    }

    static Algorithm.Alias Link(string target, int line) => new(null, [], [], new Expr.Resolve(target) { Span = new SourceSpan(line, 1, line, 2) });
    static Expr Program(params Property[] members) => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], members, new List<Expr> { new Expr.Num(Number("1")) }));

    static IEnumerable<(string Id, Expr Program)> Witnesses()
    {
        yield return ("cycle/self", Program(new Property("A", Link("A", 1))));
        yield return ("cycle/two", Program(new("A", Link("B", 1)), new("B", Link("A", 2))));
        yield return ("cycle/three", Program(new("A", Link("B", 1)), new("B", Link("C", 2)), new("C", Link("A", 3))));
        yield return ("cycle/tail", Program(new("T", Link("A", 9)), new("A", Link("B", 1)), new("B", Link("A", 2))));
        yield return ("cycle/tail-self", Program(new("T", Link("A", 9)), new("A", Link("A", 1))));
        yield return ("cycle/settled-neighbor", Program(new("P", Link("Q", 5)), new("Q", new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.Num(Number("1")) })),
            new("B", Link("A", 2)), new("A", Link("B", 1))));
        var scope = new ScopeCtx(null, [], [new("X", Link("Y", 1)), new("Y", Link("X", 2))]);
        yield return ("cycle/parent", Program(new Property("Held", new Algorithm.User(scope, [], [], [], new List<Expr> { new Expr.Num(Number("5")) }))));
        foreach (var second in new[] { false, true })
        {
            // One alias declaration under two owners. Only the second owner closes a cycle.
            var shared = Link("B", 3);
            Algorithm Owner(Algorithm next) => new Algorithm.User(null, [], [], [new("A", shared), new("B", next)], []);
            var good = new Property("P", Owner(new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.BoolLiteral(false) })));
            var bad = new Property("Q", Owner(Link("A", 4)));
            yield return ("cycle/second-context-" + (second ? "first" : "last"), second ? Program(bad, good) : Program(good, bad));
        }
        // The chase passes one alias in two owners. Neither owner declares a name at which a target
        // starts, so the alias is one place in both.
        static Algorithm.Alias Step(string owner, string member, int line)
            => new(null, [], [], new Expr.DotCall(new Expr.Resolve(owner), member) { Span = new SourceSpan(line, 1, line, 4) });
        var returning = Link("B", 3);
        Algorithm Silent() => new Algorithm.User(null, [], [], [new("X", returning)], []);
        yield return ("cycle/inactive-owners", Program(new("A", Step("P", "X", 1)), new("P", Silent()), new("B", Step("Q", "X", 2)), new("Q", Silent())));
        // The first path to the alias passes a family and a body. Neither declares anything.
        var inner = new Algorithm.User(null, [], [], [new("I", Link("J", 5))], []);
        var arm = new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.AlgorithmExpr(inner) });
        yield return ("cycle/empty-owners", Program(new("F", new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.Bind("x"), arm)])),
            new("K", inner), new("J", Step("K", "I", 6))));
        var held = new Algorithm.User(null, [], [], [new("A1", new Algorithm.Alias(null, [], [], new Expr.Resolve("N") { Span = new SourceSpan(3, 1, 3, 2) }))], new List<Expr> { new Expr.Num(Number("0")) });
        var closing = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("S"), "A1") { Span = new SourceSpan(7, 1, 7, 5) });
        yield return ("cycle/member-path", Program(
            new("P1", new Algorithm.User(null, [], [], [new("N", new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.Num(Number("1")) })), new("S", held)], [])),
            new("P2", new Algorithm.User(null, [], [], [new("S", held), new("N", closing)], []))));
        // Which parameter a missing output is reported at, if any.
        foreach (var explicitList in new[] { true, false })
            foreach (var placed in new[] { "both", "first", "second", "none" })
            {
                ParameterPattern Formal(string name, int line, bool located)
                    => new CaptureParameterPattern(name, located ? new SourceSpan(line, 1, line, 2) : null);
                var head = new[] { Formal("x", 1, placed is "both" or "first"), Formal("y", 2, placed is "both" or "second") };
                var silent = new Algorithm.User(null, [new ListValueParameterPattern([]), new SequenceValueParameterPattern(head)], [], [], [])
                { HasExplicitParameterList = explicitList };
                yield return ($"silent/{(explicitList ? "written" : "inferred")}-{placed}",
                    Program(new Property("F", silent) { DeclarationSpans = [new SourceSpan(9, 1, 9, 2)] }));
            }
        // Spread chains around the most steps a rendered name may take.
        for (var length = 4090; length <= 4100; length++)
        {
            Expr spread = new Expr.Resolve("x");
            for (var i = 0; i < length; i++) spread = new Expr.SequenceSpread(spread);
            yield return ($"spelled/spread-{length}", Program(new Property("A", new Algorithm.Alias(null, [], [], spread))));
        }
        // The deepest legal height, one above it and a node shared at two depths.
        for (var kind = 0; kind < 14; kind++)
            foreach (var steps in new[] { 40, 73, 74, 75, 97, 98, 99, 100, 147, 148, 149, 150, 297, 298, 299, 300, 301 })
                yield return ($"height/{kind}-{steps}", Tall(kind, steps));
    }

    internal static IEnumerable<(string Id, Expr Program)> All()
    {
        foreach (var (id, program) in Witnesses()) yield return ("host/" + id, program);
        for (var seed = 1; seed <= 12000; seed++) yield return ($"host/seed-{seed}", new HostPrograms(seed).Build());
        for (var seed = 1; seed <= 4000; seed++) yield return ($"host/spelled-{seed}", new HostPrograms(seed).Spelled());
        for (var seed = 1; seed <= 8000; seed++) yield return ($"host/chained-{seed}", new HostPrograms(seed).Chained());
    }
}
