using System.Reflection;
using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.TestInfrastructure;

namespace KatLang.Tests;

/// <summary>
/// A HOST-BUILT BODY HELD IN SEVERAL PLACES OF A LOADING CLAUSE (M4, MOD-10). A host may build one branch body and hold it
/// in several clause families, level after level: a diamond of few bodies with 2^depth paths through them. Materializing
/// the clause visits each body once per semantic region (the level that declares the clauses, and the names their heads
/// bind), and judges a shared body exactly as it judges its written-out copies.
/// <para>THE PUBLIC ROUTE. The body enters through the open list of a block the clause writes, a list the tree
/// <see cref="Parser.ParseAsync(string, RunOptions?)"/> returned shares with the clause's raw body, before the clause is
/// selected (<c>NeverPassingReadTests.HostContentOfADeferredBody_IsReportedAtTheNearestEnclosingPosition</c>). Every count
/// is the run's alone, without the parse's.</para>
/// </summary>
public class LoadingClauseSharedBodyTests
{
    /// <summary>Depths whose path counts differ by 2^20, as in <see cref="FrontEndDagComplexityTests"/>.</summary>
    private const int ShallowDepth = 20;

    private const int DeepDepth = 40;

    private const string ModuleUrl = "https://mods.test/a.kat";

    /// <summary>The declaration the clause writes the block in: where a read of host content, which has no position, is reported.</summary>
    private static readonly SourceSpan Declaration = new(4, 5, 4, 6);

    private static Algorithm.User Body(IReadOnlyList<Property> properties, params Expr[] rows)
        => new(null, [], [], properties, new OutputBundle(rows));

    private static Algorithm.User Owner(string parameter, IReadOnlyList<Property> properties, Expr row)
        => new(null, [new CaptureParameterPattern(parameter)], [], properties, new OutputBundle([row])) { HasExplicitParameterList = true };

    private static Property Public(string name, Algorithm value) => new(name, value, IsPublic: true);

    private static Expr Name(string name) => new Expr.Resolve(name);

    private static Expr Number(int value) => new Expr.Num(value);

    private static Expr Add(Expr left, Expr right) => new Expr.Binary(BinaryOp.Add, left, right);

    private static Expr Call(string name, int argument) => new Expr.Call(Name(name), new OutputBundle([Number(argument)]));

    private static Expr Member(Expr receiver, string name) => new Expr.DotCall(receiver, name, null);

    private static Expr Load() => new Expr.Call(Name("load"), new OutputBundle([new Expr.StringLiteral(ModuleUrl)]));

    private static Algorithm.Conditional Family(params (Pattern Head, Algorithm Body)[] clauses)
        => new(null, [], clauses.Select(static clause => new CondBranch(clause.Head, clause.Body)).ToList());

    /// <summary>
    /// <paramref name="depth"/> levels, each body the sum of <c>Left(0)</c> and <paramref name="row"/>, beside
    /// <paramref name="members"/>. Both <c>Left</c> and <c>Right</c> hold the one body of the level below, under the head
    /// <c>0</c> or one that binds <paramref name="binder"/>.
    /// </summary>
    private static Algorithm.User Diamond(int depth, Algorithm.User innermost, Func<Expr>? row = null,
        Func<IReadOnlyList<Property>>? members = null, bool oneFamily = false, string? binder = null)
    {
        var body = innermost;
        for (var level = 0; level < depth; level++)
        {
            var below = body;
            Algorithm.Conditional OverBelow() => Family((binder is null ? new Pattern.LitInt(0) : new Pattern.Bind(binder), below));
            var left = OverBelow();
            body = Body([new Property("Left", left), new Property("Right", oneFamily ? left : OverBelow()), .. members?.Invoke() ?? []],
                row is null ? Call("Left", 0) : Add(Call("Left", 0), row()));
        }

        return body;
    }

    /// <summary><c>G(a) = { public F = a ⏎ public P = 3 ⏎ a }</c>: outside a call of <c>G</c>, its <c>P</c> can be read and its <c>F</c> never can.</summary>
    private static Property MemberOwner() => new("G", Owner("a", [Public("F", Body([], Name("a"))), Public("P", Body([], Number(3)))], Name("a")));

    private static Expr.AlgorithmExpr BlockWith(string member, int value) => new(Body([Public(member, Body([], Number(value)))], Number(1)));

    /// <summary>A shared shape at one depth, and the bodies a materialization of it enters, as (per level, fixed) counts.</summary>
    private sealed record Shape(string Name, Func<int, Algorithm.User> Build, Func<int, int> Value,
        (int PerLevel, int Fixed) NeverPassing, (int PerLevel, int Fixed) OpenProviders, (int PerLevel, int Fixed) Summaries);

    private static readonly Shape[] Shapes =
    [
        new("two families over one body", static depth => Diamond(depth, Body([], Number(1))), static _ => 1,
            NeverPassing: (3, 7), OpenProviders: (0, 3), Summaries: (1, 1)),
        new("one family in two places", static depth => Diamond(depth, Body([], Number(1)), oneFamily: true), static _ => 1,
            NeverPassing: (2, 7), OpenProviders: (0, 3), Summaries: (1, 1)),
        // An `open` anywhere in the body makes the open-provider walk enter all of it.
        new("an open in the innermost body", static depth => Diamond(depth, Body([], Name("Z")) with { Opens = [BlockWith("Z", 1)] }), static _ => 1,
            NeverPassing: (3, 9), OpenProviders: (3, 5), Summaries: (1, 1)),
        new("a member of a sibling", static depth => Diamond(depth, Body([], Number(1)), static () => Member(Name("G"), "P"), static () => [MemberOwner()], binder: "w"),
            static depth => 1 + 3 * depth, NeverPassing: (6, 7), OpenProviders: (0, 3), Summaries: (2, 0)),
        new("a member of a block", static depth => Diamond(depth, Body([], Number(1)), static () => Member(BlockWith("P", 3), "P"), binder: "w"),
            static depth => 1 + 3 * depth, NeverPassing: (5, 7), OpenProviders: (0, 3), Summaries: (2, 0)),
    ];

    /// <summary><c>K(0) = 42 ⏎ K(k) = { open 'module' ⏎ Held = held ⏎ Held } ⏎ K(selected)</c>: a loading clause of the host body itself.</summary>
    private static Algorithm.User InLoadingClause(Algorithm held, bool selected)
        => Body([new Property("K", Family(
                (new Pattern.LitInt(0), Body([], Number(42))),
                (new Pattern.Bind("k"), Body([new Property("Held", held)], Name("Held")) with { Opens = [Load()] })))],
            Call("K", selected ? 1 : 0));

    private static Dictionary<string, long> Read(FrontEndTraversalObservations observations)
        => typeof(FrontEndTraversalObservations).GetProperties(BindingFlags.Instance | BindingFlags.Public)
            .Where(static property => property.PropertyType == typeof(long) || property.PropertyType == typeof(int))
            .ToDictionary(static property => property.Name, property => Convert.ToInt64(property.GetValue(observations)));

    private sealed record Materialized(EvalResult<Evaluator.CountedResult> Result, long Steps, int Fetches, IReadOnlyDictionary<string, long> Work)
    {
        /// <summary>The value, or every distinct refusal of the materialization: a shared node reports once, its copies once each.</summary>
        public string Outcome => !Result.IsError
            ? "value " + SixRouteAgreement.Neutral(Result.Value.Value)
            : "refused " + string.Join(" | ", Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(Result.Error.UnwrapContext()).Diagnostics
                .Select(static diagnostic => $"{diagnostic.Code} {diagnostic.Span} {diagnostic.Message}").Distinct().Order(StringComparer.Ordinal));
    }

    /// <summary>
    /// <c>H(0) = 42 ⏎ H(n) = { open 'module' ⏎ D = { Mod } + 1 ⏎ D } ⏎ H(1)</c>, with <paramref name="body"/> handed in as
    /// the <c>Mod</c> of an inline block the host opens in <c>D</c>'s.
    /// </summary>
    private static async Task<Materialized> Materialize(Algorithm body)
    {
        var fetches = 0;
        var observations = new FrontEndTraversalObservations();
        var parsed = await SourceProvenance.ParseValidAsync(
            "H(0) = 42\nH(n) = {\n    open '" + ModuleUrl + "'\n    D = { Mod } + 1\n    D\n}\nH(1)",
            new RunOptions
            {
                AllowedHosts = ["mods.test"],
                DownloadCode = (_, _) =>
                {
                    fetches++;
                    return ValueTask.FromResult("public X = 1");
                },
                TraversalObservations = observations,
            });
        var clause = Assert.IsType<Algorithm.Conditional>(parsed.Root.Properties.Single(static property => property.Name == "H").Value).Branches[1].Body;
        var row = Assert.IsType<Expr.Binary>(Assert.IsType<Algorithm.User>(clause.Properties.Single(static property => property.Name == "D").Value).Output[0]);
        Assert.IsAssignableFrom<IList<Expr>>(Assert.IsType<Expr.AlgorithmExpr>(row.Left).Algorithm.Opens)
            .Add(new Expr.AlgorithmExpr(Body([Public("Mod", body)])));
        Assert.Equal(0, fetches);
        var parse = Read(observations);

        var (result, budget) = await Evaluator.RunCountedObservedAsync(new Expr.AlgorithmExpr(parsed.Root));

        return new(result, budget.ConsumedSteps, fetches, Read(observations).ToDictionary(static counter => counter.Key, counter => counter.Value - parse[counter.Key]));
    }

    /// <summary>The host tree with every sharing written out: each use holds nodes of its own.</summary>
    private static Algorithm Copy(Algorithm body) => body switch
    {
        Algorithm.Conditional family => new Algorithm.Conditional(null, family.Opens.Select(Copy).ToList(),
            family.Branches.Select(static branch => new CondBranch(branch.Pattern, Copy(branch.Body))).ToList()),
        Algorithm.User user => new Algorithm.User(null, user.ParameterPatterns, user.Opens.Select(Copy).ToList(),
            user.Properties.Select(static property => new Property(property.Name, Copy(property.Value), property.IsPublic)).ToList(),
            new OutputBundle(user.Output.Select(Copy).ToList())) { HasExplicitParameterList = user.HasExplicitParameterList },
        _ => throw new InvalidOperationException("These bodies hold no other algorithm: " + body.GetType().Name),
    };

    private static Expr Copy(Expr expr) => expr switch
    {
        Expr.Num(var value) => new Expr.Num(value),
        Expr.Resolve(var name) => new Expr.Resolve(name),
        Expr.StringLiteral(var text) => new Expr.StringLiteral(text),
        Expr.Binary(var op, var left, var right) => new Expr.Binary(op, Copy(left), Copy(right)),
        Expr.DotCall(var target, var name, null) => new Expr.DotCall(Copy(target), name, null),
        Expr.Call(var function, var arguments) => new Expr.Call(Copy(function), new OutputBundle(arguments.Select(Copy).ToList())),
        Expr.AlgorithmExpr(var algorithm) => new Expr.AlgorithmExpr(Copy(algorithm)),
        _ => throw new InvalidOperationException("These bodies hold no other expression: " + expr.GetType().Name),
    };

    /// <summary>The secondary completion guard of the shared-graph tests: a walk of every path would never return.</summary>
    private Task Guarded(int? depth, Func<Task> work, [CallerMemberName] string method = "")
        => DagTraversalProbe.Guard(GetType(), method, depth, 1, work);

    private static string Counts(string name, object value, long neverPassing, long openProviders, long summaries)
        => $"{name}: {value}; never-passing walk {neverPassing}, open-provider walk {openProviders}, branch summaries {summaries}";

    private static string Counts(string name, Materialized run)
        => Counts(name, run.Outcome, run.Work[nameof(FrontEndTraversalObservations.NeverPassingBodyVisits)],
            run.Work[nameof(FrontEndTraversalObservations.OpenProviderBodyVisits)],
            run.Work[nameof(FrontEndTraversalObservations.DependencyBranchBodySummaryComputations)]);

    /// <summary>
    /// A SHARED ROW IS CHECKED ONCE FOR THE NAMES IT CERTAINLY MISSES (owner decision of 2026-12-28). The clause's row is a diamond over
    /// <c>Y.X.foo + missing + foo</c>, whose edge misses now but waits for the module <c>Y</c> opens. Before selection the check gives
    /// the two bare names once each, as it does for the row written out, and its work grows by a constant per level. The tree is a
    /// host's, not source text: its reports have no position, and nothing here says where a document's own reports stand.
    /// </summary>
    [Theory]
    [InlineData(ShallowDepth)]
    [InlineData(DeepDepth)]
    public Task PendingRow_ReportsEachCertainNameOnce(int depth) => Guarded(depth, async () =>
    {
        static async Task<(IReadOnlyList<string> Names, long Work)> Check(int depth, bool copied = false)
        {
            var row = Add(Add(Member(Member(Name("Y"), "X"), "foo"), Name("missing")), Name("foo"));
            for (var level = 0; level < depth; level++)
                row = Add(row, row);
            var holder = Body([Public("X", Body([], Name("k")))], Number(0)) with { Opens = [Load()] };
            var root = Body([new Property("H", Family(
                    (new Pattern.LitInt(0), Body([], Number(42))),
                    (new Pattern.Bind("n"), Body([new Property("Y", holder)], copied ? Copy(row) : row))))],
                Call("H", 0)) with { Opens = [new Expr.AlgorithmExpr(Body([Public("k", Body([Public("bar", Body([], Number(1)))], Number(0)))], Number(0)))] };
            var diagnostics = new DiagnosticBag();
            var pending = await new ModuleLoader(diagnostics, static (url, _) => throw new InvalidOperationException(url), ["mods.test"]).ElaborateAsync(root);
            var observations = new FrontEndTraversalObservations();
            _ = ParameterDetector.DetectPrevalidated(pending, observations: observations, diagnostics: diagnostics);
            Assert.All(diagnostics, static error => Assert.Equal((DiagnosticCode.UndeclaredIdentifier, null), (error.Code, error.Span)));
            return ([.. diagnostics.Select(static error => error.Message.Split('\'')[1])],
                observations.DetectorCollectExpansions + observations.DetectorSpanSearchExpansions + observations.StaticQueryReads);
        }

        var (single, twice, shared) = (await Check(0), await Check(1), await Check(depth));
        Assert.Equal(["missing", "foo"], single.Names);
        Assert.Equal(single.Names, (await Check(3, copied: true)).Names);
        Assert.Equal(single.Names, shared.Names);
        Assert.Equal(single.Work + depth * (twice.Work - single.Work), shared.Work);
    });

    /// <summary>
    /// A SHARED MARKER IS JUDGED ONCE for why it is refused (the second owner decision of 2026-12-29). <c>U</c> supplies <c>foo</c>, and
    /// the module opened beside it could supply another. The reason is fixed, so the one marker of the clause's row, a diamond, is
    /// refused before selection once, while the row written out has as many markers as rows. The ambiguity the module could bring in is
    /// not reported. The work grows by a constant per level.
    /// </summary>
    [Theory]
    [InlineData(ShallowDepth)]
    [InlineData(DeepDepth)]
    public Task PendingMarker_OnANameTheModuleMaySupplyToo_IsRefusedOnce(int depth) => Guarded(depth, async () =>
    {
        static async Task<(int Reports, long Work)> Check(int depth, bool copied = false)
        {
            Expr row = new Expr.Grace(Name("foo"), 1);
            for (var level = 0; level < depth; level++)
                row = Add(row, copied ? Marked(level) : row);
            var clause = Body([new Property("U", Body([Public("foo", Body([], Number(2)))], Number(0)))], row) with { Opens = [Name("U"), Load()] };
            var root = Body([new Property("H", Family((new Pattern.LitInt(0), Body([], Number(42))), (new Pattern.Bind("n"), clause)))], Call("H", 0));
            var diagnostics = new DiagnosticBag();
            var pending = await new ModuleLoader(diagnostics, static (url, _) => throw new InvalidOperationException(url), ["mods.test"]).ElaborateAsync(root);
            var observations = new FrontEndTraversalObservations();
            _ = ParameterDetector.DetectPrevalidated(pending, observations: observations, diagnostics: diagnostics);
            Assert.All(diagnostics, static error =>
            {
                Assert.Equal((DiagnosticCode.InvalidGraceMarker, null), (error.Code, error.Span));
                Assert.StartsWith("Grace cannot reorder 'foo' because it already resolves to an opened property. ", error.Message, StringComparison.Ordinal);
            });
            return (diagnostics.Count, observations.DetectorCollectExpansions + observations.DetectorSpanSearchExpansions + observations.StaticQueryReads);
        }

        // The diamond of that many levels with a node of its own at every place.
        static Expr Marked(int levels) => levels == 0 ? new Expr.Grace(Name("foo"), 1) : Add(Marked(levels - 1), Marked(levels - 1));

        var (single, twice, shared) = (await Check(0), await Check(1), await Check(depth));
        Assert.Equal((1, 1, 1), (single.Reports, twice.Reports, shared.Reports));
        Assert.Equal(8, (await Check(3, copied: true)).Reports);
        Assert.Equal(single.Work + depth * (twice.Work - single.Work), shared.Work);
    });

    /// <summary>
    /// The host gives distinct edges the same receiver path. A loaded module can declare the first
    /// <c>string</c> and every subsequent member, so only the bare names count. Checking more edges
    /// must cost the same number of reads however long that shared path is.
    /// </summary>
    [Fact]
    public async Task PendingEdges_CheckTheirSharedReceiverOnce()
    {
        static async Task<long> Reads(int depth, int width)
        {
            var path = Name("T");
            for (var i = 0; i < depth; i++)
                path = Member(path, "string");
            var names = Enumerable.Range(1, width).Select(i => $"foo{i}").ToArray();
            var items = names.Select(name => Member(path, name)).Concat(names.Select(Name));
            var clause = Body([new Property("T", Body([], Load()))], new Expr.ListLiteral(new OutputBundle(items.ToArray())));
            var root = Body([new Property("H", Family(
                (new Pattern.LitInt(0), Body([], Number(42))), (new Pattern.Bind("n"), clause)))], Call("H", 0));
            var diagnostics = new DiagnosticBag();
            var pending = await new ModuleLoader(diagnostics, static (url, _) => throw new InvalidOperationException(url), ["mods.test"]).ElaborateAsync(root);
            var observations = new FrontEndTraversalObservations();
            _ = ParameterDetector.DetectPrevalidated(pending, observations: observations, diagnostics: diagnostics);
            Assert.All(diagnostics, static d => Assert.Equal(DiagnosticCode.UndeclaredIdentifier, d.Code));
            Assert.Equal(names, diagnostics.Select(static d => d.Message.Split('\'')[1]));
            return observations.StaticQueryReads;
        }

        Assert.Equal(await Reads(2, 16) - await Reads(2, 1), await Reads(20, 16) - await Reads(20, 1));
    }

    /// <summary>
    /// THE COUNT: the bodies each walk of one materialization enters grow by a constant per level, while the paths to them
    /// double. Entering a body once per path, as the two validation walks did, is 2^(depth + 2) bodies for the first shape.
    /// </summary>
    [Theory]
    [InlineData(ShallowDepth)]
    [InlineData(DeepDepth)]
    public Task Materialization_EntersEachBodyOfASharedDiamondOnce(int depth)
        => Guarded(depth, async () =>
        {
            foreach (var shape in Shapes)
            {
                static long At((int PerLevel, int Fixed) count, int depth) => count.PerLevel * depth + count.Fixed;
                var run = await Materialize(shape.Build(depth));

                Assert.Equal(
                    Counts(shape.Name, "value " + (shape.Value(depth) + 1), At(shape.NeverPassing, depth), At(shape.OpenProviders, depth), At(shape.Summaries, depth)),
                    Counts(shape.Name, run));
                Assert.Equal(1, run.Fetches);
            }
        });

    /// <summary>
    /// The diamond in a loading clause OF THE HOST BODY, which is provisional while the clause around it materializes. The
    /// facts of a provisional body know every clause that holds a shared body, as completed facts do: the summaries are
    /// taken once per body, and a member read below the second clause finds its receiver.
    /// </summary>
    [Theory]
    [InlineData(ShallowDepth)]
    [InlineData(DeepDepth)]
    public Task NestedLoadingClause_EntersEachBodyOfASharedDiamondOnce(int depth)
        => Guarded(depth, async () =>
        {
            // Never-passing walk and branch summaries: (per level, fixed), unselected and selected.
            var expected = new (int, int)[][][]
            {
                [[(3, 11), (1, 3)], [(6, 13), (2, 4)]],
                [[(2, 11), (1, 3)], [(4, 13), (2, 4)]],
                [[(3, 13), (1, 3)], [(6, 17), (2, 4)]],
                [[(6, 11), (2, 2)], [(12, 13), (4, 2)]],
                [[(5, 11), (2, 2)], [(10, 13), (4, 2)]],
            };
            for (var shape = 0; shape < Shapes.Length; shape++)
                foreach (var selected in new[] { false, true })
                {
                    var run = await Materialize(InLoadingClause(Shapes[shape].Build(depth), selected));

                    var ((walkPerLevel, walkFixed), (summariesPerLevel, summariesFixed)) = (expected[shape][selected ? 1 : 0][0], expected[shape][selected ? 1 : 0][1]);
                    Assert.Equal(
                        $"{Shapes[shape].Name}, selected {selected}: value {(selected ? Shapes[shape].Value(depth) : 42) + 1}; "
                        + $"never-passing walk {walkPerLevel * depth + walkFixed}, branch summaries {summariesPerLevel * depth + summariesFixed}",
                        $"{Shapes[shape].Name}, selected {selected}: {run.Outcome}; "
                        + $"never-passing walk {run.Work[nameof(FrontEndTraversalObservations.NeverPassingBodyVisits)]}, "
                        + $"branch summaries {run.Work[nameof(FrontEndTraversalObservations.DependencyBranchBodySummaryComputations)]}");
                    // One module, loaded once, whichever clauses open it.
                    Assert.Equal(1, run.Fetches);
                }
        });

    /// <summary>
    /// No other pass expands the paths either: doubling the depth multiplies no counter of the run by more than a cubic
    /// count would (settling a member read walks the chain of levels above it), where the paths multiply by 2^20.
    /// </summary>
    [Fact]
    public Task EveryCounterOfAMaterialization_StaysPolynomialInTheDepth()
        => Guarded(depth: null, async () =>
        {
            foreach (var shape in Shapes)
                foreach (var build in new Func<int, Algorithm>[]
                {
                    shape.Build,
                    depth => InLoadingClause(shape.Build(depth), selected: false),
                    depth => InLoadingClause(shape.Build(depth), selected: true),
                })
                {
                    var (shallow, deep) = (await Materialize(build(ShallowDepth)), await Materialize(build(DeepDepth)));
                    var grown = deep.Work.Where(counter => counter.Value > 8 * Math.Max(1, shallow.Work[counter.Key]))
                        .Select(counter => $"{counter.Key}: {shallow.Work[counter.Key]} -> {counter.Value}");
                    Assert.True(!grown.Any(), shape.Name + ": " + string.Join(", ", grown));
                }
        });

    /// <summary>
    /// A shared body behaves as its written-out copies: the same value, the same charged steps, the same fetches and the same
    /// refusals, in the clause and in a loading clause of the body, selected or not.
    /// </summary>
    [Fact]
    public async Task SharedBody_BehavesAsItsWrittenOutCopies()
    {
        const int depth = 4;
        var refused = Diamond(depth, Body([], Number(1)), static () => Member(Name("G"), "F"), static () => [MemberOwner()]);
        var bodies = Shapes.Select(static shape => (shape.Name, Body: (Algorithm)shape.Build(depth)))
            .SelectMany(static shape => new[]
            {
                shape,
                (shape.Name + ", nested", InLoadingClause(shape.Body, selected: false)),
                (shape.Name + ", nested and selected", InLoadingClause(shape.Body, selected: true)),
            })
            .Append(("a read that can never pass", refused));

        foreach (var (name, body) in bodies)
        {
            var (shared, copied) = (await Materialize(body), await Materialize(Copy(body)));
            Assert.Equal((name, copied.Outcome, copied.Steps, copied.Fetches), (name, shared.Outcome, shared.Steps, shared.Fetches));
        }

        // A loading clause that holds one body in several places gets no judgment before its selection (owner decision of
        // 2026-12-11, question 2 (c)), so its read waits for it: the same refusal, after the steps that reach the clause.
        var nested = InLoadingClause(refused, selected: true);
        var (waited, judged) = (await Materialize(nested), await Materialize(Copy(nested)));
        Assert.Equal((judged.Outcome, judged.Fetches), (waited.Outcome, waited.Fetches));
        Assert.StartsWith("refused " + nameof(DiagnosticCode.LocalOnlyProperty), waited.Outcome, StringComparison.Ordinal);
        Assert.True(judged.Steps < waited.Steps);
    }

    /// <summary>
    /// A read the innermost body makes, 2^depth paths below the clause, is refused ONCE, at the position its copies are
    /// refused at, after linear work. Nothing of the clause runs.
    /// </summary>
    [Theory]
    [InlineData(ShallowDepth)]
    [InlineData(DeepDepth)]
    public Task ReadThatCanNeverPass_InASharedDiamond_IsRefusedOnce(int depth)
        => Guarded(depth, async () =>
        {
            var run = await Materialize(Diamond(depth, Body([MemberOwner()], Member(Name("G"), "F"))));

            var refused = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(run.Result.Error.UnwrapContext());
            var finding = Assert.Single(refused.Diagnostics);
            Assert.Equal((DiagnosticCode.LocalOnlyProperty, Declaration), (finding.Code, finding.Span));
            Assert.Equal("Property 'F' on `G` is local-only because it depends on parameter 'a' of `G`, and no call of `G` can be active where this read is written.", finding.Message);
            Assert.Equal(3 * depth + 10, run.Work[nameof(FrontEndTraversalObservations.NeverPassingBodyVisits)]);
            Assert.Equal(1, run.Fetches);
        });

    /// <summary>
    /// EXPOSURE of a shared body in a provisional clause is that of its copies. <c>Outer(q)</c>'s <c>Mem</c> depends on
    /// <c>q</c> through the body both <c>L</c> and <c>R</c> hold, whose <c>G.O</c> reads it; the call reaches it through
    /// <c>R</c>, the clause served from <c>L</c>'s. With no facts below the served clause <c>Mem</c> was charged nothing, and
    /// the loaded clause was refused as if its module had brought in the dependency. <paramref name="declaredTwice"/> makes
    /// <c>G</c> the second of two definitions of one declaration, which the facts below the served clause keep apart.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task SharedBody_ChargesItsEnclosingDeclarationAsItsCopiesDo(bool declaredTwice)
    {
        var owner = Owner("a", [Public("O", Body([], Name("q")))], Number(1));
        Property[] owners = declaredTwice ? [Public("F", owner), Public("G", owner with { })] : [Public("G", owner)];
        var shared = Body(owners, Member(Name("G"), "O"));
        var held = Body([new Property("L", Family((new Pattern.Bind("w"), shared))), new Property("R", Family((new Pattern.Bind("w"), shared)))], Call("R", 1));
        var body = Body([new Property("Outer", Owner("q", [Public("Mem", InLoadingClause(held, selected: true))], Name("Mem")))], Call("Outer", 6));

        foreach (var form in new[] { body, Copy(body) })
        {
            var run = await Materialize(form);
            Assert.Equal(("value 7", 1), (run.Outcome, run.Fetches));
        }
    }

    /// <summary>
    /// WHICH CLAUSES A PROVISIONAL BODY'S FACTS PAIR. <c>L</c> and <c>R</c>, declared by a clause that waits for its module,
    /// hold one body: <c>R</c>'s is a reach of <c>L</c>'s, and a member below it has provisional facts under a key of its
    /// own, as an occurrence in a completed body has. <c>OL</c> and <c>OR</c> stand in a block the clause opens. Such a block
    /// is keyed at the root, in the placeholder and in the materialized body alike, so its clauses have no provisional facts
    /// and are no reaches: what pairs them is for the materialization that elaborates them to say.
    /// </summary>
    [Fact]
    public async Task ProvisionalFacts_PairTheClausesOfTheirOwnFrameAlone()
    {
        static Algorithm.Conditional Over(Algorithm body) => Family((new Pattern.Bind("w"), body));
        static Algorithm.User Shared() => Body([Public("G", Body([Public("P", Body([], Number(3)))], Number(1)))], Number(0));
        var (held, opened) = (Shared(), Shared());
        var clause = Body([new Property("L", Over(held)), new Property("R", Over(held))], Number(0)) with
        {
            Opens = [Load(), new Expr.AlgorithmExpr(Body([Public("OL", Over(opened)), Public("OR", Over(opened))]))],
        };
        var diagnostics = new DiagnosticBag();
        var loader = new ModuleLoader(diagnostics, static (_, _) => throw new InvalidOperationException("Nothing selects the clause."));
        var family = Family((new Pattern.LitInt(0), Body([], Number(42))), (new Pattern.Bind("n"), clause));
        var loaded = await loader.ElaborateAsync(Body([new Property("H", family)], Call("H", 0)));
        var modules = new ModuleUnits(loader.ModuleUnits);
        var detected = ParameterDetector.DetectPrevalidated(loaded, modules: modules);
        Assert.Empty(detected.Diagnostics);
        var program = PropertyExposureResolver.Resolve(ImplicitArgumentResolver.Resolve(detected), observations: null, modules: modules);
        Assert.Empty(diagnostics);
        var publication = program.CompletedStructure!;
        var facts = publication.Facts;

        CondBranch Clause(Algorithm owner, string name, int index = 0)
            => Assert.IsType<Algorithm.Conditional>(owner.Properties.Single(property => property.Name == name).Value).Branches[index];
        StaticScopeKey ContextOf(StaticScopeKey owner, CondBranch branch)
            => Assert.IsType<StaticScopeKey>(facts.Child(owner, branch.Body, branch.Pattern));

        var deferred = Clause(program, "H", index: 1);
        Assert.NotNull(deferred.Body.DeferredRegion);
        var frame = ContextOf(publication.Entry!, deferred);
        var (left, right) = (ContextOf(frame, Clause(deferred.Body, "L")), ContextOf(frame, Clause(deferred.Body, "R")));
        Assert.Equal((false, true), (facts.IsReach(left), facts.IsReach(right)));
        foreach (var context in new[] { left, right })
        {
            var member = facts.Member(context, "G")!;
            Assert.Same(context, member.Parent);
            Assert.True(facts.Facts(member)!.IsProvisional);
            Assert.Same(member, facts.Facts(member)!.RequirementReceiver!.Value.Target);
        }

        var block = deferred.Body.Opens.OfType<Expr.AlgorithmExpr>().Select(static open => open.Algorithm)
            .Single(static body => body.Properties.Any(static property => property.Name == "OL"));
        var opening = Assert.IsType<StaticScopeKey>(facts.Child(facts.PreludeKey, block));
        foreach (var name in new[] { "OL", "OR" })
        {
            var context = ContextOf(opening, Clause(block, name));
            Assert.False(facts.IsReach(context));
            Assert.Equal((false, false), (facts.Facts(context)!.IsProvisional, facts.Facts(context)!.Body is not null));
        }
    }

    /// <summary>
    /// The names a head binds are part of the region: one body under two heads that bind different names is judged for
    /// each. In <c>Left(x) = x.F</c> the receiver is the clause's binder, which only a run can judge; in <c>Right(w)</c>,
    /// over the same body, it is the declared <c>x(a)</c>, outside every call of it, and the read can never pass.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task SharedBody_UnderHeadsThatBindDifferentNames_IsJudgedUnderEach(bool reversed)
    {
        var shared = Body([], Member(Name("x"), "F"));
        Property[] families = [new("Left", Family((new Pattern.Bind("x"), shared))), new("Right", Family((new Pattern.Bind("w"), shared)))];
        var owner = new Property("x", Owner("a", [Public("F", Body([], Name("a")))], Number(0)));
        var body = Body([owner, .. reversed ? families.Reverse() : families], Number(1));

        foreach (var form in new[] { body, Copy(body) })
            Assert.Equal($"refused LocalOnlyProperty {Declaration} Property 'F' on `x` is local-only because it depends on parameter 'a' of `x`, "
                + "and no call of `x` can be active where this read is written.", (await Materialize(form)).Outcome);
    }

    /// <summary>The region of a visit: the level, the body and the SET of names the head binds, whatever else the head matches.</summary>
    [Fact]
    public void BranchBodyVisits_AdmitABodyOncePerLevelAndBinderNames()
    {
        var level = ElaboratedScopeLookup.CreateScope(BuiltinRegistry.SharedSemanticPreludeAlgorithm);
        var other = ElaboratedScopeLookup.CreateScope(BuiltinRegistry.SharedSemanticPreludeAlgorithm);
        var (body, sibling) = (Body([], Number(1)), Body([], Number(1)));
        static Pattern Pair(Pattern first, Pattern second) => new Pattern.SequenceValue([first, second]);
        var visits = new BranchBodyVisits();

        Assert.True(visits.Enter(level, body, new Pattern.LitInt(0)));
        Assert.False(visits.Enter(level, body, new Pattern.LitInt(1)));
        Assert.True(visits.Enter(level, body, new Pattern.Bind("x")));
        Assert.False(visits.Enter(level, body, Pair(new Pattern.Bind("x"), new Pattern.LitInt(0))));
        Assert.True(visits.Enter(level, body, Pair(new Pattern.Bind("x"), new Pattern.Bind("y"))));
        Assert.False(visits.Enter(level, body, Pair(new Pattern.Bind("y"), new Pattern.Bind("x"))));
        Assert.False(visits.Enter(level, body, new Pattern.LitInt(0)));
        // Equal in content, distinct as bodies and as levels.
        Assert.True(visits.Enter(level, sibling, new Pattern.LitInt(0)));
        Assert.True(visits.Enter(other, body, new Pattern.LitInt(0)));
    }
}
