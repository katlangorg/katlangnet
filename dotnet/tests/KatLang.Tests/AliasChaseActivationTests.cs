using System.Reflection;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;

namespace KatLang.Tests;

/// <summary>
/// E-37. Keep the two non-activation components fixed. Compare the production visit key with a
/// walk of EVERY level, including null slots. Never use ScopeCtx record equality for activations.
/// These are finite replays, with no instrumentation of the evaluator's visit path.
/// </summary>
public class AliasChaseActivationTests
{
    private static readonly MethodInfo Of = typeof(Evaluator)
        .GetNestedType("AliasChaseVisit", BindingFlags.NonPublic)!.GetMethod("Of")!;

    private static IEnumerable<ScopeCtx> Levels(ScopeCtx? level)
    {
        for (; level is not null; level = level.Parent)
            yield return level;
    }

    private static object Key(Algorithm.Alias step)
    {
        var key = Of.Invoke(null, [step])!;
        var nearest = Levels(step.Parent).FirstOrDefault(level => level.Activation is not null)?.Activation;
        Assert.Same(nearest, key.GetType().GetProperty("Activation")!.GetValue(key));
        Assert.Same(nearest, Evaluator.DeclaringActivation(step.Parent));
        Assert.Same(nearest, ScopeKeyFacts.Describe(step.Parent).BindingActivation);
        return key;
    }

    private static bool SameFullKey(Algorithm.Alias a, Algorithm.Alias b)
    {
        if (!ReferenceEquals(a.Declaration, b.Declaration)
            || !StructuralOwnerIdentity.FromScope(a.Parent).Equals(StructuralOwnerIdentity.FromScope(b.Parent)))
            return false;
        var left = a.Parent;
        var right = b.Parent;
        while (left is not null && right is not null)
        {
            if (!ReferenceEquals(left.Activation, right.Activation))
                return false;
            left = left.Parent;
            right = right.Parent;
        }
        return left is null && right is null;
    }

    private static void Replay(params Algorithm.Alias[] steps)
    {
        var seen = new HashSet<object>();
        var past = new List<Algorithm.Alias>();
        foreach (var step in steps)
        {
            var repeat = past.Any(prior => SameFullKey(prior, step));
            Assert.Equal(repeat, !seen.Add(Key(step)));
            if (!repeat) past.Add(step);
        }
    }

    // Each Make returns a held call. Only after Make and all three Walk calls return does Use
    // project S.A. The invocation follows the three carriers of the SAME declaration through
    // their captured f cells. Invoking P again starts an independent chase over the same supply.
    [Theory]
    [InlineData("generic")]
    [InlineData("optimized")]
    [InlineData("twin")]
    [InlineData("deferred-twin")]
    public async Task ReturnedRecursiveCarriers_KeepTheirOwnWalkAndFamilyActivations(string route)
    {
        const string source = """
            Hold(meta op) = op
            Use(g) = g(5)
            Make(0) = 0
            Make(k) = {
                Inc(x) = x + k
                Walk(f, n) = {
                    S = { A = { f } }
                    if(n == 0, Hold(Use(S.A)), Walk(S.A, n - 1))
                }
                Walk(Inc, 2)
            }
            P = Make(1)
            Q = Make(10)
            P.Invoke() + Q.Invoke() + P.Invoke()
            """;
        const string loader = "Unused(0) = 0\nUnused(n) = load('https://modules.example/m.kat').X\n";
        var root = route == "deferred-twin"
            ? (await SourceProvenance.ParseValidAsync(loader + source, new RunOptions
            {
                AllowedHosts = ["modules.example"],
                DownloadCode = static (_, _) => throw new InvalidOperationException("Unselected clause"),
            })).Root
            : SourceProvenance.ParseValid(source).Root;
        var cells = new List<NeedCell>();
        var observations = new EvaluationObservations
        {
            SuppliedPathProjected = (cell, _, _) =>
            {
                if (cell.Source is Expr.DotCall { Name: "A" })
                    cells.Add(cell);
            },
        };
        var program = new Expr.AlgorithmExpr(root);
        var twin = route is "twin" or "deferred-twin";
        var (result, budget) = twin
            ? await Evaluator.RunCountedObservedAsync(program, observations: observations,
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache())
            : Evaluator.RunCountedObserved(program, observations: observations, enableOptimizations: route == "optimized");
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.Equal(new Result.Atom(27), result.Value.Value);
        Assert.Equal(twin, budget.IsAsynchronousRun);
        if (route == "deferred-twin")
            Assert.True(budget.ParkedChaseResumes > 0);

        // Inspect only published projections. Check each link against the next observed cell,
        // so the two groups below really are the chains followed, even on a retrying route.
        var projected = cells.Distinct().ToArray();
        Assert.Equal(6, projected.Length);
        var aliases = projected.Select(cell =>
        {
            Assert.True(cell.HasCallableMemo);
            var alias = Assert.IsType<Algorithm.Alias>(cell.PeekCallable());
            Assert.False(alias.IsReference);
            Assert.Null(alias.Parent!.Activation); // S
            Assert.True(alias.Parent.Parent!.Activation!.OwnsInvocation); // Walk
            return alias;
        }).ToArray();
        Assert.All(aliases, a =>
        {
            Assert.Same(aliases[0].Declaration, a.Declaration);
            Assert.Equal(StructuralOwnerIdentity.FromScope(aliases[0].Parent), StructuralOwnerIdentity.FromScope(a.Parent));
        });
        Assert.Equal(6, aliases.Select(a => a.Parent!.Parent!.Activation).Distinct().Count());
        var families = aliases.Select(a => Levels(a.Parent).Single(l => l.Owner is Algorithm.Conditional).Activation).ToArray();
        Assert.NotNull(families[0]);
        Assert.NotNull(families[3]);
        Assert.NotSame(families[0], families[3]);
        foreach (var start in new[] { 0, 3 })
        {
            for (var i = start; i < start + 3; i++)
            {
                Assert.Same(families[start], families[i]);
                if (i < start + 2)
                    Assert.Same(projected[i + 1], Evaluator.ParameterNeedCell("f", projected[i].Suspension!.Caller.Push(aliases[i])));
            }
            Replay(aliases[start..(start + 3)]);
        }
        Replay(aliases[..3]); // P again
    }

    [Fact]
    public void PartiallyPlannedLoopRounds_MintDistinctStepActivationsOverEnclosingCalls()
    {
        const string source = """
            Use(g) = g(1)
            F(y) = {
                Step(a, n) = {
                    H(z) = z + y + a
                    S = { A = { H } }
                    Use(S.A), n + 1
                }
                Step(0, 0).repeat(2)
            }
            F(10)[0] + F(20)[0]
            """;
        var root = SourceProvenance.ParseValid(source).Root;
        var cells = new List<NeedCell>();
        var observations = new EvaluationObservations
        {
            SuppliedPathProjected = (cell, _, _) =>
            {
                if (cell.Source is Expr.DotCall { Name: "A" })
                    cells.Add(cell);
            },
        };
        var diagnostics = new LoopOptimizationDiagnostics();
        var (result, _) = Evaluator.RunCountedObserved(
            new Expr.AlgorithmExpr(root),
            enableOptimizations: true,
            loopDiagnostics: diagnostics,
            observations: observations);
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.Equal(new Result.Atom(64), result.Value.Value);
        Assert.Equal(2, diagnostics.OptimizedLoopHits);
        Assert.Equal(0, diagnostics.OptimizedLoopFallbacks);
        Assert.Equal(4, diagnostics.PlannedExpressionHits);
        Assert.Equal(4, diagnostics.GenericExpressionEvaluationsInsideOptimizedLoops);

        var aliases = cells.Select(cell =>
        {
            Assert.True(cell.HasCallableMemo);
            var alias = Assert.IsType<Algorithm.Alias>(cell.PeekCallable());
            Assert.False(alias.IsReference);
            Assert.Null(alias.Parent!.Activation); // S
            Assert.True(alias.Parent.Parent!.Activation!.OwnsInvocation); // Step round
            Assert.True(alias.Parent.Parent.Parent!.Activation!.OwnsInvocation); // F
            return alias;
        }).ToArray();
        Assert.Equal(4, aliases.Length);
        Assert.All(aliases, a =>
        {
            Assert.Same(aliases[0].Declaration, a.Declaration);
            Assert.Equal(StructuralOwnerIdentity.FromScope(aliases[0].Parent), StructuralOwnerIdentity.FromScope(a.Parent));
        });
        Assert.Equal(4, aliases.Select(a => a.Parent!.Parent!.Activation).Distinct().Count());
        var outer = aliases.Select(a => a.Parent!.Parent!.Parent!.Activation).ToArray();
        Assert.Same(outer[0], outer[1]);
        Assert.Same(outer[2], outer[3]);
        Assert.NotSame(outer[0], outer[2]);
        Replay(aliases[0], aliases[1], aliases[2], aliases[3], aliases[0]);
    }

    [Fact]
    public async Task SelectedDeferredBranch_ReusesMaterializedDeclarationUnderDistinctFamilyActivations()
    {
        var downloads = 0;
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = async (_, _) =>
            {
                downloads++;
                await Task.Yield();
                return "public Base = 5";
            },
        };
        const string source = """
            Use(g) = g(1)
            Make(0) = 0
            Make(k) = {
                open 'https://modules.example/base.kat'
                H(z) = z + k
                S = { A = { H } }
                Use(S.A) + Base
            }
            Make(10) + Make(20)
            """;
        var parsed = await SourceProvenance.ParseValidAsync(source, options);
        var family = Assert.IsType<Algorithm.Conditional>(parsed.Root.Properties.Single(p => p.Name == "Make").Value);
        var region = family.Branches[1].Body.DeferredRegion;
        Assert.NotNull(region);
        Assert.Equal(0, downloads);

        var cells = new List<NeedCell>();
        var observations = new EvaluationObservations
        {
            SuppliedPathProjected = (cell, _, _) =>
            {
                if (cell.Source is Expr.DotCall { Name: "A" })
                    cells.Add(cell);
            },
        };
        var (result, budget) = await Evaluator.RunCountedObservedAsync(
            new Expr.AlgorithmExpr(parsed.Root),
            observations: observations,
            zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache());
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        Assert.Equal(new Result.Atom(42), result.Value.Value);
        Assert.True(budget.IsAsynchronousRun);
        Assert.Equal(1, downloads);
        Assert.True(region.TryGetMaterialized(out _));

        var aliases = cells.Distinct().Select(cell =>
        {
            Assert.True(cell.HasCallableMemo);
            var alias = Assert.IsType<Algorithm.Alias>(cell.PeekCallable());
            Assert.False(alias.IsReference);
            Assert.Null(alias.Parent!.Activation); // S
            return alias;
        }).ToArray();
        Assert.Equal(2, aliases.Length);
        Assert.Same(aliases[0].Declaration, aliases[1].Declaration);
        Assert.Equal(StructuralOwnerIdentity.FromScope(aliases[0].Parent), StructuralOwnerIdentity.FromScope(aliases[1].Parent));
        var bodies = aliases.Select(a => a.Parent!.Parent!.Activation).ToArray();
        Assert.NotNull(bodies[0]);
        Assert.NotNull(bodies[1]);
        Assert.False(bodies[0]!.OwnsInvocation);
        Assert.False(bodies[1]!.OwnsInvocation);
        Assert.NotSame(bodies[0], bodies[1]);
        var families = aliases.Select(a => Levels(a.Parent).Single(l => l.Owner is Algorithm.Conditional).Activation).ToArray();
        Assert.NotNull(families[0]);
        Assert.NotNull(families[1]);
        Assert.True(families[0]!.OwnsInvocation);
        Assert.True(families[1]!.OwnsInvocation);
        Assert.NotSame(families[0], families[1]);
        Assert.Same(families[0]!.ValueEnvironmentIdentity, bodies[0]!.ValueEnvironmentIdentity);
        Assert.Same(families[1]!.ValueEnvironmentIdentity, bodies[1]!.ValueEnvironmentIdentity);
        Replay(aliases[0], aliases[1], aliases[0]);
    }

    // Controlled wiring replays over the corpus declarations. Enter just the named lexical
    // levels with the indicated values. No row is evaluated here or assumed to have run.
    private static Evaluator.EvalCtx Root(string id)
    {
        var program = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == id).Program;
        return Evaluator.EvalCtx.Empty.Push(Assert.IsType<Expr.AlgorithmExpr>(program).Algorithm);
    }

    private static Algorithm Member(Algorithm owner, string name) => owner.Properties.Single(p => p.Name == name).Value;

    private static Evaluator.EvalCtx Enter(Evaluator.EvalCtx caller, string name, int argument)
    {
        var parent = caller.HeadScope ?? Evaluator.AsScopeCtx(caller.Head!);
        var body = Evaluator.WithParent(Member(caller.Head!, name), parent);
        return Evaluator.EnterAlgorithmBody(body, caller, [(body.Params.Single(), new Result.Atom(argument))], invoked: true);
    }

    [Fact]
    public void ReadActivationsCanShareABindingIdentity_ChangingAnActivatedParentIsSynthetic()
    {
        var g = Enter(Enter(Root("HP-31d"), "F", 10), "G", 1);
        var first = Enter(g, "K", 1);
        var second = Enter(g, "K", 2);
        // Exercise the non-invocation entry of S with its local-only A. The actual program
        // navigates S structurally, which the next test covers.
        var block = Evaluator.WithParent(Member(first.Head!, "S"), first.HeadScope);
        var alias = Assert.IsType<Algorithm.Alias>(Member(block, "A"));
        ScopeCtx Read() => Evaluator.EnterAlgorithmBody(block, first, []).HeadScope!;
        var left = Read();
        var right = Read();
        Assert.False(left.Activation!.OwnsInvocation);
        Assert.NotSame(left.Activation, right.Activation);
        Assert.Same(first.HeadScope!.Activation!.ValueEnvironmentIdentity, left.Activation.ValueEnvironmentIdentity);
        Assert.Same(left.Activation.ValueEnvironmentIdentity, right.Activation!.ValueEnvironmentIdentity);
        var a = Evaluator.WireAlias(alias, left);
        var b = Evaluator.WireAlias(alias, right);
        Assert.False(SameFullKey(a, b));
        Replay(a, b, Evaluator.WireAlias(alias, left));

        // Adversarial, synthetic ONLY. An internal record copy here deliberately violates the
        // writer invariant. Neither a public host constructor nor AnchorParents does this.
        var changed = Evaluator.WireAlias(alias, left with { Parent = second.HeadScope });
        Assert.Same(a.Declaration, changed.Declaration);
        Assert.Same(left.Activation, changed.Parent!.Activation);
        Assert.NotSame(first.HeadScope.Activation, second.HeadScope!.Activation);
        Assert.Equal(StructuralOwnerIdentity.FromScope(left), StructuralOwnerIdentity.FromScope(changed.Parent));
        Assert.False(SameFullKey(a, changed));
        Assert.False(new HashSet<object> { Key(a) }.Add(Key(changed)));
    }

    [Fact]
    public void Hp31d_AnchoringCopiesOnlyStaticLevels_EvenWithWarmFacts()
    {
        // S.A lies below K, G and F. Start with K static, G and F already captured.
        var f = Enter(Root("HP-31d"), "F", 10);
        var g = Enter(f, "G", 1);
        var k = Enter(g, "K", 1);
        var other = Enter(Enter(f, "G", 2), "K", 1);
        var s = Evaluator.WithParent(Member(k.Head!, "S"), Evaluator.AsScopeCtx(k.Head!));
        var original = Evaluator.WireAlias(Assert.IsType<Algorithm.Alias>(Member(s, "A")), Evaluator.AsScopeCtx(s));
        _ = Key(original); // warm the static S and K levels before the copy
        Assert.Same(g.HeadScope!.Activation, Evaluator.DeclaringActivation(original.Parent));

        var inContext = typeof(Evaluator).GetMethod("ScopeInContext", BindingFlags.Static | BindingFlags.NonPublic)!;
        Algorithm.Alias Anchor(Algorithm.Alias alias, Evaluator.EvalCtx site)
        {
            var scope = (ScopeCtx)inContext.Invoke(null, [alias, site])!;
            return Evaluator.WireAlias(alias, scope.Parent);
        }
        var anchored = Anchor(original, k);
        Assert.NotSame(original.Parent, anchored.Parent);
        Assert.Null(anchored.Parent!.Activation);
        Assert.Same(k.HeadScope, anchored.Parent.Parent);
        Assert.Same(k.HeadScope!.Activation, Evaluator.DeclaringActivation(anchored.Parent));
        Assert.Equal(3, Levels(anchored.Parent).Count(l => l.Activation is not null));
        // Incompatible G blocks the static K match. A captured K also bars any change above it.
        var incompatible = Anchor(original, other);
        var retained = Anchor(anchored, other);
        Assert.Same(original.Parent, incompatible.Parent);
        Assert.Same(anchored.Parent, retained.Parent);
        Assert.Same(g.HeadScope.Activation, Evaluator.DeclaringActivation(original.Parent));
        Replay(original, anchored, incompatible);
        Replay(anchored, retained);
    }

    [Fact]
    public void AdmittedHostLevels_HaveNoActivationAndRemainDistinct()
    {
        var alias = new Algorithm.Alias(null, [], [], new Expr.Resolve("H"));
        var host = new ScopeCtx(null, [], [new Property("A", alias),
            new Property("H", new Algorithm.User(null, [], [], [], [new Expr.Num(7)]))]);
        var twin = host with { };
        Assert.Equal(host, twin);
        Assert.NotSame(host, twin);
        foreach (var level in new[] { host, twin })
        {
            var run = new Algorithm.User(null, [], [], [], [new Expr.Resolve("A")]);
            var provider = new Algorithm.User(level, [], [], [new Property("Run", run, IsPublic: true)], []);
            var root = new Algorithm.User(null, [], [new Expr.AlgorithmExpr(provider)], [], [new Expr.Resolve("Run")]);
            var result = Evaluator.Run(new Expr.AlgorithmExpr(root));
            Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
            Assert.Equal(new Result.Atom(7), result.Value);
            Assert.Null(level.Activation);
            Assert.Null(level.StaticKeyFacts);
        }

        var a = Evaluator.WireAlias(alias, host);
        var b = Evaluator.WireAlias(alias, twin);
        Assert.False(SameFullKey(a, b));
        Replay(a, b, Evaluator.WireAlias(alias, host));
    }

    [Theory]
    [InlineData("HP-31a", null, 0)]
    [InlineData("HP-31b", "W", 10)]
    [InlineData("HP-31c", "G", 1)]
    public void Hp31Links_NestedStructureVisitsUnwindToTheLivePrefix(string id, string? inner, int argument)
    {
        var root = Root(id);
        var ctx = inner is null ? root : Enter(Enter(root, "F", argument), inner, 1);
        var scope = ctx.HeadScope ?? Evaluator.AsScopeCtx(ctx.Head!);
        Assert.Equal(inner is null ? 0 : 2, Levels(scope).Count(level => level.Activation is not null));
        Algorithm.Alias Link(string name) => Evaluator.WireAlias(Assert.IsType<Algorithm.Alias>(Member(ctx.Head!, name)), scope);
        var a = Link("A1");
        var b = Link("A2");
        // Controlled stack operations, including injected revisits of A1, on the production
        // machine. The HP programs themselves do not cycle. A sibling must be free to visit A2.
        var type = typeof(Evaluator).GetNestedType("AliasChaseMachine", BindingFlags.NonPublic)!;
        var machine = Activator.CreateInstance(type, nonPublic: true)!;
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        object Nest(Algorithm.Alias step) => type.GetMethod("Nest", flags)!.Invoke(machine,
            [step, ctx, Evaluator.AliasChase.StaticStructure, null])!;
        void Visit(object frame, Algorithm.Alias step, params Algorithm.Alias[] live)
        {
            var added = (bool)type.GetMethod("Visit", flags)!.Invoke(machine, [frame, Key(step)])!;
            Assert.Equal(live.Any(previous => SameFullKey(previous, step)), !added);
        }
        void Unwind(object frame) => type.GetMethod("Unwind", flags)!.Invoke(machine, [frame]);

        var parent = Nest(a);
        Visit(parent, a);
        var child = Nest(b);
        Visit(child, b, a);
        Visit(child, Link("A1"), a, b);
        Unwind(child);
        var sibling = Nest(b);
        Visit(sibling, b, a);
        Visit(sibling, Link("A1"), a, b);
        Unwind(sibling);
        Unwind(parent);
        Visit(Nest(a), a);
    }
}
