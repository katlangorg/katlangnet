using System.Collections;
using System.Diagnostics.CodeAnalysis;
using System.Reflection;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// THE STRUCTURAL PARENT DECLARATION SEARCH in C# (Lean <c>parentProperty?</c>, formal correspondence ledger
/// E-29): <c>Evaluator.TryFindParentProperty</c> is the ONE walk over a <see cref="ScopeCtx"/> chain — the nearest
/// level, the given one first, whose properties declare the name (any visibility), with that level's FIRST
/// property of the name, the level handed out as the original scope object — and both parent-chain lookups
/// derive their results from the pair it finds:
/// <list type="bullet">
/// <item><c>Evaluator.LookupInParentsDirect</c> (Lean <c>lookupInParentsDirect</c>): the ALGORITHM only, the
/// member wired under the declaring level, for the head of an <c>open</c> target and
/// <c>LookupLexicalDirect</c>;</item>
/// <item><c>Evaluator.LookupInParentsDirectBinding</c> (Lean <c>lookupInParentsStructuralProperty</c>): the same
/// member with its BINDING and declaring OWNER (<see cref="PropertyDeclaringOwner.OfLevel"/>: the level's
/// evaluator owner, or the ownerless host level itself, CACHE-OWNER-D3), for the parent-chain half of the
/// ownership-first lexical chain.</item>
/// </list>
/// Each case compares the walk and both lookups with hand-written expectations and with an independent
/// ordered scan (the specification <c>parentProperty?_eq_some_iff</c>): ordinary shadowing, duplicate names in
/// a scanned and in an indexed wide list, negative lookups (an absent name, a name only a level's parameters or
/// opens supply, a different case, a nameless host property), private and local-only declarations,
/// evaluator-owned and ownerless host levels, and the result wiring (a loaded module under the chain's root
/// level, a builtin unwired, an alias wired with its own open scope). Opens, parameter ownership and the
/// general lexical resolver stay separate walks; the open- and parameter-only cases show this walk never
/// consults them. End to end, a host-built chain's duplicate and shadowed names select the same declaration
/// on the value route and on an <c>open</c> target's head.
/// </summary>
public class StructuralParentLookupTests
{
    private delegate bool FindParentProperty(ScopeCtx sc, string name, EvaluationBudget budget,
        [NotNullWhen(true)] out ScopeCtx? level, [NotNullWhen(true)] out Property? property);

    private static T Private<T>(string name) where T : Delegate
        => typeof(Evaluator).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)!.CreateDelegate<T>();

    private static readonly FindParentProperty Find = Private<FindParentProperty>("TryFindParentProperty");

    private static readonly Func<ScopeCtx, string, EvaluationBudget, Algorithm?> Direct =
        Private<Func<ScopeCtx, string, EvaluationBudget, Algorithm?>>("LookupInParentsDirect");

    // Its result is a private record struct, so it is read through reflection (behavior only, never allocation).
    private static readonly MethodInfo BindingLookup =
        typeof(Evaluator).GetMethod("LookupInParentsDirectBinding", BindingFlags.NonPublic | BindingFlags.Static)!;

    /// <summary>The binding lookup's result as observable data.</summary>
    private sealed record BindingView(
        PropertyDeclaringOwner Owner, Property Binding, Algorithm ResolvedAlgorithm, bool CrossesCarrier, object? Open);

    private static BindingView? Binding(ScopeCtx sc, string name, EvaluationBudget budget)
    {
        var boxed = BindingLookup.Invoke(null, [sc, name, budget]);
        if (boxed is null)
            return null;
        object? Read(string member)
            => boxed.GetType().GetProperty(member, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!
                .GetValue(boxed);
        return new BindingView(
            (PropertyDeclaringOwner)Read("Owner")!, (Property)Read("Binding")!, (Algorithm)Read("ResolvedAlgorithm")!,
            (bool)Read("CrossesCarrier")!, Read("Open"));
    }

    // ── Fixtures ─────────────────────────────────────────────────────────────────────────────

    private static Expr N(int value) => new Expr.Num(value);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr Add(Expr a, Expr b) => new Expr.Binary(BinaryOp.Add, a, b);
    private static Algorithm.User Body(params Expr[] rows) => new(null, [], [], [], new OutputBundle(rows));
    private static Algorithm.User Namespace(params Property[] members) => new(null, [], [], members, OutputBundle.Empty);

    private static Property Prop(string name, int value, bool isPublic = false,
        PropertyExposure exposure = PropertyExposure.Exported)
        => new(name, Body(N(value)), isPublic, exposure);

    private static ScopeCtx Level(ScopeCtx? parent, params Property[] properties) => new(parent, [], properties);

    /// <summary>The ordinary chain root: the run's prelude as an ownerless host level, so builtins resolve.</summary>
    private static ScopeCtx Prelude() => new(null, [], BuiltinRegistry.CreateRuntimePreludeAlgorithm().Properties);

    /// <summary>A wide level (at least the index threshold): <paramref name="width"/> filler names with the given names placed.</summary>
    private static Property[] Wide(int width, params (int Index, Property Property)[] placed)
    {
        var properties = Enumerable.Range(0, width).Select(i => Prop($"F{i}", i)).ToArray();
        foreach (var (index, property) in placed)
            properties[index] = property;
        return properties;
    }

    private static ScopeCtx ChainRoot(ScopeCtx level)
    {
        while (level.Parent is { } outer)
            level = outer;
        return level;
    }

    private static ScopeCtx? Ancestor(ScopeCtx start, int depth)
    {
        ScopeCtx? level = start;
        for (var i = 0; i < depth && level is not null; i++)
            level = level.Parent;
        return level;
    }

    /// <summary>
    /// The specification (Lean <c>parentProperty?_eq_some_iff</c>): the ancestor at the least depth whose
    /// properties declare the name, with the first declaration there — an ordered scan that never reads the run's
    /// property index.
    /// </summary>
    private static (ScopeCtx Level, Property Property)? Specification(ScopeCtx start, string name)
    {
        for (ScopeCtx? level = start; level is not null; level = level.Parent)
        {
            for (var i = 0; i < level.Properties.Count; i++)
            {
                if (level.Properties[i].Name == name)
                    return (level, level.Properties[i]);
            }
        }
        return null;
    }

    /// <param name="Start">The level the walk starts at.</param>
    /// <param name="Name">The name looked up.</param>
    /// <param name="Depth">Parent steps from <paramref name="Start"/> to the declaring level, or null for no declaration.</param>
    /// <param name="Index">The selected declaration's index in that level's properties.</param>
    private sealed record Case(ScopeCtx Start, string Name, int? Depth, int Index = 0);

    private static readonly Algorithm.User OwnerAlgorithm = Namespace(Prop("X", 50));

    private static readonly Dictionary<string, Func<Case>> Cases = new()
    {
        // ── Ordinary shadowing: the given level first, then outward. ─────────────────────────
        ["own-level-first"] = () => new(Level(Level(Prelude(), Prop("X", 1)), Prop("X", 2)), "X", 0),
        ["nearer-shadows-outer"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1)), Prop("X", 2))), "X", 1),
        ["root-level-only"] = () => new(Level(Level(Level(Level(null, Prop("X", 1))))), "X", 3),
        ["prelude-builtin-shadowed"] = () => new(Level(Level(Prelude(), new Property("count", Body(N(9))))), "count", 1),
        ["deep-chain"] = () => new(Enumerable.Range(0, 2000).Aggregate(Level(null, Prop("X", 1)), (outer, _) => Level(outer)), "X", 2000),

        // ── Duplicate names: the FIRST declaration of the nearest declaring level. ─────────────
        ["duplicate-scanned"] = () => new(Level(Level(Prelude(), Prop("Y", 0), Prop("X", 1), Prop("Z", 2), Prop("X", 3))), "X", 1, 1),
        ["duplicate-wide-indexed"] = () => new(Level(Level(Prelude(), Wide(40, (5, Prop("X", 1)), (30, Prop("X", 2)))), Prop("Y", 0)), "X", 1, 5),
        ["wide-shadowed-by-narrow"] = () => new(Level(Level(Prelude(), Wide(40, (33, Prop("X", 1)))), Prop("X", 2)), "X", 0),
        ["wide-miss-then-outer"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1)), Wide(40))), "X", 2),
        ["nameless-host-property-skipped"] = () => new(Level(Level(Prelude(), new Property(null!, Body(N(0))), Prop("X", 1))), "X", 1, 1),
        ["nameless-wide-skipped"] = () => new(Level(Level(Prelude(), Wide(40, (0, new Property(null!, Body(N(0)))), (39, Prop("X", 1)))), Prop("Y", 0)), "X", 1, 39),

        // ── Any visibility: no exposure or access law at selection. ──────────────────────────
        ["private-local-only-selected"] = () => new(Level(Level(Prelude(),
            Prop("X", 1, isPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters))), "X", 1),

        // ── Negative lookups. ────────────────────────────────────────────────────────────────
        ["absent"] = () => new(Level(Level(Prelude(), Prop("Y", 1)), Prop("Z", 2)), "X", null),
        ["wide-absent"] = () => new(Level(Level(Prelude(), Wide(40)), Prop("Z", 2)), "X", null),
        ["different-case"] = () => new(Level(Level(Prelude(), Prop("x", 1))), "X", null),
        ["parameter-only"] = () => new(Level(new ScopeCtx(Level(Prelude()), [], [Prop("Y", 1)], ["X"])), "X", null),
        ["open-only"] = () => new(Level(new ScopeCtx(Level(Prelude()),
            [new Expr.AlgorithmExpr(Namespace(Prop("X", 1, isPublic: true)))], [Prop("Y", 1)])), "X", null),

        // ── Owners and result wiring. ────────────────────────────────────────────────────────
        ["evaluator-owned-level"] = () => new(Level(new ScopeCtx(Level(Prelude()), [], OwnerAlgorithm.Properties) { Owner = OwnerAlgorithm }), "X", 1),
        ["owned-shadows-host"] = () => new(new ScopeCtx(Level(Prelude(), Prop("X", 1)), [], OwnerAlgorithm.Properties) { Owner = OwnerAlgorithm }, "X", 0),
        ["loaded-module-member"] = () => new(Level(Level(Prelude(),
            new Property("M", new Algorithm.User(null, [], [], [Prop("P", 1, isPublic: true)], OutputBundle.Empty) { IsModuleElaborated = true }))), "M", 1),
        ["builtin-member"] = () => new(Level(Level(Prelude(), new Property("Cnt", new Algorithm.Builtin(BuiltinId.@count)))), "Cnt", 1),
        ["alias-member"] = () => new(Level(Level(Prelude(), Prop("T", 1),
            new Property("A", new Algorithm.Alias(null, [new Expr.AlgorithmExpr(Namespace(Prop("Q", 2, isPublic: true)))], [], R("T"))))), "A", 1, 1),
    };

    public static TheoryData<string> CaseIds => new(Cases.Keys);

    [Theory]
    [MemberData(nameof(CaseIds))]
    public void Walk_SelectsTheNearestDeclaringLevelsFirstDeclaration_AsFound(string id)
    {
        var c = Cases[id]();
        var budget = EvaluationBudget.Create(null);
        var found = Find(c.Start, c.Name, budget, out var level, out var property);
        var specification = Specification(c.Start, c.Name);

        if (c.Depth is not { } depth)
        {
            Assert.Null(specification);
            Assert.False(found);
            Assert.Null(level);
            Assert.Null(property);
            return;
        }

        var declaring = Ancestor(c.Start, depth)!;
        Assert.True(found);
        // The original scope object (never rebuilt, so its owner and runtime state come with it) and the very property.
        Assert.Same(declaring, level);
        Assert.Same(declaring.Properties[c.Index], property);
        Assert.Same(specification!.Value.Level, level);
        Assert.Same(specification.Value.Property, property);
    }

    [Theory]
    [MemberData(nameof(CaseIds))]
    public void BothLookups_DeriveTheirResultsFromTheWalksSelection(string id)
    {
        var c = Cases[id]();
        var budget = EvaluationBudget.Create(null);
        var direct = Direct(c.Start, c.Name, budget);
        var binding = Binding(c.Start, c.Name, budget);

        if (!Find(c.Start, c.Name, budget, out var level, out var property))
        {
            Assert.Null(direct);
            Assert.Null(binding);
            return;
        }

        Assert.NotNull(direct);
        Assert.NotNull(binding);

        // The binding lookup: the very declaration, its declaring owner, a structural selection (no open, no carrier).
        Assert.Same(property, binding.Binding);
        Assert.Equal(PropertyDeclaringOwner.OfLevel(level), binding.Owner);
        if (level.Owner is { } owner)
        {
            Assert.Same(owner, binding.Owner.Algorithm);
            Assert.Null(binding.Owner.HostScope);
        }
        else
        {
            Assert.Same(level, binding.Owner.HostScope);
            Assert.Null(binding.Owner.Algorithm);
        }
        Assert.False(binding.CrossesCarrier);
        Assert.Null(binding.Open);

        // Both lookups wire the member the same way: under the declaring level object, a loaded module under the
        // chain's root level, a builtin not at all (Lean `lookupInParentsDirect_eq_structural`).
        Assert.Equal(direct, binding.ResolvedAlgorithm);
        switch (property.Value)
        {
            case Algorithm.Builtin builtin:
                Assert.Same(builtin, direct);
                Assert.Same(builtin, binding.ResolvedAlgorithm);
                break;
            case Algorithm.User { IsModuleElaborated: true }:
                Assert.Same(ChainRoot(level), direct.Parent);
                Assert.Same(ChainRoot(level), binding.ResolvedAlgorithm.Parent);
                Assert.NotSame(level, direct.Parent);
                break;
            default:
                Assert.Same(level, direct.Parent);
                Assert.Same(level, binding.ResolvedAlgorithm.Parent);
                break;
        }

        if (property.Value is not Algorithm.Builtin)
        {
            // A wired VIEW of the same declaration, never the declaration itself.
            Assert.NotSame(property.Value, direct);
            Assert.NotSame(property.Value, binding.ResolvedAlgorithm);
            Assert.Same(property.Value.Declaration, direct.Declaration);
            Assert.Same(property.Value.Declaration, binding.ResolvedAlgorithm.Declaration);
            Assert.Same(property.Value.Properties, direct.Properties);
        }

        if (property.Value is Algorithm.Alias { Opens.Count: > 0 })
        {
            // Each wiring of an alias with opens carries its own plain scope for that wiring.
            var directScope = ((Algorithm.Alias)direct).WiredOpenScope;
            var bindingScope = ((Algorithm.Alias)binding.ResolvedAlgorithm).WiredOpenScope;
            Assert.NotNull(directScope);
            Assert.NotNull(bindingScope);
            Assert.Same(level, directScope.Parent);
            Assert.Same(level, bindingScope.Parent);
            Assert.NotSame(directScope, bindingScope);
        }
    }

    /// <summary>
    /// Owner and reference identity on host-built chains: two independently constructed levels that are record-equal,
    /// and even share their property list, select the same declaration, yet each is its own declaring owner and
    /// wiring parent, by reference (CACHE-OWNER-D3).
    /// </summary>
    [Fact]
    public void RecordEqualHostLevels_SelectTheSameDeclaration_UnderDistinctOwners()
    {
        var root = Prelude();
        Property[] shared = [Prop("Y", 0), Prop("X", 1), Prop("X", 2)];
        var first = Level(root, shared);
        var second = Level(root, shared);
        Assert.Equal(first, second);
        Assert.NotSame(first, second);

        var budget = EvaluationBudget.Create(null);
        var a = Binding(Level(first), "X", budget)!;
        var b = Binding(Level(second), "X", budget)!;

        Assert.Same(shared[1], a.Binding);
        Assert.Same(shared[1], b.Binding);
        Assert.Same(first, a.Owner.HostScope);
        Assert.Same(second, b.Owner.HostScope);
        Assert.NotEqual(a.Owner, b.Owner);
        Assert.Same(first, a.ResolvedAlgorithm.Parent);
        Assert.Same(second, b.ResolvedAlgorithm.Parent);
        Assert.Same(first, Direct(Level(first), "X", budget)!.Parent);
        Assert.Same(second, Direct(Level(second), "X", budget)!.Parent);
    }

    /// <summary>
    /// Both lookups read a level through the run's ONE property index (<see cref="EvaluationBudget.PropertyBindings"/>):
    /// a wide list is read once per run whichever lookup reaches it first, hits and misses alike, and a new run indexes
    /// it again. Neither lookup charges the run anything.
    /// </summary>
    [Fact]
    public void BothLookups_ReadAWideLevelThroughTheRunsOneIndex()
    {
        var properties = new CountingProperties(Wide(40, (7, Prop("X", 1)), (20, Prop("X", 2)), (31, Prop("Y", 3))));
        var start = Level(Level(Prelude(), Prop("Z", 0)), Prop("W", 0));
        start = Level(new ScopeCtx(start, [], properties));

        var budget = EvaluationBudget.Create(null);
        Assert.Same(properties.Items[7], Binding(start, "X", budget)!.Binding);
        Assert.Equal(properties.Count, properties.Reads);
        Assert.NotNull(Direct(start, "Y", budget));
        Assert.Same(properties.Items[31], Binding(start, "Y", budget)!.Binding);
        Assert.NotNull(Direct(start, "X", budget));
        Assert.Null(Direct(start, "missing", budget));
        Assert.Null(Binding(start, "missing", budget));
        Assert.True(Find(start, "Z", budget, out _, out _));
        Assert.Equal(properties.Count, properties.Reads);
        Assert.Equal(0, budget.ConsumedSteps);
        Assert.Equal(0, budget.ConsumedStructuralWorkUnits);
        Assert.Equal(0, budget.CurrentDepth);

        Assert.NotNull(Direct(start, "X", EvaluationBudget.Create(null)));
        Assert.Equal(2 * properties.Count, properties.Reads);
    }

    /// <summary>
    /// End to end on every route: in a host-built chain the VALUE route (the binding lookup) and an <c>open</c>
    /// target's head (the direct lookup) both select the FIRST of two declarations in a level, and a nearer level's
    /// declaration shadows both. <c>Run</c> opens <c>Lib</c> and reads <c>Lp</c> (provided by the opened <c>Lib</c>),
    /// <c>X</c> and <c>Y</c> through the chain; any other selection changes the sum.
    /// </summary>
    [Theory]
    [InlineData(false, 111)]
    [InlineData(true, 1105)]
    public async Task HostChain_DuplicateAndShadowedNames_SelectTheSameDeclarationOnBothRoutes(bool shadowed, int expected)
    {
        var outer = Level(Prelude(),
            Prop("X", 1), new Property("Lib", Namespace(Prop("Lp", 10, isPublic: true))),
            Prop("X", 2), new Property("Lib", Namespace(Prop("Lp", 20, isPublic: true))));
        var inner = shadowed
            ? Level(outer, Prop("Y", 100), Prop("X", 5), new Property("Lib", Namespace(Prop("Lp", 1000, isPublic: true))))
            : Level(outer, Prop("Y", 100));
        var run = new Algorithm.User(null, [], [R("Lib")], [], new OutputBundle([Add(Add(R("Lp"), R("X")), R("Y"))]));
        var block = new Algorithm.User(inner, [], [], [new Property("Run", run, IsPublic: true)], OutputBundle.Empty);
        var program = new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(block)], [],
            new OutputBundle([R("Run")])));

        var sync = Evaluator.Run(program);
        Assert.False(sync.IsError, sync.IsError ? sync.Error.ToString() : null);
        Assert.Equal(new Result.Atom(expected), sync.Value);
        var twin = await Evaluator.RunAsync(program);
        Assert.False(twin.IsError, twin.IsError ? twin.Error.ToString() : null);
        Assert.Equal(new Result.Atom(expected), twin.Value);
    }

    /// <summary>A property list that counts element reads, so an index build is observable.</summary>
    private sealed class CountingProperties(Property[] items) : IReadOnlyList<Property>
    {
        internal Property[] Items { get; } = items;
        internal int Reads { get; private set; }
        public int Count => Items.Length;
        public Property this[int index] { get { Reads++; return Items[index]; } }
        public IEnumerator<Property> GetEnumerator()
        {
            for (var i = 0; i < Count; i++)
                yield return this[i];
        }
        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    }
}
