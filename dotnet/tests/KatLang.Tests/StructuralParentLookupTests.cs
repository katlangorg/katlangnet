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
/// consults them.
/// <para>THE DUPLICATE REFUSAL (owner decision 2026-12-05, option 2 of the mutation campaign's gap G3; Lean
/// <c>parentPropertyDuplicate?</c>): the walk also reports whether the declaring level declares the name more than
/// once, and every consumer then refuses with <see cref="EvalError.DuplicateProperty"/> for that name instead of
/// using the selection. Each case states that verdict and the specification recomputes it by counting; the
/// verdict is local to the name and the nearest declaring level (a nearer unique declaration shadows a farther
/// duplicate, and a level's duplicate of another name refuses nothing). End to end, a host-built chain's
/// duplicate is refused on the value route, on an <c>open</c> target's head and on a static reference's head in
/// an open target's structure, synchronously and asynchronously, where a first or a last selection would each
/// give a different value; the shadowed and unrelated-duplicate controls still select.</para>
/// </summary>
public class StructuralParentLookupTests
{
    private delegate bool FindParentProperty(ScopeCtx sc, string name, EvaluationBudget budget,
        [NotNullWhen(true)] out ScopeCtx? level, [NotNullWhen(true)] out Property? property, out bool duplicated);

    private delegate Algorithm? DirectLookup(ScopeCtx sc, string name, EvaluationBudget budget, out bool duplicated);

    private static T Private<T>(string name) where T : Delegate
        => typeof(Evaluator).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)!.CreateDelegate<T>();

    private static readonly FindParentProperty Find = Private<FindParentProperty>("TryFindParentProperty");

    private static readonly DirectLookup DirectWithVerdict = Private<DirectLookup>("LookupInParentsDirect");

    private static Algorithm? Direct(ScopeCtx sc, string name, EvaluationBudget budget)
        => DirectWithVerdict(sc, name, budget, out _);

    // Its result is a private record struct, so it is read through reflection (behavior only, never allocation).
    private static readonly MethodInfo BindingLookup =
        typeof(Evaluator).GetMethod("LookupInParentsDirectBinding", BindingFlags.NonPublic | BindingFlags.Static)!;

    /// <summary>The binding lookup's result as observable data, with the search's duplicate refusal.</summary>
    private sealed record BindingView(
        PropertyDeclaringOwner Owner, Property Binding, Algorithm ResolvedAlgorithm, bool CrossesCarrier, object? Open,
        bool Duplicated);

    private static BindingView? Binding(ScopeCtx sc, string name, EvaluationBudget budget)
    {
        object?[] arguments = [sc, name, budget, null];
        var boxed = BindingLookup.Invoke(null, arguments);
        if (boxed is null)
        {
            Assert.False((bool)arguments[3]!);
            return null;
        }
        object? Read(string member)
            => boxed.GetType().GetProperty(member, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!
                .GetValue(boxed);
        return new BindingView(
            (PropertyDeclaringOwner)Read("Owner")!, (Property)Read("Binding")!, (Algorithm)Read("ResolvedAlgorithm")!,
            (bool)Read("CrossesCarrier")!, Read("Open"), (bool)arguments[3]!);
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
    /// property index — and the duplicate refusal (Lean <c>parentPropertyDuplicate?</c>): whether that level
    /// declares the name more than once, counted over the whole level.
    /// </summary>
    private static (ScopeCtx Level, Property Property, bool Duplicated)? Specification(ScopeCtx start, string name)
    {
        for (ScopeCtx? level = start; level is not null; level = level.Parent)
        {
            for (var i = 0; i < level.Properties.Count; i++)
            {
                if (level.Properties[i].Name == name)
                    return (level, level.Properties[i], level.Properties.Count(property => property.Name == name) > 1);
            }
        }
        return null;
    }

    /// <param name="Start">The level the walk starts at.</param>
    /// <param name="Name">The name looked up.</param>
    /// <param name="Depth">Parent steps from <paramref name="Start"/> to the declaring level, or null for no declaration.</param>
    /// <param name="Index">The selected declaration's index in that level's properties.</param>
    /// <param name="Duplicated">Whether the declaring level declares the name more than once: every consumer refuses.</param>
    private sealed record Case(ScopeCtx Start, string Name, int? Depth, int Index = 0, bool Duplicated = false);

    private static readonly Algorithm.User OwnerAlgorithm = Namespace(Prop("X", 50));

    private static readonly Dictionary<string, Func<Case>> Cases = new()
    {
        // ── Ordinary shadowing: the given level first, then outward. ─────────────────────────
        ["own-level-first"] = () => new(Level(Level(Prelude(), Prop("X", 1)), Prop("X", 2)), "X", 0),
        ["nearer-shadows-outer"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1)), Prop("X", 2))), "X", 1),
        ["root-level-only"] = () => new(Level(Level(Level(Level(null, Prop("X", 1))))), "X", 3),
        ["prelude-builtin-shadowed"] = () => new(Level(Level(Prelude(), new Property("count", Body(N(9))))), "count", 1),
        ["deep-chain"] = () => new(Enumerable.Range(0, 2000).Aggregate(Level(null, Prop("X", 1)), (outer, _) => Level(outer)), "X", 2000),

        // ── Duplicate names: the nearest declaring level's FIRST declaration is the selection, refused. ──
        ["duplicate-scanned"] = () => new(Level(Level(Prelude(), Prop("Y", 0), Prop("X", 1), Prop("Z", 2), Prop("X", 3))), "X", 1, 1, Duplicated: true),
        ["duplicate-adjacent-last"] = () => new(Level(Level(Prelude(), Prop("Y", 0), Prop("X", 1), Prop("X", 2))), "X", 1, 1, Duplicated: true),
        ["duplicate-own-level"] = () => new(Level(Level(Prelude(), Prop("X", 9)), Prop("X", 1), Prop("X", 2)), "X", 0, 0, Duplicated: true),
        ["duplicate-wide-indexed"] = () => new(Level(Level(Prelude(), Wide(40, (5, Prop("X", 1)), (30, Prop("X", 2)))), Prop("Y", 0)), "X", 1, 5, Duplicated: true),
        ["duplicate-wide-last-two"] = () => new(Level(Level(Prelude(), Wide(40, (38, Prop("X", 1)), (39, Prop("X", 2)))), Prop("Y", 0)), "X", 1, 38, Duplicated: true),
        ["duplicate-outer-behind-unique-nearer"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1), Prop("X", 2)), Prop("X", 3))), "X", 1),
        ["duplicate-wide-outer-behind-unique-nearer"] = () => new(Level(Level(Level(Prelude(), Wide(40, (3, Prop("X", 1)), (35, Prop("X", 2)))), Prop("X", 3))), "X", 1),
        ["unrelated-duplicate-in-declaring-level"] = () => new(Level(Level(Prelude(), Prop("Y", 0), Prop("X", 1), Prop("Y", 2))), "X", 1, 1),
        ["unrelated-wide-duplicate-in-declaring-level"] = () => new(Level(Level(Prelude(), Wide(40, (2, Prop("Y", 0)), (20, Prop("X", 1)), (37, Prop("Y", 2))))), "X", 1, 20),
        ["duplicate-only-in-a-nearer-level-of-another-name"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1)), Prop("Y", 2), Prop("Y", 3))), "X", 2),
        ["wide-shadowed-by-narrow"] = () => new(Level(Level(Prelude(), Wide(40, (33, Prop("X", 1)))), Prop("X", 2)), "X", 0),
        ["wide-miss-then-outer"] = () => new(Level(Level(Level(Prelude(), Prop("X", 1)), Wide(40))), "X", 2),
        ["nameless-host-property-skipped"] = () => new(Level(Level(Prelude(), new Property(null!, Body(N(0))), Prop("X", 1))), "X", 1, 1),
        ["two-nameless-host-properties-no-duplicate-of-the-name"] = () => new(Level(Level(Prelude(),
            new Property(null!, Body(N(0))), Prop("X", 1), new Property(null!, Body(N(0))))), "X", 1, 1),
        ["nameless-wide-skipped"] = () => new(Level(Level(Prelude(), Wide(40, (0, new Property(null!, Body(N(0)))), (39, Prop("X", 1)))), Prop("Y", 0)), "X", 1, 39),
        ["two-nameless-wide-no-duplicate-of-the-name"] = () => new(Level(Level(Prelude(), Wide(40,
            (0, new Property(null!, Body(N(0)))), (10, Prop("X", 1)), (11, new Property(null!, Body(N(0))))))), "X", 1, 10),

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
        var found = Find(c.Start, c.Name, budget, out var level, out var property, out var duplicated);
        var specification = Specification(c.Start, c.Name);

        if (c.Depth is not { } depth)
        {
            Assert.Null(specification);
            Assert.False(found);
            Assert.Null(level);
            Assert.Null(property);
            Assert.False(duplicated);
            return;
        }

        var declaring = Ancestor(c.Start, depth)!;
        Assert.True(found);
        // The original scope object (never rebuilt, so its owner and runtime state come with it) and the very property.
        Assert.Same(declaring, level);
        Assert.Same(declaring.Properties[c.Index], property);
        Assert.Same(specification!.Value.Level, level);
        Assert.Same(specification.Value.Property, property);
        // The duplicate refusal: the hand-written verdict, and the specification's count over the declaring level.
        Assert.Equal(c.Duplicated, duplicated);
        Assert.Equal(specification.Value.Duplicated, duplicated);
    }

    [Theory]
    [MemberData(nameof(CaseIds))]
    public void BothLookups_DeriveTheirResultsFromTheWalksSelection(string id)
    {
        var c = Cases[id]();
        var budget = EvaluationBudget.Create(null);
        var direct = DirectWithVerdict(c.Start, c.Name, budget, out var directDuplicated);
        var binding = Binding(c.Start, c.Name, budget);

        if (!Find(c.Start, c.Name, budget, out var level, out var property, out var duplicated))
        {
            Assert.Null(direct);
            Assert.Null(binding);
            Assert.False(directDuplicated);
            return;
        }

        Assert.NotNull(direct);
        Assert.NotNull(binding);

        // Both lookups carry the walk's duplicate refusal for their consumers, the case's verdict.
        Assert.Equal(c.Duplicated, duplicated);
        Assert.Equal(duplicated, directDuplicated);
        Assert.Equal(duplicated, binding.Duplicated);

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
        Property[] shared = [Prop("Y", 0), Prop("X", 1), Prop("Z", 2)];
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
        var x = Binding(start, "X", budget)!;
        Assert.Same(properties.Items[7], x.Binding);
        Assert.True(x.Duplicated);
        Assert.Equal(properties.Count, properties.Reads);
        Assert.NotNull(DirectWithVerdict(start, "Y", budget, out var yDuplicated));
        Assert.False(yDuplicated);
        Assert.Same(properties.Items[31], Binding(start, "Y", budget)!.Binding);
        Assert.NotNull(DirectWithVerdict(start, "X", budget, out var xDuplicated));
        Assert.True(xDuplicated);
        Assert.Null(Direct(start, "missing", budget));
        Assert.Null(Binding(start, "missing", budget));
        Assert.True(Find(start, "Z", budget, out _, out _, out var zDuplicated));
        Assert.False(zDuplicated);
        Assert.Equal(properties.Count, properties.Reads);
        Assert.Equal(0, budget.ConsumedSteps);
        Assert.Equal(0, budget.ConsumedStructuralWorkUnits);
        Assert.Equal(0, budget.CurrentDepth);

        Assert.NotNull(Direct(start, "X", EvaluationBudget.Create(null)));
        Assert.Equal(2 * properties.Count, properties.Reads);
    }

    // ── End to end: the refusal on every consumer, synchronously and asynchronously ─────────────

    private static Property Lib(int value, string name = "Lib") => new(name, Namespace(Prop("Lp", value, isPublic: true)));

    private static Property LibSub(int value)
        => new("Lib", Namespace(new Property("Sub", Namespace(Prop("Lp", value, isPublic: true)), IsPublic: true)));

    /// <summary>A reference alias <c>name = target</c> (a host-built alias is a transparent reference by default).</summary>
    private static Property Reference(string name, Expr target) => new(name, new Algorithm.Alias(null, [], [], target));

    /// <summary>
    /// The host pattern of the end-to-end scenarios: the root opens a block whose PRE-WIRED parent is
    /// <paramref name="inner"/> and outputs its <c>Run</c>, which opens <paramref name="opens"/> and outputs
    /// <paramref name="row"/>. No level of <paramref name="inner"/>'s chain is ever entered.
    /// </summary>
    private static Expr OpenedRun(ScopeCtx inner, Expr[] opens, Expr row)
    {
        var run = new Algorithm.User(null, [], opens, [], new OutputBundle([row]));
        var block = new Algorithm.User(inner, [], [], [new Property("Run", run, IsPublic: true)], OutputBundle.Empty);
        return new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.AlgorithmExpr(block)], [],
            new OutputBundle([R("Run")])));
    }

    /// <summary>
    /// <c>Mid = { members / 0 }</c> / <c>Mid.Leaf</c> (the mutation witnesses' program): the root's body is entered and
    /// admitted, <c>Mid</c>'s never is, since the dot route reads it through its structure, so <c>Leaf</c> looks its
    /// names up through a level that may declare one twice.
    /// </summary>
    private static Expr MidLeaf(params Property[] members)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [], [new Property("Mid", Body(N(0)) with { Properties = members })],
            new OutputBundle([new Expr.DotCall(R("Mid"), "Leaf", null)])));

    /// <summary>How a scenario places its two declarations of one name in one level.</summary>
    private delegate Property[] Placement(Property first, Property second);

    /// <summary>Both declarations, in order: the duplicate.</summary>
    private static readonly Placement Both = (first, second) => [first, second];

    /// <summary>The first declaration alone: what a silent FIRST selection would read.</summary>
    private static readonly Placement FirstOnly = (first, _) => [first];

    /// <summary>The second declaration alone: what a silent LAST selection would read.</summary>
    private static readonly Placement LastOnly = (_, second) => [second];

    /// <param name="Build">The host-built program over a placement of the scenario's two declarations of one name.</param>
    /// <param name="Value">The value of <see cref="Both"/> when the scenario is a control.</param>
    /// <param name="Duplicate">The name the refusal of <see cref="Both"/> names when it is refused.</param>
    /// <param name="First">The value of <see cref="FirstOnly"/>: a silent first selection.</param>
    /// <param name="Last">The value of <see cref="LastOnly"/>: a silent last selection.</param>
    private sealed record Scenario(Func<Placement, Expr> Build, int? Value = null, string? Duplicate = null, int? First = null, int? Last = null);

    private static readonly Dictionary<string, Func<Scenario>> Scenarios = new()
    {
        // The value route (LookupLexicalRaw's parent half, Lean `lookupLexicalPropertyRaw`).
        ["value-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Prop("X", 1), Prop("X", 2))), Prop("Y", 100)), [],
            Add(R("X"), R("Y"))), Duplicate: "X", First: 101, Last: 102),
        ["value-nearer-unique-shadows-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Prop("X", 1), Prop("X", 2))),
            Prop("Y", 100), Prop("X", 5)), [], Add(R("X"), R("Y"))), Value: 105),
        ["value-unrelated-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), [Prop("X", 1), .. place(Prop("W", 7), Prop("W", 8))]),
            Prop("Y", 100)), [], Add(R("X"), R("Y"))), Value: 101),
        ["value-mid-leaf-duplicate"] = () => new(place => MidLeaf([.. place(Prop("D", 1), Prop("D", 2)), new Property("Leaf", Body(R("D")))]),
            Duplicate: "D", First: 1, Last: 2),
        ["value-mid-leaf-unrelated-duplicate"] = () => new(place => MidLeaf([.. place(Prop("E", 1), Prop("E", 2)), Prop("D", 5),
            new Property("Leaf", Body(R("D")))]), Value: 5),

        // An open target's head (ResolveAlgForOpen's name arm, Lean `openTargetHeadDuplicate?` in `resolveOpen`).
        ["open-head-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Lib(10), Lib(20))), Prop("Y", 100)), [R("Lib")],
            Add(R("Lp"), R("Y"))), Duplicate: "Lib", First: 110, Last: 120),
        ["open-head-nearer-unique-shadows-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Lib(10), Lib(20))),
            Prop("Y", 100), Lib(1000)), [R("Lib")], Add(R("Lp"), R("Y"))), Value: 1100),
        ["open-head-unrelated-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), [Lib(10), .. place(Prop("W", 7), Prop("W", 8))]),
            Prop("Y", 100)), [R("Lib")], Add(R("Lp"), R("Y"))), Value: 110),
        ["open-dotted-head-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(LibSub(10), LibSub(20))), Prop("Y", 100)),
            [new Expr.DotCall(R("Lib"), "Sub", null)], Add(R("Lp"), R("Y"))), Duplicate: "Lib", First: 110, Last: 120),
        ["open-head-mid-leaf-duplicate"] = () => new(place => MidLeaf([.. place(Lib(1), Lib(2)),
            new Property("Leaf", new Algorithm.User(null, [], [R("Lib")], [], new OutputBundle([R("Lp")])))]),
            Duplicate: "Lib", First: 1, Last: 2),

        // A static reference's head in an open target's structure (OpenStructure, Lean `openStructure`).
        ["open-reference-head-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Lib(10), Lib(20))), Prop("Y", 100),
            Reference("A", R("Lib"))), [R("A")], Add(R("Lp"), R("Y"))), Duplicate: "Lib", First: 110, Last: 120),
        ["open-reference-dotted-head-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(LibSub(10), LibSub(20))),
            Prop("Y", 100), Reference("A", new Expr.DotCall(R("Lib"), "Sub", null))), [R("A")],
            Add(R("Lp"), R("Y"))), Duplicate: "Lib", First: 110, Last: 120),
        ["open-reference-head-unrelated-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), [Lib(10), .. place(Prop("W", 7), Prop("W", 8))]),
            Prop("Y", 100), Reference("A", R("Lib"))), [R("A")], Add(R("Lp"), R("Y"))), Value: 110),
        ["open-reference-chain-head-duplicate"] = () => new(place => OpenedRun(Level(Level(Prelude(), place(Lib(10), Lib(20))), Prop("Y", 100),
            Reference("A", R("B")), Reference("B", R("Lib"))), [R("A")], Add(R("Lp"), R("Y"))), Duplicate: "Lib", First: 110, Last: 120),
    };

    public static TheoryData<string, bool> ScenarioRoutes()
    {
        var routes = new TheoryData<string, bool>();
        foreach (var id in Scenarios.Keys)
        {
            routes.Add(id, false);
            routes.Add(id, true);
        }
        return routes;
    }

    /// <summary>
    /// A host-built chain's duplicate is refused with <see cref="EvalError.DuplicateProperty"/> naming the requested
    /// name on every consumer of the walk, by the synchronous and the asynchronous evaluator alike, and a nearer unique
    /// declaration or a duplicate of another name still selects. Each refused scenario also runs with only its first and
    /// only its last declaration, the two values a silent selection would give, which differ: the refusal is told apart
    /// from both.
    /// </summary>
    [Theory]
    [MemberData(nameof(ScenarioRoutes))]
    public async Task HostChain_DuplicateInTheNearestDeclaringLevel_IsRefusedOnEveryRoute(string id, bool asyncTwin)
    {
        // The async cache selects the twin for a host-built tree with no deferred modules.
        ValueTask<EvalResult<Result>> Run(Expr program) => asyncTwin
            ? Evaluator.RunAsync(program, new RunScopedAsyncZeroArgPropertyResultCache())
            : ValueTask.FromResult(Evaluator.Run(program));

        var route = asyncTwin ? "async" : "sync";
        var scenario = Scenarios[id]();
        if (scenario.Duplicate is not { } name)
        {
            var control = scenario.Build(Both);
            AssertValue(scenario.Value!.Value, await Run(control), route);
            return;
        }

        Assert.NotEqual(scenario.First!.Value, scenario.Last!.Value);
        foreach (var (placement, expected) in new[] { (FirstOnly, scenario.First.Value), (LastOnly, scenario.Last.Value) })
        {
            var selected = scenario.Build(placement);
            AssertValue(expected, await Run(selected), route);
        }

        var duplicated = scenario.Build(Both);
        AssertRefused(name, await Run(duplicated), route);
    }

    private static void AssertValue(int expected, EvalResult<Result> result, string route)
    {
        Assert.False(result.IsError, result.IsError ? $"{route}: {result.Error}" : null);
        Assert.Equal(new Result.Atom(expected), result.Value);
    }

    private static void AssertRefused(string name, EvalResult<Result> result, string route)
    {
        Assert.True(result.IsError, $"{route}: expected the duplicate refusal of '{name}', got {(result.IsError ? null : result.Value)}");
        var refusal = Assert.IsType<EvalError.DuplicateProperty>(result.Error.UnwrapContext());
        Assert.Equal(name, refusal.Name);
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
