using System.Reflection;
using KatLang.Evaluation;
using KatLang.Semantics;
using KatLang.TestInfrastructure;
using Xunit.Abstractions;

namespace KatLang.Tests;

/// <summary>
/// SHARED-DAG GUARANTEE for the pattern consumers beyond signature validation
/// (docs/design/language-rules/evaluator-and-hosting.md § Shared-DAG guarantee; sibling of
/// <see cref="SharedPatternDagValidationTests"/>): the front-end parameter-name sets, the open-provider
/// refusal for a capture-free signature, the lifting-recovery rewrite, contract comparison and the
/// library's <see cref="AstWalker"/> subclasses read a host-built pattern that holds the same
/// sub-pattern twice per level with work linear in its distinct nodes, and with the verdicts of the
/// equivalent tree. Open-provider admission (<see cref="Evaluator.RequiresArguments"/>) reads no
/// pattern at all: it counts the top-level patterns (MOD-04, Q-58). The refusal's quote of the names
/// keeps one name per capture occurrence, lazily and in declaration order, with work in the distinct
/// nodes plus the names it shows, whatever mix of shared capture-free and capture-bearing groups the
/// signature holds (<see cref="ParameterPattern.EnumerateCapturesSkippingBarrenNodes"/>). The
/// inferred-output report (X-07) is anchored at the first located inference, reading each visited
/// group's edges at most once, also when a host appends a member to a deferred body before it
/// materializes. For a tree every helper is exactly its per-occurrence twin.
/// </summary>
public class SharedPatternDagConsumerTests(ITestOutputHelper output)
{
    private const int Levels = 45;
    private const int BudgetLimit = 1_000_000;

    // Reads per distinct item edge (two per diamond level) a consumer may spend.
    private const int ReadsPerEdge = 16;

    // ── 1. Trees: every new helper is its per-occurrence twin ───────────────

    [Fact]
    public void OnTrees_TheExpandOnceHelpers_AreThePerOccurrenceOnes()
    {
        var random = new Random(20261110);
        for (var round = 0; round < 1000; round++)
        {
            var (dag, _) = RandomDag(random);
            var origin = new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance);
            var tree = dag.Select(pattern => CloneTree(pattern, origin)).ToArray();
            var context = $"round {round}: {string.Join(", ", tree.Select(static p => p.DisplayName))}";

            var flatten = ParameterPattern.FlattenCaptures(tree);
            Assert.True(flatten.SequenceEqual(ParameterPattern.CapturesExpandingSharedNodesOnce(tree), ReferenceEqualityComparer.Instance), context);
            Assert.True(ParameterPattern.CountCaptures(tree) == ParameterPattern.CountCapturesExpandingSharedNodesOnce(tree), context);
            Assert.True((flatten.Count > 0) == ParameterPattern.HasAnyCapture(tree), context);
            var user = new Algorithm.User(null, tree, [], [], [new Expr.Num(1)]);
            Assert.True((user.ParameterCount > 0) == user.HasAnyParameter, context);
            // Open admission counts top-level patterns, whatever they capture (MOD-04, Q-58).
            Assert.True((tree.Length > 0) == Evaluator.RequiresArguments(user), context);

            var recovered = ParameterPattern.KeepFirstCollectingCapturePerLevel(tree);
            Assert.Equal(OracleKeepFirst(tree), recovered.Select(static p => p.DisplayName));
            if (!ParameterPattern.HasMultipleCollectingCapturesAtAnyLevel(tree))
                Assert.Same(tree, recovered);

            var twin = dag.Select(pattern => CloneTree(pattern, origin)).ToArray();
            for (var index = 0; index < tree.Length; index++)
            {
                Assert.True(ParameterPattern.ContractComparer.Equals(tree[index], twin[index]), context);
                Assert.Equal(OracleContractHash(tree[index]), ParameterPattern.ContractComparer.GetHashCode(tree[index]));
                Assert.Equal(OracleContractHash(tree[index]), ParameterPattern.ContractComparer.GetHashCode(twin[index]));
            }
        }
    }

    // ── 2. Random DAGs against their cloned trees ───────────────────────────

    [Fact]
    public void RandomSmallDags_AgreeWithTheirClonedTrees()
    {
        var random = new Random(20261111);
        var sharedCases = 0;
        var unequalPairs = 0;
        for (var round = 0; round < 1000; round++)
        {
            var (dag, sharesNodes) = RandomDag(random);
            if (sharesNodes)
                sharedCases++;
            var origin = new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance);
            var tree = dag.Select(pattern => CloneTree(pattern, origin)).ToArray();
            var context = $"round {round}: {string.Join(", ", tree.Select(static p => p.DisplayName))}";

            // Name sets: the same names in first-occurrence order (CloneTree keeps declarations).
            Assert.True(FirstOccurrences(ParameterPattern.FlattenCaptures(tree))
                .SequenceEqual(FirstOccurrences(ParameterPattern.CapturesExpandingSharedNodesOnce(dag)), ReferenceEqualityComparer.Instance), context);
            Assert.True(ParameterPattern.HasAnyCapture(tree) == ParameterPattern.HasAnyCapture(dag), context);
            Assert.True(Evaluator.RequiresArguments(new Algorithm.User(null, tree, [], [], [new Expr.Num(1)]))
                == Evaluator.RequiresArguments(new Algorithm.User(null, dag, [], [], [new Expr.Num(1)])), context);

            // Recovery: the tree's recovered shape, sharing exactly where the input shared.
            var recoveredDag = ParameterPattern.KeepFirstCollectingCapturePerLevel(dag);
            Assert.Equal(OracleKeepFirst(tree), recoveredDag.Select(static p => p.DisplayName));
            AssertSharingMirrored(dag, recoveredDag, context);

            // Contract comparison: the tree's verdict and hash, for equal and unequal pairs.
            for (var index = 0; index < dag.Length; index++)
            {
                Assert.True(ParameterPattern.ContractComparer.Equals(dag[index], tree[index]), context);
                Assert.Equal(OracleContractHash(tree[index]), ParameterPattern.ContractComparer.GetHashCode(dag[index]));
                var other = dag[(index + 1) % dag.Length];
                var expected = OracleContractEquals(tree[index], CloneTree(other, origin));
                unequalPairs += expected ? 0 : 1;
                Assert.True(expected == ParameterPattern.ContractComparer.Equals(dag[index], other), context);
            }
        }

        output.WriteLine($"1000 cases, {sharedCases} with shared nodes, {unequalPairs} unequal contract pairs");
        Assert.True(sharedCases > 500);
        Assert.True(unequalPairs > 200);
    }

    [Fact]
    public void BarrenSkippingLazyWalk_IsTheFlattenOccurrenceForOccurrence_AtEveryPrefix()
    {
        // EnumerateCapturesSkippingBarrenNodes is FlattenCaptures — the same declarations by reference, in order,
        // duplicates included — on random DAGs and on their cloned trees, and a caller that stops after k captures
        // has received exactly the flatten's first k.
        var random = new Random(20261201);
        var sharedCases = 0;
        var repeatedOccurrences = 0;
        for (var round = 0; round < 1000; round++)
        {
            var (dag, sharesNodes) = RandomDag(random);
            sharedCases += sharesNodes ? 1 : 0;
            var origin = new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance);
            var tree = dag.Select(pattern => CloneTree(pattern, origin)).ToArray();
            var context = $"round {round}: {string.Join(", ", tree.Select(static p => p.DisplayName))}";
            var expected = ParameterPattern.FlattenCaptures(tree);
            repeatedOccurrences += expected.Count - expected.Distinct(ReferenceEqualityComparer.Instance).Count();
            foreach (var patterns in new IReadOnlyList<ParameterPattern>[] { dag, tree })
            {
                for (var taken = 0; taken <= expected.Count + 1; taken++)
                {
                    Assert.True(expected.Take(taken).SequenceEqual(
                        ParameterPattern.EnumerateCapturesSkippingBarrenNodes(patterns).Take(taken), ReferenceEqualityComparer.Instance), context);
                }
            }
        }

        output.WriteLine($"1000 cases, {sharedCases} with shared nodes, {repeatedOccurrences} repeated capture occurrences");
        Assert.True(sharedCases > 500);
        Assert.True(repeatedOccurrences > 500);
    }

    [Fact]
    public void BarrenSkippingLazyWalk_IsCallLocal_AndIterative()
    {
        // The memo of completed groups lives for one walk: the host fills a shared capture-free group, and all three
        // of its occurrences contribute on the next call.
        var items = new List<ParameterPattern> { new ListValueParameterPattern([]) };
        var shared = new ListValueParameterPattern(items);
        ParameterPattern[] patterns = [new SequenceValueParameterPattern([shared, shared]), shared];
        Assert.Empty(ParameterPattern.EnumerateCapturesSkippingBarrenNodes(patterns));
        items.Add(new CaptureParameterPattern("q"));
        Assert.Equal(["q", "q", "q"], ParameterPattern.EnumerateCapturesSkippingBarrenNodes(patterns).Select(static capture => capture.Name));
        items.RemoveAt(1);
        Assert.Empty(ParameterPattern.EnumerateCapturesSkippingBarrenNodes(patterns));

        // A host pattern far deeper than any structural gate admits is walked without recursion.
        ParameterPattern chain = new CaptureParameterPattern("deep");
        ParameterPattern empty = new ListValueParameterPattern([]);
        for (var level = 0; level < 200_000; level++)
            chain = new ListValueParameterPattern([empty, chain]);
        Assert.Equal("deep", Assert.Single(ParameterPattern.EnumerateCapturesSkippingBarrenNodes([chain, empty])).Name);
    }

    [Fact]
    public void AnyCaptureExpandingSharedNodesOnce_OffersTheListsCapturesInOrder_UntilTheFirstMatch()
    {
        // The short-circuiting search is CapturesExpandingSharedNodesOnce([pattern]).Any(match) without the list: the
        // same captures — the same declarations, in the same order, a shared node's once — offered up to and including the
        // first that matches, on random DAGs and on their cloned trees, for every name a capture has and for one none has.
        var random = new Random(20261124);
        var sharedCases = 0;
        var offeredFewer = 0;
        for (var round = 0; round < 1000; round++)
        {
            var (dag, sharesNodes) = RandomDag(random);
            sharedCases += sharesNodes ? 1 : 0;
            var origin = new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance);
            foreach (var pattern in dag.Concat(dag.Select(pattern => CloneTree(pattern, origin))))
            {
                var listed = ParameterPattern.CapturesExpandingSharedNodesOnce([pattern]);
                foreach (var name in Names.Append("none"))
                {
                    var context = $"round {round}: {pattern.DisplayName} searched for {name}";
                    var offered = new List<ParameterDeclaration>();
                    var found = ParameterPattern.AnyCaptureExpandingSharedNodesOnce(pattern, (Offered: offered, Name: name),
                        static (search, capture) =>
                        {
                            search.Offered.Add(capture);
                            return capture.Name == search.Name;
                        });
                    var decidedAt = listed.Select(static capture => capture.Name).ToList().IndexOf(name);
                    Assert.True(found == decidedAt >= 0, context);
                    Assert.True(listed.Take(decidedAt >= 0 ? decidedAt + 1 : listed.Count).SequenceEqual(offered, ReferenceEqualityComparer.Instance), context);
                    offeredFewer += offered.Count < listed.Count ? 1 : 0;
                }
            }
        }

        output.WriteLine($"1000 cases, {sharedCases} with shared nodes, {offeredFewer} searches decided before the last capture");
        Assert.True(sharedCases > 500);
        Assert.True(offeredFewer > 1000);
    }

    [Fact]
    public void AnyCaptureExpandingSharedNodesOnce_SkipsAGroupThatHoldsItself_AsTheListDoes()
    {
        // A host list may hold its own group, directly or below another group: the pattern itself counts as expanded, so
        // the search ends as the list does, with the same captures offered. The list counts its reads against a budget,
        // so a walk that re-entered the group would fail at once instead of growing without end.
        var items = new SelfReferencingItems(new PatternReadBudget(100)) { new CaptureParameterPattern("a") };
        var self = new ListValueParameterPattern(items);
        items.Add(self);
        items.Add(new SequenceValueParameterPattern([self, new CaptureParameterPattern("b")]));
        Assert.Equal(["a", "b"], ParameterPattern.CapturesExpandingSharedNodesOnce([self]).Select(static capture => capture.Name));
        var offered = new List<string>();
        Assert.False(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(self, offered, static (names, capture) =>
        {
            names.Add(capture.Name);
            return false;
        }));
        Assert.Equal(["a", "b"], offered);
        Assert.True(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(self, "b", static (name, capture) => capture.Name == name));

        // A capture leaf is its own one capture.
        var leaf = new CaptureParameterPattern("a");
        Assert.True(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(leaf, leaf.Parameter, static (expected, capture) => ReferenceEquals(expected, capture)));
        Assert.False(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(leaf, "b", static (name, capture) => capture.Name == name));
    }

    // ── 3. Diamonds: linear work at 45 and 90 levels ────────────────────────

    public static TheoryData<string> Kinds() => new() { "sequence", "list", "unpack" };

    [Theory]
    [MemberData(nameof(Kinds))]
    public void NameSets_OnASharedDiamond_AreTheTreeNames_AndLinear(string kind)
        => AssertLinear($"name sets/{kind}", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            ParameterPattern[] patterns = [Diamond(kind, Bottom("pair"), levels, budget), new CaptureParameterPattern("z")];
            Assert.Equal(["x", "y", "z"], ParameterPattern.CapturesExpandingSharedNodesOnce(patterns).Select(static c => c.Name).Distinct());
            Assert.Equal(3, ParameterPattern.CountCapturesExpandingSharedNodesOnce(patterns));
            return budget.Reads;
        });

    [Theory]
    [MemberData(nameof(Kinds))]
    public void AnyCaptureExpandingSharedNodesOnce_OnASharedDiamond_ReadsOnlyToTheDecidingCapture(string kind)
        => AssertLinear($"any capture/{kind}", levels =>
        {
            // x is the diamond's first capture and y its last distinct one. Deciding at x reads the first item of each
            // level on the way down; finding nothing also reads each level's second item, a node already searched, once.
            var budget = new PatternReadBudget(BudgetLimit);
            var diamond = Diamond(kind, Bottom("pair"), levels, budget);
            Assert.True(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(diamond, "x", static (name, capture) => capture.Name == name));
            Assert.Equal(levels, budget.Reads);

            budget.Reads = 0;
            var offered = new List<string>();
            Assert.False(ParameterPattern.AnyCaptureExpandingSharedNodesOnce(diamond, offered, static (names, capture) =>
            {
                names.Add(capture.Name);
                return false;
            }));
            Assert.Equal(["x", "y"], offered);
            Assert.Equal(2 * levels, budget.Reads);
            return budget.Reads;
        });

    [Theory]
    [MemberData(nameof(Kinds))]
    public void ColdTemplateNameCountAndOpenAdmission_StayLinearWithoutBuildingOccurrenceFacts(string kind)
    {
        foreach (var bottom in new[] { "pair", "empty" })
        {
            AssertLinear($"cold template/{kind}/{bottom}", levels =>
            {
                var budget = new PatternReadBudget(BudgetLimit);
                var template = ImplicitSignatureTemplate.Flat([Diamond(kind, Bottom(bottom), levels, budget)]);
                Assert.Equal(bottom == "pair" ? 2 : 0, ParameterPattern.CountCapturesExpandingSharedNodesOnce(template));
                Assert.Equal(bottom == "pair", ParameterPattern.HasAnyCapture(template));
                // The template's one pattern is an input with or without a name (MOD-04, Q-58), and
                // admission reads only the entry count: no pattern item.
                var readsBeforeAdmission = budget.Reads;
                Assert.True(Evaluator.RequiresArguments(new Algorithm.User(null, template, [], [], [new Expr.Num(1)])));
                Assert.Equal(readsBeforeAdmission, budget.Reads);
                Assert.Null(template.ComputedFacts);
                return budget.Reads;
            });
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void WarmTemplateNameCount_IsTheExpandOnceCount(string kind)
    {
        var template = ImplicitSignatureTemplate.Flat([Diamond(kind, Bottom("pair"), 4, new PatternReadBudget(BudgetLimit))]);
        // Occurrence facts remain per path by contract; a name-set charge must count its own walk.
        Assert.Equal(32, template.Facts.CaptureCount);
        Assert.Equal(2, ParameterPattern.CapturesExpandingSharedNodesOnce(template).Count);
        Assert.Equal(2, ParameterPattern.CountCapturesExpandingSharedNodesOnce(template));
    }

    [Fact]
    public void CompletedUniqueTemplateFacts_KeepTheConstantTimeShortcut()
    {
        var budget = new PatternReadBudget(BudgetLimit);
        var template = ImplicitSignatureTemplate.Flat([new ListValueParameterPattern(
            new BudgetedPatternItems<ParameterPattern>(new CaptureParameterPattern("x"), new CaptureParameterPattern("y"), budget))]);
        Assert.Equal(2, template.Facts.CaptureCount);
        budget.Reads = 0;
        Assert.Equal(2, ParameterPattern.CountCapturesExpandingSharedNodesOnce(template));
        Assert.True(ParameterPattern.HasAnyCapture(template));
        Assert.Equal(0, budget.Reads);
    }

    [Fact]
    public void RecoveryAndContractMemos_ObserveHostMutationsBetweenCalls()
    {
        var items = new List<ParameterPattern>
        {
            new CaptureParameterPattern("a", Kind: ParameterKind.Collecting),
            new CaptureParameterPattern("b", Kind: ParameterKind.Collecting),
        };
        ParameterPattern[] patterns = [new ListValueParameterPattern(items)];
        var twin = CloneTree(patterns[0], new(ReferenceEqualityComparer.Instance));
        Assert.True(ParameterPattern.ContractComparer.Equals(patterns[0], twin));
        Assert.Equal(OracleContractHash(twin), ParameterPattern.ContractComparer.GetHashCode(patterns[0]));
        var recovered = Assert.Single(ParameterPattern.KeepFirstCollectingCapturePerLevel(patterns));
        Assert.Equal(ParameterKind.Normal, ((CaptureParameterPattern)ParameterPattern.StructuralItems(recovered)![1]).Kind);
        Assert.Equal(ParameterKind.Collecting, ((CaptureParameterPattern)items[1]).Kind);

        items[1] = new CaptureParameterPattern("c");
        Assert.False(ParameterPattern.ContractComparer.Equals(patterns[0], twin));
        Assert.Equal(OracleContractHash(patterns[0]), ParameterPattern.ContractComparer.GetHashCode(patterns[0]));
        Assert.Same(patterns, ParameterPattern.KeepFirstCollectingCapturePerLevel(patterns));
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void CompletedParameterNameSet_OnASharedSignature_IsTheTreeSet_AndLinear(string kind)
    {
        var expected = CompletedNames(Tree(kind, Bottom("pair"), 4));
        Assert.Equal(["x", "y"], expected);
        AssertLinear($"completed names/{kind}", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, CompletedNames(Diamond(kind, Bottom("pair"), levels, budget)));
            return budget.Reads;
        });

        static string[] CompletedNames(ParameterPattern signature)
        {
            // Publish a completed pass view directly: detection's separate occurrence-list
            // consumer must not prevent this regression from reaching CompleteLookups.
            var raw = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
            var operation = new StaticStructureOperation(raw, new StaticQueryLimits(100_000, 64, 100_000, 1_000_000, 1_000_000),
                prelude: new Algorithm.User(null, [], [], [], []));
            var resolved = raw with { ParameterPatterns = [signature] };
            operation.Publish(operation.Root, StaticPublicationStage.Detected, raw);
            operation.Publish(operation.Root, StaticPublicationStage.Resolved, resolved);
            operation.CompleteLookups(resolved);
            var facts = resolved.CompletedStructure!.Facts.Facts(operation.Root)!;
            Assert.Same(resolved, facts.Body);
            return facts.Parameters.Order(StringComparer.Ordinal).ToArray();
        }
    }

    [Fact]
    public void BranchNameSets_InLiveAndMaterializedContexts_AreTheTreeSet_AndLinear()
    {
        var expected = Names(HeadTree(4));
        Assert.Equal(["x", "y", "x", "y"], expected);
        AssertLinear("live and materialized branch names", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, Names(HeadDiamond(levels, budget)));
            return budget.Reads;
        });

        static string[] Names(Pattern head)
        {
            var limits = new StaticQueryLimits(100_000, 64, 100_000, 1_000_000, 1_000_000);
            var root = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
            var body = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
            var queries = new StaticStructureQueries(root, limits, prelude: new Algorithm.User(null, [], [], [], []), phase: StaticAstPhase.Resolved);
            var live = queries.BranchBodyIn(queries.Root, body, head);
            var materialization = new StaticStructureQueries(queries.Freeze(), limits, StaticAstPhase.Resolved);
            var loaded = materialization.MaterializedBranchIn(queries.Root, body, head);
            return [.. queries.WrittenParametersOf(live).Order(StringComparer.Ordinal),
                .. materialization.WrittenParametersOf(loaded).Order(StringComparer.Ordinal)];
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void OpenAdmission_OnASharedDiamond_IsTheTreeVerdict_AndReadsNoPattern(string kind)
    {
        foreach (var bottom in new[] { "x", "empty" })
        {
            // The callee's one top-level pattern is one input whether or not it captures a name
            // (MOD-04, Q-58), so the tree and the DAG are refused alike. Capture detection still
            // tells the two bottoms apart, linearly in the DAG's distinct nodes.
            var captures = bottom == "x";
            Assert.True(Evaluator.RequiresArguments(Callee(Tree(kind, Bottom(bottom), 4))));
            AssertLinear($"open admission/{kind}/{bottom}", levels =>
            {
                var budget = new PatternReadBudget(BudgetLimit);
                var dag = Diamond(kind, Bottom(bottom), levels, budget);
                Assert.True(Evaluator.RequiresArguments(Callee(dag)));
                Assert.Equal(0, budget.Reads);
                Assert.Equal(captures, ParameterPattern.HasAnyCapture([dag]));
                return budget.Reads;
            });
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void LiftingRecovery_OnASharedDiamond_KeepsTheTreeShapeAndTheSharing_AndLinear(string kind)
    {
        var tree = Tree(kind, Bottom("collectors"), 3);
        var expected = OracleKeepFirst([tree]);
        var small = ParameterPattern.KeepFirstCollectingCapturePerLevel([Diamond(kind, Bottom("collectors"), 3, new PatternReadBudget(BudgetLimit))]);
        Assert.Equal(expected, small.Select(static p => p.DisplayName));

        AssertLinear($"recovery/{kind}", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            var recovered = Assert.Single(ParameterPattern.KeepFirstCollectingCapturePerLevel([Diamond(kind, Bottom("collectors"), levels, budget)]));
            var reads = budget.Reads;
            // Each recovered level shares one recovered child, down to the recovered bottom.
            var node = recovered;
            for (var level = 0; level < levels; level++)
            {
                var items = ParameterPattern.StructuralItems(node)!;
                Assert.Same(items[0], items[1]);
                node = items[0];
            }

            var bottom = ParameterPattern.StructuralItems(node)!;
            Assert.Equal(ParameterKind.Collecting, ((CaptureParameterPattern)bottom[0]).Kind);
            Assert.Equal(ParameterKind.Normal, ((CaptureParameterPattern)bottom[1]).Kind);
            return reads;
        });
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void ContractComparison_OnSharedDiamonds_IsTheTreeVerdict_AndLinear(string kind)
    {
        var treeHash = OracleContractHash(Tree(kind, Bottom("pair"), 4));
        Assert.Equal(treeHash, ParameterPattern.ContractComparer.GetHashCode(Diamond(kind, Bottom("pair"), 4, new PatternReadBudget(BudgetLimit))));

        AssertLinear($"contract/{kind}", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            var left = Diamond(kind, Bottom("pair"), levels, budget);
            var right = Diamond(kind, Bottom("pair"), levels, budget);
            var different = Diamond(kind, Bottom("collectors"), levels, budget);
            Assert.True(ParameterPattern.ContractComparer.Equals(left, right));
            Assert.False(ParameterPattern.ContractComparer.Equals(left, different));
            Assert.Equal(ParameterPattern.ContractComparer.GetHashCode(left), ParameterPattern.ContractComparer.GetHashCode(right));
            var set = new HashSet<ParameterPattern>(ParameterPattern.ContractComparer) { left };
            Assert.False(set.Add(right));
            Assert.True(set.Add(different));
            return budget.Reads;
        });
    }

    // ── 4. Public routes ────────────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(Kinds))]
    public void OpenOfASharedSignature_IsTheTreeOutcome_WithBoundedReads(string kind)
    {
        var expected = Outcome(Evaluator.Run(OpenRoot(Tree(kind, Bottom("x"), 4))));
        Assert.StartsWith("IllegalInOpen", expected);
        Assert.Contains("open providers must have an empty effective parameter list", expected);

        var budget = new PatternReadBudget(BudgetLimit);
        var actual = Outcome(Evaluator.Run(OpenRoot(Diamond(kind, Bottom("x"), Levels, budget))));
        output.WriteLine($"{kind}: open reads = {budget.Reads}");
        // The message quotes a bounded prefix of the per-occurrence names: x, x, …
        Assert.StartsWith("IllegalInOpen", actual);
        Assert.Contains("open providers must have an empty effective parameter list (found: x, x", actual);
        Assert.InRange(budget.Reads, 1, ReadsPerEdge * 2 * Levels);
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void OpenOfASharedCaptureFreeSignature_IsRefusedWithoutAName_AndLinear(string kind)
    {
        // A pattern that binds no name is still an input (MOD-04, Q-58): the tree and the DAG are refused alike,
        // and the reason quotes nothing. The formatter visits each capture-free group once.
        var expected = Outcome(Evaluator.Run(OpenRoot(Tree(kind, Bottom("empty"), 4))));
        Assert.StartsWith("IllegalInOpen", expected);
        Assert.Contains("'F' cannot be opened because open providers must have an empty effective parameter list.", expected);
        Assert.DoesNotContain("(found:", expected);

        AssertLinear($"capture-free open/{kind}", levels =>
        {
            var budget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, Outcome(Evaluator.Run(OpenRoot(Diamond(kind, Bottom("empty"), levels, budget)))));
            return budget.Reads;
        });
    }

    // ── 4a. The refusal's quote: distinct nodes plus the names it shows ─────

    // The signatures a refused provider `F` can have, by what its quote must keep: no name at all, a shared
    // capture-free group before, after, inside or between names (mixed), names only, and a shared
    // capture-bearing group whose names repeat per occurrence (alone or after a capture-free group).
    private static readonly string[] QuoteShapes =
        ["zero-name", "barren first", "barren last", "barren in a group", "barren between names", "fully named", "repeated", "barren then repeated"];

    public static TheoryData<string, string> QuoteCases()
    {
        var data = new TheoryData<string, string>();
        foreach (var kind in KindNames)
        foreach (var shape in QuoteShapes)
            data.Add(kind, shape);
        return data;
    }

    // The quote shown for the 9-level tree twin, the size where the repeated shapes are truncated.
    private static string ExpectedQuote(string shape) => shape switch
    {
        "zero-name" => "",
        "barren first" or "barren last" or "barren in a group" => "x",
        "barren between names" => "a, b",
        "fully named" => "a, b, c",
        // 171 names fit the 512-unit bound; the 172nd one's separator is cut to its first character.
        "repeated" => string.Join(", ", Enumerable.Repeat("x", 171)) + "," + ExprNameRenderer.TruncationMarker,
        _ => string.Join(", ", Enumerable.Range(0, 171).Select(static index => index % 2 == 0 ? "x" : "y")) + "," + ExprNameRenderer.TruncationMarker,
    };

    // Reads of the two instrumented item edges per diamond level. An empty diamond is fully visited.
    // A diamond of names needs its first edge at every level, then just enough second edges to fill
    // the quote by replay. A pair at the bottom needs one fewer doubling than a single name.
    private static (int PerLevel, int Constant) QuoteReads(string shape) => shape switch
    {
        "fully named" => (0, 0),
        "repeated" => (1, 8),
        "barren then repeated" => (3, 7),
        _ => (2, 0),
    };

    private static ParameterPattern[] QuoteSignature(string kind, string shape, Func<string, ParameterPattern> group) => shape switch
    {
        "zero-name" => [group("empty")],
        "barren first" => [group("empty"), new CaptureParameterPattern("x")],
        "barren last" => [new CaptureParameterPattern("x"), group("empty")],
        "barren in a group" => [Structural(kind, [group("empty"), new CaptureParameterPattern("x")])],
        "barren between names" => [new CaptureParameterPattern("a"), group("empty"), new CaptureParameterPattern("b")],
        "fully named" => [new CaptureParameterPattern("a"), new CaptureParameterPattern("b"), new CaptureParameterPattern("c")],
        "repeated" => [group("x")],
        _ => [group("empty"), group("pair")],
    };

    private static string RefusalReason(string quote)
        => $"'F' cannot be opened because open providers must have an empty effective parameter list{(quote.Length == 0 ? "" : $" (found: {quote})")}.";

    [Theory]
    [MemberData(nameof(QuoteCases))]
    public async Task RefusalQuote_OfASharedSignature_IsTheTreeQuote_WithWorkInDistinctNodesPlusTheNamesShown(string kind, string shape)
    {
        // The small tree-equivalent control: the same shape with a fresh node per occurrence, at a size that still
        // shows the repeated shapes truncated. Its quote is the expected one on every entry point.
        var expected = RefusalReason(ExpectedQuote(shape));
        var tree = QuoteSignature(kind, shape, bottom => Tree(kind, Bottom(bottom), 9));
        Assert.Equal(expected, EvaluatorRefusal(Evaluator.Run(OpenRoot(tree))));
        Assert.Equal(expected, EvaluatorRefusal(await Evaluator.RunAsync(OpenRoot(tree))));
        Assert.Equal(expected, ValidatorRefusal(tree));
        Assert.Equal(expected, Evaluator.FormatOpenTargetRequiresArguments("F", Callee(tree)));

        // Each visited item edge is read once. The repeated cases stop partway through their diamonds.
        var (perLevel, constant) = QuoteReads(shape);
        var diamonds = 0;
        _ = QuoteSignature(kind, shape, bottom =>
        {
            diamonds++;
            return Bottom(bottom);
        });
        var namesShown = ExpectedQuote(shape).Length == 0 ? 0 : ExpectedQuote(shape).Split(", ").Length;
        Assert.InRange(perLevel, 0, 2 * diamonds);
        Assert.InRange(constant, 0, namesShown);
        foreach (var levels in new[] { 9, Levels, 2 * Levels })
        {
            // The quote alone, as the evaluator and the front end build it: exact reads at every size.
            foreach (var sourceBacked in new[] { false, true })
            {
                var budget = new PatternReadBudget(BudgetLimit);
                var provider = Callee(QuoteSignature(kind, shape, bottom => Diamond(kind, Bottom(bottom), levels, budget)));
                Assert.Equal(expected, Evaluator.FormatOpenTargetRequiresArguments("F", provider, sourceBacked));
                Assert.Equal(perLevel * levels + constant, budget.Reads);
            }

            // The ordinary diagnostic entry points: the evaluator's own open resolution on both routes and the
            // front end's open-provider validation. Each reads a distinct item edge a bounded number of times.
            var runBudget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, EvaluatorRefusal(Evaluator.Run(OpenRoot(QuoteSignature(kind, shape, bottom => Diamond(kind, Bottom(bottom), levels, runBudget))))));
            var asyncBudget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, EvaluatorRefusal(await Evaluator.RunAsync(OpenRoot(QuoteSignature(kind, shape, bottom => Diamond(kind, Bottom(bottom), levels, asyncBudget))))));
            var validatorBudget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(expected, ValidatorRefusal(QuoteSignature(kind, shape, bottom => Diamond(kind, Bottom(bottom), levels, validatorBudget))));
            output.WriteLine($"{kind}/{shape}: {levels} levels, quote reads = {perLevel * levels + constant}, "
                + $"Run reads = {runBudget.Reads}, RunAsync reads = {asyncBudget.Reads}, validator reads = {validatorBudget.Reads}");
            foreach (var reads in new[] { runBudget.Reads, asyncBudget.Reads, validatorBudget.Reads })
                Assert.InRange(reads, perLevel * levels + constant, ReadsPerEdge * 2 * levels * diamonds + constant);
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void RefusalQuote_OfAWrittenSharedSignature_SkipsSpanlessCapturesOnlyInTheFrontEnd(string kind)
    {
        // A written list's one spanless capture is the parser's recovery binder, which the front end never names;
        // the evaluator, and the front end for an inferred list, name every capture. The filter reads only the
        // declarations the quote examines, so the walk and its reads are the same either way.
        static ParameterPattern Located(string name, int column)
            => new CaptureParameterPattern(new ParameterDeclaration(name) { Span = new SourceSpan(2, column, 2, column + 1) });
        ParameterPattern[] Signature(ParameterPattern barren)
            => [Located("a", 3), barren, new CaptureParameterPattern("hidden"), Located("b", 9)];

        var tree = Signature(Tree(kind, Bottom("empty"), 4));
        Assert.Equal(RefusalReason("a, b"), ValidatorRefusal(tree, explicitList: true));
        Assert.Equal(RefusalReason("a, hidden, b"), ValidatorRefusal(tree, explicitList: false));
        Assert.Equal(RefusalReason("a, hidden, b"), EvaluatorRefusal(Evaluator.Run(OpenRoot(tree))));

        foreach (var levels in new[] { Levels, 2 * Levels })
        {
            foreach (var (sourceBacked, explicitList, quote) in new[] { (true, true, "a, b"), (true, false, "a, hidden, b"), (false, true, "a, hidden, b") })
            {
                var budget = new PatternReadBudget(BudgetLimit);
                var provider = new Algorithm.User(null, Signature(Diamond(kind, Bottom("empty"), levels, budget)), [], [], [new Expr.Num(1)])
                {
                    HasExplicitParameterList = explicitList,
                };
                Assert.Equal(RefusalReason(quote), Evaluator.FormatOpenTargetRequiresArguments("F", provider, sourceBacked));
                // Each level of the intervening empty group contributes two item reads.
                Assert.Equal(2 * levels, budget.Reads);
            }

            var validatorBudget = new PatternReadBudget(BudgetLimit);
            Assert.Equal(RefusalReason("a, b"), ValidatorRefusal(Signature(Diamond(kind, Bottom("empty"), levels, validatorBudget)), explicitList: true));
            Assert.InRange(validatorBudget.Reads, 2 * levels, ReadsPerEdge * 2 * levels);
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void RefusalQuote_ReadsAWideGroupOnlyUpToTheNamesItShows(string kind)
    {
        // The first name is inside the wide group. A preliminary search for that name must also
        // respect the prefix consumed by the quote: x and p0 through p103 (cut inside p103).
        var wideBudget = new PatternReadBudget(BudgetLimit);
        var wide = new SelfReferencingItems(wideBudget) { new CaptureParameterPattern("x") };
        for (var index = 0; index < 100_000; index++)
            wide.Add(new CaptureParameterPattern($"p{index}"));
        var quote = "x, " + string.Join(", ", Enumerable.Range(0, 103).Select(static index => $"p{index}")) + ", p" + ExprNameRenderer.TruncationMarker;
        foreach (var levels in new[] { Levels, 2 * Levels })
        {
            wideBudget.Reads = 0;
            var budget = new PatternReadBudget(BudgetLimit);
            ParameterPattern[] signature = [Diamond(kind, Bottom("empty"), levels, budget), Structural(kind, wide)];
            Assert.Equal(RefusalReason(quote), Evaluator.FormatOpenTargetRequiresArguments("F", Callee(signature)));
            Assert.Equal(105, wideBudget.Reads);
            Assert.Equal(2 * levels, budget.Reads);
        }
    }

    [Fact]
    public void RefusalQuote_ReusesCompletedEmptyTemplateFacts()
    {
        var budget = new PatternReadBudget(BudgetLimit);
        var template = ImplicitSignatureTemplate.Flat([Diamond("list", Bottom("empty"), 4, budget)]);
        var provider = new Algorithm.User(null, template, [], [], [new Expr.Num(1)]);
        Assert.Equal(RefusalReason(""), Evaluator.FormatOpenTargetRequiresArguments("F", provider));
        Assert.Equal(8, budget.Reads);
        Assert.Null(template.ComputedFacts);

        Assert.Equal(0, template.Facts.CaptureCount);
        budget.Reads = 0;
        Assert.Equal(RefusalReason(""), Evaluator.FormatOpenTargetRequiresArguments("F", provider));
        Assert.Equal(0, budget.Reads);
    }

    [Fact]
    public void RefusalQuote_AppliesTheDeclarationLimitBeforeFilteringRecoveryBinders()
    {
        var visible = new CaptureParameterPattern(new ParameterDeclaration("visible") { Span = new SourceSpan(2, 3, 2, 10) });
        foreach (var levels in new[] { 9, 10 })
        {
            var budget = new PatternReadBudget(BudgetLimit);
            var hidden = Diamond("list", new CaptureParameterPattern("hidden"), levels, budget);
            var provider = Callee([visible, hidden, visible]) with { HasExplicitParameterList = true };
            Assert.Equal(RefusalReason("visible"), Evaluator.FormatOpenTargetRequiresArguments("F", provider, sourceBacked: true));
            // After the first visible name, 511 spanless occurrences fill the 512-declaration allowance.
            Assert.Equal(levels + 9, budget.Reads);
        }
    }

    [Theory]
    [InlineData("sequence")]
    [InlineData("list")]
    public async Task RefusalQuote_OfAHostEditedDeferredSignature_IsBoundedOnTheAsyncRunRoute(string kind)
    {
        // A deferred branch keeps its raw body's public pattern memberships until a selection materializes it
        // (SharedSignatureDagEndToEndTests), so a host can give the branch's `G` a mixed shared signature before the
        // materialization's front end refuses `open R`, a reference to `G`: the ordinary front-end route of a host-built
        // signature. The branch opens `G` through `R`, a reference the branch writes, because that verdict waits for the
        // selection (MOD-10 § What waits); `open G` itself is refused before selection since the owner decision of
        // 2026-12-14 (option (c)), as no module can change it, and a refused parse leaves the host nothing to edit.
        const string source = "F(0) = 0\nF(n) = { open 'https://katlang.org/shared-dag-probe', R\nR = G\nG([x, x]) = 1\n7 }\nF(1)";
        foreach (var levels in new[] { Levels, 2 * Levels })
        {
            var downloads = 0;
            var parsed = await SourceProvenance.ParseValidAsync(source, new RunOptions
            {
                DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult("public ModuleValue = 1"); },
            });
            var family = Assert.IsType<Algorithm.Conditional>(parsed.Root.Properties.Single(static p => p.Name == "F").Value);
            var provider = Assert.IsType<Algorithm.User>(family.Branches[1].Body.Properties.Single(static p => p.Name == "G").Value);
            var group = Assert.IsType<ListValueParameterPattern>(Assert.Single(provider.ParameterPatterns));
            var items = Assert.IsAssignableFrom<IList<ParameterPattern>>(group.Items);
            var budget = new PatternReadBudget(BudgetLimit);
            // The written `x` stays second: `G([⟨shared capture-free group⟩, x])`.
            items[0] = Diamond(kind, Bottom("empty"), levels, budget);

            var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
            Assert.Equal(1, downloads);
            Assert.True(result.IsError);
            var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(Unwrap(result.Error));
            var refusal = Assert.Single(failure.Diagnostics);
            Assert.Equal(DiagnosticCode.IllegalInOpen, refusal.Code);
            Assert.Equal("'R' cannot be opened because open providers must have an empty effective parameter list (found: x).", refusal.Message);
            // The written target `R` of the open list on line 2.
            Assert.Equal(new SourceSpan(2, 55, 2, 56), refusal.Span);
            output.WriteLine($"deferred/{kind}: {levels} levels, reads = {budget.Reads}");
            // The quote alone reads both items of each level once.
            Assert.InRange(budget.Reads, 2 * levels, 2 * ReadsPerEdge * 2 * levels);
        }
    }

    /// <summary>
    /// Small source-written signatures: the front end, both engine routes and the evaluator's own open resolution of
    /// the unelaborated tree quote the same names, one per capture occurrence in declaration order, and no name for
    /// an input that binds none.
    /// </summary>
    [Theory]
    [InlineData("F([])", "")]
    [InlineData("F([], x)", "x")]
    [InlineData("F(x, ())", "x")]
    [InlineData("F(a, [], b)", "a, b")]
    [InlineData("F([], (a, []), *rest)", "a, rest")]
    [InlineData("F(a, b, c)", "a, b, c")]
    [InlineData("F(x, (x, y))", "x, x, y")]
    public async Task RefusalQuote_OfASmallSourceWrittenSignature_NamesEachOccurrenceInDeclarationOrder(string head, string quote)
    {
        var reason = RefusalReason(quote);
        var target = new SourceSpan(1, 6, 1, 7);
        var source = $"open F\n{head} = {{ public X = 7\n         0 }}\nX";

        var diagnostic = Assert.Single(SourceProvenance.ExpectFrontEndError(source));
        Assert.Equal(DiagnosticCode.IllegalInOpen, diagnostic.Code);
        Assert.Equal(reason, diagnostic.Message);
        Assert.Equal(target, diagnostic.Span);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal(KatLangErrorCode.IllegalInOpen, error.Code);
            Assert.Equal(reason, error.Message);
            Assert.Equal(target, error.Span);
        }

        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseSyntaxValidRoot(source)));
        Assert.True(result.IsError);
        var refusal = Assert.IsType<EvalError.IllegalInOpen>(Unwrap(result.Error));
        Assert.Equal(reason, refusal.Reason);
        Assert.Equal(target, refusal.Span);
    }

    [Fact]
    public void RefusalQuote_OfAWrittenMixedSignature_NeverNamesTheRecoveryBinder()
    {
        // `*` alone is a malformed item: the parser reports it and binds a spanless recovery binder in its place,
        // which the front end's quote skips while it keeps the names around it.
        var parsed = SourceProvenance.ParseAllowingDiagnostics("open F\nF([], a, *, ()) = a\n1");
        Assert.Contains(parsed.Diagnostics, static diagnostic => diagnostic.Code == DiagnosticCode.InvalidCollectMarker);
        var refusal = Assert.Single(parsed.Diagnostics, static diagnostic => diagnostic.Code == DiagnosticCode.IllegalInOpen);
        Assert.Equal(RefusalReason("a"), refusal.Message);
    }

    // The innermost evaluator error of a run that must refuse the open: its reason.
    private static string EvaluatorRefusal(EvalResult<Result> result)
    {
        Assert.True(result.IsError);
        var refusal = Assert.IsType<EvalError.IllegalInOpen>(Unwrap(result.Error));
        Assert.Null(refusal.Span);
        return refusal.Reason;
    }

    // The front end's one diagnostic for `open F` written at a source position, `F` declared with this signature.
    private static string ValidatorRefusal(ParameterPattern[] signature, bool explicitList = false)
    {
        var target = new SourceSpan(1, 6, 1, 7);
        var provider = Callee(signature) with { HasExplicitParameterList = explicitList };
        var root = new Algorithm.User(null, [], [new Expr.Resolve("F") { Span = target }], [new Property("F", provider)], [new Expr.Num(7)]);
        var diagnostics = new DiagnosticBag();
        OpenProviderValidator.Validate(root, diagnostics, hostOperations: null);
        var diagnostic = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.IllegalInOpen, DiagnosticSeverity.Error, target), (diagnostic.Code, diagnostic.Severity, diagnostic.Span));
        return diagnostic.Message;
    }

    // ── 4b. The inferred-output anchor: the first inferred name, each node expanded once ──

    // The signatures of an inferring, output-less `H` (X-07) whose report is positioned at its first inferred name,
    // searched in the patterns name resolution established: after a shared capture-free group (alone, inside a group,
    // or eight top-level references to one node), after a shared group of names no promotion inferred, nowhere (the
    // definition anchors), before the shared group, or only inside a group that forwarding appended.
    private static readonly string[] AnchorShapes =
    [
        "barren then inferred", "barren in a group then inferred", "repeated barren then inferred",
        "uninferred names then inferred", "barren only", "inferred then barren", "forwarded inference",
    ];

    public static TheoryData<string, string> AnchorCases()
    {
        var data = new TheoryData<string, string>();
        foreach (var kind in KindNames)
        foreach (var shape in AnchorShapes)
            data.Add(kind, shape);
        return data;
    }

    // `group(bottom)` builds one group per call; the DAG answers "repeated" with one node every time.
    private static ParameterPattern[] AnchorSignature(string kind, string shape, CaptureParameterPattern inferred, Func<string, ParameterPattern> group)
        => shape switch
        {
            "barren then inferred" => [group("empty"), inferred],
            "barren in a group then inferred" => [Structural(kind, [group("empty"), inferred])],
            "repeated barren then inferred" => [.. Enumerable.Range(0, 8).Select(_ => group("repeated")), inferred],
            "uninferred names then inferred" => [group("pair"), inferred],
            "barren only" => [group("empty")],
            "inferred then barren" => [inferred, group("empty")],
            "forwarded inference" => [new CaptureParameterPattern("local"), Structural(kind, [group("empty"), inferred])],
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };

    private static readonly SourceSpan AnchorDefinition = new(3, 1, 3, 2);

    // `x` as parameter detection infers it from the deconstruction of `H = { a, b = x, 1 ⏎ a }`: its promotion is at 1:14.
    private static CaptureParameterPattern InferredCapture()
    {
        var h = Assert.IsType<Algorithm.User>(SourceProvenance.ParseValid("H = { a, b = x, 1\n  a }\n5").Root.Properties.Single(static p => p.Name == "H").Value);
        var capture = Assert.IsType<CaptureParameterPattern>(Assert.Single(h.ParameterPatterns));
        Assert.Equal(new SourceSpan(1, 14, 1, 15), capture.InferredProvenance?.Span);
        return capture;
    }

    // The front end's one report for an inferring, output-less `H` declared at AnchorDefinition with this signature,
    // of which forwarding appended everything from `forwardingStart` on.
    private static Diagnostic InferredOutputReport(ParameterPattern[] signature, int? forwardingStart)
    {
        var h = new Algorithm.User(null, signature, [], [new Property("V", new Algorithm.User(null, [], [], [], [new Expr.Num(1)]))], [])
        {
            ForwardingParameterStart = forwardingStart,
        };
        var root = new Algorithm.User(null, [], [], [new Property("H", h) { DeclarationSpans = [AnchorDefinition] }], [new Expr.Num(5)]);
        var diagnostics = new DiagnosticBag();
        InferredParameterOutputValidator.ValidateProgram(root, diagnostics);
        var report = Assert.Single(diagnostics);
        Assert.Equal((DiagnosticCode.ExplicitParametersRequireOutput, DiagnosticSeverity.Error), (report.Code, report.Severity));
        return report;
    }

    [Theory]
    [MemberData(nameof(AnchorCases))]
    public void InferredOutputAnchor_OfASharedSignature_IsTheTreeAnchor_AndReadsEachDistinctEdgeOnce(string kind, string shape)
    {
        // The small tree-equivalent control: a fresh node per occurrence, at the size of the first DAG below.
        var inferred = InferredCapture();
        int? forwardingStart = shape == "forwarded inference" ? 1 : null;
        var tree = InferredOutputReport(AnchorSignature(kind, shape, inferred, bottom => Tree(kind, Bottom(bottom == "repeated" ? "empty" : bottom), 9)), forwardingStart);
        Assert.Equal(shape is "barren only" or "forwarded inference" ? AnchorDefinition : inferred.InferredProvenance!.Span, tree.Span);

        foreach (var levels in new[] { 9, Levels, 2 * Levels })
        {
            var budget = new PatternReadBudget(BudgetLimit);
            ParameterPattern? repeated = null;
            var signature = AnchorSignature(kind, shape, inferred, bottom => bottom == "repeated"
                ? repeated ??= Diamond(kind, Bottom("empty"), levels, budget)
                : Diamond(kind, Bottom(bottom), levels, budget));
            // The message names a bounded prefix of the signature. Its reads are measured alone and subtracted, which
            // leaves the anchor search: the validator's own walk reads no pattern.
            _ = AlgorithmValidation.InferredParametersRequireOutputMessage(signature);
            var messageReads = budget.Reads;
            budget.Reads = 0;
            var report = InferredOutputReport(signature, forwardingStart);
            var anchorReads = budget.Reads - messageReads;
            output.WriteLine($"{kind}/{shape}: {levels} levels, anchor reads = {anchorReads}, message reads = {messageReads}");
            Assert.Equal(tree.Span, report.Span);
            if (levels == 9)
                Assert.Equal(tree.Message, report.Message);

            // Each distinct item edge of the searched patterns is read once (two per diamond level), never once per
            // path, wherever the first inferred name stands. A group that forwarding appended is never searched.
            Assert.Equal(shape is "forwarded inference" or "inferred then barren" ? 0 : 2 * levels, anchorReads);
        }
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void InferredOutputAnchor_StopsAtTheFirstLocatedCaptureInAWideGroup(string kind)
    {
        var first = InferredCapture();
        var later = new CaptureParameterPattern(first.Name)
        {
            InferredProvenance = new(first.Name, new SourceSpan(2, 1, 2, 2), suggestion: null),
        };
        var budget = new PatternReadBudget(BudgetLimit);
        var items = new SelfReferencingItems(budget) { first };
        for (var index = 0; index < 1024; index++)
            items.Add(later);
        ParameterPattern[] signature = [Structural(kind, items)];
        _ = AlgorithmValidation.InferredParametersRequireOutputMessage(signature);
        var messageReads = budget.Reads;
        budget.Reads = 0;
        var report = InferredOutputReport(signature, forwardingStart: null);
        Assert.Equal(first.InferredProvenance!.Span, report.Span);
        Assert.Equal(1, budget.Reads - messageReads);
    }

    /// <summary>
    /// The public route of a host-built signature to the anchor search. A parsed deferred placeholder holds the same
    /// empty <c>Opens</c> list of the block <c>{ 4 }</c> as its raw body, so a host can append an inline open target
    /// before a selection materializes the branch, and the materialization's front end judges the target's member: an
    /// inferring, output-less algorithm whose one pattern is a shared capture-free group, declared where the host says.
    /// The search finds no inferred name and the report anchors at that declaration, as for the member's tree twin.
    /// </summary>
    [Theory]
    [MemberData(nameof(Kinds))]
    public async Task InferredOutputAnchor_OfAMemberAppendedToADeferredBody_IsTheTreeReport_AndLinear(string kind)
    {
        const string source = "F(0) = 0\nF(n) = { open 'https://katlang.org/shared-dag-probe'\nD = { 4 } + 1\n7 }\nF(1)";
        // The written `D`, whose block the host extends.
        var declaration = new SourceSpan(3, 1, 3, 2);

        async Task<(Diagnostic Report, int Reads)> Materialize(Func<PatternReadBudget, ParameterPattern> group)
        {
            var downloads = 0;
            var parsed = await SourceProvenance.ParseValidAsync(source, new RunOptions
            {
                DownloadCode = (_, _) => { downloads++; return ValueTask.FromResult("public ModuleValue = 1"); },
            });
            var family = Assert.IsType<Algorithm.Conditional>(parsed.Root.Properties.Single(static p => p.Name == "F").Value);
            var body = Assert.IsType<Algorithm.User>(family.Branches[1].Body);
            var d = Assert.IsType<Algorithm.User>(body.Properties.Single(static p => p.Name == "D").Value);
            var block = Assert.IsType<Algorithm.User>(Assert.IsType<Expr.AlgorithmExpr>(Assert.IsType<Expr.Binary>(d.Output[0]).Left).Algorithm);
            var opens = Assert.IsAssignableFrom<IList<Expr>>(block.Opens);
            var budget = new PatternReadBudget(BudgetLimit);
            var member = new Algorithm.User(null, [group(budget)], [],
                [new Property("V", new Algorithm.User(null, [], [], [], [new Expr.Num(1)]), IsPublic: true)], []);
            opens.Add(new Expr.AlgorithmExpr(new Algorithm.User(null, [], [],
                [new Property("M", member, IsPublic: true) { DeclarationSpans = [declaration] }], [])));

            var result = await Evaluator.RunAsync(new Expr.AlgorithmExpr(parsed.Root));
            Assert.Equal(1, downloads);
            Assert.True(result.IsError);
            var failure = Assert.IsType<EvalError.ModuleRegionMaterializationFailed>(Unwrap(result.Error));
            return (Assert.Single(failure.Diagnostics), budget.Reads);
        }

        var (expected, _) = await Materialize(_ => Tree(kind, Bottom("empty"), 9));
        Assert.Equal((DiagnosticCode.ExplicitParametersRequireOutput, declaration), (expected.Code, expected.Span));
        Assert.StartsWith("This algorithm takes the implicit parameter '", expected.Message, StringComparison.Ordinal);

        var reads = new Dictionary<int, int>();
        foreach (var levels in new[] { 9, Levels, 2 * Levels })
        {
            var (report, routeReads) = await Materialize(budget => Diamond(kind, Bottom("empty"), levels, budget));
            output.WriteLine($"deferred anchor/{kind}: {levels} levels, reads = {routeReads}");
            Assert.Equal((expected.Code, expected.Span), (report.Code, report.Span));
            if (levels == 9)
                Assert.Equal(expected.Message, report.Message);
            // Admission, loading, detection, selection, the validators and the anchor search each read the group's
            // distinct item edges a bounded number of times.
            Assert.InRange(routeReads, 2 * levels, 2 * ReadsPerEdge * 2 * levels);
            reads[levels] = routeReads;
        }

        Assert.InRange(reads[2 * Levels], 1, 2 * reads[Levels] + 2 * ReadsPerEdge);
    }

    /// <summary>
    /// The editor model's name-resolution parameter table reads the expand-once name set; a small
    /// shared signature models exactly like its tree. (Its property metadata — signature help, the
    /// parameter list — is PER OCCURRENCE by contract, so a deep shared signature is not linear
    /// there: <c>CreateOrdinaryPropertyInfo</c> reads <see cref="Algorithm.User.Parameters"/>.)
    /// </summary>
    [Theory]
    [MemberData(nameof(Kinds))]
    public void SemanticModelOfASmallSharedSignature_ResolvesAsTheTree(string kind)
    {
        var expected = Resolutions(SemanticModelBuilder.Build(ModelRoot(Tree(kind, Bottom("pair"), 4))));
        Assert.Contains("x ", expected);
        var actual = Resolutions(SemanticModelBuilder.Build(ModelRoot(Diamond(kind, Bottom("pair"), 4, new PatternReadBudget(BudgetLimit)))));
        Assert.Equal(expected, actual);
    }

    // ── 5. AstWalker audit ──────────────────────────────────────────────────

    /// <summary>
    /// Every production <see cref="AstWalker"/> subclass is classified: it either skips clause
    /// heads (a no-op <see cref="AstWalker.VisitPattern"/>, because it reads nothing from them) or
    /// walks them with its own DAG-safe walk. A new walker fails here until it is classified.
    /// </summary>
    [Fact]
    public void EveryLibraryAstWalker_SkipsOrLinearlyWalksClauseHeads()
    {
        string[] ownLinearHeadWalk =
        [
            // Ast.cs: the pre-evaluation validator overrides VisitPattern with a visited set.
            "PreEvaluationValidationWalker",
            // Its VisitConditionalBranch never calls the base: an expand-once binder walk of its own.
            "ParameterPropertyCollisionValidator",
        ];
        string[] skipsHeads =
        [
            "InvariantWalker", "InferredParameterOutputValidator", "LoadWalker", "LoadBearingMarker",
            "OpenProviderValidator", "OpenPresence", "DotMemberProvenanceFinalizer", "ModuleProvidedAlgorithmCollector",
            // The never-passing read (2026-12-09, Option B): the validator hands a branch's pattern to the scope lookup,
            // which reads its names once, and its presence scan reads no head at all.
            "NeverPassingReadValidator", "RequiresWalk",
            // Its closure over the text of a clause that loads a module (2026-12-12), and the walk that admits that text's
            // frames to its classification: a clause head binds names, which the scope lookup reads, and writes no name
            // and no body.
            "ClauseReads", "ProvisionalFrames",
        ];
        var walkers = typeof(AstWalker).Assembly.GetTypes()
            .Where(static type => type.IsSubclassOf(typeof(AstWalker)))
            .Select(static type => type.Name)
            .Order(StringComparer.Ordinal)
            .ToArray();
        Assert.Equal(ownLinearHeadWalk.Concat(skipsHeads).Order(StringComparer.Ordinal), walkers);

        var visitPattern = typeof(AstWalker).GetMethod(nameof(AstWalker.VisitPattern))!;
        foreach (var type in typeof(AstWalker).Assembly.GetTypes().Where(static type => type.IsSubclassOf(typeof(AstWalker))))
        {
            var declared = type.GetMethod(nameof(AstWalker.VisitPattern), BindingFlags.Public | BindingFlags.Instance)!;
            Assert.True(declared.DeclaringType == type || type.Name == "ParameterPropertyCollisionValidator",
                $"{type.Name} inherits the per-path base clause-head walk.");
            Assert.Equal(visitPattern.GetBaseDefinition(), declared.GetBaseDefinition());
        }
    }

    [Fact]
    public async Task LibraryWalkers_OverASharedClauseHead_CompleteWithBoundedReads()
    {
        var (expected, _) = WalkerOutcomes(FamilyRoot(HeadTree(4), Tree("sequence", Bottom("pair"), 4)), new PatternReadBudget(BudgetLimit));
        Assert.Contains("ParameterPropertyCollision", expected);
        var budget = new PatternReadBudget(BudgetLimit);
        var (actual, perWalker) = WalkerOutcomes(FamilyRoot(HeadDiamond(Levels, budget), Diamond("sequence", Bottom("pair"), Levels, budget)), budget);
        output.WriteLine(string.Join(", ", perWalker.Select(static entry => $"{entry.Key}={entry.Value}")));
        Assert.Equal(expected, actual);
        foreach (var (walker, reads) in perWalker)
            Assert.True(reads <= ReadsPerEdge * 2 * Levels, $"{walker}: {reads} reads");
        // Clause heads and signatures are read only by the walkers that need their names (static
        // structure, the collision validator); the others skip heads and never read a signature.
        Assert.All(perWalker.Where(static entry => entry.Key is not ("collision" or "open")), static entry => Assert.Equal(0, entry.Value));

        var loaderBudget = new PatternReadBudget(BudgetLimit);
        var diagnostics = new DiagnosticBag();
        var loader = new ModuleLoader(diagnostics, (_, _) => ValueTask.FromResult("public X = 1"));
        await loader.ElaborateAsync(FamilyRoot(HeadDiamond(Levels, loaderBudget), Diamond("sequence", Bottom("pair"), Levels, loaderBudget)));
        output.WriteLine($"loader reads = {loaderBudget.Reads}");
        Assert.DoesNotContain(diagnostics, static diagnostic => diagnostic.Severity == DiagnosticSeverity.Error);
        Assert.InRange(loaderBudget.Reads, 0, ReadsPerEdge * 2 * Levels);

        static (string Outcomes, Dictionary<string, int> Reads) WalkerOutcomes(Algorithm.User root, PatternReadBudget budget)
        {
            var reads = new Dictionary<string, int>();
            var outcomes = new List<string>();
            var before = budget.Reads;
            void Mark(string walker)
            {
                reads[walker] = budget.Reads - before;
                before = budget.Reads;
            }

            outcomes.Add($"invariant {DotCallElaborationInvariant.CheckElaborated(root)?.ToString() ?? "none"}");
            Mark("invariant");
            outcomes.Add($"load {LoadElaborationGuard.TryFindFirstUnresolvedLoad(root, out _)}");
            Mark("load");
            var bag = new DiagnosticBag();
            OpenProviderValidator.Validate(root, bag, hostOperations: null);
            Mark("open");
            InferredParameterOutputValidator.ValidateProgram(root, bag);
            Mark("inferred");
            new ParameterPropertyCollisionValidator(bag, programRoot: root).VisitAlgorithm(root);
            Mark("collision");
            outcomes.AddRange(bag.Select(static diagnostic => $"{diagnostic.Code}: {diagnostic.Message}"));
            return (string.Join(" | ", outcomes), reads);
        }
    }

    // ── Measurement ─────────────────────────────────────────────────────────

    private void AssertLinear(string label, Func<int, int> measure)
    {
        var reads45 = measure(Levels);
        var reads90 = measure(2 * Levels);
        output.WriteLine($"{label}: reads at {Levels} levels = {reads45}, at {2 * Levels} levels = {reads90}");
        Assert.InRange(reads45, 1, ReadsPerEdge * 2 * Levels);
        // Linear: twice the levels cost at most twice the reads, up to one level's constant.
        Assert.InRange(reads90, 1, 2 * reads45 + 2 * ReadsPerEdge);
    }

    // ── Shapes ──────────────────────────────────────────────────────────────

    // A host items list that may come to hold its own group, counting each item read against a budget.
    private sealed class SelfReferencingItems(PatternReadBudget budget) : IReadOnlyList<ParameterPattern>
    {
        private readonly List<ParameterPattern> _items = [];

        public int Count => _items.Count;

        public ParameterPattern this[int index]
            => ++budget.Reads > budget.Limit
                ? throw new InvalidOperationException("A pattern walk re-entered a group that holds itself.")
                : _items[index];

        public void Add(ParameterPattern item) => _items.Add(item);

        public IEnumerator<ParameterPattern> GetEnumerator()
        {
            for (var index = 0; index < _items.Count; index++)
                yield return this[index];
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    // A fresh bottom: x; (x, y); (*a, *b); [] (no capture at all).
    private static ParameterPattern Bottom(string bottom) => bottom switch
    {
        "pair" => new SequenceValueParameterPattern([new CaptureParameterPattern("x"), new CaptureParameterPattern("y")]),
        "collectors" => new SequenceValueParameterPattern([
            new CaptureParameterPattern("a", Kind: ParameterKind.Collecting),
            new CaptureParameterPattern("b", Kind: ParameterKind.Collecting)]),
        "empty" => new ListValueParameterPattern([]),
        _ => new CaptureParameterPattern("x"),
    };

    private static ParameterPattern Structural(string kind, IReadOnlyList<ParameterPattern> items) => kind switch
    {
        "sequence" => new SequenceValueParameterPattern(items),
        "list" => new ListValueParameterPattern(items),
        _ => new UnpackingParameterPattern(items),
    };

    // Shares one sub-pattern twice per level: levels + 1 distinct nodes, 2^levels bottom occurrences.
    private static ParameterPattern Diamond(string kind, ParameterPattern bottom, int levels, PatternReadBudget budget)
    {
        var pattern = bottom;
        for (var level = 0; level < levels; level++)
            pattern = Structural(kind, new BudgetedPatternItems<ParameterPattern>(pattern, pattern, budget));
        return pattern;
    }

    // The same shape with a fresh node per occurrence (fresh declarations too).
    private static ParameterPattern Tree(string kind, ParameterPattern bottom, int levels)
        => levels == 0
            ? CloneTree(bottom, new(ReferenceEqualityComparer.Instance), freshDeclarations: true)
            : Structural(kind, [Tree(kind, bottom, levels - 1), Tree(kind, bottom, levels - 1)]);

    private static Pattern HeadDiamond(int levels, PatternReadBudget budget)
    {
        Pattern pattern = new Pattern.SequenceValue([new Pattern.Bind("x"), new Pattern.Bind("y")]);
        for (var level = 0; level < levels; level++)
            pattern = new Pattern.SequenceValue(new BudgetedPatternItems<Pattern>(pattern, pattern, budget));
        return pattern;
    }

    private static Pattern HeadTree(int levels)
        => levels == 0
            ? new Pattern.SequenceValue([new Pattern.Bind("x"), new Pattern.Bind("y")])
            : new Pattern.SequenceValue([HeadTree(levels - 1), HeadTree(levels - 1)]);

    private static Algorithm.User Callee(ParameterPattern pattern)
        => Callee([pattern]);

    private static Algorithm.User Callee(ParameterPattern[] signature)
        => new(null, signature, [], [], [new Expr.Num(1)]);

    private static Expr OpenRoot(ParameterPattern shared)
        => OpenRoot([shared]);

    private static Expr OpenRoot(ParameterPattern[] signature)
        => new Expr.AlgorithmExpr(new Algorithm.User(null, [], [new Expr.Resolve("F")], [new Property("F", Callee(signature))], [new Expr.Resolve("Q")]));

    private static Algorithm.User ModelRoot(ParameterPattern shared)
    {
        var callee = new Algorithm.User(null, [shared], [], [], [new Expr.Param("x") { Span = new SourceSpan(1, 10, 1, 11) }]);
        return new Algorithm.User(null, [], [], [new Property("F", callee)], [new Expr.Num(7)]);
    }

    // `F = { ((…)) => 1 }; G(…) = { x = 1; x }; Lib = { X = 1 }; open Lib; 7`: a family whose one
    // branch head nests the head pattern, and a callee whose signature binds x beside a property x.
    private static Algorithm.User FamilyRoot(Pattern nested, ParameterPattern signature)
    {
        var one = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var callee = new Algorithm.User(null, [signature], [], [new Property("x", one) { DeclarationSpans = [new SourceSpan(2, 5, 2, 6)] }], [new Expr.Num(1)]);
        var body = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var family = new Algorithm.Conditional(null, [], [new CondBranch(new Pattern.SequenceValue([nested]), body)]);
        var lib = new Algorithm.User(null, [], [], [new Property("X", new Algorithm.User(null, [], [], [], [new Expr.Num(1)]))], []);
        return new Algorithm.User(null, [], [new Expr.Resolve("Lib")],
            [new Property("F", family), new Property("G", callee), new Property("Lib", lib)], [new Expr.Num(7)]);
    }

    private static string Outcome(EvalResult<Result> result)
        => result.IsError
            ? $"{Unwrap(result.Error).GetType().Name} {Unwrap(result.Error)}"
            : result.Value is Result.Atom atom ? $"ok {atom.Value}" : $"ok {result.Value}";

    private static EvalError Unwrap(EvalError error)
        => error is EvalError.WithContext context ? Unwrap(context.Inner) : error;

    // Every identifier resolution of the model: name, classification and kind.
    private static string Resolutions(SemanticModel model)
        => string.Join(" | ", model.IdentifierResolutions.Select(static resolution
            => $"{resolution.Occurrence.Name} {resolution.Classification} {resolution.Occurrence.Kind}"));

    // ── Random DAGs and the tree oracles ────────────────────────────────────

    private static readonly string[] Names = ["a", "b", "c"];
    private static readonly string[] KindNames = ["sequence", "list", "unpack"];

    private static (ParameterPattern[] Patterns, bool SharesNodes) RandomDag(Random random)
    {
        var pool = new List<(ParameterPattern Node, int Height)>();
        var leaves = random.Next(1, 4);
        for (var index = 0; index < leaves; index++)
        {
            var kind = random.Next(3) == 0 ? ParameterKind.Collecting : ParameterKind.Normal;
            pool.Add((new CaptureParameterPattern(Names[random.Next(Names.Length)], Kind: kind), 0));
        }

        var uses = new Dictionary<ParameterPattern, int>(ReferenceEqualityComparer.Instance);
        var structural = random.Next(1, 7);
        for (var index = 0; index < structural; index++)
        {
            var items = new List<ParameterPattern>();
            var height = 0;
            var count = random.Next(0, 4);
            for (var item = 0; item < count; item++)
            {
                var candidates = pool.Where(static entry => entry.Height < 6).ToList();
                var pick = candidates[Math.Max(0, candidates.Count - 1 - random.Next(Math.Min(3, candidates.Count)) - (random.Next(3) == 0 ? random.Next(candidates.Count) : 0))];
                items.Add(pick.Node);
                uses[pick.Node] = uses.GetValueOrDefault(pick.Node) + 1;
                height = Math.Max(height, pick.Height + 1);
            }

            pool.Add((Structural(KindNames[random.Next(KindNames.Length)], items), Math.Max(1, height)));
        }

        var top = new ParameterPattern[random.Next(1, 4)];
        for (var index = 0; index < top.Length; index++)
        {
            var pick = pool[Math.Max(0, pool.Count - 1 - random.Next(Math.Min(3, pool.Count)))].Node;
            top[index] = pick;
            uses[pick] = uses.GetValueOrDefault(pick) + 1;
        }

        return (top, uses.Values.Any(static count => count > 1));
    }

    // A tree copy: a fresh node per occurrence, keeping each leaf's declaration unless asked not to.
    private static ParameterPattern CloneTree(
        ParameterPattern pattern, Dictionary<ParameterPattern, ParameterPattern> origin, bool freshDeclarations = false)
    {
        ParameterPattern clone = ParameterPattern.StructuralItems(pattern) is { } items
            ? ParameterPattern.WithStructuralItems(pattern, items.Select(item => CloneTree(item, origin, freshDeclarations)).ToArray())
            : freshDeclarations
                ? new CaptureParameterPattern(((CaptureParameterPattern)pattern).Name, Kind: ((CaptureParameterPattern)pattern).Kind)
                : new CaptureParameterPattern(((CaptureParameterPattern)pattern).Parameter);
        origin[clone] = pattern;
        return clone;
    }

    private static IEnumerable<ParameterDeclaration> FirstOccurrences(IEnumerable<ParameterDeclaration> captures)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal);
        return captures.Where(capture => seen.Add(capture.Name)).ToArray();
    }

    // The plain recursive recovery over a tree, rendered.
    private static string[] OracleKeepFirst(IReadOnlyList<ParameterPattern> tree)
        => Recover(tree).Select(static p => p.DisplayName).ToArray();

    private static ParameterPattern[] Recover(IReadOnlyList<ParameterPattern> level)
    {
        var collecting = false;
        var result = new ParameterPattern[level.Count];
        for (var index = 0; index < level.Count; index++)
        {
            result[index] = level[index] switch
            {
                CaptureParameterPattern { Kind: ParameterKind.Collecting } capture when collecting
                    => new CaptureParameterPattern(capture.Name),
                CaptureParameterPattern capture => capture,
                var group => ParameterPattern.WithStructuralItems(group, Recover(ParameterPattern.StructuralItems(group)!)),
            };
            collecting |= level[index] is CaptureParameterPattern { Kind: ParameterKind.Collecting };
        }

        return result;
    }

    // The recovered DAG shares a recovered node exactly where the input shared the original one.
    private static void AssertSharingMirrored(IReadOnlyList<ParameterPattern> input, IReadOnlyList<ParameterPattern> recovered, string context)
    {
        var map = new Dictionary<ParameterPattern, ParameterPattern>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(ParameterPattern Input, ParameterPattern Output)>();
        for (var index = 0; index < input.Count; index++)
            pending.Push((input[index], recovered[index]));
        while (pending.TryPop(out var pair))
        {
            if (ParameterPattern.StructuralItems(pair.Input) is not { } items)
                continue;
            if (map.TryGetValue(pair.Input, out var known))
            {
                Assert.True(ReferenceEquals(known, pair.Output), context);
                continue;
            }

            map.Add(pair.Input, pair.Output);
            var outputItems = ParameterPattern.StructuralItems(pair.Output)!;
            for (var index = 0; index < items.Count; index++)
                pending.Push((items[index], outputItems[index]));
        }
    }

    // The plain recursive contract equality and hash (the comparer's former per-path form).
    private static bool OracleContractEquals(ParameterPattern left, ParameterPattern right)
        => (left, right) switch
        {
            (CaptureParameterPattern a, CaptureParameterPattern b) => a.Name == b.Name && a.Kind == b.Kind,
            (SequenceValueParameterPattern a, SequenceValueParameterPattern b) => ItemsEqual(a.Items, b.Items),
            (ListValueParameterPattern a, ListValueParameterPattern b) => ItemsEqual(a.Items, b.Items),
            (UnpackingParameterPattern a, UnpackingParameterPattern b) => ItemsEqual(a.Items, b.Items),
            _ => false,
        };

    private static bool ItemsEqual(IReadOnlyList<ParameterPattern> left, IReadOnlyList<ParameterPattern> right)
        => left.Count == right.Count && left.Zip(right).All(static pair => OracleContractEquals(pair.First, pair.Second));

    private static int OracleContractHash(ParameterPattern pattern)
    {
        var hash = new HashCode();
        hash.Add(pattern switch
        {
            CaptureParameterPattern => 0,
            SequenceValueParameterPattern => 1,
            ListValueParameterPattern => 2,
            UnpackingParameterPattern => 3,
            _ => throw new InvalidOperationException(),
        });
        if (pattern is CaptureParameterPattern capture)
        {
            hash.Add(capture.Name, StringComparer.Ordinal);
            hash.Add(capture.Kind);
        }
        else
        {
            foreach (var item in ParameterPattern.StructuralItems(pattern)!)
                hash.Add(OracleContractHash(item));
        }

        return hash.ToHashCode();
    }
}
