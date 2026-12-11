using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;

namespace KatLang.Tests;

/// <summary>
/// Cache-key completeness differentials for the evaluator's two semantic result caches — the
/// zero-argument property cache and the assignment-deconstruction binding cache. The audited
/// invariant: every semantic determinant of a cached computation is either represented in the
/// cache key or invariant over the cache's lifetime. Each test isolates ONE dimension: populate
/// under context A, reuse under context B differing in that dimension only, and compare against
/// fresh (or generic-path) execution of B; warm hits are proven through cache statistics or the
/// run-scoped <see cref="EvaluationObservations.DeconstructionFullBindCount"/> so no test is
/// vacuous.
///
/// <para>The sharpest dimension is the OPTIMIZED LOOP's value environment:
/// <see cref="LoopValueEnvironment"/> is one object for the whole loop (it holds no state; the
/// frame binds the state through the need tier), so the owner reference, algorithm environment,
/// counted environment, and run identity are all CONSTANT across iterations — the per-iteration
/// <see cref="LoopValueEnvironment.CacheIdentity"/> token (refreshed by
/// <c>LoopRunFrame.BeginIteration</c> when the plan contains a generic fallback) is the ONLY key
/// component separating iteration N from iteration N+1 for both caches. The loop tests fail
/// against a stale token with observably wrong values, not just different counters.</para>
/// </summary>
public class CacheKeyDifferentialTests
{
    // ── shared helpers ──────────────────────────────────────────────────────

    private static Expr ParseValidProgram(string source)
        => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    private sealed class RecordingZeroArgPropertyResultCache : IZeroArgPropertyResultCache
    {
        private readonly IZeroArgPropertyResultCache _inner;
        private readonly List<ZeroArgPropertyExecution> _requests = [];

        public RecordingZeroArgPropertyResultCache(IZeroArgPropertyResultCache inner)
        {
            _inner = inner;
        }

        public IReadOnlyList<ZeroArgPropertyExecution> Requests => _requests;

        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        {
            _requests.Add(execution);
            return _inner.GetOrEvaluate(execution, evaluate);
        }

        // CACHE-PUB-1: an explicit zero-supply invocation keeps the inner cache's publication law; it is
        // no read-seam access, so this cache's read bookkeeping is unchanged.
        public EvalResult<ZeroArgPropertyResult> Invoke(
            ZeroArgPropertyExecution execution,
            Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => _inner.Invoke(execution, evaluate);
    }

    private static Algorithm.User NewAlgorithm()
        => new(
            Parent: null,
            ParameterPatterns: [],
            Opens: [],
            Properties: [],
            Output: [new Expr.Num(0)]);

    private static Property NewProperty(string name)
        => new(name, NewAlgorithm(), IsPublic: true);

    /// <summary>Sums the plain and counted variants of one access-shape family.</summary>
    private static (int Requests, int Hits, int Misses, int Stores) AccessShapeCounts(
        RunScopedZeroArgPropertyResultCache cache,
        params ZeroArgPropertyAccessKind[] kinds)
    {
        var snapshot = cache.GetSnapshot();
        int requests = 0, hits = 0, misses = 0, stores = 0;
        foreach (var kind in kinds)
        {
            var access = snapshot.GetAccessKind(kind);
            requests += access.Requests;
            hits += access.Hits;
            misses += access.Misses;
            stores += access.Stores;
        }

        return (requests, hits, misses, stores);
    }

    private static (int Requests, int Hits, int Misses, int Stores) StructuralCounts(
        RunScopedZeroArgPropertyResultCache cache)
        => AccessShapeCounts(
            cache,
            ZeroArgPropertyAccessKind.Structural,
            ZeroArgPropertyAccessKind.CountedStructural);

    private static (int Requests, int Hits, int Misses, int Stores) LexicalCounts(
        RunScopedZeroArgPropertyResultCache cache)
        => AccessShapeCounts(
            cache,
            ZeroArgPropertyAccessKind.Lexical,
            ZeroArgPropertyAccessKind.CountedLexical);

    // ── key comparer one-dimension matrices ─────────────────────────────────

    /// <summary>
    /// The direct §one-dimension-at-a-time matrix at the key-comparer level: starting from one
    /// execution, changing exactly one semantic key dimension must MISS (keys unequal), changing
    /// none must HIT (keys equal, hashes equal). This is the regression that catches a field
    /// dropped from <see cref="ZeroArgPropertyCacheKeyComparer"/>'s Equals — including the
    /// dimensions (algorithm environment, counted environment) that today are additionally
    /// shadowed by per-call owner/value-environment freshness on every source-reachable path and
    /// therefore cannot be pinned behaviorally.
    /// </summary>
    [Fact]
    public void ZeroArgPropertyKey_ChangingExactlyOneDimension_MissesForEveryKeyDimension()
    {
        var comparer = ZeroArgPropertyCacheKeyComparer.Instance;
        // A LOCAL-ONLY binding carries the full key: declaring scope plus all three
        // environment identities. (An exported binding's key drops the environment
        // dimensions and identifies the owner by declaring scope — see
        // ZeroArgPropertyKey_ExportedBinding_KeepsOnlyScopeBindingAndRun below.)
        var baseline = new ZeroArgPropertyExecution(
            NewAlgorithm(),
            NewProperty("Value") with { Exposure = PropertyExposure.LocalOnlyCapturedAncestorParameters },
            ZeroArgPropertyAccessKind.Lexical,
            new object(),
            new object());
        var baselineKey = ZeroArgPropertyCacheKey.FromExecution(baseline);

        // Unchanged context: HIT (equal keys, equal hashes).
        var sameKey = ZeroArgPropertyCacheKey.FromExecution(baseline);
        Assert.True(comparer.Equals(baselineKey, sameKey));
        Assert.Equal(comparer.GetHashCode(baselineKey), comparer.GetHashCode(sameKey));

        // The plain/counted split of ONE access shape shares entries by design: the stored
        // (value, emitted count) pair serves both channels.
        var countedKey = ZeroArgPropertyCacheKey.FromExecution(
            baseline with { AccessKind = ZeroArgPropertyAccessKind.CountedLexical });
        Assert.True(comparer.Equals(baselineKey, countedKey));
        Assert.Equal(comparer.GetHashCode(baselineKey), comparer.GetHashCode(countedKey));

        // Each single changed semantic dimension: MISS.
        var changed = new[]
        {
            ("owner", ZeroArgPropertyCacheKey.FromExecution(
                baseline with { Owner = NewAlgorithm() with { Properties = [baseline.Binding] } })),
            ("binding", ZeroArgPropertyCacheKey.FromExecution(
                baseline with { Binding = NewProperty("Value") with { Exposure = PropertyExposure.LocalOnlyCapturedAncestorParameters } })),
            ("value environment", ZeroArgPropertyCacheKey.FromExecution(
                baseline with { ValueEnvironmentIdentity = new object() })),
            ("run identity", ZeroArgPropertyCacheKey.FromExecution(
                baseline with { RunIdentity = new object() })),
        };

        foreach (var (dimension, key) in changed)
            Assert.False(comparer.Equals(baselineKey, key), $"changed {dimension} must miss");

        Assert.True(comparer.Equals(baselineKey, ZeroArgPropertyCacheKey.FromExecution(
            baseline with { AccessKind = ZeroArgPropertyAccessKind.Structural })));

        // The binding is its written member (PropertyBindingIdentity: name, visibility, exposure and declared algorithm),
        // so the changed binding above, one name declaring another algorithm, misses, while another record of the same
        // written property, as a list built again around record copies holds, is the same binding.
        var rebuiltRecord = ZeroArgPropertyCacheKey.FromExecution(baseline with { Binding = baseline.Binding with { } });
        Assert.True(comparer.Equals(baselineKey, rebuiltRecord));
        Assert.Equal(comparer.GetHashCode(baselineKey), comparer.GetHashCode(rebuiltRecord));
    }

    /// <summary>
    /// The exported twin of the one-dimension matrix (the cache's scope law, F3): an
    /// exported binding's value is self-contained, so the three environment identities
    /// are NOT key components — fresh environments HIT — while the declaring scope
    /// (the declaration of each level that declares something), the binding (its written member:
    /// name, visibility, exposure and declared algorithm), and the run still separate entries.
    /// </summary>
    [Fact]
    public void ZeroArgPropertyKey_ExportedBinding_KeepsOnlyScopeBindingAndRun()
    {
        var comparer = ZeroArgPropertyCacheKeyComparer.Instance;
        var binding = NewProperty("Value");
        var owner = NewAlgorithm() with { Properties = [binding] };
        var baseline = new ZeroArgPropertyExecution(
            owner,
            binding,
            ZeroArgPropertyAccessKind.Lexical,
            new object(),
            new object());
        var baselineKey = ZeroArgPropertyCacheKey.FromExecution(baseline);

        // Environment identities, a rebuilt owner record over the same scope, the owner's list or the binding's record
        // built again with the same contents (THE ONE DECLARATION RULE), and the plain/counted spelling: HIT.
        var hits = new[]
        {
            ("value environment", baseline with { ValueEnvironmentIdentity = new object() }),
            ("rebuilt owner", baseline with { Owner = owner with { } }),
            ("rebuilt owner list", baseline with { Owner = owner with { Properties = [binding] } }),
            ("rebuilt binding record", baseline with { Binding = binding with { } }),
            ("counted spelling", baseline with { AccessKind = ZeroArgPropertyAccessKind.CountedLexical }),
            ("structural spelling", baseline with { AccessKind = ZeroArgPropertyAccessKind.Structural }),
            ("counted structural spelling", baseline with { AccessKind = ZeroArgPropertyAccessKind.CountedStructural }),
        };
        foreach (var (dimension, execution) in hits)
        {
            var key = ZeroArgPropertyCacheKey.FromExecution(execution);
            Assert.True(comparer.Equals(baselineKey, key), $"changed {dimension} must hit");
            Assert.Equal(comparer.GetHashCode(baselineKey), comparer.GetHashCode(key));
        }

        // Another declaring declaration, another binding (another name, or the same name declaring another algorithm),
        // and another run: MISS.
        var misses = new[]
        {
            ("declaring scope", baseline with { Owner = NewAlgorithm() with { Properties = [binding, NewProperty("Other")] } }),
            ("binding", baseline with { Binding = NewProperty("Other") }),
            ("binding declaring another algorithm", baseline with { Binding = NewProperty("Value") }),
            ("run identity", baseline with { RunIdentity = new object() }),
        };
        foreach (var (dimension, execution) in misses)
            Assert.False(comparer.Equals(baselineKey, ZeroArgPropertyCacheKey.FromExecution(execution)), $"changed {dimension} must miss");
    }

    /// <summary>
    /// Deconstruction-cache twin of the one-dimension key matrix. Since OD-1 the key is the group, the
    /// actual pattern list and the source entry's complete key: every dimension of the source key still
    /// separates binds (activation, owner, declaration, run), while the consumer that reads it does not
    /// appear in the key at all — two readers of one published source entry through one pattern list
    /// build EQUAL executions.
    /// </summary>
    [Fact]
    public void DeconstructionKey_ChangingExactlyOneDimension_MissesForEveryKeyDimension()
    {
        var comparer = DeconstructionBindingCacheKeyComparer.Instance;
        var sourceKey = new ZeroArgPropertyCacheKey(new object(), new object(), new object(), new object());
        var baseline = new DeconstructionBindingExecution(
            new object(),
            new object(),
            sourceKey);

        var same = baseline with { SourceKey = sourceKey with { } };
        Assert.True(comparer.Equals(baseline, same));
        Assert.Equal(comparer.GetHashCode(baseline), comparer.GetHashCode(same));

        // DECON-CACHE-2: the actual pattern list and every dimension of the source entry's key are
        // dimensions of the shared bind.
        var changed = new[]
        {
            ("group", baseline with { GroupIdentity = new object() }),
            ("pattern", baseline with { PatternIdentity = new object() }),
            ("source owner", baseline with { SourceKey = sourceKey with { OwnerIdentity = new object() } }),
            ("source binding", baseline with { SourceKey = sourceKey with { BindingIdentity = new object() } }),
            ("source binding context", baseline with { SourceKey = sourceKey with { ValueEnvironmentIdentity = new object() } }),
            ("source run", baseline with { SourceKey = sourceKey with { RunIdentity = new object() } }),
        };

        foreach (var (dimension, key) in changed)
            Assert.False(comparer.Equals(baseline, key), $"changed {dimension} must miss");

        // A source key built over another occurrence of the same owner declaration still HITS, its lists built again with
        // the same contents: the source key's owner rule is the zero-arg property cache's owner identity, which reads the
        // declaration and never a list (THE ONE DECLARATION RULE).
        var opens = new List<Expr> { new Expr.Num(1m) };
        var properties = new List<Property> { NewProperty("P") };
        var ownerDeclaration = NewAlgorithm() with { Opens = opens, Properties = properties };
        Algorithm.User RebuildOwner() => ownerDeclaration with { Opens = opens.ToList(), Properties = properties.ToList() };
        var structural = baseline with { SourceKey = sourceKey with { OwnerIdentity = StructuralOwnerIdentity.FromOwner(RebuildOwner()) } };
        var rebuiltStructural = baseline with { SourceKey = sourceKey with { OwnerIdentity = StructuralOwnerIdentity.FromOwner(RebuildOwner()) } };
        Assert.True(comparer.Equals(structural, rebuiltStructural));
        Assert.Equal(comparer.GetHashCode(structural), comparer.GetHashCode(rebuiltStructural));
    }

    /// <summary>
    /// Scope-chain adversaries for <see cref="StructuralOwnerIdentity"/>: occurrences of one owner declaration over one
    /// resolving scope are equivalent, whatever list objects they hold (THE ONE DECLARATION RULE: a list built again with
    /// the same contents is the same declaration), and so are levels that declare nothing, separately allocated EMPTY
    /// lists included; a changed chain length, or another declaration at any level, is a different owner even over the
    /// very same lists. The parent levels are evaluator-OWNED, as every rebuilt evaluator scope is: an ownerless level
    /// would be a host object, compared by reference (HOST-NESTED-1).
    /// </summary>
    [Fact]
    public void StructuralOwnerIdentity_DistinguishesResolutionRelevantChains()
    {
        var parentOpens = new List<Expr> { new Expr.Num(1m) };
        var parentProperties = new List<Property> { NewProperty("Parent") };
        var ownerOpens = new List<Expr> { new Expr.Num(2m) };
        var ownerProperties = new List<Property> { NewProperty("Value") };

        var ownerDeclaration = NewAlgorithm() with { Opens = ownerOpens, Properties = ownerProperties };
        Algorithm.User BuildOwner(
            IReadOnlyList<Expr> opens,
            IReadOnlyList<Property> properties,
            ScopeCtx? parent)
            => ownerDeclaration with { Opens = opens, Properties = properties, Parent = parent };

        var parentOwner = NewAlgorithm() with { Opens = parentOpens, Properties = parentProperties };
        ScopeCtx ParentScope() => new(null, parentOpens, parentProperties) { Owner = parentOwner };

        var baseline = StructuralOwnerIdentity.FromOwner(BuildOwner(ownerOpens, ownerProperties, ParentScope()));

        // Rebuilt owner and rebuilt intermediate scope records over the SAME lists: equivalent.
        var rebuilt = StructuralOwnerIdentity.FromOwner(BuildOwner(ownerOpens, ownerProperties, ParentScope()));
        Assert.True(baseline.Equals(rebuilt));
        Assert.Equal(baseline.GetHashCode(), rebuilt.GetHashCode());

        // The owner's lists built again with the same contents: the same declaration, equivalent.
        var rebuiltLists = StructuralOwnerIdentity.FromOwner(BuildOwner(ownerOpens.ToList(), ownerProperties.ToList(), ParentScope()));
        Assert.True(baseline.Equals(rebuiltLists));
        Assert.Equal(baseline.GetHashCode(), rebuiltLists.GetHashCode());

        // The parent level's lists built again with the same contents: equivalent too.
        var rebuiltParent = StructuralOwnerIdentity.FromOwner(BuildOwner(ownerOpens, ownerProperties,
            new ScopeCtx(null, parentOpens.ToList(), parentProperties.ToList()) { Owner = parentOwner }));
        Assert.True(baseline.Equals(rebuiltParent));
        Assert.Equal(baseline.GetHashCode(), rebuiltParent.GetHashCode());

        // Levels that declare nothing resolve identically, separately allocated EMPTY lists of two declarations included.
        var emptyA = StructuralOwnerIdentity.FromOwner(NewAlgorithm() with { Opens = new List<Expr>(), Properties = new List<Property>() });
        var emptyB = StructuralOwnerIdentity.FromOwner(NewAlgorithm() with { Opens = new List<Expr>(), Properties = new List<Property>() });
        Assert.True(emptyA.Equals(emptyB));
        Assert.Equal(emptyA.GetHashCode(), emptyB.GetHashCode());

        // Chain length changed (parent level dropped): different owner.
        var chainless = StructuralOwnerIdentity.FromOwner(BuildOwner(ownerOpens, ownerProperties, null));
        Assert.False(baseline.Equals(chainless));

        // Another declaration over the very SAME lists: different owner.
        var otherDeclaration = StructuralOwnerIdentity.FromOwner(
            NewAlgorithm() with { Opens = ownerOpens, Properties = ownerProperties, Parent = ParentScope() });
        Assert.False(baseline.Equals(otherDeclaration));

        // Another declaration at the PARENT level only, over the parent's very same lists: different owner.
        var otherParentOwner = NewAlgorithm() with { Opens = parentOpens, Properties = parentProperties };
        var otherParent = StructuralOwnerIdentity.FromOwner(
            BuildOwner(ownerOpens, ownerProperties, new ScopeCtx(null, parentOpens, parentProperties) { Owner = otherParentOwner }));
        Assert.False(baseline.Equals(otherParent));

        // An ownerless (host-built) parent over the SAME lists is a different owner kind.
        var hostParent = StructuralOwnerIdentity.FromOwner(
            BuildOwner(ownerOpens, ownerProperties, new ScopeCtx(null, parentOpens, parentProperties)));
        Assert.False(baseline.Equals(hostParent));
    }

    // ── optimized-loop mutable environment differentials ────────────────────

    /// <summary>
    /// A state-dependent local-only zero-arg property (<c>Val = x * 2</c> captures the ancestor
    /// step parameter) demanded from an unplannable step expression: the fallback evaluates
    /// generically against the loop's MUTABLE value environment, so the per-iteration cache
    /// identity token is the only key dimension separating iterations. Wrong reuse produces 13
    /// instead of 125.
    /// </summary>
    [Fact]
    public void OptimizedRepeat_StateDependentPropertyInFallback_RebindsPerIterationAndReusesWithinIteration()
    {
        const string source = """
            Step(x) = {
                Val = x * 2
                x + Val + Val + [0][0]
            }
            repeat(Step(1), 3)
            """;
        var expr = ParseValidProgram(source);

        var generic = Evaluator.Run(expr, new RunScopedZeroArgPropertyResultCache(), enableLoopOptimization: false);
        Assert.False(generic.IsError);
        Assert.Equal([125m], generic.Value.ToAtoms());

        var runScoped = new RunScopedZeroArgPropertyResultCache();
        var recording = new RecordingZeroArgPropertyResultCache(runScoped);
        var diagnostics = new LoopOptimizationDiagnostics();
        var optimized = Evaluator.Run(expr, recording, enableLoopOptimization: true, diagnostics);

        Assert.False(optimized.IsError);
        Assert.Equal([125m], optimized.Value.ToAtoms());
        // Non-vacuity: the optimized loop path actually ran (with a planned template whose
        // output expression fell back to generic evaluation).
        Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);

        // Two demands per iteration across three iterations: each iteration misses once and
        // reuses once, under three DISTINCT per-iteration value-environment identities.
        var valRequests = recording.Requests.Where(static r => r.Binding.Name == "Val").ToList();
        Assert.Equal(6, valRequests.Count);
        Assert.Equal(3, valRequests.Select(static r => r.ValueEnvironmentIdentity).Distinct().Count());
        var lexical = LexicalCounts(runScoped);
        Assert.Equal(3, lexical.Hits);
        Assert.Equal(3, lexical.Misses);
        Assert.Equal(3, lexical.Stores);
    }

    /// <summary>While twin of the repeat differential (planned continuation, fallback state row).</summary>
    [Fact]
    public void OptimizedWhile_StateDependentPropertyInFallback_RebindsPerIteration()
    {
        const string source = """
            Step(x) = {
                Val = x * 2
                x + Val + Val + [0][0],
                x < 20
            }
            while(Step(1))
            """;
        var expr = ParseValidProgram(source);

        var generic = Evaluator.Run(expr, new RunScopedZeroArgPropertyResultCache(), enableLoopOptimization: false);
        Assert.False(generic.IsError);
        Assert.Equal([25m], generic.Value.ToAtoms());

        var runScoped = new RunScopedZeroArgPropertyResultCache();
        var recording = new RecordingZeroArgPropertyResultCache(runScoped);
        var diagnostics = new LoopOptimizationDiagnostics();
        var optimized = Evaluator.Run(expr, recording, enableLoopOptimization: true, diagnostics);

        Assert.False(optimized.IsError);
        Assert.Equal([25m], optimized.Value.ToAtoms());
        Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);

        // LOOP-06 (condition first): the stopping round (x = 25) reads only its flag `x < 20`, so
        // `Val` is requested in the two accepted rounds only — twice each, one environment each.
        var valRequests = recording.Requests.Where(static r => r.Binding.Name == "Val").ToList();
        Assert.Equal(4, valRequests.Count);
        Assert.Equal(2, valRequests.Select(static r => r.ValueEnvironmentIdentity).Distinct().Count());
    }

    /// <summary>
    /// The deconstruction-cache twin of the loop differential: a state-dependent deconstruction
    /// inside the step must rebind once per iteration (stale reuse would freeze the state at 4),
    /// while the two targets of one iteration share a single bind. The optimized loop and the
    /// generic loop must agree on both the value and the bind count.
    /// </summary>
    [Fact]
    public void OptimizedRepeat_StateDependentDeconstruction_RebindsPerIterationSharedWithinIteration()
    {
        const string source = """
            StepD(x) = {
                a, b = (x + 1, x * 2)
                a + b
            }
            repeat(StepD(1), 3)
            """;
        var expr = ParseValidProgram(source);

        var genericObservations = new EvaluationObservations();
        var (generic, _) = Evaluator.RunCountedObserved(
            expr,
            enableOptimizations: false,
            observations: genericObservations);
        Assert.False(generic.IsError);
        Assert.Equal([40m], generic.Value.Value.ToAtoms());
        Assert.Equal(3, genericObservations.DeconstructionFullBindCount);

        var optimizedObservations = new EvaluationObservations();
        var diagnostics = new LoopOptimizationDiagnostics();
        var (optimized, _) = Evaluator.RunCountedObserved(
            expr,
            loopDiagnostics: diagnostics,
            observations: optimizedObservations);
        Assert.False(optimized.IsError);
        Assert.Equal([40m], optimized.Value.Value.ToAtoms());
        Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);
        Assert.Equal(3, optimizedObservations.DeconstructionFullBindCount);
    }

    /// <summary>While twin of the deconstruction loop differential.</summary>
    [Fact]
    public void OptimizedWhile_StateDependentDeconstruction_RebindsPerIteration()
    {
        const string source = """
            StepD(x) = {
                a, b = (x + 1, x * 2)
                a * b + x,
                x < 20
            }
            while(StepD(1))
            """;
        var expr = ParseValidProgram(source);

        var genericObservations = new EvaluationObservations();
        var (generic, _) = Evaluator.RunCountedObserved(
            expr,
            enableOptimizations: false,
            observations: genericObservations);
        Assert.False(generic.IsError);
        Assert.Equal([65m], generic.Value.Value.ToAtoms());
        // LOOP-06 (condition first): the stopping round (x = 65) forms only its flag row, so the
        // deconstruction binds once per ACCEPTED round.
        Assert.Equal(2, genericObservations.DeconstructionFullBindCount);

        var optimizedObservations = new EvaluationObservations();
        var diagnostics = new LoopOptimizationDiagnostics();
        var (optimized, _) = Evaluator.RunCountedObserved(
            expr,
            loopDiagnostics: diagnostics,
            observations: optimizedObservations);
        Assert.False(optimized.IsError);
        Assert.Equal([65m], optimized.Value.Value.ToAtoms());
        Assert.Equal(1, diagnostics.GetSnapshot().OptimizedLoopHits);
        Assert.Equal(2, optimizedObservations.DeconstructionFullBindCount);
    }

    // ── binding identity within one owner ───────────────────────────────────

    /// <summary>
    /// Sibling properties of ONE owner share every key dimension except the property binding —
    /// same structural owner identity, same root value environment, same run — so the binding
    /// reference is the component that keeps <c>X.B</c> from serving <c>X.A</c>'s value, while
    /// the repeated <c>X.A</c> access still reuses its entry.
    /// </summary>
    [Fact]
    public void StructuralAccess_SiblingPropertiesOfOneOwner_DoNotAliasAndStillReuse()
    {
        const string source = """
            X = {
                A = 1
                B = 2
            }
            X.A, X.B, X.A
            """;
        var expr = ParseValidProgram(source);

        var cache = new RunScopedZeroArgPropertyResultCache();
        var result = Evaluator.Run(expr, cache);

        Assert.False(result.IsError);
        Assert.Equal([1m, 2m, 1m], result.Value.ToAtoms());
        var structural = StructuralCounts(cache);
        Assert.Equal(3, structural.Requests);
        Assert.Equal(1, structural.Hits);
        Assert.Equal(2, structural.Misses);
        Assert.Equal(2, structural.Stores);
    }

    // ── cross-run lifetime differentials on one shared cache instance ───────

    /// <summary>
    /// Reverse direction of the warm-generous/strict-rerun regression: a strict-limit run FAILS
    /// (structural resource failure), and because errors are never stored, a later generous run
    /// sharing the same cache instance re-evaluates and succeeds exactly like a fresh run.
    /// </summary>
    [Fact]
    public void SharedCacheAcrossRuns_StrictLimitFailureIsNotCached_GenerousRerunSucceeds()
    {
        const string source = """
            X = {
                P = range(1, 200)
            }
            X.P.count
            """;
        var expr = ParseValidProgram(source);
        var sharedCache = new RunScopedZeroArgPropertyResultCache();

        var strict = Evaluator.Run(
            expr,
            sharedCache,
            enableLoopOptimization: true,
            new EvaluationLimits { MaxCollectionItems = 10 });
        Assert.True(strict.IsError);

        var generous = Evaluator.Run(expr, sharedCache);
        Assert.False(generous.IsError);
        Assert.Equal([200m], generous.Value.ToAtoms());

        var fresh = Evaluator.Run(expr, new RunScopedZeroArgPropertyResultCache());
        Assert.False(fresh.IsError);
        Assert.Equal(fresh.Value.ToAtoms(), generous.Value.ToAtoms());
    }

    /// <summary>
    /// Structural entries share every key dimension across runs of the SAME program tree (same
    /// scope-chain lists, the same process-wide empty environment singletons) EXCEPT run
    /// identity, so this pins that a plain run and a counted run on one shared cache instance
    /// stay isolated per run: each run misses then reuses within itself, and neither serves the
    /// other's entry.
    /// </summary>
    [Fact]
    public void SharedCacheAcrossRuns_PlainThenCountedRun_EachRunMissesOnceAndReusesWithinItself()
    {
        const string source = """
            X = {
                A = 1 + 1
            }
            X.A + X.A
            """;
        var expr = ParseValidProgram(source);
        var sharedCache = new RunScopedZeroArgPropertyResultCache();

        var plain = Evaluator.Run(expr, sharedCache);
        Assert.False(plain.IsError);
        Assert.Equal([4m], plain.Value.ToAtoms());

        var counted = Evaluator.RunCounted(expr, sharedCache);
        Assert.False(counted.IsError);
        Assert.Equal([4m], counted.Value.Value.ToAtoms());
        Assert.Equal(1, counted.Value.EmittedCount);

        var freshCounted = Evaluator.RunCounted(expr, new RunScopedZeroArgPropertyResultCache());
        Assert.False(freshCounted.IsError);
        Assert.Equal(freshCounted.Value.Value.ToAtoms(), counted.Value.Value.ToAtoms());
        Assert.Equal(freshCounted.Value.EmittedCount, counted.Value.EmittedCount);

        // Two accesses per run: one miss + one within-run reuse each. A run-identity failure
        // would let the second run hit the first run's entry (3 hits / 1 miss).
        var structural = StructuralCounts(sharedCache);
        Assert.Equal(4, structural.Requests);
        Assert.Equal(2, structural.Hits);
        Assert.Equal(2, structural.Misses);
        Assert.Equal(2, structural.Stores);
    }

    /// <summary>
    /// Configuring an (otherwise non-binding) cumulative materialization budget switches the
    /// sequence execution strategy for the whole run. One shared cache instance across the
    /// strategy change must serve nothing across runs: the configured-strategy run matches its
    /// fresh oracle, and per-run hit/miss accounting stays symmetric.
    /// </summary>
    [Fact]
    public void SharedCacheAcrossRuns_ConfiguredMaterializationStrategyRun_IsIsolatedFromWarmDefaultRun()
    {
        const string source = """
            X = {
                Data = range(1, 20)
            }
            X.Data.filter({v > 5}).count + X.Data.count
            """;
        var expr = ParseValidProgram(source);
        var sharedCache = new RunScopedZeroArgPropertyResultCache();

        var defaultStrategy = Evaluator.Run(expr, sharedCache);
        Assert.False(defaultStrategy.IsError);
        Assert.Equal([35m], defaultStrategy.Value.ToAtoms());

        var configuredLimits = new EvaluationLimits { MaxMaterializedItems = 10_000 };
        var configuredStrategy = Evaluator.Run(
            expr,
            sharedCache,
            enableLoopOptimization: true,
            configuredLimits);
        Assert.False(configuredStrategy.IsError);
        Assert.Equal([35m], configuredStrategy.Value.ToAtoms());

        var freshConfigured = Evaluator.Run(
            expr,
            new RunScopedZeroArgPropertyResultCache(),
            enableLoopOptimization: true,
            configuredLimits);
        Assert.False(freshConfigured.IsError);
        Assert.Equal(freshConfigured.Value.ToAtoms(), configuredStrategy.Value.ToAtoms());

        var structural = StructuralCounts(sharedCache);
        Assert.Equal(4, structural.Requests);
        Assert.Equal(2, structural.Hits);
        Assert.Equal(2, structural.Misses);
        Assert.Equal(2, structural.Stores);
    }

    // ── deconstruction environment differentials ────────────────────────────

    /// <summary>
    /// Algorithm-environment differential: the same deconstruction group bound under two
    /// different higher-order bindings of <c>f</c> must produce per-call values (two full binds,
    /// no reuse of the first call's bound slots).
    /// </summary>
    [Fact]
    public void Deconstruction_SameGroupUnderDifferentAlgorithmBindings_BindsPerContext()
    {
        const string source = """
            Inc(v) = v + 1
            Dec(v) = v - 1
            Apply(f) = {
                p, q = (f(1), f(10))
                p + q
            }
            Apply(Inc), Apply(Dec)
            """;

        var observations = new EvaluationObservations();
        var (result, _) = Evaluator.RunCountedObserved(ParseValidProgram(source), observations: observations);

        Assert.False(result.IsError);
        Assert.Equal([13m, 9m], result.Value.Value.ToAtoms());
        Assert.Equal(2, observations.DeconstructionFullBindCount);
    }

    /// <summary>
    /// The deconstruction cache carries NO run identity: its correctness against cross-run reuse
    /// is pure lifetime scoping (one <c>RunScopedDeconstructionBindingCache</c> is constructed
    /// per root context and is never host-suppliable). Two runs of the SAME parsed tree share
    /// every key dimension — group token, scope-chain owner identity, and the process-wide empty
    /// root environment singletons — so a lifetime broadening (e.g. a shared cache instance)
    /// would serve run 1's bind to run 2. Each run must perform its own full bind.
    /// </summary>
    [Fact]
    public void Deconstruction_SameTreeAcrossTwoRuns_EachRunBindsFreshly()
    {
        const string source = """
            a, b = (1, 2)
            a + b
            """;
        var expr = ParseValidProgram(source);

        var firstObservations = new EvaluationObservations();
        var (first, _) = Evaluator.RunCountedObserved(expr, observations: firstObservations);
        Assert.False(first.IsError);
        Assert.Equal([3m], first.Value.Value.ToAtoms());
        Assert.Equal(1, firstObservations.DeconstructionFullBindCount);

        var secondObservations = new EvaluationObservations();
        var (second, _) = Evaluator.RunCountedObserved(expr, observations: secondObservations);
        Assert.False(second.IsError);
        Assert.Equal([3m], second.Value.Value.ToAtoms());
        Assert.Equal(1, secondObservations.DeconstructionFullBindCount);
    }

    /// <summary>
    /// Counted-callback differential: one deconstruction group demanded per mapped element must
    /// bind per element (per counted/value callback binding context), never reuse the first
    /// element's slots.
    /// </summary>
    [Fact]
    public void Deconstruction_SameGroupPerMappedElement_BindsPerElement()
    {
        const string source = """
            F(e) = {
                p, q = (e, e * 10)
                p + q
            }
            sum([1, 2].map(F))
            """;

        var observations = new EvaluationObservations();
        var (result, _) = Evaluator.RunCountedObserved(ParseValidProgram(source), observations: observations);

        Assert.False(result.IsError);
        Assert.Equal([33m], result.Value.Value.ToAtoms());
        Assert.Equal(2, observations.DeconstructionFullBindCount);
    }
}
