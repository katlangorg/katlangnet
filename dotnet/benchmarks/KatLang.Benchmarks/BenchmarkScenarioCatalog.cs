using System.Reflection;
using System.Numerics;

namespace KatLang.Benchmarks;

internal sealed class BenchmarkScenario
{
	public BenchmarkScenario(
		string id,
		string displayName,
		string description,
		string origin,
		string source,
		Decimal128[] expectedAtoms,
		Algorithm preparedRoot)
	{
		Id = id;
		DisplayName = displayName;
		Description = description;
		Origin = origin;
		Source = source;
		ExpectedAtoms = expectedAtoms;
		PreparedRoot = preparedRoot;
	}

	public string Id { get; }

	public string DisplayName { get; }

	public string Description { get; }

	public string Origin { get; }

	public string Source { get; }

	public Decimal128[] ExpectedAtoms { get; }

	public Algorithm PreparedRoot { get; }
}

internal static class BenchmarkScenarioCatalog
{
	private static readonly Lazy<BenchmarkScenario> RepeatedZeroArgPropertyReuseScenario =
		new(() => Load(
			id: "repeated-zero-arg-property-reuse",
			displayName: "Repeated zero-arg property reuse",
			description: "Repeated reuse of a single zero-argument property derived from the existing evaluator regression test.",
			origin: "dotnet/tests/KatLang.Tests/EvaluatorTests.cs (Eval_RepeatedEligiblePropertyWithinSingleRun)",
			resourceName: "KatLang.Benchmarks.Scenarios.repeated-zero-arg-property-reuse.kat",
			expectedAtoms: [1200m]));

	private static readonly Lazy<BenchmarkScenario> ScalarHelperSumCallsScenario =
		new(() => Load(
			id: "scalar-helper-sum-calls",
			displayName: "Scalar helper sum calls",
			description: "A parameterized helper closes over a shared zero-arg sequence sum and is called with distinct scalar arguments.",
			origin: "User-provided benchmark case for repeated lexical helper calls over a shared sum.",
			resourceName: "KatLang.Benchmarks.Scenarios.scalar-helper-sum-calls.kat",
			expectedAtoms: [10103m]));

	private static readonly Lazy<BenchmarkScenario> NestedPropertyChainsScenario =
		new(() => Load(
			id: "nested-property-chains",
			displayName: "Nested property chains",
			description: "Repeated one-hop nested receiver property lookup across multiple contexts (deliberately one hop; dot chains of any depth are legal).",
			origin: "dotnet/tests/KatLang.Tests/EvaluatorTests.cs (Eval_Distinguishes_HigherOrderAlgorithmContexts)",
			resourceName: "KatLang.Benchmarks.Scenarios.nested-property-chains.kat",
			expectedAtoms: [69m]));

	private static readonly Lazy<BenchmarkScenario> SequenceHeavyBuiltinsScenario =
		new(() => Load(
			id: "sequence-heavy-builtins",
			displayName: "Sequence-heavy builtins",
			description: "A map/filter/reduce pipeline based on the tutorial's collection builtin examples.",
			origin: "tutorial.md (range, filter, map, reduce examples)",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-heavy-builtins.kat",
			expectedAtoms: [10746800m]));

	private static readonly Lazy<BenchmarkScenario> PropertyRichSharedSubcomputationsScenario =
		new(() => Load(
			id: "property-rich-shared-subcomputations",
			displayName: "Property-rich shared subcomputations",
			description: "Several dependent properties repeatedly reuse the same intermediate totals and counts.",
			origin: "Derived from the property reuse evaluator tests plus tutorial sequence builtin patterns.",
			resourceName: "KatLang.Benchmarks.Scenarios.property-rich-shared-subcomputations.kat",
			expectedAtoms: [163204m]));

	private static readonly Lazy<BenchmarkScenario> RealisticWhileCalculationScenario =
		new(() => Load(
			id: "realistic-while-calculation",
			displayName: "Realistic while calculation",
			description: "The existing sum-of-multiples loop benchmark exercises while, if, dot-call, and selection together.",
			origin: "dotnet/tests/KatLang.Tests/EvaluatorTests.cs (Eval_While_DotCall_SumMultiplesOf3Or5)",
			resourceName: "KatLang.Benchmarks.Scenarios.realistic-while-calculation.kat",
			expectedAtoms: [233168m]));

	private static readonly Lazy<BenchmarkScenario> GcdWhileLoopScenario =
		new(() => Load(
			id: "gcd-while-loop",
			displayName: "GCD while loop",
			description: "A compact Euclidean GCD loop that repeatedly threads two state values and a continuation flag.",
			origin: "dotnet/tests/KatLang.Tests/EvaluatorTests.cs (Eval_While_GcdDotCall_ProjectsFinalState)",
			resourceName: "KatLang.Benchmarks.Scenarios.gcd-while-loop.kat",
			expectedAtoms: [21m]));

	private static readonly Lazy<BenchmarkScenario> RepeatManyIterationsScenario =
		new(() => Load(
			id: "repeat-many-iterations",
			displayName: "Repeat many iterations",
			description: "A minimal repeat loop that isolates repeated state rebinding overhead across many iterations.",
			origin: "Stage 1 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.repeat-many-iterations.kat",
			expectedAtoms: [20000m]));

	private static readonly Lazy<BenchmarkScenario> NestedCapturedParentLoopScenario =
		new(() => Load(
			id: "nested-captured-parent-loop",
			displayName: "Nested captured parent loop",
			description: "A nested while step that mutates one state value while reading parent parameters and a sibling property.",
			origin: "dotnet/tests/KatLang.Tests/EvaluatorTests.cs (Eval_While_NestedStepUsesMutableStateAndCapturedParentValues)",
			resourceName: "KatLang.Benchmarks.Scenarios.nested-captured-parent-loop.kat",
			expectedAtoms: [2493m]));

	private static readonly Lazy<BenchmarkScenario> MinimalRepeatLoopScenario =
		new(() => Load(
			id: "minimal-repeat-loop",
			displayName: "Minimal repeat loop",
			description: "The exact one-million-iteration repeat loop used to measure Stage 2 slot-bound expression planning.",
			origin: "Stage 2 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.minimal-repeat-loop.kat",
			expectedAtoms: [1000002m]));

	private static readonly Lazy<BenchmarkScenario> MinimalWhileLoopScenario =
		new(() => Load(
			id: "minimal-while-loop",
			displayName: "Minimal while loop",
			description: "The exact one-million-step while loop used to measure Stage 2 slot-bound expression planning.",
			origin: "Stage 2 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.minimal-while-loop.kat",
			expectedAtoms: [1000001m]));

	private static readonly Lazy<BenchmarkScenario> ArithmeticWhileLoopScenario =
		new(() => Load(
			id: "arithmetic-while-loop",
			displayName: "Arithmetic while loop",
			description: "A simple while loop whose continuation multiplies the state value before comparison.",
			origin: "Stage 2 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.arithmetic-while-loop.kat",
			expectedAtoms: [1001m]));

	private static readonly Lazy<BenchmarkScenario> CapturedParentLoopScenario =
		new(() => Load(
			id: "captured-parent-loop",
			displayName: "Captured parent loop",
			description: "A loop whose continuation compares against a captured parent parameter.",
			origin: "Stage 2 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.captured-parent-loop.kat",
			expectedAtoms: [1001m]));

	private static readonly Lazy<BenchmarkScenario> NestedRepeatedCallLoopScenario =
		new(() => Load(
			id: "nested-repeated-call-loop",
			displayName: "Nested repeated call loop",
			description: "An outer repeat loop that calls a small inner while loop on every iteration.",
			origin: "Stage 2 loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.nested-repeated-call-loop.kat",
			expectedAtoms: [1010000m]));

	private static readonly Lazy<BenchmarkScenario> SquareFreeCountInlineLoopScenario =
		new(() => Load(
			id: "square-free-count-inline-loop",
			displayName: "Square-free count inline loop",
			description: "Square-free counting with the inner loop expression written inline.",
			origin: "Stage 3A loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.square-free-count-inline-loop.kat",
			expectedAtoms: [6083m]));

	private static readonly Lazy<BenchmarkScenario> SquareFreeCountLocalTempLoop1000Scenario =
		new(() => Load(
			id: "square-free-count-local-temp-loop-1000",
			displayName: "Square-free count local temp loop 1000",
			description: "Square-free counting with manual repeat and a local K2 property at N=1000.",
			origin: "Stage S2 sequence pipeline comparison benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.square-free-count-local-temp-loop-1000.kat",
			expectedAtoms: [608m]));

	private static readonly Lazy<BenchmarkScenario> SquareFreeCountLocalTempLoopScenario =
		new(() => Load(
			id: "square-free-count-local-temp-loop",
			displayName: "Square-free count local temp loop",
			description: "Square-free counting with the inner loop using a local K2 property.",
			origin: "Stage 3B loop optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.square-free-count-local-temp-loop.kat",
			expectedAtoms: [6083m]));

	private static readonly Lazy<BenchmarkScenario> SequenceFilterCountEvenRangeScenario =
		new(() => Load(
			id: "sequence-filter-count-even-range",
			displayName: "Sequence filter count over range",
			description: "Stage S2 sequence pipeline benchmark for direct range iteration through range(...).filter(IsEven).count at N=10000.",
			origin: "Stage S2 sequence pipeline optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-filter-count-even-range.kat",
			expectedAtoms: [5000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceSquareFreeFilterCount1000Scenario =
		new(() => Load(
			id: "sequence-square-free-filter-count-1000",
			displayName: "Sequence square-free filter count 1000",
			description: "Stage S2 sequence pipeline benchmark for direct range iteration through range(...).filter(IsSquareFree).count at N=1000.",
			origin: "Stage S2 sequence pipeline optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-square-free-filter-count-1000.kat",
			expectedAtoms: [608m]));

	private static readonly Lazy<BenchmarkScenario> SequenceSquareFreeFilterCount10000Scenario =
		new(() => Load(
			id: "sequence-square-free-filter-count-10000",
			displayName: "Sequence square-free filter count 10000",
			description: "Stage S2 sequence pipeline benchmark for direct range iteration through range(...).filter(IsSquareFree).count at N=10000.",
			origin: "Stage S2 sequence pipeline optimization benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-square-free-filter-count-10000.kat",
			expectedAtoms: [6083m]));

	private static readonly Lazy<BenchmarkScenario> SequenceCheapFilterCount100kScenario =
		new(() => Load(
			id: "sequence-cheap-filter-count-100k",
			displayName: "Sequence cheap filter count 100k",
			description: "One count(filter(range(1, 100000), Pos)) with the cheap predicate Pos(n) = n > 0: every item is kept, so the generic composition materializes a source and a kept list at the default 100,000-item ceiling.",
			origin: "Filter-count fusion ON/OFF audit (2026-11-14) and generic-pipeline GC follow-up (2026-11-16).",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-cheap-filter-count-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceRepeatedFilterCount100kScenario =
		new(() => Load(
			id: "sequence-repeated-filter-count-100k",
			displayName: "Sequence repeated filter count 100k",
			description: "The audit program: map(range(1, 20), K).sum where K runs range(1, 100000).filter(IsEven).count, so one run makes 20 pipelines at the 100,000-item ceiling (2,000,000 predicate calls).",
			origin: "Filter-count fusion ON/OFF audit (2026-11-14) and generic-pipeline GC follow-up (2026-11-16).",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-repeated-filter-count-100k.kat",
			expectedAtoms: [1000000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceRepeatedShortFilterCountScenario =
		new(() => Load(
			id: "sequence-repeated-short-filter-count",
			displayName: "Sequence repeated short filter count",
			description: "map(range(1, 2000), K).sum where K runs range(1, 1000).filter(IsEven).count: 2,000 short pipelines with the same 2,000,000 predicate calls as the 100k audit program (per-pipeline overhead, no large lists).",
			origin: "Filter-count fusion ON/OFF audit (2026-11-14) and generic-pipeline GC follow-up (2026-11-16).",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-repeated-short-filter-count.kat",
			expectedAtoms: [1000000m]));

	private const string CollectionResultOrigin = "Collection-builtin result hand-over and numeric views (2026-11-17).";

	private static readonly Lazy<BenchmarkScenario> SequenceRangeCount100kScenario =
		new(() => Load(
			id: "sequence-range-count-100k",
			displayName: "Sequence range count 100k",
			description: "count(range(1, 100000)): the control of the collection-builtin 100k scenarios, which only builds and counts their 100,000-item source.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-range-count-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceTake100kScenario =
		new(() => Load(
			id: "sequence-take-100k",
			displayName: "Sequence take 100k",
			description: "range(1, 100000).take(50000).count: take builds a 50,000-item list from a 100,000-item source.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-take-100k.kat",
			expectedAtoms: [50000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceSkip100kScenario =
		new(() => Load(
			id: "sequence-skip-100k",
			displayName: "Sequence skip 100k",
			description: "range(1, 100000).skip(50000).count: skip builds a 50,000-item list from a 100,000-item source.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-skip-100k.kat",
			expectedAtoms: [50000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceDistinct100kScenario =
		new(() => Load(
			id: "sequence-distinct-100k",
			displayName: "Sequence distinct 100k",
			description: "range(1, 100000).distinct.count: every item is a first occurrence, so distinct hashes 100,000 items and keeps them all.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-distinct-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceOrder100kScenario =
		new(() => Load(
			id: "sequence-order-100k",
			displayName: "Sequence order 100k",
			description: "range(100000, 1).order.first: a stable ascending sort of 100,000 descending numbers (dense whole numbers, so the counting sort since 2026-11-21).",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-order-100k.kat",
			expectedAtoms: [1m]));

	private static readonly Lazy<BenchmarkScenario> SequenceOrderDesc100kScenario =
		new(() => Load(
			id: "sequence-order-desc-100k",
			displayName: "Sequence orderDesc 100k",
			description: "range(1, 100000).orderDesc.first: the reverse of the stable ascending sort of 100,000 ascending numbers (dense whole numbers, so the counting sort since 2026-11-21).",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-order-desc-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceSum100kScenario =
		new(() => Load(
			id: "sequence-sum-100k",
			displayName: "Sequence sum 100k",
			description: "range(1, 100000).sum: the left-to-right sum of 100,000 numbers.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-sum-100k.kat",
			expectedAtoms: [5000050000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceAvg100kScenario =
		new(() => Load(
			id: "sequence-avg-100k",
			displayName: "Sequence avg 100k",
			description: "range(1, 100000).avg: the mean of 100,000 whole numbers (every addition exact, so the sum is divided once).",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-avg-100k.kat",
			expectedAtoms: [50000.5m]));

	private static readonly Lazy<BenchmarkScenario> SequenceMin100kScenario =
		new(() => Load(
			id: "sequence-min-100k",
			displayName: "Sequence min 100k",
			description: "range(100000, 1).min: the minimum of 100,000 numbers.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-min-100k.kat",
			expectedAtoms: [1m]));

	private static readonly Lazy<BenchmarkScenario> SequenceMax100kScenario =
		new(() => Load(
			id: "sequence-max-100k",
			displayName: "Sequence max 100k",
			description: "range(1, 100000).max: the maximum of 100,000 numbers.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-max-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceMapSum100kScenario =
		new(() => Load(
			id: "sequence-map-sum-100k",
			displayName: "Sequence map sum 100k",
			description: "range(1, 100000).map(Inc).sum with Inc(n) = n + 1: a generic map of 100,000 items whose list is summed.",
			origin: CollectionResultOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-map-sum-100k.kat",
			expectedAtoms: [5000150000m]));

	private const string LargeObjectOrigin = "Collection-builtin large-object follow-ups (2026-11-18).";

	private static readonly Lazy<BenchmarkScenario> SequenceAtoms100kScenario =
		new(() => Load(
			id: "sequence-atoms-100k",
			displayName: "Sequence atoms 100k",
			description: "range(1, 100000).atoms.count: atoms collects the 100,000 numbers of a flat list and builds a 100,000-item list.",
			origin: LargeObjectOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-atoms-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceRetainedTake100kScenario =
		new(() => Load(
			id: "sequence-retained-take-100k",
			displayName: "Sequence retained take 100k",
			description: "Prefix(range(1, 100000)*) with Prefix(*xs) = take(xs, 50000).count: take observes the retained collector xs (NEED-07) and builds a 50,000-item list from its cells.",
			origin: LargeObjectOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-retained-take-100k.kat",
			expectedAtoms: [50000m]));

	private static readonly Lazy<BenchmarkScenario> SequencePropertyFilterCount100kScenario =
		new(() => Load(
			id: "sequence-property-filter-count-100k",
			displayName: "Sequence property filter count 100k",
			description: "R.filter(Pos).count with R = range(1, 100000) and Pos(n) = n > 0: a filter→count pipeline whose source is a property, not a written range, so the fused strategy reads the receiver through its dot-receiver adapter.",
			origin: LargeObjectOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-property-filter-count-100k.kat",
			expectedAtoms: [100000m]));

	private const string LazyReceiverOrigin = "Lazy-receiver filter→count fusion measurement (2026-12-02), after the two-consumer audit at 8ee0a3ce.";

	private static readonly Lazy<BenchmarkScenario> SequenceLazySharedPrefixFilterCountScenario =
		new(() => Load(
			id: "sequence-lazy-shared-prefix-filter-count",
			displayName: "Sequence lazy shared-prefix filter count",
			description: "The two-consumer audit's fused row without host operations: P = M.take(1) is counted first, then M.take(2).filter{x > 0}.count reads the shared prefix of the map stage M over the filter stage F of a five-element literal; the receiver M.take(2) is a list evaluated on demand.",
			origin: LazyReceiverOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-lazy-shared-prefix-filter-count.kat",
			expectedAtoms: [1m, 2m, 202m, 204m]));

	private static readonly Lazy<BenchmarkScenario> SequenceLazyRepeatedSharedPrefixFilterCountScenario =
		new(() => Load(
			id: "sequence-lazy-repeated-shared-prefix-filter-count",
			displayName: "Sequence lazy repeated shared-prefix filter count",
			description: "range(1, 2000).map(Round).sum where each Round(i) builds a fresh instance of the shared-prefix pipeline over [S(i), …, S(i + 3), 1 / 0] and adds P.count and M.take(2).filter{x > 0}.count: 2,000 small lazy-receiver pipelines per run.",
			origin: LazyReceiverOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-lazy-repeated-shared-prefix-filter-count.kat",
			expectedAtoms: [6000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceLazyMappedFilterCount100kScenario =
		new(() => Load(
			id: "sequence-lazy-mapped-filter-count-100k",
			displayName: "Sequence lazy mapped filter count 100k",
			description: "range(1, 100000).map(Inc).filter(Pos).count with Inc(n) = n + 1 and Pos(n) = n > 0: the receiver is a 100,000-position map stage, a list evaluated on demand, and every item is kept.",
			origin: LazyReceiverOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-lazy-mapped-filter-count-100k.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceLazyRepeatedShortMappedFilterCountScenario =
		new(() => Load(
			id: "sequence-lazy-repeated-short-mapped-filter-count",
			displayName: "Sequence lazy repeated short mapped filter count",
			description: "map(range(1, 100), K).sum where K runs range(1, 1000).map(Inc).filter(Pos).count: 100 lazy map-stage receivers of 1,000 positions, the same 100,000 mapper and predicate calls as the 100k shape without a large list.",
			origin: LazyReceiverOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-lazy-repeated-short-mapped-filter-count.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceLazyStackedFilterCount100kScenario =
		new(() => Load(
			id: "sequence-lazy-stacked-filter-count-100k",
			displayName: "Sequence lazy stacked filter count 100k",
			description: "range(1, 100000).filter(Pos).filter(IsEven).count: the receiver is a filter stage over the range (a list whose positions are found by discovery) that keeps all 100,000 items; the counted filter keeps 50,000.",
			origin: LazyReceiverOrigin,
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-lazy-stacked-filter-count-100k.kat",
			expectedAtoms: [50000m]));

	private static readonly Lazy<BenchmarkScenario> SequenceOrderFraction100kScenario =
		new(() => Load(
			id: "sequence-order-fraction-100k",
			displayName: "Sequence order fraction 100k",
			description: "range(100000, 1).map(Eighth).order.first with Eighth(n) = n / 8 exercises the comparison sort on 100,000 descending values, including fractions.",
			origin: "Order counting sort for dense whole numbers (2026-11-21).",
			resourceName: "KatLang.Benchmarks.Scenarios.sequence-order-fraction-100k.kat",
			expectedAtoms: [0.125m]));

	private static readonly Lazy<BenchmarkScenario> DispatchNonCandidateCallsScenario =
		new(() => Load(
			id: "dispatch-non-candidate-calls",
			displayName: "Dispatch non-candidate calls",
			description: "M15 sequence-pipeline dispatch benchmark: 100000 ordinary plain calls that are never pipeline candidates, so each iteration pays one recognition probe and nothing more.",
			origin: "M15 sequence pipeline dispatch benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.dispatch-non-candidate-calls.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> DispatchNonCandidateDotCallsScenario =
		new(() => Load(
			id: "dispatch-non-candidate-dot-calls",
			displayName: "Dispatch non-candidate dot-calls",
			description: "M15 sequence-pipeline dispatch benchmark: 100000 ordinary dot-calls that are never pipeline candidates, so each iteration pays one recognition probe and nothing more.",
			origin: "M15 sequence pipeline dispatch benchmark case.",
			resourceName: "KatLang.Benchmarks.Scenarios.dispatch-non-candidate-dot-calls.kat",
			expectedAtoms: [100000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteSuppliedPipelineLoopProgramScenario =
		new(() => Load(
			id: "persite-supplied-pipeline-loop-program",
			displayName: "Per-site supplied pipeline in a loop program",
			description: "S1 workload: Id(count(filter(range(1, 20000), IsEven))) in a program that also spells a loop (Unused(s) = s.while), so the run is loop-only and J7 per-site retention decides whether the supplied pipeline is a plan.",
			origin: "S1 (task 849017db, 2026-10-17) and J7 per-site retention (2026-11-09).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-supplied-pipeline-loop-program.kat",
			expectedAtoms: [10000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteSuppliedPipelineControlScenario =
		new(() => Load(
			id: "persite-supplied-pipeline-control",
			displayName: "Per-site supplied pipeline control",
			description: "Loop-free control of the S1 workload: the same supplied pipeline in a META-free program, which never retains plans.",
			origin: "S1 (task 849017db, 2026-10-17) and J7 per-site retention (2026-11-09).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-supplied-pipeline-control.kat",
			expectedAtoms: [10000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteNestedIdLoop1000Scenario =
		new(() => Load(
			id: "persite-nested-id-loop-1000",
			displayName: "Per-site nested Id loop 1000",
			description: "P1 workload: S(x) = Id(Id(Id(x + 1))), x < 1000 / S(0).while, two supplied calls per transition (2001 plans under full retention, 1 under per-site retention).",
			origin: "P1 (task 150a158f, 2026-10-20) and J7 per-site retention (2026-11-09).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-nested-id-loop-1000.kat",
			expectedAtoms: [1000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteNestedIdControl1000Scenario =
		new(() => Load(
			id: "persite-nested-id-control-1000",
			displayName: "Per-site nested Id control 1000",
			description: "Loop-free control of the P1 workload: the same nested Id calls once per item of a 1000-item map in a META-free program.",
			origin: "P1 (task 150a158f, 2026-10-20) and J7 per-site retention (2026-11-09).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-nested-id-control-1000.kat",
			expectedAtoms: [1000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteIfCalleeLoop1000Scenario =
		new(() => Load(
			id: "persite-if-callee-loop-1000",
			displayName: "Per-site if callee loop 1000",
			description: "Builtin-aware transport workload: F(x) = if(x > 0, x, 0) receives the supplied G(n) once per loop transition; F hands its parameter only to the value-only builtin if, so the supplied call is not a plan (1 plan per run, the loop step).",
			origin: "Builtin-aware per-site transport (B9, 0eed993a, 2026-11-10).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-if-callee-loop-1000.kat",
			expectedAtoms: [1000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteIfCalleePlannedBaseline1000Scenario =
		new(() => Load(
			id: "persite-if-callee-planned-baseline-1000",
			displayName: "Per-site if callee planned baseline 1000",
			description: "Non-eligible twin of the if callee loop: an unread local property Keep = Pass(x) transports F's parameter to a user callable, so the supplied G(n) stays a plan (1001 plans per run) while the executed work is the same.",
			origin: "Builtin-aware per-site transport (B9, 0eed993a, 2026-11-10).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-if-callee-planned-baseline-1000.kat",
			expectedAtoms: [1000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteCountCalleeLoop1000Scenario =
		new(() => Load(
			id: "persite-count-callee-loop-1000",
			displayName: "Per-site count callee loop 1000",
			description: "Builtin-aware transport workload: F(xs) = count(xs) receives the supplied range(1, 3) once per loop transition; F hands its parameter only to the value-only builtin count, so the supplied call is not a plan (1 plan per run, the loop step).",
			origin: "Builtin-aware per-site transport (B9, 0eed993a, 2026-11-10).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-count-callee-loop-1000.kat",
			expectedAtoms: [1000m]));

	private static readonly Lazy<BenchmarkScenario> PerSiteCountCalleePlannedBaseline1000Scenario =
		new(() => Load(
			id: "persite-count-callee-planned-baseline-1000",
			displayName: "Per-site count callee planned baseline 1000",
			description: "Non-eligible twin of the count callee loop: an unread local property Keep = Pass(xs) transports F's parameter to a user callable, so the supplied range(1, 3) stays a plan (1001 plans per run) while the executed work is the same.",
			origin: "Builtin-aware per-site transport (B9, 0eed993a, 2026-11-10).",
			resourceName: "KatLang.Benchmarks.Scenarios.persite-count-callee-planned-baseline-1000.kat",
			expectedAtoms: [1000m]));

	public static BenchmarkScenario PerSiteIfCalleeLoop1000 => PerSiteIfCalleeLoop1000Scenario.Value;

	public static BenchmarkScenario PerSiteIfCalleePlannedBaseline1000 => PerSiteIfCalleePlannedBaseline1000Scenario.Value;

	public static BenchmarkScenario PerSiteCountCalleeLoop1000 => PerSiteCountCalleeLoop1000Scenario.Value;

	public static BenchmarkScenario PerSiteCountCalleePlannedBaseline1000 => PerSiteCountCalleePlannedBaseline1000Scenario.Value;

	public static BenchmarkScenario PerSiteSuppliedPipelineLoopProgram => PerSiteSuppliedPipelineLoopProgramScenario.Value;

	public static BenchmarkScenario PerSiteSuppliedPipelineControl => PerSiteSuppliedPipelineControlScenario.Value;

	public static BenchmarkScenario PerSiteNestedIdLoop1000 => PerSiteNestedIdLoop1000Scenario.Value;

	public static BenchmarkScenario PerSiteNestedIdControl1000 => PerSiteNestedIdControl1000Scenario.Value;

	public static BenchmarkScenario RepeatedZeroArgPropertyReuse => RepeatedZeroArgPropertyReuseScenario.Value;

	public static BenchmarkScenario ScalarHelperSumCalls => ScalarHelperSumCallsScenario.Value;

	public static BenchmarkScenario NestedPropertyChains => NestedPropertyChainsScenario.Value;

	public static BenchmarkScenario SequenceHeavyBuiltins => SequenceHeavyBuiltinsScenario.Value;

	public static BenchmarkScenario PropertyRichSharedSubcomputations => PropertyRichSharedSubcomputationsScenario.Value;

	public static BenchmarkScenario RealisticWhileCalculation => RealisticWhileCalculationScenario.Value;

	public static BenchmarkScenario GcdWhileLoop => GcdWhileLoopScenario.Value;

	public static BenchmarkScenario RepeatManyIterations => RepeatManyIterationsScenario.Value;

	public static BenchmarkScenario NestedCapturedParentLoop => NestedCapturedParentLoopScenario.Value;

	public static BenchmarkScenario MinimalRepeatLoop => MinimalRepeatLoopScenario.Value;

	public static BenchmarkScenario MinimalWhileLoop => MinimalWhileLoopScenario.Value;

	public static BenchmarkScenario ArithmeticWhileLoop => ArithmeticWhileLoopScenario.Value;

	public static BenchmarkScenario CapturedParentLoop => CapturedParentLoopScenario.Value;

	public static BenchmarkScenario NestedRepeatedCallLoop => NestedRepeatedCallLoopScenario.Value;

	public static BenchmarkScenario SquareFreeCountInlineLoop => SquareFreeCountInlineLoopScenario.Value;

	public static BenchmarkScenario SquareFreeCountLocalTempLoop1000 => SquareFreeCountLocalTempLoop1000Scenario.Value;

	public static BenchmarkScenario SquareFreeCountLocalTempLoop => SquareFreeCountLocalTempLoopScenario.Value;

	public static BenchmarkScenario SequenceFilterCountEvenRange => SequenceFilterCountEvenRangeScenario.Value;

	public static BenchmarkScenario SequenceSquareFreeFilterCount1000 => SequenceSquareFreeFilterCount1000Scenario.Value;

	public static BenchmarkScenario SequenceSquareFreeFilterCount10000 => SequenceSquareFreeFilterCount10000Scenario.Value;

	public static BenchmarkScenario SequenceCheapFilterCount100k => SequenceCheapFilterCount100kScenario.Value;

	public static BenchmarkScenario SequenceRepeatedFilterCount100k => SequenceRepeatedFilterCount100kScenario.Value;

	public static BenchmarkScenario SequenceRepeatedShortFilterCount => SequenceRepeatedShortFilterCountScenario.Value;

	public static BenchmarkScenario SequenceRangeCount100k => SequenceRangeCount100kScenario.Value;

	public static BenchmarkScenario SequenceTake100k => SequenceTake100kScenario.Value;

	public static BenchmarkScenario SequenceSkip100k => SequenceSkip100kScenario.Value;

	public static BenchmarkScenario SequenceDistinct100k => SequenceDistinct100kScenario.Value;

	public static BenchmarkScenario SequenceOrder100k => SequenceOrder100kScenario.Value;

	public static BenchmarkScenario SequenceOrderDesc100k => SequenceOrderDesc100kScenario.Value;

	public static BenchmarkScenario SequenceSum100k => SequenceSum100kScenario.Value;

	public static BenchmarkScenario SequenceAvg100k => SequenceAvg100kScenario.Value;

	public static BenchmarkScenario SequenceMin100k => SequenceMin100kScenario.Value;

	public static BenchmarkScenario SequenceMax100k => SequenceMax100kScenario.Value;

	public static BenchmarkScenario SequenceMapSum100k => SequenceMapSum100kScenario.Value;

	public static BenchmarkScenario SequenceAtoms100k => SequenceAtoms100kScenario.Value;

	public static BenchmarkScenario SequenceRetainedTake100k => SequenceRetainedTake100kScenario.Value;

	public static BenchmarkScenario SequencePropertyFilterCount100k => SequencePropertyFilterCount100kScenario.Value;

	public static BenchmarkScenario SequenceLazySharedPrefixFilterCount => SequenceLazySharedPrefixFilterCountScenario.Value;

	public static BenchmarkScenario SequenceLazyRepeatedSharedPrefixFilterCount => SequenceLazyRepeatedSharedPrefixFilterCountScenario.Value;

	public static BenchmarkScenario SequenceLazyMappedFilterCount100k => SequenceLazyMappedFilterCount100kScenario.Value;

	public static BenchmarkScenario SequenceLazyRepeatedShortMappedFilterCount => SequenceLazyRepeatedShortMappedFilterCountScenario.Value;

	public static BenchmarkScenario SequenceLazyStackedFilterCount100k => SequenceLazyStackedFilterCount100kScenario.Value;

	public static BenchmarkScenario SequenceOrderFraction100k => SequenceOrderFraction100kScenario.Value;

	public static BenchmarkScenario DispatchNonCandidateCalls => DispatchNonCandidateCallsScenario.Value;

	public static BenchmarkScenario DispatchNonCandidateDotCalls => DispatchNonCandidateDotCallsScenario.Value;

	private static BenchmarkScenario Load(
		string id,
		string displayName,
		string description,
		string origin,
		string resourceName,
		Decimal128[] expectedAtoms)
	{
		var source = ReadResourceText(resourceName);
		var parseResult = Parser.Parse(source);
		var parseErrors = parseResult.Diagnostics
			.Where(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error)
			.Select(diagnostic => diagnostic.Message)
			.ToArray();

		if (parseErrors.Length > 0)
		{
			throw new InvalidOperationException(
				$"Benchmark scenario '{id}' failed to parse:{Environment.NewLine}{string.Join(Environment.NewLine, parseErrors)}");
		}

		IReadOnlyList<Decimal128> fullRunAtoms;
		try
		{
			fullRunAtoms = KatLangEngine.EvaluateToAtoms(source);
		}
		catch (KatLangException ex)
		{
			throw new InvalidOperationException($"Benchmark scenario '{id}' failed in KatLangEngine.", ex);
		}

		AssertExpectedAtoms(id, "parse+eval", expectedAtoms, fullRunAtoms);

		var preparedRun = Evaluator.RunFlat(new Expr.AlgorithmExpr(parseResult.Root));
		if (preparedRun.IsError)
		{
			throw new InvalidOperationException(
				$"Benchmark scenario '{id}' failed in prepared evaluation: {preparedRun.Error}");
		}

		AssertExpectedAtoms(id, "prepared eval", expectedAtoms, preparedRun.Value);

		return new BenchmarkScenario(
			id,
			displayName,
			description,
			origin,
			source,
			expectedAtoms,
			parseResult.Root);
	}

	private static void AssertExpectedAtoms(
		string id,
		string stage,
		IReadOnlyList<Decimal128> expectedAtoms,
		IReadOnlyList<Decimal128> actualAtoms)
	{
		if (expectedAtoms.SequenceEqual(actualAtoms))
		{
			return;
		}

		throw new InvalidOperationException(
			$"Benchmark scenario '{id}' produced unexpected atoms during {stage}. Expected [{string.Join(", ", expectedAtoms)}] but got [{string.Join(", ", actualAtoms)}].");
	}

	private static string ReadResourceText(string resourceName)
	{
		using var stream = Assembly.GetExecutingAssembly().GetManifestResourceStream(resourceName);
		if (stream is null)
		{
			throw new InvalidOperationException($"Embedded benchmark scenario resource '{resourceName}' was not found.");
		}

		using var reader = new StreamReader(stream);
		return reader.ReadToEnd();
	}
}
