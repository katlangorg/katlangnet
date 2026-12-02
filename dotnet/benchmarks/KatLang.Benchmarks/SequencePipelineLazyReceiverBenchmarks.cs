using System.Numerics;
using BenchmarkDotNet.Attributes;

namespace KatLang.Benchmarks;

/// <summary>
/// Filter→count fusion ON (<c>Optimized</c>) against OFF (<c>Generic</c>) when the counted filter's receiver
/// is a LIST EVALUATED ON DEMAND (lazy collections, issue #204). <c>Optimized</c> runs the fused route's
/// lazy-receiver branch (<c>SequencePipelineOptimizer.ExecuteLazyFilterCount</c>: each receiver position is
/// found and read, then the predicate runs, with no verdict cells); <c>Generic</c> builds the ordinary
/// <c>filter</c> stage (<c>FilteredList</c>) and counts it (<c>count</c> discovers every position). Both
/// modes evaluate the same prepared root with the run-scoped property cache and the loop optimizer on, as
/// the other sequence-pipeline ON/OFF classes do. The shapes: <c>MappedFilterCount100k</c> counts a
/// 100,000-position <c>map</c> stage (<c>range(1, 100000).map(Inc).filter(Pos).count</c>, every item kept),
/// <c>RepeatedShortMappedFilterCount</c> the same 100,000 items as 100 receivers of 1,000 positions (no list
/// reaches the large-object heap), <c>StackedFilterCount100k</c> a 100,000-candidate <c>filter</c> stage
/// (<c>range(1, 100000).filter(Pos).filter(IsEven).count</c>, 50,000 kept), and
/// <c>RepeatedSharedPrefixFilterCount</c> builds 2,000 fresh instances of the two-consumer audit's small
/// shared-prefix pipeline per run (see <see cref="SequencePipelineLazySharedPrefixBenchmarks"/> for one
/// instance). <c>--sequence-stats</c> proves the route each mode takes and that both make the same callback
/// calls and charge the same budget. Filter: <c>--filter *SequencePipelineLazy*</c>. No <c>[RankColumn]</c>,
/// as in <see cref="SequencePipelineLargeListBenchmarks"/>; the execution order follows
/// <see cref="SequencePipelineModeOrderConfig"/>.
/// </summary>
[MemoryDiagnoser]
[SimpleJob(launchCount: 1, warmupCount: 3, iterationCount: 20, invocationCount: 16)]
[Config(typeof(SequencePipelineModeOrderConfig))]
public class SequencePipelineLazyReceiverBenchmarks
{
	private static readonly BenchmarkScenario MappedFilterCount100kScenario = BenchmarkScenarioCatalog.SequenceLazyMappedFilterCount100k;
	private static readonly BenchmarkScenario RepeatedShortMappedFilterCountScenario = BenchmarkScenarioCatalog.SequenceLazyRepeatedShortMappedFilterCount;
	private static readonly BenchmarkScenario StackedFilterCount100kScenario = BenchmarkScenarioCatalog.SequenceLazyStackedFilterCount100k;
	private static readonly BenchmarkScenario RepeatedSharedPrefixFilterCountScenario = BenchmarkScenarioCatalog.SequenceLazyRepeatedSharedPrefixFilterCount;

	[Params(BenchmarkSequencePipelineMode.Generic, BenchmarkSequencePipelineMode.Optimized)]
	public BenchmarkSequencePipelineMode SequencePipelineMode { get; set; }

	[Benchmark]
	public IReadOnlyList<Decimal128> MappedFilterCount100k() => Run(MappedFilterCount100kScenario);

	[Benchmark]
	public IReadOnlyList<Decimal128> RepeatedShortMappedFilterCount() => Run(RepeatedShortMappedFilterCountScenario);

	[Benchmark]
	public IReadOnlyList<Decimal128> StackedFilterCount100k() => Run(StackedFilterCount100kScenario);

	[Benchmark]
	public IReadOnlyList<Decimal128> RepeatedSharedPrefixFilterCount() => Run(RepeatedSharedPrefixFilterCountScenario);

	private IReadOnlyList<Decimal128> Run(BenchmarkScenario scenario)
		=> KatLangBenchmarkRunner.RunPrepared(
			scenario,
			BenchmarkCacheMode.Stage1,
			BenchmarkLoopMode.Optimized,
			SequencePipelineMode);
}

/// <summary>
/// The two-consumer audit's small shared-prefix case (8ee0a3ce), one instance per run, with fusion ON
/// (<c>Optimized</c>) and OFF (<c>Generic</c>): <c>P = M.take(1)</c> is counted first, then
/// <c>M.take(2).filter{x &gt; 0}.count</c> reads the shared prefix of the map stage <c>M</c> over the filter
/// stage <c>F</c> of a five-element literal. A run takes about 30 µs, so an iteration is 8,192
/// operations (about a quarter of a second); the configuration and the mode order are those of
/// <see cref="SequencePipelineLazyReceiverBenchmarks"/>. Filter: <c>--filter *SequencePipelineLazy*</c>.
/// </summary>
[MemoryDiagnoser]
[SimpleJob(launchCount: 1, warmupCount: 3, iterationCount: 20, invocationCount: 8192)]
[Config(typeof(SequencePipelineModeOrderConfig))]
public class SequencePipelineLazySharedPrefixBenchmarks
{
	private static readonly BenchmarkScenario SharedPrefixFilterCountScenario = BenchmarkScenarioCatalog.SequenceLazySharedPrefixFilterCount;

	[Params(BenchmarkSequencePipelineMode.Generic, BenchmarkSequencePipelineMode.Optimized)]
	public BenchmarkSequencePipelineMode SequencePipelineMode { get; set; }

	[Benchmark]
	public IReadOnlyList<Decimal128> SharedPrefixFilterCount()
		=> KatLangBenchmarkRunner.RunPrepared(
			SharedPrefixFilterCountScenario,
			BenchmarkCacheMode.Stage1,
			BenchmarkLoopMode.Optimized,
			SequencePipelineMode);
}
