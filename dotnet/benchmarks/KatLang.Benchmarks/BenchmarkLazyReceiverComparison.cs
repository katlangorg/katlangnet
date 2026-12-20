using System.Globalization;
using System.Numerics;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Sequences;

namespace KatLang.Benchmarks;

/// <summary>
/// The part of <c>--sequence-stats</c> that checks the complete-receiver comparison of
/// <see cref="SequencePipelineLazyReceiverBenchmarks"/> and <see cref="SequencePipelineLazySharedPrefixBenchmarks"/>:
/// for each scenario and each mode it proves the route (the fused complete-receiver branch, source execution
/// "eager source collection", in <c>Optimized</c>; no fusion in <c>Generic</c>) and shows that both modes do the
/// same work — the same result, the same number of calls of every callback, and the same run budget (steps,
/// expression checkpoints, peak depth, materialized items). A callback's calls are counted on a twin of the
/// scenario in which that ONE callback also calls the native <c>tick()</c> and the output ends with a final
/// <c>tick()</c>, so the final value is one more than the calls. Any disagreement throws, so a rerun that prints
/// the report has checked it. The timed benchmarks run the uninstrumented scenarios with no diagnostic sink.
/// </summary>
internal static class BenchmarkLazyReceiverComparison
{
	private const string CompleteSourceExecution = "eager source collection";
	private const string DisabledReason = "sequence pipeline optimization disabled";

	private static readonly Instrumentation[] SharedPrefixCallbacks =
	[
		new("S", "S(k) = k", "S(k) = k + 0 * tick()"),
		new("Keep", "Keep(n) = n mod 2 == 0", "Keep(n) = n mod 2 == 0 + 0 * tick()"),
		new("Project", "Project(n) = 200 + n", "Project(n) = 200 + n + 0 * tick()"),
		new("{x > 0}", "{x > 0}", "{x > 0 + 0 * tick()}"),
	];

	private static readonly Instrumentation[] MappedCallbacks =
	[
		new("Inc", "Inc(n) = n + 1", "Inc(n) = n + 1 + 0 * tick()"),
		new("Pos", "Pos(n) = n > 0", "Pos(n) = n > 0 + 0 * tick()"),
	];

	private static Probe[] Probes =>
	[
		new(BenchmarkScenarioCatalog.SequenceLazySharedPrefixFilterCount, FusedPipelines: 1, SharedPrefixCallbacks),
		new(BenchmarkScenarioCatalog.SequenceLazyRepeatedSharedPrefixFilterCount, FusedPipelines: 2000,
			[.. SharedPrefixCallbacks, new("Round", "P.count + M.take(2)", "0 * tick() + P.count + M.take(2)")]),
		new(BenchmarkScenarioCatalog.SequenceLazyMappedFilterCount100k, FusedPipelines: 1, MappedCallbacks),
		new(BenchmarkScenarioCatalog.SequenceLazyRepeatedShortMappedFilterCount, FusedPipelines: 100,
			[.. MappedCallbacks, new("K", "k * 0", "k * 0 + 0 * tick()")]),
		new(
			BenchmarkScenarioCatalog.SequenceLazyStackedFilterCount100k,
			FusedPipelines: 1,
			[
				new("Pos", "Pos(n) = n > 0", "Pos(n) = n > 0 + 0 * tick()"),
				new("IsEven", "IsEven(n) = n mod 2 == 0", "IsEven(n) = n mod 2 == 0 + 0 * tick()"),
			]),
	];

	public static void WriteReport()
	{
		Console.WriteLine("Complete-receiver filter-count comparison (cache Stage1, loop optimizer on, the same prepared root in both modes)");
		Console.WriteLine("Per mode: fusion hits/fallbacks, fallback reasons and source execution, result, calls of each callback, budget");
		Console.WriteLine();

		foreach (var probe in Probes)
		{
			Console.WriteLine(probe.Scenario.Id);
			var generic = Observe(probe, BenchmarkSequencePipelineMode.Generic);
			var optimized = Observe(probe, BenchmarkSequencePipelineMode.Optimized);
			WriteObservation(BenchmarkSequencePipelineMode.Generic, generic);
			WriteObservation(BenchmarkSequencePipelineMode.Optimized, optimized);

			// With a collector attached, Generic records each pipeline it meets as a fallback whose only reason
			// is the disabled optimization; it fuses nothing.
			if (generic.Hits != 0 || generic.Fallbacks != probe.FusedPipelines || generic.FallbackReasons != DisabledReason)
			{
				throw new InvalidOperationException(
					$"Complete-receiver scenario '{probe.Scenario.Id}': Generic did not take the generic route for every pipeline ({generic.Hits} hits, {generic.Fallbacks} fallbacks: {generic.FallbackReasons}).");
			}
			if (optimized.Hits != probe.FusedPipelines || optimized.Fallbacks != 0 || optimized.SourceExecutions != CompleteSourceExecution)
			{
				throw new InvalidOperationException(
					$"Complete-receiver scenario '{probe.Scenario.Id}': Optimized did not run the complete-receiver branch for every pipeline ({optimized.Hits} hits of {probe.FusedPipelines}, {optimized.Fallbacks} fallbacks, source execution '{optimized.SourceExecutions}').");
			}

			if (!generic.Callbacks.SequenceEqual(optimized.Callbacks) || generic.Budget != optimized.Budget)
				throw new InvalidOperationException($"Complete-receiver scenario '{probe.Scenario.Id}': the two modes did different work (callbacks or budget differ).");

			Console.WriteLine("  agree: result, callback calls and budget");
			Console.WriteLine();
		}
	}

	private static Observation Observe(Probe probe, BenchmarkSequencePipelineMode mode)
	{
		var (route, resultAtoms, budget) = Run(probe.Scenario.PreparedRoot, probe, mode, countingCallback: false);

		var callbacks = new List<(string Name, long Calls)>();
		foreach (var callback in probe.Callbacks)
		{
			var source = probe.Scenario.Source.ReplaceLineEndings("\n").TrimEnd('\n');
			if (CountOccurrences(source, callback.Written) != 1)
				throw new InvalidOperationException($"Complete-receiver scenario '{probe.Scenario.Id}': '{callback.Written}' does not occur exactly once.");
			var twin = source.Replace(callback.Written, callback.Counted, StringComparison.Ordinal) + ", tick()\n";
			var parsed = Parser.Parse(twin);
			if (parsed.Diagnostics.Any(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error))
				throw new InvalidOperationException($"Complete-receiver twin of '{probe.Scenario.Id}' counting {callback.Name} failed to parse.");

			var (twinRoute, atoms, _) = Run(parsed.Root, probe, mode, countingCallback: true);
			if (twinRoute != route)
				throw new InvalidOperationException($"Counting {callback.Name} changed the route for '{probe.Scenario.Id}' ({mode}).");
			callbacks.Add((callback.Name, (long)atoms[^1] - 1));
		}

		return new Observation(
			route.Hits,
			route.Fallbacks,
			route.FallbackReasons,
			route.SourceExecutions,
			string.Join(", ", resultAtoms),
			callbacks,
			budget);
	}

	// One run with the benchmark's settings (Stage1 cache, loop optimizer on) and a diagnostics collector. The
	// atoms must start with the expected ones (a counted twin appends its final tick).
	private static (Route Route, IReadOnlyList<Decimal128> Atoms, BudgetCounters Budget) Run(
		Algorithm root,
		Probe probe,
		BenchmarkSequencePipelineMode mode,
		bool countingCallback)
	{
		var diagnostics = new SequencePipelineDiagnostics();
		var (result, budget) = Evaluator.RunCountedObserved(
			new Expr.AlgorithmExpr(root),
			enableOptimizations: mode == BenchmarkSequencePipelineMode.Optimized,
			zeroArgPropertyResultCache: new RunScopedZeroArgPropertyResultCache(),
			sequenceDiagnostics: diagnostics,
			enableLoopOptimization: true);
		if (result.IsError)
			throw new InvalidOperationException($"Complete-receiver run '{probe.Scenario.Id}' ({mode}) failed: {result.Error}");

		var atoms = result.Value.Value.ToHostAtoms();
		var expected = probe.Scenario.ExpectedAtoms;
		if (atoms.Count != expected.Length + (countingCallback ? 1 : 0) || !atoms.Take(expected.Length).SequenceEqual(expected))
			throw new InvalidOperationException($"Complete-receiver run '{probe.Scenario.Id}' ({mode}) produced [{string.Join(", ", atoms)}].");

		var stats = diagnostics.GetSnapshot();
		var executions = string.Join(
			"; ",
			stats.Pipelines.Where(pipeline => pipeline.Optimized).Select(pipeline => pipeline.SourceExecution).Distinct(StringComparer.Ordinal));
		var reasons = string.Join("; ", stats.FallbackReasons.Keys.Order(StringComparer.Ordinal));
		var route = new Route(stats.FilterCountFusionHits, stats.FilterCountFusionFallbacks, reasons.Length == 0 ? "-" : reasons, executions.Length == 0 ? "-" : executions);
		return (route, atoms, new BudgetCounters(budget.ConsumedSteps, budget.ConsumedExpressionCheckpoints, budget.PeakDepth, budget.MaterializedItems));
	}

	private static void WriteObservation(BenchmarkSequencePipelineMode mode, Observation observation)
	{
		var callbacks = string.Join(" ", observation.Callbacks.Select(callback => $"{callback.Name}={callback.Calls}"));
		Console.WriteLine(string.Create(
			CultureInfo.InvariantCulture,
			$"  {mode,-9} | hit={observation.Hits}/fb={observation.Fallbacks} reasons: {observation.FallbackReasons} | source execution: {observation.SourceExecutions} | result [{observation.Result}] | calls {callbacks} | steps={observation.Budget.Steps} checkpoints={observation.Budget.Checkpoints} peakDepth={observation.Budget.PeakDepth} materializedItems={observation.Budget.MaterializedItems}"));
	}

	private static int CountOccurrences(string text, string value)
	{
		var count = 0;
		for (var index = text.IndexOf(value, StringComparison.Ordinal); index >= 0; index = text.IndexOf(value, index + value.Length, StringComparison.Ordinal))
			count++;
		return count;
	}

	/// <summary>One callback of a scenario: its written text and the same text that also calls <c>tick()</c>.</summary>
	private sealed record Instrumentation(string Name, string Written, string Counted);

	private sealed record Probe(BenchmarkScenario Scenario, long FusedPipelines, Instrumentation[] Callbacks);

	private sealed record Route(long Hits, long Fallbacks, string FallbackReasons, string SourceExecutions);

	private readonly record struct BudgetCounters(long Steps, long Checkpoints, int PeakDepth, long MaterializedItems);

	private sealed record Observation(
		long Hits,
		long Fallbacks,
		string FallbackReasons,
		string SourceExecutions,
		string Result,
		IReadOnlyList<(string Name, long Calls)> Callbacks,
		BudgetCounters Budget);
}
