using System.Numerics;
using KatLang.Evaluation.Caching;
using KatLang.Rendering;

namespace KatLang.Tests;

/// <summary>
/// The six established execution routes of a source program — the sync and async engines, the
/// engine's genuinely suspending async twin, the generic and the optimized evaluator, and the forced
/// async twin — observed as one comparable record, for the suites that pin a behavior on every route
/// (<see cref="SiblingDependencyCycleTests"/>, <see cref="InferredParameterOutputValidationTests"/>,
/// <see cref="BuiltinArityRenderingParityTests"/>). A source the front end rejects is observed on
/// every route as its front-end errors: the engines' <see cref="RunResult.ParseFailure"/>, and the
/// parse result the evaluator routes would otherwise evaluate. <c>tock()</c> and <c>trace(x)</c>
/// are host operations that log every call (suspending on the twin routes), so the host-call log is
/// part of every observation.
/// <para>Use the native <c>tick()</c> for a run-local numeric counter. Keep <c>tock()</c> when the
/// assertion needs the ordered host-call log or genuine host suspension; bare host-operation reads
/// also have different value semantics from the invocation-required builtin.</para>
/// </summary>
internal static class SixRouteAgreement
{
    internal enum Route
    {
        /// <summary>The oracle: <see cref="KatLangEngine.Run"/>.</summary>
        EngineSync,

        /// <summary><see cref="KatLangEngine.RunAsync"/> with synchronous host operations.</summary>
        EngineAsync,

        /// <summary><see cref="KatLangEngine.RunAsync"/> with genuinely suspending host operations: the async twin.</summary>
        EngineAsyncTwin,

        /// <summary>The generic evaluator (optimizations disabled).</summary>
        Generic,

        /// <summary>The optimized evaluator (loop planning and sequence fusion enabled).</summary>
        Optimized,

        /// <summary>The async twin forced by an async-capable property cache, with suspending host operations.</summary>
        ForcedTwin,
    }

    internal static readonly Route[] Routes = Enum.GetValues<Route>();

    /// <summary>
    /// One route's outcome: <see cref="Kind"/> is <c>ok</c>, <c>err</c> (evaluation failure),
    /// <c>parse</c> (front-end failure) or <c>none</c>; <see cref="Errors"/> renders every error as
    /// <c>Code: message @ span</c>.
    /// </summary>
    internal sealed record Observation(string Kind, string? Value, IReadOnlyList<string> Errors, IReadOnlyList<string> HostCalls)
    {
        public bool AgreesWith(Observation other)
            => Kind == other.Kind
                && Value == other.Value
                && Errors.SequenceEqual(other.Errors)
                && HostCalls.SequenceEqual(other.HostCalls);

        public override string ToString()
            => $"{Kind} {Value} errors=[{string.Join(" | ", Errors)}] host=[{string.Join(",", HostCalls)}]";
    }

    private sealed class HostLog
    {
        private int _ticks;

        public List<string> Calls { get; } = [];

        public Result Tick()
        {
            var tock = Interlocked.Increment(ref _ticks);
            lock (Calls)
                Calls.Add($"tock#{tock}");
            return new Result.Atom((Decimal128)tock);
        }

        public Result Trace(Result value)
        {
            lock (Calls)
                Calls.Add($"trace({Neutral(value)})");
            return value;
        }
    }

    private static HostOperations OperationsFor(HostLog log, bool suspending)
        => suspending
            ? HostOperations.Create(
                HostOperation.CreateAsync("tock", async (_, _) => { await Task.Yield(); return log.Tick(); }),
                HostOperation.CreateAsync("trace", async (args, _) => { await Task.Yield(); return log.Trace(args[0]); }, "x"))
            : HostOperations.Create(
                HostOperation.Create("tock", (_, _) => log.Tick()),
                HostOperation.Create("trace", (args, _) => log.Trace(args[0]), "x"));

    /// <summary>
    /// Observes <paramref name="source"/> on <paramref name="route"/>. Values are rendered by
    /// <paramref name="render"/> when given (a suite that compares representation exactly, such
    /// as <see cref="NumericRepresentativeSelectionTests"/>), otherwise by <see cref="Neutral"/>.
    /// <paramref name="randomSeed"/> and <paramref name="limits"/> configure every route alike
    /// (<see cref="RunOptions.RandomSeed"/> / <see cref="RunOptions.EvaluationLimits"/> on the
    /// engines, the matching evaluator arguments elsewhere).
    /// </summary>
    internal static async Task<Observation> ObserveAsync(
        Route route,
        string source,
        Func<Result, string>? render = null,
        long? randomSeed = null,
        EvaluationLimits? limits = null)
        => await ObserveAsync(route, source, render, randomSeed, limits, hostTree: false);

    // `hostTree`: an evaluator route evaluates the tree of a program whose only front-end errors are never-passing reads.
    private static async Task<Observation> ObserveAsync(
        Route route,
        string source,
        Func<Result, string>? render,
        long? randomSeed,
        EvaluationLimits? limits,
        bool hostTree)
    {
        render ??= Neutral;
        var log = new HostLog();
        var options = new RunOptions
        {
            HostOperations = OperationsFor(log, route is Route.EngineAsyncTwin or Route.ForcedTwin),
            RandomSeed = randomSeed,
            EvaluationLimits = limits,
        };

        switch (route)
        {
            case Route.EngineSync:
                return FromRunResult(KatLangEngine.Run(source, options), log, render);
            case Route.EngineAsync:
            case Route.EngineAsyncTwin:
                return FromRunResult(await KatLangEngine.RunAsync(source, options), log, render);
        }

        var parsed = Parser.Parse(source, options);
        if (hostTree)
        {
            Assert.All(parsed.Diagnostics, static d => Assert.True(SourceProvenance.IsNeverPassingRead(d), d.Message));
        }
        else if (parsed.HasErrors)
        {
            return new Observation(
                "parse",
                null,
                [.. parsed.Diagnostics.Where(static d => d.Severity == DiagnosticSeverity.Error).Select(static d => Describe(KatLangError.FromDiagnostic(d)))],
                [.. log.Calls]);
        }

        var program = new Expr.AlgorithmExpr(parsed.Root);
        var (result, _) = route switch
        {
            Route.Generic => Evaluator.RunCountedObserved(
                program, limits: limits, enableOptimizations: false, hostOperations: options.HostOperations, randomSeed: randomSeed),
            Route.Optimized => Evaluator.RunCountedObserved(
                program, limits: limits, enableOptimizations: true, hostOperations: options.HostOperations, randomSeed: randomSeed),
            Route.ForcedTwin => await Evaluator.RunCountedObservedAsync(
                program,
                limits: limits,
                zeroArgPropertyResultCache: new RunScopedAsyncZeroArgPropertyResultCache(),
                hostOperations: options.HostOperations,
                randomSeed: randomSeed),
            _ => throw new ArgumentOutOfRangeException(nameof(route), route, null),
        };

        return result.IsError
            ? new Observation("err", null, [Describe(KatLangError.FromEvalError(result.Error))], [.. log.Calls])
            : new Observation("ok", render(result.Value.Value), [], [.. log.Calls]);
    }

    /// <summary>
    /// Runs <paramref name="source"/> on every route and requires each to agree with the synchronous
    /// engine — outcome kind, value, every error's code, message and position, and the exact host-call
    /// log. Returns the oracle.
    /// </summary>
    internal static async Task<Observation> OnEveryRouteAsync(
        string source,
        Func<Result, string>? render = null,
        long? randomSeed = null,
        EvaluationLimits? limits = null)
    {
        var oracle = await ObserveAsync(Route.EngineSync, source, render, randomSeed, limits);
        foreach (var route in Routes.Skip(1))
        {
            var observation = await ObserveAsync(route, source, render, randomSeed, limits);
            Assert.True(oracle.AgreesWith(observation), $"{route}: expected {oracle}, got {observation}\nsource:\n{source}");
        }

        return oracle;
    }

    /// <summary>
    /// For a program the front end refuses only for never-passing reads (owner decision of 2026-12-09, Option B): requires
    /// every route to agree that it is refused before running — every error a never-passing read, one of them of
    /// <paramref name="member"/>, and no host call — and then evaluates its tree, which that refusal leaves unchanged and
    /// a host could build itself, on the three evaluator routes, requires them to agree, and returns that observation.
    /// </summary>
    internal static async Task<Observation> RefusedBeforeRunningAsync(string source, string member, Func<Result, string>? render = null)
    {
        var refused = await OnEveryRouteAsync(source, render);
        Assert.True(refused.Kind == "parse", $"expected a refusal before running, got {refused}\nsource:\n{source}");
        Assert.All(refused.Errors, static error =>
        {
            Assert.StartsWith("LocalOnlyProperty: ", error, StringComparison.Ordinal);
            Assert.Contains("can be active where this read is written.", error, StringComparison.Ordinal);
        });
        Assert.Contains(refused.Errors, error => error.StartsWith($"LocalOnlyProperty: Property '{member}' on ", StringComparison.Ordinal));
        Assert.Empty(refused.HostCalls);

        var tree = await ObserveAsync(Route.Generic, source, render, null, null, hostTree: true);
        foreach (var route in new[] { Route.Optimized, Route.ForcedTwin })
        {
            var observation = await ObserveAsync(route, source, render, null, null, hostTree: true);
            Assert.True(tree.AgreesWith(observation), $"{route} on the tree: expected {tree}, got {observation}\nsource:\n{source}");
        }

        return tree;
    }

    private static Observation FromRunResult(RunResult result, HostLog log, Func<Result, string> render) => result switch
    {
        RunResult.Success success => new("ok", render(success.Value), [], [.. log.Calls]),
        RunResult.EvalFailure failure => new("err", null, [.. failure.Errors.Select(Describe)], [.. log.Calls]),
        RunResult.ParseFailure failure => new("parse", null, [.. failure.Errors.Select(Describe)], [.. log.Calls]),
        RunResult.NoProgramOutput none => new("none", null, [none.Diagnostic.Code.ToString()], [.. log.Calls]),
    };

    private static string Describe(KatLangError error) => $"{error.Code}: {error.Message} @ {error.Span}";

    internal static string Neutral(Result value) => value switch
    {
        Result.Atom atom => ValueTextRenderer.FormatNumberInvariant(atom.Value),
        Result.Str text => "'" + text.Value + "'",
        Result.Bool boolean => boolean.Value ? "true" : "false",
        Result.SequenceValue sequence => "S[" + string.Join(", ", sequence.Items.Select(Neutral)) + "]",
        Result.ListValue list => "L[" + string.Join(", ", list.Items.Select(Neutral)) + "]",
        // A run result never holds one (the run boundary refuses it).
        Result.CallReference => "CallReference",
    };
}
