using System.Diagnostics.CodeAnalysis;
using System.Numerics;
using System.Reflection;

namespace KatLang.Formatting.PublicApi.Tests;

/// <summary>
/// The host-atom projection as a NuGet consumer meets it (this project is not a friend assembly;
/// Constitution Q-40, RUN-03 and RUN-06): a run returns the structured value, the consumer asks
/// for the flat numeric list with <see cref="RunResult.Success.TryGetHostAtoms"/>, and a refusal
/// is a structured error it can inspect while the success stays usable. The eager
/// <c>Success.Atoms</c> property and the atom-producing three-value deconstruction are gone: the
/// old forms no longer compile, so the migration is explicit.
/// </summary>
public class HostAtomProjectionPublicContractTests
{
    private const string LargeSharedResult = "L = range(1, 60000)\n[L, L]";

    [Fact]
    public async Task LargeSharedResult_IsAStructuredSuccess_AndOnlyTheFlatRequestIsRefused()
    {
        foreach (var run in new[] { KatLangEngine.Run(LargeSharedResult), await KatLangEngine.RunAsync(LargeSharedResult) })
        {
            var success = Assert.IsType<RunResult.Success>(run);

            // One output row holding the two-entry outer list.
            var row = Assert.Single(success.OutputRows);
            var outer = Assert.IsType<Result.ListValue>(row);
            Assert.Equal(2, outer.Items.Count);
            Assert.All(outer.Items, static entry => Assert.Equal(60_000, Assert.IsType<Result.ListValue>(entry).Items.Count));
            Assert.Equal([1], success.OutputRowCounts);

            // An explicit request to flatten it reports the first excess item under the default limit.
            Assert.False(success.TryGetHostAtoms(out var atoms, out var error));
            Assert.Null(atoms);
            Assert.NotNull(error);
            Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, error.Code);
            Assert.True(error.IsResourceLimit);
            Assert.Null(error.Span);
            Assert.Contains("RunResult.Success.TryGetHostAtoms", error.Message, StringComparison.Ordinal);
            var frame = Assert.IsType<EvalError.WithContext>(error.Source);
            var limit = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(frame.Inner);
            Assert.Equal(EvaluationLimits.MaxSupportedCollectionItems, limit.Limit);
            Assert.Equal(100_000, limit.Limit);
            Assert.Equal(100_001L, limit.Requested);

            // The caller still has the original value and rows.
            Assert.Same(outer, success.Value);
            Assert.Same(row, Assert.Single(success.OutputRows));
            Assert.True(success.IsSuccess);
        }

        // The source-to-atoms conveniences refuse with the same structured error, as their exception.
        var thrown = Assert.Throws<KatLangException>(() => KatLangEngine.EvaluateToAtoms(LargeSharedResult));
        var thrownAsync = await Assert.ThrowsAsync<KatLangException>(() => KatLangEngine.EvaluateToAtomsAsync(LargeSharedResult));
        foreach (var exception in new[] { thrown, thrownAsync })
        {
            var error = Assert.Single(exception.Errors);
            Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, error.Code);
            Assert.Null(error.Span);
            Assert.Contains("RunResult.Success.TryGetHostAtoms", error.Message, StringComparison.Ordinal);
            var limit = Assert.IsType<EvalError.CollectionSizeLimitExceeded>(Assert.IsType<EvalError.WithContext>(error.Source).Inner);
            Assert.Equal((100_000, 100_001L), (limit.Limit, limit.Requested));
        }
    }

    [Fact]
    public void Consumer_ReadsTheStructuredValue_RequestsAtoms_AndInspectsARefusal()
    {
        const string source = "'total', [1, 2], [3, 4]";

        var open = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        var (root, value) = open;
        Assert.Same(open.Root, root);
        Assert.Same(open.Value, value);
        Assert.True(open.TryGetHostAtoms(out var atoms, out var none));
        Assert.Null(none);
        Assert.Equal(new Decimal128[] { 1, 2, 3, 4 }, atoms);
        Assert.Equal("total", Assert.IsType<Result.Str>(open.OutputRows[0]).Value);

        // A lower limit the host configured for the run also bounds the request on its result.
        var options = new RunOptions { EvaluationLimits = new EvaluationLimits { MaxCollectionItems = 3 } };
        var tight = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source, options));
        Assert.False(tight.TryGetHostAtoms(out atoms, out var refusal, CancellationToken.None));
        Assert.Null(atoms);
        Assert.NotNull(refusal);
        Assert.True(refusal.Source is EvalError.WithContext { Inner: EvalError.CollectionSizeLimitExceeded { Limit: 3, Requested: 4 } });
        Assert.StartsWith("while projecting the result to host atoms", refusal.ToTerminalSafeString(), StringComparison.Ordinal);

        // Formatting and inspecting rows never depended on the projection.
        Assert.Equal(open.ToDisplayString(), tight.ToDisplayString());
        Assert.False(tight.RenderDisplay().LimitExceeded);
        Assert.Equal(OutputFormatters.Readable.Format(open), OutputFormatters.Readable.Format(tight));
        Assert.Equal(3, tight.OutputRows.Count);
        Assert.Equal([1, 1, 1], tight.OutputRowCounts);
        Assert.IsType<RunResult.Success>(tight.WithHostDecimalPlaces(0, 2));
    }

    /// <summary>The guide's example (<c>docs/dotnet.md</c> § The structured value and its flat numbers) and its two counts.</summary>
    [Fact]
    public void GuideExample_HasThreeStructuredRows_AndTwoNumbers()
    {
        const string source = "'net', 1473.80, ['taxes', 998.36]";
        var guide = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs", "dotnet.md"));
        Assert.Contains($"KatLangEngine.Run(\"{source}\")", guide, StringComparison.Ordinal);
        Assert.Contains("success.TryGetHostAtoms(out var atoms, out var refusal)", guide, StringComparison.Ordinal);

        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run(source));
        Assert.Equal(3, success.OutputRows.Count);
        Assert.True(success.TryGetHostAtoms(out var atoms, out var refusal));
        Assert.Null(refusal);
        Assert.Equal(new Decimal128[] { 1473.80m, 998.36m }, atoms);
    }

    [Fact]
    public void CancelledRequest_CarriesTheConsumersToken_AndTheSuccessStaysUsable()
    {
        using var evaluation = new CancellationTokenSource();
        var options = new RunOptions { EvaluationCancellationToken = evaluation.Token };
        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run("1, [2, 3]", options));
        evaluation.Cancel();
        using var cancelled = new CancellationTokenSource();
        cancelled.Cancel();

        var thrown = Assert.Throws<OperationCanceledException>(
            () => { success.TryGetHostAtoms(out _, out _, cancelled.Token); });
        Assert.Equal(cancelled.Token, thrown.CancellationToken);

        using var retry = new CancellationTokenSource();
        Assert.True(success.TryGetHostAtoms(out var atoms, out _, retry.Token));
        Assert.Equal(new Decimal128[] { 1, 2, 3 }, atoms);
    }

    [Fact]
    public void Surface_OffersOneBoundedRequest_AndTheStructuredDeconstruction()
    {
        var success = typeof(RunResult.Success);
        const BindingFlags publicInstance = BindingFlags.Public | BindingFlags.Instance;

        // No eager numeric member is left to read.
        Assert.Null(success.GetProperty("Atoms", publicInstance));
        Assert.DoesNotContain(
            success.GetProperties(publicInstance),
            static property => typeof(IEnumerable<Decimal128>).IsAssignableFrom(property.PropertyType));

        var request = Assert.Single(success.GetMethods(publicInstance), static method => method.Name == "TryGetHostAtoms");
        Assert.Equal(typeof(bool), request.ReturnType);
        var parameters = request.GetParameters();
        Assert.Equal(
            [typeof(IReadOnlyList<Decimal128>).MakeByRefType(), typeof(KatLangError).MakeByRefType(), typeof(CancellationToken)],
            parameters.Select(static parameter => parameter.ParameterType));
        Assert.True(parameters[0].IsOut);
        Assert.True(parameters[1].IsOut);
        Assert.True(parameters[0].GetCustomAttribute<NotNullWhenAttribute>()!.ReturnValue);
        Assert.False(parameters[1].GetCustomAttribute<NotNullWhenAttribute>()!.ReturnValue);
        // The token is last and optional: a request needs none.
        Assert.True(parameters[2].HasDefaultValue);
        Assert.Equal("cancellationToken", parameters[2].Name);

        var deconstruct = Assert.Single(success.GetMethods(publicInstance), static method => method.Name == "Deconstruct");
        Assert.Equal(
            [typeof(Algorithm.User).MakeByRefType(), typeof(Result).MakeByRefType()],
            deconstruct.GetParameters().Select(static parameter => parameter.ParameterType));
    }

    [Fact]
    public void Consumer_CompilesTheStructuredAndTheProjectionPaths()
    {
        const string source = """
            using System.Collections.Generic;
            using System.Numerics;
            using System.Threading;
            using KatLang;

            public static class Consumer
            {
                public static string Describe(string program, CancellationToken token)
                {
                    var result = KatLangEngine.Run(program);
                    if (result is not RunResult.Success success)
                        return "no value";

                    Result structured = success.Value;
                    IReadOnlyList<Result> rows = success.OutputRows;
                    var (root, value) = success;
                    var matched = result is RunResult.Success(Algorithm.User patternRoot, Result patternValue)
                        && ReferenceEquals(patternRoot, root) && ReferenceEquals(patternValue, value);

                    if (success.TryGetHostAtoms(out IReadOnlyList<Decimal128>? atoms, out KatLangError? error, token))
                        return "atoms " + atoms.Count + " of " + rows.Count + " rows " + structured + matched;

                    var refused = error.Code == KatLangErrorCode.CollectionSizeLimitExceeded && error.IsResourceLimit && error.Span is null;
                    var payload = error.Source is EvalError.WithContext { Inner: EvalError.CollectionSizeLimitExceeded { Limit: var limit, Requested: var requested } }
                        ? limit + "/" + requested
                        : "?";
                    return (refused ? "refused " : "other ") + payload + " " + error.ToTerminalSafeString();
                }

                public static bool WithoutAToken(RunResult.Success success)
                    => success.TryGetHostAtoms(out var atoms, out var error) ? atoms.Count >= 0 : error.Message.Length > 0;

                public static IReadOnlyList<Decimal128> Convenience(string program)
                    => KatLangEngine.EvaluateToAtoms(program);
            }
            """;

        var compilation = ConsumerCompiler.Compile(source, "host-atoms-reader");
        Assert.True(compilation.ExitCode == 0 && compilation.Diagnostics.Count == 0, compilation.Output);
    }

    /// <summary>
    /// The removed forms are compile errors, so a consumer that read the eager list finds every
    /// site when it upgrades; none silently changes meaning.
    /// </summary>
    [Theory]
    [InlineData("atoms-property", "var atoms = success.Atoms;", "CS1061")]
    [InlineData("three-value-deconstruction", "var (root, value, atoms) = success;", "CS8129")]
    [InlineData("three-value-pattern", "var matched = success is RunResult.Success(_, _, var atoms);", "CS8129")]
    [InlineData("atoms-property-pattern", "var matched = success is { Atoms: var atoms };", "CS0117")]
    public void Consumer_TheEagerAtomForms_NoLongerCompile(string probe, string statement, string expectedCode)
    {
        var source = $$"""
            using KatLang;

            public static class Legacy
            {
                public static void Probe(RunResult.Success success)
                {
                    {{statement}}
                }
            }
            """;

        var compilation = ConsumerCompiler.Compile(source, "host-atoms-" + probe);
        Assert.NotEqual(0, compilation.ExitCode);
        Assert.Contains(compilation.Diagnostics, diagnostic => diagnostic.Code == expectedCode);
    }
}
