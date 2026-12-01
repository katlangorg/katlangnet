using System.Globalization;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;

namespace KatLang.CLI.Tests;

/// <summary>
/// Q-40 at the CLI boundary (<c>docs/design/language-rules/evaluator-and-hosting.md</c> § The host-atom projection
/// is a request): <c>run</c> and <c>eval</c> print a successful result from its output rows under the display limit,
/// whatever its value flattens to, and never ask for the flat numeric projection. The reproducer
/// <c>L = range(1, 60000)</c> / <c>[L, L]</c> builds collections of 60,000 and 2 items and flattens to 120,000
/// numbers, past the 100,000 a host request may hold under the default limits the CLI runs with; the CLI prints it
/// whole. Every expected output is generated here, never stored. Pinned at each bound a large numeric result meets on
/// its way to stdout:
/// <list type="bullet">
/// <item>the flat bound (100,000 numbers): at the bound and one number above it, the engine's request flips from a list
/// to a refusal while the command prints both results whole;</item>
/// <item>the display limit (1,000,000 UTF-16 code units in one row): exactly at it the row is printed whole, one past
/// it nothing is printed and the command fails with the limit notice, so output is never truncated;</item>
/// <item>the per-collection limit during evaluation, the distinguishing control: the reproducer's 120,000 numbers
/// BUILT as one list, and a range one past the limit, fail the run at their source positions, while a range exactly
/// at the limit is printed.</item>
/// </list>
/// The CLI assembly references no member that builds or requests flat atoms, and the CLI guide states the contract.
/// </summary>
public sealed class HostAtomProjectionCliTests
{
    private const int Success = 0;
    private const int Failure = 1;

    /// <summary>The Q-40 reproducer: one output row holding the two-entry list of two 60,000-item lists.</summary>
    private const string LargeSharedResult = "L = range(1, 60000)\n[L, L]";

    /// <summary><c>range(1, n)</c> as the CLI prints it: <c>[1, 2, …, n]</c>.</summary>
    private static string RenderedRange(int n)
        => "[" + string.Join(", ", Enumerable.Range(1, n).Select(static i => i.ToString(CultureInfo.InvariantCulture))) + "]";

    /// <summary>The numbers in printed text: its maximal runs of digits.</summary>
    private static int NumberCount(string text)
    {
        var count = 0;
        for (var i = 0; i < text.Length; i++)
        {
            if (char.IsAsciiDigit(text[i]) && (i == 0 || !char.IsAsciiDigit(text[i - 1])))
                count++;
        }

        return count;
    }

    [Theory]
    [InlineData("eval")]
    [InlineData("run")]
    public async Task LargeSharedResult_IsPrintedWhole(string command)
    {
        using var file = command == "run" ? new TempSourceFile(LargeSharedResult) : null;

        var result = await Cli.InvokeAsync(command, file?.Path ?? LargeSharedResult);

        var list = RenderedRange(60_000);
        var row = "[" + list + ", " + list + "]";
        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(row + Environment.NewLine, result.Output);

        // 120,000 numbers, past the flat bound, in one row of 817,792 code units, within the display limit: the
        // command neither refused nor truncated anything.
        var numbers = NumberCount(result.Output);
        Assert.Equal(120_000, numbers);
        Assert.True(numbers > EvaluationLimits.MaxSupportedCollectionItems);
        Assert.Equal(817_792, row.Length);
        Assert.True(row.Length < EvaluationLimits.MaxSupportedDisplayLength);
    }

    /// <summary>
    /// The flat bound belongs to a host's request, never to the command: <c>[L, L]</c> over a 50,000-item range holds
    /// exactly 100,000 numbers, and one more entry makes 100,001. The engine's request on the same result fits on one
    /// side and is refused on the other; the CLI prints both results whole.
    /// </summary>
    [Theory]
    [InlineData("", 100_000, true)]
    [InlineData(", 0", 100_001, false)]
    public async Task FlatCount_OnEitherSideOfTheHostAtomBound_IsPrintedWhole(string extra, int numbers, bool requestFits)
    {
        var source = $"L = range(1, 50000)\n[L, L{extra}]";
        var success = Assert.IsType<RunResult.Success>(await KatLangEngine.RunAsync(source));
        Assert.Equal(requestFits, success.TryGetHostAtoms(out _, out _));

        var result = await Cli.InvokeAsync("eval", source);

        var list = RenderedRange(50_000);
        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal("[" + list + ", " + list + extra + "]" + Environment.NewLine, result.Output);
        Assert.Equal(numbers, NumberCount(result.Output));
    }

    /// <summary>
    /// The CLI's one output-size refusal is the display limit, and it is all or nothing. The row holds the reproducer's
    /// two lists and a string of x's sized to make it exactly the limit or one code unit past it; it is a single row,
    /// so no platform newline is charged and the boundary is the same on every platform.
    /// </summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public async Task LargeSharedResult_AtTheDisplayLimit_IsPrintedWholeOrNotAtAll(int past)
    {
        const int displayLimit = 1_000_000;
        var list = RenderedRange(60_000);
        var prefix = "[" + list + ", " + list + ", ";
        var pad = new string('x', displayLimit + past - prefix.Length - 1);
        var row = prefix + pad + "]";
        Assert.Equal(displayLimit + past, row.Length);

        // The pad exceeds a process argument on Windows. The file path fits on every platform.
        using var file = new TempSourceFile($"L = range(1, 60000)\n[L, L, '{pad}']");
        var result = await Cli.InvokeAsync("run", file.Path);

        if (past == 0)
        {
            Assert.Equal(Success, result.ExitCode);
            Assert.Equal("", result.Error);
            Assert.Equal(row + Environment.NewLine, result.Output);
        }
        else
        {
            Assert.Equal(Failure, result.ExitCode);
            Assert.Equal("", result.Output);
            Assert.Equal("Display output limit of 1000000 UTF-16 code units was exceeded" + Environment.NewLine, result.Error);
        }
    }

    /// <summary>
    /// The control: the per-collection limit still stops a run that BUILDS a collection past it. Spreading both lists
    /// builds one list of the reproducer's 120,000 numbers, and a range one past the limit builds 100,001 items; each
    /// is an evaluation failure at its source position that names no projection, and nothing is printed.
    /// </summary>
    [Theory]
    [InlineData("L = range(1, 60000)\n[L*, L*]", "[2:1] Collection size limit of 100000 items was exceeded; requested 120000 items")]
    [InlineData("range(1, 100001)", "[1:1] Collection size limit of 100000 items was exceeded; requested 100001 items")]
    public async Task CollectionBuiltPastTheLimit_FailsEvaluation(string source, string expected)
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.CollectionSizeLimitExceeded, error.Code);
        Assert.NotNull(error.Span);

        var result = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, result.ExitCode);
        Assert.Equal("", result.Output);
        Assert.Equal(expected + Environment.NewLine, result.Error);
    }

    /// <summary>The control's other side: a range of exactly the limit is built and printed whole.</summary>
    [Fact]
    public async Task CollectionBuiltAtTheLimit_IsPrintedWhole()
    {
        var result = await Cli.InvokeAsync("eval", "range(1, 100000)");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("", result.Error);
        Assert.Equal(RenderedRange(100_000) + Environment.NewLine, result.Output);
    }

    /// <summary>
    /// The CLI guide states the contract the tests above pin (<c>docs/cli.md</c> § Output and exit status): a result is
    /// printed whenever its rendering fits the display limit, however many numbers it flattens to, with the reproducer as
    /// its example.
    /// </summary>
    [Fact]
    public void CliGuide_StatesThatAFittingResultIsPrintedWhateverItFlattensTo()
    {
        var guide = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs/cli.md"));

        Assert.Contains(
            "`run` and `eval` print a successful result whenever its rendering fits the display limit, however many numbers it holds",
            guide,
            StringComparison.Ordinal);
        Assert.Contains(
            "`L = range(1, 60000)` followed by the row `[L, L]` prints both 60,000-item lists, 120,000 numbers in all, and exits with status 0.",
            guide,
            StringComparison.Ordinal);
    }

    /// <summary>
    /// Also catches a request whose result the CLI silently discards. Check the projection entry points
    /// and the underlying collectors accessible to the CLI as a friend assembly.
    /// </summary>
    [Fact]
    public void CliAssembly_ReferencesNoFlatNumericProjection()
    {
        var references = MemberReferences(typeof(CliApplication).Assembly);

        Assert.Contains(references, static member => member.StartsWith("KatLang.", StringComparison.Ordinal));
        Assert.DoesNotContain(references, static member => member is
            "KatLang.RunResult/Success::TryGetHostAtoms" or "KatLang.RunResult/Success::get_Atoms" or
            "KatLang.KatLangEngine::EvaluateToAtoms" or "KatLang.KatLangEngine::EvaluateToAtomsAsync" or
            "KatLang.Evaluator::RunFlat" or "KatLang.Evaluator::RunFlatAsync" or
            "KatLang.Result::ToHostAtoms" or "KatLang.Result::TryToHostAtoms" or "KatLang.Result::TryToHostAtomsObserved" or
            "KatLang.Result::LanguageAtoms" or "KatLang.Result::TryLanguageAtoms" or "KatLang.Result::TryLanguageAtomsObserved");
    }

    /// <summary>Every member <paramref name="assembly"/> references in its metadata, as <c>Namespace.Type[/Nested]::Member</c>.</summary>
    private static HashSet<string> MemberReferences(System.Reflection.Assembly assembly)
    {
        using var stream = File.OpenRead(assembly.Location);
        using var image = new PEReader(stream);
        var metadata = image.GetMetadataReader();
        var references = new HashSet<string>(StringComparer.Ordinal);
        foreach (var handle in metadata.MemberReferences)
        {
            var member = metadata.GetMemberReference(handle);
            var parent = member.Parent.Kind == HandleKind.TypeReference
                ? TypeReferenceName(metadata, (TypeReferenceHandle)member.Parent)
                : member.Parent.Kind.ToString();
            references.Add(parent + "::" + metadata.GetString(member.Name));
        }

        return references;
    }

    private static string TypeReferenceName(MetadataReader metadata, TypeReferenceHandle handle)
    {
        var type = metadata.GetTypeReference(handle);
        var name = metadata.GetString(type.Name);
        if (type.ResolutionScope.Kind == HandleKind.TypeReference)
            return TypeReferenceName(metadata, (TypeReferenceHandle)type.ResolutionScope) + "/" + name;

        var space = metadata.GetString(type.Namespace);
        return space.Length == 0 ? name : space + "." + name;
    }
}
