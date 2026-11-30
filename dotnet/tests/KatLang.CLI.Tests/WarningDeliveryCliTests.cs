namespace KatLang.CLI.Tests;

/// <summary>
/// Where the CLI shows KatLang's one warning, Q-49's unreachable clause after a catch-all, under the warning
/// delivery contract (option C, owner decision 2026-11-28: <c>docs/design/warning-delivery-owner-decision-brief-2026-11.md</c>;
/// user statement <c>docs/cli.md</c> § Output and exit status). <c>check</c> prints the root parse's list, which
/// holds an EAGERLY loaded module's warning at its load site; <c>run</c> and <c>eval</c> print no warning, also
/// beside an error; and a module that only a deferred branch loads is fetched by no <c>check</c> and reported by
/// no command, the contract's deliberate limit. A clause written in such a branch's own body is root source, so
/// <c>check</c> shows its warning at its position in the file and fetches nothing. Only the transport is substituted
/// (<see cref="RecordingDownloader"/>), so every module input is deterministic and local.
/// </summary>
public sealed class WarningDeliveryCliTests
{
    private const int Success = 0;
    private const int Failure = 1;

    private const string Library = "https://katlang.org/q49-delivery/describe.kat";
    private const string Missing = "https://katlang.org/q49-delivery/missing.kat";
    private const string LoadLibrary = $"load('{Library}')";

    private const string Shadowed =
        "This clause is unreachable because the earlier 'Describe(x)' clause on line 1 matches every argument.";

    private const string EagerProgram = $"Lib = {LoadLibrary}\nLib.Describe(0)\n";

    private const string DeferredFamily = $"Pick(0) = 'none'\nPick(k) = {{\n    Lib = {LoadLibrary}\n    Lib.Describe(0)\n}}\n";
    private const string TwoLoadProgram = $"Pick(0) = 'none', 0\nPick(k) = {{\n    Lib = {LoadLibrary}\n    Gone = load('{Missing}')\n    Lib.Describe(0), Gone\n}}\nPick(1)\n";

    /// <summary>
    /// The deferred branch's own body writes a catch-all on line 4 and the clause it shadows on line 5, column 5.
    /// The branch also loads the library, whose shadowed clause is a different warning.
    /// </summary>
    private const string WarnedBranchFamily =
        $"Pick(0) = 'none'\nPick(k) = {{\n    Lib = {LoadLibrary}\n    G(x) = 'g'\n    G(0) = 'zero'\n    Lib.Describe(G(0))\n}}\n";

    private const string BranchBodyWarning =
        "[5:5] This clause is unreachable because the earlier 'G(x)' clause on line 4 matches every argument.";

    private static RecordingDownloader Downloader()
        => new(new Dictionary<string, string>
        {
            [Library] = "public Describe(x) = 'any'\npublic Describe(0) = 'zero'\n",
        });

    [Fact]
    public async Task EagerImport_CheckWritesTheModuleWarningAtTheLoadSite_RunAndEvalWriteOnlyTheValue()
    {
        using var file = new TempSourceFile(EagerProgram);

        var checkModules = Downloader();
        var check = await Cli.InvokeWithDownloaderAsync(checkModules.DownloadAsync, "check", file.Path, "--allow-loading");
        var runModules = Downloader();
        var run = await Cli.InvokeWithDownloaderAsync(runModules.DownloadAsync, "run", file.Path, "--allow-loading");
        var evalModules = Downloader();
        var eval = await Cli.InvokeWithDownloaderAsync(evalModules.DownloadAsync, "eval", EagerProgram, "--allow-loading");

        Assert.Equal(Success, check.ExitCode);
        Assert.Equal("", check.Output);
        Assert.Equal($"[1:7] [while loading {Library}] {Shadowed}", check.TrimmedError);
        Assert.Equal([Library], checkModules.RequestedUrls);

        Assert.Equal(Success, run.ExitCode);
        Assert.Equal("any", run.TrimmedOutput);
        Assert.Equal("", run.Error);
        Assert.Equal([Library], runModules.RequestedUrls);

        Assert.Equal(Success, eval.ExitCode);
        Assert.Equal("any", eval.TrimmedOutput);
        Assert.Equal("", eval.Error);
        Assert.Equal([Library], evalModules.RequestedUrls);
    }

    [Fact]
    public async Task SelectedDeferredLoad_CheckFetchesNothing_AndRunReportsNothing()
    {
        using var file = new TempSourceFile(DeferredFamily + "Pick(1)\n");

        var checkModules = Downloader();
        var check = await Cli.InvokeWithDownloaderAsync(checkModules.DownloadAsync, "check", file.Path, "--allow-loading");
        var runModules = Downloader();
        var run = await Cli.InvokeWithDownloaderAsync(runModules.DownloadAsync, "run", file.Path, "--allow-loading");

        Assert.Equal(Success, check.ExitCode);
        Assert.Equal("", check.Output);
        Assert.Equal("", check.Error);
        Assert.Empty(checkModules.RequestedUrls);

        Assert.Equal(Success, run.ExitCode);
        Assert.Equal("any", run.TrimmedOutput);
        Assert.Equal("", run.Error);
        Assert.Equal([Library], runModules.RequestedUrls);
    }

    [Fact]
    public async Task UntakenBranch_RunFetchesNothing()
    {
        var modules = Downloader();

        var run = await Cli.InvokeWithDownloaderAsync(modules.DownloadAsync, "eval", DeferredFamily + "Pick(0)", "--allow-loading");

        Assert.Equal(Success, run.ExitCode);
        Assert.Equal("none", run.TrimmedOutput);
        Assert.Equal("", run.Error);
        Assert.Empty(modules.RequestedUrls);
    }

    [Theory]
    [InlineData("Pick(0)", "none", 0)]
    [InlineData("Pick(1)", "any", 1)]
    public async Task WarningWrittenInADeferredBranchBody_CheckWritesItAndFetchesNothing_WhetherOrNotTheBranchIsSelected(
        string call, string value, int runFetches)
    {
        // Deferral concerns the branch's MODULES only. Its written clauses belong to the checked file, so the parse
        // warns about them at their own position. The one line `check` writes has no `[while loading …]` prefix
        // and names `G`: with nothing fetched it cannot be the library's warning, which no command reports, also
        // when the run selects the branch and fetches the library.
        using var file = new TempSourceFile(WarnedBranchFamily + call + "\n");

        var checkModules = Downloader();
        var check = await Cli.InvokeWithDownloaderAsync(checkModules.DownloadAsync, "check", file.Path, "--allow-loading");
        var runModules = Downloader();
        var run = await Cli.InvokeWithDownloaderAsync(runModules.DownloadAsync, "run", file.Path, "--allow-loading");

        Assert.Equal(Success, check.ExitCode);
        Assert.Equal("", check.Output);
        Assert.Equal(BranchBodyWarning + Environment.NewLine, check.Error);
        Assert.Empty(checkModules.RequestedUrls);

        Assert.Equal(Success, run.ExitCode);
        Assert.Equal(value + Environment.NewLine, run.Output);
        Assert.Equal("", run.Error);
        Assert.Equal(Enumerable.Repeat(Library, runFetches), runModules.RequestedUrls);
    }

    [Fact]
    public async Task RepeatedSelections_WriteTwoRowsAndFetchOnce()
    {
        var modules = Downloader();
        var result = await Cli.InvokeWithDownloaderAsync(modules.DownloadAsync, "eval", DeferredFamily + "Pick(1), Pick(2)", "--allow-loading");

        Assert.Equal(Success, result.ExitCode);
        Assert.Equal("any\nany", result.TrimmedOutput);
        Assert.Equal("", result.Error);
        Assert.Equal([Library], modules.RequestedUrls);
    }

    [Fact]
    public async Task CancellationDuringSecondDeferredDownload_ReportsOnlyCancellation()
    {
        using var cancellation = new CancellationTokenSource();
        using var output = new StringWriter();
        using var error = new StringWriter();
        var modules = Downloader();
        var requests = new List<string>();
        ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            requests.Add(url);
            if (url == Missing)
            {
                cancellation.Cancel();
                cancellationToken.ThrowIfCancellationRequested();
            }
            return modules.DownloadAsync(url, cancellationToken);
        }

        var exit = await CliApplication.RunAsync(["eval", TwoLoadProgram, "--allow-loading"], output, error, Download, cancellation.Token);

        Assert.Equal(Failure, exit);
        Assert.Equal("", output.ToString());
        Assert.Equal("katlang: cancelled." + Environment.NewLine, error.ToString());
        Assert.Equal([Library, Missing], requests);
    }

    [Fact]
    public async Task WarningOnlyDefinitions_CheckWritesTheWarning_AndRunIsSilent()
    {
        using var file = new TempSourceFile("Describe(x) = 'any'\nDescribe(0) = 'zero'\n");

        var check = await Cli.InvokeAsync("check", file.Path);
        var run = await Cli.InvokeAsync("run", file.Path);

        Assert.Equal(Success, check.ExitCode);
        Assert.Equal(
            "[2:1] This clause is unreachable because the earlier 'Describe(x)' clause on line 1 matches every argument.",
            check.TrimmedError);
        Assert.Equal(Success, run.ExitCode);
        Assert.Equal("", run.Output);
        Assert.Equal("", run.Error);
    }

    [Fact]
    public async Task WarningBesideARootError_RunWritesOnlyTheError()
    {
        const string source = "F(x) = 1\nF(0) = 2\nA = 1\nA = 2\nF(0)\n";

        var eval = await Cli.InvokeAsync("eval", source);

        Assert.Equal(Failure, eval.ExitCode);
        Assert.Equal("", eval.Output);
        Assert.Equal("[4:1] Property 'A' is already defined.", eval.TrimmedError);
    }

    [Fact]
    public async Task DeferredWarningBesideALaterLoadError_RunWritesOnlyTheLoadError()
    {
        // The branch's attempt reports the library's warning into its own list, then fails on the second load;
        // the error the run prints is that failure alone.
        var modules = Downloader();

        var run = await Cli.InvokeWithDownloaderAsync(modules.DownloadAsync, "eval", TwoLoadProgram, "--allow-loading");

        Assert.Equal(Failure, run.ExitCode);
        Assert.Equal("", run.Output);
        Assert.StartsWith("[4:12] ", run.TrimmedError, StringComparison.Ordinal);
        Assert.Contains(Missing, run.Error, StringComparison.Ordinal);
        Assert.DoesNotContain("unreachable", run.Error, StringComparison.OrdinalIgnoreCase);
        Assert.Equal([Library, Missing], modules.RequestedUrls);
    }
}
