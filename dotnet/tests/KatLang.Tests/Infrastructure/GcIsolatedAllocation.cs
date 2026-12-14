using System.Diagnostics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using Xunit;

namespace KatLang.TestInfrastructure;

/// <summary>
/// Strict allocation measurements (exactly zero bytes, an exact byte count, or an equality of two
/// counts) run in ONE child test host per test assembly, started with background GC disabled.
/// <para>
/// <see cref="GC.GetAllocatedBytesForCurrentThread"/> is exact for a quiet thread, but while a
/// background (concurrent) gen2 collection runs, the unused remainder of the measured thread's
/// allocation context can be counted as allocated (dotnet/runtime#134724; proposed fix
/// dotnet/runtime#134855). Other test classes in the same host trigger such collections, so an
/// allocation-free window intermittently read up to one allocation quantum (CI run 39916338803:
/// 7,096 bytes for warmed safe escaping). Measured on .NET 11.0.0-rc.2 linux-x64 and win-x64
/// (CI-REL-1): 63/256 and 69/256 allocation-free windows read 40–7,912 bytes under background
/// collections, and 0/256 did with <c>DOTNET_gcConcurrent=0</c> under ~290–390 blocking gen2
/// collections. Remove this isolation once the pinned runtime contains the upstream fix.
/// </para>
/// <para>
/// The child also compiles a method that contains a loop with full optimization at its first call
/// (<c>DOTNET_TC_QuickJitForLoops=0</c>), so no compilation runs on the measuring thread inside a
/// window. By default such a method starts unoptimized and is replaced by on-stack replacement while its
/// loop runs, and that compilation runs on the thread that runs the loop. Debug code is never tiered, but
/// in a Release build of 957292ac (.NET 11.0.1 win-x64, 2026-12-14) every window of
/// <c>RetainedTake_AllocatesOneExactArray_GcIsolatedChild</c>'s 3,005-element take and of
/// <c>WalkNames_AllocatesNothing_GcIsolatedChild</c> compiled one method on the measuring thread
/// (<see cref="System.Runtime.JitInfo.GetCompiledMethodCount"/>), without a collection, and some of those
/// compilations allocated: the take read 12,336 extra bytes in 2 of 18 runs of the whole child, and the
/// walk 6,192 bytes in 8 of 30 runs of the first 16 measurements. With the setting no run failed (15
/// whole-child runs in Release and 5 in Debug, 30 runs of the first 16), and the DemandAndMath values did
/// not change.
/// </para>
/// <para>
/// A measuring test is a <c>[Fact]</c> whose name ends in <see cref="ChildSuffix"/>. It starts with
/// <c>if (!GcIsolatedAllocation.EnterChild()) return;</c> — in an ordinary run it does nothing —
/// and ends with <see cref="Complete"/>. <see cref="RunChildrenAsync(Assembly)"/> runs every such test of an
/// assembly in the child and requires each one to have completed there, so a measurement can
/// neither skip silently nor pass without executing. A failing measurement does not stop the child:
/// the later ones still run, and the failure names every failed measurement (on 2026-12-13 one failure
/// hid 19 measurements). Ordinary tests keep the normal GC settings.
/// </para>
/// </summary>
internal static class GcIsolatedAllocation
{
    public const string ChildSuffix = "_GcIsolatedChild";

    /// <summary>Optional directory where <see cref="RunChildrenAsync(Assembly)"/> leaves its diagnostics (set by validate-all.ps1).</summary>
    public const string DiagnosticsDirectoryEnvironment = "KATLANG_TEST_DIAGNOSTICS_DIR";

    private const string ChildEnvironment = "KATLANG_GC_ISOLATED_ALLOCATION_CHILD";
    private const string MarkerFileEnvironment = "KATLANG_GC_ISOLATED_ALLOCATION_MARKER_FILE";
    private const string QuickJitForLoopsEnvironment = "DOTNET_TC_QuickJitForLoops";
    private static readonly object MarkerGate = new();

    /// <summary>
    /// False in an ordinary run. In the child it verifies that background GC is really off, that loops
    /// are compiled optimized at their first call, and that the counter observes a known heap allocation
    /// exactly, then returns true.
    /// </summary>
    public static bool EnterChild([CallerMemberName] string test = "")
    {
        if (Environment.GetEnvironmentVariable(ChildEnvironment) != "1")
            return false;

        AppendMarker($"# {test}: {RuntimeInformation.FrameworkDescription} {RuntimeInformation.RuntimeIdentifier}, "
            + $"process {Environment.ProcessId}, thread {Environment.CurrentManagedThreadId}; {GcConfiguration()}");
        Assert.False(
            ConcurrentGcEnabled(),
            "The GC-isolated child must run without background GC; GC configuration: " + GcConfiguration());
        Assert.True(
            Environment.GetEnvironmentVariable(QuickJitForLoopsEnvironment) == "0",
            $"The GC-isolated child must compile loops optimized at their first call ({QuickJitForLoopsEnvironment}=0).");
        var known = MeasureKnownAllocation();
        // byte[37] is a 24-byte array header plus 37 bytes, rounded to 64 on a 64-bit runtime.
        if (Environment.Is64BitProcess)
            Assert.Equal(64, known);
        else
            Assert.True(known > 0, $"the allocation counter missed a heap allocation ({known} bytes)");
        return true;
    }

    /// <summary>Records that a measuring test ran to completion in the child.</summary>
    public static void Complete([CallerMemberName] string test = "") => AppendMarker(test);

    private static void AppendMarker(string line)
    {
        var marker = Environment.GetEnvironmentVariable(MarkerFileEnvironment);
        Assert.False(string.IsNullOrWhiteSpace(marker), "GC-isolated child has no marker file");
        lock (MarkerGate)
            File.AppendAllText(marker!, line + Environment.NewLine);
    }

    /// <summary>The <see cref="ChildSuffix"/> tests of <paramref name="assembly"/>, as <c>Type.Method</c> full names.</summary>
    public static IReadOnlyList<string> ChildTests(Assembly assembly)
        => assembly.GetTypes()
            .SelectMany(type => type.GetMethods(BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly)
                .Where(method => method.Name.EndsWith(ChildSuffix, StringComparison.Ordinal)
                    && method.GetCustomAttribute<FactAttribute>() is not null)
                .Select(method => type.FullName + "." + method.Name))
            .Order(StringComparer.Ordinal)
            .ToList();

    /// <summary>
    /// Runs every <see cref="ChildSuffix"/> test of <paramref name="assembly"/> in one child test host
    /// with <c>DOTNET_gcConcurrent=0</c> and <c>DOTNET_TC_QuickJitForLoops=0</c> and requires each to
    /// complete. The child's output (and this host's GC configuration) is kept in
    /// <see cref="DiagnosticsDirectoryEnvironment"/> when set.
    /// </summary>
    public static Task RunChildrenAsync(Assembly assembly)
        => RunChildrenAsync(assembly, ChildTests(assembly), keepDiagnostics: true);

    /// <summary>
    /// Runs the named measurements (<c>Type.Method</c> full names) in one child and requires each to
    /// complete there. The child runs every measurement even after one fails
    /// (<see cref="SubprocessProbe.ExecuteAsync"/>), and the failure message names every failed
    /// measurement before the child's whole report. The harness's own tests pass
    /// <paramref name="keepDiagnostics"/> false, so they never replace the assembly's diagnostics file.
    /// </summary>
    internal static async Task RunChildrenAsync(Assembly assembly, IReadOnlyList<string> expected, bool keepDiagnostics)
    {
        Assert.NotEmpty(expected);
        var markerFile = Path.Combine(Path.GetTempPath(), $"katlang-gc-isolated-{Guid.NewGuid():N}.txt");
        File.WriteAllText(markerFile, "");

        var startInfo = SubprocessProbe.StartInfo(assembly, expected);
        startInfo.Environment[ChildEnvironment] = "1";
        startInfo.Environment[MarkerFileEnvironment] = markerFile;
        startInfo.Environment["DOTNET_gcConcurrent"] = "0";
        // No on-stack replacement: it would compile on the measuring thread inside a window (class remarks).
        startInfo.Environment[QuickJitForLoopsEnvironment] = "0";
        startInfo.Environment["DOTNET_NOLOGO"] = "1";

        var watch = Stopwatch.StartNew();
        string stdout, stderr;
        int? exitCode = null;
        try
        {
            using (var process = new Process { StartInfo = startInfo })
            {
                process.Start();
                var stdoutTask = process.StandardOutput.ReadToEndAsync();
                var stderrTask = process.StandardError.ReadToEndAsync();
                await Task.WhenAll(process.WaitForExitAsync(), stdoutTask, stderrTask);
                exitCode = process.ExitCode;
                stdout = await stdoutTask;
                stderr = await stderrTask;
            }

            var markers = File.ReadAllLines(markerFile).Where(line => line.Length > 0).ToList();
            var completed = markers.Where(line => !line.StartsWith('#')).ToList();
            // "PROBE FAIL Type.Method: ExceptionType: first line" (SubprocessProbe.FailurePrefix), one per failed measurement.
            var failures = stdout.Split('\n')
                .Select(line => line.TrimEnd('\r'))
                .Where(line => line.StartsWith(SubprocessProbe.FailurePrefix, StringComparison.Ordinal))
                .Select(line => line[SubprocessProbe.FailurePrefix.Length..])
                .ToList();
            var failedNames = failures.Select(line => line.Split(": ", 2)[0]).ToArray();
            var failedMethods = failedNames.Select(MethodName).ToHashSet(StringComparer.Ordinal);
            var failureSummary = $"failed ({failures.Count}): {string.Join(", ", failedNames)}";
            var expectedMethods = expected.Select(MethodName).Order(StringComparer.Ordinal).ToList();
            var incomplete = expectedMethods
                .Where(method => !completed.Contains(method, StringComparer.Ordinal) && !failedMethods.Contains(method))
                .ToList();
            var report = string.Join(
                Environment.NewLine,
                $"assembly: {assembly.GetName().Name}",
                $"parent test host: {RuntimeInformation.FrameworkDescription} {RuntimeInformation.RuntimeIdentifier}; {GcConfiguration()}",
                $"child: direct probe host with DOTNET_gcConcurrent=0, {QuickJitForLoopsEnvironment}=0; exit code {exitCode?.ToString() ?? "none"}; {watch.Elapsed.TotalSeconds:F1} s",
                $"expected ({expected.Count}): {string.Join(", ", expected)}",
                $"completed ({completed.Count}): {string.Join(", ", completed)}",
                failureSummary,
                "---- child hosts ----",
                string.Join(Environment.NewLine, markers.Where(line => line.StartsWith('#'))),
                "---- child stdout ----",
                stdout.TrimEnd(),
                "---- child stderr ----",
                stderr.TrimEnd());
            if (keepDiagnostics)
                KeepDiagnostics(assembly, report);

            // Write-TestResultSummary keeps only three lines. Group multiple failures on one line
            // so the summary can also name any measurements that did not finish.
            var verdict = new List<string>
            {
                $"The GC-isolated child exited with {exitCode?.ToString() ?? "no exit code"}: {failures.Count} of {expected.Count} "
                    + $"measurements failed and {incomplete.Count} did not complete.",
            };
            if (failures.Count > 1)
                verdict.Add(failureSummary);
            if (incomplete.Count > 0)
                verdict.Add("NOT COMPLETED " + string.Join(", ", incomplete));
            verdict.AddRange(failures.Select(line => "FAILED " + line));
            Assert.True(
                exitCode == 0 && expectedMethods.SequenceEqual(completed.Order(StringComparer.Ordinal)),
                string.Join(Environment.NewLine, verdict) + Environment.NewLine + report);
        }
        finally
        {
            try { File.Delete(markerFile); }
            catch (IOException) { /* best-effort cleanup */ }
        }
    }

    private static string MethodName(string fullName) => fullName[(fullName.LastIndexOf('.') + 1)..];

    /// <summary>The runtime's own view of the GC mode, which is what the counter depends on.</summary>
    public static bool ConcurrentGcEnabled()
        => GC.GetConfigurationVariables().TryGetValue("ConcurrentGC", out var value) && value is true;

    public static string GcConfiguration()
    {
        var variables = GC.GetConfigurationVariables();
        string Read(string name) => variables.TryGetValue(name, out var value) ? value?.ToString() ?? "null" : "absent";
        return $"ServerGC={Read("ServerGC")}, ConcurrentGC={Read("ConcurrentGC")}, "
            + $"DOTNET_gcConcurrent={Environment.GetEnvironmentVariable("DOTNET_gcConcurrent") ?? "unset"}, "
            + $"DOTNET_gcServer={Environment.GetEnvironmentVariable("DOTNET_gcServer") ?? "unset"}";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static long MeasureKnownAllocation()
    {
        var before = GC.GetAllocatedBytesForCurrentThread();
        var value = AllocateKnown();
        var after = GC.GetAllocatedBytesForCurrentThread();
        GC.KeepAlive(value);
        return after - before;
    }

    // Returned to the caller, so the allocation escapes and cannot be stack-allocated or removed.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static object AllocateKnown() => new byte[37];

    private static void KeepDiagnostics(Assembly assembly, string report)
    {
        var directory = Environment.GetEnvironmentVariable(DiagnosticsDirectoryEnvironment);
        if (string.IsNullOrWhiteSpace(directory))
            return;
        Directory.CreateDirectory(directory);
        File.WriteAllText(Path.Combine(directory, $"gc-isolated-allocation-{assembly.GetName().Name}.log"), report + Environment.NewLine);
    }
}
