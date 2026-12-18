using System.Diagnostics;
using KatLang.ParserFuzz;

namespace KatLang.Tests.SemanticTesting;

/// <summary>
/// THE launch of a supervised test worker (dotnet/fuzz/README.md § Supervision): one named method of this
/// test assembly in a fresh <see cref="SubprocessProbe"/> process, without a test runner or test discovery.
/// The launched process is the worker itself. Every command names a readiness file, so the supervisor's
/// workload deadline counts from <see cref="SignalReady"/> and the startup bound limits the time before it.
/// </summary>
internal static class SemanticProbeWorker
{
    private const string DescriptorVariable = "KATLANG_SEMANTIC_WORKER_DESCRIPTOR";
    private const string ResultVariable = "KATLANG_SEMANTIC_WORKER_RESULT";
    private const string ManifestVariable = "KATLANG_SEMANTIC_WORKER_MANIFEST";
    private const string ReadyVariable = "KATLANG_SEMANTIC_WORKER_READY";

    /// <summary>A single-case worker. <paramref name="settings"/> are the environment variables of the test's own fixture.</summary>
    public static SemanticWorkerCommand Single(
        Type type, string method, string descriptor, string result, params (string Name, string Value)[] settings)
    {
        var ready = result + ".ready"; // the name a campaign removes with a passing case's evidence
        var start = Start(type, method, [(DescriptorVariable, descriptor), (ResultVariable, result), (ReadyVariable, ready), .. settings]);
        return new SemanticWorkerCommand(start.FileName, [.. start.ArgumentList], EnvironmentOf(start), descriptor, result) { ReadyPath = ready };
    }

    /// <summary>A batch worker over <paramref name="manifest"/>, launched as <see cref="Single"/> launches a single-case one.</summary>
    public static SemanticBatchWorkerCommand Batch(Type type, string method, string manifest, params (string Name, string Value)[] settings)
    {
        var ready = manifest + ".ready";
        var start = Start(type, method, [(ManifestVariable, manifest), (ReadyVariable, ready), .. settings]);
        return new SemanticBatchWorkerCommand(start.FileName, [.. start.ArgumentList], EnvironmentOf(start), manifest) { ReadyPath = ready };
    }

    // ── The worker's half ───────────────────────────────────────────────────

    public static string DescriptorPath => Variable(DescriptorVariable);

    public static string ResultPath => Variable(ResultVariable);

    public static string ManifestPath => Variable(ManifestVariable);

    /// <summary>The worker's readiness signal: call it just before the workload.</summary>
    public static void SignalReady() => RecordProcess(Variable(ReadyVariable));

    /// <summary>
    /// Records this process's identity (<see cref="TerminationProbe.OwnerIdentity"/>) at <paramref name="path"/>. The file
    /// appears only once its writer has closed, so whoever sees it reads a complete identity.
    /// </summary>
    public static void RecordProcess(string path)
    {
        using var self = Process.GetCurrentProcess();
        File.WriteAllText(path + ".pending", TerminationProbe.OwnerIdentity(self));
        File.Move(path + ".pending", path);
    }

    private static ProcessStartInfo Start(Type type, string method, (string Name, string Value)[] settings)
    {
        var start = SubprocessProbe.StartInfo(type, method);
        foreach (var (name, value) in settings) start.Environment[name] = value;
        return start;
    }

    /// <summary>The whole environment of <paramref name="start"/>, so nothing the probe launcher sets is lost.</summary>
    private static Dictionary<string, string> EnvironmentOf(ProcessStartInfo start)
        => start.Environment.Where(static v => v.Value is not null).ToDictionary(static v => v.Key, static v => v.Value!);

    private static string Variable(string name)
        => Environment.GetEnvironmentVariable(name) ?? throw new InvalidOperationException($"{name} is not set: run only as a supervised worker");
}
