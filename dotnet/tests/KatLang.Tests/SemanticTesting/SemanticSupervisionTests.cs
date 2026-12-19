using System.Diagnostics;
using KatLang.ParserFuzz;

namespace KatLang.Tests.SemanticTesting;

/// <summary>
/// SEM-2B bounded supervision with deterministic worker fixtures. The worker is a
/// <see cref="SemanticProbeWorker"/>: <see cref="Worker_Child"/> runs the SAME
/// <see cref="SemanticReplay.Work"/> the fuzz consumer's <c>semantic-worker</c> runs, or misbehaves on
/// purpose. Every fixture checks the reproducer is retained and the classification is its own:
/// completion, abnormal exit, malformed output, missing observation, and a timeout whose whole
/// worker tree is terminated and awaited. The launched process is the worker itself, so killing only
/// the launched process would end a worker without children: each hanging fixture therefore starts a
/// process of its own (<see cref="HangWithLeaf"/>), and its test requires BOTH to be gone.
/// </summary>
public class SemanticSupervisionTests
{
    private const string ModeVariable = "KATLANG_SEM2B_WORKER_MODE";
    private const string LeafVariable = "KATLANG_SEM2B_WORKER_LEAF_FILE";

    /// <summary>The <c>exit</c> fixture's exit code: not the probe host's own 1, so a worker that failed to run is never mistaken for it.</summary>
    private const int AbnormalExitCode = 7;

    private sealed class Workspace : IDisposable
    {
        public Workspace(SemanticCase semanticCase)
        {
            Directory = System.IO.Directory.CreateTempSubdirectory("katlang-sem2b-supervision-");
            DescriptorPath = Path.Combine(Directory.FullName, "case.json");
            ResultPath = Path.Combine(Directory.FullName, "case.result.json");
            LeafPath = Path.Combine(Directory.FullName, "leaf.identity");
            WrittenCase = semanticCase;
            File.WriteAllText(DescriptorPath, SemanticDescriptor.Write(semanticCase)); // persisted BEFORE dispatch
        }

        public SemanticCase WrittenCase { get; }

        public DirectoryInfo Directory { get; }
        public string DescriptorPath { get; }
        public string ResultPath { get; }

        /// <summary>Where the process a hanging worker started records its identity.</summary>
        public string LeafPath { get; }

        public SemanticWorkerCommand Command(string mode)
            => SemanticProbeWorker.Single(typeof(SemanticSupervisionTests), nameof(Worker_Child), DescriptorPath, ResultPath,
                (ModeVariable, mode), (LeafVariable, LeafPath));

        public SemanticSupervisedRun RunFixture(string mode)
        {
            var command = Command(mode);
            var run = SemanticSupervisor.Run(command, Generous);
            // The supervisor can classify an early exit even if the worker never reached its fixture.
            Assert.True(File.Exists(command.ReadyPath), $"{mode}: worker never signalled readiness: {run.Describe()}{run.Stderr}");
            Assert.True(File.Exists(DescriptorPath));
            return run;
        }

        /// <summary>The same fixture child as a batch worker over the one workspace case.</summary>
        public SemanticBatchWorkerCommand BatchCommand(string mode)
            => SemanticProbeWorker.Batch(typeof(SemanticSupervisionTests), nameof(Worker_Child), ManifestPath,
                (ModeVariable, mode), (LeafVariable, LeafPath));

        public string ManifestPath => Path.Combine(Directory.FullName, "batch.txt");

        public SemanticBatchMember Member => new(WrittenCase, DescriptorPath, ResultPath);

        /// <summary>The worker hung as planned, with a process of its own, and the supervisor left neither behind.</summary>
        public void AssertWorkerTreeExited(string? readyPath, string run)
        {
            AssertRecordedProcessesExited();
            Assert.True(File.Exists(readyPath) && File.Exists(LeafPath), "the worker ended before its tree was running: " + run);
        }

        /// <summary>Whichever of the worker and its own child process recorded itself is gone.</summary>
        public void AssertRecordedProcessesExited()
        {
            var survivors = new[] { ResultPath + ".ready", ManifestPath + ".ready", LeafPath }.Where(File.Exists)
                .Where(path => !Exited(File.ReadAllText(path))).ToList();
            foreach (var path in survivors)
            {
                // The check failed: do not leave a hanging process behind as well.
                using var process = TerminationProbe.FindRunning(File.ReadAllText(path));
                process?.Kill();
            }

            Assert.True(survivors.Count == 0, "processes survived their supervisor: " + string.Join(", ", survivors.Select(Path.GetFileName)));
        }

        public void Dispose()
        {
            try { Directory.Delete(recursive: true); }
            catch (IOException) { /* best effort */ }
        }
    }

    private static SemanticCase Case => SemanticGrammarCorpusTests.Cases.First(c => c.Kind == SemanticCaseKind.ValidSuccess
        && c.Tier == "seeded" && c.Paths != SemanticPath.None && c.Members.Length > 1);

    private static readonly TimeSpan Generous = TimeSpan.FromSeconds(120);

    /// <summary>How long the <c>slow-ready</c> fixture waits before it signals readiness: longer than the deadline its test uses.</summary>
    private static readonly TimeSpan SlowReadyDelay = TimeSpan.FromSeconds(4);

    [Fact]
    [Trait("Tier", "Slow")]
    public void NormalCompletion_ReturnsTheWorkersSemanticVerdict()
    {
        using var workspace = new Workspace(Case);
        var run = workspace.RunFixture("normal");
        Assert.True(run.Verdict == SemanticVerdict.Passed, run.Describe() + Environment.NewLine + run.Stdout + run.Stderr);
        Assert.Equal(0, run.ExitCode);
        Assert.Equal(Case.CaseId, run.Result!.CaseId);
    }

    [Fact]
    [Trait("Tier", "Slow")]
    public void AbnormalExit_IsACrash_AndTheReproducerIsRetained()
    {
        using var workspace = new Workspace(Case);
        var run = workspace.RunFixture("exit");
        Assert.Equal(SemanticVerdict.Crash, run.Verdict);
        Assert.Equal(AbnormalExitCode, run.ExitCode);
        Assert.Null(run.Result);
        Assert.True(File.Exists(run.DescriptorPath));
        Assert.True(run.Stdout.Length <= SemanticSupervisor.MaxCapturedChars + 16 && run.Stderr.Length <= SemanticSupervisor.MaxCapturedChars + 16);
    }

    [Fact]
    [Trait("Tier", "Slow")]
    public void MalformedOrIncompleteOutput_HasItsOwnClassification()
    {
        foreach (var (mode, verdict) in new[]
        {
            ("malformed", SemanticVerdict.MalformedOutput),
            ("missing", SemanticVerdict.MissingObservation),
            ("empty", SemanticVerdict.MissingObservation),
            ("missing-transform", SemanticVerdict.MissingObservation),
            ("wrong-case", SemanticVerdict.MalformedOutput),
            ("missing-data", SemanticVerdict.MalformedOutput),
            ("missing-path", SemanticVerdict.MissingObservation),
        })
        {
            using var workspace = new Workspace(Case);
            var run = workspace.RunFixture(mode);
            Assert.Equal(0, run.ExitCode);
            // A missing file also yields MissingObservation. Only the empty fixture may omit it.
            Assert.Equal(mode != "empty", File.Exists(workspace.ResultPath));
            Assert.True(run.Verdict == verdict, $"{mode}: {run.Describe()}{run.Stderr}");
            if (mode == "missing") Assert.Contains("no observation for", run.Detail, StringComparison.Ordinal);
        }
    }

    [Fact]
    [Trait("Tier", "Slow")]
    public void UnbrokenOutput_IsBoundedAndDrained_AndSupervisionEvidenceIsRetained()
    {
        using var workspace = new Workspace(Case);
        var run = workspace.RunFixture("long-output");
        Assert.True(run.Verdict == SemanticVerdict.Passed, run.Describe() + run.Stderr);
        const string marker = "…[truncated]";
        Assert.Equal(SemanticSupervisor.MaxCapturedChars + marker.Length, run.Stdout.Length);
        Assert.EndsWith(new string('x', SemanticSupervisor.MaxCapturedChars / 2) + marker, run.Stdout, StringComparison.Ordinal);
        var evidence = File.ReadAllText(workspace.ResultPath + ".supervision.txt");
        Assert.Contains("ExitCode", evidence, StringComparison.Ordinal);
        Assert.Contains("Profiles", evidence, StringComparison.Ordinal);
        Assert.Contains("Stdout", evidence, StringComparison.Ordinal);
    }

    [Fact]
    [Trait("Tier", "Slow")]
    public async Task ExternalCancellation_TerminatesAnAlreadyRunningWorker()
    {
        using var workspace = new Workspace(Case);
        var command = workspace.Command("hang");
        // Keep the 120-second startup watchdog independent of the workload deadline.
        using var cancellation = new CancellationTokenSource(Generous);
        var pending = Task.Run(() => SemanticSupervisor.Run(command, Generous, cancellation.Token));
        while (!File.Exists(command.ReadyPath) && !pending.IsCompleted && !cancellation.IsCancellationRequested)
            await Task.Delay(50);
        var watchdogExpired = cancellation.IsCancellationRequested;
        cancellation.Cancel();
        var run = await pending;
        workspace.AssertWorkerTreeExited(command.ReadyPath, run.Describe());
        Assert.False(watchdogExpired, "the startup watchdog cancelled the worker before the test could");
        Assert.Equal(SemanticVerdict.SupervisorCancellation, run.Verdict);
        Assert.True(File.Exists(run.DescriptorPath));
    }

    /// <summary>
    /// The external deadline terminates the whole worker tree, AWAITS it, keeps the reproducer, and
    /// reports a timeout — never a semantic result, never a language-level cancellation. The deadline
    /// counts from readiness: the fixture's start is slower than the deadline and is not cut short.
    /// </summary>
    [Fact]
    [Trait("Tier", "Slow")]
    public void Timeout_TerminatesTheWorkerTree_AndKeepsTheReproducer()
    {
        using var workspace = new Workspace(Case);
        var deadline = TimeSpan.FromSeconds(3);
        var command = workspace.Command("slow-ready");
        var run = SemanticSupervisor.Run(command, deadline);
        workspace.AssertWorkerTreeExited(command.ReadyPath, run.Describe());
        Assert.True(run.Verdict == SemanticVerdict.Timeout, run.Describe());
        Assert.Contains("deadline 3s expired", run.Detail, StringComparison.Ordinal);
        Assert.True(run.Elapsed > SlowReadyDelay + deadline, $"elapsed {run.Elapsed}: the deadline did not start at readiness");
        Assert.Null(run.ExitCode);
        Assert.Null(run.Result);
        Assert.True(File.Exists(run.DescriptorPath));
    }

    /// <summary>A worker that never becomes ready is bounded too, and is also a timeout.</summary>
    [Fact]
    public void StartupBound_TerminatesAWorkerThatNeverBecomesReady()
    {
        using var workspace = new Workspace(Case);
        var never = Path.Combine(workspace.Directory.FullName, "never-written");
        var command = workspace.Command("hang") with { ReadyPath = never, StartupDeadline = TimeSpan.FromSeconds(1) };
        var run = SemanticSupervisor.Run(command, Generous);
        workspace.AssertRecordedProcessesExited();
        Assert.True(run.Verdict == SemanticVerdict.Timeout, run.Describe());
        Assert.Contains("not ready", run.Detail, StringComparison.Ordinal);
        Assert.True(File.Exists(run.DescriptorPath));
    }

    /// <summary>
    /// A batch worker has the same startup bound: one that never becomes ready is terminated, the
    /// expiry is a timeout with its own wording, and its member is left unjudged for the caller to
    /// rerun on its own.
    /// </summary>
    [Fact]
    public void BatchStartupBound_TerminatesABatchWorkerThatNeverBecomesReady()
    {
        using var workspace = new Workspace(Case);
        var never = Path.Combine(workspace.Directory.FullName, "never-written");
        var command = workspace.BatchCommand("hang") with { ReadyPath = never, StartupDeadline = TimeSpan.FromSeconds(1) };
        var run = SemanticSupervisor.RunBatch(command, [workspace.Member], Generous);
        workspace.AssertRecordedProcessesExited();
        Assert.True(run.ChildFailure == SemanticVerdict.Timeout, run.Detail);
        Assert.Contains("batch worker not ready within 1s", run.Detail, StringComparison.Ordinal);
        Assert.Null(run.ExitCode);
        Assert.Null(Assert.Single(run.Members).Verdict);
        Assert.True(File.Exists(workspace.ManifestPath + ".supervision.txt"));
    }

    /// <summary>
    /// A readiness file that is only timed moves no deadline: for the same worker, which never becomes ready,
    /// the startup bound does not apply, the progress deadline counts from the launch, and no readiness is reported.
    /// </summary>
    [Fact]
    public void BatchReadiness_ThatIsOnlyTimed_MovesNoDeadline()
    {
        using var workspace = new Workspace(Case);
        var never = Path.Combine(workspace.Directory.FullName, "never-written");
        var command = workspace.BatchCommand("hang") with { ReadyPath = never, StartupDeadline = TimeSpan.FromSeconds(1), DeadlineFromReady = false };
        var reported = 0;
        var run = SemanticSupervisor.RunBatch(command, [workspace.Member], TimeSpan.FromSeconds(2), onReady: () => reported++);
        workspace.AssertRecordedProcessesExited();
        Assert.True(run.ChildFailure == SemanticVerdict.Timeout, run.Detail);
        Assert.Contains("no member completed within 2s", run.Detail, StringComparison.Ordinal);
        Assert.Equal(0, reported);
    }

    /// <summary>
    /// The fuzz consumer's own batch worker signals its readiness, only to be timed, on the command line its
    /// supervisor launches; a readiness file it cannot create costs the batch nothing.
    /// </summary>
    [Fact]
    public void TheOwnBatchWorker_SignalsAReadinessThatIsOnlyTimed()
    {
        using var workspace = new Workspace(Case);
        SemanticSupervisor.WriteManifest(workspace.ManifestPath, [(workspace.DescriptorPath, workspace.ResultPath)]);
        var replay = SemanticSupervisor.SelfBatchWorker(workspace.ManifestPath);
        Assert.Null(replay.ReadyPath);
        Assert.DoesNotContain("--ready", replay.Arguments);
        var command = SemanticSupervisor.SelfCampaignBatchWorker(workspace.ManifestPath);
        Assert.False(command.DeadlineFromReady);

        Assert.Equal(0, SemanticReplay.RunBatchWorker([.. command.Arguments.TakeLast(4)]));
        Assert.True(File.Exists(command.ReadyPath));
        Assert.True(File.Exists(workspace.ResultPath));

        File.Delete(workspace.ResultPath);
        Assert.Equal(0, SemanticReplay.RunBatchWorker(["semantic-batch-worker", workspace.ManifestPath, "--ready", workspace.Directory.FullName]));
        Assert.True(File.Exists(workspace.ResultPath));
        File.Delete(workspace.ResultPath);
        var manifest = File.ReadAllText(workspace.ManifestPath);
        Assert.Equal(0, SemanticReplay.RunBatchWorker(["semantic-batch-worker", workspace.ManifestPath, "--ready", workspace.ManifestPath]));
        Assert.Equal(manifest, File.ReadAllText(workspace.ManifestPath));
        Assert.True(File.Exists(workspace.ResultPath));
        Assert.Equal(2, SemanticReplay.RunBatchWorker(["semantic-batch-worker", workspace.ManifestPath, "--ready"]));
    }

    /// <summary>
    /// A batch worker's progress deadline counts from READINESS, not from its launch: a child whose
    /// start takes longer than the deadline is not terminated before it is ready, and the deadline then
    /// bounds its first member as usual. Before the batch startup bound existed, this child was killed
    /// at its launch deadline, before its readiness file existed (the 2026-11-19 failure of
    /// <c>SemanticExhaustiveCampaignTests.SupervisedBatches_IsolateACrash_AndKeepEveryFailingReproducer</c>,
    /// whose batch child, then a whole test host, completed no member within 60 s of its launch).
    /// </summary>
    [Fact]
    [Trait("Tier", "Slow")]
    public void BatchProgressDeadline_CountsFromReadiness_NotFromLaunch()
    {
        using var workspace = new Workspace(Case);
        var deadline = TimeSpan.FromSeconds(2);
        var command = workspace.BatchCommand("slow-ready");
        var run = SemanticSupervisor.RunBatch(command, [workspace.Member], deadline);
        workspace.AssertWorkerTreeExited(command.ReadyPath, run.Detail);
        Assert.True(run.ChildFailure == SemanticVerdict.Timeout, run.Detail);
        Assert.Contains("no member completed within 2s", run.Detail, StringComparison.Ordinal);
        Assert.True(run.Elapsed > SlowReadyDelay + deadline, $"elapsed {run.Elapsed}: the progress deadline did not start at readiness");
        Assert.Null(Assert.Single(run.Members).Verdict);
    }

    private static bool Exited(string identity)
    {
        // Kill(entireProcessTree) is awaited for the root; give the OS a bounded moment for the leaf.
        for (var attempt = 0; attempt < 50; attempt++)
        {
            using var process = TerminationProbe.FindRunning(identity);
            if (process is null) return true;
            Thread.Sleep(100);
        }

        return false;
    }

    /// <summary>
    /// Signal readiness once the worker's child is running. Wait on the child so that an early exit
    /// after it recorded its identity also fails the fixture. The child hangs even if the worker dies.
    /// </summary>
    private static void HangWithLeaf()
    {
        var start = SubprocessProbe.StartInfo(typeof(SemanticSupervisionTests), nameof(Worker_Child));
        start.Environment[ModeVariable] = "leaf";
        var leafPath = start.Environment[LeafVariable];
        using var leaf = Process.Start(start)!;
        while (!leaf.WaitForExit(50))
        {
            if (!File.Exists(leafPath)) continue;
            SemanticProbeWorker.SignalReady();
            leaf.WaitForExit();
            break;
        }

        throw new InvalidOperationException($"the worker's child process exited with {leaf.ExitCode}");
    }

    /// <summary>The child half. Inert (returns immediately) unless launched by a fixture above.</summary>
    [Fact]
    public void Worker_Child()
    {
        var mode = Environment.GetEnvironmentVariable(ModeVariable);
        if (string.IsNullOrEmpty(mode)) return;

        if (mode == "leaf")
        {
            SemanticProbeWorker.RecordProcess(Environment.GetEnvironmentVariable(LeafVariable)!);
            Thread.Sleep(Timeout.Infinite);
        }

        if (mode == "slow-ready") Thread.Sleep(SlowReadyDelay); // a start slower than the supervisor's deadline
        if (mode is "hang" or "slow-ready")
        {
            HangWithLeaf();
            return;
        }

        SemanticProbeWorker.SignalReady();
        switch (mode)
        {
            case "normal":
                Assert.Equal(0, SemanticReplay.Work(SemanticProbeWorker.DescriptorPath, SemanticProbeWorker.ResultPath, SemanticReplay.Mode.Recipe));
                return;
            case "long-output":
                Console.Write(new string('x', SemanticSupervisor.MaxCapturedChars * 16));
                Assert.Equal(0, SemanticReplay.Work(SemanticProbeWorker.DescriptorPath, SemanticProbeWorker.ResultPath, SemanticReplay.Mode.Recipe));
                return;
            case "empty":
                return;
            case "wrong-case":
            case "missing-transform":
            case "missing-path":
                var observed = SemanticRunner.Run(Case);
                observed = mode == "wrong-case" ? observed with { CaseId = "another-case" }
                    : mode == "missing-path" ? observed with { PathsExercised = SemanticPath.None }
                    : observed with { Runs = [.. observed.Runs.Where(r => r.Member == SemanticMember.BaseRole)] };
                File.WriteAllText(SemanticProbeWorker.ResultPath, SemanticDescriptor.WriteResultDocument(observed));
                return;
            case "missing-data":
                var missingData = System.Text.Json.Nodes.JsonNode.Parse(SemanticDescriptor.WriteResultDocument(SemanticRunner.Run(Case)))!;
                foreach (var observation in missingData["result"]!["observations"]!.AsArray())
                    observation!["valueIdentity"] = null;
                File.WriteAllText(SemanticProbeWorker.ResultPath, missingData.ToJsonString());
                return;
            case "exit":
                Environment.Exit(AbnormalExitCode);
                return;
            case "malformed":
                File.WriteAllText(SemanticProbeWorker.ResultPath, "{ this is not a result document");
                return;
            case "missing":
                // A well-formed result that observed nothing: never evidence of a pass.
                File.WriteAllText(SemanticProbeWorker.ResultPath, SemanticDescriptor.WriteResultDocument(
                    new SemanticCaseResult(Case.CaseId, SemanticVerdict.Passed, [], [], SemanticPath.None, [], [])));
                return;
            default:
                throw new InvalidOperationException("unknown worker fixture mode " + mode);
        }
    }
}
