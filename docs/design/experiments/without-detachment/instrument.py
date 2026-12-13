"""Instruments a SCRATCH export of the repository for the without-detachment replay.

    python -I instrument.py <experiment-dir> <scratch-root>

Nothing in the repository is touched. Every edit must apply exactly once, or the script stops.

Production code of the scratch copy (dotnet/src/KatLang), all of it inert unless a seam or the environment selects it:
- `DetachedEvaluationTestSeam`: three experiment switches beside the mutation guards' own —
  `DisableDetachmentAndRetainedCellJudgment()` (the candidate rule: detachment and the retained-cell judgment off),
  `KeepOnlyEmptyTiers()` (the narrower variant: the same, but an exported calculation starts with empty inherited
  tiers) and `EmptyTiersInFreshBindingContext()` (owner decision B1 (ii), 2026-12-12: the narrower variant whose
  exported calculation also starts in a fresh binding context) — `Production()` (a seam that changes nothing, so an
  ambient forcing cannot reach the probe's own baseline), and the forcing of a whole test run through
  `KATLANG_EXPERIMENT_DETACHMENT` (`none`, `tiers` or `fresh`).
- `EvaluationBudget`: the flags of the two narrower variants, read once like the seam's other flags, and a count of the
  detachment points a run reaches (`Evaluator.DetachedEvaluation` calls, in every mode).
- `Evaluator.DetachedEvaluation`: counts the point; under the narrower variant returns the reader's context with no
  inherited need cell and an empty value environment keeping the reader's binding identity, and nothing else; under
  B1 (ii) returns the reader's context whose need tier is a freshly minted EMPTY tier (`MintNeedBindingContext` over no
  binding, no inherited tier and no name: a `BoundNeedEnv`, which is the binding-context identity even when empty,
  `Evaluator.BindingContextIdentity`) and an empty value environment under that same identity. Every key that reads the
  context's binding identity — a local-only property key or alias cell key on a chain with no activated level, the
  context CACHE-OWNER-D1 inherits there, an activation recorded below the entry — then reads the fresh one, never the
  reader's (Lean: `WithoutDetachmentModel.Variant.freshContext`, `needBindingContext` over the empty tier).
- `Evaluator.PrepareAdmittedRun`: calls the capture hook `ExperimentCapture.Observe` (a new file), which does nothing
  unless the probe installs a hook (`WITHOUT_DETACHMENT_CAPTURE`).

Test code: copies the replay's C# sources into the scratch KatLang.Tests, with the owner establishment replay's
witness list and the receiver-head replay's Sources.cs, which the probe reuses.
"""
import io
import os
import shutil
import sys

experiment, scratch = sys.argv[1], sys.argv[2]
src = os.path.join(scratch, "dotnet", "src", "KatLang")
tests = os.path.join(scratch, "dotnet", "tests", "KatLang.Tests")


def edit(relative, edits):
    path = os.path.join(scratch, relative)
    text = io.open(path, encoding="utf-8", newline="").read()
    newline = "\r\n" if "\r\n" in text else "\n"
    for old, new in edits:
        old, new = old.replace("\n", newline), new.replace("\n", newline)
        count = text.count(old)
        if count != 1:
            sys.exit(f"instrument.py: {relative}: expected one occurrence, found {count}: {old[:90]!r}")
        text = text.replace(old, new)
    io.open(path, "w", encoding="utf-8", newline="").write(text)
    print(f"instrumented {relative} ({len(edits)} edits)")


edit("dotnet/src/KatLang/Evaluation/DetachedEvaluationTestSeam.cs", [
    ("""    private DetachedEvaluationTestSeam(bool disablesDetachment, bool disablesRetainedCellJudgment)
    {
        DisablesDetachment = disablesDetachment;
        DisablesRetainedCellJudgment = disablesRetainedCellJudgment;
    }

    /// <summary>The seam a budget created in the current flow captures, if any.</summary>
    internal static DetachedEvaluationTestSeam? Current => Ambient.Value;
""",
     """    private DetachedEvaluationTestSeam(bool disablesDetachment, bool disablesRetainedCellJudgment, bool clearsExportedTiersOnly = false,
        bool mintsExportedBindingContext = false)
    {
        DisablesDetachment = disablesDetachment;
        DisablesRetainedCellJudgment = disablesRetainedCellJudgment;
        ClearsExportedTiersOnly = clearsExportedTiersOnly;
        MintsExportedBindingContext = mintsExportedBindingContext;
    }

    // EXPERIMENT (without-detachment replay, scratch only): a whole run forced into one mode by the environment.
    private static readonly DetachedEvaluationTestSeam? Forced = Environment.GetEnvironmentVariable("KATLANG_EXPERIMENT_DETACHMENT") switch
    {
        "none" => new DetachedEvaluationTestSeam(true, true),
        "tiers" => new DetachedEvaluationTestSeam(true, true, clearsExportedTiersOnly: true),
        "fresh" => new DetachedEvaluationTestSeam(true, true, clearsExportedTiersOnly: true, mintsExportedBindingContext: true),
        _ => null,
    };

    /// <summary>The seam a budget created in the current flow captures, if any.</summary>
    internal static DetachedEvaluationTestSeam? Current => Ambient.Value ?? Forced;

    /// <summary>EXPERIMENT: whether an exported calculation keeps only the empty inherited tiers of detachment.</summary>
    internal bool ClearsExportedTiersOnly { get; }

    /// <summary>EXPERIMENT (B1 (ii)): whether an exported calculation also starts in a fresh binding context.</summary>
    internal bool MintsExportedBindingContext { get; }

    /// <summary>EXPERIMENT: the candidate rule — detachment and the retained-cell judgment off.</summary>
    internal static IDisposable DisableDetachmentAndRetainedCellJudgment() => Install(new DetachedEvaluationTestSeam(true, true));

    /// <summary>EXPERIMENT: the narrower variant — no watermark, no owners, no judgment; empty tiers for an exported calculation.</summary>
    internal static IDisposable KeepOnlyEmptyTiers() => Install(new DetachedEvaluationTestSeam(true, true, clearsExportedTiersOnly: true));

    /// <summary>EXPERIMENT (B1 (ii)): the narrower variant whose exported calculation inherits no binding context either.</summary>
    internal static IDisposable EmptyTiersInFreshBindingContext()
        => Install(new DetachedEvaluationTestSeam(true, true, clearsExportedTiersOnly: true, mintsExportedBindingContext: true));

    /// <summary>EXPERIMENT: production semantics, installed explicitly so that no forcing reaches the run.</summary>
    internal static IDisposable Production() => Install(new DetachedEvaluationTestSeam(false, false));
"""),
])

edit("dotnet/src/KatLang/Evaluation/EvaluationBudget.cs", [
    ("""    internal bool JudgesRetainedCellReuse { get; } = DetachedEvaluationTestSeam.Current is not { DisablesRetainedCellJudgment: true };
""",
     """    internal bool JudgesRetainedCellReuse { get; } = DetachedEvaluationTestSeam.Current is not { DisablesRetainedCellJudgment: true };

    /// <summary>EXPERIMENT (scratch only): an exported calculation keeps only the empty inherited tiers of detachment.</summary>
    internal bool ClearsExportedTiersOnly { get; } = DetachedEvaluationTestSeam.Current is { ClearsExportedTiersOnly: true };

    /// <summary>EXPERIMENT (scratch only, B1 (ii)): an exported calculation also starts in a fresh binding context.</summary>
    internal bool MintsExportedBindingContext { get; } = DetachedEvaluationTestSeam.Current is { MintsExportedBindingContext: true };

    private long _experimentDetachmentPoints;

    /// <summary>EXPERIMENT (scratch only): the detachment points this run reached (<c>Evaluator.DetachedEvaluation</c> calls).</summary>
    internal long ExperimentDetachmentPoints => Interlocked.Read(ref _experimentDetachmentPoints);

    internal void NoteExperimentDetachmentPoint() => Interlocked.Increment(ref _experimentDetachmentPoints);
"""),
])

edit("dotnet/src/KatLang/Evaluator.cs", [
    ("""        if (!ctx.Budget.DetachesExportedEvaluations)
        {
            values = readerValues;
            return ctx;
        }

        values = new DetachedValueEnvironment(BindingContextIdentity(ctx, readerValues));
        return ctx.Detach(ctx.Budget.ActivationWatermark, declaringChain);
""",
     """        ctx.Budget.NoteExperimentDetachmentPoint();
        if (!ctx.Budget.DetachesExportedEvaluations)
        {
            if (ctx.Budget.MintsExportedBindingContext)
            {
                // B1 (ii): the entry is a binding boundary that binds nothing over no inherited tier. The minted empty
                // tier is a fresh binding-context identity (BindingContextIdentity), read by every key computed below it.
                var fresh = MintNeedBindingContext([], [], []);
                values = new DetachedValueEnvironment(fresh);
                return ctx with { NeedEnv = fresh };
            }

            if (ctx.Budget.ClearsExportedTiersOnly)
            {
                values = new DetachedValueEnvironment(BindingContextIdentity(ctx, readerValues));
                return ctx with { NeedEnv = [] };
            }

            values = readerValues;
            return ctx;
        }

        values = new DetachedValueEnvironment(BindingContextIdentity(ctx, readerValues));
        return ctx.Detach(ctx.Budget.ActivationWatermark, declaringChain);
"""),
    ("""        CancellationToken cancellationToken)
    {
        // Creating the budget is field initialization plus the run's random-stream
""",
     """        CancellationToken cancellationToken)
    {
        KatLang.Evaluation.ExperimentCapture.Observe(expr);
        // Creating the budget is field initialization plus the run's random-stream
"""),
])

capture = os.path.join(src, "Evaluation", "ExperimentCapture.cs")
if os.path.exists(capture):
    sys.exit("instrument.py: ExperimentCapture.cs already exists")
io.open(capture, "w", encoding="utf-8", newline="\n").write("""namespace KatLang.Evaluation;

/// <summary>EXPERIMENT (without-detachment replay, scratch only): the capture hook every admitted run passes.</summary>
internal static class ExperimentCapture
{
    internal static Action<Expr>? Hook;

    [ThreadStatic]
    internal static int Suppressed;

    internal static void Observe(Expr expr)
    {
        if (Hook is { } hook && Suppressed == 0)
            hook(expr);
    }
}
""")
print("wrote dotnet/src/KatLang/Evaluation/ExperimentCapture.cs")

# The forced trees of the two detached test classes register their source, so the capture can also observe the
# correctly classified twin of each (claim C5): the same source elaborated by the front end, no flag forced.
edit("dotnet/tests/KatLang.Tests/DetachedExportedEvaluationTests.cs", [
    ("""        Algorithm root = HostTree(source);
        foreach (var path in paths)
            root = Export(root, path.Split('.'), 0);
        return new Expr.AlgorithmExpr(root);
""",
     """        Algorithm root = HostTree(source);
        foreach (var path in paths)
            root = Export(root, path.Split('.'), 0);
        return WithoutDetachmentCapture.Forced(new Expr.AlgorithmExpr(root), source, paths);
"""),
])
edit("dotnet/tests/KatLang.Tests/DetachedPlannedLoopModeTests.cs", [
    ("""    private static Expr MisExposed(string source, string path)
        => new Expr.AlgorithmExpr(Export(SourceProvenance.ParseValid(source).Root, path.Split('.'), 0));
""",
     """    private static Expr MisExposed(string source, string path)
        => WithoutDetachmentCapture.Forced(new Expr.AlgorithmExpr(Export(SourceProvenance.ParseValid(source).Root, path.Split('.'), 0)), source, [path]);
"""),
])

target = os.path.join(tests, "WithoutDetachment")
os.makedirs(target, exist_ok=True)
for name in ("WithoutDetachmentProbe.cs", "Witnesses.cs"):
    shutil.copyfile(os.path.join(experiment, name), os.path.join(target, name))
shutil.copyfile(os.path.join(experiment, "..", "owner-establishment", "Witnesses.cs"),
                os.path.join(target, "OwnerEstablishmentWitnesses.cs"))
shutil.copyfile(os.path.join(experiment, "..", "receiver-head", "Sources.cs"), os.path.join(target, "ReceiverHeadSources.cs"))
print(f"copied the replay sources to {target}")
