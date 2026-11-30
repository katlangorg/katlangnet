namespace KatLang;

/// <summary>Where a consumed <c>open</c> selection was consumed (<see cref="OpenSelectionObservations"/>).</summary>
internal enum OpenSelectionSite : byte
{
    /// <summary>
    /// The CALLABLE projection of a supplied written NAME (<c>Evaluator.ProjectSuspendedCallable</c>; Lean
    /// <c>EvalBody.projectNeedWritten</c>'s name arm): the selection is consumed in the context the cell recorded.
    /// </summary>
    SuppliedName,

    /// <summary>Every other consumer of the selection: a callee or value lookup, a receiver head, an alias step.</summary>
    Other,
}

/// <summary>
/// One admitted <c>open</c>-target step of a consumed selection, as the replay meets it (ledger R-1, the
/// <c>open</c>-target rule; Lean <c>OpenAdmission</c>): the <c>open</c> whose frame its refusal carries
/// (<paramref name="Frame"/>, the occurrence's display name), the step's receiver as written and its member, the
/// member's exposure with its required parameter names, and the serials of the owner activations the access used,
/// in requirement order.
/// </summary>
internal sealed record ObservedOpenTargetStep(
    string Frame, string Receiver, string Member, PropertyExposure Exposure, IReadOnlyList<string> Required, IReadOnlyList<long> Serials)
{
    /// <summary>Equality over the step's text and the serials it read, in order.</summary>
    public bool Equals(ObservedOpenTargetStep? other)
        => other is not null && Frame == other.Frame && Receiver == other.Receiver && Member == other.Member
            && Exposure == other.Exposure && Required.SequenceEqual(other.Required) && Serials.SequenceEqual(other.Serials);

    public override int GetHashCode() => HashCode.Combine(Frame, Receiver, Member, Exposure);
}

/// <summary>
/// One consumed <c>open</c> selection inside a retained runtime-alias cell's computation (ledger R-1), recorded where
/// the consumption begins to note it (<c>Evaluator.AdmitOpenAccess</c>), before any note: where it was consumed
/// (<paramref name="Site"/>), the alias whose cell's computation consumed it (<paramref name="Record"/>, the name its reuse refusal
/// carries), the selected member's name, the providing <c>open</c>'s display name, the member's exposure with its
/// required names and the owner serials its admission uses, then <paramref name="Steps"/>: every admitted target step
/// the selection depended on, the earlier consulted levels' first, each REPEATED range of a remembered walk expanded
/// in place, each step under the frame of the occurrence that reached it. <paramref name="Noted"/> are the steps the
/// production replay then actually noted (<c>Evaluator.AdmitOpenTargetSteps</c>), in order — the whole list, or a
/// prefix ending at the refused step. <paramref name="LevelsResolved"/> and <paramref name="LevelsReused"/> count the
/// open levels the attributed lookup itself resolved and read from a level state's memo (null for
/// <see cref="OpenSelectionSite.Other"/>). <paramref name="Complete"/> is false when the observation's bound cut the
/// steps short.
/// </summary>
internal sealed record ObservedOpenSelection(
    OpenSelectionSite Site,
    string Record,
    string Name,
    string Provider,
    PropertyExposure Exposure,
    IReadOnlyList<string> Required,
    IReadOnlyList<long> MemberSerials,
    IReadOnlyList<ObservedOpenTargetStep> Steps,
    IReadOnlyList<ObservedOpenTargetStep> Noted,
    long? LevelsResolved,
    long? LevelsReused,
    bool Complete);

/// <summary>
/// Passive, BOUNDED record of the <c>open</c> selections that retained runtime-alias cells' computations consume
/// (ledger R-1, the <c>open</c>-target rule), carried by <see cref="EvaluationObservations.OpenSelections"/>: the
/// ordered target evidence each consumption carries — replayed from the level states' memoized admissions, their
/// remembered ranges expanded — and the steps the production replay noted from it. The host-parent differential
/// compares the evidence of every consumption at a supplied name's projection with the Lean model's at the same
/// occurrence (<c>HostParentDifferentialTests</c>, <c>openConsumptions</c>).
/// <para>Internal, test-only C# instrumentation, never language semantics. Created only by a test that asks for it:
/// an ordinary run, or an observed run without it, records nothing and allocates nothing. Recording never influences
/// evaluation — no demand, note, checkpoint or effect is added — and one instance belongs to one run; it is
/// synchronized so a run's asynchronous continuations may record from any thread. The snapshots keep the names,
/// counts and serials only. Each replay writes its notes to its own entry.
/// At most <see cref="MaxConsumptions"/> consumptions and <see cref="MaxStepsPerConsumption"/> steps per list are
/// kept; anything beyond is dropped and <see cref="Overflowed"/> is set.</para>
/// </summary>
internal sealed class OpenSelectionObservations(int maxConsumptions = 1024, int maxStepsPerConsumption = 4096)
{
    private readonly Lock gate = new();
    private readonly List<Entry> consumptions = [];

    /// <summary>The most consumptions kept.</summary>
    internal int MaxConsumptions { get; } = maxConsumptions;

    /// <summary>The most steps kept per consumption, for its evidence and for its notes alike.</summary>
    internal int MaxStepsPerConsumption { get; } = maxStepsPerConsumption;

    /// <summary>Whether a bound dropped a consumption or a step.</summary>
    internal bool Overflowed
    {
        get
        {
            lock (gate)
                return overflowed;
        }
    }

    private bool overflowed;

    /// <summary>Every consumption kept, in the order the consumptions began, each a snapshot.</summary>
    internal IReadOnlyList<ObservedOpenSelection> Consumptions
    {
        get
        {
            lock (gate)
                return [.. consumptions.Select(static entry => entry.Snapshot())];
        }
    }

    /// <summary>
    /// The observed form of <paramref name="step"/> reached through <paramref name="occurrence"/> (the step itself, or
    /// the outermost remembered range being replayed): the occurrence's frame, the step's receiver and member.
    /// </summary>
    internal static ObservedOpenTargetStep StepOf(Evaluator.OpenTargetAdmission.Step step, Evaluator.OpenTargetAdmission occurrence)
        => new(occurrence.Open, Evaluator.OpenExprName(step.Edge.Target), step.Member.Name, step.Member.Exposure,
            [.. step.Member.RequiredAncestorParameters], [.. step.Serials]);

    /// <summary>Counts at entry to the supplied-name lookup that consumes this selection.</summary>
    internal sealed record SuppliedNameLookup(long Resolved, long Reused);

    /// <summary>
    /// Records one consumed selection, before its first note (<see cref="ObservedOpenSelection"/>), with the run's
    /// open-level counts at that moment. <paramref name="complete"/> is false when the caller's expansion stopped at
    /// <see cref="MaxStepsPerConsumption"/>.
    /// </summary>
    internal Entry? RecordConsumption(
        string record, Property member, string provider, IReadOnlyList<long>? memberSerials,
        List<ObservedOpenTargetStep> steps, bool complete, EvaluationObservations counts, SuppliedNameLookup? lookup)
    {
        lock (gate)
        {
            if (consumptions.Count >= MaxConsumptions)
            {
                overflowed = true;
                return null;
            }

            if (!complete)
                overflowed = true;
            var site = lookup is null ? OpenSelectionSite.Other : OpenSelectionSite.SuppliedName;
            var entry = new Entry(this, site, record, member, provider, [.. memberSerials ?? []], [.. steps],
                counts.OpenProviderLevelCount - lookup?.Resolved, counts.OpenLevelReuseCount - lookup?.Reused, complete);
            consumptions.Add(entry);
            return entry;
        }
    }

    internal sealed class Entry(
        OpenSelectionObservations observer, OpenSelectionSite site, string record, Property member, string provider, long[] memberSerials,
        ObservedOpenTargetStep[] steps, long? levelsResolved, long? levelsReused, bool complete)
    {
        private readonly string name = member.Name;
        private readonly PropertyExposure exposure = member.Exposure;
        private readonly string[] required = [.. member.RequiredAncestorParameters];

        private readonly List<ObservedOpenTargetStep> noted = [];

        internal void RecordNote(Evaluator.OpenTargetAdmission.Step step, Evaluator.OpenTargetAdmission occurrence)
        {
            lock (observer.gate)
            {
                if (noted.Count >= observer.MaxStepsPerConsumption)
                    observer.overflowed = true;
                else
                    noted.Add(StepOf(step, occurrence));
            }
        }

        internal ObservedOpenSelection Snapshot()
            => new(site, record, name, provider, exposure, required, memberSerials, steps, [.. noted],
                levelsResolved, levelsReused, complete);
    }
}
