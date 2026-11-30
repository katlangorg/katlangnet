using System.Globalization;

namespace KatLang.Tests;

/// <summary>
/// The C# half of the R-1 OPEN-TARGET EVIDENCE comparison (ledger R-1, the <c>open</c>-target rule): the consumed
/// <c>open</c> selections of one run, read at the SUPPLIED-NAME PROJECTION site inside retained runtime-alias cells'
/// computations (<see cref="OpenSelectionObservations"/>), normalized to the text the generated Lean guard
/// <c>openConsumptions</c> (<see cref="LeanDefinitions"/>) computes from the Lean model's own run.
/// <para><b>One entry per consumption</b>:
/// <c>record|name|provider|exposure@reads|step;step;…</c>, each step <c>frame:receiver.member[exposure]@reads</c> —
/// the alias whose cell's computation consumed the selection, the selected member, the providing <c>open</c>, the
/// member's exposure (<c>exported</c>, <c>captured(names)</c>, <c>conditional</c>) and the activations its admission
/// uses, then EVERY admitted target step in replay order: the earlier consulted levels' first, a remembered range
/// expanded in place, each step under the frame of the <c>open</c> whose target reached it.</para>
/// <para><b>Normalization, and what it keeps.</b> An activation is written as its RANK among the activations every
/// compared entry of the run mentions, in recording order (C# serials, Lean activation indices): the rank keeps which
/// steps share an owner, which owner came first and every read's position, and drops only the engine-local numbering.
/// The C# remembered ranges (<c>OpenTargetAdmission.Repeat</c>) are expanded exactly as the production replay expands
/// them, so repetition is kept. Lookup occurrences and their steps keep their order. The multi-lookup witness
/// projects its compared cells in allocation order, the order Lean can recover from the final heap.</para>
/// <para><b>Independent checks.</b> Every observed consumption's production replay notes a prefix of its evidence, the
/// whole of it on a run that succeeded (<see cref="Normalize"/>), and the three observed routes agree. The values, payloads and
/// publication guards of the case stay what they are: this comparison adds to them.</para>
/// </summary>
public static class OpenConsumptionTrace
{
    /// <summary>
    /// The compared entries in consumption order and the number of consumptions at other sites.
    /// </summary>
    public sealed record Observation(IReadOnlyList<string> Entries, int OtherSites);

    /// <summary>
    /// Normalizes <paramref name="observer"/>'s record of one run of <paramref name="caseId"/>, after checking it: no bound
    /// was reached and every consumption's noted steps are a prefix of its evidence (all of it when
    /// <paramref name="succeeded"/>). A violation throws, naming the case.
    /// </summary>
    internal static Observation Normalize(string caseId, OpenSelectionObservations observer, bool succeeded)
    {
        Require(caseId, !observer.Overflowed, "the open-selection observation reached its bound");
        var consumptions = observer.Consumptions;
        foreach (var consumption in consumptions)
        {
            Require(caseId, consumption.Complete, "a consumption's evidence was cut short");
            Require(caseId, consumption.Noted.Count <= consumption.Steps.Count
                    && consumption.Noted.SequenceEqual(consumption.Steps.Take(consumption.Noted.Count)),
                $"the replay of {consumption.Name} noted [{Describe(consumption.Noted)}], not a prefix of its evidence [{Describe(consumption.Steps)}]");
            Require(caseId, !succeeded || consumption.Noted.Count == consumption.Steps.Count,
                $"a successful run's replay of {consumption.Name} noted {consumption.Noted.Count} of its {consumption.Steps.Count} steps");
        }

        var attributed = consumptions.Where(c => c.Site == OpenSelectionSite.SuppliedName).ToList();
        var ranks = Ranks(attributed);
        return new(attributed.Select(c => Render(c, ranks)).ToList(), consumptions.Count - attributed.Count);
    }

    /// <summary>The activations the consumptions mention, ascending: an activation's rank is its index here.</summary>
    internal static IReadOnlyList<long> Ranks(IEnumerable<ObservedOpenSelection> consumptions)
        => consumptions.SelectMany(c => c.MemberSerials.Concat(c.Steps.SelectMany(step => step.Serials))).Distinct().Order().ToList();

    /// <summary>The entry text of <paramref name="consumption"/> under the activation ranks <paramref name="ranks"/>.</summary>
    internal static string Render(ObservedOpenSelection consumption, IReadOnlyList<long> ranks)
        => $"{consumption.Record}|{consumption.Name}|{consumption.Provider}|{Exposure(consumption.Exposure, consumption.Required)}@" +
            $"{Reads(consumption.MemberSerials, ranks)}|{string.Join(";", consumption.Steps.Select(step => RenderStep(step, ranks)))}";

    /// <summary>The text of one step under the activation ranks <paramref name="ranks"/>.</summary>
    internal static string RenderStep(ObservedOpenTargetStep step, IReadOnlyList<long> ranks)
        => $"{step.Frame}:{step.Receiver}.{step.Member}[{Exposure(step.Exposure, step.Required)}]@{Reads(step.Serials, ranks)}";

    private static string Exposure(PropertyExposure exposure, IReadOnlyList<string> required) => exposure switch
    {
        PropertyExposure.Exported => "exported",
        PropertyExposure.LocalOnlyCapturedAncestorParameters => $"captured({string.Join(",", required)})",
        PropertyExposure.LocalOnlyConditionalAlgorithm => "conditional",
        _ => throw new ArgumentOutOfRangeException(nameof(exposure), exposure, "Unknown property exposure."),
    };

    private static string Reads(IReadOnlyList<long> serials, IReadOnlyList<long> ranks)
        => string.Join(",", serials.Select(serial => RankOf(serial, ranks).ToString(CultureInfo.InvariantCulture)));

    private static int RankOf(long serial, IReadOnlyList<long> ranks)
    {
        for (var rank = 0; rank < ranks.Count; rank++)
        {
            if (ranks[rank] == serial)
                return rank;
        }

        throw new InvalidOperationException($"Activation {serial} has no rank.");
    }

    private static string Describe(IEnumerable<ObservedOpenTargetStep> steps)
        => string.Join("; ", steps.Select(step => $"{step.Frame}:{step.Receiver}.{step.Member}@{string.Join(",", step.Serials)}"));

    private static void Require(string caseId, bool condition, string what)
    {
        if (!condition)
            throw new InvalidOperationException($"Open-consumption observation of '{caseId}': {what}.");
    }

    /// <summary>The <c>#guard</c> comparing Lean's trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => $"#guard openConsumptions {leanName} {(equal ? "==" : "!=")} some [{string.Join(", ", entries.Select(LeanAstEncoder.QuoteString))}]";

    /// <summary>
    /// The Lean half (emitted into <c>lean/CoreTests/HostParentDifferential.lean</c>): THE SAME OCCURRENCE, read from the
    /// Lean model's run. A supplied name's cell records the written name and the context it was supplied in
    /// (<c>NeedSuspension.expression</c>); its CALLABLE projection (<c>NeedProjection.step</c> over
    /// <c>EvalBody.projectNeedWritten</c>, memoized in <c>NeedCell.callable</c>) consumes the selection
    /// <c>lookupLexicalPropertyNoted owner name caller</c> with that very context, and the lookup is state-free
    /// (<c>MemberSettled.lookup_admissions_everywhere</c>: a selection observed once carries the same admissions from
    /// every state), so evaluating <c>lookupLexicalPropertyRaw</c> there from the final state yields exactly the
    /// selection that consumption noted — its target admissions in order, then the member
    /// (<c>RetainedCellReuse.noteOpenAccess_order</c>). The model records no trace (<c>EvalState</c> has no observation
    /// field); nothing here changes or reruns a semantic step.
    /// </summary>
    internal const string LeanDefinitions = """
        /-- Pin the consumption site used by the reconstruction below. With this caller, the name projection
            begins with the noted lookup. The continuation handles the projection outcome after its notes. -/
        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            ∃ k : Except Error ResolvedProperty → EvalM (Option Algorithm),
              EvalBody.projectNeedWritten rec (.resolve name) caller =
                (evalAttempt (lookupLexicalPropertyNoted owner name caller) >>= k) := by
          simp only [EvalBody.projectNeedWritten, h]
          exact ⟨_, rfl⟩

        /-- R-1, THE OPEN-TARGET RULE'S EVIDENCE (`OpenConsumptionTrace`): a member's exposure as a consumption trace
            writes it. -/
        def openExposureText : PropExposure → String
          | .exported => "exported"
          | .localCapturedAncestorParams required => "captured(" ++ String.intercalate "," required ++ ")"
          | .localConditional => "conditional"

        /-- The display name of the `open` whose frame an admission's refusal carries (`OpenAdmission.underOpen`,
            `CtxMsg.openMsg`). -/
        def openFrameOf (msg : String) : String :=
          let pre := "while resolving open: "
          if msg.startsWith pre then (msg.drop pre.length).toString else msg

        /-- One admitted `open`-target step (`OpenAdmission`): its frame, the step's receiver as written and member,
            the member's exposure, and the activations the access used. -/
        structure OpenStepObservation where
          frame : String
          receiver : String
          member : String
          exposure : String
          reads : List Nat

        /-- One consumed `open` selection: the alias whose retained cell's computation consumed it (the name its reuse
            refusal carries, `aliasReuseRefusal`), the selected member, the providing `open`, the member's exposure and
            the activations its admission uses (`memberAccessActivations`), and the selection's target admissions in
            order (`ResolvedProperty.openAdmissions`). -/
        structure OpenConsumptionObservation where
          record : String
          name : String
          provider : String
          exposure : String
          reads : List Nat
          steps : List OpenStepObservation

        def openStepObservation (admission : OpenAdmission) : OpenStepObservation :=
          match admission.refusal with
          | .withContext msg (.localOnlyProperty receiver member exposure) =>
              { frame := openFrameOf msg, receiver := receiver, member := member,
                exposure := openExposureText exposure, reads := admission.reads }
          -- No resolution reports another shape (`openAdmissionOf` under `OpenAdmission.underOpen`); no C# step is
          -- written so, and a guard fails on it.
          | _ => { frame := "?", receiver := "?", member := "?", exposure := "?", reads := admission.reads }

        def openRecordName (state : EvalState) (address : Nat) : String :=
          match cellInputsAt? address state.cellInputs.records with
          | some record =>
              match record.refusal with
              | .localOnlyProperty _ name _ => name
              | _ => "?"
          | none => "?"

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED NAME'S PROJECTION, inside retained cells'
            computations: every cell of the final state whose suspension is a written name supplied in a context marked
            by a retained cell (`EvalCtx.inputRecord`) and whose CALLABLE projection ran, with the selection that
            projection consumed — the state-free lookup at the cell's own context — when an `open` provided it. A
            structural selection, a failed lookup and a cell never projected give none. -/
        def openConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut entries := #[]
          for cell in state.needs do
            let .expression (.resolve name) caller _ := cell.suspension | continue
            let .projected _ := cell.callable | continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            let (.ok resolved, _) := (lookupLexicalPropertyRaw owner name caller).runState state | continue
            let some refusal := resolved.openRefusal | continue
            let .localOnlyProperty provider member exposure := refusal | failure
            guard (member == name && resolved.openAdmissions.length ≤ 4096)
            entries := entries.push { record := openRecordName state record, name := member, provider := provider,
                                      exposure := openExposureText exposure,
                                      reads := memberAccessActivations caller resolved.owner resolved.binding,
                                      steps := resolved.openAdmissions.map openStepObservation }
          return entries.toList

        def openInsertRead (read : Nat) : List Nat → List Nat
          | [] => [read]
          | other :: rest =>
              if read < other then read :: other :: rest
              else if read == other then other :: rest
              else other :: openInsertRead read rest

        def openReadRank (ranks : List Nat) (read : Nat) : Nat := (ranks.takeWhile (· != read)).length

        def openReadsText (ranks : List Nat) (reads : List Nat) : String :=
          String.intercalate "," (reads.map fun read => toString (openReadRank ranks read))

        /-- THE TRACE A GUARD COMPARES with the C# observation (`OpenConsumptionTrace`): one text per consumption —
            `record|name|provider|exposure@reads|step;…`, each step `frame:receiver.member[exposure]@reads` — every
            activation written as its rank among the activations the entries mention. Keep cell order: the
            multi-lookup witness projects its cells in allocation order. -/
        def openConsumptions (c : ProgramCase) : Option (List String) := do
          let observed ← openConsumptionObservations c
          let ranks := observed.foldl (fun ranks entry =>
            (entry.reads ++ entry.steps.flatMap (·.reads)).foldl (fun ranks read => openInsertRead read ranks) ranks) []
          return observed.map fun entry =>
            entry.record ++ "|" ++ entry.name ++ "|" ++ entry.provider ++ "|" ++ entry.exposure ++ "@"
              ++ openReadsText ranks entry.reads ++ "|"
              ++ String.intercalate ";" (entry.steps.map fun step =>
                step.frame ++ ":" ++ step.receiver ++ "." ++ step.member ++ "[" ++ step.exposure ++ "]@"
                  ++ openReadsText ranks step.reads)
        """;
}
