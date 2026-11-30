using System.Globalization;

namespace KatLang.Tests;

/// <summary>
/// The C# half of the R-1 OPEN-TARGET EVIDENCE comparison (ledger R-1, the <c>open</c>-target rule): the consumed
/// <c>open</c> selections of one run inside retained runtime-alias cells' computations
/// (<see cref="OpenSelectionObservations"/>), read at TWO compared sites, each normalized to the text a generated Lean
/// guard (<see cref="LeanDefinitions"/>) computes from the Lean model's own run:
/// <list type="bullet">
/// <item>the SUPPLIED-NAME PROJECTION (<c>openConsumptions</c>): a supplied written name's CALLABLE projection, in
/// consumption order;</item>
/// <item>the LINK RECEIVER'S CALLEE (<c>openReceiverConsumptions</c>): the callee lookup of a supplied
/// <c>X.Algorithm</c> link's receiver call (<c>A = Sel(1).Algorithm</c>: <c>Sel</c>), made by the receiver cell's
/// VALUE execution, in consumption order — which is the receivers' allocation order (<see cref="Normalize"/> checks
/// it), the order Lean reads the cells in.</item>
/// </list>
/// <para><b>One entry per consumption</b>:
/// <c>record|name|provider|exposure@reads|step;step;…</c>, each step <c>frame:receiver.member[exposure]@reads</c> —
/// the alias whose cell's computation consumed the selection, the selected member, the providing <c>open</c>, the
/// member's exposure (<c>exported</c>, <c>captured(names)</c>, <c>conditional</c>) and the activations its admission
/// uses, then EVERY admitted target step in replay order: the earlier consulted levels' first, a remembered range
/// expanded in place, each step under the frame of the <c>open</c> whose target reached it.</para>
/// <para><b>Normalization, and what it keeps.</b> An activation is written as its RANK among the activations every
/// compared entry of the same list mentions, in recording order (C# serials, Lean activation indices): the rank keeps
/// which steps share an owner, which owner came first and every read's position, and drops only the engine-local
/// numbering. The C# remembered ranges (<c>OpenTargetAdmission.Repeat</c>) are expanded exactly as the production
/// replay expands them, so repetition is kept. Lookup occurrences and their steps keep their order. The supplied-name
/// multi-lookup witness projects its compared cells in allocation order, the order Lean can recover from the final
/// heap; a link's receiver cell is allocated by the channel that demands it, so the receivers' allocation order IS
/// the order their callees were consumed. Every other consuming site — a plain supplied call's callee among them,
/// whose cell is demanded in no order the final heap records — is counted (<see cref="Observation.OtherNames"/>) and
/// not compared.</para>
/// <para><b>Independent checks.</b> Every observed consumption's production replay notes a prefix of its evidence, the
/// whole of it on a run that succeeded, each receiver's computation consumes at most once and in its allocation order,
/// and no link receiver ran outside an invocation plan, where its lookup could not be attributed
/// (<see cref="Normalize"/>); the three observed routes agree. The values, payloads and publication guards of the case
/// stay what they are: this comparison adds to them.</para>
/// </summary>
public static class OpenConsumptionTrace
{
    /// <summary>
    /// The compared entries of the two sites, each list in consumption order, and the selected names of the
    /// consumptions at every other site, in consumption order.
    /// </summary>
    public sealed record Observation(IReadOnlyList<string> Entries, IReadOnlyList<string> ReceiverEntries, IReadOnlyList<string> OtherNames)
    {
        /// <summary>The number of consumptions at sites the comparison leaves out.</summary>
        public int OtherSites => OtherNames.Count;
    }

    /// <summary>
    /// Normalizes <paramref name="observer"/>'s record of one run of <paramref name="caseId"/>, after checking it: no bound
    /// was reached, every consumption's noted steps are a prefix of its evidence (all of it when
    /// <paramref name="succeeded"/>), no supplied link's call receiver ran outside an invocation plan, and the link
    /// receivers' consumptions are ONE per receiver in the receivers' allocation order (their ordinals strictly
    /// increase). A violation throws, naming the case.
    /// </summary>
    internal static Observation Normalize(string caseId, OpenSelectionObservations observer, bool succeeded)
    {
        Require(caseId, !observer.Overflowed, "the open-selection observation reached its bound");
        Require(caseId, observer.UnplannedLinkReceivers == 0,
            "a supplied link's call receiver ran outside an invocation plan, so its callee's consumption cannot be attributed");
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
        var receivers = consumptions.Where(c => c.Site == OpenSelectionSite.LinkReceiverCallee).ToList();
        int? previous = null;
        foreach (var receiver in receivers)
        {
            Require(caseId, receiver.Receiver is { } ordinal && (previous is null || ordinal > previous),
                $"the receivers' consumptions [{string.Join(", ", receivers.Select(r => $"{r.Name}#{r.Receiver}"))}] are not one per receiver in allocation order");
            previous = receiver.Receiver;
        }

        var ranks = Ranks(attributed);
        var receiverRanks = Ranks(receivers);
        return new(attributed.Select(c => Render(c, ranks)).ToList(), receivers.Select(c => Render(c, receiverRanks)).ToList(),
            consumptions.Where(c => c.Site == OpenSelectionSite.Other).Select(c => c.Name).ToList());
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

    /// <summary>The <c>#guard</c> comparing Lean's supplied-name trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string Guard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openConsumptions", leanName, entries, equal);

    /// <summary>The <c>#guard</c> comparing Lean's link-receiver trace of <paramref name="leanName"/> with <paramref name="entries"/>.</summary>
    internal static string ReceiverGuard(string leanName, IReadOnlyList<string> entries, bool equal = true)
        => GuardOf("openReceiverConsumptions", leanName, entries, equal);

    /// <summary>
    /// The <c>#guard</c> comparing Lean's allocation order of <paramref name="leanName"/>'s plain supplied calls that
    /// consumed an <c>open</c> selection (<c>openPlainCallOrder</c>, not compared with C#) with <paramref name="names"/>.
    /// </summary>
    internal static string PlainCallOrderGuard(string leanName, IReadOnlyList<string> names, bool equal = true)
        => GuardOf("openPlainCallOrder", leanName, names, equal);

    private static string GuardOf(string function, string leanName, IReadOnlyList<string> entries, bool equal)
        => $"#guard {function} {leanName} {(equal ? "==" : "!=")} some [{string.Join(", ", entries.Select(LeanAstEncoder.QuoteString))}]";

    /// <summary>
    /// The Lean half (emitted into <c>lean/CoreTests/HostParentDifferential.lean</c>): THE SAME OCCURRENCES, read from the
    /// Lean model's run. A supplied cell records its written expression and the context it was supplied in
    /// (<c>NeedSuspension.expression</c>). A supplied NAME's CALLABLE projection (<c>NeedProjection.step</c> over
    /// <c>EvalBody.projectNeedWritten</c>, memoized in <c>NeedCell.callable</c>) begins with the noted lookup
    /// <c>lookupLexicalPropertyNoted owner name caller</c> in that very context; so does the VALUE of a supplied link's
    /// receiver call of a written name (<c>NeedLink.receiverCell</c>, demanded at once; its plan's
    /// <c>NeedPlan.executeAlong</c>, whose callee phase is <c>resolveCalleeAlg</c> → <c>resolveAlg</c> →
    /// <c>lookupLexicalProperty</c>), each hop pinned by a definitional example. The lookup is state-free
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

        /-- Pin the RECEIVER site used by `openReceiverConsumptions`, one step of the evaluator at a time. (1) Both
            channels of a supplied link establish its receiver cell and demand that cell's VALUE at once, so the
            receivers' computations begin in the order the cells are allocated. -/
        example (classify : NeedPlan.CallShape → EvalM PlanRoute) (demand : Nat → EvalM CountedResult) (a : Nat) :
            ∃ k : Nat → CountedResult → EvalM Nat,
              NeedLink.decodeCallee classify demand a = (NeedLink.receiverCell a >>= fun r => demand r >>= k r) :=
          ⟨_, rfl⟩

        /-- (2) The VALUE of a suspended call whose callee is a written name is its plan's execution, whose route
            the classifier decides without a lookup. -/
        example (ev : Expr → EvalCtx → ValEnv → EvalM CountedResult) (rec : EvalRec) (demand : Nat → EvalM CountedResult)
            (a : Nat) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
            NeedDemand.suspendedValue ev rec.planRoute demand a (.expression (.call (.resolve name) args) caller values) =
              (do match ← withCtx (CtxMsg.call (.resolve name))
                      (NeedPlan.routeOf rec.planRoute.classify a ⟨.resolve name, args, caller, values, .call⟩) with
                  | .intrinsic => reCountValueBoundary <$> ev (.call (.resolve name) args) caller values
                  | r => NeedPlan.executeAlong rec.planRoute a ⟨.resolve name, args, caller, values, .call⟩ r) :=
          rfl

        example (rec : EvalRec) (name : Ident) (args : OutputBundle) (caller : EvalCtx) (values : ValEnv) :
            rec.planRoute.classify ⟨.resolve name, args, caller, values, .call⟩ = pure .call :=
          rfl

        /-- (3) The execution's first phase is the callee law in the cell's own context; its name arm is the noted
            lookup. -/
        example (rec : EvalRec) (a : Nat) (shape : NeedPlan.CallShape) :
            ∃ k : Algorithm → EvalM CountedResult,
              NeedPlan.executeAlong rec.planRoute a shape .call =
                (withCtx shape.ctxMsg (rec.resolveCalleeAlg shape.callee shape.caller) >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) :
            EvalBody.resolveCalleeAlg rec (.resolve name) caller = rec.resolveAlg (.resolve name) caller :=
          rfl

        example (rec : EvalRec) (name : Ident) (caller : EvalCtx) (owner : Algorithm) (rest : List Algorithm)
            (h : caller.callStack = owner :: rest) :
            EvalBody.resolveAlg rec (.resolve name) caller = rec.lookupLexical owner name caller := by
          simp only [EvalBody.resolveAlg, h]

        example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            ∃ k : ResolvedProperty → EvalM ResolvedProperty,
              EvalBody.lookupLexicalProperty rec owner name caller = (lookupLexicalPropertyNoted owner name caller >>= k) :=
          ⟨_, rfl⟩

        example (rec : EvalRec) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            ∃ k : ResolvedProperty → EvalM Algorithm,
              rec.lookupLexical owner name caller = (rec.lookupLexicalProperty owner name caller >>= k) :=
          ⟨_, rfl⟩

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

        /-- THE SELECTION ONE OCCURRENCE CONSUMED: the noted lookup of `name` at `caller` (whose call stack starts with
            `owner`) inside the computation of the retained cell `record`, recomputed from `state`. The lookup is
            state-free (`MemberSettled.lookup_admissions_everywhere`), so this is exactly the selection that occurrence
            noted. `some none` for a structural selection or a failed lookup; `none` (a failed guard) for an `open`
            selection of another member or with a refusal no C# step writes. -/
        def openConsumptionOf? (state : EvalState) (record : Nat) (owner : Algorithm) (name : Ident) (caller : EvalCtx) :
            Option (Option OpenConsumptionObservation) :=
          match (lookupLexicalPropertyRaw owner name caller).runState state with
          | (.ok resolved, _) =>
              match resolved.openRefusal with
              | none => some none
              | some (.localOnlyProperty provider member exposure) =>
                  if member == name && resolved.openAdmissions.length ≤ 4096 then
                    some (some { record := openRecordName state record, name := member, provider := provider,
                                 exposure := openExposureText exposure,
                                 reads := memberAccessActivations caller resolved.owner resolved.binding,
                                 steps := resolved.openAdmissions.map openStepObservation })
                  else none
              | some _ => none
          | _ => some none

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED NAME'S PROJECTION, inside retained cells'
            computations: every cell of the final state whose suspension is a written name supplied in a context marked
            by a retained cell (`EvalCtx.inputRecord`) and whose CALLABLE projection ran, with the selection that
            projection consumed (`openConsumptionOf?`) when an `open` provided it. A structural selection, a failed lookup
            and a cell never projected give none. -/
        def openConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let mut entries := #[]
          for cell in state.needs do
            let .expression (.resolve name) caller _ := cell.suspension | continue
            let .projected _ := cell.callable | continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => entries := entries.push entry
          return entries.toList

        /-- The receiver cells of the SUPPLIED `X.Algorithm` links of a heap (`NeedLink.receiverCell`): links written as an
            argument or an alias row — not a planned invocation's callee link (`NeedInvocationRole.link`, whose receiver
            keeps the invocation receiver evaluator) — whose written receiver is no parameter, so each receiver cell was
            allocated for that link alone and holds the written receiver itself. -/
        def suppliedLinkReceivers (needs : Array NeedCell) : List Nat :=
          needs.toList.filterMap fun link =>
            match link.receiver, link.suspension with
            | some r, .expression source _ _ =>
                match linkEdge? source with
                | some (.param _, _) => none
                | some _ => if link.invocation == .link then none else some r
                | none => none
            | _, _ => none

        /-- THE CONSUMED `open` SELECTIONS OF ONE PLAIN RUN AT A SUPPLIED LINK RECEIVER'S CALLEE, inside retained cells'
            computations: every receiver cell of a supplied link (`suppliedLinkReceivers`) whose suspension is a call of a
            written name, supplied in a context marked by a retained cell, and whose VALUE computation began — its plan's
            execution, whose first phase is the callee's noted lookup at the cell's own context (the pins above) — with
            the selection that lookup consumed (`openConsumptionOf?`) when an `open` provided it. The cells are read in
            allocation order, which is the order the receivers' computations began: each channel establishes its link's
            receiver and demands it at once. -/
        def openReceiverConsumptionObservations (c : ProgramCase) : Option (List OpenConsumptionObservation) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut entries := #[]
          for address in List.range state.needs.size do
            if !receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
            if let .suspended := cell.state then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => entries := entries.push entry
          return entries.toList

        /-- NOT COMPARED, AND WHY: the callee names of the PLAIN supplied calls — no supplied link's receiver — whose VALUE
            computation began inside a retained cell's computation and selected through an `open`, in allocation order.
            Such a cell is allocated when its call's supply is formed and demanded whenever its consumer needs it, and the
            final heap keeps no record of that order: allocation order is all this reconstruction can give. -/
        def openPlainCallOrder (c : ProgramCase) : Option (List String) := do
          let (_, state) := (runResultM c.expr c.rootRows).runState EvalState.empty
          guard (state.needs.size ≤ 1024)
          let receivers := suppliedLinkReceivers state.needs
          let mut names := #[]
          for address in List.range state.needs.size do
            if receivers.contains address then continue
            let some cell := state.needs[address]? | continue
            let .expression (.call (.resolve name) _) caller _ := cell.suspension | continue
            if let .suspended := cell.state then continue
            let some record := caller.inputRecord | continue
            let owner :: _ := caller.callStack | continue
            match openConsumptionOf? state record owner name caller with
            | none => failure
            | some none => continue
            | some (some entry) => names := names.push entry.name
          return names.toList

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
            activation written as its rank among the activations the entries of the one list mention. -/
        def openTrace (observed : List OpenConsumptionObservation) : List String :=
          let ranks := observed.foldl (fun ranks entry =>
            (entry.reads ++ entry.steps.flatMap (·.reads)).foldl (fun ranks read => openInsertRead read ranks) ranks) []
          observed.map fun entry =>
            entry.record ++ "|" ++ entry.name ++ "|" ++ entry.provider ++ "|" ++ entry.exposure ++ "@"
              ++ openReadsText ranks entry.reads ++ "|"
              ++ String.intercalate ";" (entry.steps.map fun step =>
                step.frame ++ ":" ++ step.receiver ++ "." ++ step.member ++ "[" ++ step.exposure ++ "]@"
                  ++ openReadsText ranks step.reads)

        /-- The supplied-name trace, in cell order: the multi-lookup witness projects its cells in allocation order. -/
        def openConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openConsumptionObservations c)

        /-- The link-receiver trace, in receiver allocation order: the order the receivers' computations began. -/
        def openReceiverConsumptions (c : ProgramCase) : Option (List String) := do
          return openTrace (← openReceiverConsumptionObservations c)
        """;
}
