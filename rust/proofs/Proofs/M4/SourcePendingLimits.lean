import Proofs.M4.AdmissionSequence
import Proofs.M4.SourcePendingChecks

/-! Locate the pending-body limit question at publication. After
structural success the wrapper reports a limit exactly when the actual
conflict-free validation call does. The equivalence below characterizes
the former contract with an unfiltered host table. The current source
contract requires a measured stop for a pending validation limit. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

def PendingSafe : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
    ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      (∃ b ∈ a.program.bodies.val, b.pending = true) →
      ∀ reason, a.admission ≠ some (.Limit reason)

theorem pending_safe (verdict : SourceOutcomes SourceDecision) : PendingSafe := by
  intro t cap profile ops policy inputs fit a call pending reason limit
  exact pending_limit_obstruction fit call limit pending verdict

theorem Wrapper.clean_iff {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram}
    (facts : Wrapper g id v i acc) (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) :
    CleanChecks g i acc ↔ ∀ reason, v ≠ .Limit reason := by
  obtain ⟨_,passed⟩ := (check_iff layout start standard.2.2.1).mpr (by rwa [standard.1])
  rcases no_parents facts.parents facts.check with ⟨_,err,_⟩|⟨_,ps,_,_,clean,trace⟩
  · cases Result.ok_injective (passed.symm.trans err)
  cases trace with
  | provenance bad => cases Result.ok_injective (clean.symm.trans bad)
  | declaration _ read conflict _ =>
    refine iff_of_true ?_ (fun _ h => nomatch h)
    intro s scan distinct
    cases Result.ok_injective (read.symm.trans scan)
    cases Result.ok_injective (conflict.symm.trans distinct)
  | duplicate _ read _ found _ =>
    refine iff_of_true ?_ (fun _ h => nomatch h)
    intro s scan _ unique
    cases Result.ok_injective (read.symm.trans scan)
    rw [found] at unique
    contradiction
  | validation _ read conflict unique run =>
    constructor
    · intro checks reason hit
      exact checks _ read conflict unique reason (hit ▸ run)
    intro no s scan _ _ reason limit
    cases Result.ok_injective (read.symm.trans scan)
    exact no reason (Result.ok_injective (run.symm.trans limit))

/-- The completed declaration and index proofs remove the need to
supply any separate order, conflict, duplicate or active-mark facts.
Only an unfiltered graph uses the host walk's capacity bounds. -/
theorem coverage_pending_iff (total : Configured.Total)
    (rest : ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
      ∀ a, with_modules t cap profile ops policy inputs = .ok a →
      ∀ id v, a.document.root = some id → a.root = some id → a.admission = some v →
      ∀ i acc, Wrapper a.program id v i acc →
        Remaining a.program ∧
        ((∀ b ∈ a.program.bodies.val, b.pending = false) → DirectSpace a.program) ∧
        ((∃ b ∈ a.program.bodies.val, b.pending = true) → WalkChecks a.program i acc)) :
    SourceOutcomes SourceDecision ↔ PendingSafe := by
  refine ⟨pending_safe,?_⟩
  intro safe
  apply outcomes total
  intro t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  obtain ⟨bounds,space,walk⟩ :=
    rest t cap profile ops policy inputs fit a call id v parsed root verdict i acc facts
  apply facts.decision bounds
  intro d r layout start depth active nodes edges
  have stages : Checks a.program i acc r → Stages a.program i acc r := fun checks =>
    ⟨checks.inventory,source_declaration_order _ _ _ _ facts.toPrepared bounds d r
      layout start depth active nodes edges,checks.rules⟩
  apply stages
  by_cases wait : ∃ b ∈ a.program.bodies.val, b.pending = true
  · have no : ∀ reason, v ≠ .Limit reason := fun reason eq =>
      safe t cap profile ops policy inputs fit a call wait reason (verdict.trans (congrArg some eq))
    exact checked_from_walk facts.toPrepared bounds layout start depth active nodes edges
      ((facts.clean_iff layout start depth).mpr no) (walk wait)
  have direct : ∀ b ∈ a.program.bodies.val, b.pending = false :=
    fun b h => Bool.eq_false_iff.mpr (fun bad => wait ⟨b,h,bad⟩)
  exact direct_checks facts.toPrepared bounds layout start depth active nodes edges direct (space direct)

end RustM4.SourceAdmission
