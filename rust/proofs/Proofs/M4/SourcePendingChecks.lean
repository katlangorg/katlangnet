import Proofs.M4.SourceValidationEntry

/-! For a source with any pending body, separate the obligation to
exclude production limits from the semantics of a clean validator loop.
Both are necessary, even for an unreachable pending record. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules

def CleanChecks (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access) : Prop :=
  ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∀ reason, admission.validation.check g s (.Expr i) ≠ .ok (.Limit reason)

def WalkChecks (g : graph.Graph) (i : graph.Node) (acc : Slice host.Access) : Prop :=
  ∀ s, admission.order.declarations g (.Expr i) = .ok s →
    admission.declarations.conflict g acc s = .ok none → s.duplicate = none →
    ∀ keep, Listing s keep →
      ∀ state t out, SourceMeter.Entered g s (.Expr i) keep state →
        admission.validation.check_loop g s state = .ok (t,out) → t.failure = none →
        admission.validation.check g s (.Expr i) = .ok (out.getD .Admitted) →
        Judges g keep [⟨.Expr i,[],none⟩] (out.getD .Admitted)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

theorem source_reads {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s) :
    ∀ p ∈ s.after.val, ∃ es, Children g true p es ∧ es.length ≤ Usize.max := by
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  obtain ⟨_,tour,_⟩ := seq.visit
  intro p hit
  have mem := Labels.included active tour ((seq.same _ tour).mem_iff.mpr hit)
  have whole := (List.mem_filter.mp mem).1
  have full := edges p whole
  exact ⟨_,full.1,full.2.length_eq.le.trans (layout.bounded p (nodes ▸ whole))⟩

theorem checked_from_walk (clean : CleanChecks g i acc) (walk : WalkChecks g i acc) :
    Checks g i acc r := by
  apply checks_by_index facts bounds layout start depth active nodes edges
  intro s scan distinct unique _ result check
  have reads := source_reads facts bounds layout start depth active nodes edges scan
  have no : ∀ reason, result ≠ .Limit reason := fun reason eq =>
    clean s scan distinct unique reason (eq ▸ check)
  obtain ⟨keep,marks,_⟩ := source_listing facts bounds layout start depth active nodes edges scan
  obtain ⟨state,t,out,entry,loop,last,rfl⟩ := SourceMeter.validator_entry keep reads check no
  exact .inr ⟨keep,marks.marks,walk s scan distinct unique keep marks state t out entry loop last check⟩

theorem pending_checks_iff (waiting : ∃ a ∈ g.bodies.val, a.pending = true) :
    Checks g i acc r ↔ CleanChecks g i acc ∧ WalkChecks g i acc := by
  refine ⟨?_,fun h => checked_from_walk facts bounds layout start depth active nodes edges h.1 h.2⟩
  intro checks
  have impossible {result} (stop : Stopped g (.Expression i) result) : False := by
    obtain ⟨_,_,table,_⟩ := (stopped_iff facts.node rfl).mp stop
    obtain ⟨a,mem,wait⟩ := waiting
    exact Bool.noConfusion (wait.symm.trans (table.direct a mem))
  constructor
  · intro s scan distinct unique reason check
    rcases checks.rules s scan distinct unique _ check with stop|⟨_,_,judged⟩
    · exact impossible stop
    exact judged.no_limit reason rfl
  intro s scan distinct unique keep marks _ _ _ _ _ _ check
  rcases checks.rules s scan distinct unique _ check with stop|valid
  · exact False.elim (impossible stop)
  exact (validated_iff_judges facts bounds layout start depth active nodes edges scan marks.marks).mp valid

theorem source_checks (space : DirectSpace g)
    (pending : (∃ a ∈ g.bodies.val, a.pending = true) →
      CleanChecks g i acc ∧ WalkChecks g i acc) : Checks g i acc r := by
  by_cases wait : ∃ a ∈ g.bodies.val, a.pending = true
  · exact (pending_checks_iff facts bounds layout start depth active nodes edges wait).mpr
      (pending wait)
  exact direct_checks facts bounds layout start depth active nodes edges
    (fun a h => Bool.eq_false_iff.mpr (fun bad => wait ⟨a,h,bad⟩)) space

end RustM4.SourceAdmission
