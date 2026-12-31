import Proofs.M4.SourceJoinedCheck
import Proofs.M4.SourceClauseAttach
import Proofs.M4.SourceClauseRefuse
import Proofs.M4.SourceClauseTail
import Proofs.M4.SourceArmViews

/-! Admission can rewrite the reported site but the family slot is
still readable when the selected arm must be put back. The accepted
path needs the new views and the recording pass only on admission. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source Configured

/-- Conditions still needed on the graph after attaching a copy. -/
def Recheck (a input : Analysis) (original : graph.Instance) (mark : Attempt) (spreads : Bool)
    (r : materialization.Request) (i root : graph.Instance) (g : graph.Graph) : Prop :=
  ∃ v h, admission.check_root g root = .ok (v,h) ∧
    (∀ reason, v = .Structure reason →
      FiniteDepth h (.Expr (alloc.vec.Vec.len g.nodes)) ∧ FiniteDepth h (.Body i)) ∧
    (v = .Admitted →
      Views input {a with program := h} original ∧
      ∀ m, Modules.join a.modules r.item.body = .ok m →
        ∃ b, materialization.record_admission {a with program := h,modules := m} = .ok b) ∧
    (v ≠ .Admitted → ∀ w, w ≠ admission.Verdict.Admitted →
      ∀ g', materialization.attach h r.place r.item.body = .ok g' →
        ∀ m, Modules.refuse a.modules r.item.body w = .ok m →
          Renewal {a with admission := some w,program := g',modules := m} mark spreads i)

theorem at_family {a input : Analysis} {original i root : graph.Instance} {mark : Attempt}
    {spreads : Bool} {r : materialization.Request} {family : graph.Algorithm}
    (here : a.root = some root)
    (read : a.program.bodies.val[r.place.family.val]? = some family)
    (check : ∀ g, materialization.attach a.program r.place i = .ok g →
      Recheck a input original mark spreads r i root g) :
    ∃ b, materialization.judge a r i = .ok b ∧
      Disposition (fun z => Views input z original) mark spreads i b := by
  obtain ⟨arms,write,_,_⟩ := attach (p := r.place) read i
  obtain ⟨v,h,run,finite,keep,undo⟩ := check _ write
  obtain ⟨w,joinedAt,yes⟩ := checked_at_arm run i r.«import» finite
  simp only [materialization.judge,here,write,bind_ok,joinedAt,uncurry_apply_pair]
  rw [←here]
  by_cases accept : w = .Admitted
  · obtain ⟨view,record⟩ := keep (yes.mp accept)
    obtain ⟨m,join,_⟩ := joined a.modules r.item.body
    obtain ⟨b,save⟩ := record m join
    obtain ⟨d,rfl,_⟩ := Route.recorded save
    subst w
    simp only [bind_ok,↓reduceIte,join,save]
    exact ⟨_,rfl,fun _ => view,fun no => (no rfl).elim⟩
  have slot : h.bodies.val[r.place.family.val]? = some {family with arms} := by
    have same := (Access.admission_frame run).2.2.1
    rw [congrArg graph.Graph.bodies same]
    exact Lowering.put_self read _
  obtain ⟨_,restore,_⟩ := attach (p := r.place) slot r.item.body
  obtain ⟨m,refuse,_⟩ := source_clause_refuse a.modules r.item.body w
  have back := undo (mt yes.mpr accept) w accept _ restore m refuse
  cases w
  case Admitted => exact (accept rfl).elim
  all_goals
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte,restore,refuse]
    exact ⟨_,rfl,fun h => (accept (Option.some.inj h)).elim,fun _ => back⟩

end RustM4.Clauses
