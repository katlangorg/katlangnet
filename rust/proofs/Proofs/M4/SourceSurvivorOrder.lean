import Proofs.M4.SourceJoinSurvivors
import Proofs.M4.Priority

/-! The selected program identifies surviving declarations by their
written identities. The scan starts at the selected arm in this program,
not at the old provisional body in the submitted copy. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

/-- Only the arm that the selected scope actually points to needs a
declaration scan. An absent arm or other ingress leaves the index empty. -/
def SurvivorReads (a : Analysis) (view : graph.Instance) (xs : List graph.Instance) : Prop :=
  ∃ l, a.scopes.levels.val[view.val]? = some l ∧
    match l.ingress with
    | some (.Arm family index) =>
      ∃ b, a.program.bodies.val[family.val]? = some b ∧
        match b.arms.val[index.val]? with
        | none => xs = []
        | some arm =>
          ∃ s, admission.order.declarations a.program (.Body arm.body) = .ok s ∧
            xs = s.before.val ∧ ∀ i ∈ xs, ∃ p, a.program.bodies.val[i.val]? = some p
    | _ => xs = []

def Surviving (g : graph.Graph) (xs : List graph.Instance) (joined : scope.Index Unit) : Prop :=
  Ownership.Aligned joined ∧ joined.entries.val.length ≤ xs.length ∧
  ∀ k : Usize, Ownership.Entry joined k 0#usize () ↔
    ∃ i ∈ xs, ∃ b, g.bodies.val[i.val]? = some b ∧ b.written = k

theorem survivor_order {a : Analysis} {view : graph.Instance} {xs : List graph.Instance}
    (ready : SurvivorReads a view xs) :
    ∃ t, admission.joining.surviving a view = .ok t ∧ Surviving a.program xs t := by
  obtain ⟨l,atL,scan⟩ := ready
  obtain ⟨t,make,ok,len,absent⟩ := Ownership.empty Unit
  have no (k) : ¬Ownership.Entry t k 0#usize () :=
    fun hit => by cases (absent k 0#usize ()).mpr hit
  have skip (nil : xs = []) : ∃ u, (Result.ok t) = .ok u ∧ Surviving a.program xs u := by
    exact ⟨t,rfl,ok,by simp [len],by simp [nil,no]⟩
  simp only [admission.joining.surviving,make,scope.Scopes.level,fetch,deref_val,atL,bind_ok]
  cases ingress : l.ingress <;> rw [ingress] at scan
  case none => exact skip scan
  case some how =>
    cases how <;> try exact skip scan
    rename_i family index
    obtain ⟨b,read,scan⟩ := scan
    simp only [(Admit.body_iff a.program family b).mpr read,bind_ok]
    cases get : b.arms.val[index.val]? <;> rw [get] at scan
    case none => exact skip scan
    case some arm =>
      obtain ⟨s,call,rfl,readable⟩ := scan
      have tail : Rest ⟨alloc.vec.Vec.deref s.before,0⟩ s.before.val := by simp [Rest]
      obtain ⟨u,run,good,size,found⟩ := source_join_survivors tail ok readable (by simp [len])
      refine ⟨u,?_,good,by simpa [len] using size,?_⟩
      · simpa [call,core.slice.Slice.iter] using run
      intro k
      simp [found,no]

end RustM4.Clauses
