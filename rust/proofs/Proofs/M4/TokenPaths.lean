import Proofs.M4.SymbolRooms
import Proofs.M4.Priority
import Proofs.M4.Cache
import Proofs.M4.Architecture

/-! Any level reached by preflight has at most the remaining budget's
worth of parents. A token takes two words. The coherence key walks this
very chain, including when a second edge reaches the same level. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2 Structural
open katlang_kernel.admission.provenance

variable {g : graph.Graph} {d : Diagram} {p : graph.Parent}

theorem described_level (layout : Layout g .Evaluation d)
    (here : preflight.Part.Level p ∈ d.nodes) :
    ∃ l a, graph.Graph.level g p = .ok l ∧ graph.Graph.body g l.view = .ok a ∧
      ∀ k, a.parent = some k → bare (.Level k) ∈ d.edges (.Level p) := by
  have edges : Children g false (.Level p) (d.edges (.Level p)) := layout.arcs _ here
  generalize eq : d.edges (.Level p) = arcs at edges ⊢
  cases edges with
  | @level _ l a _ found read _ _ =>
    refine ⟨l,a,by simp [graph.Graph.level,fetch,found],(Admit.body_iff ..).mpr read,?_⟩
    intro k hit
    simp [levelEdges,parents,hit]

theorem cost_one (layout : Layout g .Evaluation d) (here : preflight.Part.Level p ∈ d.nodes) :
    d.weight (.Level p) = 1 := by
  obtain ⟨_,charge⟩ := layout.charges _ here none
  generalize eq : d.weight (.Level p) = n at charge ⊢
  cases charge
  rfl

theorem parent_key {m : Nat} {u : Symbols} {next : Option graph.Parent}
    (layout : Layout g .Evaluation d) (encoding : Encoding g.levels.val)
    (tail : ∀ q, next = some q → preflight.Part.Level q ∈ d.nodes ∧ Below d (.Level q) m)
    (room : u.val.length + 2 * m ≤ Usize.max) :
    ∃ w, description_loop3 next g u = .ok w := by
  induction m using Nat.strong_induction_on generalizing next u with
  | ind m ih =>
    cases next with
    | none => exact ⟨u,by rw [description_loop3]⟩
    | some p =>
      obtain ⟨here,below⟩ := tail p rfl
      obtain ⟨l,a,read,body,more⟩ := described_level layout here
      have token := (uniqueToken encoding read).1
      have fee := cost_one layout here
      have pos : 0 < m := by
        cases below with
        | node fit _ _ => omega
      obtain ⟨v,push,eq⟩ := RustM2.push u 1#usize (by omega)
      have vlen : v.val.length = u.val.length + 1 := by simp [eq]
      obtain ⟨z,put,eq'⟩ := RustM2.push v p (by omega)
      have zlen : z.val.length = v.val.length + 1 := by simp [eq']
      have rest : ∀ q, a.parent = some q →
          preflight.Part.Level q ∈ d.nodes ∧ Below d (.Level q) (m-1) := by
        intro q up
        have edge := more q up
        refine ⟨layout.closed _ here _ edge, (below.drop edge).2.raise ?_⟩
        omega
      obtain ⟨w,run⟩ := ih (m-1) (by omega) rest (u := z) (by omega)
      exact ⟨w,by rw [description_loop3]; simp [read,token,push,put,body,run]⟩

end RustM4.Host
