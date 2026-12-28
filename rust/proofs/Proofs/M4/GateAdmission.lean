import Proofs.M4.Iteration
import Proofs.M4.Builder
import Proofs.M4.RootReturns

/-! The published graph contains an extra wrapper node. Admission may
also identify host parent levels. Neither edit changes a row match or
the pattern list consulted if the match is absent. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Root

private theorem parent_levels :
    ∀ it (g : graph.Graph), Returns (fun h : graph.Graph => h = {g with levels := h.levels})
      (admission.provenance.identify_loop it g) := by
  apply admission.provenance.identify_loop.fixpoint_induct
    (motive := fun loop => ∀ it (g : graph.Graph),
      Returns (fun h : graph.Graph => h = {g with levels := h.levels}) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some p =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
      cases slot <;> (have same := ih _ _ _ run; exact same)

private theorem checked_levels {g h : graph.Graph} {acc e v}
    (run : admission.check_program g acc e = .ok (v,h)) :
    h = {g with levels := h.levels} := by
  unfold admission.check_program at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  cases r with
  | Err => cases Result.ok_injective run; rfl
  | Ok =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨b,_,run⟩ := returned run
    cases b with
    | true => cases Result.ok_injective run; rfl
    | false =>
      obtain ⟨_,identified,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold admission.provenance.identify at identified
      obtain ⟨_,_,identified⟩ := returned identified
      exact parent_levels _ _ _ identified

theorem admission_gate {g h : graph.Graph} {root v}
    (run : admission.check_root g root = .ok (v,h)) :
    h.nodes.val = g.nodes.val ++ [⟨.Block root,none,none⟩] ∧
    h = {g with nodes := h.nodes,levels := h.levels} ∧
    ∀ (e : exposure.Exposure) id, exposure.rows.Exposure.gate e h id =
      exposure.rows.Exposure.gate e g id := by
  unfold admission.check_root at run
  obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have same := checked_levels run
  unfold graph.Graph.expression at wrap
  obtain ⟨ns,push,wrap⟩ := returned wrap
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective wrap)
  rw [same]
  refine ⟨Host.pushedAny push,rfl,?_⟩
  intro e id
  rfl'

end RustM4.Access
