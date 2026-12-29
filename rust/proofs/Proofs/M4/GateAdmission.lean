import Proofs.M4.Iteration
import Proofs.M4.Builder
import Proofs.M4.RootReturns
import Proofs.Frames

/-! The published graph contains an extra wrapper node. Admission may
also identify host parent levels. Neither edit changes a row match or
the pattern list consulted if the match is absent. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Root

private theorem parent_levels :
    ∀ it (g : graph.Graph), Returns (fun h : graph.Graph => h = {g with levels := h.levels} ∧
      h.levels.val.length = g.levels.val.length)
      (admission.provenance.identify_loop it g) := by
  apply admission.provenance.identify_loop.fixpoint_induct
    (motive := fun loop => ∀ it (g : graph.Graph),
      Returns (fun h : graph.Graph => h = {g with levels := h.levels} ∧
      h.levels.val.length = g.levels.val.length) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some p =>
      have edit : core.slice.Slice.get_mut
          (core.slice.index.SliceIndexUsizeSlice graph.HostLevel) g.levels.slice p =
          .ok (g.levels.val[p.val]?,g.levels.slice.set_opt p) := RustM3.update _ _
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit] at run
      cases slot : g.levels.val[p.val]? with
      | none =>
        simp only [slot,RustM3.Slots.untouched] at run
        exact ih _ _ _ run
      | some level =>
        rw [slot] at run
        obtain ⟨same,size⟩ := ih _ _ _ run
        refine ⟨same,size.trans ?_⟩
        change (RustM3.write g.levels p {level with activation := none}).val.length = _
        rw [RustM3.write_val,List.length_set]

private theorem checked_levels {g h : graph.Graph} {acc e v}
    (run : admission.check_program g acc e = .ok (v,h)) :
    h = {g with levels := h.levels} ∧ h.levels.val.length = g.levels.val.length := by
  unfold admission.check_program at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  cases r with
  | Err => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
  | Ok =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨b,_,run⟩ := returned run
    cases b with
    | true => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨_,identified,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold admission.provenance.identify at identified
      obtain ⟨_,_,identified⟩ := returned identified
      exact parent_levels _ _ _ identified

theorem admission_frame {g h : graph.Graph} {root v}
    (run : admission.check_root g root = .ok (v,h)) :
    h.levels.val.length = g.levels.val.length ∧
    h.nodes.val = g.nodes.val ++ [⟨.Block root,none,none⟩] ∧
    h = {g with nodes := h.nodes,levels := h.levels} ∧
    ∀ (e : exposure.Exposure) id, exposure.rows.Exposure.gate e h id =
      exposure.rows.Exposure.gate e g id := by
  unfold admission.check_root at run
  obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨same,size⟩ := checked_levels run
  unfold graph.Graph.expression at wrap
  obtain ⟨ns,push,wrap⟩ := returned wrap
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective wrap)
  refine ⟨size,?_⟩
  rw [same]
  refine ⟨Host.pushedAny push,rfl,?_⟩
  intro e id
  rfl'

theorem admission_gate {g h : graph.Graph} {root v}
    (run : admission.check_root g root = .ok (v,h)) :
    h.nodes.val = g.nodes.val ++ [⟨.Block root,none,none⟩] ∧
    h = {g with nodes := h.nodes,levels := h.levels} ∧
    ∀ (e : exposure.Exposure) id, exposure.rows.Exposure.gate e h id =
      exposure.rows.Exposure.gate e g id := by
  exact (admission_frame run).2

end RustM4.Access
