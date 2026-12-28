import Proofs.M4.Downward

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w t : Walk} {path : Trail} {xs : Jobs}
variable {f : Frame} {prior : Nat} {e : Arc} {extra : Usize}

theorem advance_edge (state : Inspecting c w path xs f prior)
    (edge : (c.parts.edges f.part)[f.next.val]? = some e) :
    (moved f).next.val = f.next.val + 1 ∧ f.next.val < (c.parts.edges f.part).length := by
  obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp edge
  have cap := c.valid.bounded _ state.atNode
  refine ⟨?_,len⟩
  simp [moved,saturated]
  omega

theorem upward (state : Inspecting c w path xs f prior)
    (edge : (c.parts.edges f.part)[f.next.val]? = some e)
    (fee : extra.val = c.parts.extra f.part e.part)
    (stack : Stack t.work (.Return (moved f) extra :: xs))
    (ok : Valid c t (f.part::path)) (kept : Extends w t)
    (exactH : ExactHeight c.parts e.part t.height.val)
    (paid : (down c.profile f extra e).prior.val + t.height.val ≤ c.limit.val) :
    ∃ u, run t c.graph = run u c.graph ∧ Extends t u ∧ reached u = reached t ∧
      Inspecting c u path xs (combine (moved f) t.height extra) prior := by
  have width := state.width.trans_le kept.length
  have bound := limit_space (c := c) ok.memo
  obtain ⟨work,more,cont⟩ := return_edge stack c.graph (by omega)
  have pay := can_return (c := c) (t := t) paid
  have sum := combined (w := t) (extra := extra) (moved f) (by have := c.bound;omega)
  change _ = max f.longest.val (t.height.val + extra.val) at sum
  refine ⟨{t with work},cont,⟨Nat.le_refl _,fun _ _ h => h⟩,rfl,
    ⟨ok.memo.work work,ok.mode,ok.cap,ok.clean⟩,state.atNode,state.below,state.fresh,
    kept.slots _ _ state.slot,more,width,state.weight,state.total,?_,?_,?_⟩
  · rw [sum]
    change f.path.prior.val + _ ≤ _
    have := state.paid
    omega
  · intro h fits
    rw [sum,fee]
    change f.weight.val + _ ≤ _
    change Below c.parts f.part h at fits
    have priorBound := state.least _ fits
    obtain ⟨room,child⟩ := fits.drop (List.mem_of_getElem? edge)
    have tight := exactH.least _ child
    have := state.weight
    omega
  · change ∀ a ∈ (c.parts.edges f.part).take (moved f).next.val,
      c.parts.extra f.part a.part ≤ _ ∧ Below c.parts a.part (_ - c.parts.extra f.part a.part)
    rw [(advance_edge state edge).1,List.take_add_one,edge]
    intro a whereAt
    rw [sum,fee]
    rcases List.mem_append.mp whereAt with mem|last
    · obtain ⟨room,tree⟩ := state.checked a mem
      exact ⟨by omega,tree.raise (by omega)⟩
    · have eq : a = e := List.mem_singleton.mp last
      subst a
      exact ⟨by omega,exactH.fits.raise (by omega)⟩

end RustM4.Structural
