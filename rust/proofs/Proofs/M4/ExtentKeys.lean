import Proofs.M4.CensusKeys
import Proofs.M4.PublishKeys

/-! Enter the real extension from the empty facts table. The first
loop grows by one summary per body. The last loop visits only the
listed scopes, with no old summary to refresh on a first extension. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

private theorem slots (g : graph.Graph) (s : scope.Scopes) :
    ∀ v : alloc.vec.Vec Summary, v.val.length ≤ g.bodies.val.length →
      Returns (fun p => p.1.val.length = g.bodies.val.length) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v : alloc.vec.Vec Summary, v.val.length ≤ g.bodies.val.length →
      Returns (fun p => p.1.val.length = g.bodies.val.length) (loop v))
  · frame_admissible
  · intro loop ih v low p step
    dsimp only at step
    split at step
    · rename_i smaller
      have inside : v.val.length < g.bodies.val.length := by simpa using smaller
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨w,add,step⟩ := returned step
      exact ih w (by rw [appended add,List.length_append]; exact inside) p step
    rename_i full
    cases Result.ok_injective step
    exact Nat.le_antisymm low (by simpa using full)

private theorem census_loop (bound : Nat)
    (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Keys x bound → Returns (fun y => Keys y bound)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13 0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      have first : ¬id < 0#usize := by simp [UScalar.lt_equiv]
      obtain ⟨_,init,run⟩ := returned run
      rw [ite_eq_right first] at init
      cases Result.ok_injective init
      obtain ⟨_,step,run⟩ := returned run
      obtain ⟨_,offers,run⟩ := returned run
      exact ih _ _ ((h.census step).publish offers) _ run

theorem extended {g s f t p} (start : Facts.empty p = .ok f)
    (call : Facts.extend f g s = .ok t) : Keys t g.bodies.val.length := by
  have h := Keys.fresh start
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [h.size])
  rw [Facts.extend] at call
  obtain ⟨⟨v,a,b,c,d,e,k,i,j,m⟩,place,call⟩ := returned call
  have size : v.val.length = g.bodies.val.length :=
    slots g s _ (by rw [h.size]; exact Nat.zero_le _) _ place
  obtain ⟨refs,_,call⟩ := returned call
  obtain ⟨offers,grow,call⟩ := returned call
  obtain ⟨providers,answers⟩ := extended_offers grow
  let before := {f with summaries := v, references := refs, settled := false, offers := offers}
  have table : Keys before g.bodies.val.length :=
    ⟨size,h.candidates,h.absent,h.branches,h.recovered,h.offered,
      providers.symm ▸ h.provided,answers.symm ▸ h.answers⟩
  simp only [zero,ite_true] at call
  obtain ⟨x,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  have seen : Keys x g.bodies.val.length := (table.publish top).publish math
  obtain ⟨_,_,call⟩ := returned call
  exact census_loop _ a b c d e k i j m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen _ call

end RustM4.Lookup.Census
