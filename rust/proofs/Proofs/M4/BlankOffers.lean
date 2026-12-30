import Proofs.M4.BlankCensus
import Proofs.M4.PublishKeys
import Proofs.M4.PostedFrame

/-! The declaration vectors are already in use before the first
provider is visited. Both prelude publications and the per-scope
census preserve the initially empty provider and answer tables. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

private theorem publication (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Blank x → Returns Blank (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨answer,_,run⟩ := returned run
      cases answer with
      | none => exact ih j x h _ run
      | some first =>
        dsimp only at run
        split at run
        · obtain ⟨v,put,run⟩ := returned run
          obtain ⟨registered,recorded⟩ := declared_offers put
          refine ih j {x with offers := v} ?_ _ run
          refine ⟨h.1,?_,?_⟩
          · change v.provided.entries.val = []
            rw [registered,h.2.1]
          change v.answers.entries.val = []
          rw [recorded,h.2.2]
        exact ih j x h _ run

theorem Blank.publish {g s} (h : Blank f) (run : Facts.publish f g s id = .ok t) : Blank t := by
  rw [Facts.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact publication g s id _ _ h _ run

private theorem first {p} (run : Facts.empty p = .ok f) : Blank f := by
  obtain ⟨_,u,_,unit,_⟩ := Ownership.empty Unit
  obtain ⟨_,m,_⟩ := Ownership.empty graph.Member
  obtain ⟨_,r,_,res,_⟩ := Ownership.empty Resolution
  simp only [Facts.empty,opens.Offers.new,u,m,r,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨by simp [Unopened],unit,res⟩

private theorem initial_scopes
    (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Blank x → Returns Blank
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13 0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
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

theorem initial_offers {g s p} (start : Facts.empty p = .ok f)
    (call : Facts.extend f g s = .ok t) : Blank t := by
  have h := Keys.fresh start
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [h.size])
  rw [Facts.extend] at call
  obtain ⟨⟨v,a,b,c,d,e,k,i,j,m⟩,place,call⟩ := returned call
  have initial := first start
  have none : Unopened v := unopened g s _ initial.1 _ place
  obtain ⟨refs,_,call⟩ := returned call
  obtain ⟨offers,grow,call⟩ := returned call
  obtain ⟨providers,answers⟩ := extended_offers grow
  let before := {f with summaries := v, references := refs, settled := false, offers := offers}
  have table : Blank before := by
    refine ⟨none,?_,?_⟩
    · change offers.provided.entries.val = []
      rw [providers,initial.2.1]
    change offers.answers.entries.val = []
    rw [answers,initial.2.2]
  simp only [zero,ite_true] at call
  obtain ⟨x,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  have seen : Blank x := (table.publish top).publish math
  obtain ⟨_,_,call⟩ := returned call
  exact initial_scopes a b c d e k i j m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ seen _ call

end RustM4.Lookup.Census
