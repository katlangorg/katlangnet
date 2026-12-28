import Proofs.M4.MemberCount
import Proofs.M4.Document

/-! Address bounds for returned documents. The slot pass goes through
every parsed scope once. The declaration pass can attach extra bodies
but cannot shorten the list, even on a recovered document. -/

namespace RustM4.Lowering.SlotCount

open Aeneas.Std katlang_kernel RustM2

variable {g u : graph.Graph} {r : lower.Region} {xs : List raw.Scope}

private theorem slots {it : Iter raw.Scope} (tail : Rest it xs)
    (run : bodiesAt r it g = .ok u) :
    u.bodies.val.length = g.bodies.val.length + xs.length := by
  induction xs generalizing it g with
  | nil =>
    rw [bodiesAt,lower.append_loop4,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons s xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [bodiesAt,lower.append_loop4,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,added,run⟩ := returned run
    obtain ⟨⟨_,_⟩,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    rw [ih rest run,update_count put,(SlotCount.slot added).2,List.length_cons]
    omega

private theorem owners {it : Cursor raw.Scope} {t tree} (tail : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (run : declareAt r t tree it g = .ok u) :
    g.bodies.val.length ≤ u.bodies.val.length := by
  induction xs generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last tail,bind_ok] at run
    cases Result.ok_injective run
    exact Nat.le_refl _
  | cons s xs ih =>
    obtain ⟨j,get,rest,step⟩ := RustM4.advance (it := it) tail bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,registered,run⟩ := returned run
    rw [List.length_cons] at bound
    exact (members registered).trans (ih (it := j) rest (by omega) run)

theorem appended {d : raw.Document} {unitId t}
    (call : lower.append unitId t d g = .ok (r,u)) :
    r = baseOf unitId g ∧ d.tree.bodies.val.length ≤ u.bodies.val.length := by
  unfold lower.append at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨a,_,call⟩ := returned call
  obtain ⟨cursor,begun,call⟩ := returned call
  have entered : cursor = ⟨alloc.vec.Vec.deref d.tree.bodies,0⟩ :=
    (Result.ok_injective (show Result.ok ⟨alloc.vec.Vec.deref d.tree.bodies,0⟩ = Result.ok cursor from begun)).symm
  subst cursor
  obtain ⟨b,put,call⟩ := returned call
  obtain ⟨it,start,call⟩ := returned call
  obtain ⟨j,enum,call⟩ := returned call
  obtain ⟨v,fields,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have size := slots (r := baseOf unitId g) (g := a) (u := b) (iterates d.tree.bodies) put
  have iter : it = ⟨alloc.vec.Vec.deref d.tree.bodies,0⟩ := (Result.ok_injective (show Result.ok ⟨alloc.vec.Vec.deref d.tree.bodies,0⟩ = Result.ok it from start)).symm
  subst it
  have step : j = enumerated d.tree.bodies := (Result.ok_injective (show Result.ok (enumerated d.tree.bodies) = Result.ok j from enum)).symm
  subst j
  have after := owners (r := baseOf unitId g) (t := t) (tree := d.tree)
    (g := b) (u := v) (it := enumerated d.tree.bodies) (iterates d.tree.bodies)
    (by simp [enumerated]) fields
  exact ⟨rfl,by omega⟩

end RustM4.Lowering.SlotCount
