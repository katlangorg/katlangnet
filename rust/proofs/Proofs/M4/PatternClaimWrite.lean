import Proofs.M4.PatternClaimFrame
import Proofs.M4.PatternSlotCells

/-! A new slot pays for the pending closer or header created with
it. A binder repair can discard a child but cannot duplicate one.
Appending a pattern charges exactly its own nested list. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel RustM3 parser RustM2
open Ownership (total change_total)

variable {a b : raw.Tree} {s u : Stack} {i j : Usize}

theorem fresh (call : raw.Tree.parameters a = .ok (i,b)) (k : Nat) :
    spent b k + slots a k + fee k (some i) = spent a k + slots b k := by
  rw [raw.Tree.parameters] at call
  obtain ⟨v,add,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  simp only [spent,slots,fee,Host.pushedAny add,total,List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton,List.length_append,List.length_singleton]
  have zero : nested k (alloc.vec.Vec.new raw.Pattern) = 0 := by
    simp [nested,total]
  rw [zero]
  have size : (alloc.vec.Vec.len a.patterns).val = a.patterns.val.length := by simp
  rw [size]
  split_ifs <;> omega

theorem parameters (call : raw.Tree.parameters a = .ok (i,b)) : Quiet a b := by
  constructor
  intro k
  have := fresh call k
  simp only [fee]
  omega

theorem enter (call : raw.Tree.parameters a = .ok (i,b))
    (next : Move b s b u (some i)) : Paid a s b u := by
  constructor
  intro xs prior
  obtain ⟨ys,final,charge⟩ := next.stack xs prior
  refine ⟨ys,final,?_⟩
  intro k
  have old := fresh call k
  have new := charge k
  simp only [fee]
  omega

private theorem update {u v : Vec raw.Pattern} {key : Key}
    (hit : a.patterns.val[i.val]? = some u)
    (bound : ∀ k, nested k v ≤ nested k u + fee k key) :
    Free a {a with patterns := write a.patterns i v} key := by
  constructor
  intro k
  have change := change_total (nested k) hit v
  have := bound k
  simp only [spent,slots,write_val,List.length_set]
  omega

private theorem access_cell {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

theorem rebind {x} (call : raw.Tree.rebind a i j x = .ok b) : Quiet a b := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    simp only [hit] at call
    cases found : u.val[j.val]? with
    | none => simp [found] at call
    | some old =>
      rw [found] at call
      cases Result.ok_injective call
      apply update (i := i) (v := write u j (.Bind x)) hit
      intro k
      have delta := change_total (fun p => fee k (inner p)) found (.Bind x)
      simp only [nested,write_val,inner,fee] at delta ⊢
      omega

theorem append {x} (call : raw.Tree.push_pattern a i x = .ok b) :
    Free a b (inner x) := by
  simp only [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    rw [hit] at call
    obtain ⟨v,put,call⟩ := returned call
    cases Result.ok_injective call
    apply update (i := i) (v := v) hit
    intro k
    simp [nested,total,Host.pushedAny put]

theorem Stage.allocate {i} (call : raw.Tree.parameters a = .ok (i,b))
    (next : Stage b s b u (some i)) : Funded a s b u :=
  ⟨((PatternSlots.parameters call).1.flow s).trans next.toFlow,enter call next.payment⟩

theorem allocated {i} (call : raw.Tree.parameters a = .ok (i,b)) : Fixed a b :=
  ⟨(PatternSlots.parameters call).1,parameters call⟩

theorem rebound {i j x} (call : raw.Tree.rebind a i j x = .ok b) : Fixed a b :=
  ⟨PatternSlots.rebind call,rebind call⟩

theorem inserted {i x} (call : raw.Tree.push_pattern a i x = .ok b)
    (ok : Nested a.patterns.val.length x) : Update a b (inner x) :=
  ⟨PatternSlots.append call ok,append call⟩

end RustM4.ParserRoom.PatternSlots.Claims
