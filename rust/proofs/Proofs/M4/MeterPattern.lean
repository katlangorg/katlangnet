import Proofs.M4.MeterGrowth

/-! A pattern append changes the total width once. Rebinding
changes no width, and an empty pattern vector costs one slot. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open RustM2

private theorem update_sum {α : Type} (f : α → Nat) {vs : List α} {x y : α}
    (read : vs[i]? = some x) (next : f y = f x + j) :
    ((vs.set i y).map f).sum = (vs.map f).sum + j := by
  induction vs generalizing i with
  | nil => simp at read
  | cons h t ih =>
    cases i
    · simp at read
      subst h
      simp only [List.set_cons_zero,List.map_cons,List.sum_cons]
      omega
    simp only [List.getElem?_cons_succ] at read
    simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
    rw [ih read,Nat.add_assoc]

private theorem access_cell {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

theorem parameters {id} (call : raw.Tree.parameters a = .ok (id,b)) : Spent a b 2 := by
  rw [raw.Tree.parameters] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine fixed rfl rfl rfl ?_
  simp [footprint,cells,TablesUsed,Host.pushedAny push,alloc.vec.Vec.new]
  omega

private theorem edit {id : Usize} {z z' : Vec raw.Pattern}
    (hit : a.patterns.val[id.val]? = some z) (size : z'.val.length = z.val.length + i) :
    Spent a {a with patterns := write a.patterns id z'} (13*i) := by
  refine fixed rfl rfl rfl ?_
  have count := update_sum (fun v : alloc.vec.Vec raw.Pattern => v.val.length) (y := z') (j := i) hit size
  simp only [footprint,cells,TablesUsed,write_val,List.length_set]
  rw [count,Nat.mul_add]
  exact le_of_eq (by ac_rfl)

theorem pattern {id x} (call : raw.Tree.push_pattern a id x = .ok b) : Spent a b 13 := by
  simp only [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.patterns.val[id.val]? with
  | none => simp [hit] at call
  | some z =>
    rw [hit] at call
    obtain ⟨z',push,call⟩ := returned call
    cases Result.ok_injective call
    exact edit (z' := z') (i := 1) hit (by simp [Host.pushedAny push])

theorem rebind {id idx x} (call : raw.Tree.rebind a id idx x = .ok b) : Spent a b 0 := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.patterns.val[id.val]? with
  | none => simp [hit] at call
  | some z =>
    simp only [hit] at call
    cases old : z.val[idx.val]? with
    | none => simp [old] at call
    | some prev =>
      rw [old] at call
      cases Result.ok_injective call
      exact edit (z' := write z idx (.Bind x)) (i := 0) hit (by simp [write_val])

end RustM4.ParserRoom.Meter
