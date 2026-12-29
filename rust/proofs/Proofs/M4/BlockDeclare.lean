import Proofs.M4.BlockAddition

/-! Adding a declaration preserves both bundle indices at the
written scope. Only a property appends a property address. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

variable {id : raw.Body} {d : raw.Declaration}

private theorem amended {v w : raw.Scope} {l : alloc.vec.Vec raw.Scope}
    (read : a.bodies.val[id.val]? = some v)
    (same : w.opens = v.opens) (outgoing : w.output = v.output)
    (add : w.declarations.val = v.declarations.val ++ [d])
    (update : l = write a.bodies id w) :
    Addition a {a with bodies := l} (prop d) := by
  subst l
  have within := (List.getElem?_eq_some_iff.mp read).choose
  refine ⟨⟨by simp [write_val],le_rfl,fun _ _ h => h,?_,?_⟩,rfl,?_⟩
  · intro j s hit
    by_cases eq : id.val = j
    · subst j
      cases Option.some.inj (read.symm.trans hit)
      exact ⟨w,by simp [write_val,List.getElem?_set_self within],outgoing⟩
    exact ⟨s,by simp [write_val,List.getElem?_set_ne eq,hit],rfl⟩
  · intro s mem
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
    simp only [write_val] at get
    by_cases eq : id.val = k
    · subst k
      rw [List.getElem?_set_self within] at get
      cases Option.some.inj get
      exact .inl ⟨v,List.mem_of_getElem? read,same.symm⟩
    rw [List.getElem?_set_ne eq] at get
    exact .inl ⟨s,List.mem_of_getElem? get,rfl⟩
  have perm := replace (w := w) (f := props) (additions := prop d) read (by simp [props,add])
  change (Registry.allArms a ++ (write a.bodies id w).val.flatMap props).Perm _
  rw [write_val]
  exact (perm.append_left _).trans (swap _ _ _)

theorem declare (call : raw.Tree.declare a id d = .ok b) :
    Addition a b (prop d) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice id = .ok (a.bodies.val[id.val]?,a.bodies.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[id.val]? with
  | none => simp [hit] at call
  | some scope =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    exact amended (w := {scope with declarations := v}) hit rfl rfl (Host.pushedAny push) rfl

theorem plain {id g back} (editAt : declarations.groups.Tree.clauses_mut a id = .ok (g,back)) :
    Stable a (back {g with grouping := .Ordinary}) :=
  (edit (z := {g with grouping := .Ordinary}) (additions := []) editAt (List.append_nil _).symm).stable

end RustM4.ParserRoom.Blocks
