import Proofs.M4.SourceFrontierScope

/-! Publishing a declaration adds its body requests to the enclosing
scope. No other expression or body changes. A new group with no
clauses contributes no requests until a branch is appended. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery RustM3

variable {a t : raw.Tree} {xs : List Job} {i : raw.Body} {d : raw.Declaration}

theorem Frontier.declare (prior : Frontier a (.body i :: (declared a [d] ++ xs)))
    (call : raw.Tree.declare a i d = .ok t) : Frontier t (.body i :: xs) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some s =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    let h := {a with bodies := write a.bodies i {s with declarations := v}}
    have get : h.bodies.val[i.val]? = some {s with declarations := v} := by
      change (write a.bodies i {s with declarations := v}).val[i.val]? = _
      rw [write_val,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    change Frontier h (.body i :: xs)
    refine prior.adopt (.scope hit) (.scope get) rfl ?_ ?_
    · change ((source_rows a s ++ declared a s.declarations.val) ++ declared a [d]).Perm
        (source_rows a s ++ declared a v.val)
      rw [Host.pushedAny push,List.append_assoc,declared,declared,declared,
        List.flatMap_append,List.map_append]
    intro p old different
    cases old with
    | row read => exact .row read
    | @scope j x read =>
      have ne : i.val ≠ j.val := by
        intro same
        cases UScalar.eq_of_val_eq same
        exact different rfl
      have atBody : h.bodies.val[j.val]? = some x := by
        change (write a.bodies i {s with declarations := v}).val[j.val]? = _
        rwa [write_val,List.getElem?_set_ne ne]
      exact .scope atBody

end RustM4.SourceAdmission.SourceBranches.Expansion
