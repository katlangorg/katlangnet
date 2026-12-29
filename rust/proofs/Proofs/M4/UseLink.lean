import Proofs.M4.UseExtension

/-! A comparison link retains its operand separately from the
leading node. Every subsequent use must keep both ordinary. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

open RustM2

private theorem update_links (ok : Safe ⟨a,xs,u⟩) (l : alloc.vec.Vec (alloc.vec.Vec raw.Link))
    (seen : ∀ v ∈ l.val, ∀ e ∈ v.val,
      (∃ h ∈ a.links.val, e ∈ h.val) ∨ Space.node ⟨a,xs,u⟩ e.operand) :
    Progress ⟨a,xs,u⟩ ⟨{a with links := l},xs,u⟩ := by
  have step : Extension a {a with links := l} :=
    Extension.fixed_tables rfl rfl rfl (fun _ _ h => h)
  have mv := extended (u := u) (v := u) step ok.sound (fun _ m => m)
  apply ok.update mv ((step.stable xs).sound ok.sound) (fun _ m => .inl m) _
    (fun s m => .inl ⟨s,m,rfl⟩) (fun _ m => .inl m) (fun _ m => .inl m)
  intro h mh e me
  exact (seen h mh e me).imp id mv.node

theorem Safe.chain (ok : Safe ⟨a,xs,u⟩) {k} (call : raw.Tree.chain a = .ok (k,b)) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ := by
  rw [raw.Tree.chain] at call
  obtain ⟨l,add,call⟩ := returned call
  cases Result.ok_injective call
  apply update_links ok
  rw [Host.pushedAny add]
  intro v m e mem
  rcases List.mem_append.mp m with old | new
  · exact .inl ⟨_,old,mem⟩
  cases List.mem_singleton.mp new
  simp [alloc.vec.Vec.new] at mem

theorem Safe.link (ok : Safe ⟨a,xs,u⟩) {k op} (call : raw.Tree.link a k op n = .ok b)
    (value : Space.node ⟨a,xs,u⟩ n) : Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Link)) a.links.slice k =
      .ok (a.links.val[k.val]?,a.links.slice.set_opt k) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.links.val[k.val]? with
  | none => simp [hit] at call
  | some l =>
    rw [hit] at call
    obtain ⟨h,add,call⟩ := returned call
    cases Result.ok_injective call
    change Progress ⟨a,xs,u⟩ ⟨{a with links := write a.links k h},xs,u⟩
    apply update_links ok
    rw [write_val]
    intro t mt e me
    obtain ⟨idx,get⟩ := List.mem_iff_getElem?.mp mt
    by_cases same : k.val = idx
    · subst idx
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at get
      cases Option.some.inj get
      rw [Host.pushedAny add] at me
      rcases List.mem_append.mp me with before | last
      · exact .inl ⟨_,List.mem_of_getElem? hit,before⟩
      cases List.mem_singleton.mp last
      exact .inr value
    rw [List.getElem?_set_ne same] at get
    exact .inl ⟨_,List.mem_of_getElem? get,me⟩

end RustM4.ParserRoom.Uses
