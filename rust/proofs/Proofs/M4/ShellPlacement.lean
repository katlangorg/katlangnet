import Proofs.M4.ShellAddresses

/-! The declaration write changes just one body's list. Keep the
precise destination and account for the added holder address, if any,
without imposing a declaration order on unrelated bodies. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b : raw.Tree} {i : raw.Body} {x : raw.Declaration}

structure Placed (a b : raw.Tree) (i : raw.Body) (x : raw.Declaration) : Prop where
  size : b.bodies.val.length = a.bodies.val.length
  nodes : b.nodes = a.nodes
  groups : b.groups = a.groups
  order : (cells b).Perm (cell x ++ cells a)
  atIndex : ∀ k t, b.bodies.val[k]? = some t → ∃ s, a.bodies.val[k]? = some s ∧
    t.declarations.val = s.declarations.val ++ (if k = i.val then [x] else [])

private theorem shifted (l r : List Nat) (x) :
    (l ++ x :: r).Perm (x :: (l ++ r)) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (ih.cons y).trans (.swap _ _ _)

private theorem arranged {ss : List raw.Scope} {n : Nat} {s u : raw.Scope}
    (hit : ss[n]? = some s) (add : u.declarations.val = s.declarations.val ++ [x]) :
    ((ss.set n u).flatMap held).Perm (cell x ++ ss.flatMap held) := by
  have next : held u = held s ++ cell x := by simp [held,add]
  induction ss generalizing n with
  | nil => simp at hit
  | cons h t ih =>
    cases n with
    | zero =>
      have eq : h = s := by simpa using hit
      subst h
      rw [List.set_cons_zero,List.flatMap_cons,next,List.flatMap_cons,List.append_assoc]
      cases x
      · exact .refl _
      · exact shifted _ _ _
      · exact .refl _
    | succ n =>
      have prev := (ih (n := n) hit).append_left (held h)
      rw [List.set_cons_succ,List.flatMap_cons,List.flatMap_cons]
      refine prev.trans ?_
      cases x
      · exact .refl _
      · exact shifted _ _ _
      · exact .refl _

theorem placed (call : raw.Tree.declare a i x = .ok b) : Placed a b i x := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some s =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    let u := {s with declarations := v}
    change Placed a {a with bodies := write a.bodies i u} i x
    refine ⟨by simp [write_val],rfl,rfl,?_,?_⟩
    · change ((write a.bodies i u).val.flatMap held).Perm _
      rw [write_val]
      exact arranged hit (Host.pushedAny push)
    intro k t get
    change (write a.bodies i u).val[k]? = _ at get
    rw [write_val] at get
    by_cases same : i.val = k
    · subst k
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at get
      cases Option.some.inj get
      exact ⟨s,hit,by rw [ite_eq_left rfl];exact Host.pushedAny push⟩
    rw [List.getElem?_set_ne same] at get
    exact ⟨t,get,by rw [ite_eq_right (Ne.symm same),List.append_nil]⟩

theorem Placed.prior (p : Placed a b i x) {s} (mem : s ∈ b.bodies.val)
    {d} (item : d ∈ s.declarations.val) :
    d = x ∨ ∃ u ∈ a.bodies.val, d ∈ u.declarations.val := by
  obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,old,add⟩ := p.atIndex _ _ get
  rw [add] at item
  rcases List.mem_append.mp item with before | last
  · exact .inr ⟨u,List.mem_of_getElem? old,before⟩
  split at last
  · exact .inl (List.mem_singleton.mp last)
  cases last

end RustM4.ParserRoom.Shells
