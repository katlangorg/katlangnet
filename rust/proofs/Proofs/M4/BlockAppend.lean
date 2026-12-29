import Proofs.M4.BlockStable

/-! An expression is appended to one row bundle. If that bundle
belongs to a suspended callback, the callback acquires at most one
block address, exactly the one carried by the result. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

structure Put (a b : raw.Tree) (k : Nat) (n : raw.Node) : Prop extends Growth a b where
  unaltered : b.bodies = a.bodies
  nodes_eq : b.nodes = a.nodes
  claims : claimed b = claimed a
  position : ∃ v u, a.bundles.val[k]? = some v ∧ b.bundles.val[k]? = some u ∧
    u.val = v.val ++ [n]
  other : ∀ i, k ≠ i → b.bundles.val[i]? = a.bundles.val[i]?

theorem put (call : raw.Tree.put a out n = .ok b) : Put a b out.val n := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,push,call⟩ := returned call
    cases Result.ok_injective call
    change Put a {a with bundles := write a.bundles out u} out.val n
    refine ⟨?_,rfl,rfl,rfl,⟨v,u,hit,?_,Host.pushedAny push⟩,?_⟩
    · apply Growth.same
      · rfl
      · simp [write_val]
      exact fun _ _ h => h
    · simp [write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    intro k ne
    simp [write_val,List.getElem?_set_ne ne]

theorem Put.quiet (push : Put a b i n) (idle : i ∉ slots a xs) : Preserves a b xs := by
  apply push.toGrowth.preserved (by rw [push.claims])
  exact fun _ k m => push.other k (fun e => idle (e.symm ▸ m))

theorem Put.saved (push : Put a b i n) (ok : Sound a xs) (low : n.val < a.nodes.val.length) :
    ∀ k ∈ slots a xs, Bound b k := by
  intro k mem
  by_cases eq : i = k
  · subst k
    obtain ⟨v,u,old,hit,added⟩ := push.position
    obtain ⟨_,read,nodes⟩ := ok.stored _ mem
    cases Option.some.inj (old.symm.trans read)
    refine ⟨_,hit,?_⟩
    rw [added]
    intro m h
    have front : m.val < a.nodes.val.length := by
      rcases List.mem_append.mp h with before | last
      · exact nodes m before
      cases List.mem_singleton.mp last;exact low
    exact (List.getElem?_eq_some_iff.mp
      (push.nodes _ _ (List.getElem?_eq_getElem front))).choose
  exact (push.toGrowth.frozen (ok.stored _ mem) (push.other _ eq)).1

theorem Put.addresses (push : Put a b i n) :
    rows b i = rows a i ++ direct a n ∧ ∀ k, i ≠ k → rows b k = rows a k := by
  have unchanged : direct b = direct a := by funext x;rw [direct,direct,push.nodes_eq]
  obtain ⟨v,u,old,hit,added⟩ := push.position
  constructor
  · simp [rows,hit,old,added,unchanged]
  intro k ne
  simp only [rows,push.other k ne,unchanged]

end RustM4.ParserRoom.Blocks
