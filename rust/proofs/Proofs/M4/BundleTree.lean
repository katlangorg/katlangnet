import Proofs.M4.BundleBudget
import Proofs.M4.BlockAddition
import Proofs.M4.BlockFresh

/-! The new bundle slot pays either for a continuation or for
immediate publication in a scope record. Updating a declaration
vector in place leaves both row addresses unchanged. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {s u : Stack} {k out : raw.Bundle}

theorem bundle (call : raw.Tree.bundle a = .ok (k,b)) :
    ∀ i, balance b i = balance a i + ticket i (some k) := by
  obtain ⟨_,pos,len,_⟩ := Blocks.bundle call
  have slots : b.bodies = a.bodies := by
    rw [raw.Tree.bundle] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  intro i
  simp only [ticket,balance,len,owned,slots,pos,Option.toList_some,List.map_singleton]
  by_cases eq : i = a.bundles.val.length
  · subst i; simp; omega
  simp [Ne.symm eq]
  split_ifs <;> omega

theorem allocate (call : raw.Tree.bundle a = .ok (k,b)) (use : Step b s c u (some k)) :
    Step a s c u none := by
  intro xs prior
  obtain ⟨ys,last,rest⟩ := use xs prior
  refine ⟨ys,last,?_⟩
  intro i
  specialize rest i
  rw [bundle call] at rest
  rw [ticket_none]
  omega

theorem body {block id} (call : raw.Tree.body a out block = .ok (id,b)) :
    Write a b (some out) := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨opens,t⟩,create,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro i
  have eq := bundle create i
  simp only [balance,owned,ticket,Host.pushedAny push,List.flatMap_append,List.flatMap_singleton,
    List.count_append,Option.toList_some,List.map_singleton] at eq ⊢
  simp only [pair,List.count_cons,List.count_nil] at eq ⊢
  omega

theorem declare {j d} (call : raw.Tree.declare a j d = .ok b) : Write a b none := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice j = .ok (a.bodies.val[j.val]?,a.bodies.slice.set_opt j) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[j.val]? with
  | none => simp [hit] at call
  | some scope =>
    rw [hit] at call
    obtain ⟨v,_,call⟩ := returned call
    cases Result.ok_injective call
    have same := Blocks.replace (w := {scope with declarations := v}) (f := pair)
      (additions := []) hit (List.append_nil _).symm
    rw [List.nil_append] at same
    change Write a {a with bodies := write a.bodies j {scope with declarations := v}} none
    intro i
    simp only [balance,owned,ticket_none,write_val,same.count_eq i,add_zero,le_refl]

end RustM4.ParserRoom.Bundles
