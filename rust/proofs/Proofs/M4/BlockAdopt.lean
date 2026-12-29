import Proofs.M4.BlockScope

/-! A reused sole block is debited from the output rows, so the
same block cannot later be adopted by a different member. The other
route allocates a fresh body. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open RustM2

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

theorem read_node {e} (get : raw.Tree.expr a n = .ok e) :
    a.nodes.val[n.val]? = some e := by
  simp only [raw.Tree.expr,fetch,deref_val,bind_ok] at get
  cases hit : a.nodes.val[n.val]? with
  | none => simp [hit] at get
  | some value =>
    rw [hit] at get
    cases Result.ok_injective get
    rfl

theorem read_body {id s} (get : raw.Tree.scope a id = .ok s) :
    a.bodies.val[id.val]? = some s := by
  simp only [raw.Tree.scope,fetch,deref_val,bind_ok] at get
  cases hit : a.bodies.val[id.val]? with
  | none => simp [hit] at get
  | some scope =>
    rw [hit] at get
    cases Result.ok_injective get
    rfl

theorem sole (get : raw.Tree.only a out = .ok (some n)) :
    ∃ v, a.bundles.val[out.val]? = some v ∧ n ∈ v.val := by
  rw [raw.Tree.only] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  case isFalse => cases Result.ok_injective get
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at get
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at get
  | some v =>
    rw [hit] at get
    refine ⟨v,rfl,?_⟩
    dsimp only at get
    cases mem : v.val[(0#usize).val]? with
    | none => rw [mem] at get; cases Result.ok_injective get
    | some m =>
      rw [mem] at get
      cases Result.ok_injective get
      exact List.mem_of_getElem? mem

theorem Sound.adopt {e id} (ok : Sound a (x :: xs)) (dest : out.val ∈ reserved a x)
    (get : raw.Tree.only a out = .ok (some n)) (read : raw.Tree.expr a n = .ok e)
    (form : e.form = .Block id) : Free a xs id.val := by
  obtain ⟨v,hit,mem⟩ := sole get
  apply ok.release
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_,dest,?_⟩
  refine List.mem_flatMap.mpr ⟨v,by simp [hit],?_⟩
  refine List.mem_flatMap.mpr ⟨n,mem,?_⟩
  simp [direct,read_node read,form,block]

theorem output_body {p q : Parser} {id} (ok : Sound p.tree (x :: xs))
    (dest : out.val ∈ reserved p.tree x)
    (call : declarations.Parser.output_body p out = .ok (id,q)) :
    Sound q.tree xs ∧ Free q.tree xs id.val ∧ q.stack = p.stack := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨single,onlyRow,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,get,call⟩ := returned call
    cases form : e.form <;> rw [form] at call
    case Block =>
      cases Result.ok_injective call
      exact ⟨ok.tail,ok.adopt dest onlyRow get form,rfl⟩
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨(fresh ok.tail make).1,(fresh ok.tail make).2,rfl⟩

end RustM4.ParserRoom.Blocks
