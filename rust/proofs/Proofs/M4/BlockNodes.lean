import Proofs.M4.BlockAdopt

/-! Appending a node preserves previous reads. A new spread can
retain the old register, including all its nested operands. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

def Value (a : raw.Tree) (xs : List Action) (n : raw.Node) := Sound a xs ∧ Available a xs n

theorem Available.register (val : Available a xs n) : Register a xs (some n) := by
  intro _ e
  cases Option.some.inj e
  exact val

theorem push {e} (call : raw.Tree.push_expr a e = .ok (n,b)) :
    Extension a b ∧ b.nodes.val[n.val]? = some e := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,add,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨Extension.fixed_tables rfl rfl rfl ?_,?_⟩
  · intro j f h
    have low := (List.getElem?_eq_some_iff.mp h).choose
    simp [Host.pushedAny add,List.getElem?_append_left low,h]
  change v.val[a.nodes.val.length]? = _
  simp [Host.pushedAny add]

theorem pushed {e} (ok : Sound a xs) (call : raw.Tree.push_expr a e = .ok (n,b))
    (bare : ∀ i, e.form = .Block i → Free a xs i.val)
    (nested : ∀ i p, e.form = .Spread i p → Available a xs i) :
    Value b xs n := by
  obtain ⟨ext,hit⟩ := push call
  have step := ext.stable xs
  exact ⟨step.sound ok,.node hit (fun i eq => step.free ok _ (bare i eq))
    (fun i p eq => (nested i p eq).move step.nodes (step.free ok))⟩

theorem emit {f pos k} (call : raw.Tree.emit a f pos k = .ok (n,b)) :
    Stable a b := by
  rw [raw.Tree.emit] at call
  exact (push call).1.stable

theorem created {f pos k} (ok : Sound a xs) (call : raw.Tree.emit a f pos k = .ok (n,b))
    (bare : ∀ i, f = .Block i → Free a xs i.val)
    (nested : ∀ i p, f = .Spread i p → Available a xs i) :
    Value b xs n := by
  rw [raw.Tree.emit] at call
  exact pushed ok call bare nested

theorem Available.inner {e child pos} (use : Available a xs n)
    (get : raw.Tree.expr a n = .ok e) (form : e.form = .Spread child pos) :
    Available a xs child := by
  cases use with
  | node hit _ inside =>
    cases Option.some.inj (hit.symm.trans (read_node get))
    exact inside _ _ form

open Access.Root

theorem stripped (p : Parser) : ∀ start, Access.Root.Returns
    (fun z => Available p.tree xs start → Available p.tree xs z)
    (expression.Parser.strip_spreads p start) := by
  unfold expression.Parser.strip_spreads
  apply expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ start, Access.Root.Returns
      (fun z => Available p.tree xs start → Available p.tree xs z) (loop start))
  · frame_admissible
  intro loop ih start z run prior
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Spread => exact ih _ _ run (prior.inner get h)
  all_goals cases Result.ok_injective run;exact prior

end RustM4.ParserRoom.Blocks
