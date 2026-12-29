import Proofs.M4.ShellWrites

/-! The address of a copied block must already be an ordinary body.
When parentheses create a block, it uses the saved scope address. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

open Access.Root RustM2

variable {a b : raw.Tree}

theorem bundle {i} (call : raw.Tree.bundle a = .ok (i,b)) : Advance a b := by
  rw [raw.Tree.bundle] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Advance.same rfl rfl rfl

theorem put {i n} (call : raw.Tree.put a i n = .ok b) : Advance a b := by
  rw [raw.Tree.put] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Advance.same rfl rfl rfl

theorem chain {i} (call : raw.Tree.chain a = .ok (i,b)) : Advance a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Advance.same rfl rfl rfl

theorem link {i op n} (call : raw.Tree.link a i op n = .ok b) : Advance a b := by
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Advance.same rfl rfl rfl

theorem read_form {n e} (get : raw.Tree.expr a n = .ok e) (h : Ready a) : Form a e.form := by
  simp only [raw.Tree.expr,fetch,deref_val,bind_ok] at get
  cases hit : a.nodes.val[n.val]? with
  | none => simp [hit] at get
  | some value =>
    rw [hit] at get
    cases Result.ok_injective get
    exact h.1.blocks _ (List.mem_of_getElem? hit)

theorem push_expr {x i} (call : raw.Tree.push_expr a x = .ok (i,b))
    (valid : Ready a → Form a x.form) : Advance a b := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨?_,fun _ h => h⟩
  intro prior
  have ok := prior.1
  refine ⟨⟨ok.unique,ok.inside,ok.empty,ok.props,?_,ok.arms⟩,prior.2⟩
  intro y m
  change y ∈ v.val at m
  rw [Host.pushedAny push] at m
  rcases List.mem_append.mp m with old | last
  · exact ok.blocks _ old
  cases List.mem_singleton.mp last
  exact valid prior

theorem emit {f pos n i} (call : raw.Tree.emit a f pos n = .ok (i,b))
    (valid : Ready a → Form a f) : Advance a b := by
  rw [raw.Tree.emit] at call
  exact push_expr call valid

private theorem extended (dst src n) :
    ∀ a i, Returns (Advance a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Advance a) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Advance.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _
    | some => exact put step
  cases Result.ok_injective run
  exact .refl _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Advance a b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

theorem group {id span n} (call : raw.Tree.group a id span = .ok (n,b))
    (saved : Free a id.val) : Advance a b := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call fun _ _ h => by cases h;exact saved
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call fun _ _ h => nomatch h
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emit call fun _ _ h => nomatch h
  obtain ⟨e,get,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    have copied := read_form get
    exact push_expr call copied
  exact emit call fun _ _ h => nomatch h

end RustM4.ParserRoom.Shells
