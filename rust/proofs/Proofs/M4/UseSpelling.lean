import Proofs.M4.UseTerms

/-! Grace markers leave a prior receiver intact. A spelling introduces
an ordinary reference and may wrap it in a second ordinary node. -/

namespace RustM4.ParserRoom.Uses.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (Clean stamp)
open Blocks (consumes produces future reserved block direct Typed Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

structure Retains (p q : Parser) : Prop where
  tree : q.tree = p.tree
  stack : q.stack = p.stack
  register : q.result = p.result

theorem Retains.carry (h : Retains p q) (val : Carry p.tree p.stack p.result) :
    Carry q.tree q.stack q.result := by
  rw [h.stack,h.register,h.tree]
  exact val

theorem Retains.wait (h : Retains p q) (prior : Tail p.tree p.stack true) :
    Tail q.tree q.stack true := by
  rw [h.stack,h.tree]
  exact prior

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × parser.Stack × Option raw.Node × grammar.Run) =>
    out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack ∧ out.2.2.2.2.2.1 = p.result)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

theorem tildes {first x} (run : grammar.Parser.tildes p first = .ok (x,q)) :
    Retains p q := by
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨step,stack,reg⟩ := tildes_loop _ _ _ loop
  exact ⟨step,stack,reg⟩

theorem reject_grace (get : grammar.Parser.reject_grace p = .ok q)
    (val : Carry p.tree p.stack p.result) : Active q := by
  rw [grammar.Parser.reject_grace] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,run,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact Carry.active ((tildes run).carry val)

theorem Retains.term (h : Retains p q) (val : Term p xs n) : Term q xs n := by
  constructor
  · rw [h.stack];exact val.stack
  · exact val.typed
  · rw [h.tree];exact val.safe
  rw [h.tree];exact val.value

structure Named (p q : Parser) (n : raw.Node) : Prop where
  stack : q.stack = p.stack
  bare : direct q.tree n = []
  usable : ∀ xs, Safe ⟨p.tree,xs,[]⟩ →
    Progress ⟨p.tree,xs,[]⟩ ⟨q.tree,xs,[]⟩ ∧ Space.node ⟨q.tree,xs,[]⟩ n

theorem Named.active (h : Named p q n) (prior : Tail p.tree p.stack true) :
    Valid {q with result := some n} := by
  obtain ⟨xs,stack,ok,t⟩ := prior
  intro _
  apply Or.inr
  change Carry q.tree q.stack (some n)
  refine ⟨xs,h.stack.symm ▸ stack,?_,t⟩
  rw [held_some,h.bare]
  exact (h.usable xs ok).1.safe

theorem Named.term {j} (h : Named p q n) (prior : Term p xs j) :
    Term q xs j ∧ Space.node ⟨q.tree,xs,[]⟩ n := by
  obtain ⟨step,value⟩ := h.usable xs prior.safe
  exact ⟨⟨h.stack.symm ▸ prior.stack,prior.typed,step.safe,step.node prior.value⟩,value⟩

private theorem bare {f pos depth} (call : raw.Tree.emit a f pos depth = .ok (n,b))
    (empty : block f = []) : direct b n = [] := by
  rw [raw.Tree.emit] at call
  exact (pushed_direct call).trans empty

theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q)) :
    Named p q n := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨rfl,bare make rfl,fun _ ok => ok.ordinary make trivial (by simp [block])⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       refine ⟨rfl,bare wrap rfl,?_⟩
       intro xs ok
       obtain ⟨step,val⟩ := ok.ordinary make trivial (by simp [block])
       obtain ⟨more,final⟩ := step.safe.ordinary wrap val (by simp [block])
       exact ⟨step.trans more,final⟩)

end RustM4.ParserRoom.Uses.Expr
