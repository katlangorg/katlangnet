import Proofs.M4.BlockLaunch

/-! Reading a spelling and its Grace markers never consumes the
receiver of a dot. The new name node can also be returned directly
when the spelling starts an expression. -/

namespace RustM4.ParserRoom.Blocks.Expr

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {p q : Parser} {a b : raw.Tree} {s u : Stack} {xs : List Action}
  {α : Type} {n : raw.Node}

structure Retains (p q : Parser) : Prop where
  tree : Stable p.tree q.tree
  stack : q.stack = p.stack
  register : q.result = p.result

theorem Retains.carry (h : Retains p q) (val : Carry p.tree p.stack p.result) :
    Carry q.tree q.stack q.result := by
  rw [h.stack,h.register]
  exact val.move h.tree

theorem Retains.wait (h : Retains p q) (prior : Tail p.tree p.stack true) :
    Tail q.tree q.stack true := by
  rw [h.stack]
  exact prior.move h.tree

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × Stack × Option raw.Node × grammar.Run) =>
    Stable p.tree out.2.1 ∧ out.2.2.2.2.1 = p.stack ∧ out.2.2.2.2.2.1 = p.result)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact ⟨Stable.refl _,rfl,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact ⟨Stable.refl _,rfl,rfl⟩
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

theorem reject_grace (p : Parser) : Continue p (grammar.Parser.reject_grace p) := by
  intro q get val
  rw [grammar.Parser.reject_grace] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,run,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  exact Carry.active ((tildes run).carry val)

structure Named (p q : Parser) (n : raw.Node) : Prop extends Retains p q where
  usable : ∀ xs, Sound p.tree xs → Available q.tree xs n

theorem Named.active (h : Named p q n) (prior : Tail p.tree p.stack true) :
    Active {q with result := some n} := by
  obtain ⟨xs,stack,ok,t⟩ := prior
  exact ⟨xs,true,h.stack.symm ▸ stack,(h.tree xs).sound ok,fun _ => ⟨t,
    fun _ => (h.usable xs ok).register⟩⟩

theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q)) :
    Named p q n := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  have one := emit make
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨⟨one,rfl,rfl⟩,fun _ ok =>
         (created ok make (fun _ h => nomatch h) fun _ _ h => nomatch h).2⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       exact ⟨⟨one.trans (emit wrap),rfl,rfl⟩,fun _ ok =>
         (created ((one _).sound ok) wrap (fun _ h => nomatch h) fun _ _ h => nomatch h).2⟩)

end RustM4.ParserRoom.Blocks.Expr
