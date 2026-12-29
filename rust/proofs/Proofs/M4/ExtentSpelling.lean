import Proofs.M4.ExtentLaunch

/-! Grace processing preserves the earlier receiver. A fallback
is always an emitted reference. Retain its exact address even when
it will be the callee of a spread-receiver call. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Expr

open Targets.Pass (View)
open Blocks (consumes produces)

structure Retains (p q : Parser) : Prop where
  tree : Stable p.tree q.tree
  stack : q.stack = p.stack
  register : q.result = p.result

theorem Retains.carry (h : Retains p q) (val : Carry p.tree p.stack) :
    Carry q.tree q.stack := by
  rw [h.stack]
  exact val.move h.tree

theorem Retains.wait (h : Retains p q) (prior : Wait p.tree p.stack) :
    Wait q.tree q.stack := by
  rw [h.stack]
  exact prior.move h.tree

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × parser.Stack × Option raw.Node × grammar.Run) =>
    Stable p.tree out.2.1 ∧ out.2.2.2.2.1 = p.stack ∧ out.2.2.2.2.2.1 = p.result)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact ⟨Pays.refl _ _,rfl,rfl⟩
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact ⟨Pays.refl _ _,rfl,rfl⟩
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
  exact Tail.active ((tildes run).carry val)


structure Named (p q : Parser) (n : raw.Node) : Prop extends Retains p q where
  paid : Pays p.tree q.tree 0 1
  low : n.val < q.tree.nodes.val.length

theorem Named.active (h : Named p q n) (prior : Wait p.tree p.stack) :
    Active {q with result := some n} := by
  apply Tail.active (d := true)
  change Carry q.tree q.stack
  rw [h.stack]
  exact prior.pay h.paid

theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q)) :
    Named p q n := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  have one := emit make trivial
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨⟨one.stable,rfl,rfl⟩,one,add_node make⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       have both := one.stable.trans (emit wrap trivial)
       exact ⟨⟨both.stable,rfl,rfl⟩,both,add_node wrap⟩)

end Expr

end RustM4.ParserRoom.Extent
