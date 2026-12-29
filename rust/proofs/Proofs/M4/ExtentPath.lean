import Proofs.M4.ExtentFlow

/-! A receiver path can append expressions without changing any
bundle or scope. The open recovery step strips arguments, so its
stored dot needs no new bundle address. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Path

open Targets.Pass (View)

variable {v : parser.Stack} {α β : Type}

structure Fixed (a : raw.Tree) (s : parser.Stack) (b : raw.Tree) (u : parser.Stack) : Prop where
  tree : Stable a b
  scopes : b.bodies = a.bodies
  bundles : b.bundles = a.bundles
  stack : u = s

theorem Fixed.refl (a s) : Fixed a s a s := ⟨Pays.refl _ _,rfl,rfl,rfl⟩

theorem Fixed.trans (ab : Fixed a s b u) (bc : Fixed b u c v) : Fixed a s c v :=
  ⟨ab.tree.trans bc.tree,bc.scopes.trans ab.scopes,bc.bundles.trans ab.bundles,
    bc.stack.trans ab.stack⟩

theorem Fixed.moves (h : Fixed a s b u) : Moves a s b u := by
  rw [h.stack]
  exact keep h.tree _

abbrev Stays (a : raw.Tree) (s : parser.Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Fixed a s (View.tree a p) (View.stack s p)) m

theorem sequence [View α] [View β] {m : Result α} {k : α → Result β}
    (first : Stays a s m) (tail : ∀ u, Stays (View.tree a u) (View.stack s u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β)) :
    Stays a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack] at next
  exact (first u call).trans next

theorem discard [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays a s (k u)) : Stays a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] (p : α) (h : Fixed a s (View.tree a p) (View.stack s p)) :
    Stays a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] (e) : Stays a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem placed {f pos n} (valid : Indexed a f) : Stays a s (raw.Tree.emit a f pos n) := by
  rintro ⟨_,_⟩ call
  refine ⟨(emit call valid).stable,?_,?_,rfl⟩
  all_goals
    rw [raw.Tree.emit,raw.Tree.push_expr] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

scoped macro "extent_path" : tactic => `(tactic|
  first
  | (apply Path.finish; exact Fixed.refl _ _)
  | apply Path.impossible
  | (apply Path.placed; exact trivial)
  | (apply Path.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Path.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])


end Path

end RustM4.ParserRoom.Extent
