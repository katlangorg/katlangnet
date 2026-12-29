import Proofs.M4.BlockFlow

/-! Normalizing an open path can append expressions. The open list
chosen by the caller is still the open list of the same stored scope. -/

namespace RustM4.ParserRoom.Blocks.Path

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {a b k : raw.Tree} {s u v : Stack} {α β : Type}

structure Fixed (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) : Prop where
  tree : Stable a b
  scopes : b.bodies = a.bodies
  stack : u = s

theorem Fixed.refl (a s) : Fixed a s a s := ⟨Stable.refl _,rfl,rfl⟩

theorem Fixed.trans (ab : Fixed a s b u) (bc : Fixed b u k v) : Fixed a s k v :=
  ⟨ab.tree.trans bc.tree,bc.scopes.trans ab.scopes,bc.stack.trans ab.stack⟩

theorem Fixed.moves (h : Fixed a s b u) : Pass.Moves a s b u := by
  rw [h.stack]
  exact Pass.keep h.tree _

abbrev Stays (a : raw.Tree) (s : Stack) {α : Type} [View α] (m : Result α) :=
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

theorem placed {f pos n} : Stays a s (raw.Tree.emit a f pos n) := by
  rintro ⟨_,_⟩ call
  refine ⟨emit call,?_,rfl⟩
  rw [raw.Tree.emit,raw.Tree.push_expr] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

scoped macro "path_step" : tactic => `(tactic|
  first
  | (apply Path.finish; exact Fixed.refl _ _)
  | apply Path.impossible
  | apply Path.placed
  | (apply Path.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Path.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.ParserRoom.Blocks.Path
