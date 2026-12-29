import Proofs.M4.ShellTree
import Proofs.M4.ShellStack

/-! Compose the heap and active callback checks through the same
state projections that the target-list proof uses. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {a : raw.Tree} {s : Stack} {α β : Type}

abbrev Stays (a : raw.Tree) (s : Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Moves a s (View.tree a p) (View.stack s p)) m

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

theorem finish [View α] (p : α) (h : Moves a s (View.tree a p) (View.stack s p)) :
    Stays a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] (e) : Stays a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Advance a b) :
    Stays a s m := fun _ get => (h get).moves _

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Advance a b) :
    Stays a s m := fun ⟨_,_⟩ get => (h get).moves _

theorem expr (p : Parser) (x) (safe : Saved p.tree (.Expr x)) :
    Stays p.tree p.stack (Parser.expression p x) := by
  intro q get
  rw [Parser.expression] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact Moves.push _ step safe

theorem plan (p : Parser) (x) (safe : Saved p.tree (.Body x)) :
    Stays p.tree p.stack (Parser.body p x) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact Moves.push _ step safe

scoped macro "shell_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Moves.refl _ _)
  | apply Pass.impossible
  | (apply Pass.expr; exact True.intro)
  | (apply Pass.plan; exact True.intro)
  | (apply Pass.onTree; intro; intro hit; first | exact put hit | exact link hit | exact extend hit)
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact chain hit | exact (allocate hit).step
           | exact emit hit fun _ _ h => nomatch h
           | exact push_expr hit fun _ _ h => nomatch h)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (i : raw.Body) (place) (safe : Free p.tree i.val) :
    Stays p.tree p.stack (declarations.Parser.scope p i place) := by
  unfold declarations.Parser.scope
  repeat' first | (apply plan; exact safe) | shell_step

theorem begin_block (p : Parser) (i : raw.Body) (safe : Free p.tree i.val) :
    Stays p.tree p.stack (declarations.Parser.start_block p i) := scope _ _ _ safe

theorem begin_group (p : Parser) (i : raw.Body) (safe : Free p.tree i.val) :
    Stays p.tree p.stack (declarations.Parser.start_parentheses p i) := scope _ _ _ safe

end RustM4.ParserRoom.Shells.Pass
