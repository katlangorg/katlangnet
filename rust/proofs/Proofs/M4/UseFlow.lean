import Proofs.M4.UseFresh
import Proofs.M4.UseGroups

/-! Composition for the handlers that operate between expressions.
Each successful return preserves all obligations of suspended frames,
including the type of the next action. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)
open Blocks (consumes reserved)

variable {a b k : raw.Tree} {s u v : parser.Stack} {α β : Type}

def Moves (a : raw.Tree) (s : parser.Stack) (b : raw.Tree) (u : parser.Stack) :=
  Tail a s false → Tail b u false

theorem Moves.refl (a s) : Moves a s a s := id

theorem Moves.trans (ab : Moves a s b u) (bc : Moves b u k v) : Moves a s k v :=
  bc ∘ ab

theorem keep (ab : Quiet a b) (s) : Moves a s b s := fun ok => ok.move ab

abbrev Stays (a : raw.Tree) (s : parser.Stack) {α : Type} [View α] (m : Result α) :=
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

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Quiet a b) :
    Stays a s m := fun _ get => keep (h get) _

theorem rows {a b out} (make : raw.Tree.bundle a = .ok (out,b)) : Quiet a b :=
  fun _ ok => (ok.bundle make).1

theorem allocated {a b out brace i} (make : raw.Tree.body a out brace = .ok (i,b)) :
    Quiet a b :=
  fun _ ok => ok.scope make (List.nil_subset _)

theorem expr (p : Parser) (out lines) :
    Stays p.tree p.stack (Parser.expression p (.List out lines)) := fun _ get h => h.list get

theorem plan (p : Parser) (x) (need : consumes (.Body x) = false)
    (idle : reserved p.tree (.Body x) = []) (plain : ∀ z : Space, z.frame (.Body x) = True) :
    Stays p.tree p.stack (Parser.body p x) := fun _ get h => h.plan get need idle plain

scoped macro "silent_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Moves.refl _ _)
  | apply Pass.impossible
  | apply Pass.expr
  | (apply Pass.plan <;> first | rfl | (intro; rfl))
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (i : raw.Body) (place) :
    Stays p.tree p.stack (declarations.Parser.scope p i place) := by
  unfold declarations.Parser.scope
  repeat' silent_step

theorem begin_block (p : Parser) (i : raw.Body) :
    Stays p.tree p.stack (declarations.Parser.start_block p i) := scope _ _ _

theorem begin_group (p : Parser) (i : raw.Body) :
    Stays p.tree p.stack (declarations.Parser.start_parentheses p i) := scope _ _ _

end RustM4.ParserRoom.Uses.Pass
