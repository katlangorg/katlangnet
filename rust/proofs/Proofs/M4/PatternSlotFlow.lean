import Proofs.M4.PatternSlotTree
import Proofs.M4.AssignmentPermit
import Proofs.M4.AssignmentSchedule

/-! Track both the stack and the pattern table through the
parser's different intermediate return types. -/

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

variable {a : raw.Tree} {s : Stack} {α β : Type}

abbrev Stays (a : raw.Tree) (s : Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Flow a s (View.tree a p) (View.stack s p)) m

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

theorem finish [View α] (p : α) (h : Flow a s (View.tree a p) (View.stack s p)) :
    Stays a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] (e) : Stays a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Keeps a b) :
    Stays a s m := fun _ get => (h get).flow _

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Keeps a b) :
    Stays a s m := fun ⟨_,_⟩ get => (h get).flow _

theorem expr (p : Parser) (x) : Stays p.tree p.stack (Parser.expression p x) := by
  intro q get
  rw [Parser.expression] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨.refl _,fun ok => ok.push step trivial⟩

theorem plan (p : Parser) (x) (none : Saved p.tree.patterns.val.length (.Body x)) :
    Stays p.tree p.stack (Parser.body p x) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨.refl _,fun ok => ok.push step none⟩

scoped macro "slots_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Flow.refl _ _)
  | apply Pass.impossible
  | apply Pass.expr
  | (apply Pass.plan; exact trivial)
  | (apply Pass.onTree; intro; intro hit; first | exact put hit | exact link hit | exact extend hit)
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact chain hit | exact body hit
           | exact emit hit | exact group hit | exact push_expr hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (id place) :
    Stays p.tree p.stack (declarations.Parser.scope p id place) := by
  unfold declarations.Parser.scope
  repeat' slots_step

theorem begin_block (p : Parser) (id) :
    Stays p.tree p.stack (declarations.Parser.start_block p id) := scope _ _ _

theorem begin_group (p : Parser) (id) :
    Stays p.tree p.stack (declarations.Parser.start_parentheses p id) := scope _ _ _

end RustM4.ParserRoom.PatternSlots.Pass
