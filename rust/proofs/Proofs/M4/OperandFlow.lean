import Proofs.M4.OperandOpening
import Proofs.M4.AssignmentPermit

/-! Follow the value register as well as the stack through
intermediate tree edits. A partial return carrying only a tree
leaves both the pending actions and the register in place. -/

namespace RustM4.ParserRoom.Operands.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

class Register (α : Type) where
  value : Option raw.Node → α → Option raw.Node

instance : Register Parser := ⟨fun _ p => p.result⟩
instance {α : Type} : Register (Parser × α) := ⟨fun _ p => p.1.result⟩
instance : Register raw.Tree := ⟨fun z _ => z⟩
instance {α : Type} : Register (raw.Tree × α) := ⟨fun z _ => z⟩
instance (priority := low) {α β : Type} [Register β] : Register (α × β) :=
  ⟨fun z p => Register.value z p.2⟩

variable {a b k : raw.Tree} {s u v : parser.Stack} {α β : Type} {z y w : Option raw.Node}

def Moves (a : raw.Tree) (s : parser.Stack) (z : Option raw.Node)
    (b : raw.Tree) (u : parser.Stack) (y : Option raw.Node) :=
  State a s z → State b u y

theorem Moves.refl (a s z) : Moves a s z a s z := id

theorem Moves.trans (ab : Moves a s z b u y) (bc : Moves b u y k v w) : Moves a s z k v w :=
  bc ∘ ab

theorem keep (ab : Change a b) (s z) : Moves a s z b s z := fun ok => ok.move ab

abbrev Stays (a : raw.Tree) (s : parser.Stack) (z : Option raw.Node)
    {α : Type} [View α] [Register α] (m : Result α) :=
  Returns (fun p => Moves a s z (View.tree a p) (View.stack s p) (Register.value z p)) m

theorem sequence [View α] [Register α] [View β] [Register β] {m : Result α} {k : α → Result β}
    (first : Stays a s z m) (tail : ∀ u, Stays (View.tree a u) (View.stack s u) (Register.value z u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β))
    (endValue : ∀ (u : α) v, Register.value (Register.value z u) v = Register.value z (v : β)) :
    Stays a s z (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack,endValue] at next
  exact (first u call).trans next

theorem discard [View β] [Register β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays a s z (k u)) : Stays a s z (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] [Register α] (p : α) (h : Moves a s z (View.tree a p) (View.stack s p) (Register.value z p)) :
    Stays a s z (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] [Register α] (e) : Stays a s z ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Change a b) :
    Stays a s z m := fun _ get => keep (h get) _ _

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Change a b) :
    Stays a s z m := fun ⟨_,_⟩ get => keep (h get) _ _

theorem list (p : Parser) (out lines) :
    Stays p.tree p.stack p.result (Parser.expression p (.List out lines)) :=
  fun _ get ok => expr ok (by trivial) get

theorem plan (p : Parser) (x) : Stays p.tree p.stack p.result (Parser.body p x) :=
  fun _ get ok => body ok _ get

scoped macro "frame_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Moves.refl _ _ _)
  | apply Pass.impossible
  | apply Pass.list
  | apply Pass.plan
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact allocate hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (i : raw.Body) (place) :
    Stays p.tree p.stack p.result (declarations.Parser.scope p i place) := by
  unfold declarations.Parser.scope
  repeat' frame_step

theorem begin_block (p : Parser) (i : raw.Body) :
    Stays p.tree p.stack p.result (declarations.Parser.start_block p i) := scope _ _ _

theorem begin_group (p : Parser) (i : raw.Body) :
    Stays p.tree p.stack p.result (declarations.Parser.start_parentheses p i) := scope _ _ _

end RustM4.ParserRoom.Operands.Pass
