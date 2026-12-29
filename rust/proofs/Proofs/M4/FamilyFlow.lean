import Proofs.M4.FamilyScope
import Proofs.M4.FamilyArena

/-! Compose effects over the parser, including the table component
of a returned parser tuple. Expression handling can open a fresh scope
but cannot publish a declaration or use a suspended group index. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

class Tables (α : Type) where
  read : Directory → α → Directory

instance : Tables Parser := ⟨fun _ p => p.declarations.tables.val⟩
instance : Tables raw.Tree := ⟨fun ts _ => ts⟩
instance {α : Type} : Tables (raw.Tree × α) := ⟨fun ts _ => ts⟩
instance {α : Type} : Tables (Parser × α) := ⟨fun _ p => p.1.declarations.tables.val⟩
instance (priority := low) {α β : Type} [Tables β] : Tables (α × β) :=
  ⟨fun ts p => Tables.read ts p.2⟩
instance (priority := high) {α γ : Type} :
    Tables (reader.Reader × raw.Tree × α × declarations.Declarations × Stack × γ) :=
  ⟨fun _ p => p.2.2.2.1.tables.val⟩

variable {a b c : raw.Tree} {s u v : Stack} {ts us vs : Directory} {α β : Type}

def Flow (a : raw.Tree) (ts : Directory) (s : Stack) (b : raw.Tree) (us : Directory) (u : Stack) :=
  ∀ ⦃t⦄, State t a ts s → State t b us u

theorem Flow.refl (a ts s) : Flow a ts s a ts s := fun {_} ok => ok

theorem Flow.trans (ab : Flow a ts s b us u) (bc : Flow b us u c vs v) : Flow a ts s c vs v :=
  fun {_} h => bc (ab h)

abbrev Stays (a : raw.Tree) (ts : Directory) (s : Stack)
    {α : Type} [View α] [Tables α] (m : Result α) :=
  Returns (fun p => Flow a ts s (View.tree a p) (Tables.read ts p) (View.stack s p)) m

theorem sequence [View α] [View β] [Tables α] [Tables β] {m : Result α} {k : α → Result β}
    (first : Stays a ts s m)
    (tail : ∀ u, Stays (View.tree a u) (Tables.read ts u) (View.stack s u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endTables : ∀ (u : α) v, Tables.read (Tables.read ts u) v = Tables.read ts (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β)) :
    Stays a ts s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endTables,endStack] at next
  exact (first u call).trans next

theorem discard [View β] [Tables β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays a ts s (k u)) : Stays a ts s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] [Tables α] (p : α)
    (h : Flow a ts s (View.tree a p) (Tables.read ts p) (View.stack s p)) :
    Stays a ts s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] [Tables α] (e) : Stays a ts s (Result.fail e : Result α) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Keeps a b) :
    Stays a ts s m := fun _ get {_} ok => ok.keep (h get)

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Keeps a b) :
    Stays a ts s m := fun ⟨_,_⟩ get {_} ok => ok.keep (h get)

theorem expr (p : Parser) (x) :
    Stays p.tree p.declarations.tables.val p.stack (Parser.expression p x) := by
  intro q get t ok
  rw [Parser.expression] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.push step rfl fun _ => trivial

theorem plan (p : Parser) (x) (none : key (.Body x) = [])
    (safe : ∀ t ts rest, Next t ts rest (.Body x)) :
    Stays p.tree p.declarations.tables.val p.stack (Parser.body p x) := by
  intro q get t ok
  rw [Parser.body] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.push step none (safe _ _)

end RustM4.ParserRoom.Registry.Pass
