import Proofs.M4.PatternSlotCore
import Proofs.M4.ScopeMeasure

/-! A freshly allocated pattern list can be used as the child of
one pattern or as one clause header. Count those uses separately
for each index, including unpublished lists held by the parser.
A callback transfers its use to the tree or to the next callback. -/

namespace RustM4.ParserRoom.PatternSlots.Claims

open Aeneas.Std katlang_kernel RustM2 RustM3 parser
open Ownership (total)

abbrev Key := Option raw.Patterns

def fee (i : Nat) : Key → Nat
  | none => 0
  | some j => if i = j.val then 1 else 0

def inner : raw.Pattern → Key
  | .Sequence j _ | .List j _ => some j
  | _ => none

def held : Action → Key
  | .Body (.Head c) => some c.parameters
  | .Body (.Clause c) => some c.start.parameters
  | .Pattern (.Close _ items ..) => some items
  | _ => none

def nested (i : Nat) (ps : Vec raw.Pattern) := total (fun p => fee i (inner p)) ps.val

def heads (i : Nat) (cs : raw.Clauses) :=
  total (fun c => fee i (some c.parameters)) cs.branches.val

def spent (a : raw.Tree) (i : Nat) :=
  total (nested i) a.patterns.val + total (heads i) a.groups.val

def slots (a : raw.Tree) (i : Nat) := if i < a.patterns.val.length then 1 else 0

def reserved (xs : List Action) (i : Nat) := total (fun x => fee i (held x)) xs

structure Free (a b : raw.Tree) (key : Key) : Prop where
  bound : ∀ i, spent b i + slots a i ≤ spent a i + slots b i + fee i key

structure Move (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) (key : Key) : Prop where
  stack : ∀ xs, Machine.Pending s xs → ∃ ys, Machine.Pending u ys ∧
    ∀ i, spent b i + reserved ys i + slots a i ≤
      spent a i + reserved xs i + slots b i + fee i key

abbrev Quiet (a b : raw.Tree) := Free a b none
abbrev Paid (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) := Move a s b u none

variable {a b k : raw.Tree} {s u v : Stack} {x : Action} {key : Key}

theorem Free.same (ps : b.patterns = a.patterns) (gs : b.groups = a.groups) : Quiet a b :=
  ⟨by simp [spent,slots,ps,gs,fee]⟩

theorem Free.refl (a) : Quiet a a := .same rfl rfl

theorem Free.trans (one : Quiet a b) (two : Free b k key) : Free a k key := by
  constructor
  intro i
  have before := one.bound i
  have after := two.bound i
  simp only [fee] at before
  omega

theorem Free.flow (h : Free a b key) (s : Stack) : Move a s b s key := by
  constructor
  intro xs prior
  refine ⟨xs,prior,?_⟩
  intro i
  have := h.bound i
  omega

theorem Move.refl (a s) : Paid a s a s := (Free.refl _).flow _

theorem Move.trans (one : Move a s b u key) (two : Paid b u k v) : Move a s k v key := by
  constructor
  intro xs prior
  obtain ⟨ys,mid,first⟩ := one.stack xs prior
  obtain ⟨zs,done,last⟩ := two.stack ys mid
  refine ⟨zs,done,?_⟩
  intro i
  have left := first i
  have right := last i
  simp only [fee] at right
  omega

theorem Move.thenUse (one : Paid a s b u) (two : Move b u k v key) : Move a s k v key := by
  constructor
  intro xs prior
  obtain ⟨ys,mid,first⟩ := one.stack xs prior
  obtain ⟨zs,done,last⟩ := two.stack ys mid
  refine ⟨zs,done,?_⟩
  intro i
  have left := first i
  have right := last i
  simp only [fee] at left
  omega

theorem push (a) (call : Stack.push s x = .ok u) : Move a s a u (held x) := by
  constructor
  intro xs prior
  refine ⟨_,Targets.pushed prior call,?_⟩
  intro i
  rw [show reserved (x::xs) i = fee i (held x) + reserved xs i by simp [reserved,total]]
  omega

end RustM4.ParserRoom.PatternSlots.Claims
