import Proofs.M4.ExtentStack
import Proofs.M4.ExtentScope

/-! Non-expression handlers do not consume the result register.
Compose their actual intermediate output views, including a tree
written before a parser is reassembled. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open Access.Root
open Targets.Pass (View)
open Blocks (consumes produces)

abbrev Idle (a : raw.Tree) (s : parser.Stack) := Tail a s false 0

def Moves (a : raw.Tree) (s : parser.Stack) (b : raw.Tree) (u : parser.Stack) :=
  Idle a s → Idle b u

theorem keep (ab : Stable a b) (s) : Moves a s b s := fun ok => ok.move ab

theorem plan {step} (h : Idle p.tree p.stack)
    (call : Parser.body p step = .ok q) (inert : consumes (.Body step) = false)
    (none : key (.Body step) = []) (safe : Slot p.tree (.Body step)) :
    Idle q.tree q.stack := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push inert rfl none safe le_rfl

theorem queue {task} {before after : Bool}
    (h : Tail p.tree p.stack after i) (call : Parser.expression p task = .ok q)
    (input : consumes (.Expr task) = before) (result : produces (.Expr task) = after)
    (safe : Slot p.tree (.Expr task)) (cap : j + pending (.Expr task) ≤ i) :
    Tail q.tree q.stack before j := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push input result rfl safe cap

namespace Pass

variable {α β : Type}

abbrev Stays (a : raw.Tree) (s : parser.Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Moves a s (View.tree a p) (View.stack s p)) m

theorem sequence [View α] [View β] {m : Result α} {k : α → Result β}
    (first : Stays a s m) (tail : ∀ u, Stays (View.tree a u) (View.stack s u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β)) :
    Stays a s (Aeneas.Std.bind m k) := by
  intro v get saved
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack] at next
  exact next (first u call saved)

theorem discard [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays a s (k u)) : Stays a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem expr (p : Parser) (out lines) :
    Stays p.tree p.stack (Parser.expression p (.List out lines)) :=
  fun _ get h => queue h get rfl rfl trivial le_rfl

theorem body (p : Parser) (task) (inert : consumes (.Body task) = false)
    (none : key (.Body task) = []) (safe : Slot p.tree (.Body task)) :
    Stays p.tree p.stack (Parser.body p task) := fun _ get h => plan h get inert none safe

theorem done [View α] (p : α)
    (h : Moves a s (View.tree a p) (View.stack s p)) : Stays a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem failed [View α] (e) : Stays a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

scoped macro "extent_step" : tactic => `(tactic|
  first
  | (apply Pass.done; exact fun h => h)
  | apply Pass.failed
  | apply Pass.expr
  | (apply Pass.body <;> first | rfl | exact trivial)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end Pass

end RustM4.ParserRoom.Extent
