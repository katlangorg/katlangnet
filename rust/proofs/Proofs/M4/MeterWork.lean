import Proofs.M4.MeterFlow
import Proofs.M4.MeterPattern
import Proofs.M4.MeterFixed
import Proofs.M4.MeterFresh

/-! Combine upper bounds for handlers that return through the same
continuation. Charge the first operation before using the remaining
allowance on the rest of the extracted computation. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Targets.Pass (View)

variable {α β : Type}

abbrev Work (a : raw.Tree) (s : parser.Stack) (i : Nat) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Flow a s (View.tree a p) (View.stack s p) i) m

theorem increase [View α] {m : Result α} (cost : Work a s i m) (bound : i ≤ j) :
    Work a s j m := fun v get => (cost v get).raise bound

theorem sequence [View α] [View β] {m : Result α} {k : α → Result β}
    (first : Work a s i m)
    (tail : ∀ u, Work (View.tree a u) (View.stack s u) (j-i) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β))
    (cost : i ≤ j) : Work a s j (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack] at next
  exact ((first u call).trans next).raise (by omega)

theorem discard [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Work a s i (k u)) : Work a s i (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem done [View α] (p : α)
    (unchanged : Flow a s (View.tree a p) (View.stack s p) 0) : Work a s i (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact unchanged.raise (Nat.zero_le _)

theorem impossible [View α] (e) : Work a s i ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem reserve_patterns : Work a s 2 (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ run
  exact (parameters run).flow _

theorem reserve_rows : Work a s 2 (raw.Tree.bundle a) := by
  rintro ⟨_,_⟩ run
  exact (bundle run).flow _

theorem append_pattern {id x} : Work a s 13 (raw.Tree.push_pattern a id x) :=
  fun _ run => (pattern run).flow _

theorem update_pattern {id pos x} : Work a s 0 (raw.Tree.rebind a id pos x) :=
  fun _ run => (rebind run).flow _

theorem queue {task} : Work p.tree p.stack (fee (.Pattern task))
    (patterns.Parser.schedule_pattern p task) := fun _ run => schedule run

theorem expr {e} : Work p.tree p.stack (fee (.Expr e))
    (Parser.expression p e) := fun _ run => expression run

theorem body_step {step} (empty : key (.Body step) = []) :
    Work p.tree p.stack (fee (.Body step)) (Parser.body p step) := fun _ run => plan run empty

scoped macro "free_step" : tactic => `(tactic|
  first
  | (apply Meter.done; exact Flow.refl _ _)
  | apply Meter.impossible
  | (apply Meter.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

scoped macro "price_step" : tactic => `(tactic|
  first | decide | (simp only [minimumFee,fee]; decide))

scoped macro "charge_step" t:tactic : tactic => `(tactic|
  first
  | (apply Meter.increase; $t; price_step)
  | (apply Meter.sequence; $t
     case endTree => intros; rfl
     case endStack => intros; rfl
     case cost => price_step
     port_arg)
  | (apply Meter.sequence (i := 0) <;>
      [skip; port_arg; (intros; rfl); (intros; rfl); exact Nat.zero_le _])
  | free_step)

scoped macro "storage_step" : tactic => `(tactic|
  first
  | apply Meter.reserve_patterns
  | apply Meter.reserve_rows
  | apply Meter.append_pattern
  | apply Meter.update_pattern
  | apply Meter.queue
  | apply Meter.expr
  | (apply Meter.body_step; rfl))

end RustM4.ParserRoom.Meter
