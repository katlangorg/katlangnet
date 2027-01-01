import Proofs.M4.SourceReplayingSealing
import Proofs.M4.PlacementCalls

/-! A relation between the selection before a function and the one after it, for every run that
returns. All passes over the generated functions share these few rules. -/

namespace RustM4.Configured.SourceSealing.Runs

open Aeneas Aeneas.Std Result katlang_kernel Access.Root

/-- The selection that a run leaves. -/
class Leaves (α : Type) where
  last : α → signature.Selection

instance : Leaves signature.Selection := ⟨id⟩
instance (priority := high) {β : Type} : Leaves (signature.Selection × β) := ⟨Prod.fst⟩
instance (priority := low) {α β : Type} [Leaves β] : Leaves (α × β) := ⟨fun x => Leaves.last x.2⟩

/-- `P` holds between `c` and the selection of every run that returns. -/
abbrev Tells (P : signature.Selection → signature.Selection → Prop) (c : signature.Selection) {α : Type}
    [Leaves α] (r : Result α) : Prop := Returns (fun x => P c (Leaves.last x)) r

/-- Relations that a sequence of steps keeps. -/
class Chained (P : signature.Selection → signature.Selection → Prop) : Prop where
  trans : ∀ {c d e}, P c d → P d e → P c e

variable {P : signature.Selection → signature.Selection → Prop} {c d : signature.Selection} {α β : Type}

theorem over [Leaves β] {m : Result α} {k : α → Result β} (next : ∀ x, Tells P c (k x)) :
    Tells P c (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨x,_,last⟩ := returned run
  exact next x v last

theorem on [Chained P] [Leaves α] [Leaves β] {m : Result α} {k : α → Result β} (one : Tells P c m)
    (next : ∀ x, Tells P (Leaves.last x) (k x)) : Tells P c (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨x,go,last⟩ := returned run
  exact Chained.trans (one x go) (next x v last)

/-- The run starts from a later selection. -/
theorem moved [Chained P] [Leaves α] {r : Result α} (h : P c d) (next : Tells P d r) : Tells P c r :=
  fun v run => Chained.trans h (next v run)

theorem finished [Leaves α] {x : α} (same : P c (Leaves.last x)) : Tells P c (.ok x) := by
  intro v run
  cases Result.ok_injective run
  exact same

/-- Every bind whose value holds a selection keeps its relation, and every other one is skipped. -/
scoped macro "run_step" : tactic => `(tactic| first
  | (refine on ?_ ?_; rotate_left; port_arg)
  | (apply over; port_arg)
  | simp only [Access.Placement.Pass.uncurryPair]
  | dsimp only
  | split)

/-- The fields of a selection in the order of the generated loops. -/
abbrev Fields := Bool × alloc.vec.Vec (alloc.vec.Vec signature.Key) × alloc.vec.Vec signature.Equation × Usize ×
  alloc.vec.Vec signature.Use × alloc.vec.Vec signature.Signature × alloc.vec.Vec (alloc.vec.Vec graph.Name) ×
  alloc.vec.Vec graph.Instance × alloc.vec.Vec (alloc.vec.Vec graph.Node) × alloc.vec.Vec signature.seal.Plan ×
  scope.Index signature.lists.Form × catalog.Table Bool × scope.Index Bool × alloc.vec.Vec signature.origins.Cycle ×
  alloc.vec.Vec (Option signature.Answer) × alloc.vec.Vec signature.Refusal ×
  alloc.vec.Vec (Option (Usize × Usize × Usize)) × Usize × Usize × Option Usize

instance (priority := high) : Leaves Fields :=
  ⟨fun (z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y) =>
    ⟨z,⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩⟩

/-- The same fields with a meter at the end. -/
abbrev Metered := Bool × alloc.vec.Vec (alloc.vec.Vec signature.Key) × alloc.vec.Vec signature.Equation × Usize ×
  alloc.vec.Vec signature.Use × alloc.vec.Vec signature.Signature × alloc.vec.Vec (alloc.vec.Vec graph.Name) ×
  alloc.vec.Vec graph.Instance × alloc.vec.Vec (alloc.vec.Vec graph.Node) × alloc.vec.Vec signature.seal.Plan ×
  scope.Index signature.lists.Form × catalog.Table Bool × scope.Index Bool × alloc.vec.Vec signature.origins.Cycle ×
  alloc.vec.Vec (Option signature.Answer) × alloc.vec.Vec signature.Refusal ×
  alloc.vec.Vec (Option (Usize × Usize × Usize)) × Usize × Usize × Option Usize × budget.Meter

instance (priority := high) : Leaves Metered :=
  ⟨fun (z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y,_) =>
    ⟨z,⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩⟩

end RustM4.Configured.SourceSealing.Runs
