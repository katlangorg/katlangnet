import Proofs.M4.SourceScheduledReadingsLimitRewriting
import Proofs.M4.SourceScheduledReadingsLimitSelection
import Proofs.M4.SourceScheduledReadingsLimitSettlement

/-! Follow the meter through resolution. The existing limit proofs
already trace the binds and loop inductions which return this particular
meter (including the queue which uses a separate meter). Their conclusion
`Aged` does not mention cancellation or the current counters.

Use that proof structure again with a different relation. The leaves
below are ordinary proofs about actual calls. The command at the end
substitutes the new relation and leaves, then submits each resulting
theorem to Lean. No claim is made that `Aged` implies this relation. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel Configured.SourceScheduledReadings

/-- Only these operations can have contributed to the carried meter. -/
inductive History : budget.Meter → budget.Meter → Prop where
  | refl (m) : History m m
  | trans {m t u} : History m t → History t u → History m u
  | stop {m t reason} : budget.Meter.stop m reason = .ok t → History m t
  | spend {m t n b} : budget.Meter.spend m n = .ok (b,t) → History m t
  | read {m t n b} : budget.Meter.read m n = .ok (b,t) → History m t
  | allocate {m t n b} : budget.Meter.allocate m n = .ok (b,t) → History m t
  | record {m t n b} : budget.Meter.record m n = .ok (b,t) → History m t

structure Tracked {α : Type} [Priced α] (c : budget.Meter) (r : Result α) : Prop where
  run : Access.Root.Returns (fun y => History c (bill y)) r

private theorem Through.budget_Meter_stop : ∀ m n, Tracked m (budget.Meter.stop m n) :=
  fun _ _ => ⟨fun _ h => .stop h⟩

private theorem Through.budget_Meter_spend : ∀ m n, Tracked m (budget.Meter.spend m n) :=
  fun _ _ => ⟨fun ⟨_,_⟩ h => .spend h⟩

private theorem Through.budget_Meter_read : ∀ m n, Tracked m (budget.Meter.read m n) :=
  fun _ _ => ⟨fun ⟨_,_⟩ h => .read h⟩

private theorem Through.budget_Meter_allocate : ∀ m n, Tracked m (budget.Meter.allocate m n) :=
  fun _ _ => ⟨fun ⟨_,_⟩ h => .allocate h⟩

private theorem Through.budget_Meter_record : ∀ m n, Tracked m (budget.Meter.record m n) :=
  fun _ _ => ⟨fun ⟨_,_⟩ h => .record h⟩

/-- Rewriting has a smaller set of charge operations. In particular
it cannot consume the lookup needed for the parameter of a clause. -/
structure Edit (m t : budget.Meter) : Prop where
  path : History m t
  reads : t.reads = m.reads

theorem Edit.refl (m) : Edit m m := ⟨.refl _,rfl⟩

theorem Edit.trans {m t u} (a : Edit m t) (b : Edit t u) : Edit m u :=
  ⟨a.path.trans b.path,b.reads.trans a.reads⟩

structure Editing {α : Type} [Priced α] (c : budget.Meter) (r : Result α) : Prop where
  run : Access.Root.Returns (fun y => Edit c (bill y)) r

private theorem Finish.budget_Meter_spend : ∀ m n, Editing m (budget.Meter.spend m n) := by
  intro m n
  refine ⟨?_⟩
  rintro ⟨b,t⟩ call
  refine ⟨.spend call,?_⟩
  simp only [budget.Meter.spend,lift,bind_ok,budget.Meter.stop] at call
  cases h : m.cancel_at <;> simp only [h] at call <;>
    split_ifs at call <;> rw [bind_ok] at call <;> cases Result.ok_injective call <;> rfl

private theorem Finish.budget_Meter_allocate : ∀ m n, Editing m (budget.Meter.allocate m n) := by
  intro m n
  refine ⟨?_⟩
  rintro ⟨b,t⟩ call
  refine ⟨.allocate call,?_⟩
  simp only [budget.Meter.allocate,lift,bind_ok,budget.Meter.stop] at call
  split_ifs at call <;> rw [bind_ok] at call <;> cases Result.ok_injective call <;> rfl

section
open Lean

private def target (editing : Bool) (n : Name) : Option Name :=
  if (``Aged).isPrefixOf n then
    some (n.replacePrefix ``Aged (if editing then ``Edit else ``History))
  else if (``Fixed).isPrefixOf n then
    some (n.replacePrefix ``Fixed (if editing then ``Editing else ``Tracked))
  else if n.getPrefix == `RustM4.Configured.SourceScheduledReadings.Limit then
    some (n.replacePrefix n.getPrefix (if editing then `RustM4.Sheet.SourceSheetExposure.Finish
      else `RustM4.Sheet.SourceSheetExposure.Through))
  else none

/-- Export the three entry points. Keep the helper proofs local. -/
private def renameStep (env : Environment) (editing : Bool) (n : Name) : Option Name := do
  let key ← target editing n
  if env.contains key || [``Limit.structure_settle,``Limit.signature_complete,
      ``Limit.rewrite_apply].contains n then
    return key
  return mkPrivateName env key

private def replaceSteps (env : Environment) (editing : Bool) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const n us => (renameStep env editing n).map fun t => .const t us
    | _ => none

/-- Visit just the proofs below the three calls in `resolve`. Stop at
the new leaves and at the constructors and projections of the relation.
A change to the original proof which needs any other property of its
meter must pass the kernel check with `History` or `Edit` in its place. -/
private def follow (editing : Bool) : Nat → Name → CoreM Unit
  | 0, n => throwError "meter proof dependencies too deep at {n}"
  | .succ depth, n => do
    let env ← getEnv
    let some key := renameStep env editing n | return
    if env.contains key then return
    let .thmInfo info ← getConstInfo n | throwError "expected a meter lemma at {n}"
    for dep in info.value.getUsedConstants do
      follow editing depth dep
    addDecl (.thmDecl {
      «name» := key
      levelParams := info.levelParams
      type := replaceSteps env editing info.type
      value := replaceSteps env editing info.value })

set_option maxHeartbeats 8000000 in
run_cmd do
  Elab.Command.liftCoreM do
    follow false 128 ``Limit.structure_settle
    follow false 128 ``Limit.signature_complete
    follow true 128 ``Limit.rewrite_apply

end

end RustM4.Sheet.SourceSheetExposure
