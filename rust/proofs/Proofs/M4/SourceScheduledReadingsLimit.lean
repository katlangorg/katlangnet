import Proofs.M4.RootReturns
import Proofs.M4.Iteration
import Proofs.M4.HostMeter

/-! No operation of the kernel changes the limits of its meter. Each lemma
below follows one extracted function and looks only at the meter that it
passes on. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel
open Access Access.Root

/-- A later state of one meter. The limits stay, and a refusal stays. -/
structure Aged (m t : budget.Meter) : Prop where
  work : t.max_work = m.max_work
  reads : t.max_reads = m.max_reads
  storage : t.max_storage = m.max_storage
  clean : t.failure = none → m.failure = none
  spent : m.storage.val ≤ t.storage.val
  within : m.storage.val ≤ m.max_storage.val → t.storage.val ≤ t.max_storage.val

theorem Aged.refl (m : budget.Meter) : Aged m m := ⟨rfl,rfl,rfl,id,le_rfl,id⟩

theorem Aged.trans {m t u : budget.Meter} (a : Aged m t) (b : Aged t u) : Aged m u :=
  ⟨b.work.trans a.work,b.reads.trans a.reads,b.storage.trans a.storage,fun h => a.clean (b.clean h),
    a.spent.trans b.spent,fun fit => b.within (a.within fit)⟩

/-- A value that carries the meter of its operation. -/
class Priced (α : Type) where
  bill : α → budget.Meter

export Priced (bill)

instance : Priced budget.Meter := ⟨fun m => m⟩
instance : Priced exposure.Flow := ⟨fun f => f.clock⟩
instance (priority := low) {α β : Type} [Priced α] : Priced (α × β) := ⟨fun x => bill x.1⟩
instance {α β : Type} [Priced β] : Priced (α × β) := ⟨fun x => bill x.2⟩

/-- Every result carries a later state of the meter `c`. -/
structure Fixed {α : Type} [Priced α] (c : budget.Meter) (r : Result α) : Prop where
  run : Returns (fun y => Aged c (bill y)) r

variable {α β : Type} {c d : budget.Meter}

theorem Fixed.ok [Priced α] (a : α) (same : Aged c (bill a)) : Fixed c (.ok a) := by
  refine ⟨fun b run => ?_⟩
  cases Result.ok_injective run
  exact same

theorem Fixed.fail [Priced α] (e : Error) : Fixed c (.fail e : Result α) :=
  ⟨fun _ run => by simp at run⟩

theorem Fixed.step [Priced α] [Priced β] {m : Result α} {k : α → Result β}
    (first : Fixed c m) (tail : ∀ a, Aged c (bill a) → Fixed c (k a)) :
    Fixed c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a (first.run a one)).run b two

theorem Fixed.skip' [Priced β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, m = .ok a → Fixed c (k a)) : Fixed c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a one).run b two

theorem Fixed.skip [Priced β] {m : Result α} {k : α → Result β} (tail : ∀ a, Fixed c (k a)) :
    Fixed c (Aeneas.Std.bind m k) := .skip' fun a _ => tail a

theorem Fixed.cast [Priced α] {m : Result α} (h : Fixed d m) (same : Aged c d) : Fixed c m :=
  ⟨fun a run => same.trans (h.run a run)⟩

theorem pair {P : α × β → Prop} (h : ∀ a b, P (a,b)) : ∀ x, P x := fun ⟨a,b⟩ => h a b

theorem opened {γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by cases p; rfl

/-- Open every pair that a call returns. -/
scoped macro "limit_intro" : tactic => `(tactic|
  repeat first | (with_reducible apply pair) | (with_reducible intro))

/-- The meter that a call gets is a later state of the first one. -/
scoped macro "limit_same" : tactic => `(tactic|
  first | exact Aged.refl _ | assumption | exact ⟨rfl,rfl,rfl,id,le_rfl,id⟩)

/-- One step through the body of a function. -/
scoped macro "limit_step" : tactic => `(tactic|
  first
  | (with_reducible_and_instances apply Fixed.ok; limit_same)
  | (with_reducible_and_instances exact Fixed.fail _)
  | (with_reducible_and_instances apply Fixed.step; rotate_left; limit_intro)
  | (with_reducible_and_instances apply Fixed.skip; limit_intro)
  | simp only [opened]
  | split
  | dsimp only)

/-- Walk through the whole body with the lemmas for the calls inside it. -/
scoped syntax "limit_walk" "[" term,* "]" : tactic
macro_rules
  | `(tactic| limit_walk [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      $[| (with_reducible_and_instances apply Fixed.cast ($ts ..); limit_same)]*
      | limit_step)

/-- The name of the lemma about a function. -/
private def named (f : Lean.Ident) : Lean.Ident :=
  Lean.mkIdent (`Limit ++ .mkSimple ("_".intercalate (f.getId.components.map (·.toString false))))

private def full (f : Lean.Ident) : Lean.Ident := Lean.mkIdent (`katlang_kernel ++ f.getId)

/-- A function that is no loop, and the calls inside it that pass the meter on. -/
scoped macro "limit_fun" f:ident "(" xs:ident* ")" "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(theorem $(named f) : ∀ $xs*, Fixed (bill $m) ($(full f) $xs*) := by
      intro $xs*
      unfold $(full f):ident
      limit_walk [$[$ts],*])

/-- A loop with the arguments `ys` the same in every round. -/
scoped macro "limit_loop" f:ident "(" xs:ident* ")" "fixed" "(" ys:ident* ")" "over" "(" zs:ident* ")"
    "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(theorem $(named f) : ∀ $ys* $zs*, Fixed (bill $m) ($(full f) $xs*) := by
      intro $ys* $zs*
      refine ⟨?_⟩
      revert $zs*
      refine $(Lean.mkIdent ((full f).getId ++ `fixpoint_induct)):ident $ys*
        (motive := fun go => ∀ $zs*, Returns (fun y => Aged (bill $m) (bill y)) (go $zs*)) ?_ ?_
      · frame_admissible
      intro go run
      have ih : ∀ $zs*, Fixed (bill $m) (go $zs*) := fun $zs* => ⟨run $zs*⟩
      intro $zs*
      refine Fixed.run (c := bill $m) ?_
      dsimp only
      limit_walk [ih,$[$ts],*])

theorem Limit.budget_Meter_stop : ∀ self reason,
    Fixed (bill self) (budget.Meter.stop self reason) := by
  intro self reason
  unfold budget.Meter.stop
  dsimp only
  split
  · refine .ok _ ⟨rfl,rfl,rfl,fun h => ?_,le_rfl,id⟩
    cases h
  · exact .ok _ (.refl _)

/-- Allocation preserves both the storage limit and the space
already charged, even when the charge fails. -/
theorem Limit.budget_Meter_allocate : ∀ self amount,
    Fixed (bill self) (budget.Meter.allocate self amount) := by
  intro self amount
  obtain ⟨b,t,run,advanced,_,_⟩ := HostRules.allocated self amount
  rw [run]
  refine .ok _ ?_
  change Aged self t
  simp only [budget.Meter.allocate,lift,bind_ok] at run
  split at run
  · obtain ⟨u,stop,run⟩ := returned run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Limit.budget_Meter_stop ..).run _ stop
  next room =>
    simp only [bind_ok] at run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨rfl,rfl,rfl,id,advanced.size,?_⟩
    intro inside
    change (core.num.Usize.saturating_add self.storage amount).val ≤ self.max_storage.val
    simp [UScalar.lt_equiv,RustM3.sub_val] at room
    have cap : self.max_storage.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt self.max_storage.hBounds
    rw [RustM3.add_val _ _ (by omega)]
    omega

limit_fun budget.Meter.spend (self amount) at self [budget.Meter.stop]
limit_fun budget.Meter.read (self amount) at self [budget.Meter.stop]
limit_fun budget.Meter.record (self amount) at self [budget.Meter.stop]

end RustM4.Configured.SourceScheduledReadings
