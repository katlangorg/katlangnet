import Proofs.M4.SourceGainingSettle

/-! The evidence of an operation answers every question and only stops at the
limits of the operation. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledReports

/-- Both kinds of evidence pay from one meter, the meter of the uses. -/
private structure Fit (g : graph.Graph) (s : scope.Scopes) (z : budget.Meter)
    (x : katlang_kernel.«structure».gain.Gains) : Prop where
  uses : Indexed g s z x.uses
  free : ∃ ts rs, Backed g x.uses.meter.storage.val x.free ts rs
  behind : ∃ ts rs, Backed g x.uses.meter.storage.val x.behind ts rs

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {x : katlang_kernel.«structure».gain.Gains}

private theorem moved {u w : katlang_kernel.«structure».gain.Uses} {e y : «structure».gain.Evidence} {n : Nat}
    (h : Ready g s z u.meter.storage.val n w y)
    (good : ∃ ts rs, Backed g u.meter.storage.val e ts rs) :
    Indexed g s z w ∧ (∃ ts rs, Backed g w.meter.storage.val y ts rs) ∧
      ∃ ts rs, Backed g w.meter.storage.val e ts rs := by
  obtain ⟨ts,rs,mine,_⟩ := h.proof
  obtain ⟨us,qs,other⟩ := good
  exact ⟨h.uses,⟨ts,rs,mine⟩,us,qs,other.weaken h.paid⟩

private theorem ready {e : «structure».gain.Evidence} (h : Indexed g s z x.uses)
    (good : ∃ ts rs, Backed g x.uses.meter.storage.val e ts rs) :
    ∃ n, Ready g s z x.uses.meter.storage.val n x.uses e := by
  obtain ⟨ts,rs,mine⟩ := good
  exact ⟨_,h,le_rfl,ts,rs,mine,le_rfl⟩

/-- The evidence of an operation answers every question about stored bodies
and names. Only the recorded expressions and the storage limit matter. -/
theorem source_gained_evidence (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (limit : z.max_storage.val ≤ 16777216) :
    ∃ Fit, Settling g p s f z Fit := by
  refine ⟨Fit g s z,?_,fun x h needs ok => ?_,fun x h needs ok => ?_,fun x h => h.uses.clock.stops⟩
  · obtain ⟨m,apart,clock,zero⟩ := Clocked.apart z
    obtain ⟨e,one,good⟩ := Backed.new g
    obtain ⟨u,two,uses,same⟩ := Indexed.new g s clock
    have paid : Backed g u.meter.storage.val e [] [] := good.weaken (Nat.zero_le _)
    refine ⟨⟨e,e,u⟩,?_,uses,⟨[],[],paid⟩,[],[],paid⟩
    unfold katlang_kernel.«structure».gain.Gains.new
    rw [one,bind_ok,apart,bind_ok,two,bind_ok]
  · obtain ⟨n,start⟩ := ready h.uses h.free
    obtain ⟨⟨b,e,u⟩,run,last⟩ := finishes (start.settle v few limit false needs ok)
    obtain ⟨uses,mine,other⟩ := moved last h.behind
    exact ⟨b,e,u,run,uses,mine,other⟩
  · obtain ⟨n,start⟩ := ready h.uses h.behind
    obtain ⟨⟨b,e,u⟩,run,last⟩ := finishes (start.settle v few limit true needs ok)
    obtain ⟨uses,mine,other⟩ := moved last h.free
    exact ⟨b,e,u,run,uses,other,mine⟩

/-- A stopped walk cannot establish a fixed answer. It keeps its state. -/
theorem source_gained_stop (x : katlang_kernel.«structure».gain.Gains) (stopped : x.uses.meter.failure ≠ none)
    (site : graph.Instance) (word : graph.Name) (through : Option graph.Instance) :
    katlang_kernel.«structure».gain.Gains.settled x p s f site word through = .ok (false,x) := by
  unfold katlang_kernel.«structure».gain.Gains.settled katlang_kernel.«structure».gain.Gains.stopped
  rw [bind_ok]
  cases h : x.uses.meter.failure with
  | none => exact (stopped h).elim
  | some stop => rfl

end RustM4.Configured.SourceGaining
