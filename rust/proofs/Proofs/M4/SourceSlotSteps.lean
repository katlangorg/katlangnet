import Proofs.M4.SourceSlotStart
import Proofs.M4.SourceSlotFetch

/-! The structural reserve holds on every prefix of the observed
loader journey. A cache hit can charge the closure, but cannot add
structural positions. A completed unit only replaces its caller. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

variable {o : Origin} {l k b : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List Step} {r : Request} {u : graph.Unit}
  {s : modules.source.Source} {id : graph.Instance} {x : Step}

private theorem flagged {ps i} (prior : SlotRoom g i) (marks : SourceImage.Flags g ps h) :
    SlotRoom h i := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.mark edit)

private theorem paid {owner} (step : Direct l k owner u) :
    k.limits = l.limits ∧ k.state.requests = l.state.requests := by
  cases step <;> exact ⟨rfl,rfl⟩

private theorem cached_slots (prior : SlotRoom g (futureSlots l))
    (hit : Reuse l g n r u s id k h out) : SlotRoom h (futureSlots k) := by
  cases hit with
  | over => exact prior
  | paid _ amount receipt edit edge =>
    obtain ⟨_,rfl,_⟩ := receipt
    obtain ⟨lim,req⟩ := paid edge
    change k.limits = l.limits at lim
    change k.state.requests = l.state.requests at req
    have low := spare_after_charge 380 lim req (by omega)
    have rest : remaining k = remaining l := by simp only [remaining,lim,req]
    apply (prior.splice edit).less
    unfold futureSlots
    omega

private theorem closed_slots {errors before} (prior : SlotRoom g (futureSlots l))
    (receipt : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (step : Publication b r u s errors before k) : SlotRoom h (futureSlots k) := by
  obtain ⟨_,rfl,_⟩ := receipt
  cases step with
  | failed => exact prior.splice edit
  | saved _ _ add =>
    generalize r.context.owner = owner at add
    cases add <;> exact prior.splice edit

theorem SlotRoom.after (price : SlotPrice) (charge : AppendCharge)
    (prior : SlotRoom g (futureSlots l)) (cap : Capacity g (spare 380 l))
    (step : Effect o l g n units todo x k h out ids tasks) : SlotRoom h (futureSlots k) := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    have call := Loading.postponed tag run
    obtain ⟨_,_,marks,_⟩ := flag_write call
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    exact flagged prior marks
  | fresh _ _ fetch => exact prior.fetch price charge cap fetch
  | cached _ _ _ _ hit => exact cached_slots prior hit
  | closed _ receipt edit save => exact closed_slots prior receipt edit save

theorem Journey.slots (path : Journey 380 o l g n units tasks)
    (price : SlotPrice) (charge : AppendCharge) : SlotRoom g (futureSlots l) := by
  induction path with
  | beginAt first => exact SlotRoom.initial price charge first
  | @advance l _ _ _ _ _ w _ _ _ _ _ _ before _ _ _ _ _ change _ _ ih =>
    exact SlotRoom.after (l := {l with work := w}) price charge ih
      (before.work w).loaded.state.reserve.graph change

end RustM4.SourceAdmission.SourceBranches
