import Proofs.M4.SourceChildCharge

/-! Inspect the loader answer before reducing the structural
reserve. A refused request can leave the reserve intact. A parsed
but rejected response may spend text without publishing any slots. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List Step} {r : Request} {room : Room}
  {item : SourceImage.Resource}

private theorem rejected {s text v} (prior : SlotRoom g (futureSlots l + 301))
    (saved : Saved l g r room text s v) :
    SlotRoom g (futureSlots (missing (logged l text v))) := by
  change SlotRoom g (futureSlots (logged l text v))
  have := saved_slots saved
  exact prior.less (by omega)

private theorem replied {text} (price : SlotPrice) (charge : AppendCharge)
    (prior : SlotRoom g (futureSlots l + 301)) (cap : Capacity g (spare 380 l + 296))
    (step : Reply l g n r room text units todo k h out ids tasks) :
    SlotRoom h (futureSlots k) := by
  cases step with
  | length | aggregate => exact prior.less (Nat.le_add_right _ _)
  | invalid saved _ _ | deep saved _ _ _ _ => exact rejected prior saved
  | entered saved clean _ put _ _ _ _ eq =>
    rw [eq]
    exact (prior.append price charge cap saved clean put).mark put.tagged

theorem SlotRoom.fetch (price : SlotPrice) (charge : AppendCharge)
    (prior : SlotRoom g (futureSlots l)) (cap : Capacity g (spare 380 l))
    (step : Fetch l g n r item units todo k h out ids tasks) :
    SlotRoom h (futureSlots k) := by
  cases step with
  | depth | count | nested => exact prior
  | request _ room _ log answer =>
    rw [← sent_slots room log] at prior
    rw [← sent_cost room log 380] at cap
    generalize item.response = response at answer
    cases answer with
    | failed =>
      have old := prior.less (Nat.le_add_right _ _)
      exact ⟨old.cells,old.arms,old.links⟩
    | cancelled => exact prior.less (Nat.le_add_right _ _)
    | source reply => exact replied price charge prior cap reply

end RustM4.SourceAdmission.SourceBranches
