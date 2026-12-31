import Proofs.M4.SourceCollectionRegions
import Proofs.M4.SourceValidationEntry
import Proofs.M4.HostValidation

/-! Enter the production walk on a live clock. A failed clock from
the region pass instead makes the first loop test terminal. No
successful verdict or global availability is needed for either path. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural ParentGraph HostRules SourceAdmission

def Runs (g : graph.Graph) (s : admission.order.Order) (root : Part) : Prop :=
  ∃ keep, ∀ v, SourceMeter.Entered g s root keep v →
    ∃ result, admission.validation.check_loop g s v = .ok result

theorem validate_entered {g : graph.Graph} {s : admission.order.Order} {root : Part}
    (tables : ∀ clock, Account g clock →
      ∃ r m, admission.regions.Regions.new g s clock = .ok (r,m) ∧ Advances clock m)
    (walk : Runs g s root) :
    ∃ v, admission.validation.check g s root = .ok v := by
  obtain ⟨keep,run⟩ := walk
  obtain ⟨policy,clock,standard,init,initial⟩ := Cost.standard g
  obtain ⟨r,m,regions,billed⟩ := tables clock (.start initial)
  have paid : Account g m := billed.charge (.start initial)
  obtain ⟨c,makeMemo,memo,unseen⟩ := Memo.fresh m
  obtain ⟨ch,make,contexts,slots,aligned,len,blank'⟩ := blank
  obtain ⟨h,new,kept⟩ := Kept.fresh g
  obtain ⟨a,start,empty⟩ := Stack.fresh Job
  obtain ⟨b,push,tasks⟩ := Stack.push empty (.Enter ⟨root,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  let z : Validation := ⟨c,r,ch,h,m,none,b⟩
  have loop : ∃ result, admission.validation.check_loop g s z = .ok result := by
    by_cases clear : m.failure = none
    case neg =>
      obtain ⟨t,out,step,_⟩ := exhausted_loop (s := s) (v := z) (P := fun _ => False) paid clear
      exact ⟨(t,out),step⟩
    have known : Known g keep ch.slots.val ch.known [] := by
      refine ⟨⟨aligned,?_,by simp,?_⟩,by simp⟩
      · simp [len]
      intro i k u
      constructor
      · intro hit
        exact (blank' i k hit).elim
      simp
    have live : Live g keep r z :=
      ⟨contexts,by simp [z,slots],⟨[],known,by simp⟩,⟨[],kept⟩,memo,rfl,rfl,clear,paid⟩
    exact run z ⟨⟨policy,clock,standard,init,initial,regions,billed⟩,live,unseen,tasks⟩
  obtain ⟨⟨t,out⟩,go⟩ := loop
  unfold admission.validation.check
  simp only [standard,init,makeMemo,regions,make,new,start,push,bind_ok,uncurry_apply_pair]
  change admission.validation.check_loop g s ⟨c,r,ch,h,m,none,b⟩ = _ at go
  rw [go,bind_ok]
  simp only [uncurry_apply_pair]
  cases t.failure <;> cases out <;> exact ⟨_,rfl⟩

end RustM4.Configured.Schedule
