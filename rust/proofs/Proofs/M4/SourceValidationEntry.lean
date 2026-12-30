import Proofs.M4.SourceRegionTrace
import Proofs.M4.SourceSelection
import Proofs.M4.SourceLoopCharges

/-! Recover the actual validator entry and exit without a host table.
A non-limit verdict excludes both a failed final meter and a failure
during region construction, even when some bodies were skipped. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel Structural ParentGraph HostRules

structure Entered (g : graph.Graph) (s : admission.order.Order) (root : Part)
    (keep : graph.Instance → Bool) (state : Validation) : Prop where
  build : ∃ policy clock, budget.Policy.standard = .ok policy ∧
    budget.Meter.new g policy = .ok clock ∧ InitialMeter g clock ∧
    admission.regions.Regions.new g s clock = .ok (state.regions,state.clock) ∧
    Advances clock state.clock
  live : Live g keep state.regions state
  unseen : ∀ q k, ¬Visited state.visited q k
  stack : Stack state.todo [.Enter ⟨root,0#usize,none,0#usize⟩]

variable {g : graph.Graph} {s : admission.order.Order} {root : Part} {v : admission.Verdict}

theorem validator_outcome (keep : graph.Instance → Bool)
    (reads : ∀ q ∈ s.after.val, ∃ es, Children g true q es ∧ es.length ≤ Usize.max)
    (check : admission.validation.check g s root = .ok v) :
    (∃ state t out, Entered g s root keep state ∧
      admission.validation.check_loop g s state = .ok (t,out) ∧
      t.failure = none ∧ out.getD .Admitted = v) ∨
    ∃ why, v = .Limit why ∧ (AliasCharges g s → Measured g s root v) := by
  obtain ⟨policy,clock,standard,init,initial⟩ := Cost.standard g
  rw [admission.validation.check,standard,bind_ok,init,bind_ok] at check
  obtain ⟨c,make,check⟩ := returned check
  obtain ⟨⟨R,m⟩,built,check⟩ := returned check
  have adv := regions reads built
  have paid := adv.charge (.start initial)
  obtain ⟨c',made,memo,unseen⟩ := Memo.fresh m
  cases Result.ok_injective (make.symm.trans made)
  obtain ⟨ch,chains,contexts,slots,aligned,len,empty⟩ := blank
  obtain ⟨h,heads,kept⟩ := Kept.fresh g
  obtain ⟨a,start,zero⟩ := Stack.fresh Job
  obtain ⟨b,push,tasks⟩ := Stack.push zero (.Enter ⟨root,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  simp only [uncurry_apply_pair,chains,heads,start,push,bind_ok] at check
  obtain ⟨⟨t,out⟩,loop,check⟩ := returned check
  let z : Validation := ⟨c,R,ch,h,m,none,b⟩
  have run : admission.validation.check_loop g s z = .ok (t,out) := loop
  cases flag : t.failure
  case some reason =>
    simp only [uncurry_apply_pair,flag] at check
    cases Result.ok_injective check
    refine .inr ⟨reason,rfl,?_⟩
    intro bills
    have final := (loop_charge bills z (t,out) run).charge paid
    exact ⟨policy,clock,c,R,m,ch,h,a,b,t,out,standard,init,make,built,chains,heads,start,push,
      run,initial,paid,final,by simp [answer,flag],fun _ => by simp [flag]⟩
  have last : t.failure = none ∧ out.getD .Admitted = v := by
    refine ⟨flag,?_⟩
    cases out <;> simp only [uncurry_apply_pair,flag] at check <;> exact Result.ok_injective check
  have clear : m.failure = none := by
    by_contra stop
    obtain ⟨w,err,halt,_,impossible⟩ := exhausted_loop (P := fun _ => False)
      (v := z) (s := s) paid stop
    cases Result.ok_injective (run.symm.trans halt)
    obtain ⟨_,_,absurd⟩ := impossible last.1
    exact absurd
  have known : Known g keep ch.slots.val ch.known [] := by
    refine ⟨⟨aligned,?_,by simp,?_⟩,by simp⟩
    · simp [len]
    intro i k u
    constructor
    · intro hit
      exact (empty i k hit).elim
    simp
  have live : Live g keep z.regions z :=
    ⟨contexts,by simp [z,slots],⟨[],known,by simp⟩,⟨[],kept⟩,memo,rfl,rfl,clear,paid⟩
  exact .inl ⟨z,t,out,⟨⟨policy,clock,standard,init,initial,built,adv⟩,live,unseen,tasks⟩,run,last⟩

theorem validator_entry (keep : graph.Instance → Bool)
    (reads : ∀ q ∈ s.after.val, ∃ es, Children g true q es ∧ es.length ≤ Usize.max)
    (check : admission.validation.check g s root = .ok v)
    (ok : ∀ reason, v ≠ .Limit reason) :
    ∃ state t out, Entered g s root keep state ∧
      admission.validation.check_loop g s state = .ok (t,out) ∧
      t.failure = none ∧ out.getD .Admitted = v := by
  rcases validator_outcome keep reads check with live|⟨why,stop,_⟩
  · exact live
  exact False.elim (ok why stop)

end RustM4.SourceAdmission.SourceMeter
