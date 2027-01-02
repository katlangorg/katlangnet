import Proofs.M4.HostMeter
import Proofs.M4.RootReturns
import Proofs.M4.Credit
import Proofs.M4.SourceScheduledSettlementCharges

/-! The preparation walk charges work alone. Changing storage replays
the same successful return even after a stop. A fresh storage refusal
has a stopped work witness at the same key cost. -/

namespace RustM4.Lifting.DemandWork

open Aeneas.Std katlang_kernel Access.Root
open katlang_kernel.rewrite.forward

variable {m t : budget.Meter} {b : Bool} {q : Usize}

theorem reprice (pay : budget.Meter.spend m q = .ok (b,t)) (x : Usize) :
    budget.Meter.spend {m with storage := x} q = .ok (b,{t with storage := x}) := by
  obtain ⟨_,_,_,_,_,_,_,_,failed,cancel⟩ := m
  cases failed <;> cases cancel <;>
    simp only [budget.Meter.spend,budget.Meter.stop,lift,bind_ok,core.option.Option.is_none,
      Option.isNone, Bool.false_eq_true, ↓reduceIte] at pay ⊢
  all_goals
    split_ifs at pay ⊢ <;> simp only [bind_ok] at pay ⊢ <;>
      cases Result.ok_injective pay <;> rfl

theorem allocation (call : budget.Meter.allocate m q = .ok (b,t)) :
    t = {m with storage := t.storage} ∨
    (m.failure = none ∧ t = {m with failure := some (.Storage m.max_storage)}) := by
  obtain ⟨_,_,_,_,_,_,_,_,failed,_⟩ := m
  cases failed <;>
    simp only [budget.Meter.allocate,budget.Meter.stop,core.option.Option.is_none,lift,bind_ok,
      Option.isNone, Bool.false_eq_true, ↓reduceIte] at call
  all_goals
    split_ifs at call <;> simp only [bind_ok] at call <;> cases Result.ok_injective call <;>
      first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩

def Fits (q : Usize) (m : budget.Meter) : Prop :=
  q.val = 0 ∨ (q.val ≤ m.work.val ∧ m.work.val ≤ m.max_work.val)

theorem fits (call : budget.Meter.spend m q = .ok (true,t)) : Fits q t := by
  by_cases zero : q.val = 0
  · exact .inl zero
  have large := Rounds.paid call (by omega)
  have spent := (Configured.SourceScheduledSettlement.spent call).2.2.2.2.1
  exact .inr ⟨by omega,by rw [large.fixed]; exact large.bounded⟩

theorem not_clean (call : budget.Meter.spend m q = .ok (false,t)) : t.failure ≠ none := by
  obtain ⟨_,_,pay,_,_,ok⟩ := HostRules.charged m q
  cases Result.ok_injective (pay.symm.trans call)
  exact fun clean => Bool.false_ne_true (ok.mpr clean)

private def Grows (m t : budget.Meter) : Prop :=
  t.failure = none → m.failure = none ∧ ∀ q, Fits q m → Fits q t

private theorem Grows.same : Grows m m := fun clean => ⟨clean,fun _ h => h⟩

private theorem Grows.trans {w} (a : Grows m t) (b : Grows t w) : Grows m w := by
  intro clean
  obtain ⟨mid,last⟩ := b clean
  obtain ⟨start,first⟩ := a mid
  exact ⟨start,fun q h => last q (first q h)⟩

private theorem unit (call : budget.Meter.spend m 1#usize = .ok (b,t)) : Grows m t := by
  intro clean
  cases b
  · exact (not_clean call clean).elim
  have rise := Rounds.paid call (by simp)
  refine ⟨(Configured.SourceScheduledSettlement.spent call).1,?_⟩
  rintro q (zero | ⟨paid,_⟩)
  · exact .inl zero
  exact .inr ⟨paid.trans rise.increases.le,by rw [rise.fixed]; exact rise.bounded⟩

private abbrev Replay (m : budget.Meter)
    (step : budget.Meter → Result (Option rewrite.Builder × budget.Meter))
    (run : Result (Option rewrite.Builder × budget.Meter)) :=
  Returns (fun p => Grows m p.2 ∧ ∀ x, step {m with storage := x} =
    .ok (p.1,{p.2 with storage := x})) run

private theorem walk (g r s i) : ∀ m b w,
    Replay m (fun u => Rewrites.sources_loop g r s i u b w) (Rewrites.sources_loop g r s i m b w) := by
  apply Rewrites.sources_loop.fixpoint_induct g r s i (motive := fun loop => ∀ m b w,
    Replay m (fun u => Rewrites.sources_loop g r s i u b w) (loop m b w))
  · frame_admissible
  intro loop ih m b w p run
  dsimp only at run ⊢
  obtain ⟨⟨o,w'⟩,next,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    dsimp only at run
    split at run <;> rename_i flag
    all_goals
      cases Result.ok_injective run
      refine ⟨Grows.same,fun x => ?_⟩
      rw [Rewrites.sources_loop.eq_def]
      simp only [next,bind_ok,uncurry_apply_pair,flag,Bool.false_eq_true,↓reduceIte]
  | some ptn =>
    obtain ⟨⟨ok,u⟩,pay,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have advance := unit pay
    have again (c : rewrite.Builder) (tail : loop u c w' = .ok p) :
        Grows m p.2 ∧ ∀ x, Rewrites.sources_loop g r s i {u with storage := x} c w' =
          .ok (p.1,{p.2 with storage := x}) :=
      ⟨advance.trans (ih _ _ _ _ tail).1,(ih _ _ _ _ tail).2⟩
    cases ok with
    | false =>
      obtain ⟨grow,repeatCall⟩ := again b run
      refine ⟨grow,fun x => ?_⟩
      rw [Rewrites.sources_loop.eq_def]
      simp only [next,bind_ok,uncurry_apply_pair,reprice pay,Bool.false_eq_true,↓reduceIte]
      exact repeatCall x
    | true =>
      simp only [↓reduceIte] at run
      cases kind : ptn.kind with
      | Bind a =>
        simp only [kind] at run
        obtain ⟨hit,find,run⟩ := returned run
        cases hit with
        | none =>
          cases Result.ok_injective run
          refine ⟨advance,fun x => ?_⟩
          rw [Rewrites.sources_loop.eq_def]
          simp only [next,bind_ok,uncurry_apply_pair,reprice pay,↓reduceIte,kind,find]
        | some a' =>
          obtain ⟨c,supply,run⟩ := returned run
          obtain ⟨grow,repeatCall⟩ := again c run
          refine ⟨grow,fun x => ?_⟩
          rw [Rewrites.sources_loop.eq_def]
          simp only [next,bind_ok,uncurry_apply_pair,reprice pay,↓reduceIte,kind,find,supply]
          exact repeatCall x
      | _ =>
        simp only [kind] at run
        obtain ⟨grow,repeatCall⟩ := again b run
        refine ⟨grow,fun x => ?_⟩
        rw [Rewrites.sources_loop.eq_def]
        simp only [next,bind_ok,uncurry_apply_pair,reprice pay,↓reduceIte,kind]
        exact repeatCall x

theorem sources {r g s i d o}
    (call : Rewrites.sources r g s i d m = .ok (o,t)) :
    (t.failure = none → ∀ q, Fits q m → Fits q t) ∧
    ∀ x, Rewrites.sources r g s i d {m with storage := x} = .ok (o,{t with storage := x}) := by
  unfold Rewrites.sources at call ⊢
  obtain ⟨b,make,call⟩ := returned call
  obtain ⟨w,start,call⟩ := returned call
  obtain ⟨grow,replay⟩ := walk g r s i m b w _ call
  refine ⟨fun clean => (grow clean).2,fun x => ?_⟩
  rw [make,bind_ok,start,bind_ok]
  exact replay x

theorem preimage (room : Fits q m) (bad : m.failure ≠ none) :
    ∃ a, budget.Meter.spend a q = .ok (false,m) := by
  let w := core.num.Usize.saturating_sub m.work q
  have low : q.val ≤ m.max_work.val - w.val := by
    unfold w
    rw [RustM3.sub_val]
    unfold Fits at room
    omega
  have back : core.num.Usize.saturating_add w q = m.work := by
    have exactWork : w.val + q.val = m.work.val := by
      unfold w
      rw [RustM3.sub_val]
      unfold Fits at room
      omega
    apply UScalar.eq_of_val_eq
    rw [RustM3.add_val _ _ (by rw [exactWork]; scalar_tac),exactWork]
  refine ⟨{m with work := w},?_⟩
  cases h : m.failure with
  | none => exact (bad h).elim
  | some why =>
    have fits : ¬ m.max_work.val - w.val < q.val := Nat.not_lt.mpr low
    cases c : m.cancel_at <;>
      simp [budget.Meter.spend,lift,RustM3.sub_val,fits,back,budget.Meter.stop]
    all_goals rw [← h,← c]

end RustM4.Lifting.DemandWork
