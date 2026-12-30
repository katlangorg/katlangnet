import Proofs.M4.SourceWalkContinuation
import Proofs.M4.SourceWaitingChild

/-! The source wrapper has one physical child, even when the child is
pending. The validator schedules it before resuming the wrapper at
index one. A clean return after resumption has no further error. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Children bare)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {z : Validation}
    {t : Meter} {out : Option admission.Verdict}

theorem Wrapper.child (facts : Wrapper g id v i acc) :
    Children g true (.Expr i) [bare (.Body id)] :=
  .expr (e := ⟨.Block id,none,none⟩) (xs := []) facts.node rfl

theorem Wrapper.judge (facts : Wrapper g id v i acc)
    {answer : admission.Verdict} (child : Judges g keep [⟨.Body id,[],none⟩] answer) :
    Judges g keep [⟨.Expr i,[],none⟩] answer :=
  .pass (.other (by simp)) (.expr facts.child) child

private theorem next_charge (live : Live g keep R z)
    (run : admission.validation.check_loop g s z = .ok (t,out)) (ok : t.failure = none) :
    ∃ m, budget.Meter.spend z.clock 1#usize = .ok (true,m) ∧
      Live g keep R {z with clock := m} := by
  rcases advance_loop (s := s) (P := fun _ => False) live with ⟨_,_,halt,_,failed⟩|ready
  · cases Result.ok_injective (halt.symm.trans run)
    obtain ⟨_,_,bad⟩ := failed ok
    contradiction
  exact ready

theorem wrapper_next (facts : Wrapper g id v i acc)
    (live : Live g keep R z) (stack : Stack z.todo [.More ⟨.Expr i,0#usize,none,0#usize⟩])
    (run : admission.validation.check_loop g s z = .ok (t,out)) (ok : t.failure = none) :
    ∃ y, admission.validation.check_loop g s y = .ok (t,out) ∧
      Live g keep R y ∧ Stack y.todo [.Enter ⟨.Body id,0#usize,none,0#usize⟩,
        .More ⟨.Expr i,0#usize,none,1#usize⟩] ∧
      y.chains = z.chains ∧ y.heads = z.heads ∧ y.visited = z.visited := by
  obtain ⟨clock,bill,ready⟩ := next_charge live run ok
  obtain ⟨jobs,pop,tail⟩ := Stack.pop stack
  let frame : HostRules.Point := ⟨.Expr i,0#usize,none,0#usize⟩
  let before := {z with clock,todo := jobs}
  obtain ⟨label,u,call,tasks,tag⟩ := next_child (v := before) (y := frame)
    (names := []) (e := bare (.Body id)) facts.child rfl .none rfl tail
    (by have := RustM2.room; simp; omega)
  have go := step_more (s := s) live.calm bill pop call
  change Tagged g label none at tag
  cases tag
  have one : core.num.Usize.saturating_add frame.index 1#usize = 1#usize :=
    UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp [frame]; omega)]; simp [frame])
  rw [one] at tasks
  exact ⟨_,go.symm.trans run,ready.todo u,tasks,rfl,rfl,rfl⟩

theorem wrapper_done (facts : Wrapper g id v i acc)
    (live : Live g keep R z) (stack : Stack z.todo [.More ⟨.Expr i,0#usize,none,1#usize⟩])
    (run : admission.validation.check_loop g s z = .ok (t,out)) (ok : t.failure = none) :
    out = none := by
  obtain ⟨clock,bill,_⟩ := next_charge live run ok
  obtain ⟨jobs,pop,tail⟩ := Stack.pop stack
  let frame : HostRules.Point := ⟨.Expr i,0#usize,none,1#usize⟩
  let before := {z with clock,todo := jobs}
  have go := step_more (s := s) live.calm bill pop
    (next_end (v := before) (y := frame) facts.child rfl)
  obtain ⟨b,last,paid,_⟩ := charged clock 1#usize
  have stop : admission.validation.check_loop g s before = .ok (last,none) := by
    rw [admission.validation.check_loop]
    cases b <;> simp [before,live.calm,core.option.Option.is_none,paid,Stack.nil tail]
  exact congrArg Prod.snd (Result.ok_injective (run.symm.trans (go.trans stop)))

end RustM4.SourceAdmission
