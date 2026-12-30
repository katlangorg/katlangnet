import Proofs.M4.HostQueue

/-! Follow a returned stack run with an explicit decreasing work
bound. An early semantic refusal returns the current meter. A cache
hit, an opened key and each child inspection all pay a loop step. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

theorem Owed.safe {t : Meter} {out}
    (due : Owed plan v rank)
    (call : admission.validation.check_loop g s v = .ok (t,out)) :
    t.failure = none := by
  induction rank using Nat.strong_induction_on generalizing v with
  | ind rank ih =>
    obtain ⟨jobs,ps,n,live,stack,queue,funds⟩ := due
    obtain ⟨room,lim,bound⟩ := funds.available
    obtain ⟨b,w,paid,adv,_,yes⟩ := charged v.clock 1#usize
    have bill : Pays v.clock w 1 0 := spend paid
    have clear := bill.finish (room.smaller (by omega) le_rfl)
    cases yes.mpr clear
    have active : Live g keep R {v with clock := w} := live.advance adv clear (live.memo.grow adv)
    have less : rank - 1 < rank := by omega
    cases queue with
    | nil =>
      rw [admission.validation.check_loop] at call
      simp only [live.calm,core.option.Option.is_none,paid,Stack.nil stack,bind_ok,
        uncurry_apply_pair,Option.isNone_none,↓reduceIte] at call
      cases Result.ok_injective call
      exact clear
    | @entry q path title k label jobs ps n seen code tag queue =>
      obtain ⟨u,pop,after⟩ := Stack.pop stack
      have count := queue.bound
      obtain ⟨z,run,next⟩ := plan.enter_cost (v := {v with clock := w,todo := u})
        seen code tag (active.todo u) after
        (by omega) (funds.tick bill u)
      rw [step_enter live.calm paid pop run] at call
      rcases next.continueAt queue seen with ⟨safe,refused⟩|remaining
      · obtain ⟨bad,err⟩ := Option.ne_none_iff_exists'.mp refused
        rw [admission.validation.check_loop] at call
        simp only [err,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,
          ↓reduceIte] at call
        cases Result.ok_injective call
        exact safe
      exact ih _ less remaining call
    | @next y path title localNames arcs jobs ps n kids owner code tag seen size queue =>
      obtain ⟨u,pop,after⟩ := Stack.pop stack
      have count := queue.bound
      cases edge : arcs[y.index.val]? with
      | none =>
        have empty : pending arcs y.index = [] := by
          have low := List.getElem?_eq_none_iff.mp edge
          apply List.drop_eq_nil_of_le
          simpa using low
        rw [empty,List.nil_append,List.length_nil,Nat.zero_mul,Nat.add_zero] at funds
        have step := step_more (s := s) (z := {v with clock := w,todo := u})
          live.calm paid pop (next_end kids edge)
        rw [step] at call
        exact ih _ less ⟨_,_,_,active.todo u,after,queue,funds.tick bill u⟩ call
      | some e =>
        have low := (List.getElem?_eq_some_iff.mp edge).choose
        have up : (core.num.Usize.saturating_add y.index 1#usize).val = y.index.val+1 :=
          RustM3.add_val _ _ (by simp; omega)
        let next := {y with index := core.num.Usize.saturating_add y.index 1#usize}
        have rest : pending arcs y.index = e.part :: pending arcs next.index := by
          unfold pending
          rw [List.drop_eq_getElem?_toList_append,List.getElem?_map,edge]
          simp [next,up]
        have space : jobs.length + 1 < Usize.max := by
          rw [rest,List.length_cons,Nat.succ_mul] at bound
          omega
        obtain ⟨l,u',go,tasks,tag'⟩ := next_child (v := {v with clock := w,todo := u})
          kids owner tag edge after space
        rw [step_more live.calm paid pop go] at call
        have task := Queue.entry (seen _ (List.mem_of_getElem? (below_get edge))) code tag'
          (Queue.next (y := next) kids owner code tag seen size queue)
        rw [rest,List.cons_append,List.length_cons,Nat.succ_mul] at funds
        refine ih _ less ⟨_,_,_,active.todo u',tasks,task,(funds.tick bill u').weaken ?_⟩ call
        omega

end RustM4.HostRules.Allowance
