import Proofs.M4.DottedAdmissionAgenda

/-! Follow the actual validation loop. Fuel consists of the untouched
portion of the tour, the pending jobs and the final empty inspection. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open Structural ParentGraph

-- Resolve the model's overloaded expression notation to ordinary arithmetic here.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul


variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {root : Part}
  {st : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat}
  {v : Validation} {xs ps out : List Part} {jobs : List Job} {cost workLeft bytes : Nat}

def Done (g : graph.Graph) (st : admission.order.Order) (v : Validation) :=
  ∃ t, admission.validation.check_loop g st v = .ok (t,none) ∧ t.failure = none

theorem Done.before {g : graph.Graph} {u : Validation} (h : Done g st u)
    (eq : admission.validation.check_loop g st v = admission.validation.check_loop g st u) :
    Done g st v := by rw [Done,eq]; exact h

theorem walk (a : Ready z block s d root st keep R w) (all : Tour d [] [root] out)
    (tail : Reserve d xs ps out workLeft bytes) (flow : Plain.InFlow d root xs ps)
    (live : Live s.arena keep R v) (book : Book d root R v.visited xs)
    (stack : Stack v.todo jobs) (todo : Agenda s.arena keep root v.chains.slots.val jobs ps cost)
    (fuel : Fuel v.clock (1+workLeft+cost) (bytes+32*ps.length)) :
    Done s.arena st v := by
  generalize eq : 1 + workLeft + cost = n
  induction n using Nat.strong_induction_on generalizing v jobs ps xs cost workLeft bytes with
  | ind n ih =>
    have bound : 1 + workLeft + cost ≤ Usize.max := by
      have m : v.clock.max_work.val ≤ Usize.max := by
        simp only [Usize.max,Usize.numBits]
        exact Nat.le_sub_one_of_lt v.clock.max_work.hBounds
      have := fuel.work
      omega
    obtain ⟨b,t,paid,adv,_,yes⟩ := charged v.clock 1#usize
    have bill : Costs v.clock t 1 0 := spend paid
    have clear := bill.paid (fuel.weaken (by omega) (by omega))
    cases yes.mpr clear
    have active : Live s.arena keep R {v with clock := t} := live.advance adv clear (live.memo.grow adv)
    have left := bill (workLeft+cost) (bytes+32*ps.length) (fuel.weaken (by omega) (by omega))
    cases todo with
    | nil =>
      refine ⟨t,?_,clear⟩
      rw [admission.validation.check_loop]
      simp [live.calm,core.option.Option.is_none,paid,Stack.nil stack]
    | @more y path title names arcs jobs ps cost kids owner code tag seen size todo =>
      obtain ⟨u,pop,after⟩ := Stack.pop stack
      have room := todo.bound
      cases edge : arcs[y.index.val]? with
      | none =>
        have empty : suffixes arcs y.index = [] := by
          have low := List.getElem?_eq_none_iff.mp edge
          apply List.drop_eq_nil_of_le
          simpa using low
        rw [empty,List.nil_append] at tail flow
        have step := step_more (s := st) (z := {v with clock := t,todo := u})
          live.calm paid pop (next_end kids edge)
        apply Done.before _ step
        apply ih (1+workLeft+cost) (by omega) tail flow (active.todo u) book after todo _ rfl
        simp only [empty,List.nil_append,List.length_nil] at left
        exact left.weaken (by omega) le_rfl
      | some e =>
        have low := (List.getElem?_eq_some_iff.mp edge).choose
        have slot : y.index.val + 1 ≤ Usize.max := by omega
        have up : (core.num.Usize.saturating_add y.index 1#usize).val = y.index.val+1 := by
          rw [RustM3.add_val _ _ slot]
          rfl
        let next := {y with index := core.num.Usize.saturating_add y.index 1#usize}
        have rest : suffixes arcs y.index = e.part :: suffixes arcs next.index := by
          unfold suffixes
          rw [List.drop_eq_getElem?_toList_append,List.getElem?_map,edge]
          simp [next,up]
        have space : jobs.length + 1 < Usize.max := by
          rw [rest,List.length_cons] at bound
          omega
        obtain ⟨l,u',go,tasks,tag'⟩ := next_child (v := {v with clock := t,todo := u})
          kids owner tag edge after space
        have step := step_more (s := st) live.calm paid pop go
        have task := Agenda.enter (seen _ (List.mem_of_getElem? (below_get edge))) code tag'
          (Agenda.more (y := next) kids owner code tag seen size todo)
        rw [rest,List.cons_append] at tail flow
        rw [rest,List.length_cons] at eq
        rw [rest,List.cons_append,List.length_cons] at left
        apply Done.before _ step
        exact ih _ (by omega) tail flow (active.todo u') book tasks task
          (left.weaken (by omega) le_rfl) rfl
    | @enter q path title k label jobs ps cost seen code tag todo =>
      obtain ⟨u,pop,after⟩ := Stack.pop stack
      have room := todo.bound
      simp only [List.length_cons] at left
      have enterFuel : Fuel t 349 32 := left.weaken
        (le_trans (by decide : 349 ≤ 350) ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
        (by omega)
      obtain ⟨b,y,run,note,opened⟩ := opening (v := {v with clock := t,todo := u}) a seen code tag
        (active.todo u) after (by omega) enterFuel
      have step := step_enter live.calm paid pop run
      have spendHere : Costs t y.clock 349 32 := opened.cost
      have record := book_step note book
      apply Done.before _ step
      cases tail with
      | skip old tail =>
        have multi := flow.multiple old tail.walk all
        have hit := note.hit.mpr ⟨.inl multi,(book q).mpr ⟨old,.inl multi⟩⟩
        have book' : Book d root R y.visited xs := by
          intro r
          rw [record,List.mem_append,List.mem_singleton]
          constructor
          · rintro ⟨h|rfl,track⟩
            · exact ⟨h,track⟩
            exact ⟨old,track⟩
          exact fun h => ⟨.inl h.1,h.2⟩
        exact ih _ (by omega) tail flow.dropped opened.live book' (opened.old hit)
          (todo.grow opened.grown) (spendHere _ _ (left.weaken (by omega) (by omega))) rfl
      | enter fresh tail =>
        have yes : b = true := by
          cases b with
          | true => rfl
          | false => exact (fresh ((book q).mp (note.hit.mp rfl).2).1).elim
        subst b
        obtain ⟨jobs',cost',stack',agenda,limit⟩ := scheduled (v := {v with clock := t,todo := u})
          a seen todo opened
        have len : (destinations d q ++ ps).length = (d.children q).length + ps.length :=
          by simp [destinations]
        exact ih _ (by omega) tail flow.opened opened.live record stack' agenda
          (spendHere _ _ (left.weaken (by omega) (by rw [len]; omega))) rfl

theorem finish (a : Ready z block s d root st keep R w) (all : Tour d [] [root] out)
    (live : Live s.arena keep R v) (blank : ∀ q r, ¬Visited v.visited q r)
    (stack : Stack v.todo [.Enter ⟨root,0#usize,none,0#usize⟩])
    (fuel : Fuel v.clock (351 * links d out + out.length + 351) (32 * links d out + 32)) :
    Done s.arena st v := by
  obtain ⟨x,y,res,work',bytes'⟩ := reserve_for all
  have book : Book d root R v.visited [] := by simp [Book,blank]
  have todo : Agenda s.arena keep root v.chains.slots.val
      [.Enter ⟨root,0#usize,none,0#usize⟩] [root] (0+350) := .enter .root .nil .none .nil
  exact walk a all res (.first _ _) live book stack todo
    (fuel.weaken (by omega) (by simp only [List.length_cons,List.length_nil]; omega))

end RustM4.HostRules.DottedAdmission
