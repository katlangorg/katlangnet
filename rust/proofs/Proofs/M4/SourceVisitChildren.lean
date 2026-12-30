import Proofs.M4.SourceVisitEntry

/-! Child frames follow the unfiltered order even though the depth
argument uses the selected edges. At height zero a child can still
be pending. Use the actual final answer to exclude meter stops. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Part Arc Children)

def ChildVisit (g : graph.Graph) (d : Network) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (h : Nat) (f : Frame) : Prop :=
  ∀ {k label} {v : Validation} {rest t out},
    Coded v.chains.slots.val k f.path → Tagged g label f.title →
    Live g keep R v → Sound g d R keep h v →
    Stack v.todo (.Enter ⟨f.part,k,label,0#usize⟩ :: rest) → rest.length + h + 1 ≤ Usize.max →
    admission.validation.check_loop g s v = .ok (t,out) → t.failure = none →
    (∃ bad, out = some bad ∧ Fails g keep f bad) ∨
    ∃ z, Calm g d s keep R v z rest ∧ Passes g keep f

variable {g : graph.Graph} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {h : Nat} {v : Validation}
    {rest : List Job} {p : Path} {n : Option graph.Name} {t : Meter} {out : Option admission.Verdict}

theorem visit_running (run : admission.validation.check_loop g s v = .ok (t,out))
    (ok : t.failure = none) (stop : Halt g s v (fun _ => False)) : False := by
  obtain ⟨_,_,halt,_,failed⟩ := stop
  cases Result.ok_injective (halt.symm.trans run)
  obtain ⟨_,_,bad⟩ := failed ok
  exact bad

theorem visit_children {q : Part} {names : List graph.Name} {arcs : List Arc}
    (kids : Children g true q arcs) (owner : Owner g q names)
    (each : ∀ c ∈ below p names n arcs, ChildVisit g d s keep R h c)
    (size : arcs.length ≤ Usize.max) (room : rest.length + h + 2 ≤ Usize.max)
    {y : Point} (part : y.part = q)
    (code : Coded v.chains.slots.val y.context p) (tag : Tagged g y.label n)
    (low : y.index.val ≤ arcs.length) (live : Live g keep R v) (sound : Sound g d R keep h v)
    (stack : Stack v.todo (.More y :: rest))
    (run : admission.validation.check_loop g s v = .ok (t,out)) (ok : t.failure = none) :
    (∃ bad, out = some bad ∧ Earlier g keep ((below p names n arcs).drop y.index.val) bad) ∨
    ∃ z, Calm g d s keep R v z rest ∧
      ∀ c ∈ (below p names n arcs).drop y.index.val, Passes g keep c := by
  generalize gap : arcs.length - y.index.val = m
  induction m using Nat.strong_induction_on generalizing v y with
  | ind m loop =>
    subst part
    rcases advance_loop (s := s) (P := fun _ => False) live with stop|⟨clock,bill,ready⟩
    · exact (visit_running run ok stop).elim
    obtain ⟨jobs,pop,tail⟩ := Stack.pop stack
    cases edge : arcs[y.index.val]? with
    | none =>
      have last := List.getElem?_eq_none_iff.mp edge
      refine .inr ⟨{v with clock,todo := jobs},⟨step_more live.calm bill pop (next_end kids edge),
        ready.todo jobs,tail,⟨[],by simp⟩,fun _ _ hit => hit,fun _ _ hit => .inl hit⟩,?_⟩
      have total : (below p names n arcs).length = arcs.length := by simp [below]
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
    | some e =>
      have lt : y.index.val < arcs.length := (List.getElem?_eq_some_iff.mp edge).choose
      have there := below_get (p := p) (names := names) (n := n) edge
      obtain ⟨l,u,next,tasks,tag'⟩ := next_child (v := {v with clock,todo := jobs})
        kids owner tag edge tail (by omega)
      have go := step_more (s := s) live.calm bill pop next
      have index : (core.num.Usize.saturating_add y.index 1#usize).val = y.index.val + 1 := by
        have one : (1#usize : Usize).val = 1 := rfl
        rw [RustM3.add_val _ _ (by omega),one]
      let c : Frame := ⟨e.part,p,titled names n e.part y.index.val⟩
      have split' : (below p names n arcs).drop y.index.val =
          c :: (below p names n arcs).drop (y.index.val + 1) := by
        rw [List.drop_eq_getElem?_toList_append,there]
        rfl
      rw [split']
      rcases each c (List.mem_of_getElem? there) (v := {v with clock,todo := u})
        code tag' (ready.todo u) sound tasks (by simp only [List.length_cons]; omega)
        (go.symm.trans run) ok with ⟨bad,result,fail⟩|⟨z,calm,pass⟩
      · exact .inl ⟨bad,result,[],_,_,rfl,by simp,fail⟩
      have step : Calm g d s keep R v z (.More {y with
          index := core.num.Usize.saturating_add y.index 1#usize} :: rest) :=
        ⟨go.trans calm.run,calm.live,calm.stack,calm.grows,calm.kept,calm.learned⟩
      rcases loop (arcs.length - (y.index.val + 1)) (by omega) (v := z)
        (y := {y with index := core.num.Usize.saturating_add y.index 1#usize}) rfl
        (code.grow calm.grows) tag (by simp only [index]; omega) calm.live (step.sound sound)
        calm.stack (step.run.symm.trans run) (by simp only [index])
        with ⟨bad,result,before,b,after,eq,quiet,fail⟩|⟨x,more,all⟩
      · refine .inl ⟨bad,result,c::before,b,after,?_,?_,fail⟩
        · simp only [index] at eq
          rw [eq,List.cons_append]
        · intro a mem
          rcases List.mem_cons.mp mem with rfl|mem
          · exact pass
          · exact quiet a mem
      · refine .inr ⟨x,step.trans more,?_⟩
        simp only [index] at all
        intro a mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact pass
        · exact all a mem

end RustM4.SourceAdmission
