import Proofs.M4.SourceScheduledSettlementMarkers

/-! A round that changed a verdict offers every ordered body to the queue
again. Each offer uses a position that its waiting flag left free, so the
queue never outgrows its account, whichever of the three passes runs. A
round that cannot pay its charge ends the solver with a stopped meter. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter} {i : graph.Instance}

private theorem restored {α : Type} {v : Vec α} {k : Usize} {x : α}
    (read : v.val[k.val]? = some x) : RustM3.write v k x = v := by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact alloc.vec.Vec.ext _ _ (by rw [RustM3.write_val,List.set_getElem_self])

private theorem offered (valid : i.val < s.levels.val.length)
    (read : ∀ a ∈ q.entries.val, a.val < s.levels.val.length)
    (room : Schedule.Positions q ≤ Usize.max) :
    ∃ v w, Queue.schedule q s i = .ok {q with entries := v, waiting := w} ∧
      (∀ a ∈ v.val, a.val < s.levels.val.length) ∧
      v.val.length + w.val.count false = Schedule.Positions q := by
  unfold Schedule.Positions at room ⊢
  have placed : ∃ o, scope.Scopes.place s i = .ok o := by
    unfold scope.Scopes.place
    simp only [scope.Scopes.level,fetch,deref_val,List.getElem?_eq_getElem valid,bind_ok,lift]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨o,found⟩ := placed
  unfold Queue.schedule
  rw [found,bind_ok]
  cases o with
  | none => exact ⟨_,_,rfl,read,rfl⟩
  | some k =>
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        q.waiting.slice k = .ok (q.waiting.val[k.val]?,q.waiting.slice.set_opt k) :=
      RustM3.update _ _
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit]
    cases flag : q.waiting.val[k.val]? with
    | none =>
      simp only [RustM3.Slots.untouched]
      exact ⟨_,_,rfl,read,rfl⟩
    | some b =>
      cases b with
      | true =>
        have back : (⟨q.waiting.slice.set_opt k (some true)⟩ : Vec Bool) = q.waiting :=
          restored flag
        simp only [ite_true,back]
        exact ⟨_,_,rfl,read,rfl⟩
      | false =>
        obtain ⟨low,down⟩ := List.getElem?_eq_some_iff.mp flag
        have lowered : 0 < q.waiting.val.count false :=
          List.count_pos_iff.mpr (down ▸ List.getElem_mem low)
        obtain ⟨v,push,add⟩ := RustM2.push q.entries i (by omega)
        simp only [Bool.false_eq_true,ite_false,push,bind_ok]
        refine ⟨v,RustM3.write q.waiting k true,rfl,fun a mem => ?_,?_⟩
        · rw [add,List.mem_append,List.mem_singleton] at mem
          rcases mem with mem|rfl
          · exact read a mem
          · exact valid
        · rw [add,RustM3.write_val,List.count_set low,down]
          simp
          omega

/-- One offer keeps the state between two visits. -/
theorem Steady.schedule (h : Steady g z n q s l f m) (room : Schedule.Room q m)
    (listed : i ∈ s.order.val) :
    ∃ w, Queue.schedule q s i = .ok w ∧ Steady g z n w s l f m ∧ Schedule.Room w m ∧
      w.cursor = q.cursor := by
  have order : s.order = z.order := by rw [h.same]
  obtain ⟨v,w,run,read,places⟩ := offered (by rw [h.ground.levels]; exact h.ground.listed i listed)
    h.listeners.read (by have := room; unfold Schedule.Room at this; omega)
  refine ⟨_,run,{h with
    listeners := ⟨read,h.listeners.rows,h.listeners.keys,h.listeners.paid⟩
    enrolled := h.enrolled.schedule (by rw [← order]; exact listed) run},?_,rfl⟩
  unfold Schedule.Room at room ⊢
  rw [show Schedule.Positions {q with entries := v, waiting := w} = Schedule.Positions q from places]
  exact room

private theorem again (go : core.slice.iter.Iter graph.Instance → Queue → Result Queue)
    (step : ∀ it q, go it q = (do
      let (o,it') ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok q
      | some i =>
        let w ← Queue.schedule q s i
        go it' w)) : ∀ (xs : List graph.Instance) (it : core.slice.iter.Iter graph.Instance)
    (q : Queue), Rest it xs → (∀ i ∈ xs, i ∈ s.order.val) → Steady g z n q s l f m →
    Schedule.Room q m → ∃ w, go it q = .ok w ∧ Steady g z n w s l f m ∧ Schedule.Room w m ∧
      w.cursor = q.cursor := by
  intro xs
  induction xs with
  | nil =>
    intro it q rest _ h room
    exact ⟨q,by rw [step,exhausted rest,bind_ok]; rfl,h,room,rfl⟩
  | cons i xs ih =>
    intro it q rest all h room
    obtain ⟨it',get,rest'⟩ := RustM2.more rest
    obtain ⟨w,run,next,left,cursor⟩ := h.schedule room (all i List.mem_cons_self)
    obtain ⟨u,more,last,rest_,end_⟩ :=
      ih it' w rest' (fun a hit => all a (List.mem_cons_of_mem _ hit)) next left
    refine ⟨u,?_,last,rest_,end_.trans cursor⟩
    rw [step,get,bind_ok]
    simp only [uncurry_apply_pair,run,bind_ok]
    exact more

/-- The three passes of a round that offer every ordered body again. -/
theorem Steady.reschedule (h : Steady g z n q s l f m) (room : Schedule.Room q m)
    (go : core.slice.iter.Iter graph.Instance → Queue → Result Queue)
    (same : go = (fun it q => run_loop0_loop0 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop1 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q) ∨
      go = (fun it q => run_loop0_loop2 it s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads q)) :
    ∃ w, go ⟨alloc.vec.Vec.deref s.order,0⟩ q = .ok w ∧ Steady g z n w s l f m ∧
      Schedule.Room w m ∧ w.cursor = q.cursor := by
  refine again go ?_ s.order.val _ q (by simp [Rest]) (fun _ hit => hit) h room
  intro it q
  rcases same with rfl | rfl | rfl
  · exact run_loop0_loop0.eq_def ..
  · exact run_loop0_loop1.eq_def ..
  · exact run_loop0_loop2.eq_def ..

/-- A refused charge ends the solver after the run of its queue. -/
theorem refused_round {u : scope.Scopes} {k : Layers} {e : «structure».Facts} {w : Queue}
    {c b : budget.Meter} {count : Usize} (run : Queue.process q g s l f m = .ok (w,u,k,e,c))
    (charge : budget.Meter.spend c count = .ok (false,b)) :
    run_loop0 g s f l m count q = .ok (u,e,k,b) ∧ b.failure ≠ none := by
  constructor
  · rw [run_loop0.eq_def,run,bind_ok]
    simp only [uncurry_apply_pair,charge,bind_ok,Bool.false_eq_true,↓reduceIte]
  · rw [budget.Meter.spend] at charge
    obtain ⟨_,_,charge⟩ := returned charge
    obtain ⟨d,_,charge⟩ := returned charge
    have last := Result.ok_injective charge
    simp only [Prod.mk.injEq] at last
    intro clean
    rw [← last.2] at clean
    simp [clean] at last

end RustM4.Configured.SourceScheduledSettlement
