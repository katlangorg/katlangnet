import Proofs.Spread

/-! One iteration of the extracted formation loop advances the live supply by zero or one cells. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def opening (w : Invocation) (a : syntax.Argument) :=
  if a.spread then visit .Spread w.zero a else []

def proceeds (w : Invocation) (a : syntax.Argument) : Prop := a.spread = true → success w.zero a

variable {w : Invocation} {s : EvalState} {r : evaluation.State} {a : syntax.Argument}
    {it j : Iter syntax.Argument} {v : Vec evaluation.Cell}

theorem opening_length (w : Invocation) (a : syntax.Argument) : (w.opening a).length ≤ 2 := by
  unfold opening
  split
  · exact visit_length _ _ _
  · simp

theorem form_step (mem : a ∈ w.app.arguments.val)
    (step : core.slice.iter.IteratorSliceIter.next it = .ok (some a,j))
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Usize.max)
    (capacity : v.val.length < Usize.max) (ok : w.proceeds a) :
    ∃ r' v' t slots,
      evaluation.form_loop it w.head r v = evaluation.form_loop j w.head r' v' ∧
      r'.events.val = r.events.val ++ w.opening a ∧ v'.val = v.val ++ slots.map Slot.cell ∧
      slots.map Slot.arg = (if contributes w.app.body.term a then [a] else []) ∧
      Coherent w r'.publication t ∧ Formed w s t slots ∧
      (w.writtenSlot (slotExpr w.text a)).runState s = (.ok (slots.map (Slot.sourced w)),t) := by
  cases explicit : a.spread with
  | false =>
    obtain ⟨c,susp⟩ := suspended mem
    let p := Slot.suspended a c s.needs.size
    obtain ⟨vs,pushed,eq⟩ := push v p.cell capacity
    let x := NeedSuspension.expression (w.operand a) w.caller []
    refine ⟨r,vs,allocate s x,[p],?_,?_,eq,?_,start.silent (silent_alloc s x),
      Formed.one (.refl s) (.ordinary a c _ mem explicit susp) rfl,?_⟩
    · rw [evaluation.form_loop,step]
      simp [susp,explicit]
      change (alloc.vec.Vec.push v p.cell >>= _ : Aeneas.Std.Result _) = _
      simp [pushed]
    · simp [opening,explicit]
    · simp [contributes,explicit,p,Slot.suspended]
    · simp only [slotExpr,explicit,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
        Slot.sourced,p,Slot.suspended]
      exact defer (as_operand mem) s
  | true =>
    obtain ⟨c,ev,r',t,x,susp,pushEv,run,trace,post,ext,calculated,size⟩ :=
      run_spread mem explicit start bound (ok explicit)
    have openNow := written_spread (as_operand mem) calculated
    have row : slotExpr w.text a = .sequenceSpread (w.operand a) := by
      simp [slotExpr,explicit,operand]
    rw [row,opening,ite_eq_left explicit,size]
    cases x with
    | Boolean b =>
      let p := Slot.ready a b t.needs.size
      obtain ⟨vs,pushed,eq⟩ := push v p.cell capacity
      let x := NeedSuspension.ready (counted (.bool b))
      refine ⟨r',vs,allocate t x,[p],?_,trace,eq,rfl,post.silent (silent_alloc t x),
        Formed.one ext (.opened a b _ explicit) rfl,?_⟩
      · rw [evaluation.form_loop,step]
        simp [susp,explicit,pushEv,run]
        change (alloc.vec.Vec.push v p.cell >>= _ : Aeneas.Std.Result _) = _
        simp [pushed]
      · simp only [List.map_cons,List.map_nil,Slot.sourced,p,Slot.ready,explicit,↓reduceIte]
        exact openNow
    | EmptySequence | EmptyList =>
      refine ⟨r',v,t,[],?_,trace,(List.append_nil _).symm,rfl,post,Formed.none w ext,openNow⟩
      rw [evaluation.form_loop,step]
      simp [susp,explicit,pushEv,run]

def spreads (args : ArgsList) := args.filter (·.spread)

theorem later_step (ok : w.proceeds a) (args : ArgsList) :
    firstBad w.zero (spreads (a::args)) = firstBad w.zero (spreads args) ∧
    visits .Spread w.zero (spreads (a::args)) =
      w.opening a ++ visits .Spread w.zero (spreads args) := by
  cases h : a.spread with
  | false => simp [spreads,h,opening]
  | true =>
    simp only [spreads,List.filter_cons,h,↓reduceIte,opening]
    exact ⟨bad_next (ok h) _,visits_next (ok h) _ _⟩

theorem fail_step (mem : a ∈ w.app.arguments.val)
    (step : core.slice.iter.IteratorSliceIter.next it = .ok (some a,j))
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Usize.max)
    (bad : ¬w.proceeds a) (v : Vec evaluation.Cell) (args : ArgsList) :
    firstBad w.zero (spreads (a::args)) = some a ∧
      ∃ r' t err, evaluation.form_loop it w.head r v = .ok (.Err (.Arity err),r') ∧
        r'.events.val = r.events.val ++ visits .Spread w.zero (spreads (a::args)) ∧
        Coherent w r'.publication t ∧ Extends s t ∧ Blame w a.expression.span 0 .Nested err ∧
        (w.supply ((a::args).map (slotExpr w.text))).runState s = (.error w.innerFailure,t) := by
  simp only [proceeds,not_imp] at bad
  obtain ⟨c,ev,t,err,suspended,pushed,run,trace,post,ext,blame,live⟩ :=
    failed_spread mem bad.1 start bound bad.2
  simp only [spreads,List.filter_cons,bad.1,↓reduceIte,visits_here bad.2,bad_here bad.2]
  refine ⟨trivial,{ r with events := ev },t,err,?_,trace,post,ext,blame,form_now _ live⟩
  rw [evaluation.form_loop,step]
  simp [suspended,bad.1,pushed,run]

end Execution.Invocation
end RustM2
