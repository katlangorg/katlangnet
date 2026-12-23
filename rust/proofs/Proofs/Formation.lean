import Proofs.FormationStep

/-! Supply formation is total and stops exactly at the first failing explicit spread. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def supplyArgs (w : Invocation) (args : ArgsList) := args.filter (contributes w.app.body.term)

def FormRun (w : Invocation) (args : ArgsList) (r : evaluation.State) (s : EvalState)
    (prior : List evaluation.Cell)
    (m : Aeneas.Std.Result (core.result.Result (Vec evaluation.Cell) evaluation.Fault × evaluation.State)) : Prop :=
  ∃ r' t, r'.events.val = r.events.val ++ visits .Spread w.zero (spreads args) ∧
    Coherent w r'.publication t ∧
    match firstBad w.zero (spreads args) with
    | some bad => ∃ a, m = .ok (.Err (.Arity a),r') ∧
        Blame w bad.expression.span 0 .Nested a ∧ Extends s t ∧
        (w.supply (args.map (slotExpr w.text))).runState s = (.error w.innerFailure,t)
    | none => ∃ slots cells, m = .ok (.Ok cells,r') ∧
        cells.val = prior ++ slots.map Slot.cell ∧ slots.map Slot.arg = w.supplyArgs args ∧
        Formed w s t slots ∧
        (w.supply (args.map (slotExpr w.text))).runState s =
          (.ok (slots.map (Slot.sourced w)),t)

variable {w : Invocation} {s : EvalState} {r : evaluation.State}

theorem form_loop (args : ArgsList)
    (it : Iter syntax.Argument) (v : Vec evaluation.Cell)
    (rest : Rest it args) (written : ∀ a ∈ args, a ∈ w.app.arguments.val)
    (start : Coherent w r.publication s)
    (bound : r.events.val.length + 2 * args.length ≤ Usize.max)
    (capacity : v.val.length + args.length ≤ Usize.max) :
    FormRun w args r s v.val (evaluation.form_loop it w.head r v) := by
  induction args generalizing it v r s with
  | nil =>
    refine ⟨r,s,by simp [spreads],start,?_⟩
    simp only [spreads,List.filter_nil,none_bad]
    refine ⟨[],v,?_,by simp,rfl,Formed.none w (.refl s),w.direct_leaf s⟩
    rw [evaluation.form_loop,exhausted rest]
    simp
  | cons a args ih =>
    obtain ⟨j,step,hj⟩ := more rest
    have mem := written a (.head _)
    rw [List.length_cons] at bound capacity
    by_cases ok : w.proceeds a
    · obtain ⟨r',v',t,ps,run,trace,eq,consumes,post,formed,head⟩ :=
        form_step mem step start (by omega) (v := v) (by omega) ok
      have lim := w.opening_length a
      have amount : ps.length ≤ 1 := by
        rw [← List.length_map (f := Slot.arg),consumes]
        split <;> simp
      obtain ⟨r'',u,later,finish,tail⟩ :=
        ih j v' hj (fun b h => written b (.tail a h)) post
          (by rw [trace,List.length_append]; omega)
          (by rw [eq,List.length_append,List.length_map]; omega)
      have ⟨first,events⟩ := later_step ok args
      refine ⟨r'',u,by rw [events,later,trace,List.append_assoc],finish,?_⟩
      rw [first,run]
      cases hb : firstBad w.zero (spreads args) with
      | some bad =>
        rw [hb] at tail
        obtain ⟨e,execution,blame,ext,h⟩ := tail
        exact ⟨e,execution,blame,formed.ext.trans ext,form_later head h⟩
      | none =>
        rw [hb] at tail
        obtain ⟨qs,out,execution,slots,positions,next,h⟩ := tail
        refine ⟨ps++qs,out,execution,?_,?_,formed.join next,?_⟩
        · rw [slots,eq,List.map_append,List.append_assoc]
        · rw [List.map_append,consumes,positions,supplyArgs,supplyArgs,List.filter_cons]
          split <;> rfl
        · rw [List.map_append,List.map_cons]
          exact form_cons head h
    · obtain ⟨first,r',t,e,execution,trace,post,ext,blame,h⟩ :=
        fail_step mem step start (by omega) ok v args
      refine ⟨r',t,trace,post,?_⟩
      rw [first]
      exact ⟨e,execution,blame,ext,h⟩

theorem formation (w : Invocation) :
    FormRun w w.app.arguments.val Execution.fresh .empty []
      (evaluation.form w.head (alloc.vec.Vec.deref w.app.arguments) Execution.fresh) := by
  let slice := alloc.vec.Vec.deref w.app.arguments
  have rest : Rest ⟨slice,0⟩ w.app.arguments.val := by simp [Rest,slice]
  have size := w.ready.source.size
  have limit := room
  have proof := form_loop w.app.arguments.val _ (alloc.vec.Vec.new evaluation.Cell) rest
    (fun _ x => x) (w := w) (r := Execution.fresh) w.initial
    (by simp [Execution.fresh]; omega) (by simp)
  simpa [evaluation.form,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    slice] using proof

end Execution.Invocation
end RustM2
