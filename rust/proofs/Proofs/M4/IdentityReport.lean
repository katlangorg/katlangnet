import Proofs.M4.IdentityInput
import Proofs.M4.FragmentDelivery

/-! Follow the concrete identity through the executable kernel.
The plan reads slot zero. Formation suspends the boolean and the
body demands that very cell once. -/

namespace RustM4.IdentityInput

open Aeneas.Std katlang_kernel RustM2

private def actual : syntax.Argument :=
  ⟨⟨.Literal (.Boolean true),⟨13#usize,17#usize⟩⟩,false⟩

private def cell : evaluation.Cell := ⟨13#usize,.Literal (.Boolean true)⟩

private def start : evaluation.State := ⟨none,alloc.vec.Vec.new _⟩

private theorem formed (p : elaboration.Procedure) :
    ∃ v, evaluation.form p (alloc.vec.Vec.deref app.arguments) start = .ok (.Ok v,start) ∧
      v.val = [cell] := by
  let s := alloc.vec.Vec.deref app.arguments
  have rest : Rest ⟨s,0⟩ [actual] := by simp [Rest,s,app,args,actual]
  obtain ⟨it,step,tail⟩ := more rest
  obtain ⟨v,put,held⟩ := push (alloc.vec.Vec.new _) cell (by simpa using Nat.lt_of_lt_of_le (by decide : 0 < 65536) room)
  refine ⟨v,?_,by simpa using held⟩
  have suspend : evaluation.suspend actual = .ok (.Ok cell.computation) := by
    simp [evaluation.suspend,evaluation.literal,actual,cell]
  change evaluation.form p s start = _
  simp only [evaluation.form,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok]
  rw [evaluation.form_loop,step]
  simp only [bind_ok,uncurry_apply_pair,suspend,show actual.spread = false from rfl,
    Bool.false_eq_true,↓reduceIte,
    show (⟨actual.expression.span.start,cell.computation⟩ : evaluation.Cell) = cell from rfl,put]
  rw [evaluation.form_loop,exhausted tail,bind_ok,uncurry_apply_pair]

private theorem entered {t : Text} {p : elaboration.Procedure} (ready : Elab.Ready t app p)
    {v : Vec evaluation.Cell} (held : v.val = [cell]) :
    evaluation.enter p (alloc.vec.Vec.deref v) app.site .Root = .ok (.Ok (.One cell)) := by
  have formals : patterns t app.parameters.val = [.bind (ident t ⟨3#usize,4#usize⟩) false] := by
    simp [patterns,app,ps]
  have atZero : p.body = .Parameter 0#usize := by
    have read := ready.body
    cases b : p.body with
    | Constant => simp [Elab.Body,b,app] at read
    | Parameter i =>
      have lt : i.val < 1 := by
        simp only [b,app,Elab.Body] at read
        rw [read.2]
        have := List.idxOf_lt_length_iff.mpr read.1
        simpa [names,ps] using this
      rw [show i = 0#usize from eqval.mpr (by simp; omega)]
  have check := (supply_binding p _ (alloc.vec.Vec.deref v) app.site .Root
    ready.kinds ready.valid (by
      intro i eq
      rw [atZero] at eq
      cases elaboration.Body.Parameter.inj eq
      rw [formals]
      exact Nat.zero_lt_one)).2
  rw [deref_val,held,formals,ite_eq_left (by rfl)] at check
  obtain ⟨choice,entry,same⟩ := check
  rw [atZero] at same
  obtain ⟨src,atCell,chosen⟩ := same
  have actual : src = .cell cell := Option.some.inj atCell.symm
  subst src
  cases choice <;> simp [selected] at chosen
  simpa [chosen] using entry

theorem execution {t : Text} {p : elaboration.Procedure} (ready : Elab.Ready t app p) :
    ∃ r, evaluation.execute (.Call p app.site app.arguments) = .ok (.Ok r) ∧
      r.answer = .Value (.Single (.Boolean true)) 1#usize ∧
      r.state.events.val = [.Body 10#usize,.Demand 13#usize] := by
  obtain ⟨v,form,held⟩ := formed p
  have enter := entered ready held
  obtain ⟨b,body,events⟩ := push start.events (.Body app.site.start) (by
    have := room; simp [start]; omega)
  obtain ⟨d,demand,more⟩ := push b (.Demand cell.identity) (by
    have := room; simp [events,start]; omega)
  have nonempty : alloc.vec.Vec.is_empty v = .ok false := by simp [alloc.vec.Vec.is_empty,held]
  have take : evaluation.demand p cell {start with events := b} =
      .ok (.Ok (.Boolean true),{start with events := d}) := by
    simp only [cell] at demand
    simp only [evaluation.demand,cell,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
    simp only [demand,bind_ok,evaluation.evaluate]
  have init : evaluation.State.empty = .ok start := rfl
  simp only [evaluation.execute,init,evaluation.call,form,nonempty,enter,body,take,
    bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl,rfl,by simp [more,events,cell,start,app]⟩

end RustM4.IdentityInput
