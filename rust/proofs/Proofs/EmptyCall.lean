import Proofs.Selection

/-! Empty supply is shared by nullary expressions and main calls whose spreads contributed no positions. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def outerFailure (w : Invocation) (n : Nat) := KatLang.Error.arityMismatch w.minimum n

def innerFailure (w : Invocation) := KatLang.Error.withContext w.frame (w.outerFailure 0)

def Blame (w : Invocation) (site : Span) (n : Nat) (level : evaluation.CallLevel) (a : evaluation.Arity) : Prop :=
  a.minimum.val = w.minimum ∧ a.actual.val = n ∧ a.site = site ∧ a.level = level

variable {w : Invocation} {s : EvalState} {r : evaluation.State} {slice : Slice evaluation.Cell}
    {site : Span} {level : evaluation.CallLevel}

theorem empty_run (empty : slice.val = []) (start : Coherent w r.publication s)
    (yes : w.zero = true) (room : r.events.val.length < Usize.max) (site : Span) (level : evaluation.CallLevel) :
    ∃ r' t, evaluation.empty_call w.head slice site level r = .ok (.Ok w.zeroItem,r') ∧
      r'.events.val = r.events.val ++ [.Body site.start] ∧ Coherent w r'.publication t ∧
      Extends s t ∧ (w.dispatch w.written []).runState s = (.ok (counted (item w.zeroItem)),t) := by
  obtain ⟨choice,run,h⟩ := select (f := _root_.id) (xs := []) empty yes site level
  obtain ⟨how,pub⟩ := on_empty yes h
  obtain ⟨t,access,ext,finalState⟩ := access_success yes start pub
  obtain ⟨v,pushV,eq⟩ := push _ (.Body site.start) room
  refine ⟨⟨r.publication.or (some w.zeroItem),v⟩,t,?_,eq,finalState,ext,empty_ok (w.direct s) access⟩
  cases choice with
  | Constant c =>
    change c = w.zeroItem at how
    subst c
    simp only [evaluation.empty_call,run,pushV,bind_ok]
    cases r.publication <;> rfl
  | Many cs =>
    have none : core.slice.Slice.is_empty cs = .ok true := by
      simp [core.slice.Slice.is_empty,Slice.length,how.1]
    simp only [evaluation.empty_call,run,pushV,none,bind_ok,how.2]
    cases r.publication <;> rfl
  | One c => exact how.elim

theorem empty_reject (empty : slice.val = []) (start : Coherent w r.publication s)
    (bad : w.zero = false) (site : Span) (level : evaluation.CallLevel) :
    ∃ a t, evaluation.empty_call w.head slice site level r = .ok (.Err (.Arity a),r) ∧
      Blame w site 0 level a ∧ Coherent w r.publication t ∧ Extends s t ∧
      (w.dispatch w.written []).runState s = (.error (w.outerFailure 0),t) := by
  obtain ⟨a,run,info⟩ := reject (f := _root_.id) (xs := []) empty bad site level
  exact ⟨a,_,by simp only [evaluation.empty_call,run,bind_ok],info,
    start.silent (silent_fresh s),(silent_fresh s).heap,
    empty_error (w.direct s) (access_reject bad start.aliases)⟩

def emptySlice : Slice evaluation.Cell :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty evaluation.Cell)

theorem slice_empty : emptySlice.val = [] := by rfl

theorem call_leaf (start : Coherent w r.publication s) (yes : w.zero = true)
    (bound : r.events.val.length < Usize.max) (site : Span) :
    ∃ r' t, evaluation.evaluate w.head (.Call site) r = .ok (.Ok w.zeroItem,r') ∧
      r'.events.val = r.events.val ++ [.Body site.start] ∧ Coherent w r'.publication t ∧
      Extends s t ∧ (w.dispatch w.written []).runState s = (.ok (counted (item w.zeroItem)),t) := by
  simpa only [evaluation.evaluate,lift,bind_ok,emptySlice] using empty_run slice_empty start yes bound site .Nested

theorem call_leaf_error (start : Coherent w r.publication s) (bad : w.zero = false) (site : Span) :
    ∃ a t, evaluation.evaluate w.head (.Call site) r = .ok (.Err (.Arity a),r) ∧
      Blame w site 0 .Nested a ∧ Coherent w r.publication t ∧ Extends s t ∧
      (w.dispatch w.written []).runState s = (.error (w.outerFailure 0),t) := by
  simpa only [evaluation.evaluate,lift,bind_ok,emptySlice] using empty_reject slice_empty start bad site .Nested

theorem direct_leaf (w : Invocation) (s : EvalState) :
    (w.supply []).runState s = (.ok [],s) := rfl

end Execution.Invocation
end RustM2
