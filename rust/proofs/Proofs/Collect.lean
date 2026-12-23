import Proofs.CollectionLoop

/-! The original suspended collector reads its slice once. A failed item stays completed in its own cell. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def ReadRun (w : Invocation) (args : ArgsList) (r : evaluation.State) (s : EvalState)
    (m : RustAnswer) (address : Nat) : Prop :=
  ∃ (r' : evaluation.State) (t : EvalState),
    r'.events.val = r.events.val ++ visits .Demand w.zero args ∧
    Coherent w r'.publication t ∧
    completed t = (attempted w.zero args).map w.operand ∧
    match firstBad w.zero args with
    | some bad => ∃ a, m = .ok (.Err (.Arity a),r') ∧
        Blame w bad.expression.span 0 .Nested a ∧
        (demandNeedRecursive address).runState s = (.error w.innerFailure,t)
    | none => ∃ out, m = .ok (.Ok out,r') ∧
        (demandNeedRecursive address).runState s = (.ok (counted (value out)),t)

variable {w : Invocation} {s t : EvalState} {r : evaluation.State} {i : Nat} {xs : List Slot}
    {slice : Slice evaluation.Cell}

theorem materialized (out : Vec evaluation.Item)
    (h : (liveLoop xs (alloc.vec.Vec.new _)).runState s = (.ok (out.val.map item),t)) :
    (inspect i (.collector (xs.map Slot.address))).runState s =
      (.ok (counted (value (.List out))),t) := by
  have values : (NeedDemand.materialize demandNeedRecursive (xs.map Slot.address)).runState s =
      (.ok (counted (value (.List out))),t) := by
    rw [NeedDemand.materialize]
    change (liveLoop xs (alloc.vec.Vec.new _) >>= _).runState _ = _
    rw [bind_value h]
    rfl
  exact nested_ok values

theorem materialize_error
    (h : (liveLoop xs (alloc.vec.Vec.new _)).runState s = (.error w.innerFailure,t)) :
    (inspect i (.collector (xs.map Slot.address))).runState s = (.error w.innerFailure,t) := by
  have bad : (NeedDemand.materialize demandNeedRecursive (xs.map Slot.address)).runState s =
      (.error w.innerFailure,t) := bind_failure h (fun vs => pure (makeCollectionListResult vs))
  exact nested_error bad

theorem collect (start : Coherent w r.publication s) (supplied : Available w s xs)
    (zero : completed s = []) (same : slice.val = xs.map Slot.cell)
    (cell : s.needs[i]? = some { suspension := .collector (xs.map Slot.address) })
    (high : ∀ p ∈ xs, p.address < i)
    (bound : r.events.val.length + 2 * xs.length ≤ Usize.max) :
    ReadRun w (wants xs) r s (evaluation.collect w.head slice r) i := by
  have clear : completed (beginRead s i) = [] := by rw [(starting cell).completions,zero]; rfl
  have ready : Available w (beginRead s i) xs :=
    ⟨supplied.order,fun p mem =>
      (supplied.cells p mem).transport (untouched _ (Nat.ne_of_gt (high p mem))),
      fun _ _ => Quiet.initial clear _⟩
  have it : Rest ⟨slice,0⟩ (xs.map Slot.cell) := by rw [← same]; exact rest_start slice
  have loop : CollectorRun w xs r (beginRead s i) (alloc.vec.Vec.new _)
      (evaluation.collect w.head slice r) := by
    simpa [evaluation.collect,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      using collect_loop xs _ (alloc.vec.Vec.new evaluation.Item) it ready
        (r := r) (start.revise i _) bound (by rw [new_val,List.length_nil]; omega)
  obtain ⟨r',t,ev,post,done,after,run⟩ := loop
  have retained := after i _ high (started cell)
  have noExtra (out : Except KatLang.Error CountedResult) :
      completed (finishRead t i out) = (attempted w.zero (wants xs)).map w.operand := by
    have track : Tracks t (finishRead t i out) i [] := revision_trace _ retained rfl (.inl rfl)
    rw [track.completions,done,clear,List.nil_append,List.append_nil]
  cases h : firstBad w.zero (wants xs) with
  | none =>
    rw [h] at run
    obtain ⟨out,answer,live⟩ := run
    have calcOk := inspect_ok cell (materialized out live)
    refine ⟨r',_,ev,post.revise _ _,noExtra (.ok (counted (value (.List out)))),?_⟩
    rw [h]
    exact ⟨.List out,answer,calcOk⟩
  | some bad =>
    rw [h] at run
    obtain ⟨e,answer,blame,live⟩ := run
    have calcErr := inspect_error cell (materialize_error live)
    refine ⟨r',_,ev,post.revise _ _,noExtra (.error w.innerFailure),?_⟩
    rw [h]
    exact ⟨e,answer,blame,calcErr⟩

/-- The non-collecting continuation of evaluation.call. -/
def fixed (w : Invocation) (cell : evaluation.Cell) (r : evaluation.State) : RustAnswer := do
  let (result,state) ← evaluation.demand w.head cell r
  match result with
  | .Ok x => .ok (.Ok (.Single x),state)
  | .Err e => .ok (.Err e,state)

theorem one (p : Slot) (start : Coherent w r.publication s) (supplied : Stored w s p)
    (zero : completed s = []) (bound : r.events.val.length + 2 ≤ Usize.max) :
    ReadRun w (wants [p]) r s (w.fixed p.cell r) p.address := by
  by_cases ok : w.canRead p
  · obtain ⟨r',t,x,run,live,post,ev,tracks⟩ :=
      read_one supplied (Quiet.initial zero _) start bound ok
    have ⟨_,first,_,attempts⟩ := read_next p [] ok
    refine ⟨r',t,ev,post,?_,?_⟩
    · rw [tracks.completions,zero,attempts]
      simp [wants]
    · rw [first]
      exact ⟨.Single x,by simp [fixed,run],live⟩
  · obtain ⟨r',t,e,run,live,post,ev,tracks,blame⟩ :=
      read_bad supplied (Quiet.initial zero _) start bound ok
    have ⟨first,events,attempts⟩ := read_here p [] ok
    refine ⟨r',t,by rw [ev,events],post,?_,?_⟩
    · rw [tracks.completions,zero,attempts]; rfl
    · rw [first]
      exact ⟨e,by simp [fixed,run],blame,live⟩

end Execution.Invocation
end RustM2
