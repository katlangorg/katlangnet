import Proofs.Collect

/-! Run the selected continuation against the jointly indexed supply, after the outer body entry. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

open Aeneas.Std

def requested (w : Invocation) (xs : List Slot) := requests w.text w.app (xs.map Slot.arg)

def dispatchSlots (w : Invocation) (xs : List Slot) :=
  w.dispatch w.written (xs.map (Slot.sourced w))

/-- The gate accepted this call. The expected demands and first error
are read from the signature and the written actuals by requests. -/
def Applied (w : Invocation) (xs : List Slot) (events : List evaluation.Event) (s : EvalState)
    (m : RustAnswer) : Prop :=
  let args := w.requested xs
  ∃ (r : evaluation.State) (t : EvalState),
    r.events.val = events ++ visits .Demand w.zero args ∧
    Coherent w r.publication t ∧
    completed t = (attempted w.zero args).map w.operand ∧
    match firstBad w.zero args with
    | some bad => ∃ a, m = .ok (.Err (.Arity a),r) ∧
        Blame w bad.expression.span 0 .Nested a ∧
        (w.dispatchSlots xs).runState s = (.error w.innerFailure,t)
    | none => ∃ out, m = .ok (.Ok out,r) ∧
        (w.dispatchSlots xs).runState s = (.ok (counted (value out)),t)

variable {w : Invocation} {s t : EvalState} {r : evaluation.State} {ctx : EvalCtx}
    {xs : List Slot} {n : Span} {src : NeedSource Slot} {m : RustAnswer}

theorem requested_at (body : w.app.body.term = .Reference n) (atName : w.AtName xs n src) :
    w.requested xs = wants src.items := by
  have pos := (atName.map Slot.arg).2
  rw [requested,requests,body]
  unfold ns ps at pos
  simp only [pos]
  cases src <;> simp [NeedSource.items,NeedSource.map,wants]

theorem requested_empty (w : Invocation) : w.requested [] = [] := by
  rw [requested,requests]
  cases w.app.body.term with
  | Reference n =>
    simp only [List.map_nil,needLevelSources,List.getElem?_map]
    cases (List.range (patterns w.text w.app.parameters.val).length)[
        (names w.text w.app.parameters.val).idxOf (ident w.text n)]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some,needSourceAt]
      split <;> simp [NeedSource.items]
  | _ => rfl

theorem dispatch_ok (ne : xs ≠ []) (v : KatLang.Result)
    (h : (w.invoke (xs.map Slot.address)).runState s = (.ok (v,1),t)) :
    (w.dispatchSlots xs).runState s = (.ok (counted v),t) := by
  apply nonempty_ok (by simp [ne])
  rw [List.map_map]
  exact h

theorem dispatch_err (ne : xs ≠ [])
    (h : (w.invoke (xs.map Slot.address)).runState s = (.error w.innerFailure,t)) :
    (w.dispatchSlots xs).runState s = (.error w.innerFailure,t) := by
  apply nonempty_error (by simp [ne])
  rw [List.map_map]
  exact h

theorem transport (ne : xs ≠ []) (body : w.app.body.term = .Reference n)
    (atName : w.AtName xs n src) (entry : Entered w (xs.map Slot.address) s t ctx)
    (reads : ∀ i, Installs s t i (src.map Slot.address) → ReadRun w (wants src.items) r t m i) :
    Applied w xs r.events.val s m := by
  obtain ⟨i,installed,success,failure⟩ :=
    entry.source _ atName.1 _ (atName.map Slot.address).2
  obtain ⟨r',u,ev,post,done,h⟩ := reads i installed
  simp only [Applied,requested_at body atName]
  refine ⟨r',u,ev,post,done,?_⟩
  cases bad : firstBad w.zero (wants src.items) with
  | none =>
    rw [bad] at h
    obtain ⟨v,run,live⟩ := h
    refine ⟨v,run,dispatch_ok ne _ (entry.finish _ _ ?_)⟩
    rw [Invocation.body,body]
    exact success _ _ live
  | some arg =>
    rw [bad] at h
    obtain ⟨e,run,blame,live⟩ := h
    have err := failure _ _ live
    refine ⟨e,run,blame,dispatch_err ne ?_⟩
    apply entry.fail w.innerFailure
    rw [Invocation.body,body]; exact err

/-- Case split in the success arm of the extracted call, with the
computation for the fixed case named in Collect.lean. -/
def continuation (w : Invocation) (r : evaluation.State) : evaluation.Selection → RustAnswer
  | .Constant x => .ok (.Ok (.Single x),r)
  | .One p => w.fixed p r
  | .Many cells => evaluation.collect w.head cells r

theorem accepted {choice : evaluation.Selection} (ne : xs ≠ [])
    (gate : needAcceptsCardinality w.ps xs.length = true)
    (pick : Choice w xs Slot.cell choice)
    (start : Coherent w r.publication s) (original : Formed w .empty s xs)
    (bound : r.events.val.length + 2 * xs.length ≤ Usize.max) :
    Applied w xs r.events.val s (w.continuation r choice) := by
  obtain ⟨t,ctx,entry⟩ :=
    enter (w := w) (cells := xs.map Slot.address) (by rwa [List.length_map]) start.aliases
  have post := start.silent entry.silent
  have ready := original.available entry.silent.heap rfl
  have none : completed t = [] := (original.ext.trans entry.silent.heap).completions
  cases pick with
  | constant l body =>
    have empty : w.requested xs = [] := by rw [requested,requests,body]
    simp only [Applied,empty,no_visits,List.append_nil,no_attempts,List.map_nil,none_bad]
    refine ⟨r,t,rfl,post,none,.Single (literalItem l),rfl,dispatch_ok ne _ (entry.finish _ _ ?_)⟩
    rw [Invocation.body,body]
    exact literal_count l _ _ _
  | one n x body src =>
    have member : x ∈ xs := List.singleton_sublist.mp (src.original gate)
    apply transport ne body src entry
    intro i installed
    have eq : i = x.address := installed
    subst i
    exact one x post (ready.cells x member) none (by have := List.length_pos_of_mem member; omega)
  | many n ys sub body src exactSlice =>
    have within : ys.Sublist xs := src.original gate
    apply transport ne body src entry
    intro i installed
    have high : ∀ p ∈ ys, p.address < i := by
      intro p mem
      exact Nat.lt_of_lt_of_le (original.stored p (within.subset mem)).size installed.1
    exact collect (xs := ys) post (ready.part within) none exactSlice installed.2 high
      (by have := within.length_le; omega)

end Execution.Invocation
end RustM2
