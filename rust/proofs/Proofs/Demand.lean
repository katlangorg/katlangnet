import Proofs.Publication

/-! The production need shell completes both success and failure in the original cell. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

def revise (s : EvalState) (a : Nat) (f : NeedCell → NeedCell) : EvalState :=
  { s with needs := s.needs.modify a f }

def beginRead (s : EvalState) (a : Nat) :=
  revise s a (fun c => { c with state := .evaluating })

def finishRead (s : EvalState) (a : Nat) (out : Except Error CountedResult) :=
  revise s a (fun c => { c with state := .completed out })

def inspect (a : Nat) (x : NeedSuspension) :=
  NeedDemand.suspendedValue (EvalRec.evalSuppliedAt evalUnbounded a)
    (EvalRec.planRoute evalUnbounded) demandNeedRecursive a x

variable {s t : EvalState} {x : NeedSuspension} {a : Nat} {v : CountedResult} {err : Error}

theorem inspect_ok (cell : s.needs[a]? = some { suspension := x })
    (h : (inspect a x).runState (beginRead s a) = (.ok v,t)) :
    (demandNeedRecursive a).runState s = (.ok v,finishRead t a (.ok v)) := by
  apply production_ok (.demandNeedRecursive a)
  have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  rw [evalStep,EvalBody.demandNeedRecursive,NeedDemand.step,bind_value getState]
  simp only [cell]
  change ((modify (fun r => beginRead r a) : EvalM PUnit) >>= _).runState s = _
  have start : (modify (fun r => beginRead r a) : EvalM PUnit).runState s =
      (.ok ⟨⟩,beginRead s a) := rfl
  rw [bind_value start]
  change (evalAttempt (inspect a x) >>= _).runState _ = _
  rw [bind_value (attempt_ok h)]
  rfl

theorem inspect_error (cell : s.needs[a]? = some { suspension := x })
    (h : (inspect a x).runState (beginRead s a) = (.error err,t)) :
    (demandNeedRecursive a).runState s = (.error err,finishRead t a (.error err)) := by
  apply production_error (.demandNeedRecursive a)
  have getState : (get : EvalM EvalState).runState s = (.ok s,s) := rfl
  rw [evalStep,EvalBody.demandNeedRecursive,NeedDemand.step,bind_value getState]
  simp only [cell]
  change ((modify (fun r => beginRead r a) : EvalM PUnit) >>= _).runState s = _
  have start : (modify (fun r => beginRead r a) : EvalM PUnit).runState s =
      (.ok ⟨⟩,beginRead s a) := rfl
  rw [bind_value start]
  change (evalAttempt (inspect a x) >>= _).runState _ = _
  rw [bind_value (attempt_error h)]
  rfl

variable {i j : Nat} {c : NeedCell} {u : EvalState} {xs ys : List Expr}

/-- No completed ordinary computation at or beyond this address. -/
def Quiet (s : EvalState) (i : Nat) : Prop :=
  (s.needs.toList.drop i).filterMap finished = []

theorem Quiet.later (le : i ≤ j) (q : Quiet s i) : Quiet s j := by
  have sub := (List.drop_sublist_drop_left s.needs.toList le).filterMap finished
  rw [show _ = [] from q] at sub
  exact List.sublist_nil.mp sub

theorem Quiet.initial (h : completed s = []) (i : Nat) : Quiet s i := by
  apply Quiet.later (Nat.zero_le i)
  simpa only [Quiet,List.drop_zero,completed_view] using h

/-- A demand touches no later slot in the supply, appends the specified
ordinary completions, and leaves higher ordinary suspensions uncompleted. -/
structure Tracks (s t : EvalState) (i : Nat) (xs : List Expr) : Prop where
  later : ∀ {j c}, i < j → s.needs[j]? = some c → t.needs[j]? = some c
  completions : completed t = completed s ++ xs
  quiet : Quiet s (i+1) → Quiet t (i+1)

theorem Tracks.trans (h : Tracks s t i xs) (k : Tracks t u i ys) :
    Tracks s u i (xs ++ ys) :=
  ⟨fun lt get => k.later lt (h.later lt get),by rw [k.completions,h.completions,List.append_assoc],
    fun q => k.quiet (h.quiet q)⟩

theorem Extends.tracks (h : Extends s t) (i : Nat) : Tracks s t i [] := by
  refine ⟨fun _ get => h.get get,by rw [h.completions,List.append_nil],?_⟩
  obtain ⟨extra,eq,clear⟩ := h
  intro q
  unfold Quiet at *
  rw [eq,List.drop_append,List.filterMap_append,q,List.nil_append]
  exact List.sublist_nil.mp (clear ▸ (List.drop_sublist _ extra).filterMap finished)

theorem revised (f : NeedCell → NeedCell) (cell : s.needs[a]? = some c) :
    (revise s a f).needs[a]? = some (f c) := by
  simp [revise,Array.getElem?_modify,cell]

theorem untouched (f : NeedCell → NeedCell) (ne : a ≠ j) (cell : s.needs[j]? = some c) :
    (revise s a f).needs[j]? = some c := by
  simp [revise,Array.getElem?_modify,ne,cell]

theorem Invocation.Coherent.revise {w : Invocation} {p : Option evaluation.Item}
    (h : Coherent w p s) (a : Nat) (f : NeedCell → NeedCell) :
    Coherent w p (Execution.revise s a f) := ⟨h.aliases,h.tick,h.active,h.cache⟩

theorem revision_trace (f : NeedCell → NeedCell) (cell : s.needs[a]? = some c)
    (start : finished c = none) (endState : finished (f c) = none ∨ Quiet s (a+1)) :
    Tracks s (revise s a f) a (finished (f c)).toList := by
  refine ⟨fun lt => untouched f (Nat.ne_of_lt lt),?_,?_⟩
  · rw [completed_view,completed_view]
    have atCell : s.needs.toList[a]? = some c := by simpa using cell
    obtain ⟨lt,atIndex⟩ := List.getElem?_eq_some_iff.mp atCell
    have old : s.needs.toList.filterMap finished =
        (s.needs.toList.take a).filterMap finished ++ (s.needs.toList.drop (a+1)).filterMap finished := by
      conv => lhs; rw [← List.take_append_drop a s.needs.toList,List.drop_eq_getElem_cons lt,atIndex]
      simp [start]
    simp only [revise,Array.toList_modify,List.modify_eq_take_cons_drop lt,atIndex,old]
    rcases endState with eq|q
    · simp [eq]
    · unfold Quiet at q
      cases h : finished (f c) <;> simp [h,q]
  · unfold Quiet
    simp only [revise,Array.toList_modify,List.drop_modify_of_lt _ _ _ _ (Nat.lt_succ_self _)]
    exact id

theorem starting (cell : s.needs[a]? = some { suspension := x }) :
    Tracks s (beginRead s a) a [] := by
  cases x <;> exact revision_trace _ cell rfl (.inl rfl)

theorem started (cell : s.needs[a]? = some { suspension := x }) :
    (beginRead s a).needs[a]? = some { suspension := x, state := .evaluating } :=
  revised _ cell

theorem extension_of (same : ∀ i < s.needs.size, t.needs[i]? = s.needs[i]?)
    (trace : completed t = completed s) : Extends s t := by
  have prefixEq : t.needs.toList.take s.needs.size = s.needs.toList := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,Array.getElem?_toList,Array.getElem?_toList]
    split
    · exact same i (by assumption)
    · exact (Array.getElem?_eq_none (by omega)).symm
  have eq := List.take_append_drop s.needs.size t.needs.toList
  rw [prefixEq] at eq
  refine ⟨_,eq.symm,?_⟩
  rw [completed_view,completed_view,← eq,List.filterMap_append] at trace
  exact List.append_cancel_left (trace.trans (List.append_nil _).symm)

theorem Silent.fresh_revision (h : Silent s t) (f : NeedCell → NeedCell)
    (fresh : s.needs.size ≤ a) (cell : t.needs[a]? = some c)
    (start : finished c = none) (finish : finished (f c) = none) :
    Silent s (revise t a f) := by
  refine ⟨extension_of ?_ ?_,h.aliases,h.tick,h.cache,h.active⟩
  · intro j lt
    have ne : a ≠ j := by omega
    obtain ⟨xs,he,_⟩ := h.heap
    simp only [revise,Array.getElem?_modify,ite_eq_right ne]
    rw [← Array.getElem?_toList,he,List.getElem?_append_left (by simpa using lt),Array.getElem?_toList]
  · have eq := (revision_trace f cell start (.inl finish)).completions
    simpa [finish,h.heap.completions] using eq

theorem empty_collector (silent : Silent s t) (fresh : s.needs.size ≤ a)
    (cell : t.needs[a]? = some { suspension := .collector [] }) :
    ∃ u, (demandNeedRecursive a).runState t = (.ok (counted (.listValue [])),u) ∧ Silent s u := by
  have h : (inspect a (.collector [])).runState (beginRead t a) =
      (.ok (counted (.listValue [])),beginRead t a) := rfl
  have first : Silent s (beginRead t a) := silent.fresh_revision _ fresh cell rfl rfl
  exact ⟨_,inspect_ok cell h,first.fresh_revision _ fresh (started cell) rfl rfl⟩

end Execution
end RustM2
