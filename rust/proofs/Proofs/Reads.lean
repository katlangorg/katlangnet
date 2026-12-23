import Proofs.Planning

/-! Reading an original need cell records its own completion and preserves the remaining arguments. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

theorem map_ok {α β : Type} {s t : EvalState} {m : EvalM α} {x : α}
    (f : α → β) (h : m.runState s = (.ok x,t)) :
    (f <$> m).runState s = (.ok (f x),t) := by
  change (m >>= fun y => pure (f y)).runState s = _
  rw [bind_value h]
  rfl

theorem map_error {α β : Type} {s t : EvalState} {m : EvalM α} {e : Error}
    (f : α → β) (h : m.runState s = (.error e,t)) :
    (f <$> m).runState s = (.error e,t) :=
  bind_failure h (fun y => pure (f y))

variable {w : Invocation} {s : EvalState} {r : evaluation.State} {i : Nat} {p : Option evaluation.Item}

theorem atom_read (l : syntax.Literal) (quiet : Quiet s (i+1)) (h : Coherent w p s)
    (cell : s.needs[i]? = some { suspension := .expression (atomExpr l) w.caller [] }) :
    ∃ t, (demandNeedRecursive i).runState s = (.ok (counted (item (literalItem l))),t) ∧
      Coherent w p t ∧ Tracks s t i [atomExpr l] := by
  let v := counted (item (literalItem l))
  let x := NeedSuspension.expression (atomExpr l) w.caller []
  have ev : (evalSuppliedAt i (atomExpr l) w.caller []).runState (beginRead s i) =
      (.ok v,beginRead s i) := by
    apply production_ok (.evalSuppliedAt i (atomExpr l) w.caller [])
    cases l <;> exact literal_count _ _ _ _
  have act : (inspect i x).runState (beginRead s i) = (.ok v,beginRead s i) := by
    cases l <;> change (reCountValueBoundary <$> evalSuppliedAt i _ _ _).runState _ = _ <;>
      exact map_ok _ ev
  have t := starting cell
  have finish : Tracks (beginRead s i) (finishRead (beginRead s i) i (.ok v)) i [atomExpr l] :=
    revision_trace _ (started cell) rfl (.inr (t.quiet quiet))
  exact ⟨_,inspect_ok cell act,⟨h.aliases,h.tick,h.active,h.cache⟩,t.trans finish⟩

theorem ready_read (b : Bool) (h : Coherent w p s)
    (cell : s.needs[i]? = some { suspension := .ready (counted (.bool b)) }) :
    ∃ t, (demandNeedRecursive i).runState s = (.ok (counted (.bool b)),t) ∧
      Coherent w p t ∧ Tracks s t i [] := by
  let v := counted (.bool b)
  have act : (inspect i (.ready v)).runState (beginRead s i) = (.ok v,beginRead s i) := rfl
  have finish : Tracks (beginRead s i) (finishRead (beginRead s i) i (.ok v)) i [] :=
    revision_trace _ (started cell) rfl (.inl rfl)
  exact ⟨_,inspect_ok cell act,⟨h.aliases,h.tick,h.active,h.cache⟩,(starting cell).trans finish⟩

theorem plan_done {t : EvalState} (quiet : Quiet s (i+1))
    (cell : s.needs[i]? = some { suspension := w.delayed })
    (ext : Extends (planned i s) t) (result : Except Error CountedResult) :
    Tracks s (finishRead t i result) i [w.leaf] := by
  obtain ⟨moves,ready⟩ := plan_marks cell
  have before := moves.trans (ext.tracks i)
  have finish : Tracks t (finishRead t i result) i [w.leaf] :=
    revision_trace _ (ext.get ready) rfl (.inr (before.quiet quiet))
  exact before.trans finish

def wants (slots : List Slot) := (slots.map Slot.arg).filter (fun a => !a.spread)

def canRead (w : Invocation) (p : Slot) := p.arg.spread = true ∨ success w.zero p.arg

theorem read_next (p : Slot) (ps : List Slot) (ok : w.canRead p) :
    firstBad w.zero (wants (p::ps)) = firstBad w.zero (wants ps) ∧
    firstBad w.zero (wants [p]) = none ∧
    visits .Demand w.zero (wants (p::ps)) =
      visits .Demand w.zero (wants [p]) ++ visits .Demand w.zero (wants ps) ∧
    attempted w.zero (wants (p::ps)) =
      wants [p] ++ attempted w.zero (wants ps) := by
  cases h : p.arg.spread with
  | true => simp [wants,h]
  | false =>
    have good : success w.zero p.arg := ok.resolve_left (by simp [h])
    simp [wants,h,bad_next good,try_next good,visits_next good]

theorem read_here (p : Slot) (ps : List Slot) (bad : ¬w.canRead p) :
    firstBad w.zero (wants (p::ps)) = some p.arg ∧
    visits .Demand w.zero (wants (p::ps)) = [.Demand p.arg.expression.span.start] ∧
    attempted w.zero (wants (p::ps)) = [p.arg] := by
  rw [canRead,not_or] at bad
  simp [wants,Bool.eq_false_iff.mpr bad.1,bad_here bad.2,visits_here bad.2,try_here bad.2]

theorem read_one {p : Slot} (stored : Stored w s p) (quiet : Quiet s (p.address+1))
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Aeneas.Std.Usize.max)
    (ok : w.canRead p) :
    ∃ r' t x, evaluation.demand w.head p.cell r = .ok (.Ok x,r') ∧
      (demandNeedRecursive p.address).runState s = (.ok (counted (item x)),t) ∧
      Coherent w r'.publication t ∧ r'.events.val = r.events.val ++ visits .Demand w.zero (wants [p]) ∧
      Tracks s t p.address ((wants [p]).map w.operand) := by
  obtain ⟨x,link,get⟩ := stored
  cases link with
  | opened a b i explicit =>
    obtain ⟨t,run,post,frame⟩ := ready_read b start get
    refine ⟨r,t,.Boolean b,?_,run,post,?_,?_⟩
    · simp [Slot.ready,evaluation.demand,evaluation.evaluate]
    · simp [wants,Slot.ready,explicit]
    · simpa [Slot.ready,wants,explicit] using frame
  | ordinary a c i written plain suspend =>
    obtain ⟨vec,pushed,evs⟩ := push r.events (.Demand a.expression.span.start) (by omega)
    have good : success w.zero a := ok.resolve_left (by simp [Slot.suspended,plain])
    change s.needs[i]? = some { suspension := .expression (w.operand a) w.caller [] } at get
    change Quiet s (i+1) at quiet
    cases eq : a.expression.term with
    | Reference _ =>
      have h := w.ready.source.args a written
      rw [eq] at h; exact False.elim h
    | Literal l =>
      simp [evaluation.suspend,eq,literal_value] at suspend
      subst c
      have expr : w.operand a = atomExpr l := by rw [operand,eq];rfl
      rw [expr] at get
      obtain ⟨t,run,post,frame⟩ := atom_read l quiet start get
      refine ⟨{r with events := vec},t,literalItem l,?_,run,post,?_,?_⟩
      · simp [Slot.suspended,evaluation.demand,pushed,evaluation.evaluate]
      · simp [Slot.suspended,wants,plain,visits_next good,visit,isCall,eq,evs]
      · simpa [Slot.suspended,wants,plain,expr] using frame
    | Nullary n =>
      simp [evaluation.suspend,eq] at suspend
      subst c
      have hz : w.zero = true := by simpa [success,isCall,eq] using good
      have expr : w.operand a = w.leaf := by
        rw [operand,eq,termExpr,w.ready.closed.nested a written n eq]; rfl
      rw [expr] at get
      have cell : s.needs[i]? = some { suspension := w.delayed } := get
      obtain ⟨r',t,ev,trace,post,ext,dispatch⟩ :=
        call_leaf (r := {r with events := vec}) (coherent_plan start i) hz
          (by simp [evs]; omega) a.expression.span
      refine ⟨r',_,w.zeroItem,?_,inspect_ok cell (planned_ok cell dispatch),
        ⟨post.aliases,post.tick,post.active,post.cache⟩,?_,?_⟩
      · simp [Slot.suspended,evaluation.demand,pushed,ev]
      · simp [Slot.suspended,wants,plain,trace,evs,visits,attempted,hz,isCall,eq]
      · simp only [Slot.suspended,wants,List.map_cons,List.map_nil,List.filter_cons,
          plain,Bool.not_false,↓reduceIte,List.filter_nil,expr]
        exact plan_done quiet cell ext _

theorem read_bad {p : Slot} (stored : Stored w s p) (quiet : Quiet s (p.address+1))
    (start : Coherent w r.publication s) (bound : r.events.val.length + 2 ≤ Aeneas.Std.Usize.max)
    (bad : ¬w.canRead p) :
    ∃ r' t e, evaluation.demand w.head p.cell r = .ok (.Err (.Arity e),r') ∧
      (demandNeedRecursive p.address).runState s = (.error w.innerFailure,t) ∧
      Coherent w r'.publication t ∧ r'.events.val = r.events.val ++ [.Demand p.arg.expression.span.start] ∧
      Tracks s t p.address [w.operand p.arg] ∧ Blame w p.arg.expression.span 0 .Nested e := by
  obtain ⟨x,link,get⟩ := stored
  cases link with
  | opened a b i explicit => exact False.elim (bad (.inl explicit))
  | ordinary a c i written plain suspend =>
    obtain ⟨vec,pushed,evs⟩ := push r.events (.Demand a.expression.span.start) (by omega)
    have no : ¬success w.zero a := fun yes => bad (.inr yes)
    simp [success] at no
    obtain ⟨n,eq⟩ : ∃ n, a.expression.term = .Nullary n := by
      have call := no.2
      cases h : a.expression.term <;> simp [h,isCall] at call ⊢
    simp [evaluation.suspend,eq] at suspend
    subst c
    have expr : w.operand a = w.leaf := by
      rw [operand,eq,termExpr,w.ready.closed.nested a written n eq]; rfl
    rw [expr] at get
    have cell : s.needs[i]? = some { suspension := w.delayed } := get
    obtain ⟨e,t,ev,blame,post,ext,dispatch⟩ :=
      call_leaf_error (r := {r with events := vec}) (coherent_plan start i) no.1 a.expression.span
    refine ⟨{r with events := vec},_,e,?_,inspect_error cell (planned_error cell dispatch),
      ⟨post.aliases,post.tick,post.active,post.cache⟩,evs,?_,blame⟩
    · simp [Slot.suspended,evaluation.demand,pushed,ev]
    · simp only [Slot.suspended,expr]
      exact plan_done quiet cell ext _

end Execution.Invocation
end RustM2
