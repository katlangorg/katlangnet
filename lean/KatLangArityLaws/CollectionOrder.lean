import KatLang

/-! E-24. The transitions below describe actual calls through an arbitrary recursive
answer. A failed or incomplete call has no successor. On success each tail starts
in exactly the state produced by its predecessor. -/
namespace KatLang.CollectionOrder

variable (rec : EvalRec) (f : Algorithm) (ctx : EvalCtx) (env : ValEnv)

abbrev Exit := EvalOutcome (List Result) × EvalState

def prepend (x : Result) (r : Exit) : Exit := (r.1.map (x :: ·), r.2)

def transform (x : CountedResult) : EvalM CountedResult :=
  withCtx
    "while evaluating map transform (map passes each iterated collection item as collected; a collecting parameter collects supplied values as one exact list and nested sequence and list values stay intact)"
    (rec.evalSequenceCallbackCallCounted f x ctx env "map transform")

inductive Mapped : List CountedResult → EvalState → Exit → Prop where
  | nil : Mapped [] s (.ok [], s)
  | error (step : (transform rec f ctx env x).runState s = (.error e, t)) :
    Mapped (x :: xs) s (.error e, t)
  | incomplete (step : (transform rec f ctx env x).runState s = (.incomplete, t)) :
    Mapped (x :: xs) s (.incomplete, t)
  | cons (step : (transform rec f ctx env x).runState s = (.ok y, t))
      (rest : Mapped xs t r) : Mapped (x :: xs) s (prepend y.1 r)

theorem map_order (xs : List CountedResult) (s : EvalState) :
    Mapped rec f ctx env xs s (EvalBody.evalMapCounted.mapLoop rec f ctx env xs |>.runState s) := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons x xs ih =>
    rw [EvalBody.evalMapCounted.mapLoop, EvalM.bind_runState]
    generalize h : (withCtx _ (rec.evalSequenceCallbackCallCounted f x ctx env "map transform")).runState s = r
    rcases r with ⟨e | y | _, t⟩
    · exact .error h
    · dsimp only
      rw [EvalM.bind_runState]
      have ht := ih t
      generalize (EvalBody.evalMapCounted.mapLoop rec f ctx env xs).runState t = tail at *
      rcases tail with ⟨_ | _ | _, u⟩ <;> exact .cons h ht
    · exact .incomplete h

theorem map_length {xs : List CountedResult} {s t : EvalState} {ys : List Result}
    (h : Mapped rec f ctx env xs s (.ok ys, t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    generalize he : (EvalOutcome.ok ys, t) = r at h
    cases h with
    | error | incomplete => cases he
    | @cons _ _ _ _ _ r step rest =>
      rcases r with ⟨_ | _ | _, u⟩ <;> cases he
      exact congrArg Nat.succ (ih rest)

def predicate (i : Nat) (x : CountedResult) : EvalM Result :=
  withCtx
    (s!"while evaluating filter predicate for item {i}: {resultDiagnosticString x.fst} (filter passes each iterated collection item as collected; a collecting parameter collects supplied values as one exact list and nested sequence and list values stay intact)")
    (rec.evalSequenceCallbackCall f x ctx env "filter predicate")

inductive Filtered : Nat → List CountedResult → EvalState → Exit → Prop where
  | nil : Filtered i [] s (.ok [], s)
  | error (step : (predicate rec f ctx env i x).runState s = (.error e, t)) :
    Filtered i (x :: xs) s (.error e, t)
  | incomplete (step : (predicate rec f ctx env i x).runState s = (.incomplete, t)) :
    Filtered i (x :: xs) s (.incomplete, t)
  | bad (step : (predicate rec f ctx env i x).runState s = (.ok y, t))
      (verdict : y.asBool? = none) :
    Filtered i (x :: xs) s (.error (.typeMismatch (booleanRequiredMessage "filter predicate result" y)), t)
  | skip (step : (predicate rec f ctx env i x).runState s = (.ok y, t))
      (verdict : y.asBool? = some false) (rest : Filtered (i + 1) xs t r) :
    Filtered i (x :: xs) s r
  | keep (step : (predicate rec f ctx env i x).runState s = (.ok y, t))
      (verdict : y.asBool? = some true) (rest : Filtered (i + 1) xs t r) :
    Filtered i (x :: xs) s (prepend x.1 r)

theorem filter_order (i : Nat) (xs : List CountedResult) (s : EvalState) :
    Filtered rec f ctx env i xs s (EvalBody.evalFilterCounted.filterLoop rec f ctx env i xs |>.runState s) := by
  induction xs generalizing i s with
  | nil => exact .nil
  | cons x xs ih =>
    rw [EvalBody.evalFilterCounted.filterLoop, EvalM.bind_runState]
    dsimp only [evalAttempt]
    generalize h : (withCtx _ (rec.evalSequenceCallbackCall f x ctx env "filter predicate")).runState s = r
    rcases r with ⟨e | y | _, t⟩
    · exact .error h
    · dsimp only
      cases hy : y.asBool? with
      | none => exact .bad h hy
      | some b =>
        cases b
        · exact .skip h hy (ih _ _)
        · dsimp only
          rw [EvalM.bind_runState]
          have ht := ih (i + 1) t
          generalize (EvalBody.evalFilterCounted.filterLoop rec f ctx env (i + 1) xs).runState t = tail at *
          rcases tail with ⟨_ | _ | _, u⟩ <;> exact .keep h hy ht
    · exact .incomplete h

theorem stable_subsequence {i : Nat} {xs : List CountedResult} {s t : EvalState} {ys : List Result}
    (h : Filtered rec f ctx env i xs s (.ok ys, t)) : ys.Sublist (xs.map Prod.fst) := by
  induction xs generalizing s ys i with
  | nil => cases h; exact .slnil
  | cons x xs ih =>
    generalize he : (EvalOutcome.ok ys, t) = r at h
    cases h with
    | error | incomplete | bad => cases he
    | skip _ _ rest => cases he; exact .cons _ (ih rest)
    | @keep _ _ _ _ _ _ r step verdict rest =>
      rcases r with ⟨_ | _ | _, u⟩ <;> cases he
      exact .cons_cons _ (ih rest)


/-- This trace uses the same slot computation for list literals and captures.
Only a successful slot extends the result and permits a later slot. -/
inductive Formed : List Expr → List Result → EvalState → Exit → Prop where
  | nil : Formed [] acc s (.ok acc.reverse, s)
  | error (step : (withNestedMissingOutput (rec.evalExplicitSequenceValueExprSlots e ctx env)).runState s =
        (.error err, t)) : Formed (e :: es) acc s (.error err, t)
  | incomplete (step : (withNestedMissingOutput (rec.evalExplicitSequenceValueExprSlots e ctx env)).runState s =
        (.incomplete, t)) : Formed (e :: es) acc s (.incomplete, t)
  | cons (step : (withNestedMissingOutput (rec.evalExplicitSequenceValueExprSlots e ctx env)).runState s =
        (.ok ys, t)) (tail : Formed es (ys.reverse ++ acc) t r) : Formed (e :: es) acc s r

theorem slot_order (es : List Expr) (acc : List Result) (s : EvalState) :
    Formed rec ctx env es acc s
      ((EvalBody.evalExplicitSequenceValueRowSlots.collect rec ctx env es acc).runState s) := by
  induction es generalizing acc s with
  | nil => exact .nil
  | cons e es ih =>
    rw [EvalBody.evalExplicitSequenceValueRowSlots.collect, EvalM.bind_runState]
    generalize h : (withNestedMissingOutput (rec.evalExplicitSequenceValueExprSlots e ctx env)).runState s = r
    rcases r with ⟨err | ys | _, t⟩
    · exact .error h
    · exact .cons h (ih _ _)
    · exact .incomplete h

/-- The state after each completed row is the entry state of its successor.
The count of a non-spread empty value records one visible slot. -/
inductive Rows : List Expr → List Result → Nat → EvalState → EvalOutcome PreparedAlgorithmOutput × EvalState → Prop where
  | nil : Rows [] acc n s (.ok { counted := (combineOutputSlots acc.reverse, n), outputSlots := acc.reverse }, s)
  | error (step : (withNestedMissingOutput (rec.evalCounted e ctx env)).runState s =
        (.error err, t)) : Rows (e :: es) acc n s (.error err, t)
  | incomplete (step : (withNestedMissingOutput (rec.evalCounted e ctx env)).runState s =
        (.incomplete, t)) : Rows (e :: es) acc n s (.incomplete, t)
  | spread (step : (withNestedMissingOutput (rec.evalCounted (.sequenceSpread e) ctx env)).runState s =
        (.ok out, t)) (rest : Rows es ((countedTopLevelValues out).reverse ++ acc) (n + out.2) t r) :
        Rows (.sequenceSpread e :: es) acc n s r
  | single (step : (withNestedMissingOutput (rec.evalCounted e ctx env)).runState s =
        (.ok out, t)) (one : ∀ a, e ≠ .sequenceSpread a)
        (rest : Rows es (out.1 :: acc) (n + if out.2 = 0 then 1 else out.2) t r) : Rows (e :: es) acc n s r

theorem output_order (es : List Expr) (acc : List Result) (n : Nat) (s : EvalState) :
    Rows rec ctx env es acc n s ((EvalBody.evalOutputRowsPreparedCore.collect rec ctx env es acc n).runState s) := by
  induction es generalizing acc n s with
  | nil => exact .nil
  | cons e es ih =>
    rw [EvalBody.evalOutputRowsPreparedCore.collect, EvalM.bind_runState]
    generalize h : (withNestedMissingOutput (rec.evalCounted e ctx env)).runState s = r
    rcases r with ⟨err | out | _, t⟩
    · exact .error h
    · cases e
      case sequenceSpread => exact .spread h (ih _ _ _)
      all_goals exact .single h (by intro a he; cases he) (ih _ _ _)
    · exact .incomplete h

/-- Both the raw collector and the ordinary list use this saturated, ordered prefix. -/
theorem take_saturated {α : Type} (xs : List α) (n : Int) :
    takePrefix xs n = xs.take n.toNat ∧ (takePrefix xs n).length = min n.toNat xs.length := by
  have ht : takePrefix xs n = xs.take n.toNat := by
    unfold takePrefix
    split
    · rw [show n.toNat = 0 by omega, List.take_zero]
    · rfl
  exact ⟨ht, by rw [ht, List.length_take]⟩

end KatLang.CollectionOrder
