import KatLangArityLaws.BooleanOperandsProduction

open KatLang KatLang.EvaluatorCore KatLang.CanonicalValues KatLang.EvaluatorDialogue

/-!
# Q-54 (BOOL-02): which value each route checks

`BooleanOperandsProduction` proves that every supplied operand is canonical. This module says what the
supplied operand IS on each route: the answer of a named recursive request of the body.

| Route | Theorem |
| --- | --- |
| `not` | `not_operand` |
| `and`, `or` | `and_operand`, `or_operand`: the right operand only where the left one does not decide |
| `xor` | `xor_operand` |
| builtin `if` | `if_operand` |
| `filter` callback | `filter_step_operand` for the one candidate of a step, `filter_operand` for any supply |
| list discovery | `discover_operand`: the VALUE of a candidate's verdict cell |
| composed `filter`, `take` | `kept_operand`, `taken_operand` |
| `while` step body | `while_operand`: the last item of a formed row |
| builtin `while` step | `while_builtin_operand` |

The equivalences show that a check is reached whether or not it accepts its operand, and that a skipped
operand is not supplied. The recursive answer `rec` is arbitrary.
-/

namespace KatLang.BooleanOperands

/-! ## 1. How a breakpoint passes through a computation -/

section Breakpoints
variable {α β : Type} {s : EvalState} {v : Result}

/-- A computation without a check supplies nothing. -/
theorem not_suppliedBy_const (m : EvalM α) : ¬ SuppliedBy (fun _ => m) s v :=
  fun h => not_every_mark _ h

/-- A check supplies its operand, and then whatever its continuation supplies. -/
theorem suppliedBy_check {g : View → Option Bool → EvalM α} {w : Result} :
    SuppliedBy (fun view => view w >>= g view) s v ↔
      v = w ∨ SuppliedBy (fun view => g view (Result.asBool? w)) s v := by
  by_cases h : v = w
  · subst h
    refine ⟨fun _ => .inl rfl, fun _ mark => ?_⟩
    show (stopAt v mark v >>= g _).runState s = _
    rw [stopAt_self]; rfl
  · have step : ∀ mark, (stopAt v mark w >>= g (stopAt v mark)).runState s =
        (g (stopAt v mark) (Result.asBool? w)).runState s := fun mark => by
      rw [stopAt_other (Ne.symm h)]; rfl
    simp only [SuppliedBy, step, h, false_or]

/-- What follows a computation without a check is reached exactly when that computation succeeds. -/
theorem suppliedBy_bind {m : EvalM α} {f : View → α → EvalM β} :
    SuppliedBy (fun view => m >>= f view) s v ↔
      ∃ a t, m.runState s = (.ok a, t) ∧ SuppliedBy (fun view => f view a) t v := by
  rcases hm : m.runState s with ⟨e | a, t⟩
  · refine ⟨fun h => absurd (fun mark => ?_) (not_every_mark (α := β) (.error e, t)), ?_⟩
    · have := h mark
      rw [EvalM.bind_runState, hm] at this
      exact this
    · rintro ⟨_, _, h, _⟩; cases h
  · refine ⟨fun h => ⟨a, t, rfl, fun mark => ?_⟩, ?_⟩
    · have := h mark
      rw [EvalM.bind_runState, hm] at this
      exact this
    · rintro ⟨_, _, h, hs⟩ mark
      cases h
      rw [EvalM.bind_runState, hm]
      exact hs mark

/-- Reframing a failure neither makes nor hides a stop. -/
private theorem reframed_stopped {g : Error → Error} (hg : ∀ e, g e = .fuelExhausted → e = .fuelExhausted)
    {m : EvalM α} {mark : EvalState} :
    (evalAttempt m >>= fun r => match r with
      | .ok a => pure a
      | .error e => (.error (g e) : EvalM α)).runState s = (.error .fuelExhausted, mark) ↔
      m.runState s = (.error .fuelExhausted, mark) := by
  rw [EvalM.bind_runState]
  rcases h : m.runState s with ⟨e | a, t⟩
  · by_cases he : e = .fuelExhausted
    · subst he; rw [evalAttempt_runState_of_incomplete m s t h]
    · have hc : (Except.error e : Except Error α).isIncomplete = false := by
        cases e <;> first | rfl | exact absurd rfl he
      rw [evalAttempt_runState_of_complete m s t _ h hc]
      refine ⟨fun h => absurd (hg e ?_) he, fun h => absurd (by cases h; rfl) he⟩
      exact Except.error.inj (congrArg Prod.fst h)
  · rw [evalAttempt_runState_of_complete m s t _ h rfl]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

private theorem withCtx_stopped {message : String} {m : EvalM α} {mark : EvalState} :
    (withCtx message m).runState s = (.error .fuelExhausted, mark) ↔
      m.runState s = (.error .fuelExhausted, mark) :=
  reframed_stopped (g := Error.withContext message) (fun _ h => by cases h)

/-- A context frame neither hides nor adds an operand. -/
theorem suppliedBy_withCtx {message : String} {f : View → EvalM α} :
    SuppliedBy (fun view => withCtx message (f view)) s v ↔ SuppliedBy f s v :=
  forall_congr' fun _ => withCtx_stopped

/-- Nor does the marking of a nested missing output, which encloses every builtin arm. -/
theorem suppliedBy_nested {f : View → EvalM α} :
    SuppliedBy (fun view => withNestedMissingOutput (f view)) s v ↔ SuppliedBy f s v :=
  forall_congr' fun _ => reframed_stopped (g := Error.nestMissingOutput) (fun e h => by
    cases e <;> first | rfl | cases h | (rename_i o; cases o <;> cases h))

/-- The operand is supplied by a computation whose checks form a dialogue, or the breakpoint leaves its
    production outcome unchanged. -/
theorem suppliedBy_or_unchanged {f : View → EvalM α} (checks : Sequential (fun q => f (asked q))) :
    SuppliedBy f s v ∨ ∀ mark, (f (stopAt v mark)).runState s = (f live).runState s := by
  have run : ∀ view, (checks s).1.run (answering view) = (f view).runState s := fun view => by
    have h := (checks s).2 (answering view)
    simp only [asked_answering] at h
    exact h
  by_cases h : v ∈ operandsOf (checks s).1
  · exact .inl fun mark => by rw [← run]; exact (mem_operandsOf_iff v _).mp h mark
  · refine .inr fun mark => ?_
    rw [← run, ← run]
    exact run_agrees _ fun w hw => stopAt_other (fun e : w = v => h (e ▸ hw)) mark

/-- What follows the last check of a computation supplies nothing more. -/
theorem suppliedBy_last {f : View → EvalM α} (checks : Sequential (fun q => f (asked q))) {k : α → EvalM β} :
    SuppliedBy (fun view => f view >>= k) s v ↔ SuppliedBy f s v := by
  refine ⟨fun h => ?_, fun h mark => by rw [EvalM.bind_runState, h mark]⟩
  rcases suppliedBy_or_unchanged (s := s) (v := v) checks with ok | same
  · exact ok
  · refine absurd (fun mark => ?_) (not_every_mark ((f live >>= k).runState s))
    rw [← h mark, EvalM.bind_runState, EvalM.bind_runState, same mark]

end Breakpoints

/-! ## 2. The tests the bodies share -/

section Tests
variable {α : Type} {s : EvalState} {v : Result}

/-- A test of the value `w`: it checks `w` first, returns its truth value without touching the state, and fails
    where there is none. -/
structure Tests (test : View → EvalM Bool) (w : Result) : Prop where
  stops : ∀ mark s, (test (stopAt w mark)).runState s = (.error .fuelExhausted, mark)
  reads : ∀ view, view w = live w → test view = test live
  accepts : ∀ b s, Result.asBool? w = some b → (test live).runState s = (.ok b, s)
  rejects : ∀ s, Result.asBool? w = none → ∃ e, (test live).runState s = (.error e, s)

/-- A test supplies its value, accepted or not. What follows it is reached only after an accepted one. -/
theorem Tests.supplied {test : View → EvalM Bool} {w : Result} (h : Tests test w) {k : View → Bool → EvalM α} :
    SuppliedBy (fun view => test view >>= k view) s v ↔
      v = w ∨ ∃ b, Result.asBool? w = some b ∧ SuppliedBy (fun view => k view b) s v := by
  by_cases hv : v = w
  · subst hv
    exact ⟨fun _ => .inl rfl, fun _ mark => by rw [EvalM.bind_runState, h.stops]⟩
  · have same : ∀ mark, test (stopAt v mark) = test live := fun mark => h.reads _ (stopAt_other (Ne.symm hv) mark)
    simp only [hv, false_or]
    cases hw : Result.asBool? w with
    | none =>
      obtain ⟨e, he⟩ := h.rejects s hw
      refine ⟨fun hs => absurd (fun mark => ?_) (not_every_mark (α := α) (.error e, s)), fun ⟨_, hb, _⟩ => (by cases hb)⟩
      have := hs mark
      rw [EvalM.bind_runState, same, he] at this
      exact this
    | some b =>
      have step : ∀ mark, (test (stopAt v mark) >>= k (stopAt v mark)).runState s =
          (k (stopAt v mark) b).runState s := fun mark => by
        rw [EvalM.bind_runState, same, h.accepts b s hw]
      refine ⟨fun hs => ⟨b, rfl, fun mark => (step mark).symm.trans (hs mark)⟩, ?_⟩
      rintro ⟨_, hb, hs⟩ mark
      cases hb
      exact (step mark).trans (hs mark)

/-- `filter`'s test of a verdict value. -/
theorem verdict_tests (w : Result) : Tests (fun view => At.LazyList.verdict view w) w where
  stops mark s := by
    show (stopAt w mark w >>= _).runState s = _
    rw [stopAt_self]; rfl
  reads view h := by unfold At.LazyList.verdict; rw [h]
  accepts b s h := by unfold At.LazyList.verdict live; rw [h]; rfl
  rejects s h := by unfold At.LazyList.verdict live; rw [h]; exact ⟨_, rfl⟩

/-- `while`'s test of the flag. -/
theorem flag_tests (w : Result) : Tests (fun view => At.WhileRound.flag view w) w where
  stops mark s := by
    show (stopAt w mark w >>= _).runState s = _
    rw [stopAt_self]; rfl
  reads view h := by unfold At.WhileRound.flag; rw [h]
  accepts b s h := by unfold At.WhileRound.flag live; rw [h]; rfl
  rejects s h := by unfold At.WhileRound.flag live; rw [h]; exact ⟨_, rfl⟩

/-- The logical operators' test of one side, under its context frame. -/
theorem side_tests (message : String) (op : BinaryOp) (side : String) (w : Result) :
    Tests (fun view => withCtx message (At.requireBooleanOperand view op side w)) w where
  stops mark s := by
    refine withCtx_stopped.mpr ?_
    show (stopAt w mark w >>= _).runState s = _
    rw [stopAt_self]; rfl
  reads view h := by unfold At.requireBooleanOperand; rw [h]
  accepts b s h := by unfold At.requireBooleanOperand live; rw [h]; rfl
  rejects s h := by unfold At.requireBooleanOperand live; rw [h]; exact ⟨_, rfl⟩

end Tests

/-! ## 3. The routes -/

section Routes
variable {rec : EvalRec} {ctx : EvalCtx} {env : ValEnv} {s : EvalState} {v : Result}

/-- **`not`** checks the value of its operand. -/
theorem not_operand {e : Expr} :
    Supplied rec (.evalUnaryCounted .not e ctx env) s v ↔ ∃ t, (rec.eval e ctx env).runState s = (.ok v, t) := by
  refine (suppliedBy_bind (m := rec.eval e ctx env)).trans ⟨?_, ?_⟩
  · rintro ⟨r, t, hr, h⟩
    rcases suppliedBy_check.mp h with rfl | h
    · exact ⟨t, hr⟩
    · exact absurd h (not_suppliedBy_const _)
  · rintro ⟨t, hr⟩
    exact ⟨v, t, hr, suppliedBy_check.mpr (.inl rfl)⟩

/-- **Builtin `if`** checks the value of its condition, before any branch. -/
theorem if_operand {c t e : ResolvedArgumentAlgorithm} :
    Supplied rec (.applyBuiltinCounted .ifBuiltin [c, t, e] ctx env) s v ↔
      ∃ t', (rec.evalArgumentValue c).runState s = (.ok v, t') := by
  refine suppliedBy_nested.trans ((suppliedBy_bind (m := rec.evalArgumentValue c)).trans ?_)
  refine ⟨?_, ?_⟩
  · rintro ⟨r, t', hr, h⟩
    rcases suppliedBy_check.mp h with rfl | h
    · exact ⟨t', hr⟩
    · exact absurd h (not_suppliedBy_const _)
  · rintro ⟨t', hr⟩
    exact ⟨v, t', hr, suppliedBy_check.mpr (.inl rfl)⟩

/-- What `and` and `or` check: the left value, then the right value only where the left one is a Boolean that
    does not decide. -/
def ShortCircuitOperand (rec : EvalRec) (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv)
    (s : EvalState) (v : Result) : Prop :=
  ∃ l t, (rec.eval a ctx env).runState s = (.ok l, t) ∧
    (v = l ∨ ∃ x, Result.asBool? l = some x ∧ op.leftOperandDecides x = false ∧
      ∃ t', (rec.eval b ctx env).runState t = (.ok v, t'))

private theorem short_circuit {op : BinaryOp} {a b : Expr} {message : String} :
    SuppliedBy (fun view => rec.eval a ctx env >>= fun lr =>
      withCtx message (At.requireBooleanOperand view op "left" lr) >>= fun x =>
        if op.leftOperandDecides x then pure (Result.bool x, 1)
        else rec.eval b ctx env >>= fun rr =>
          withCtx message (At.requireBooleanOperand view op "right" rr) >>= fun y =>
            (pure (Result.bool y, 1) : EvalM CountedResult)) s v ↔
      ShortCircuitOperand rec op a b ctx env s v := by
  refine suppliedBy_bind.trans (exists_congr fun l => exists_congr fun t => and_congr_right fun _ => ?_)
  refine (side_tests _ _ _ _).supplied.trans (or_congr_right (exists_congr fun x => and_congr_right fun _ => ?_))
  cases op.leftOperandDecides x with
  | true => exact ⟨fun h => absurd h (not_suppliedBy_const _), fun h => by cases h.1⟩
  | false =>
    refine suppliedBy_bind.trans ⟨?_, ?_⟩
    · rintro ⟨r, t', hr, h⟩
      rcases (side_tests _ _ _ _).supplied.mp h with rfl | ⟨_, _, h⟩
      · exact ⟨rfl, t', hr⟩
      · exact absurd h (not_suppliedBy_const _)
    · rintro ⟨_, t', hr⟩
      exact ⟨v, t', hr, (side_tests _ _ _ _).supplied.mpr (.inl rfl)⟩

/-- **`and`** checks its left value, and its right value only after a left `true`. -/
theorem and_operand {a b : Expr} :
    Supplied rec (.evalBinaryCounted .and a b ctx env) s v ↔ ShortCircuitOperand rec .and a b ctx env s v :=
  short_circuit

/-- **`or`** checks its left value, and its right value only after a left `false`. -/
theorem or_operand {a b : Expr} :
    Supplied rec (.evalBinaryCounted .or a b ctx env) s v ↔ ShortCircuitOperand rec .or a b ctx env s v :=
  short_circuit

/-- **`xor`** evaluates both sides, then checks the left value, and the right value if the left is a Boolean. -/
theorem xor_operand {a b : Expr} :
    Supplied rec (.evalBinaryCounted .xor a b ctx env) s v ↔
      ∃ l t r t', (rec.eval a ctx env).runState s = (.ok l, t) ∧ (rec.eval b ctx env).runState t = (.ok r, t') ∧
        (v = l ∨ (∃ x, Result.asBool? l = some x) ∧ v = r) := by
  refine (suppliedBy_bind (m := rec.eval a ctx env)).trans ⟨?_, ?_⟩
  · rintro ⟨l, t, hl, h⟩
    obtain ⟨r, t', hr, h⟩ := (suppliedBy_bind (m := rec.eval b ctx env)).mp h
    refine ⟨l, t, r, t', hl, hr, ?_⟩
    rcases (side_tests _ _ _ _).supplied.mp h with rfl | ⟨x, hx, h⟩
    · exact .inl rfl
    · rcases (side_tests _ _ _ _).supplied.mp h with rfl | ⟨_, _, h⟩
      · exact .inr ⟨⟨x, hx⟩, rfl⟩
      · exact absurd h (not_suppliedBy_const _)
  · rintro ⟨l, t, r, t', hl, hr, h⟩
    refine ⟨l, t, hl, (suppliedBy_bind (m := rec.eval b ctx env)).mpr ⟨r, t', hr, (side_tests _ _ _ _).supplied.mpr ?_⟩⟩
    rcases h with rfl | ⟨⟨x, hx⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x, hx, (side_tests _ _ _ _).supplied.mpr (.inl rfl)⟩

end Routes

/-! ## 4. The collection and loop routes -/

section Demands

/-- `v` is the VALUE some cell demand of `demand` returned. -/
def Demanded (demand : Nat → EvalM CountedResult) (v : Result) : Prop :=
  ∃ cell t n t', (demand cell).runState t = (.ok (v, n), t')

/-- **List discovery** checks VALUES of its candidates' verdict cells only. -/
theorem discover_operand {demand : Nat → EvalM CountedResult} {visit : Nat → EvalM Result}
    {candidates : List (Nat × Nat)} : ∀ {limit : Option Nat} {s : EvalState} {v : Result},
    SuppliedBy (fun view => At.LazyList.discover view demand visit limit candidates) s v →
      ∃ c ∈ candidates, ∃ t n t', (demand c.2).runState t = (.ok (v, n), t') := by
  induction candidates with
  | nil => intro _ _ _ h; exact absurd h (not_suppliedBy_const _)
  | cons c rest ih =>
    intro limit s v h
    obtain ⟨cell, verdictCell⟩ := c
    simp only [discover_cons] at h
    by_cases hl : (limit == some 0) = true
    · simp only [hl, ↓reduceIte] at h; exact absurd h (not_suppliedBy_const _)
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨r, n⟩, t, hr, h⟩ := suppliedBy_bind.mp h
      rcases (verdict_tests r).supplied.mp h with rfl | ⟨b, _, h⟩
      · exact ⟨_, List.mem_cons_self, s, n, t, hr⟩
      · have deeper : ∀ {limit s}, SuppliedBy
            (fun view => At.LazyList.discover view demand visit limit rest) s v →
            ∃ c ∈ (cell, verdictCell) :: rest, ∃ t n t', (demand c.2).runState t = (.ok (v, n), t') := fun h =>
          have ⟨c, hc, hd⟩ := ih h
          ⟨c, List.mem_cons_of_mem _ hc, hd⟩
        cases b with
        | false => exact deeper h
        | true =>
          obtain ⟨_, _, _, h⟩ := suppliedBy_bind.mp h
          exact deeper ((suppliedBy_last (f := fun view =>
            At.LazyList.discover view demand visit (limit.map (· - 1)) rest)
            (Proofs.KatLang.BooleanOperands.At.LazyList.discover demand visit _ rest)).mp h)

variable {demand : Nat → EvalM CountedResult} {limit : Option Nat} {source : Result} {before : Int}
  {s : EvalState} {v : Result}

private noncomputable def earlierChecks :
    Sequential (fun q => At.LazyList.earlierPositions (asked q) demand limit source before) := by
  cases source <;> first
    | exact seq_const _
    | exact Proofs.KatLang.BooleanOperands.At.LazyList.discover demand _ _ _

private theorem earlier_operand
    (h : SuppliedBy (fun view => At.LazyList.earlierPositions view demand limit source before) s v) :
    Demanded demand v := by
  cases source <;> first
    | exact absurd h (not_suppliedBy_const _)
    | (obtain ⟨c, _, hd⟩ := discover_operand h; exact ⟨c.2, hd⟩)

end Demands

section Collections
variable {rec : EvalRec} {ctx : EvalCtx} {env : ValEnv} {s : EvalState} {v : Result}

private theorem attempt_ok {α : Type} {m : EvalM α} {r : α} {t : EvalState} :
    (evalAttempt m).runState s = (.ok (.ok r), t) ↔ m.runState s = (.ok r, t) := by
  rcases hm : m.runState s with ⟨e | a, t'⟩
  · refine ⟨fun h => ?_, fun h => (by cases h)⟩
    by_cases he : e = .fuelExhausted
    · subst he; rw [evalAttempt_runState_of_incomplete m s t' hm] at h; cases h
    · have hc : (Except.error e : Except Error α).isIncomplete = false := by
        cases e <;> first | rfl | exact absurd rfl he
      rw [evalAttempt_runState_of_complete m s t' _ hm hc] at h; cases h
  · rw [evalAttempt_runState_of_complete m s t' _ hm rfl]
    exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩

private theorem attempt_frame_ok {α : Type} {message : String} {m : EvalM α} {r : α} {t : EvalState} :
    (evalAttempt (withCtx message m)).runState s = (.ok (.ok r), t) ↔ m.runState s = (.ok r, t) := by
  rw [attempt_ok, ← attempt_ok (m := m)]
  unfold withCtx
  rw [EvalM.bind_runState]
  rcases (evalAttempt m).runState s with ⟨e | a, t'⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · cases a with
    | error e => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | ok a => exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩

/-- The loop of a `filter` step: the callback's value for the first item, then, if it was a Boolean, the rest. -/
theorem filterLoop_operand {predicate : Algorithm} {index : Nat} {item : CountedResult}
    {rest : List CountedResult} :
    SuppliedBy (fun view => At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env index (item :: rest))
        s v ↔
      ∃ r t, (rec.evalSequenceCallbackCall predicate item ctx env "filter predicate").runState s = (.ok r, t) ∧
        (v = r ∨ ∃ b, Result.asBool? r = some b ∧ SuppliedBy
          (fun view => At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env (index + 1) rest) t v) := by
  refine (suppliedBy_bind (m := evalAttempt (withCtx _ _))).trans ⟨?_, ?_⟩
  · rintro ⟨a, t, ha, h⟩
    cases a with
    | error e => exact absurd h (not_suppliedBy_const _)
    | ok r =>
      refine ⟨r, t, attempt_frame_ok.mp ha, (suppliedBy_check.mp h).imp_right fun h => ?_⟩
      cases hb : Result.asBool? r with
      | none => rw [hb] at h; exact absurd h (not_suppliedBy_const _)
      | some b =>
        rw [hb] at h
        refine ⟨b, rfl, ?_⟩
        cases b with
        | false => exact h
        | true => exact (suppliedBy_last (f := fun view =>
            At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env (index + 1) rest)
            (Proofs.KatLang.BooleanOperands.At.EvalBody.evalFilterCounted.filterLoop rec predicate ctx env _ rest)).mp h
  · rintro ⟨r, t, hr, h⟩
    refine ⟨.ok r, t, attempt_frame_ok.mpr hr, suppliedBy_check.mpr (h.imp_right ?_)⟩
    rintro ⟨b, hb, h⟩
    rw [hb]
    cases b with
    | false => exact h
    | true => exact (suppliedBy_last (f := fun view =>
        At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env (index + 1) rest)
        (Proofs.KatLang.BooleanOperands.At.EvalBody.evalFilterCounted.filterLoop rec predicate ctx env _ rest)).mpr h

private theorem filter_body {start : Nat} {items : List CountedResult} {predicate : Algorithm} :
    Supplied rec (.evalFilterCounted start items predicate ctx env) s v ↔
      SuppliedBy (fun view => At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env start items) s v :=
  suppliedBy_last (f := fun view => At.EvalBody.evalFilterCounted.filterLoop view rec predicate ctx env start items)
    (Proofs.KatLang.BooleanOperands.At.EvalBody.evalFilterCounted.filterLoop rec predicate ctx env start items)

/-- **A `filter` step** checks its callback's value for its one candidate, accepted or not. -/
theorem filter_step_operand {start : Nat} {item : CountedResult} {predicate : Algorithm} :
    Supplied rec (.evalFilterCounted start [item] predicate ctx env) s v ↔
      ∃ t, (rec.evalSequenceCallbackCall predicate item ctx env "filter predicate").runState s = (.ok v, t) := by
  refine filter_body.trans (filterLoop_operand.trans ⟨?_, ?_⟩)
  · rintro ⟨r, t, hr, rfl | ⟨_, _, h⟩⟩
    · exact ⟨t, hr⟩
    · exact absurd h (not_suppliedBy_const _)
  · rintro ⟨t, hr⟩; exact ⟨v, t, hr, .inl rfl⟩

/-- **`filter` over any supply** checks callback values only. -/
theorem filter_operand {start : Nat} {items : List CountedResult} {predicate : Algorithm}
    (h : Supplied rec (.evalFilterCounted start items predicate ctx env) s v) :
    ∃ item ∈ items, ∃ t t',
      (rec.evalSequenceCallbackCall predicate item ctx env "filter predicate").runState t = (.ok v, t') := by
  replace h := filter_body.mp h
  induction items generalizing start s with
  | nil => exact absurd h (not_suppliedBy_const _)
  | cons item rest ih =>
    obtain ⟨r, t, hr, rfl | ⟨_, _, h⟩⟩ := filterLoop_operand.mp h
    · exact ⟨item, List.mem_cons_self, s, t, hr⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, List.mem_cons_of_mem _ hi, hd⟩

private theorem kept_tail {w : Result} {src offset : ResolvedArgumentAlgorithm} {k : List Result → EvalM CountedResult}
    {k' : EvalM CountedResult}
    (h : SuppliedBy (fun view => At.LazyList.verdict view w >>= fun b => if b = true then
        rec.evalArgumentValue src >>= fun x => rec.evalArgumentValue offset >>= fun o => expectInt o >>= fun n =>
          At.LazyList.earlierPositions view rec.demandNeedRecursive none x n >>= k
      else k') s v) : v = w ∨ Demanded rec.demandNeedRecursive v := by
  refine ((verdict_tests w).supplied.mp h).imp_right ?_
  rintro ⟨b, _, h⟩
  cases b with
  | false => exact absurd h (not_suppliedBy_const _)
  | true =>
    obtain ⟨_, _, _, h⟩ := suppliedBy_bind.mp h
    obtain ⟨_, _, _, h⟩ := suppliedBy_bind.mp h
    obtain ⟨_, _, _, h⟩ := suppliedBy_bind.mp h
    exact earlier_operand ((suppliedBy_last (f := fun view =>
      At.LazyList.earlierPositions view rec.demandNeedRecursive none _ _) earlierChecks).mp h)

/-- **A composed `filter` step** checks the source verdict its marker holds and the VALUES of earlier source
    verdicts. Its own predicate result is checked by `filter_step_operand`. -/
theorem kept_operand {predicate item marker src offset : ResolvedArgumentAlgorithm}
    (h : Supplied rec (.applyBuiltinCounted .keptBuiltin [predicate, item, marker, src, offset] ctx env) s v) :
    (∃ t, (rec.evalArgumentValue marker).runState s = (.ok v, t)) ∨ Demanded rec.demandNeedRecursive v := by
  obtain ⟨r, t, hr, h⟩ := (suppliedBy_bind (m := rec.evalArgumentValue marker)).mp (suppliedBy_nested.mp h)
  cases r
  case atom => exact absurd h (not_suppliedBy_const _)
  all_goals
    rcases kept_tail h with rfl | found
    · exact .inl ⟨t, hr⟩
    · exact .inr found

/-- **A `take` step over a pending list** checks the VALUES of earlier source verdicts, then, within the quota, the
    candidate's own source verdict. -/
theorem taken_operand {quota own src offset : ResolvedArgumentAlgorithm}
    (h : Supplied rec (.applyBuiltinCounted .takenBuiltin [quota, own, src, offset] ctx env) s v) :
    Demanded rec.demandNeedRecursive v ∨ ∃ t t', (rec.evalArgumentValue own).runState t = (.ok v, t') := by
  obtain ⟨_, _, _, h⟩ := (suppliedBy_bind (m := rec.evalArgumentValue quota)).mp (suppliedBy_nested.mp h)
  obtain ⟨q, _, _, h⟩ := suppliedBy_bind.mp h
  obtain ⟨x, _, _, h⟩ := (suppliedBy_bind (m := rec.evalArgumentValue src)).mp h
  obtain ⟨_, _, _, h⟩ := (suppliedBy_bind (m := rec.evalArgumentValue offset)).mp h
  obtain ⟨n, t, _, h⟩ := suppliedBy_bind.mp h
  rcases suppliedBy_or_unchanged (f := fun view =>
      At.LazyList.earlierPositions view rec.demandNeedRecursive (some q.toNat) x n) (s := t) (v := v)
      earlierChecks with found | same
  · exact .inl (earlier_operand found)
  · have h : SuppliedBy (fun view => At.LazyList.earlierPositions live rec.demandNeedRecursive (some q.toNat) x n >>=
        fun taken => if taken.length ≥ q.toNat then pure (Result.bool false, 1) else
          rec.evalArgumentValue own >>= fun r => At.LazyList.verdict view r >>= fun accepted =>
            (pure (Result.bool accepted, 1) : EvalM CountedResult)) t v := fun mark => by
      have := h mark
      simp only [EvalM.bind_runState] at this ⊢
      rw [← same mark]
      exact this
    obtain ⟨taken, t', _, h⟩ := suppliedBy_bind.mp h
    by_cases hq : taken.length ≥ q.toNat
    · simp only [hq, ↓reduceIte] at h; exact absurd h (not_suppliedBy_const _)
    · simp only [hq, ↓reduceIte] at h
      obtain ⟨r, t'', hr, h⟩ := suppliedBy_bind.mp h
      rcases (verdict_tests r).supplied.mp h with rfl | ⟨_, _, h⟩
      · exact .inr ⟨t', t'', hr⟩
      · exact absurd h (not_suppliedBy_const _)

/-! ### `while` -/

private theorem discovered_row {form : Expr → EvalM (List Result)} : ∀ {rows : List Expr} {s : EvalState}
    {earlier : List Expr} {items : List Result} {t : EvalState},
    (WhileRound.discover form rows).runState s = (.ok (some (earlier, items)), t) →
      ∃ e ∈ rows, ∃ t', (form e).runState t' = (.ok items, t)
  | [], _, _, _, _, h => by cases h
  | e :: rest, s, _, items, t, h => by
    unfold WhileRound.discover at h
    rw [EvalM.bind_runState] at h
    rcases hf : (form e).runState s with ⟨_ | xs, t'⟩
    · rw [hf] at h; cases h
    · rw [hf] at h
      cases xs with
      | nil =>
        obtain ⟨e', he, hd⟩ := discovered_row h
        exact ⟨e', List.mem_cons_of_mem _ he, hd⟩
      | cons x xs => cases h; exact ⟨e, List.mem_cons_self, s, hf⟩

/-- **A `while` step body** checks the last item of one of its formed rows. -/
theorem while_operand {a : Algorithm} (h : Supplied rec (.whileVerdictSlots a ctx env) s v) :
    ∃ entered, ∃ e ∈ a.output, ∃ t items t',
      (rec.formOutputRow entered env e).runState t = (.ok items, t') ∧ items.getLast? = some v := by
  have rows : ∀ {form : Expr → EvalM (List Result)} {written : List Expr} {s : EvalState},
      SuppliedBy (fun view => At.WhileRound.conditionFirst view form written) s v →
        ∃ e ∈ written, ∃ t items t', (form e).runState t = (.ok items, t') ∧ items.getLast? = some v := by
    intro form written s h
    obtain ⟨found, t, hf, h⟩ := (suppliedBy_bind (m := WhileRound.discover form written.reverse)).mp h
    rcases found with _ | ⟨earlier, items⟩
    · exact absurd h (not_suppliedBy_const _)
    · obtain ⟨e, he, t', hd⟩ := discovered_row hf
      cases hl : items.getLast? with
      | none => simp only [hl] at h; exact absurd h (not_suppliedBy_const _)
      | some f =>
        simp only [hl] at h
        rcases (flag_tests f).supplied.mp h with rfl | ⟨b, _, h⟩
        · exact ⟨e, List.mem_reverse.mp he, t', items, t, hd, hl⟩
        · cases b <;> exact absurd h (not_suppliedBy_const _)
  cases a
  case builtin => exact absurd h (not_suppliedBy_const _)
  all_goals
    obtain ⟨_, _, _, h⟩ := (suppliedBy_bind (m := ActivatedBody.check _)).mp h
    obtain ⟨entered, _, _, h⟩ := (suppliedBy_bind (m := enterAlgorithmBody _ ctx env)).mp h
    exact ⟨entered, rows h⟩

/-- **A builtin `while` step** checks the step's one result, accepted or not. -/
theorem while_builtin_operand {b : Builtin} {cells : List NeedSupply.Sourced} {name : String} :
    Supplied rec (.runNeedWhileRound (.builtin b) ctx env cells name) s v ↔
      ∃ n t, (rec.applyBuiltinCountedResolved b
        (cells.map fun (address, source?) => { need := address, source? := source? }) ctx env).runState s =
          (.ok (v, n), t) := by
  refine suppliedBy_withCtx.trans ((suppliedBy_bind (m := rec.applyBuiltinCountedResolved b _ ctx env)).trans ?_)
  have split : ∀ {w : Result} {t : EvalState},
      SuppliedBy (fun view => At.WhileRound.ofSupply view [w]) t v ↔ v = w := fun {w t} => by
    refine (suppliedBy_last (f := fun view => At.splitContSlots view [w])
      (seq_bind _ _ (seq_bind _ _ (Proofs.KatLang.BooleanOperands.asked w)
        (fun o => by cases o <;> exact seq_const _)) (fun _ => seq_const _))).trans ?_
    refine (flag_tests w).supplied.trans ⟨?_, .inl⟩
    rintro (h | ⟨_, _, h⟩)
    · exact h
    · exact absurd h (not_suppliedBy_const _)
  constructor
  · rintro ⟨⟨w, n⟩, t, hr, h⟩
    obtain rfl := split.mp h
    exact ⟨n, t, hr⟩
  · rintro ⟨n, t, hr⟩
    exact ⟨(v, n), t, hr, split.mpr rfl⟩

end Collections

end KatLang.BooleanOperands
