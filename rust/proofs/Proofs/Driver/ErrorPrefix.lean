import Proofs.Driver.Step
import Proofs.Driver.PatternStarts

/-! A lower bound on errors is inherited through every pattern premise. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {p a : Point}

variable {x : Pat}

variable {α β : Type} {n : Nat} {s : Source} {f : α → Judgement β} {act : Judgement α}

/-- Pattern subderivations call only other pattern productions. -/
inductive HeadPart : {α : Type} → Category α → Prop where
  | one : HeadPart Category.pattern
  | many : HeadPart Category.patterns

/-- An inherited lower bound for the number of unreserved errors.
This makes the later test for a damaged head independent of the order
in which its levels are laid out in storage. -/
inductive Maintained (n : Nat) : {α : Type} → Judgement α → Prop where
  | value {α : Type} (x : α) : Maintained n (.result x)
  | stop {α : Type} : Maintained n (.halt : Judgement α)
  | no {α : Type} : Maintained n (.excluded : Judgement α)
  | view {α : Type} {k : Point → Judgement α} :
    (∀ p, n ≤ p.errors → Maintained n (k p)) → Maintained n (.inspect k)
  | pass {α : Type} {p : Point} {k : Judgement α} :
    n ≤ p.errors → Maintained n k → Maintained n (.pass p k)
  | use {α β : Type} {c : Category β} {k : β → Judgement α} :
    HeadPart c → (∀ x, Maintained n (k x)) → Maintained n (.need c k)

theorem Maintained.seq (h : Maintained n act) (k : ∀ x, Maintained n (f x)) :
    Maintained n (act >>= f) := by
  change Maintained n (join f act)
  induction h generalizing β with
  | value a => exact k a
  | stop => exact .stop
  | no => exact .no
  | view _ ih => exact .view fun p hp => ih p hp k
  | pass hp _ ih => exact .pass hp (ih k)
  | use c _ ih => exact .use c fun x => ih x k

def finalCount {α} : Conclusion Point α → Nat
  | .endOf p _ | .halted p => p.errors

theorem inherited
    (safe : ∀ {α} {c : Category α}, HeadPart c → Maintained n (syntaxRules s c))
    {out : Conclusion Point α} (d : Derives (syntaxRules s) act p out)
    (bound : n ≤ p.errors) (h : Maintained n act) : n ≤ finalCount out := by
  induction d with
  | value | stop => exact bound
  | view _ ih => cases h with | view k => exact ih bound (k _ bound)
  | pass _ ih => cases h with | pass val rest => exact ih val rest
  | use _ _ ih rest =>
    cases h with
    | use c k => exact rest (ih bound (safe c)) (k _)
  | blocked _ ih => cases h with | use c _ => exact ih bound (safe c)

end

/-! Consumption, substitution and ordered reports preserve earlier errors. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {t : raw.Tree} {p a : Point}

variable {x : Pat}

variable {n : Nat} {s : Source}

theorem countMore (p : Point) (ms : List Message) :
    p.errors ≤ Point.errors {p with notes := p.notes ++ ms} := by
  simp [Point.errors,List.countP_append]

theorem grows {m : Message} (b : n ≤ p.errors) : n ≤ (said p m).errors :=
  b.trans (countMore p [m])

theorem stableIssue (n : Nat) (why : Problem) (loc : source.Span) (simple : Plain why) :
    Maintained n (issue why loc simple) :=
  .view fun _ h => .pass (grows h) (.value _)

theorem stableConsume (s : Source) (n : Nat) : Maintained n (consume s) :=
  .view fun _ h => .pass h (.value _)

theorem stableSubstitute (s : Source) (n : Nat) (l : Option Line) :
    Maintained n (Grammar.substitute s l) := by
  unfold Grammar.substitute
  apply Maintained.view
  intro p h
  dsimp only [join]
  split <;> first | exact .value _ | split <;> first | exact .value _ | exact .pass h (.value _)

theorem stableSeparate (s : Source) (n : Nat) (t : Token) (why : Problem) (simple : Plain why) :
    Maintained n (separate s t why simple) := by
  unfold separate
  apply Maintained.view
  intro p h
  dsimp only [join]
  split
  · exact .value _
  refine .pass h ?_
  dsimp only [join]
  split
  · apply Maintained.seq (stableSubstitute _ _ _)
    intro x
    split
    · exact .value _
    exact stableIssue _ _ _ _
  exact stableIssue _ _ _ _

theorem stableBinding (s : Source) (n : Nat) (id : source.Span) :
    Maintained n (Grammar.binding s id) := by
  unfold Grammar.binding
  split
  · exact .view fun _ h => .pass h (stableIssue _ _ _ _)
  exact .value _

theorem stableExpect (s : Source) (n : Nat) (k : Kind) : Maintained n (expect s k) := by
  unfold expect
  apply Maintained.view
  intro p _
  dsimp only [join]
  split
  · exact .view fun _ h => .pass h (.value _)
  exact stableIssue _ _ _ _

theorem stableTake (s : Source) (n k : Nat) : Maintained n (takeWords s k) := by
  apply Maintained.view
  intro p h
  have eq : ∀ (words : List Token) (a : Point), (words.foldl Point.advance a).errors = a.errors := by
    intro words
    induction words with
    | nil => exact fun _ => rfl
    | cons x xs ih => exact fun a => ih (a.advance x)
  exact .pass (by rw [eq];exact h) (.value _)

end

/-! A declaration with more than one output star gets one report over the complete run. -/

section

open diagnostics lexer reader Grammar parser signatures declarations

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {c : Bool}

def laterMarker (s : Source) (id : source.Span) (clause : Bool)
    (first : Token) (n : Nat) : Judgement (Option source.Span) := do
  if 1 < n then issue (.RepeatedOutput id clause) (across first.span (← preceding s).span)
  pure (some first.span)

def endMarker (m : Parser) (v : Reader) (id : source.Span) (clause : Bool) (first : Token) :
    Result ((Option source.Span) × Parser) := do
  let more ← Reader.is v .Star
  if more then
    let r ← Parser.output_marker_loop v
    let t ← Reader.prev r
    let extent ← reader.through first.span t.span
    let z ← Reader.error r (.RepeatedOutput id clause) extent
    Result.ok (some first.span,{m with input := z})
  else Result.ok (some first.span,{m with input := v})

theorem markerTail (h : At w r m.tree p v) (room : Space w p) (id : source.Span)
    (c : Bool) (first : Token) :
    let n := starCount w.s p.index
    ∃ a z, (∀ stack, endMarker {m with stack := stack} v id c first =
      .ok (some first.span,{m with input := z,stack := stack})) ∧
      Read w (laterMarker w.s id c first (n+1)) (shifted p n) a (some first.span) ∧
      At w r m.tree a z ∧ Motion p a 1 ∧ p.errors ≤ a.errors ∧ a.index = p.index+n := by
  let n := starCount w.s p.index
  by_cases star : (w.s.word p.index).kind = .Star
  · have more : (w.s.word p.index).kind ≠ .EndOfFile := by simp [star]
    have many : 1 < n+1 := by
      unfold n starCount
      rw [runMore (test := isStar w.s) (h.more more) (by simp [isStar,star])]
      omega
    obtain ⟨z,run,ok⟩ := starRun (f := Parser.output_marker_loop) h
      (by intro v;rw [Parser.output_marker_loop])
    change At w r m.tree (shifted p n) z at ok
    let msg := across first.span (w.s.previous (shifted p n).index).span
    obtain ⟨notes,put,after⟩ := ok.issue room (.RepeatedOutput id c) msg
    refine ⟨_,_,?_,?_,after,(shiftMotion _ _).trans (Motion.report _ _),grows le_rfl,rfl⟩
    · simp only [msg,across] at put
      simp [endMarker,h.check,star,run,ok.previous,reader.through,put]
    change Read w (laterMarker w.s id c first (n+1)) (shifted p n) _ _
    unfold laterMarker
    rw [ite_eq_left many]
    exact .view (.view (.pass (.value _ _)))
  have none : starCount w.s p.index = 0 := runStop (by simp [isStar,star])
  refine ⟨p,v,by simp [endMarker,h.check,star],?_,h,(Motion.stay _).weaken (by decide),le_rfl,by rw [none,Nat.add_zero]⟩
  rw [none];exact .value _ _

end

/-! Detached and repeated output markers retain independent source ranges. -/

section

open diagnostics lexer reader Grammar parser signatures declarations

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser}

set_option maxHeartbeats 1300000 in
theorem outputMark (h : At w r m.tree p m.input)
    (room : Space w p 2) (id : source.Span) (clause : Bool) :
    ∃ a z o, (∀ stack, Parser.output_marker {m with stack := stack} id clause =
      .ok (o,{m with input := z,stack := stack})) ∧
      Read w (outputMarker w.s id clause) p a o ∧
      At w r m.tree a z ∧ Motion p a 2 ∧ p.errors ≤ a.errors ∧ a.index = p.index+starCount w.s p.index := by
  let op := w.s.word p.index
  unfold outputMarker
  by_cases star : (w.s.word p.index).kind = .Star
  · have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [star]
    have first : At w r m.tree (shifted p 1) (take w p m.input) := by
      have step := h.advance ne
      rw [shiftOne ne (by simp [faultWeight,star])] at step
      exact step
    let n := starCount w.s (p.index+1)
    have many : starCount w.s p.index = n+1 :=
      runMore (test := isStar w.s) (h.more ne) (by simp [isStar,star])
    have read : Read w (stars w.s) p (shifted (shifted p 1) n) (n+1) := by
      rw [shiftNext,←many]
      exact readMarkers _ _ _
    by_cases tight : adjacent (w.s.previous p.index) (w.s.word p.index) = true
    · obtain ⟨a,z,run,grammar,ready,move,errors,idx⟩ :=
        markerTail (m := m) first (by unfold Space at *;simp only [shifted];omega) id clause op
      have attach : lexer.attached (w.s.previous p.index) op = .ok true := by
        rw [adjacency];exact congrArg _ tight
      refine ⟨a,z,some op.span,?_,?_,ready,((shiftMotion p 1).trans move).weaken (by decide),errors,by rw [many,Nat.add_comm n,←Nat.add_assoc];exact idx⟩
      · intro stack; rw [Parser.output_marker,h.check,bind_ok]
        simp only [star,decide_true,ite_true,h.previous,bind_ok,h.toCursor.advance]
        change (do
          let b ← lexer.attached (w.s.previous p.index) op
          let (r,t) ← (if b then Result.ok (take w p m.input,op) else do
            let r ← Reader.error (take w p m.input) (.DetachedOutput id clause) op.span
            Result.ok (r,op))
          endMarker {m with stack := stack} r id clause t) = _
        simpa [attach] using run stack
      apply Read.seq (look _ _)
      rw [ite_eq_right (not_not.mpr star)]
      apply Read.seq (lastWord _ _)
      apply Read.seq read
      simp only [tight,Bool.not_true,Bool.false_eq_true,ite_false]
      exact grammar
    have detached : lexer.attached (w.s.previous p.index) op = .ok false := by
      rw [adjacency];exact congrArg _ (Bool.eq_false_iff.mpr tight)
    obtain ⟨notes,put,next⟩ := first.issue (by unfold Space at *;simp only [shifted];omega)
      (.DetachedOutput id clause) op.span
    have paid := (shiftMotion p 1).trans (Motion.report _ (Grammar.report (.DetachedOutput id clause) op.span))
    obtain ⟨a,z,run,grammar,ready,move,errors,idx⟩ :=
      markerTail (m := m) next (paid.space room (by decide)) id clause op
    refine ⟨a,z,some op.span,?_,?_,ready,paid.trans move,(grows le_rfl).trans errors,by rw [many,Nat.add_comm n,←Nat.add_assoc];exact idx⟩
    · intro stack; rw [Parser.output_marker,h.check,bind_ok]
      simp only [star,decide_true,ite_true,h.previous,bind_ok,h.toCursor.advance]
      change (do
        let b ← lexer.attached (w.s.previous p.index) op
        let (r,t) ← (if b then Result.ok (take w p m.input,op) else do
          let r ← Reader.error (take w p m.input) (.DetachedOutput id clause) op.span
          Result.ok (r,op))
        endMarker {m with stack := stack} r id clause t) = _
      simpa [detached,put] using run stack
    apply Read.seq (look _ _)
    rw [ite_eq_right (not_not.mpr star)]
    apply Read.seq (lastWord _ _)
    apply Read.seq read
    simp only [Bool.eq_false_iff.mpr tight,Bool.not_false,ite_true]
    apply Read.seq (error _ _ _ _)
    exact grammar
  refine ⟨p,m.input,none,by simp [Parser.output_marker,h.check,star],?_,h,
    (Motion.stay _).weaken (by decide),le_rfl,by rw [starCount,runStop (by simp [isStar,star]),Nat.add_zero]⟩
  apply Read.seq (look _ _)
  rw [ite_eq_left star]
  exact .value _ _

end

end RustM3.Driver
