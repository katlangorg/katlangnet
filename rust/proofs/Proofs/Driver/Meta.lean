import Proofs.Driver.ReadLevels
import Proofs.Driver.PatternSuffix
import Proofs.Driver.DeclarationHeads
import Proofs.Driver.Actions
import Proofs.Driver.RowEnd
import Proofs.Driver.StructuralPatterns
import Proofs.Driver.PatternStarts

/-! Proof of both contextual meta outcomes, including the recovery report extent. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action} {item : Pat} {s : source.Span}

def checkMeta (w : SourceFile) (s : source.Span) (item : Pat) : Judgement Pat := do
  if let .bind loc .fixed := item then return .bind loc .metaRef
  issue .InvalidMeta (across s (← preceding w.s).span)
  pure item

theorem metaBadRule (bad : fixed item = false) :
    Read w (checkMeta w s item) a
      (said a (Grammar.report .InvalidMeta (across s (w.s.previous a.index).span))) item := by
  cases item with
  | bind x k => cases k <;> first | contradiction | exact .view (.view (.pass (.value _ _)))
  | _ => exact .view (.view (.pass (.value _ _)))

theorem metaGoodRule (good : fixed item = true) : ∃ loc, item = .bind loc .fixed := by
  cases item with
  | bind x k => cases k <;> first | contradiction | exact ⟨_,rfl⟩
  | _ => contradiction

theorem patMeta {i : Nat} (rec' : PatAtoms w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (identToken : (w.s.word p.index).kind = .Identifier) (use' : asMeta w p = true) :
    PatRun w r m p id vs ys (identifierPattern w.s) (fun u => Parser.identifier_pattern u w.text id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let a := advancePoint w p
  let q := Machine.take m op
  have ne : op.kind ≠ .EndOfFile := by simp [op,identToken]
  have first := h.toAt.advance ne
  have adv : p.index < a.index := by unfold a;rw [consumedIndex ne];omega
  have step := startMeta h budget identToken use' live entry
  have pre := (Motion.consume w p).weaken (by decide : 0 ≤ 6)
  have grant : Allows w q a (metaTop p w id vs :: ys) (vs.val.length+24) :=
    childGrant (v := take w p m.input) budget pre adv first.limit (by simp)
  have valid : Into w r q a id vs := ⟨h.reading first rfl rfl,h.slot,h.index⟩
  unfold identifierPattern
  apply follows (eat _ _)
  apply follows (pos _ _)
  simp only [asMeta] at use'
  rw [ite_eq_left use']
  change Runs _ _ _ _ (part .pattern >>= checkMeta w op.span) _ _
  apply Runs.earlier _ step
  apply (rec' (toNext lo (pre.stricter adv)) valid grant).seq
  intro y b x done
  cases fixed' : fixed x with
  | true =>
    obtain ⟨loc,rfl⟩ := metaGoodRule fixed'
    obtain ⟨t,put,ok⟩ := promoteFixed (xs := ys) done h.slot op.span
    exact .done put (.value _ _) (WroteOne.before (v := take w p m.input) ok pre adv)
  | false =>
    have reserve : Allows w y b ys 1 := grant.after done.paid done.forward done.limit
      (by simp [pieces_single];omega)
    obtain ⟨z,put,ok⟩ := metaReject (m := m) (xs := ys) done fixed' ne (reserve.space le_rfl)
    exact .done put (metaBadRule fixed') ok

end

/-! Recovery over invalid braces ends at the first return to balance. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

def debts (ts : List Token) := ts.countP (fun t => opener t.kind)
def credits (ts : List Token) := ts.countP (fun t => terminal t.kind)

def delta (d : Usize) (k : Kind) :=
  if opener k then Layout.inc d
  else if terminal k then core.num.Usize.saturating_sub d 1#usize else d

/-- An unmatched opener increases the debt by one. A closer of any
spelling cancels a single debt. There is no stack of expected shapes
inside an invalid brace pattern. -/
theorem debtUpdate {ts : List Token} {d : Usize} (eq : debts ts = credits ts + d.val)
    (live : 0 < d.val) (room : d.val < Usize.max) (x : Token) :
    debts (ts++[x]) = credits (ts++[x]) + (delta d x.kind).val ∧
      (delta d x.kind).val ≤ d.val+1 := by
  have separate : opener x.kind = true → terminal x.kind = false := by
    cases x.kind <;> decide
  simp only [debts,credits] at eq ⊢
  simp only [List.countP_append,List.countP_singleton,delta]
  split
  next yes => simp [separate yes,Layout.inc_val d room];omega
  next no =>
    split <;> simp [*, sub_val];omega

set_option maxHeartbeats 1500000 in
theorem braceReduce (h : Cursor w p v) (more : (w.s.word p.index).kind ≠ .EndOfFile)
    {d : Usize} (pos : 0 < d.val) :
    Parser.missing_pattern_loop1 v d = Parser.missing_pattern_loop1 (take w p v)
      (delta d (w.s.word p.index).kind) := by
  rw [Parser.missing_pattern_loop1]
  simp [UScalar.lt_equiv,pos,h.check,more,h.advance]
  cases k : (w.s.word p.index).kind <;>
    simp [close_eq,delta,opener,terminal,Layout.inc,lift,take]
  exact False.elim (more k)

theorem braceLoop (p : Point) (v : Reader) (d : Usize) (seen : List Token)
    (h : At w r t p v) (eq : debts seen = credits seen + d.val) (bound : d.val ≤ p.index) :
    ∃ z, Parser.missing_pattern_loop1 v d = .ok z ∧
      At w r t (beyond w.s p (untilBalanced seen (remaining w.s p))) z := by
  by_cases zero : d.val = 0
  · have stop : unclosed seen = false := by
      unfold unclosed
      change decide (debts seen > credits seen) = false
      rw [eq,zero];simp
    rw [balancedStop stop]
    refine ⟨v,?_,h⟩
    rw [Parser.missing_pattern_loop1];simp [UScalar.lt_equiv,zero]
  have pos : 0 < d.val := by omega
  by_cases eof : (w.s.word p.index).kind = .EndOfFile
  · refine ⟨v,?_,?_⟩
    · rw [Parser.missing_pattern_loop1];simp [UScalar.lt_equiv,pos,h.check,eof]
    simp [beyond,remainingEnd eof];exact h
  have open' : unclosed seen = true := by
    change decide (debts seen > credits seen) = true
    rw [decide_eq_true_iff,eq];omega
  have step := h.advance eof
  have move := consumedIndex eof
  obtain ⟨update,small⟩ := debtUpdate eq pos (by have := h.light;have := platform;omega)
    (w.s.word p.index)
  rw [braceReduce h.toCursor eof pos,remainingMore h.toCursor eof,
    balancedMore open',beyondMore h.toCursor eof]
  exact braceLoop (advancePoint w p) _ _ _ step update (by omega)
termination_by w.s.page.words.length - p.index
decreasing_by have := h.more eof;omega

end

/-! Illegal patterns still contribute one placeholder. Recovery consumes an invalid region and leaves unmatched outer closers available. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

theorem Motion.fill (w : SourceFile) (p : Point) (l : Option Line) :
    Motion p (Driver.filled p (replacement w p l)) 0 := by
  cases eq : replacement w p l with
  | none => exact .stay _
  | some x => exact ⟨le_rfl,mark_step eq,le_rfl,rfl,rfl,rfl,rfl⟩

theorem patBad (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23)) :
    PatRun w r m p id vs ys (invalidPattern w.s (w.s.word p.index))
      (fun a => Parser.missing_pattern a id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let msg := Grammar.report (.UnexpectedPattern op.kind) op.span
  let a := said p msg
  obtain ⟨n,issue,done⟩ := h.issue (budget.space (by omega)) (.UnexpectedPattern op.kind) op.span
  have here : Reader.here m.input (.UnexpectedPattern op.kind) =
      .ok {m.input with notes := n} := by simp [Reader.here,h.current];exact issue
  have paid := Motion.report p msg
  unfold invalidPattern
  by_cases stop : Grammar.boundary op.kind = true
  · rw [ite_eq_left stop]
    apply follows (substitute _ _ _)
    obtain ⟨get,after⟩ := h.fill none
    have reserved := Motion.fill w p none
    cases bad : replacement w p none with
    | some x =>
      rw [bad] at get after reserved
      apply finishHole h budget (reserved.weaken (by decide)) (fun no => by
        exact False.elim (Bool.noConfusion (stop.symm.trans no))) after live entry
      intro s
      simp only [op] at stop
      simp [Parser.missing_pattern,h.current,patStop,stop,get,core.option.Option.is_some]
    | none =>
      rw [bad] at get
      have notBrace : op.kind ≠ .LBrace := by intro k;rw [k] at stop;contradiction
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      apply follows (error _ _ _ _)
      rw [ite_eq_right notBrace]
      have missed : Grammar.boundary op.kind = false → False := by simp [stop]
      change Reader.stand_in m.input none = .ok (none,m.input) at get
      cases term : terminal op.kind with
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,ite_false]
        apply finishHole h budget (paid.weaken (by decide)) (fun no => False.elim (missed no))
          done live entry
        intro s
        change Grammar.boundary (w.s.word p.index).kind = true at stop
        simp only [op] at notBrace here term
        simp [Parser.missing_pattern,h.current,patStop,stop,get,core.option.Option.is_some,here,
          Layout.sameKind,notBrace,close_eq,term]
        by_cases last : (w.s.word p.index).kind = .EndOfFile <;> simp [last]
      | false =>
        simp only [Bool.not_false,ite_true]
        have ne : op.kind ≠ .EndOfFile := by intro k;rw [k] at term;contradiction
        apply follows (discard _ _)
        obtain ⟨skip,ok⟩ := done.skip ne
        have movement := (paid.trans (Motion.consume w a)).trans (Motion.own w _)
        apply finishHole h budget (movement.weaken (by decide)) (fun no => False.elim (missed no))
          ok live entry
        intro s
        simp only [op] at stop notBrace here term ne
        simp [Parser.missing_pattern,h.current,patStop,stop,get,core.option.Option.is_some,here,
          Layout.sameKind,notBrace,close_eq,term,ne,skip]
  rw [ite_eq_right stop]
  have term : terminal op.kind = false := by simp [Grammar.boundary] at stop;exact stop.1
  have ne : op.kind ≠ .EndOfFile := by intro k;rw [k] at term;contradiction
  apply follows (error _ _ _ _)
  have progress : p.index < (advancePoint w a).index := by rw [consumedIndex (p := a) ne];exact Nat.lt_succ_self _
  by_cases brace : op.kind = .LBrace
  · rw [ite_eq_left brace]
    apply follows (pos _ _)
    let len := discardCount (remaining w.s a)
    apply follows (wordsRead w a len)
    apply follows (own _ _)
    have early := done.advance ne
    obtain ⟨z,run,ok⟩ := braceLoop (advancePoint w a) _ 1#usize [op] early
      (by simp [debts,credits,brace,opener,terminal]) (by rw [consumedIndex (p := a) ne];simp)
    have eq : beyond w.s a len = beyond w.s (advancePoint w a)
        (untilBalanced [op] (remaining w.s (advancePoint w a))) := by
      unfold len
      rw [remainingMore done.toCursor ne,discardHead,beyondMore done.toCursor ne];rfl
    rw [←eq] at ok
    obtain ⟨claim,final⟩ := ok.own
    have forward : p.index < (beyond w.s a len).index := by
      rw [eq];exact progress.trans_le (beyondMotion w (advancePoint w a) _).progress
    apply finishHole h budget ((paid.trans (beyondMotion w a len)).trans (Motion.own w _) |>.weaken (by decide))
      (fun _ => forward) final live entry
    intro s
    simp only [op] at stop here brace
    simp [Parser.missing_pattern,h.current,patStop,stop,here,Layout.sameKind]
    simp [brace,done.toCursor.advance,run,claim]
  rw [ite_eq_right brace]
  simp only [op] at term
  simp only [term,Bool.not_false,ite_true]
  apply follows (discard _ _)
  obtain ⟨skip,ok⟩ := done.skip ne
  have movement := (paid.trans (Motion.consume w a)).trans (Motion.own w _)
  apply finishHole h budget (movement.weaken (by decide)) (fun _ => progress) ok live entry
  intro s
  simp only [op] at stop brace here ne
  simp [Parser.missing_pattern,h.current,patStop,stop,here,Layout.sameKind,brace,close_eq,term,ne,skip]

end

/-! Pattern dispatch with one depth charge per initial atom. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

set_option maxHeartbeats 1500000 in
theorem innerPattern {i : Nat} (rec' : PatAtoms w (i+1)) (lists : PatLists w (i+1))
    (lo : i ≤ positionOf p) (h : Into w r m p id vs)
    (budget : Allows w m p ys (vs.val.length+23)) :
    InnerPat w r m p id vs ys := by
  by_cases literal : (w.s.word p.index).kind = .Number ∨ (w.s.word p.index).kind = .StringLiteral ∨
      (w.s.word p.index).kind = .KeywordTrue ∨ (w.s.word p.index).kind = .KeywordFalse
  · exact literalPattern h (Into.room budget (by decide)) literal
  have bad := patBad h budget
  unfold InnerPat
  cases k : (w.s.word p.index).kind
  case Identifier =>
    have step : PatRun w r m p id vs ys (identifierPattern w.s) (fun u => Parser.identifier_pattern u w.text id) :=
      if used : asMeta w p = true then patMeta rec' lo h budget k used else patIdentifier h budget k used
    simp only [bodyPat,k]
    exact step.via (by intro;simp [Parser.atom,h.current,k])
  case Tilde =>
    simp only [bodyPat,k]
    exact (patGrace rec' lo h budget k).via (by intro;simp [Parser.atom,h.current,k])
  case Star =>
    simp only [bodyPat,k]
    exact (patCollect rec' lo h budget k).via (by intro;simp [Parser.atom,h.current,k])
  case Minus =>
    simp only [bodyPat,k]
    exact (patMinus h budget k).via (by intro;simp [Parser.atom,h.current,k])
  case LParen =>
    simp only [bodyPat,k]
    exact patStructural lists lo h budget (.inl k)
  case LBracket =>
    simp only [bodyPat,k]
    exact patStructural lists lo h budget (.inr k)
  all_goals try solve | simp [k] at literal
  all_goals
    simp only [bodyPat,k]
    exact bad.via (by intro;simp [Parser.atom,h.current,k])

theorem patAtomRule {i : Nat} (rec' : PatAtoms w (i+1)) (lists : PatLists w (i+1)) :
    PatAtoms w i := by
  intro r p m xs id vs lo h budget
  apply Runs.child
  change Runs _ _ _ _ (patternTerm w.s) _ _
  unfold patternTerm
  apply weightedPattern h budget
  intro next start frame ys live entry
  apply follows (look _ _)
  have grant : Allows w (enterOne m) (nested p) (.Exit::xs) (vs.val.length+23) := by
    change Allows w m p (.Exit::xs) (vs.val.length+23)
    apply budget.small; simp;omega
  exact innerPattern (p := nested p) rec' lists lo next grant live entry

end

end RustM3.Driver
