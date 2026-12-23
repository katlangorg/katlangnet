import Proofs.Driver.PatternValues
import Proofs.Driver.Progress
import Proofs.Driver.RowEnd
import Proofs.Driver.ReplacePatterns
import Proofs.Driver.DeclarationHeads

/-! A recursive pattern retry follows a nonempty prefix. The caller retains its list and the full source order. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {m q start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action} {act : Handler} {b : Point} {item : Pat}

theorem Motion.stricter {k : Nat} (pre : Motion p a k) (earlier : p.index < a.index) :
    positionOf p < positionOf a :=
  Nat.add_lt_add_of_lt_of_le earlier pre.filled

set_option maxRecDepth 4096 in
theorem WroteOne.before (done : WroteOne w r {m with input := v} a id vs q b item)
    (pre : Motion p a 6) (early : p.index < a.index) :
    WroteOne w r m p id vs q b item := by
  have move := pre.stricter early
  have order := done.forward
  refine ⟨done.toLive,⟨{done.batch.toApart with },done.batch.level,done.batch.size,done.batch.stored⟩,
    early.le.trans done.progress,pre.filled.trans done.filled,
    done.opensBack.trans pre.opens,done.depthBack.trans pre.level,fun _ => early.trans_le done.progress,
    done.ordered.left (offset_between w early.le (done.progress.trans done.limit)),?_⟩
  have old := done.paid
  have bound := pre.bill m
  change bill q b + (pieces [item] + bonus a b 350) ≤ bill m a + 768*(positionOf b-positionOf a)+24 at old
  rw [Paid,bonus,ite_eq_left (move.trans_le order)]
  omega

theorem childGrant (budget : Allows w m p ys (vs.val.length+23)) (pre : Motion p a 6)
    (early : p.index < a.index) (bound : a.index ≤ w.s.page.words.length)
    (one : xs.length ≤ ys.length+1) :
    Allows w {m with input := v} a xs (vs.val.length+24) := by
  have move := pre.stricter early
  apply budget.after (cost := 0) (result := 3) _ move.le bound (by omega)
  rw [Paid,billInput]
  have := pre.bill m
  omega

theorem nextPat {i : Nat} (rec' : PatAtoms w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (pre : Motion p a 6) (early : p.index < a.index) (after : At w r m.tree a v)
    (live : start.input.stopped = false) (entry : Invokes w start frame xs m ys act)
    (step : ∀ s, act {m with stack := s} =
      Parser.schedule_pattern {m with stack := s,input := v} (.Atom id)) :
    Runs w start a (frame::xs) (part .pattern) ys (WroteOne w r m p id vs) := by
  have valid : Into w r {m with input := v} a id vs :=
    ⟨h.reading after pre.holes pre.assignments,h.slot,h.index⟩
  have grant := childGrant (v := v) (xs := ys) budget pre early after.limit (Nat.le_succ ys.length)
  have run := rec' (toNext lo (pre.stricter early)) valid grant
  apply Runs.earlier (run.map fun _ _ _ done => WroteOne.before done pre early)
  apply entry.step live
  intro s rest
  obtain ⟨t,put,stack⟩ := Machine.push rest (.Pattern (.Atom id)) (budget.slots (k := 1) (by omega))
  exact ⟨t,stack,by simp [step,Parser.schedule_pattern,put]⟩

end

/-! A written binder contributes one item, including when its name is reserved. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action} {act : Handler}

theorem finishBinding (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (motion : Motion p a 5) (advance : p.index < a.index)
    (after : At w r m.tree a v) (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys act)
    {s : source.Span} (loc : RangeAt (offset w p.index) (offset w a.index) s)
    (strict : s.start.val < s.end.val) (b : raw.Binder)
    (step : ∀ t, act {m with stack := t} = Parser.binding {m with stack := t,input := v} w.text id s b) :
    Runs w start a (frame::xs) (bindPattern w.s s (Storage.binding b)) ys
      (WroteOne w r m p id vs) := by
  obtain ⟨c,z,get,read,bound,ends,same⟩ := after.binding
    (motion.space (budget.space (k := 6) (by omega)) le_rfl) s loc.2.1 (loc.2.2.trans (offset_end _ _))
  have position : RangeAt (offset w p.index) (offset w c.index) s := by rwa [same]
  obtain ⟨t,put,wrote⟩ := putPlain h (Into.room budget (by decide)) (Label.bind (b := ⟨s,b⟩))
    rfl rfl ⟨position,strict⟩ (motion.trans ends.motion) (fun _ => by rwa [same]) bound
  unfold bindPattern
  apply follows read
  refine .done (entry.keep live ?_) (.value _ _) wrote
  intro u
  rw [step]
  simp [Parser.binding,get,put]

end

/-! Illegal Grace in a pattern either keeps the written name or recovers at a fresh pattern. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

theorem Motion.range {i : Nat} (pre : Motion p a i)
    (ne : (w.s.word a.index).kind ≠ .EndOfFile) {b : Point}
    (after : (advancePoint w a).index ≤ b.index) (bound : b.index ≤ w.s.page.words.length) :
    RangeAt (offset w p.index) (offset w b.index) (w.s.word a.index).span := by
  have lt : a.index < b.index := by rw [consumedIndex ne] at after;omega
  exact (inRange w lt bound).widen (offset_between w pre.progress (lt.le.trans bound)) le_rfl

theorem patGrace {i : Nat} (rec' : PatAtoms w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (k : (w.s.word p.index).kind = .Tilde) :
    PatRun w r m p id vs ys (misplacedGrace w.s) (fun u => Parser.graced_pattern u w.text id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let a := advancePoint w p
  let count := tildeCount w.s a.index
  let b := shifted a count
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  have first : At w r m.tree a (take w p m.input) := h.toAt.advance ne
  obtain ⟨z,run,ok⟩ := graceRun first
  change At w r m.tree b z at ok
  have adv : p.index < a.index := by unfold a;rw [consumedIndex ne];omega
  have start' := shiftMotion a count
  have paid : Motion p b 0 := (Motion.consume w p).trans start'
  have move : p.index < b.index := adv.trans_le start'.progress
  have has : Space w p 2 := budget.space (by omega)
  have read : Read w (tildes w.s) a b count := readMarkers w a (isTilde w.s)
  unfold misplacedGrace
  apply follows (eat _ _)
  apply follows read
  apply follows (look _ _)
  apply follows (pos _ _)
  by_cases identToken : (w.s.word b.index).kind = .Identifier ∧ w.s.same b.index = true
  · rw [ite_eq_left identToken]
    apply follows (eat _ _)
    have notEnd : (w.s.word b.index).kind ≠ .EndOfFile := by simp [identToken.1]
    let c := advancePoint w b
    have second : At w r m.tree c (take w b z) := ok.advance notEnd
    obtain ⟨n,y,next,after,get⟩ := suffixRun second .Tilde (.inr rfl)
    apply follows next
    apply follows (lastWord _ _)
    apply follows (error _ _ _ _)
    let loc := across op.span (w.s.previous (shifted c n).index).span
    have earlier := shiftMotion c n
    have cost := (paid.trans (Motion.consume w b)).trans earlier
    obtain ⟨t,put,done⟩ := after.issue (cost.space has (by decide)) .GraceInHead loc
    apply finishBinding h budget ((cost.trans (Motion.report _ _)).weaken (by decide))
      (move.trans_le ((Motion.consume w b).progress.trans earlier.progress)) done live entry
      (paid.range notEnd earlier.progress after.limit) (wordWidth w notEnd) .Fixed
    intro s
    specialize get {m with stack := s}
    simp only [take] at get run
    simp only [op,loc] at put
    simp [Parser.graced_pattern,h.toCursor.advance,run,ok.current,Layout.sameKind,identToken.1,ok.line,identToken.2,
      ok.toCursor.advance,get,after.before,put]
  rw [ite_eq_right identToken]
  apply follows (lastWord _ _)
  apply follows (error _ _ _ _)
  let loc := across op.span (w.s.previous b.index).span
  obtain ⟨n,put,done⟩ := ok.issue (paid.space has (by decide)) .GraceInHead loc
  have cost := (paid.trans (Motion.report b (Grammar.report .GraceInHead loc))).weaken (by decide : 0+1 ≤ 6)
  simp only [take] at run
  cases stop : Grammar.boundary (w.s.word b.index).kind with
  | true =>
    apply finishHole h budget cost (fun _ => move) done live entry
    intro s
    by_cases id' : (w.s.word b.index).kind = .Identifier
    · have off := Bool.eq_false_iff.mpr (fun x => identToken ⟨id',x⟩)
      simp only [loc,op] at put
      simp [Parser.graced_pattern,h.toCursor.advance,run,ok.current,Layout.sameKind,id',ok.line,off,
        ok.before,patStop,put]
      rw [id'] at stop
      simp [stop]
    simp [Parser.graced_pattern,h.toCursor.advance,run,ok.current,Layout.sameKind,id',ok.before,
      patStop,stop,op,loc] at put ⊢
    simp [put]
  | false =>
    apply nextPat rec' lo h budget cost move done live entry
    intro s
    by_cases id' : (w.s.word b.index).kind = .Identifier
    · have off := Bool.eq_false_iff.mpr (fun x => identToken ⟨id',x⟩)
      simp only [loc,op] at put
      simp [Parser.graced_pattern,h.toCursor.advance,run,ok.current,Layout.sameKind,id',ok.line,off,
        ok.before,patStop,put]
      rw [id'] at stop
      simp [stop]
    simp [Parser.graced_pattern,h.toCursor.advance,run,ok.current,Layout.sameKind,id',ok.before,
      patStop,stop,op,loc] at put ⊢
    simp [put]

end

/-! Collecting patterns distinguish attached, detached, repeated and missing markers, with retries only after progress. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

set_option maxHeartbeats 1500000 in
theorem patCollect {i : Nat} (rec' : PatAtoms w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (k : (w.s.word p.index).kind = .Star) :
    PatRun w r m p id vs ys (collectPattern w.s) (fun u => Parser.collecting u w.text id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let a := advancePoint w p
  let count := starCount w.s a.index
  let b := shifted a count
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  have first : At w r m.tree a (take w p m.input) := h.toAt.advance ne
  have adv : p.index < a.index := by unfold a;rw [consumedIndex ne];omega
  have pre : Motion p a 0 := Motion.consume w p
  have has : Space w p 2 := budget.space (by omega)
  have read : Read w (stars w.s) a b count := readMarkers w a (isStar w.s)
  unfold collectPattern
  apply follows (eat _ _)
  by_cases repeated : (w.s.word a.index).kind = .Star
  · have next : (w.s.word a.index).kind ≠ .EndOfFile := by simp [repeated]
    have many : count > 0 := by
      unfold count starCount
      rw [runMore (test := isStar w.s) (first.more next) (by simp [isStar,repeated])]
      omega
    obtain ⟨z,run,ok⟩ := starRun (f := Parser.collecting_loop) first
      (by intro v;rw [Parser.collecting_loop])
    change At w r m.tree b z at ok
    have paid : Motion p b 0 := pre.trans (shiftMotion a count)
    have move : p.index < b.index := adv.trans_le (shiftMotion a count).progress
    apply follows read
    apply follows (look _ _)
    rw [ite_eq_left many]
    by_cases identToken : (w.s.word b.index).kind = .Identifier
    · rw [ite_eq_left identToken]
      apply follows (eat _ _)
      apply follows (error _ _ _ _)
      have end' : (w.s.word b.index).kind ≠ .EndOfFile := by simp [identToken]
      let loc := (w.s.word b.index).span
      have after := ok.advance end'
      have cost := paid.trans (Motion.consume w b)
      obtain ⟨n,put,done⟩ := after.issue (cost.space has (by decide)) (.RepeatedCollect loc)
        (across op.span loc)
      apply finishBinding h budget ((cost.trans (Motion.report _ _)).weaken (by decide))
        (move.trans_le (Motion.consume w b).progress) done live entry
        (paid.range end' le_rfl after.limit) (wordWidth w end') .Fixed
      intro s
      simp only [take,op,loc] at run put
      have check := first.check .Star
      simp only [take] at check
      simp only [across] at put
      simp [Parser.collecting,h.toCursor.advance,check,repeated,run,ok.check,identToken,ok.toCursor.advance,
        reader.through,put]
    rw [ite_eq_right identToken]
    apply follows (lastWord _ _)
    apply follows (error _ _ _ _)
    obtain ⟨n,put,done⟩ := ok.issue (paid.space has (by decide)) .MissingCollectName
      (across (w.s.word p.index).span (w.s.previous b.index).span)
    apply finishHole h budget ((paid.trans (Motion.report _ _)).weaken (by decide))
      (fun _ => move) done live entry
    intro s
    have check := first.check .Star
    simp only [take] at check run
    simp [Parser.collecting,h.toCursor.advance,check,repeated,run,ok.check,identToken,ok.before,put]
  have zero : count = 0 := runStop (test := isStar w.s) (by simp [isStar,repeated])
  unfold b at read
  rw [zero,shiftStart] at read
  apply follows read
  apply follows (look _ _)
  rw [ite_eq_right (by decide : ¬0 > 0)]
  have check := first.check .Star
  have current := first.current
  simp only [take] at check current
  by_cases identToken : (w.s.word a.index).kind ≠ .Identifier
  · rw [ite_eq_left identToken]
    apply follows (error _ _ _ _)
    obtain ⟨n,put,done⟩ := first.issue (pre.space has (by decide)) .MissingCollectName (w.s.word p.index).span
    have cost := pre.trans (Motion.report a (Grammar.report .MissingCollectName (w.s.word p.index).span))
    simp only [take] at put
    by_cases again : (w.s.word a.index).line = (w.s.word p.index).line ∧
        Grammar.boundary (w.s.word a.index).kind = false
    · rw [ite_eq_left again]
      apply nextPat rec' lo h budget (cost.weaken (by decide)) adv done live entry
      intro s
      simp [Parser.collecting,h.toCursor.advance,check,repeated,current,Layout.sameKind,identToken,put,
        again.1,patStop,again.2,take]
    rw [ite_eq_right again]
    apply finishHole h budget (cost.weaken (by decide)) (fun _ => adv) done live entry
    intro s
    by_cases same : (w.s.word a.index).line = (w.s.word p.index).line
    · have stop : Grammar.boundary (w.s.word a.index).kind = true :=
        Bool.eq_true_of_not_eq_false (fun x => again ⟨same,x⟩)
      simp [Parser.collecting,h.toCursor.advance,check,repeated,current,Layout.sameKind,identToken,put,
        same,patStop,stop,take]
    simp [Parser.collecting,h.toCursor.advance,check,repeated,current,Layout.sameKind,identToken,put,same,take]
  rw [ite_eq_right identToken]
  apply follows (eat _ _)
  have ik := not_not.mp identToken
  have end' : (w.s.word a.index).kind ≠ .EndOfFile := by simp [ik]
  have pull := first.toCursor.advance
  simp only [take] at pull
  let c := advancePoint w a
  have second : At w r m.tree c (take w a (take w p m.input)) := first.advance end'
  have cost := pre.trans (Motion.consume w a)
  have move : p.index < c.index := adv.trans_le (Motion.consume w a).progress
  let identToken' := w.s.word a.index
  by_cases tight : adjacent op identToken' = true
  · have attach : lexer.attached (w.s.word p.index) (w.s.word a.index) = .ok true :=
      (adjacency _ _).trans (congrArg _ tight)
    rw [ite_eq_right (by simp [tight] : ¬(!adjacent op identToken') = true)]
    obtain ⟨n,y,next,after,get⟩ := suffixRun second .Tilde (.inr rfl)
    apply follows next
    have earlier := shiftMotion c n
    have grant := cost.trans earlier
    have range := pre.range end' earlier.progress after.limit
    have strict := wordWidth w end'
    have elapsed := move.trans_le earlier.progress
    simp only [take] at get
    by_cases tilde : n > 0
    · rw [ite_eq_left tilde]
      apply follows (error _ _ _ _)
      obtain ⟨u,put,done⟩ := after.issue (grant.space has (by decide)) .GraceOnCollector
        (w.s.word a.index).span
      apply finishBinding h budget ((grant.trans (Motion.report _ _)).weaken (by decide))
        elapsed done live entry range strict (.Collect op.span)
      intro s
      simp [Parser.collecting,h.toCursor.advance,check,current,Layout.sameKind,ik,pull,
        attach,get {m with stack := s},tilde,put,op]
    rw [ite_eq_right tilde]
    apply finishBinding h budget (grant.weaken (by decide))
      elapsed after live entry range strict (.Collect op.span)
    intro s
    simp [Parser.collecting,h.toCursor.advance,check,current,Layout.sameKind,ik,pull,
      attach,get {m with stack := s},tilde,op]
  have detached : lexer.attached (w.s.word p.index) (w.s.word a.index) = .ok false :=
    (adjacency _ _).trans (congrArg _ (Bool.eq_false_iff.mpr tight))
  rw [ite_eq_left (by simp [tight] : (!adjacent op identToken') = true)]
  apply follows (error _ _ _ _)
  obtain ⟨n,put,done⟩ := second.issue (cost.space has (by decide))
    (.DetachedCollect identToken'.span) (across op.span identToken'.span)
  apply finishBinding h budget ((cost.trans (Motion.report _ _)).weaken (by decide)) move done
    live entry (pre.range end' le_rfl second.limit) (wordWidth w end') .Fixed
  intro s
  simp only [take,op,identToken',across] at put
  simp [Parser.collecting,h.toCursor.advance,check,current,Layout.sameKind,ik,pull,
    detached,reader.through,put,take]

end

end RustM3.Driver
