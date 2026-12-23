import Proofs.Driver.Actions

/-! Marker runs are maximal prefixes of a finite interval. Each step consumes an actual significant token. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {t : raw.Tree} {p : Point}

def shifted (p : Point) (n : Nat) := {p with index := p.index+n}

theorem runStop {s : Source} {i : Nat} {test : Nat → Bool} (deny : test i = false) :
    runLength s i test = 0 := by
  unfold runLength
  cases s.page.words.length-i <;> simp [List.range'_succ,deny]

theorem runMore {s : Source} {i : Nat} {test : Nat → Bool}
    (lt : i < s.page.words.length) (ok : test i = true) :
    runLength s i test = runLength s (i+1) test + 1 := by
  unfold runLength
  rw [show s.page.words.length-i = s.page.words.length-(i+1)+1 by omega,List.range'_succ]
  simp [List.takeWhile,ok]

theorem jointAdd (s : Source) (i n k : Nat) :
    joint s i (n+k) = (joint s i n && joint s (i+n) k) := by
  rw [joint,← List.range'_append_1,List.all_append];rfl

theorem jointStep (s : Source) (i n : Nat) :
    joint s i (n+1) = (joint s i n && adjacent (s.previous (i+n)) (s.word (i+n))) := by
  rw [jointAdd];simp [joint,List.range'_succ]

theorem readMarkers (w : SourceFile) (p : Point) (test : Nat → Bool) :
    let n := runLength w.s p.index test
    Read w (markers w.s test) p (shifted p n) n :=
  .view (.pass (.value _ _))

theorem shiftOne {t : Token} (k : t.kind ≠ .EndOfFile) (weight : faultWeight t = 0) :
    p.advance t = shifted p 1 := by simp [Point.advance,shifted,k,weight]

theorem shiftNext (p : Point) (n : Nat) : shifted (shifted p 1) n = shifted p (n+1) := by
  simp [shifted];omega

theorem shiftStart (p : Point) : shifted p 0 = p := rfl
theorem shiftDone (p : Point) (n : Nat) : Ends p (shifted p n) :=
  ⟨Nat.le_add_right _ _,le_rfl,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩

theorem previousAfter (s : Source) (i : Nat) : s.previous (i+1) = s.word i := by
  simp [Source.previous]

def isTilde (s : Source) (i : Nat) := (s.word i).kind == .Tilde && s.same i
def isStar (s : Source) (i : Nat) := (s.word i).kind == .Star

def tildeCount (s : Source) (i : Nat) := runLength s i (isTilde s)
def starCount (s : Source) (i : Nat) := runLength s i (isStar s)

end

/-! An invalid leading star consumes the entire marker run, then either parses the following unary term or leaves a hole. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser}

theorem collectStars (p : Point) (v : Reader) (h : At w r t p v) :
    ∃ z, Parser.initial_star_loop v = .ok z ∧ At w r t (shifted p (starCount w.s p.index)) z := by
  cases test : isStar w.s p.index with
  | false =>
    rw [starCount,runStop test,shiftStart]
    refine ⟨v,?_,h⟩
    rw [Parser.initial_star_loop];simp [isStar] at test
    simp [h.check,test]
  | true =>
    have on := test
    simp [isStar] at on
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [on]
    have range := h.more ne
    have child := h.advance ne
    rw [shiftOne ne (by simp [faultWeight,on])] at child
    obtain ⟨z,step,ok⟩ := collectStars _ _ child
    unfold starCount at ok ⊢
    rw [runMore range test,←shiftNext]
    refine ⟨z,?_,ok⟩
    rw [Parser.initial_star_loop]
    simp [h.check,on,h.toCursor.advance,step]
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

theorem starsPrefix (h : Live w r p m)
    (k : (w.s.word p.index).kind = .Star) (space : Space w p) :
    let msg := Grammar.report .CollectInExpression (w.s.word p.index).span
    let a := shifted (said p msg) (starCount w.s p.index)
    ∃ v z,
      Reader.error m.input .CollectInExpression (w.s.word p.index).span = .ok v ∧
      Reader.advance v = .ok (w.s.word p.index,Recovery.consumed v (w.s.word p.index)) ∧
      Parser.initial_star_loop (Recovery.consumed v (w.s.word p.index)) = .ok z ∧
      At w r m.tree a z ∧ positionOf p < positionOf a ∧ Ends p a := by
  dsimp only
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [k]
  obtain ⟨n,get,ok⟩ := h.issue space .CollectInExpression (w.s.word p.index).span
  have next := ok.advance ne
  dsimp only [said] at next
  rw [shiftOne ne (by simp [faultWeight,k])] at next
  obtain ⟨z,step,after⟩ := collectStars _ _ next
  have ct := runMore (test := isStar w.s) (h.more ne) (by simp [isStar,k])
  unfold starCount at after ⊢
  rw [ct,←shiftNext]
  refine ⟨_,z,get,ok.toCursor.advance,step,after,?_,
    ?_,le_rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  all_goals simp [positionOf,shifted,said]
  all_goals omega

end

/-! Only a syntactically continuing unary term can follow a rejected leading star. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point}

theorem leadingStar {frame : Action} {i : Nat}
    (unary : Unary w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 30)
    (k : (w.s.word p.index).kind = .Star)
    (go : Applies w m frame (fun z => Parser.initial_star z (w.s.word p.index))) :
    RunTerm w r m p xs frame (standaloneStar w.s (w.s.word p.index)) := by
  let msg := Grammar.report .CollectInExpression (w.s.word p.index).span
  let a := shifted (said p msg) (starCount w.s p.index)
  obtain ⟨v,z,get,head,tail,ok,adv,next⟩ := starsPrefix h k (budget.space (by decide))
  have read : Read w (stars w.s) (said p msg) a (starCount w.s p.index) :=
    readMarkers w (said p msg) _
  have ok' : At w r m.tree a z := ok
  have trip := Trip.fromReader h ok' next
  have charged : bill {m with input := z} a = bill m p+1 := billError m p msg
  unfold RunTerm standaloneStar
  apply Runs.inspect
  apply Runs.pass
  apply follows read
  apply Runs.inspect
  dsimp only [join]
  cases forward : Layout.unary (w.s.word a.index).kind && w.s.same a.index with
  | false =>
    obtain ⟨put,owned⟩ := ok'.own
    have front : Ends p (ownedBy w a) := {next with }
    have progress : Productive w p (ownedBy w a) := fun _ => adv
    have room := budget.nodes (by decide)
    refine .done (go.keep h.live ?_) (.view (.pass (.value _ _)))
      (placeholder h owned front progress room _)
    intro s
    simp [Parser.initial_star,get,head,tail,ok'.current,Layout.unaryStart,ok'.line,
      put,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
    cases y : Layout.unary (w.s.word a.index).kind <;> simp [y] at forward ⊢
    simp [forward]
  | true =>
    have reserve : Paid m p {m with input := z} a 30 (52+370) :=
      trip.incurs adv (by omega)
    have allow : Allows w {m with input := z} a xs 52 :=
      budget.after reserve trip.forward ok'.limit (by omega)
    have move := unary (toNext lo adv) trip.toLive allow
    have step : Steps w.text m (frame::xs) {m with input := z} (.Expr .Unary::xs) := by
      apply go.step h.live
      intro s rest
      obtain ⟨u,push,valid⟩ := Machine.push rest (.Expr .Unary)
        (by have := budget.slots (k := 1) (by decide);omega)
      obtain ⟨yes,same⟩ := Bool.and_eq_true_iff.mp forward
      exact ⟨u,valid,by simp [Parser.initial_star,get,head,tail,ok'.current,Layout.unaryStart,
        ok'.line,yes,same,Parser.expression,push]⟩
    refine (move.map ?_).earlier step
    intro q b x done
    refine ⟨⟨trip.trans done.toTrip,done.placed,?_⟩,fun _ => adv.trans_le done.forward⟩
    apply reserve.trans done.paid trip.forward done.forward
    unfold bonus;split_ifs <;> omega

end

/-! Consumption and accumulated adjacency of a complete same-line Grace run. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {b : Point}

/-- The state of the tilde scan counts markers only. The last token
carries the exact right end for both adjacency and invalid-Grace blame. -/
structure Since (w : SourceFile) (i : Nat) (p : Point) (run : grammar.Run) : Prop where
  atEnd : i + run.count.val = p.index
  last : run.last = w.s.previous p.index
  tight : run.attached = joint w.s i run.count.val

theorem Since.step {i : Nat} {run : grammar.Run} (seen : Since w i p run)
    (h : Cursor w p v) :
    ∃ more, grammar.append run (w.s.word p.index) = .ok more ∧
      Since w i (shifted p 1) more := by
  have huge := platform
  have now := seen.atEnd
  have size := h.light
  let next := Layout.inc run.count
  have inc : next.val = run.count.val+1 := Layout.inc_val _ (by omega)
  refine ⟨⟨w.s.word p.index,next,run.attached && adjacent run.last (w.s.word p.index)⟩,?_,?_,?_,?_⟩
  · cases b : run.attached <;> simp [grammar.append,lift,b,adjacency,adjacent,next,Layout.inc]
  · simp [shifted,inc];omega
  · exact (previousAfter w.s p.index).symm
  simp [inc,jointStep,now,seen.tight,seen.last]

theorem collectTildes (i : Nat) (p : Point) (v : Reader) (run : grammar.Run)
    (h : At w r t p v) (seen : Since w i p run) (m : Parser) :
    let a := shifted p (tildeCount w.s p.index)
    ∃ z more, (∀ s, Parser.tildes_loop {m with input := v,stack := s} run =
        .ok (z,m.tree,m.numbers,m.declarations,s,m.result,more)) ∧
      At w r t a z ∧ Since w i a more := by
  dsimp only
  cases test : isTilde w.s p.index with
  | false =>
    rw [tildeCount,runStop test,shiftStart]
    refine ⟨v,run,?_,h,seen⟩
    intro s
    rw [Parser.tildes_loop]
    simp [isTilde] at test
    by_cases tilted : (w.s.word p.index).kind = .Tilde
    · simp [h.check,h.line,tilted,test tilted]
    simp [h.check,tilted]
  | true =>
    have on := test
    simp [isTilde] at on
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [on.1]
    have range := h.more ne
    obtain ⟨next,get,right⟩ := seen.step h.toCursor
    have child := h.advance ne
    rw [shiftOne ne (by simp [faultWeight,on.1])] at child
    obtain ⟨z,more,step,ok,after⟩ := collectTildes i _ _ _ child right m
    unfold tildeCount at ok after ⊢
    rw [runMore range test,←shiftNext]
    refine ⟨z,more,?_,ok,after⟩
    intro s
    rw [Parser.tildes_loop]
    simp [h.check,h.line,on,h.toCursor.advance,get,step]
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

theorem readTildes (h : At w r t p v) (m : Parser) :
    let n := tildeCount w.s p.index
    let a := shifted p n
    ∃ z run, (∀ s, Parser.tildes {m with input := v,stack := s} (w.s.previous p.index) =
        .ok (run,{m with input := z,stack := s})) ∧
      At w r t a z ∧ run.count.val = n ∧ run.last = w.s.previous a.index ∧
      run.attached = joint w.s p.index n ∧ Read w (tildes w.s) p a n := by
  have initial : Since w p.index p ⟨w.s.previous p.index,0#usize,true⟩ :=
    ⟨rfl,rfl,rfl⟩
  obtain ⟨z,run,step,ok,end'⟩ := collectTildes p.index _ _ _ h initial m
  have ct := Nat.add_left_cancel end'.atEnd
  exact ⟨z,run,fun s => by simp [Parser.tildes,step],ok,ct,end'.last,
    end'.tight.trans (by rw [ct]),readMarkers w p _⟩

end

end RustM3.Driver
