import Proofs.Driver.DeclarationHeads
import Proofs.Driver.ReplacePatterns
import Proofs.Driver.ReadLevels
import Proofs.Driver.PatternStarts
import Proofs.Driver.MemberCall
import Proofs.Driver.ComparisonLoop
import Proofs.Driver.PatternValues

/-! Relate trailing pattern markers to the generated consume and report instructions. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

def markerCheck (s : Source) (k : Kind) (loc : source.Span) (why : Problem) (plain : Plain why) :
    Judgement Unit := do
  if (← postfixMarkers s k) > 0 then issue why (across loc (← preceding s).span) plain

/-- A local equation for the suffix handler inside the identifier
production. The equation uses the production call and its returned reader. -/
def DoneMark (k : Kind) (loc : source.Span) (why : Problem) (v z : Reader) :=
  ∃ (more : Bool) (x : Reader),
    (∀ m : Parser, Parser.consume_postfix {m with input := v} k =
      .ok (more,{m with input := x})) ∧
    ∀ m : Parser, (if more then do
          let span ← Reader.from x loc
          let y ← Reader.error x why span
          Result.ok {m with input := y}
        else Result.ok {m with input := x}) = .ok {m with input := z}

theorem patternMarkCheck (h : At w r t p v) (space : Space w p) (k : Kind)
    (test : k = .Star ∨ k = .Tilde)
    (loc : source.Span) (why : Problem) (plain : Plain why)
    (usual : ∀ s, reserved (Grammar.report why s plain) = false) :
    ∃ a z, Motion p a 1 ∧ At w r t a z ∧
      Read w (markerCheck w.s k loc why plain) p a () ∧ DoneMark k loc why v z := by
  obtain ⟨n,y,next,after,get⟩ := suffixRun h k test
  have move := shiftMotion p n
  by_cases more : n > 0
  · let span := across loc (w.s.previous (shifted p n).index).span
    obtain ⟨u,put,done⟩ := after.issue (move.space space (by decide)) why span plain (usual _)
    refine ⟨_,_,move.trans (Motion.report _ _),done,?_,_,_,get,?_⟩
    · unfold markerCheck
      apply Read.seq next
      rw [ite_eq_left more]
      exact .view (.view (.pass (.value _ _)))
    intro m
    simp [more,after.before]
    unfold span at put
    simp [put]
  refine ⟨_,_,move.weaken (by decide),after,?_,_,_,get,?_⟩
  · unfold markerCheck
    apply Read.seq next
    rw [ite_eq_right more]
    exact .value _ _
  intro m;simp [more]

def forbiddenSpread (s : Source) (loc : source.Span) : Judgement Unit := do
  let j ← position
  if (s.word j).kind = .Star ∧ Layout.unary (s.word (j+1)).kind = false then
    markerCheck s .Star loc (.SpreadInPattern loc) trivial

end

/-! Only a star which cannot start multiplication is a misplaced spread in a head. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

theorem afterName (h : At w r t p v) (space : Space w p) (loc : source.Span) :
    ∃ a z, Motion p a 1 ∧ At w r t a z ∧ Read w (forbiddenSpread w.s loc) p a () ∧
      ∀ m : Parser, (do
        let star ← Reader.is v .Star
        if star then
          let tok ← Reader.next v
          let unary ← layout.unary tok.kind
          if unary then Result.ok {m with input := v}
          else
            let (b,y) ← Parser.consume_postfix {m with input := v} .Star
            if b then
              let extent ← Reader.from y.input loc
              let next ← Reader.error y.input (.SpreadInPattern loc) extent
              Result.ok {y with input := next}
            else Result.ok y
        else Result.ok {m with input := v}) = .ok {m with input := z} := by
  by_cases test : (w.s.word p.index).kind = .Star ∧ Layout.unary (w.s.word (p.index+1)).kind = false
  · obtain ⟨a,z,move,ok,read,n,u,get,put⟩ :=
      patternMarkCheck h space .Star (.inl rfl) loc (.SpreadInPattern loc) trivial (by intro;rfl)
    refine ⟨a,z,move,ok,?_,?_⟩
    · unfold forbiddenSpread
      apply Read.seq (pos _ _)
      rw [ite_eq_left test]
      exact read
    intro m
    simp [h.check,test.1,h.next,Layout.unaryStart,test.2,get]
    exact put m
  refine ⟨p,v,(Motion.stay _).weaken (by decide),h,?_,?_⟩
  · unfold forbiddenSpread
    apply Read.seq (pos _ _)
    rw [ite_eq_right test]
    exact .value _ _
  intro m
  by_cases star : (w.s.word p.index).kind = .Star
  · have active : Layout.unary (w.s.word (p.index+1)).kind = true :=
      Bool.eq_true_of_not_eq_false (fun x => test ⟨star,x⟩)
    simp [h.check,star,h.next,Layout.unaryStart,active]
  simp [h.check,star]

end

/-! An ordinary written name consumes trailing Grace and illegal spreads only in their permitted positions. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

set_option maxHeartbeats 1800000 in
theorem patIdentifier (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (identToken : (w.s.word p.index).kind = .Identifier) (plain : ¬asMeta w p = true) :
    PatRun w r m p id vs ys (identifierPattern w.s) (fun u => Parser.identifier_pattern u w.text id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let a := advancePoint w p
  let loc := op.span
  have ne : op.kind ≠ .EndOfFile := by simp [op,identToken]
  have first : At w r m.tree a (take w p m.input) := h.toAt.advance ne
  have adv : p.index < a.index := by unfold a;rw [consumedIndex ne];omega
  have pre := Motion.consume w p
  have space : Space w p 3 := budget.space (by omega)
  obtain ⟨b,z,paid,ok,read,n,u,get,put⟩ :=
    patternMarkCheck first (pre.space space (by decide)) .Tilde (.inr rfl) loc .GraceInHead trivial (by intro;rfl)
  obtain ⟨c,y,moved,done,tail,last⟩ :=
    afterName ok ((pre.trans paid).space space (by decide)) loc
  have advance := paid.progress.trans moved.progress
  have cost := (pre.trans paid).trans moved
  unfold identifierPattern
  apply follows (eat _ _)
  apply follows (pos _ _)
  simp only [asMeta] at plain
  rw [ite_eq_right plain]
  have association :
      (markerCheck w.s .Tilde loc .GraceInHead trivial >>= fun _ =>
        forbiddenSpread w.s loc >>= fun _ => bindPattern w.s loc .fixed) =
      (do if (← postfixMarkers w.s .Tilde) > 0 then
            issue .GraceInHead (across loc (← preceding w.s).span)
          let j ← position
          if (w.s.word j).kind = .Star ∧ Layout.unary (w.s.word (j+1)).kind = false then
            if (← postfixMarkers w.s .Star) > 0 then
              issue (.SpreadInPattern loc) (across loc (← preceding w.s).span)
          bindPattern w.s loc .fixed) := by
    unfold forbiddenSpread markerCheck
    simp only [seqAssoc,chooseSeq]
    rfl
  rw [←association]
  apply follows read
  apply follows tail
  apply finishBinding h budget (cost.weaken (by decide)) (adv.trans_le advance) done live entry
    ((Motion.stay p).range ne advance done.limit) (wordWidth w ne) .Fixed
  intro s
  have spells := testsMeta w p.index
  unfold metaBytes at spells
  have line := first.line
  have current := first.current
  simp only [take,loc,op] at get current line put last
  specialize get {m with stack := s}
  specialize put {m with stack := s}
  specialize last {m with stack := s}
  have starOK (flag : Bool) (f : Bool → Result Parser) :
      (Result.ok flag >>= f) = f flag := by simp
  simp only [ok.check,starOK,decide_eq_true_eq] at last
  simp only [Bool.and_eq_true] at plain
  by_cases word : w.s.spells (w.s.word p.index).span "meta" = true
  · by_cases same : w.s.same a.index = true
    · have deny : beginsPattern (w.s.word a.index).kind = false := Bool.eq_false_iff.mpr (fun x => plain ⟨⟨word,same⟩,x⟩)
      simp [Parser.identifier_pattern,h.toCursor.advance,lift,spells,word,line,same,current,patBegins,deny,get]
      rw [put,bind_ok]; simp [ok.check]; erw [last, bind_ok]
    simp [Parser.identifier_pattern,h.toCursor.advance,lift,spells,word,line,same,get]
    rw [put,bind_ok]; simp [ok.check]; erw [last, bind_ok]
  simp [Parser.identifier_pattern,h.toCursor.advance,lift,spells,word,get]
  rw [put,bind_ok]; simp [ok.check]; erw [last, bind_ok]

end

/-! Rejected meta retains exactly the pattern that followed the keyword. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {x : raw.Pattern} {item : Pat} {loc : source.Span} {b : Point}

theorem metaFailure {n : diagnostics.Notices}
    (wrote : WroteOne w r m p id vs q a item) (bad : fixed item = false)
    (report : Reader.error q.input .InvalidMeta (across loc (w.s.previous a.index).span) =
      .ok {q.input with notes := n}) :
    Steps w.text q (.Pattern (.Meta id (Arena.fresh vs) loc)::xs)
      {q with input := {q.input with notes := n}} xs := by
  obtain ⟨v,x,get,_,label,last⟩ := batchOne wrote.batch
  have cell := Fragment.selected get last
  apply Steps.keep wrote.live
  intro s _
  simp [dispatch,Parser.parse_pattern,cell]
  cases label with
  | @bind b =>
    cases b with
    | mk identToken form => cases form <;> first | contradiction | simp [wrote.toCursor.before,report]
  | _ => simp [wrote.toCursor.before,report]

set_option maxRecDepth 4096 in
theorem metaReject (wrote : WroteOne w r (Machine.take m (w.s.word p.index))
    (advancePoint w p) id vs q a item) (bad : fixed item = false)
    (ne : (w.s.word p.index).kind ≠ .EndOfFile) (space : Space w a) :
    let loc := (w.s.word p.index).span
    let extent := across loc (w.s.previous a.index).span
    ∃ z, Steps w.text q (.Pattern (.Meta id (Arena.fresh vs) loc)::xs) {q with input := z} xs ∧
      WroteOne w r m p id vs {q with input := z} (said a (Grammar.report .InvalidMeta extent)) item := by
  let loc := (w.s.word p.index).span
  let extent := across loc (w.s.previous a.index).span
  let msg := Grammar.report .InvalidMeta extent
  obtain ⟨n,get,ok⟩ := wrote.issue space .InvalidMeta extent
  have pre := (Motion.consume w p).weaken (by decide : 0 ≤ 6)
  have before := WroteOne.before (m := m) (v := take w p m.input) wrote pre
    (by rw [consumedIndex ne];omega)
  refine ⟨_,metaFailure wrote bad get,before.reading ok rfl rfl,
    ⟨{before.batch.toApart with },before.batch.level,before.batch.size,before.batch.stored⟩,
    before.progress,before.filled,before.opensBack,before.depthBack,before.productive,before.ordered,?_⟩
  have price := wrote.paid
  change Paid m (advancePoint w p) q a 24 _ at price
  have last : positionOf (advancePoint w p) ≤ positionOf a := wrote.forward
  have first := progression ne
  rw [Paid] at price
  change bill q a + _ ≤ bill m p + _ + _ at price
  rw [Paid,billInput,billError]
  change bill q a + 1 + (pieces [item] + bonus p a 350) ≤ bill m p + 768*(positionOf a-positionOf p)+24
  unfold bonus
  split <;> omega

end

end RustM3.Driver
