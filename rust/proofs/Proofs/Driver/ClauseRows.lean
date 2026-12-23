import Proofs.Driver.NamedHead
import Proofs.Driver.ErrorPrefix
import Proofs.Driver.DeclarationHeads

/-! Reserve cost for the marker check and declaration when returning from property rows. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {word : Word}
  {b : Syntax.Arm} {m q y : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {b' : Point} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {es : List Term} {start : Parser}

variable {id : source.Span} {pub : Bool} {rows : raw.Bundle}

variable {slot first : Usize} {d : Declarations}

theorem finishRows
    (fit : Allows w m p xs (unitsFor items + 480))
    (scope : Awaiting w zone m items ids names [w.s.spelling id])
    (earlier : Motion p a 2) (pub : Bool) (marker : Option source.Span)
    (right : RightHand w (zone.activeMask ids) {m with input := v} a rows q b' es) :
    Runs w q b' (.Body (.Property zone.body id pub marker rows)::rowAt zone items::xs)
      (do
        let mark ← acceptedMark w.s id (bodyFor es) marker
        pure (adding items id pub es mark))
      (rowAt zone items::xs) (Served w zone m p items) := by
  have move : Paid m p q b' 99 (amounts es) := by
    have d := earlier.bill m
    have order := earlier.forward
    have after := right.forward
    have paid : Paid m a q b' 97 (amounts es) := right.paid
    unfold Paid at paid ⊢
    omega
  have budget : Allows w q b' (rowAt zone items::xs) (unitsFor items+4) :=
    fit.after move (earlier.forward.trans right.forward) right.limit (by simp;omega)
  obtain ⟨y,c,tag,step,proof,done,size⟩ :=
    finishProperty right.toLive (scope.grow {right.toBase with }) right.rows budget pub marker
  apply Runs.earlier _ step
  apply follows proof
  apply pureRun
  have tail := done.move
  refine ⟨done.ready,done.same,(earlier.progress.trans right.progress).trans tail.progress,
    (earlier.filled.trans right.filled).trans tail.filled,
    tail.opens.trans (right.opensBack.trans earlier.opens),
    tail.level.trans (right.depthBack.trans earlier.level),?_⟩
  have price := done.price
  have after := tail.forward
  unfold Paid at move ⊢
  omega

set_option maxHeartbeats 1300000 in
theorem propertyLine (slots : SlotLists w i) : AfterName w i none := by
  intro zone m items ids names p xs start frame first slot pub lo eq use scope h fit live call
  let id := (w.s.word first.val).span
  obtain ⟨a,z,tag,run,read,ok,cost,_,idx⟩ :=
    outputMark h.toAt (fit.space (by omega)) id false
  have equal : (w.s.word a.index).kind = .Equals := by
    rw [idx,eq]
    exact use
  have ne : (w.s.word a.index).kind ≠ .EndOfFile := by simp [equal]
  have pre := cost.trans (Motion.consume w a)
  have input := h.reading (ok.advance ne) pre.holes pre.assignments
  have invocation : Leading w start frame xs zone
      {m with input := take w a z} items (beginRows (.Property zone.body id pub tag)) := by
    apply Invokes.change call
    intro stack
    change propertyOutput zone id pub {m with stack := stack} = _
    rw [propertyOutput,run]
    simp [ok.toCursor.advance,take]
  have limit : Allows w {m with input := take w a z} (advancePoint w a) (rowAt zone items::xs) 99 := by
    change Allows w m _ _ _
    have d := pre.bill m
    have progress := pre.forward
    unfold Allows at fit ⊢
    rw [List.length_cons];omega
  have readRows := oneRow slots (lo.trans pre.forward) input limit live invocation
  unfold namedGrammar propertyRule
  apply follows read
  apply follows (eat _ _)
  apply readRows.seq
  intro q b es right
  have tail := finishRows fit scope pre pub tag right
  cases tag <;> cases test : moduleBody w.s (bodyFor es) <;>
    simpa only [acceptedMark,adding,seqAssoc,seqValue,test,Bool.false_eq_true,↓reduceIte] using tail

end

/-! An existing recovery error suppresses a redundant head complaint. -/

section

open diagnostics lexer reader Grammar parser signatures declarations.groups

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {id errors : Usize} {b : Point}

theorem headUntil (h : At w r t p v) (room : Space w p) (bound : id.val ≤ w.s.page.words.length)
    (value : errors.val = w.ds.countP errorBit + b.errors) :
    ∃ a z, untilClose v errors id = .ok z ∧ Read w (upTo w.s b id.val) p a () ∧
      At w r t a z ∧ Motion p a 1 ∧ a.index = max p.index id.val ∧ p.errors ≤ a.errors := by
  unfold untilClose upTo
  have cmp : v.at < id ↔ p.index < id.val := by rw [←h.clock];rfl
  by_cases less : p.index < id.val
  · rw [ite_eq_left (cmp.mpr less)]
    obtain ⟨i,get,eq⟩ := h.recovery
    rw [get,bind_ok]
    have same : i = errors ↔ p.errors = b.errors := by simp [eqval,eq,value]
    by_cases keep : p.errors = b.errors
    · let d := Problem.Expected .RParen (w.s.word p.index).kind
      let loc := (w.s.word p.index).span
      let s := said p (Grammar.report d loc)
      obtain ⟨n,issue,noted⟩ := h.issue room d loc
      obtain ⟨z,run,ok,idx,count⟩ := skipTo noted id bound
      refine ⟨_,z,?_,?_,ok,(Motion.report _ _).trans (beyondMotion w s (id.val-s.index)),idx,?_⟩
      · rw [ite_eq_left (same.mpr keep),h.current,bind_ok,Reader.here,h.current,bind_ok]
        rw [issue,bind_ok,run];simp [readerFields]
      · apply Read.seq (seen w p)
        rw [ite_eq_left less,ite_eq_left keep]
        apply Read.seq (error _ _ _ _)
        exact wordsRead w s _
      rw [count]
      exact grows le_rfl
    obtain ⟨z,run,ok,idx,count⟩ := skipTo h id bound
    refine ⟨_,z,?_,?_,ok,(beyondMotion w p _).weaken (by decide),idx,count.ge⟩
    · rw [ite_eq_right (mt same.mp keep),bind_ok,run];simp [readerFields]
    apply Read.seq (seen w p)
    rw [ite_eq_left less,ite_eq_right keep]
    exact wordsRead w p _
  rw [ite_eq_right (mt cmp.mp less)]
  refine ⟨p,v,rfl,?_,h,(Motion.stay _).weaken (by decide),
    (Nat.max_eq_left (Nat.le_of_not_gt less)).symm,le_rfl⟩
  apply Read.seq (seen w p)
  rw [ite_eq_right less];exact .value _ _

end

/-! Only lexical faults within the head and new unreserved recovery errors mark it damaged. -/

section

open diagnostics lexer reader Grammar parser signatures declarations.groups

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {st : HeadStart}

def inHead (s : Source) (lo hi : Nat) :=
  (s.word lo).fault.isSome || s.faults lo != s.faults hi

def broken (s : Source) (lo hi : Nat) (p a : Point) :=
  p.errors != a.errors || (s.word lo).fault.isSome || s.faults lo != s.faults hi

theorem Cursor.headFault (h : Cursor w p v) {lo hi : Usize}
    (l : lo.val ≤ w.s.page.words.length) (u : hi.val ≤ w.s.page.words.length) :
    layout.Tape.faulty v.tape lo hi = .ok (inHead w.s lo.val hi.val) := by
  have x := h.real.faults (i := lo.val) (by rwa [h.real.last])
  have y := h.real.faults (i := hi.val) (by rwa [h.real.last])
  simp only [layout.Tape.faulty,h.real.toAligned.token,h.real.toAligned.entry,bind_ok,
    core.option.Option.is_some,inHead,Source.word,x,y]
  cases (w.s.page.word lo.val).fault <;> simp
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne,eqval]

def markRecovery (v : Reader) (st : HeadStart) : Result (Reader × Bool) := do
  let i ← Reader.recovery_errors v
  if st.errors != i then Result.ok (v,true)
  else
    let bad ← layout.Tape.faulty v.tape st.first st.close
    Result.ok (v,bad)

theorem At.headFault (h : At w r t a v)
    (start : st.errors.val = w.ds.countP errorBit + p.errors)
    (l : st.first.val ≤ w.s.page.words.length)
    (u : st.close.val ≤ w.s.page.words.length) :
    markRecovery v st = .ok (v,broken w.s st.first.val st.close.val p a) := by
  obtain ⟨i,get,eq⟩ := h.recovery
  have same : (st.errors != i) = (p.errors != a.errors) := by
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne,eqval,start,eq]
  rw [markRecovery,get,bind_ok,same]
  cases c : (p.errors != a.errors) <;> simp [broken,h.toCursor.headFault l u,inHead,c]

theorem intactHead (s : Source) (lo hi : Nat)
    (h : broken s lo hi p a = false) : p.errors = a.errors := by
  simp [broken] at h;exact h.1

end

/-! Factor the two generated close paths through synchronization and source faults. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {v z : Reader}

variable {i : Nat}

variable {idx : Usize} {m q y : Parser}

open Machine (Steps dispatch)

variable {rows : raw.Bundle}

variable {first : Usize}
variable {st : HeadStart} {errors : Usize} {fact : signatures.Facts}

def saveKey (m : Parser) (idx : raw.Group) (shape : catalog.Key) (damaged : Bool) :
    Result (Parser × Bool) :=
  if damaged then .ok (m,true)
  else do
    let (f,back) ← Declarations.family_mut m.declarations idx
    let ((_,fresh),c) ← catalog.Catalog.intern f.keys shape
    .ok ({m with declarations := back {f with keys := c}},fresh)

def joinFamily (m : Parser) (st : HeadStart) (marker : Option source.Span)
    (fact : signatures.Facts) (shape : catalog.Key) (damaged : Bool) :
    Result Parser := do
  let (group,q) ← Parser.find_family m st
  let (y,fresh) ← saveKey q group shape damaged
  beginRows (fun rows => .Clause ⟨st,marker,group,damaged,fresh,fact,rows⟩) y

def closeHead (w : SourceFile) (st : HeadStart) (m : Parser) : Result Parser := do
  let v ← untilClose m.input st.errors st.close
  let r ← Reader.expect v .RParen
  let t ← layout.Tape.at r.tape st.first
  let ((fact,shape),m') ← Parser.signature {m with input := r} w.text st.parameters t.span
  let (marker,q) ← Parser.output_marker m' t.span true
  let z ← Reader.expect q.input .Equals
  let (y,damaged) ← markRecovery z st
  joinFamily {q with input := y} st marker fact shape damaged

set_option maxHeartbeats 1500000 in
theorem headAction (w : SourceFile) (st : HeadStart) (m : Parser) :
    dispatch w.text m (.Body (.Head st)) = closeHead w st m := by
  change Parser.finish_head m w.text st = _
  rw [Parser.finish_head]
  by_cases earlier : m.input.at < st.close
  · simp only [earlier,closeHead,untilClose,markRecovery,↓reduceIte,Aeneas.Std.bind_assoc]
    repeat' first | apply congrArg | funext v
    rcases v with ⟨t1,i,n,o,o1,o2,i1,b1,o3,o4,i2,i3,i4⟩
    simp
    rfl
  simp only [closeHead,untilClose,markRecovery,ite_eq_right earlier,Aeneas.Std.bind_assoc,bind_ok]
  rfl

end

end RustM3.Driver
