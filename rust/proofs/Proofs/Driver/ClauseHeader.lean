import Proofs.Driver.ClausePatterns
import Proofs.Driver.Signature

/-! Complete recovery and evaluate the signature before registering the family. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {ps : List Pat}

variable {s : Source} {word : Word} {b : Syntax.Arm} {m q y : Parser}
  {ds : List Syntax.Declaration} {xs ys : List Action}

variable {b' : Point} {next : Items}

open Machine (Steps dispatch)

variable {start : Parser}

variable {id : source.Span}

variable {first : Usize} {d : Declarations}
variable {st : HeadStart} {errors : Usize} {k : catalog.Key} {fact : signatures.Facts}
variable {c e : Point} {input : Reader} {params : List Pat}

def closureRules (s : Source) (st : HeadStart) (p : Point) (ps : List Pat) :
    Judgement (List Pat × Option source.Span × Bool) := do
  upTo s p st.close.val
  expect s .RParen
  let id := (s.word st.first.val).span
  let params ← checkedHead s id ps
  let marker ← outputMarker s id true
  expect s .Equals
  pure (params,marker,broken s st.first.val st.close.val p (← see))

structure Header (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (st : HeadStart) (fact : signatures.Facts) (shape : catalog.Key)
    (q : Parser) (a : Point) (params : List Pat) (damaged : Bool) : Prop
    extends Trip w r m p q a where
  stored : Saved r q.tree (.level st.parameters) (.patterns params)
  facts : CheckedFacts w.s params fact shape (damaged = false)
  paid : Paid m p q a 64 (pieces params)

/- Even when a malformed pattern has advanced past the anticipated
closer, synchronization never rewinds the reader. -/
set_option maxHeartbeats 1800000 in
theorem endHeader (start : Live w r a m) (fit : Allows w m a xs 65)
    (level : NewLevel w r m a q b' ps) (st : HeadStart)
    (active : st.parameters = Arena.fresh m.tree.patterns)
    (err : st.errors.val = w.ds.countP errorBit + p.errors)
    (ordered : p.errors ≤ b'.errors)
    (lo : st.first.val ≤ w.s.page.words.length) (hi : st.close.val ≤ w.s.page.words.length) :
    ∃ y c params mark bad f k,
      Read w (closureRules w.s st p ps) b' c (params,mark,bad) ∧
      Header w r m a st f k y c params bad ∧
      (∀ stack, closeHead w st {q with stack := stack} =
        joinFamily {y with stack := stack} st mark f k bad) := by
  let id := (w.s.word st.first.val).span
  have space : Space w b' 8 :=
    Allows.space (fit.after (ys := xs) (k := 8) level.paid level.forward level.limit (by omega)) le_rfl
  obtain ⟨d,v,pre,skip,ok,sync,_,order⟩ :=
    headUntil level.toAt (by unfold Space at *;omega) hi err
  obtain ⟨z,e,expect',take',atZ,move,_⟩ := ok.expect
    (sync.space space (by decide)) .RParen (by decide)
  obtain ⟨u,v',b,f,k,check,params,_,checked,ready⟩ :=
    level.prepare start atZ (sync.trans move.motion) id (fit.small (ys := xs) (by omega))
  let y := {q with input := v',tree := u}
  have next : Space w b 3 :=
    Allows.space (fit.after (ys := xs) (k := 3) ready.paid ready.forward ready.limit (by omega)) le_rfl
  obtain ⟨a',v'',marker,found,ann,ok',advance,count,_⟩ :=
    outputMark ready.toAt (by unfold Space at *;omega) id true
  obtain ⟨z',c,equal,read,done,after,_⟩ := ok'.expect (advance.space next le_rfl) .Equals (by decide)
  let bad := broken w.s st.first.val st.close.val p c
  have recover := done.headFault err lo hi
  have post := advance.trans after.motion
  have begin' := ready.toTrip
  refine ⟨{y with input := z'},c,finalParams w.s ps,marker,bad,f,k,?_,?_,?_⟩
  · unfold closureRules
    apply Read.seq skip
    apply Read.seq take'
    apply Read.seq params
    apply Read.seq ann
    apply Read.seq read
    apply Read.seq (seen w c)
    exact .value _ _
  · refine ⟨begin'.trans (post.trip ready.toLive done),active.symm ▸ ready.stored,ready.facts.use ?_,?_⟩
    · intro clean
      have total := intactHead (p := p) (a := c) w.s st.first.val st.close.val clean
      have := expectErrors take'
      have := expectErrors read
      omega
    have bill' := post.bill y
    have charged := ready.paid
    have cursor := post.forward
    unfold Paid at charged ⊢
    change bill y c + _ ≤ _
    unfold y at bill' ⊢
    omega
  intro stack
  rw [closeHead,pre,bind_ok,expect',bind_ok,atZ.real.toAligned.token,bind_ok,active]
  dsimp only [id, Source.word] at check found
  simp [check,found,equal,recover,y,bad]

end

/-! The deferred branch has the complete written head and the chosen name slot. -/

section

variable {w : SourceFile} {p a : Point}

variable {ps : List Pat} {i : Nat}

variable {s : Source} {g : Group} {ids : List raw.Group} {names : ByName} {word : Word}
  {m q : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {id : source.Span}

variable {last : Option Usize} {slot first : Usize}
variable {st : HeadStart} {k : catalog.Key} {fact : signatures.Facts}
variable {bad : Bool} {marker : Option source.Span}

def writtenHead (s : Source) (st : HeadStart) (params : List Pat) (marker : Option source.Span)
    (bad : Bool) (last : Token) : Syntax.Head :=
  let id := (s.word st.first.val).span
  ⟨params,id,across id (s.word st.close.val).span,across id last.span,bad,st.public,marker⟩

def clauseFinish (s : Source) (items : Items) (st : HeadStart) (params : List Pat)
    (marker : Option source.Span) (bad : Bool) : Judgement Items := do
  let body := bodyFor (← part (.slots .one))
  let h := writtenHead s st params marker bad (← preceding s)
  if let some g := items.groups.find? (sameGroup s h.nameSpan) then checkArm s g h
  pure {items with groups := Group.add s (.mk h body) items.groups}

def headEnd (s : Source) (items : Items) (st : HeadStart) (p : Point) (ps : List Pat) :
    Judgement Items := do
  let (params,mark,damaged) ← closureRules s st p ps
  clauseFinish s items st params mark damaged

theorem clauseParts (s : Source) (items : Items) (st : HeadStart) :
    clauseRule s items st.first.val st.close.val st.public = (do
      let p ← see
      expect s .LParen
      let ps ← if (← peek s).kind = .RParen then pure [] else part .patterns
      headEnd s items st p ps) := by
  simp only [clauseRule,headEnd,closureRules,upTo,broken,seqAssoc,seqIf,seqValue]
  rfl

theorem AwaitClause.grow (h : AwaitClause w zone m items ids names slot id) (big : Base m q) :
    AwaitClause w zone q items ids names slot id := by
  obtain ⟨st,pos,order,reg⟩ := h.active
  exact ⟨h.toWork.grow big,h.aligned,st,big.tables pos,order,reg⟩

structure ScannedHeader (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (st : HeadStart) (ps : List Pat) (k : catalog.Key) (fact : signatures.Facts) (bad : Bool)
    (ids : List raw.Group) (names : ByName) : Prop
    extends Live w (zone.activeMask ids) p m where
  table : st.table = zone.table
  scope : AwaitClause w zone m items ids names st.slot (w.s.word st.first.val).span
  earlier : st.first.val < st.close.val
  bound : st.close.val < w.s.page.words.length
  stored : Saved (zone.activeMask ids) m.tree (.level st.parameters) (.patterns ps)
  summary : CheckedFacts w.s ps fact k (bad = false)

structure Appended (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (ps : List Pat) (q : Parser) (a : Point) (next : Items) : Prop where
  ready : OnRow w zone q a next
  same : rowAt zone items = rowAt zone next
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  paid : Paid m p q a (unitsFor items+pieces ps+340) (unitsFor next)

def JoinClause (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m items ids names p xs st ps k fact bad marker⦄
    ⦃start : Parser⦄ ⦃frame⦄,
    i ≤ positionOf p → ScannedHeader w zone m p items st ps k fact bad ids names →
    Allows w m p xs (unitsFor items+pieces ps+360) → start.input.stopped = false →
    Invokes w start frame (rowAt zone items::xs) m (rowAt zone items::xs) (fun q => joinFamily q st marker fact k bad) →
    Runs w start p (frame::rowAt zone items::xs) (clauseFinish w.s items st ps marker bad) (rowAt zone items::xs)
      (Appended w zone m p items ps)

end

/-! The completed head preserves prior bodies and reserves enough space for its branch. -/

section

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {ps : List Pat} {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {b : Syntax.Arm}
  {m q y : Parser} {ds : List Syntax.Declaration} {zone : Zone} {items : Items}
  {xs ys : List Action}

variable {b' : Point} {next : Items}

open Machine (Steps dispatch)

variable {pub : Bool}

variable {slot first : Usize}
variable {st : HeadStart} {stop errors : Usize} {k : catalog.Key}
variable {c : Point} {params : List Pat} {bad : Bool}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem closeClause (glue : JoinClause w i)
    (lo : i ≤ positionOf p)
    (rule : Layout.Clause w.s.page first.val stop.val)
    (scope : AwaitClause w zone m items ids names slot (w.s.word first.val).span)
    (live : Live w (zone.activeMask ids) p m)
    (budget : Allows w m p xs (unitsFor items+480))
    (base : errors.val = w.ds.countP errorBit + p.errors)
    (pub : Bool)
    (before : At w (zone.activeMask ids) m.tree a v) (move : Ends p a)
    (order : p.errors ≤ b'.errors)
    (step : NewLevel w (zone.activeMask ids) {m with input := v} a q b' ps) :
    let st := openingHead zone m slot first stop pub errors
    Runs w q b' (.Body (.Head st)::rowAt zone items::xs)
      (headEnd w.s items st p ps) (rowAt zone items::xs) (Served w zone m p items) := by
  let st := openingHead zone m slot first stop pub errors
  let beforeHeader := {m with input := v}
  have beforeMove := move.motion
  have proof := live.reading before move.holes move.assignments
  have fit : Allows w beforeHeader a xs (unitsFor items + 479) := by
    change Allows w m _ _ _
    have change := beforeMove.bill m
    have inc := beforeMove.forward
    unfold Allows at budget ⊢
    omega
  have high : stop.val < w.s.page.words.length := by
    obtain ⟨_,bound,_⟩ := rule.2.2.2.2
    exact bound.1.trans_le bound.2.1
  have less : first.val < stop.val := by have := rule.2.2.1.order;omega
  obtain ⟨y,c,params,mark,bad,f,k,read,done,run⟩ := endHeader proof
    (fit.small (ys := xs) (by omega)) step st rfl base order (less.trans high).le high.le
  have next : ScannedHeader w zone y c items st params k f bad ids names :=
    ⟨done.toLive,rfl,scope.grow {done.toBase with },less,high,done.stored,done.facts⟩
  have cap : Allows w y c xs (unitsFor items+pieces params+360) :=
    fit.after done.paid done.forward done.limit (by omega)
  have entry : Invokes w q (.Body (.Head st)) (rowAt zone items::xs) y (rowAt zone items::xs)
      (fun z => joinFamily z st mark f k bad) := by
    intro stack pending
    exact ⟨stack,pending,(headAction w st _).trans (run stack)⟩
  have go := beforeMove.forward.trans done.forward
  have run' := glue (lo.trans go) next cap step.live entry
  unfold headEnd
  apply follows read
  apply run'.map
  intro z b result out
  refine ⟨out.ready,out.same,(move.progress.trans done.progress).trans out.progress,
    (move.filled.trans done.filled).trans out.filled,out.opensBack.trans (done.opensBack.trans move.opens),
    out.depthBack.trans (done.depthBack.trans move.level),?_⟩
  have cost : Paid m a y c 64 (pieces params) := done.paid
  have rest := cost.trans (fee := unitsFor items+404) (k := unitsFor result) out.paid done.forward
    (Nat.add_le_add out.progress out.filled) (by omega)
  have change := beforeMove.bill m
  have inc := beforeMove.forward
  unfold Paid at rest ⊢;omega

end

/-! Both parameter-list cases take the common whole-group route. -/

section

variable {w : SourceFile} {p a : Point} {v : Reader}

variable {ps : List Pat} {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m q : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

variable {b' : Point}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {inner : raw.Body} {pub : Bool}

variable {slot first : Usize}
variable {st : HeadStart} {stop errors : Usize} {k : catalog.Key}

theorem clauseLine (glue : JoinClause w i) (stop : Usize) : AfterName w i (some stop) := by
  intro zone m items ids names p xs start frame first slot pub lo eq use scope h fit live call
  change Layout.Clause w.s.page first.val stop.val at use
  have open' : (w.s.word p.index).kind = .LParen := by rw [eq];exact use.1
  obtain ⟨errors,at',count⟩ := h.recovery
  obtain ⟨v,a,enter,read,ok,move,same⟩ :=
    h.toAt.expect (fit.space (by omega)) .LParen (by decide)
  have active := h.reading ok move.holes move.assignments
  let st := openingHead zone m slot first stop pub errors
  let tail := Action.Body (.Head st)::rowAt zone items::xs
  have room := fit.levels (by omega)
  have cap : Allows w {m with input := v} a tail 57 := by
    change Allows w m _ _ _
    have := move.motion.bill m
    have := move.motion.forward
    unfold Allows at fit ⊢
    simp only [tail,List.length_cons]
    omega
  have len : (rowAt zone items::xs).length + 3 ≤ Usize.max := by
    have size := fit.slots (k := 4) (by omega)
    simp;omega
  have step := scheduleHead (zone := zone) (slot := slot) (first := first)
    (stop := stop) (pub := pub) live call len room at' enter ok.toCursor
  have inner := (newLevel (allPatterns w 0).2 (Nat.zero_le _) active .RParen cap room).earlier step
  change Runs _ _ _ _ (clauseRule w.s items st.first.val st.close.val st.public) _ _
  rw [clauseParts]
  apply follows (seen _ _)
  apply follows read
  apply follows (look _ _)
  suffices tailRun : Runs w start a (frame::xs) (patternInside w.s a .RParen >>= headEnd w.s items st p) (rowAt zone items::xs) (Served w zone m p items) by
    by_cases empty : (w.s.word a.index).kind = .RParen <;>
      simpa only [patternInside,empty,↓reduceIte] using tailRun
  cases inner with
  | @done q b' ps path facts after =>
    have bound := (same open').2.le.trans (insideErrors facts)
    apply Runs.earlier _ path
    apply follows facts
    exact closeClause glue lo use scope h fit count pub ok move bound after
  | halt path quit dead numbers => exact .halt path quit.seq dead numbers

theorem allNamed (lists : SlotLists w i) (glue : JoinClause w i) : NameLines w i := by
  apply nameLines
  rintro (_|stop)
  · exact propertyLine lists
  exact clauseLine glue stop

end

end RustM3.Driver
