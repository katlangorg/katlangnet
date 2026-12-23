import Proofs.Driver.Property
import Proofs.Projection.Terms

/-! Reserved load, duplicate and grouping errors precede the body and keep source order. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {word : Word} {b : Syntax.Arm} {y : Parser} {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {id : source.Span}

def maybeIssue (test : Bool) (why : Problem) (id : source.Span) (simple : Plain why) :
    Judgement Unit := if test then issue why id simple else pure ()

theorem At.whenTrue (h : At w r t p v) (room : Space w p) (test : Bool)
    (why : Problem) (id : source.Span) (simple : Plain why := by trivial)
    (usual : reserved (Grammar.report why id simple) = false := by rfl) :
    ∃ z a, (if test then Reader.error v why id else Result.ok v) = .ok z ∧
      Read w (maybeIssue test why id simple) p a () ∧ At w r t a z ∧ Motion p a 1 ∧ a.index = p.index := by
  cases test with
  | false => exact ⟨v,p,rfl,.value _ _,h,(Motion.stay _).weaken (by decide),rfl⟩
  | true =>
    obtain ⟨_,run,after⟩ := h.issue room why id simple usual
    exact ⟨_,_,run,error _ _ _ _ simple,after,Motion.report _ _,rfl⟩

def inParens (place : Grammar.Place) := place matches .parenthesis

def duplicateName (s : Source) (items : Items) (id : source.Span) (k : Option Nat) :=
  declared s items.declarations id || (k.isNone && items.groups.any (sameGroup s id))

def heardName (s : Source) (place : Grammar.Place) (items : Items)
    (id : source.Span) (k : Option Nat) : Judgement Unit := do
  binding s id
  maybeIssue (duplicateName s items id k) (.Duplicate id) id (by trivial)
  maybeIssue (inParens place) .DeclarationInGroup id (by trivial)
  let _ ← consume s

def reportName (w : SourceFile) (v : Reader) (scope : Grammar.Place)
    (id : source.Span) (dup : Bool) : Result Reader := do
  let r ← Reader.binding v w.text id
  let a ← (if dup then Reader.error r (.Duplicate id) id else .ok r)
  let b ← (if inParens scope then Reader.error a .DeclarationInGroup id else .ok a)
  let (_,u) ← Reader.advance b
  .ok u

theorem hearName (h : At w r t p v) (room : Space w p 3)
    (tok : (w.s.word p.index).kind = .Identifier) (place : Grammar.Place)
    (items : Items) (k : Option Nat) :
    let id := (w.s.word p.index).span
    ∃ z a, reportName w v place id (duplicateName w.s items id k) = .ok z ∧
      Read w (heardName w.s place items id k) p a () ∧ At w r t a z ∧
      Motion p a 3 ∧ a.index = p.index+1 := by
  let id := (w.s.word p.index).span
  have within := situated w p.index
  obtain ⟨a,y,first,read,ok,move,same⟩ := h.binding (by unfold Space at *;omega)
    id within.1 within.2.1
  obtain ⟨x,b,second,read',ok',move',same'⟩ :=
    ok.whenTrue (move.motion.space room (by decide)) (duplicateName w.s items id k) (.Duplicate id) id
  have cost := move.motion.trans move'
  obtain ⟨z,c,last,read'',ok'',move'',same''⟩ :=
    ok'.whenTrue (cost.space room (by decide)) (inParens place) .DeclarationInGroup id
  have ne : (w.s.word c.index).kind ≠ .EndOfFile := by simp [same'',same',same,tok]
  have next := ok''.advance ne
  refine ⟨_,_,?_,?_,next,(cost.trans move'').trans (Motion.consume _ _),?_⟩
  · change reportName w v place id (duplicateName w.s items id k) = _
    simp [reportName,first,second,last,ok''.toCursor.advance]
  · unfold heardName
    apply Read.seq read
    apply Read.seq read'
    apply Read.seq read''
    exact (eat _ _).seq (.value _ _)
  change (advancePoint w c).index = _
  rw [consumedIndex ne,same'',same',same]

end

/-! The parser updates precisely the symbol selected by the identifier spelling. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {b : Syntax.Arm}
  {m q y : Parser} {zone : Zone} {items : Items}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action}

variable {id : source.Span} {pub : Bool}

variable {last : Option Usize} {slot first : Usize} {d : Declarations}

def propertyOutput (zone : Zone) (id : source.Span) (pub : Bool) (m : Parser) : Result Parser := do
  let (marker,y) ← Parser.output_marker m id false
  let (_,r) ← Reader.advance y.input
  beginRows (.Property zone.body id pub marker) {y with input := r}

def namedOutput (zone : Zone) (id : source.Span) (pub : Bool) (last : Option Usize)
    (slot first : Usize) (m : Parser) : Result Parser :=
  match last with
  | none => propertyOutput zone id pub m
  | some stop => Parser.begin_head m zone.table slot first stop pub

def registration (sym : Symbol) (last : Option Usize) :=
  if last.isNone then {sym with property := true} else sym

def prefixPublic (pub : Bool) (m : Parser) : Result Parser :=
  if pub then do
    let (_,r) ← Reader.advance m.input
    .ok {m with input := r}
  else .ok m

theorem registerTest (h : State w zone m items ids names)
    (id : source.Span) (last : Option Usize) :
    let sym := slotFor (properties w.s items.declarations) names (w.s.spelling id)
    (sym.property || (last.isNone && sym.group.isSome)) =
      duplicateName w.s items id (last.map UScalar.val) := by
  simp [slotFor,duplicateName,declaresName,h.aligned.present]

def dupe (sym : Symbol) (last : Option Usize) : Result Bool :=
  if sym.property then .ok true
  else if core.option.Option.is_none last then .ok (core.option.Option.is_some sym.group)
    else .ok false

theorem dupe_eq (sym : Symbol) (last : Option Usize) :
    dupe sym last = .ok (sym.property || (last.isNone && sym.group.isSome)) := by
  cases h : sym.property <;> cases last <;> simp [dupe,h,core.option.Option.is_none,core.option.Option.is_some]

def publishBit (sym : Symbol) (last : Option Usize) : Result Bool :=
  if core.option.Option.is_none last then .ok true else .ok sym.property

theorem publish_bit (sym : Symbol) (last : Option Usize) :
    publishBit sym last = .ok (registration sym last).property := by cases last <;> rfl

def groupedAt : declarations.Place → Result Bool
  | .Root => .ok false
  | .Block => .ok false
  | .Parentheses => .ok true

theorem grouped_at (zone : Zone) : groupedAt zone.kind = .ok (inParens zone.place) := by
  unfold Zone.kind
  cases zone.place <;> rfl

theorem registration_slot (last : Option Usize) (sym : Symbol) :
    {sym with property := (registration sym last).property} = registration sym last := by
  cases last <;> rfl

theorem valueLet {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y :=
  Projection.bind_value h

set_option maxHeartbeats 1500000 in
theorem runNamed {st : Table} {key : catalog.Key} {d' : Declarations} {back : Symbol → Declarations}
    (h : State w zone m items ids names)
    (expose : ∀ stack, prefixPublic pub {m with stack := stack} = .ok {m with input := v,stack := stack})
    (now : Cursor w a v)
    (checked : CheckedSlot w m.declarations zone.table st (properties w.s items.declarations)
      names (limitFor items.declarations items.groups) (w.s.word a.index).span key slot d' back)
    (run : reportName w v zone.place (w.s.word a.index).span
      (duplicateName w.s items (w.s.word a.index).span (last.map UScalar.val)) = .ok z)
    (reg : d = back (registration
      (slotFor (properties w.s items.declarations) names (w.s.spelling (w.s.word a.index).span)) last))
    (stack : Stack) :
    Parser.named {m with stack := stack} w.text (zone.frame items) pub last =
      namedOutput zone (w.s.word a.index).span pub last slot v.at
        {m with input := z,declarations := d,stack := stack} := by
  subst d
  let id := (w.s.word a.index).span
  let sym := slotFor (properties w.s items.declarations) names (w.s.spelling id)
  have init := expose stack
  unfold prefixPublic at init
  rw [Parser.named]
  erw [init,bind_ok,now.current,bind_ok]
  rw [←registerTest h] at run
  have get := checked.get
  change Declarations.slot d' zone.table slot = .ok (sym,back) at get
  unfold reportName at run
  obtain ⟨r,bind',run⟩ := valueLet run
  rw [bind',bind_ok,checked.key,bind_ok]
  obtain ⟨q,dup,run⟩ := valueLet run
  obtain ⟨y,group,run⟩ := valueLet run
  obtain ⟨⟨t,z'⟩,advance,eq⟩ := valueLet run
  have same : z' = z := by simpa using eq
  subst z'
  erw [checked.run,bind_ok]
  change (do
    let (b,send) ← Declarations.slot d' zone.table slot
    let duplicate ← dupe b last
    let property ← publishBit b last
    let r1 ← (if duplicate then Reader.error r (.Duplicate id) id else .ok r)
    let inside ← groupedAt zone.kind
    let r2 ← (if inside then Reader.error r1 .DeclarationInGroup id else .ok r1)
    let (_,r3) ← Reader.advance r2
    let next := {m with input := r3,declarations := send {b with property},stack := stack}
    (match last with
    | none => propertyOutput zone id pub next
    | some stop => Parser.begin_head next zone.table slot v.at stop pub)) = _
  rw [get]
  dsimp only [sym,id] at *
  simp only [dupe_eq,publish_bit,grouped_at,registration_slot,bind_tc_ok,dup,group,advance]
  cases last <;> rfl

end

/-! Public and local declarations enter the same production after the name. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {i : Nat}

variable {s : Source} {word : Word} {m : Parser} {items : Items}

open Machine (Steps dispatch)

variable {pub : Bool}

variable {last : Option Usize} {first : Usize}

def exposeName (s : Source) (pub : Bool) : Judgement Unit := do
  if pub then
    let _ ← consume s

theorem expose (h : Live w r p m)
    (label : w.s.label p.index = nameLabel pub last) :
    ∃ v a, (∀ stack, prefixPublic pub {m with stack := stack} = .ok {m with input := v,stack := stack}) ∧
      Read w (exposeName w.s pub) p a () ∧ At w r m.tree a v ∧ Motion p a 0 ∧
      (w.s.word a.index).kind = .Identifier ∧ NameUse w.s a.index last := by
  cases pub with
  | false => exact ⟨_,_,fun _ => rfl,.value _ _,h.toAt,.stay _,calledName (roleAt _ _) label⟩
  | true =>
    obtain ⟨head,label'⟩ := publicName (roleAt _ _) label
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [head]
    refine ⟨_,_,?_,?_,h.toAt.advance ne,.consume _ _,?_⟩
    · intro stack
      simp [prefixPublic,h.toCursor.advance]
    · simp only [exposeName,↓reduceIte]
      exact (eat _ _).seq (.value _ _)
    change (w.s.word (advancePoint w p).index).kind = _ ∧ NameUse w.s (advancePoint w p).index last
    rw [consumedIndex ne]
    exact calledName (roleAt _ _) label'

def namedGrammar (s : Source) (items : Items) (first : Nat) (pub : Bool)
    (last : Option Usize) : Judgement Items :=
  match last with
  | none => propertyRule s items (s.word first).span pub
  | some stop => clauseRule s items first stop.val pub

theorem splitNamed (s : Source) (place : Grammar.Place) (items : Items) (pub : Bool)
    (last : Option Usize) :
    namedRule s place items pub (last.map UScalar.val) = (do
      exposeName s pub
      let i ← position
      heardName s place items (s.word i).span (last.map UScalar.val)
      namedGrammar s items i pub last) := by
  cases last <;> cases pub <;> cases place <;>
    simp only [namedRule,exposeName,heardName,namedGrammar,maybeIssue,duplicateName,inParens,
      Option.map,seqAssoc,seqValue,Bool.false_eq_true,↓reduceIte]
  all_goals
    repeat' first | apply congrArg | funext v
    split <;> rename_i test <;> simp only [test,↓reduceIte]
    rfl

end

/-! A named body starts at the selected symbol and inherits its own allocation credit. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v : Reader}

variable {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m q : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

variable {next : Items}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {id : source.Span} {pub : Bool} {rows : raw.Bundle}

variable {last : Option Usize} {slot first : Usize} {d : Declarations}

/-- The selected slot and name table must survive the head and
right hand side. For a clause the table may have a new unused slot. -/
structure AwaitClause (w : SourceFile) (zone : Zone) (m : Parser)
    (items : Items) (ids : List raw.Group) (names : ByName) (slot : Usize)
    (id : source.Span) : Prop
    extends Work w zone m ids items.groups items.opens items.rows items.declarations where
  aligned : Lineup w.s ids items.groups names
  active : ∃ st, m.declarations.tables.val[zone.table.val]? = some st ∧ st.order.val = ids ∧
    SlotAddress st (properties w.s items.declarations) names
      (limitFor items.declarations items.groups + 1) slot (w.s.spelling id)

def WaitingFor (w : SourceFile) (zone : Zone) (m : Parser) (items : Items) (ids : List raw.Group)
    (names : ByName) (slot : Usize) (id : source.Span) : Option Usize → Prop
  | none => Awaiting w zone m items ids names [w.s.spelling id]
  | some _ => AwaitClause w zone m items ids names slot id

theorem State.register {st : Table} {key : catalog.Key} {d' : Declarations}
    {back : Symbol → Declarations}
    (h : State w zone m items ids names)
    (order : st.order.val = ids)
    (checked : CheckedSlot w m.declarations zone.table st (properties w.s items.declarations)
      names (limitFor items.declarations items.groups) id key slot d' back)
    (reg : d = back (registration
      (slotFor (properties w.s items.declarations) names (w.s.spelling id)) last))
    (v : Reader) :
    TableWrite m.declarations zone.table d ∧
      WaitingFor w zone {m with input := v,declarations := d} items ids names slot id last := by
  subst d
  refine ⟨checked.touched _,?_⟩
  have work := (h.grow (q := {m with input := v}) {(Base.refl m) with }).toWork
  cases last with
  | none =>
    obtain ⟨t,get,ok,eq⟩ := checked.published
    exact ⟨work.table (checked.touched _),h.aligned,t,get,by rw [eq,order],ok⟩
  | some k =>
    obtain ⟨t,get,ok,eq⟩ := checked.ignored
    exact ⟨work.table (checked.touched _),h.aligned,t,get,by rw [eq,order],ok⟩

structure Served (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (q : Parser) (a : Point) (next : Items) : Prop where
  ready : OnRow w zone q a next
  same : rowAt zone items = rowAt zone next
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  paid : Paid m p q a (unitsFor items+460) (unitsFor next)

def AfterName (w : SourceFile) (i : Nat) (last : Option Usize) :=
  ∀ ⦃zone m items ids names p xs⦄ ⦃start : Parser⦄ ⦃frame⦄
    (first slot : Usize) (pub : Bool),
    i ≤ positionOf p → p.index = first.val+1 → NameUse w.s first.val last →
    WaitingFor w zone m items ids names slot (w.s.word first.val).span last →
    Live w (zone.activeMask ids) p m → Allows w m p xs (unitsFor items + 480) →
    start.input.stopped = false →
    Leading w start frame xs zone m items
      (namedOutput zone (w.s.word first.val).span pub last slot first) →
    Runs w start p (frame::xs) (namedGrammar w.s items first.val pub last)
      (rowAt zone items::xs) (Served w zone m p items)

end

/-! Connect raw name registration to the property or clause body production. -/

section

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {b : Syntax.Arm}
  {m q y : Parser} {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {id : source.Span} {pub : Bool}

variable {last : Option Usize} {slot : Usize} {d : Declarations}

theorem nameLines (after : ∀ last, AfterName w i last) : NameLines w i := by
  intro zone m items ids names p xs start frame pub last lo state h fit label live call
  obtain ⟨v,a,exposure,seen,atName,motion,tok,place⟩ := expose h label
  let id := (w.s.word a.index).span
  obtain ⟨st,lookup,order,reg⟩ := state.activeTable
  have within := situated w a.index
  unfold budgetRow at fit
  have room : limitFor items.declarations items.groups < Usize.max := by
    unfold Allows unitsFor at fit;unfold limitFor;omega
  obtain ⟨key,slot,d',back,checked⟩ := lookupSlot reg lookup within.1 within.2.1 room
  obtain ⟨z,b,run,read,active,move,index⟩ := hearName atName
    (motion.space (fit.space (k := 3) (by omega)) le_rfl) tok zone.place items (last.map UScalar.val)
  let d := back (registration
    (slotFor (properties w.s items.declarations) names (w.s.spelling id)) last)
  obtain ⟨changed,work⟩ := state.register order checked (show d = _ from rfl) z
  let q := {m with input := z,declarations := d}
  have delta := motion.trans move
  have strict : positionOf p < positionOf b :=
    Nat.add_lt_add_of_lt_of_le (by have := motion.progress;omega) delta.filled
  have afterMove := h.reading active delta.holes delta.assignments
  have ready : Live w (zone.activeMask ids) b q := TableWrite.live (m := {m with input := z}) changed afterMove
  have price : bill q b ≤ bill m p+3 := by
    change bill {m with declarations := d} b ≤ _
    rw [changed.cost];exact delta.bill _
  have fit' : Allows w q b xs (unitsFor items+480) := by
    have top := ready.top
    unfold Allows at fit ⊢
    omega
  have invoke : Leading w start frame xs zone q items (namedOutput zone id pub last slot v.at) :=
    Invokes.change call (runNamed state exposure atName.toCursor checked run rfl)
  have tail := after last (zone := zone) (xs := xs) v.at slot pub (lo.trans strict.le)
    (by rw [atName.clock,index]) (by rw [atName.clock];exact place)
    (by rw [atName.clock];exact work) ready fit' live (by rw [atName.clock];exact invoke)
  unfold Doing
  rw [splitNamed]
  apply follows seen
  apply follows (pos _ _)
  apply follows read
  rw [atName.clock] at tail
  apply tail.map
  intro y c result returned
  have paid := returned.paid
  have progress : positionOf b ≤ positionOf c := Nat.add_le_add returned.progress returned.filled
  refine ⟨returned.ready,returned.same,delta.progress.trans returned.progress,
    delta.filled.trans returned.filled,strict.trans_le progress,
    returned.opensBack.trans delta.opens,returned.depthBack.trans delta.level,?_⟩
  unfold Paid at paid ⊢;omega

end

end RustM3.Driver
