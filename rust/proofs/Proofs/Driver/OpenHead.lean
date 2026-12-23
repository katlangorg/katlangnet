import Proofs.Driver.MoreTargets

/-! Compare late-open placement with the declarative declaration, group and output lists. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {p : Point} {v : Reader}

variable {i : Nat}

variable {m : Parser} {xs : List Action} {b : Term} {es : List Term} {loc : source.Span}

variable {written : Option source.Span} {d : Usize}

variable {src : raw.Bundle} {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName} {start : Parser}
  {frame : Action}

open Machine (Steps)

theorem openGoals {w : SourceFile} {i : Nat} (expr : Expressions w i) : OpenGoals w i := by
  intro zone m p ids items loc src es xs start h fit
  by_cases lo : i ≤ w.s.page.words.length + 2097153
  · have later : Expressions w (i+1) := by
      intro k _ _ _ _ le
      exact expr k (Nat.le_trans (Nat.le_succ i) le)
    exact openGoalStep expr (openGoals later) start h fit
  exact False.elim (lo (start.trans (positionBound h.toCursor)))
termination_by w.s.page.words.length + 2097154 - i
decreasing_by omega

def late (items : Items) := !items.declarations.isEmpty || !items.groups.isEmpty || !items.rows.isEmpty

theorem State.late (state : State w zone m items ids names) (v : Reader) (s : Stack) :
    Parser.late_open {m with input := v,stack := s} (zone.frame items) = .ok (late items) := by
  obtain ⟨body,get,_,row,_,read⟩ := state.members.located
  have count := declsCount read.read
  obtain ⟨st,hit,order,_⟩ := state.activeTable
  obtain ⟨b,size,eq⟩ := sizeOfRows state.written
  have len := state.aligned.paired.length_eq
  have d : alloc.vec.Vec.is_empty body.declarations = .ok items.declarations.isEmpty := by
    simp [alloc.vec.Vec.is_empty,count];cases items.declarations <;> rfl
  have g : alloc.vec.Vec.is_empty st.order = .ok items.groups.isEmpty := by
    simp [alloc.vec.Vec.is_empty,order,len];cases items.groups <;> rfl
  have non : (b != 0#usize) = !items.rows.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne,eqval,eq]
  have tab : Declarations.table m.declarations zone.table = .ok st := by
    simp [Declarations.table,readAt,hit]
  simp only [Parser.late_open,Zone.frame,Arena.scope get,d,bind_ok,row,size,non,
    tab,g,Driver.late]
  cases items.declarations.isEmpty <;> cases items.groups.isEmpty <;> cases items.rows.isEmpty <;> simp

end

/-! Duplicate and late reports precede the first target. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m q : Parser} {b : Term} {loc : source.Span}

variable {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName}
  {test : InspectLoop} {frame : Action}

open Machine (Steps)

def maybeHere (test : Bool) (why : Problem) (m : Parser) : Result Parser :=
  if test then do
    let r ← Reader.here m.input why
    .ok {m with input := r}
  else .ok m

theorem At.maybeHere (h : At w r m.tree p m.input) (space : Space w p) (test : Bool)
    (why : Problem) (simple : Plain why := by trivial)
    (usual : reserved (Grammar.report why (locAt w p) simple) = false := by rfl) :
    ∃ z a, (∀ s, Driver.maybeHere test why {m with stack := s} = .ok {m with input := z,stack := s}) ∧
      Read w (maybeIssue test why (locAt w p) simple) p a () ∧ At w r m.tree a z ∧
      Motion p a 1 ∧ a.index = p.index := by
  obtain ⟨z,a,run,read,live,move,index⟩ := h.whenTrue space test why (locAt w p) simple usual
  refine ⟨_,_,?_,read,live,move,index⟩
  intro s
  cases test <;> simp [locAt] at run <;> simp [Driver.maybeHere,Reader.here,h.current,run]

def welcome (items : Items) (loc : source.Span) : Judgement Unit := do
  maybeIssue items.opened .DuplicateOpen loc (by trivial)
  maybeIssue (late items) .LateOpen loc (by trivial)

def prepareOpen (zone : Zone) (items : Items) (m : Parser) : Result Parser := do
  let q ← maybeHere items.opened .DuplicateOpen m
  let k ← Parser.late_open q (zone.frame items)
  maybeHere k .LateOpen q

theorem welcomeOpen (h : Live w (zone.activeMask ids) p m)
    (state : State w zone m items ids names) (space : Space w p 2) :
    ∃ z a, (∀ s, prepareOpen zone items {m with stack := s} = .ok {m with input := z,stack := s}) ∧
      Read w (welcome items (locAt w p)) p a () ∧ At w (zone.activeMask ids) m.tree a z ∧
      Motion p a 2 ∧ a.index = p.index := by
  obtain ⟨v,a,first,read,ok,move,index⟩ :=
    h.toAt.maybeHere (by unfold Space at *;omega) items.opened .DuplicateOpen
  obtain ⟨z,b,last,part',next,change,at'⟩ :=
    At.maybeHere (m := {m with input := v}) ok (move.space space le_rfl) (late items) .LateOpen
  refine ⟨_,_,?_,?_,next,move.trans change,at'.trans index⟩
  · intro s
    rw [prepareOpen,first,bind_ok,state.late v s,bind_ok]
    exact last s
  show Read w (welcome items (locAt w p)) p b ()
  unfold welcome
  apply Read.seq read
  simpa only [locAt,index] using part'

end

/-! A missing first target respects a prior lexical error on its physical line. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {b : Term}

variable {span : Option source.Span}

variable {zone : Zone} {items : Items}

open Machine (Steps)

def openSlot (zone : Zone) (items : Items) := rowAt zone {items with opened := true}

def noOpen (zone : Zone) (t : Token) (m : Parser) : Result Parser := do
  let (o,v) ← Reader.stand_in m.input (some t.line)
  let a ← (if core.option.Option.is_none o then Reader.error v .MissingOpenTarget t.span
    else .ok v)
  let inside ← groupedAt zone.kind
  if inside then do
    let b ← Reader.error a .OpenInGroup t.span
    .ok {m with input := b}
  else .ok {m with input := a}

def emptyOpen (s : Source) (zone : Zone) (items : Items) (t : Token) : Judgement Items := do
  if (← Grammar.substitute s (some t.line)).isNone then issue .MissingOpenTarget t.span
  if inParens zone.place then issue .OpenInGroup t.span
  pure {items with opened := true}

theorem noTarget (h : At w r m.tree p m.input) (space : Space w p 2)
    (zone : Zone) (items : Items) (t : Token) :
    ∃ z a, (∀ s, noOpen zone t {m with stack := s} = .ok {m with input := z,stack := s}) ∧
      Read w (emptyOpen w.s zone items t) p a {items with opened := true} ∧
      At w r m.tree a z ∧ Motion p a 2 := by
  let o := replacement w p (some t.line)
  obtain ⟨sub,ok⟩ := h.fill (some t.line)
  have change := Motion.fill w p (some t.line)
  obtain ⟨v,a,fail,read,live,after,_⟩ := ok.whenTrue (change.space space (by decide)) o.isNone
    .MissingOpenTarget t.span
  have move := change.trans after
  obtain ⟨z,b,fail',read',next,last,_⟩ := live.whenTrue (move.space space (by decide))
    (inParens zone.place) .OpenInGroup t.span
  refine ⟨_,_,?_,?_,next,move.trans last⟩
  · intro s
    change Reader.stand_in m.input _ = .ok (o,Recovery.fillIn m.input o) at sub
    change (if o.isNone then Reader.error (Recovery.fillIn m.input o) .MissingOpenTarget t.span
      else .ok (Recovery.fillIn m.input o)) = .ok v at fail
    simp at fail
    cases inside : inParens zone.place <;> simp [inside] at fail' <;>
      simp [noOpen,sub,fail,grouped_at,inside,fail']
  unfold emptyOpen
  apply Read.seq (substitute _ _ _)
  apply optionalThen read
  apply optionalThen read'
  exact .value _ _

end

/-! The production handler schedules the surrounding scope before consuming the open token. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs : List Action}

variable {span : Option source.Span}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName} {start : Parser}
  {frame : Action}

open Machine (Steps)

def openAgenda (zone : Zone) (items : Items) (t : Token) (m : Parser) : Result Parser := do
  let (items',t') ← raw.Tree.bundle m.tree
  Parser.body {m with tree := t'} (.Target (readyOpens zone items t.span items'))

def openWith (zone : Zone) (items : Items) (m : Parser) : Result Parser := do
  let (t,r) ← Reader.advance m.input
  let next := {m with input := r}
  let same ← Reader.same_line r
  if same then do
    let yes ← Parser.starts_target next true
    if yes then openAgenda zone items t next
    else noOpen zone t next
  else noOpen zone t next

theorem beginOpening (zone : Zone) (items : Items) (m : Parser) :
    Parser.begin_open m (zone.frame items) = (do
      let q ← prepareOpen zone items m
      let y ← Parser.body q (.Scope (zone.frame {items with opened := true}))
      openWith zone items y) := by
  simp only [Parser.begin_open,prepareOpen,maybeHere,Zone.frame,Aeneas.Std.bind_assoc]
  rfl

theorem opening (state : State w zone m items ids names)
    (live : Live w (zone.activeMask ids) p m)
    (room : xs.length < Usize.max) (space : Space w p 2)
    (invoked : Invokes w start frame xs m xs (fun q => Parser.begin_open q (zone.frame items))) :
    ∃ z a, Read w (welcome items (locAt w p)) p a () ∧ At w (zone.activeMask ids) m.tree a z ∧
      Motion p a 2 ∧ a.index = p.index ∧
      Invokes w start frame xs {m with input := z} (openSlot zone items::xs) (openWith zone items) := by
  obtain ⟨z,a,run,read,active,move,index⟩ := welcomeOpen live state space
  refine ⟨z,a,read,active,move,index,?_⟩
  intro s rest
  obtain ⟨t,stack,eq⟩ := invoked s rest
  obtain ⟨v,push,ok⟩ := Machine.push stack (openSlot zone items) room
  refine ⟨v,ok,eq.trans ?_⟩
  dsimp only
  rw [beginOpening,run,bind_ok]
  simp only [show openSlot zone items =
    .Body (.Scope (zone.frame {items with opened := true})) from rfl] at push
  simp [Parser.body,push]

end

/-! Classify the two legal routes after the open token. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v : Reader}

variable {i : Nat}

variable {m : Parser}

variable {span : Option source.Span}

variable {k : Usize}

variable {zone : Zone} {items : Items} {test : InspectLoop} {start : Parser}

open Machine (Steps)

def beginTargets (s : Source) (zone : Zone) (items : Items) (t : Token) :
    Judgement Items := do
  let i ← position
  if !s.same i || !startTarget s i true then
    emptyOpen s zone items t
  else
    openTail s zone items t.span (← part .opens)

theorem splitOpen (s : Source) (zone : Zone) (items : Items) :
    openRule s zone.place items = (do
      let t ← peek s
      welcome items t.span
      let _ ← consume s
      beginTargets s zone items t) := by
  simp only [openRule,welcome,maybeIssue,late,beginTargets,emptyOpen,openTail,inParens,
    openAfter,openMessages,corrections,corrected,seqAssoc,seqIf,seqValue]
  by_cases first : items.opened = true <;> by_cases later : late items = true <;>
    unfold late at later <;> simp only [first,later,↓reduceIte] <;> rfl

theorem openKind (w : SourceFile) {i : Nat} (tag : w.s.label i = .Open) :
    (w.s.word i).kind = .KeywordOpen := by
  have role := roleAt w i
  generalize w.s.label i = k at tag role
  cases role with
  | opening eq => exact eq
  | @identifier _ _ _ close _ _ _ _ =>
    cases close <;> simp only [Layout.nameRole,Layout.clauseLabel] at tag <;> split_ifs at tag
  | @exposed _ suffix _ _ =>
    cases suffix <;> simp [Layout.published] at tag <;> split_ifs at tag
  | collector _ _ | grace _ _ => split at tag <;> contradiction
  | other _ => contradiction

theorem openContinue (next : Cursor w a v)
    (take : Reader.advance m.input = .ok (w.s.word p.index,v)) (zone : Zone) (items : Items)
    (s : Stack) :
    openWith zone items {m with stack := s} =
      if !w.s.same a.index || !startTarget w.s a.index true then
        noOpen zone (w.s.word p.index) {m with input := v,stack := s}
      else openAgenda zone items (w.s.word p.index) {m with input := v,stack := s} := by
  have start := startsTarget (m := {m with input := v,stack := s}) next true
  cases same : w.s.same a.index <;> cases test : startTarget w.s a.index true <;>
    simp [openWith,take,next.line,same,start,test]

end

end RustM3.Driver
