import Proofs.Driver.RetireGroups
import Proofs.Driver.WritePatterns
import Proofs.Driver.Actions
import Proofs.Driver.PatternValues
import Proofs.Driver.ReplacePatterns

/-! A completed row earns the budget and progress required to continue its caller. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {p a : Point}

variable {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {m q y : Parser} {zone : Zone}
  {items : Items} {xs : List Action}

variable {b' : Point} {next : Items} {body : Syntax.Scope}

def rowAt (zone : Zone) (items : Items) := Action.Body (.Scope (zone.frame items))

/-- The progress test counts a claimed lexer substitution as well as a
consumed token. An entire row must pay for its stored results, including
the families postponed to scope exit. -/
structure RowDone (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (q : Parser) (a : Point) (next : Items) : Prop where
  ready : OnRow w zone q a next
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  moved : positionOf p < positionOf a
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  paid : Paid m p q a (unitsFor items) (unitsFor next)

def Rows (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m p items xs⦄, i ≤ positionOf p → OnRow w zone m p items →
    Allows w m p xs (unitsFor items+188) →
    Runs w m p (rowAt zone items::xs) (Grammar.scope w.s zone.place items) xs
      (ReturnedScope w zone m p items)

theorem ReturnedScope.previous (h : ReturnedScope w zone q a next y b' body)
    (row : RowDone w zone m p items q a next) :
    ReturnedScope w zone m p items y b' body := by
  refine ⟨⟨h.toLive,h.toBase,row.progress.trans h.progress,row.filled.trans h.filled,
    h.opensBack.trans row.opensBack,h.depthBack.trans row.depthBack⟩,
    h.result,h.block,h.ended,?_⟩
  exact row.paid.trans h.paid row.moved.le h.toTrip.forward (by omega)

theorem RowDone.proceed (row : RowDone w zone m p items q a next)
    (lo : i ≤ positionOf p) (budget : Allows w m p xs (unitsFor items+188))
    (rec' : Rows w (i+1)) :
    Runs w q a (rowAt zone next::xs) (part (.scope zone.place next)) xs
      (ReturnedScope w zone m p items) := by
  obtain ⟨ids,names,state,live⟩ := row.ready
  have fit : Allows w q a xs (unitsFor next+188) :=
    budget.after row.paid row.moved.le live.limit (by omega)
  exact ((rec' (Nat.lt_of_le_of_lt lo row.moved) ⟨ids,names,state,live⟩ fit).child
    (n := .scope zone.place next)).map fun _ _ _ h => h.previous row

end

/-! End of file and a closer local to the caller complete precisely this scope. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {t : raw.Tree} {p : Point}

variable {x : Pat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m q : Parser}
  {mask : Mask} {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

def stray (zone : Zone) (t : Token) :=
  t.kind ≠ .EndOfFile ∧ (zone.place matches .file) = true

theorem completedReturn (h : Concluded w zone m q p items.groups items.declarations
      items.opens items.rows)
    (end' : ¬ stray zone (w.s.word p.index)) :
    ReturnedScope w zone m p items q (checkedNotes p items.groups) (finishedScope zone items) := by
  have plain := classBody _ _ _ _ h.toLinesAt
  have active := h.live.restrict (mask := zone.outer) (fun _ x => .inl x)
  refine ⟨⟨active,h.toBase,le_rfl,le_rfl,rfl,rfl⟩,plain,rfl,?_,?_⟩
  · intro root
    have eof : (w.s.word p.index).kind = .EndOfFile := by
      by_contra ne
      exact end' ⟨ne,by rw [root]⟩
    exact Nat.le_antisymm h.live.limit ((w.s.page.final _).mp eof)
  have size := h.size
  have cost := finishedScopeCharge items.opens items.rows
    (closedMembers items.declarations items.groups) zone.block
  unfold limitFor at size
  unfold Paid unitsFor finishedScope
  omega

set_option maxHeartbeats 1300000 in
theorem endRow (h : State w zone m items ids names)
    (live : Live w (zone.activeMask ids) p m)
    (fit : Allows w m p xs (unitsFor items+188))
    (stop : terminal (w.s.word p.index).kind = true)
    (end' : ¬ stray zone (w.s.word p.index)) :
    Runs w m p (rowAt zone items::xs) (Grammar.scope w.s zone.place items) xs
      (ReturnedScope w zone m p items) := by
  have space : FitsGroups w p items.declarations items.groups := by
    refine ⟨fit.space (by unfold unitsFor;omega),?_⟩
    unfold Allows unitsFor at fit;unfold limitFor;omega
  obtain ⟨q,run,final⟩ := finishBody h live space
  refine .done ?_ ?_ (completedReturn final end')
  · apply Steps.keep live.live
    intro stack _
    have endRun := run stack
    by_cases eof : (w.s.word p.index).kind = .EndOfFile
    · simp [dispatch,rowAt,Parser.parse_body,Parser.row,live.current,Layout.sameKind,eof,endRun]
    have ne : zone.place ≠ .file := fun eq => end' ⟨eof,by rw [eq]⟩
    cases pl : zone.place with
    | file => contradiction
    | parenthesis | braces =>
      simp [dispatch,rowAt,Parser.parse_body,Parser.row,live.current,Layout.sameKind,eof,
        close_eq,stop,Zone.frame,Zone.kind,pl] at endRun ⊢
      exact endRun
  unfold Grammar.scope
  apply Read.seq (look _ _)
  rw [ite_eq_left stop]
  erw [ite_eq_right end']
  apply Read.seq (logRule _ _ _)
  exact .value _ _

end

/-! Synthetic pattern holes receive the next distinct serial even on malformed heads. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {m q y start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action} {act : Handler}

def nextHole (p : Point) := {p with holes := p.holes+1}

def newHole (m : Parser) :=
  {m with declarations := {m.declarations with holes := Layout.inc m.declarations.holes}}

theorem Live.hole (h : Live w r p m) (room : p.holes < Usize.max) :
    Live w r (nextHole p) (newHole m) := by
  refine ⟨⟨{h.toCursor with },{h.toJournal with },h.live⟩,h.numbers,?_,h.assignments,h.groups,h.cert,h.ownedSlots⟩
  simp [nextHole,newHole,Layout.inc_val m.declarations.holes (by rwa [h.holes]),h.holes]

theorem finishHole (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (motion : Motion p a 6) (advance : Grammar.boundary (w.s.word p.index).kind = false → p.index < a.index)
    (after : At w r m.tree a v) (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys act)
    (step : ∀ s, act {m with stack := s} = Parser.hole {m with stack := s,input := v} id) :
    Runs w start a (frame::xs) holePattern ys (WroteOne w r m p id vs) := by
  let k := m.declarations.holes
  have room : a.holes < Usize.max := by rw [motion.holes];unfold Allows bill at budget;omega
  obtain ⟨t,put,wrote⟩ := putPlain (item := .hole k.val) h (Into.room budget (by decide))
    (Label.hole (i := k)) rfl rfl trivial motion advance after
  let q := {m with tree := t,input := v}
  change Wrote w r m p id vs 24 350 q a [.hole k.val] at wrote
  refine .done (entry.keep (y := newHole q) live ?_) (.view (.pass (.value _ _))) ?_
  · intro s
    rw [step]
    simp [Parser.hole,lift,k,put,newHole,q,Layout.inc]
  change Wrote w r m p id vs 24 350 (newHole q) (nextHole a) [.hole a.holes]
  rw [show a.holes = k.val from motion.holes.trans h.holes.symm]
  refine ⟨wrote.toLive.hole room,⟨{wrote.batch.toApart with },wrote.batch.level,wrote.batch.size,wrote.batch.stored⟩,
    wrote.progress,wrote.filled,wrote.opensBack,wrote.depthBack,wrote.productive,wrote.ordered,?_⟩
  have cost : bill (newHole q) (nextHole a) ≤ bill m p+7 := by
    have := motion.bill m
    have change' : bill q a = bill m a := by
      have max := Into.room budget (by decide)
      rw [Arena.pushPattern h.index _ max] at put
      simp at put
      unfold q
      rw [←put]
      simp [bill,write_val]
    have plus : bill (newHole q) (nextHole a) = bill q a+1 := by simp [bill,nextHole,newHole];omega
    omega
  rw [Paid,pieces_single,show descendants (.hole k.val) = [] from rfl,List.length_nil]
  unfold bonus
  split <;> omega

end

/-! A negative pattern requires an adjacent numeric token. A missing or separated number creates a hole. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

theorem Motion.own (w : SourceFile) (p : Point) : Motion p (ownedBy w p) 0 :=
  ⟨le_rfl,le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩

theorem patMinus (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (k : (w.s.word p.index).kind = .Minus) :
    PatRun w r m p id vs ys (minusPattern w.s) (fun u => Parser.negative_pattern u id) := by
  let op := w.s.word p.index
  let a := advancePoint w p
  let t := w.s.word a.index
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  have first := h.toAt.advance ne
  have adv : p.index < a.index := by unfold a;rw [consumedIndex ne];omega
  have space : Space w p 4 := budget.space (by omega)
  have read := Motion.consume w p
  by_cases num : t.kind = .Number
  · have live : t.kind ≠ .EndOfFile := by simp [num]
    have second := first.advance live
    have le : p.index < (advancePoint w a).index := adv.trans_le (Motion.consume w a).progress
    have both := read.trans (Motion.consume w a)
    obtain ⟨n,data,small⟩ := (valid w a.index).1 num
    by_cases tight : adjacent op t = true
    · let g := across op.span t.span
      apply plainPat (item := .num true n.val g) h (Into.room budget (by decide))
        (Label.number (i := n)) rfl rfl small (both.weaken (by decide)) le second
      · unfold minusPattern
        apply Read.seq (eat _ _)
        apply Read.seq (look _ _)
        simp only [show (w.s.word (advancePoint w p).index).kind = .Number from num,ne_eq,
          not_true_eq_false,ite_false]
        apply Read.seq (eat _ _)
        rw [ite_eq_left tight]
        unfold a at data
        simp [numeric,data]
        exact .value _ _
      intro u put s
      have attach : lexer.attached op t = .ok true := by rw [adjacency];exact congrArg _ tight
      simp only [g,op,t,a,advancePoint,across] at num data put attach
      simp [Parser.negative_pattern,h.toCursor.advance,first.current,Layout.sameKind,num,
        first.toCursor.advance,attach,patterns.number,data,reader.through,core.option.Option.is_some,put]
    intro start frame xs active entry
    unfold minusPattern
    apply follows (eat _ _)
    apply follows (look _ _)
    rw [ite_eq_right (not_not.mpr num)]
    apply follows (eat _ _)
    rw [ite_eq_right tight]
    apply follows (error _ _ _ _)
    obtain ⟨n,issue,done⟩ := second.issue (both.space space (by decide)) .DetachedNegativePattern op.span
    apply finishHole h budget ((both.trans (Motion.report _ _)).weaken (by decide)) (fun _ => le) done active entry
    intro s
    have detached : lexer.attached op t = .ok false := by rw [adjacency];exact congrArg _ (Bool.eq_false_iff.mpr tight)
    simp only [op,t,a,advancePoint] at num issue detached
    simp [Parser.negative_pattern,h.toCursor.advance,first.current,Layout.sameKind,num,
      first.toCursor.advance,detached,issue]
  intro start frame xs active entry
  unfold minusPattern
  apply follows (eat _ _)
  apply follows (look _ _)
  rw [ite_eq_left num]
  apply follows (error _ _ _ _)
  apply follows (own _ _)
  obtain ⟨n,issue,done⟩ := first.issue (read.space space (by decide)) .MissingNegativeNumber t.span
  obtain ⟨claim,after⟩ := done.own
  apply finishHole h budget (((read.trans (Motion.report _ _)).trans (Motion.own w _)).weaken (by decide))
    (fun _ => adv) after active entry
  intro s
  simp only [t,a,advancePoint] at num issue
  simp [Parser.negative_pattern,h.toCursor.advance,first.current,Layout.sameKind,num,Reader.here,issue,claim]

end

end RustM3.Driver
