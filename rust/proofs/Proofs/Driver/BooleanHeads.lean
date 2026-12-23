import Proofs.Driver.DeclarationHeads

/-! Skip the complete rejected head and own the next row without consuming it. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {idx : Usize} {word : Word} {b : Syntax.Arm} {q : Parser}

open Machine (Steps dispatch)

def maybeAdvance (v : Reader) (k : Kind) : Result Reader := do
  let b ← Reader.is v k
  if b then do
    let (_,a) ← Reader.advance v
    .ok a
  else .ok v

def matching (s : Source) (k : Kind) : Judgement Unit := do
  if (← peek s).kind = k then
    let _ ← consume s

theorem takeIf (h : At w r t p v) (k : Kind) (ne : k ≠ .EndOfFile) :
    ∃ z a, maybeAdvance v k = .ok z ∧ Read w (matching w.s k) p a () ∧
      At w r t a z ∧ Motion p a 0 := by
  by_cases kind : (w.s.word p.index).kind = k
  · have ne' : (w.s.word p.index).kind ≠ .EndOfFile := kind.symm ▸ ne
    refine ⟨_,_,?_,?_,h.advance ne',Motion.consume w p⟩
    · simp [maybeAdvance,h.check,kind,h.toCursor.advance]
    unfold matching
    apply Read.seq (look _ _)
    rw [ite_eq_left kind]
    exact (eat _ _).seq (.value _ _)
  refine ⟨_,_,by simp [maybeAdvance,h.check,kind],?_,h,Motion.stay _⟩
  unfold matching
  apply Read.seq (look _ _)
  rw [ite_eq_right kind]
  exact .value _ _

def rejectBoolean (v : Reader) (id : Usize) : Result Reader := do
  let t ← Reader.current v
  let a ← Reader.here v (.ReservedBoolean t.kind)
  let (t1,i,n,o,o1,o2,i1,b1,o3,o4,i2,i3,i4) ← Parser.reserved_literal_loop0 a id
  let b ← Parser.reserved_literal_loop1 ⟨t1,i,n,o,o1,o2,i1,b1,o3,o4,i2,i3,i4⟩
  let c ← maybeAdvance b .Equals
  Reader.own c

def rejectRule (s : Source) (last : Nat) : Judgement Unit := do
  let t ← peek s
  issue (.ReservedBoolean t.kind) t.span
  takeWords s (last + 1 - (← position))
  let _ ← stars s
  matching s .Equals
  claim s

theorem rejectLiteral (h : At w r t p v) (room : Space w p) (id : Usize)
    (bound : id.val < w.s.page.words.length) :
    ∃ z a, rejectBoolean v id = .ok z ∧ Read w (rejectRule w.s id.val) p a () ∧
      At w r t a z ∧ Motion p a 1 ∧ id.val < a.index := by
  let term := w.s.word p.index
  let msg := Grammar.report (.ReservedBoolean term.kind) term.span
  let e := said p msg
  let k := id.val+1-e.index
  let f := beyond w.s e k
  obtain ⟨n,issue,now⟩ := h.issue room (.ReservedBoolean term.kind) term.span
  obtain ⟨a,skip,once,idx⟩ := skipBoolean now id bound
  obtain ⟨b,scan,twice⟩ := starRun once (f := Parser.reserved_literal_loop1)
    (by intro z;rw [Parser.reserved_literal_loop1])
  obtain ⟨c,q,step,read,last,mv⟩ := takeIf twice .Equals (by decide)
  obtain ⟨own',ok⟩ := last.own
  have move := (Motion.report p msg).trans ((beyondMotion w e k).trans
    ((shiftMotion f (starCount w.s f.index)).trans (mv.trans (Motion.own w q))))
  refine ⟨_,_,?_,?_,ok,move,?_⟩
  · dsimp only [term] at issue
    simp only [rejectBoolean,h.current,Reader.here,bind_ok,issue,skip,readerFields]
    cases a
    simp [scan,step,own']
  · unfold rejectRule
    apply Read.seq (look _ _)
    apply Read.seq (error _ _ _ _)
    apply Read.seq (pos _ _)
    apply Read.seq (wordsRead _ _ _)
    apply Read.seq (readMarkers _ _ (isStar w.s))
    exact read.seq (own _ _)
  have tail : f.index ≤ (ownedBy w q).index :=
    ((shiftMotion f (starCount w.s f.index)).trans (mv.trans (Motion.own w q))).progress
  change f.index = max p.index (id.val+1) at idx
  omega

end

/-! The rejected head makes strict progress even without an equals token. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm}
  {m y : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {next : Items}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

theorem seqIf {α β} (c : Prop) [Decidable c] (x y : Judgement α) (f : α → Judgement β) :
    ((if c then x else y) >>= f) = (if c then x >>= f else y >>= f) := by
  split <;> rfl

theorem seqValue {α β} (x : α) (f : α → Judgement β) :
    ((pure x : Judgement α) >>= f) = f x := rfl

theorem bindFour {α β γ δ ε : Type} (x : Result α) (f : α → Result β)
    (g : α → β → Result γ) (h : γ → Result δ) (k : δ → Result ε) :
    (do
      let a ← x
      let b ← f a
      let c ← g a b
      let d ← h c
      k d) = (do
        let d ← (do
          let a ← x
          let b ← f a
          let c ← g a b
          h c)
        k d) := by
  simp
  rfl

theorem booleanLine {id : Usize} (state : State w zone m items ids names)
    (h : Live w (zone.activeMask ids) p m) (room : Space w p)
    (label : w.s.label p.index = .Reserved id)
    (live : start.input.stopped = false)
    (call : Leading w start frame xs zone m items (fun m => Parser.reserved_literal m id)) :
    Doing w start frame xs zone m p items items (do
      reservedLiteral w.s id.val
      pure items) := by
  obtain ⟨le,lt⟩ := booleanRole (w.start.location.heads p.index) label
  obtain ⟨v,a,maybe,yes,now,move⟩ := takeIf h.toAt .KeywordPublic (by decide)
  obtain ⟨z,b,run,read,ok,cost,next⟩ := rejectLiteral now (move.space room le_rfl) id lt
  have full := move.trans cost
  have gt := Nat.add_lt_add_of_lt_of_le (le.trans_lt next) full.filled
  have step : Steps w.text start (frame::xs) {m with input := z} (rowAt zone items::xs) := by
    apply Invokes.keep call live
    intro stack
    have link : Parser.reserved_literal {m with stack := stack} id = (do
        let r ← maybeAdvance m.input .KeywordPublic
        let t ← rejectBoolean r id
        .ok {m with input := t,stack := stack}) := by
      simp only [Parser.reserved_literal,rejectBoolean,maybeAdvance,Aeneas.Std.bind_assoc]
      repeat' first | apply congrArg | funext v
      rcases v with ⟨t1,i,n,o,o1,o2,i1,b1,o3,o4,i2,i3,i4⟩
      let second : Reader := ⟨t1,i,n,o,o1,o2,i1,b1,o3,o4,i2,i3,i4⟩
      exact bindFour (Parser.reserved_literal_loop1 second)
        (fun b => Reader.is b .Equals)
        (fun b x => if x then do
          let (_,a) ← Reader.advance b
          .ok a
        else .ok b) Reader.own (fun r4 => .ok {m with input := r4,stack := stack})
    simp [link,maybe,run]
  have derive : Read w (reservedLiteral w.s id.val) p b () := by
    have eq : reservedLiteral w.s id.val = (matching w.s .KeywordPublic >>= fun _ =>
        rejectRule w.s id.val) := by
      simp only [reservedLiteral,matching,rejectRule,seqAssoc,seqIf,seqValue]
    rw [eq]
    exact yes.seq read
  apply Runs.earlier _ step
  apply follows derive
  exact pureRun (unchangedRow state h ok full gt)

end

/-! A leading Grace run ends in a real property head on the same line. -/

section

variable {w : SourceFile}

variable {x : Pat} {i j : Nat}

variable {s : Source} {word : Word}

variable {next : Items}

open Machine (Steps dispatch)

variable {start : Parser}

open Layout (Role graceful)

theorem roleAt (w : SourceFile) (i : Nat) : Role w.s.page i (w.s.label i) :=
  w.start.location.heads i

theorem graceEdge {h : layout.Head} (role : Role w.s.page i h) (eq : h = .GracedProperty) :
    (w.s.word i).kind = .Tilde ∧ (w.s.word i).line = (w.s.word (i+1)).line ∧
      graceful (w.s.label (i+1)) = true := by
  cases role with
  | identifier k named _ _ _ =>
    simp only [Layout.nameRole] at eq
    split_ifs at eq
    simp only [Layout.clauseLabel] at eq
    split at eq <;> first | contradiction | split at eq <;> contradiction
  | @exposed i suffix _ _ =>
    split at eq
    · cases suffix <;> simp [Layout.published] at eq
      split at eq <;> contradiction
    contradiction
  | grace letter suffix =>
    split at eq
    · rename_i edge
      rw [←Grammar.labelUnique suffix (roleAt w _) rfl]
      exact ⟨letter,edge⟩
    contradiction
  | collector _ _ => split at eq <;> contradiction
  | _ => contradiction

theorem graceStops (w : SourceFile) (i : Nat)
    (label : w.s.label i = .GracedProperty) :
    let j := i+1+suffixCount w.s .Tilde (i+1)
    w.s.label j ≠ .GracedProperty ∧ terminal (w.s.word j).kind = false := by
  obtain ⟨letter,line,next⟩ := graceEdge (roleAt w i) label
  have inside : i < w.s.page.words.length :=
    Nat.lt_of_not_ge (fun atEnd => by
      have eq := (w.s.page.final _).mpr atEnd
      exact Kind.noConfusion (letter.symm.trans eq))
  by_cases tilde : (w.s.word (i+1)).kind = .Tilde
  · have again : w.s.label (i+1) = .GracedProperty := by
      generalize i+1 = j at next tilde ⊢
      have role := roleAt w j
      generalize w.s.label j = tag at next role ⊢
      cases role with
      | identifier _ named _ _ _ =>
        change (w.s.page.word _).kind = .Tilde at tilde
        simp [Layout.named,tilde] at named
      | exposed letter _ | opening letter | collector letter _ =>
        change (w.s.page.word _).kind = .Tilde at tilde
        rw [tilde] at letter;contradiction
      | grace _ _ => split at next <;> simp_all only [graceful,Bool.false_eq_true,true_and,↓reduceIte]
      | other _ => contradiction
    have ok : suffixTest w.s .Tilde (i+1) = true := by
      have same := congrArg UScalar.val line
      simp [suffixTest,tilde,Source.canContinue,Source.previous,Layout.continues,same,
        Layout.sameLine]
    have room : i+1 < w.s.page.words.length :=
      Nat.lt_of_not_ge (fun atEnd => by
        have eq := (w.s.page.final _).mpr atEnd
        exact Kind.noConfusion (tilde.symm.trans eq))
    dsimp only [suffixCount]
    rw [runMore room ok,Nat.add_comm (runLength _ _ _) 1,←Nat.add_assoc]
    exact graceStops w (i+1) again
  have deny : suffixTest w.s .Tilde (i+1) = false := by simp [suffixTest,tilde]
  have no : w.s.label (i+1) ≠ .GracedProperty :=
    fun h => tilde (graceEdge (roleAt w _) h).1
  have non : terminal (w.s.word (i+1)).kind = false := by
    have role := roleAt w (i+1)
    generalize i+1 = j at next role ⊢
    generalize w.s.label j = tag at next role
    cases role with
    | identifier _ named _ _ _ =>
      rcases named with x|x|x <;> simp [Source.word,x,terminal]
    | exposed x _ | opening x | collector x _ | grace x _ =>
      simp [Source.word,x,terminal]
    | other _ => contradiction
  simp only [suffixCount,runStop deny,Nat.add_zero]; exact ⟨no,non⟩
termination_by w.s.page.words.length-i
decreasing_by omega

end

/-! An adjacent declaration or expression requires a separator exactly once. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {word : Word} {b : Syntax.Arm}

open Machine (Steps dispatch)

def sepFor (seen : Bool) (x : Token) (v : Reader) : Result Reader :=
  if seen then do
    let same ← Reader.same_line v
    if same then do
      let first ← layout.starts x.kind
      if first then Reader.unseparated v x .Unseparated
      else do
        let dec ← Reader.declares v
        if dec then Reader.unseparated v x .Unseparated else .ok v
    else .ok v
  else .ok v

theorem separateRow (h : At w r t p v) (room : Space w p) (b : Items) :
    ∃ z a, sepFor b.seen (w.s.word p.index) v = .ok z ∧
      Read w (rowSeparator w.s b p.index) p a () ∧ At w r t a z ∧
      a.index = p.index ∧ Motion p a 1 := by
  let x := w.s.word p.index
  let yes := b.seen && w.s.same p.index &&
    (Layout.starts x.kind || Layout.declares (w.s.label p.index))
  have eq : sepFor b.seen x v = (if yes then Reader.unseparated v x .Unseparated else .ok v) := by
    unfold sepFor
    cases seen : b.seen <;> cases line : w.s.same p.index <;>
      cases first : Layout.starts x.kind <;> cases dec : Layout.declares (w.s.label p.index) <;>
      simp [yes,seen,h.line,line,h.declares,dec,Layout.startsAt,first]
  by_cases check : yes = true
  · obtain ⟨a,z,run,read,ok,same,move⟩ := h.separator x .Unseparated room
    rw [ite_eq_left check] at eq
    refine ⟨z,a,eq.trans run,?_,ok,same,move.motion⟩
    unfold rowSeparator
    erw [ite_eq_left check]
    exact read
  rw [ite_eq_right check] at eq
  refine ⟨v,p,eq,?_,h,rfl,(Motion.stay p).weaken (by decide)⟩
  unfold rowSeparator
  erw [ite_eq_right check]
  exact .value _ _

end

end RustM3.Driver
