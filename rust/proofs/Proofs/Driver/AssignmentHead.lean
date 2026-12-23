import Proofs.Driver.Property
import Proofs.Driver.CountLoop

/-! The suffix lookahead for a binding always reaches an identifier and a comma or equals. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {a : Point}

variable {x : Pat} {i j : Nat}

variable {s : Source} {word : Word}

open Machine (Steps dispatch)

variable {k : raw.Patterns} {h' : layout.Head}

/-- The suffix after a target name and its possible misplaced output markers. -/
def targetEnd (s : Source) (i : Nat) : Prop :=
  (s.word i).kind = .Equals ∨
    (s.word i).kind = .Comma ∧ Layout.target (s.label (i+1)) = true

def nameStart (s : Source) (i : Nat) := i + starCount s i

theorem nameStart_more (test : (s.word i).kind = .Star) :
    nameStart s i = nameStart s (i+1) := by
  have lt : i < s.page.words.length :=
    Nat.lt_of_not_ge (mt (s.page.final _).mpr (show (s.word i).kind ≠ .EndOfFile by simp [test]))
  unfold nameStart starCount
  rw [runMore lt (show isStar s i = true by simp [isStar,test])]
  omega

theorem bindingWord (role : Layout.Role w.s.page i h') (targetCase : Layout.target h' = true) :
    (w.s.word (nameStart w.s i)).kind = .Identifier ∧
    targetEnd w.s (nameStart w.s (nameStart w.s i+1)) := by
  induction role with
  | @identifier k j suffix close named after later _ _ =>
    have cases' : (w.s.word k.val).kind = .Identifier ∨
        Layout.boolean (w.s.page.word k.val).kind = true := by
      rcases named with x|x|x <;> simp [Source.word,x,Layout.boolean]
    have used : (w.s.word k.val).kind = .Identifier ∧ targetEnd w.s j := by
      unfold Layout.nameRole at targetCase
      split at targetCase
      · rename_i eq
        split at targetCase
        · contradiction
        exact ⟨cases'.resolve_right (by assumption),Or.inl eq.1⟩
      split at targetCase
      · rename_i cond
        refine ⟨cases'.resolve_right (by simp [cond.1]),Or.inr ⟨cond.2.1,?_⟩⟩
        rw [←Grammar.labelUnique later (roleAt w _) rfl]
        exact cond.2.2.2
      cases close <;> simp only [Layout.clauseLabel] at targetCase
      · contradiction
      split at targetCase <;> contradiction
    have zero : starCount w.s k.val = 0 := runStop (by simp [isStar,used.1])
    have stop : (w.s.word j).kind ≠ .Star := by
      rcases used.2 with eq|⟨eq,_⟩ <;> simp [eq]
    have run := takenStars w.s (k.val+1) j after.2.1 after.1
      (fun n lo lt => (after.2.2.1 n lo lt).1) stop
    simp only [nameStart,zero,Nat.add_zero,run]
    exact used
  | @collector i suffix first _ ih =>
    rw [nameStart_more (s := w.s) first]
    split at targetCase
    · rename_i good
      exact ih good.2
    contradiction
  | @exposed i suffix _ _ _ =>
    cases suffix <;> simp only [Layout.published] at targetCase <;> split_ifs at targetCase <;> contradiction
  | grace _ _ _ => split at targetCase <;> contradiction
  | _ => contradiction

end

/-! Trailing markers after an assignment target are all consumed and reported. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {s : Source} {more : List Group} {word : Word}

open Machine (Steps dispatch)

variable {id : source.Span}

def stripAssignment (s : Source) (id : source.Span) : Judgement Unit := do
  if (← peek s).kind = .Star then
    let first ← peek s
    let _ ← stars s
    issue (.MarkedTarget id) (across first.span (← preceding s).span)

def dropMarkers (v : Reader) (id : source.Span) : Result Reader := do
  let more ← Reader.is v .Star
  if more then
    let (marker, v') ← Reader.advance v
    let after ← Parser.assignment_target_loop1 v'
    let span ← Reader.from after marker.span
    Reader.error after (.MarkedTarget id) span
  else .ok v

theorem stripMarkers (h : At w r t p v) (room : Space w p) (id : source.Span) :
    ∃ z a, dropMarkers v id = .ok z ∧ Read w (stripAssignment w.s id) p a () ∧
      At w r t a z ∧ Motion p a 1 ∧ a.index = nameStart w.s p.index := by
  by_cases test : (w.s.word p.index).kind = .Star
  · have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [test]
    have child := h.advance ne
    rw [shiftOne ne (by simp [faultWeight,test])] at child
    obtain ⟨after,step,ok⟩ := starRun (f := Parser.assignment_target_loop1) child
      (by intro v;rw [Parser.assignment_target_loop1])
    have full : At w r t (shifted p (starCount w.s p.index)) after := by
      unfold starCount
      rw [runMore (h.more ne) (show isStar w.s p.index = true by simp [isStar,test]),←shiftNext]
      exact ok
    let a := shifted p (starCount w.s p.index)
    obtain ⟨_,put,done⟩ := full.issue room (.MarkedTarget id)
      (across (w.s.word p.index).span (w.s.previous a.index).span)
    refine ⟨_,_,?_,?_,done,(shiftMotion _ _).trans (Motion.report _ _),rfl⟩
    · have thru : Reader.from after (w.s.word p.index).span =
          .ok (across (w.s.word p.index).span (w.s.previous a.index).span) := full.before
      simp [dropMarkers,h.check,test,h.toCursor.advance,step,thru,put]
    unfold stripAssignment
    apply Read.seq (look _ _)
    rw [ite_eq_left test]
    apply Read.seq (look _ _)
    apply Read.seq (readMarkers _ _ (isStar w.s))
    exact .view (.view (.pass (.value _ _)))
  have none : starCount w.s p.index = 0 := runStop (by simp [isStar,test])
  refine ⟨v,p,by simp [dropMarkers,h.check,test],?_,h,(Motion.stay _).weaken (by decide),
    by simp [nameStart,none]⟩
  unfold stripAssignment
  apply Read.seq (look _ _)
  rw [ite_eq_right test]
  exact .value _ _

end

/-! Prefix markers on targets require adjacency and single occurrence. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

open Machine (Steps dispatch)

variable {loc : source.Span}

def targetBinder (first token : Token) (n : Nat) : raw.Binder :=
  if n = 1 ∧ adjacent first token then .Collect first.span else .Fixed

def checkTargetMarker (first token : Token) (n : Nat) : Judgement Unit := do
  let span := across first.span token.span
  if n = 1 ∧ adjacent first token = false then issue (.DetachedCollect token.span) span
  if n > 1 then issue (.RepeatedCollect token.span) span

def readTargetMarker (v : Reader) (first token : Token) (n : Usize) :
    Result (Reader × raw.Binder) := do
  if n = 1#usize then
    let yes ← lexer.attached first token
    if yes then .ok (v,.Collect first.span)
    else
      let span ← reader.through first.span token.span
      let z ← Reader.error v (.DetachedCollect token.span) span
      .ok (z,.Fixed)
  else
    let z ← (if n > 1#usize then do
      let span ← reader.through first.span token.span
      Reader.error v (.RepeatedCollect token.span) span
    else .ok v)
    .ok (z,.Fixed)

theorem assignmentMarker (h : At w r t p v) (room : Space w p) (first token : Token)
    (n : Usize) :
    ∃ z a, readTargetMarker v first token n = .ok (z,targetBinder first token n.val) ∧
      Read w (checkTargetMarker first token n.val) p a () ∧ At w r t a z ∧
      Motion p a 1 ∧ a.index = p.index := by
  have tight : lexer.attached first token = .ok (adjacent first token) := adjacency _ _
  let loc := across first.span token.span
  by_cases single : n = 1#usize
  · subst n
    cases joined : adjacent first token with
    | true =>
      exact ⟨v,p,by simp [readTargetMarker,tight,joined,targetBinder],
        by simp [checkTargetMarker,joined];exact .value _ _,h,(Motion.stay _).weaken (by decide),rfl⟩
    | false =>
      obtain ⟨_,put,done⟩ := h.issue room (.DetachedCollect token.span) loc
      refine ⟨_,_,?_,?_,done,Motion.report _ _,rfl⟩
      · simp only [loc,across] at put
        simp [readTargetMarker,tight,joined,targetBinder,reader.through,put]
      simp [checkTargetMarker,joined]
      exact (error _ _ _ _).seq (.value _ _)
  have different : n.val ≠ 1 := fun eq => single (UScalar.eq_of_val_eq eq)
  by_cases repeated : n.val > 1
  · have yes : n > 1#usize := repeated
    obtain ⟨_,put,done⟩ := h.issue room (.RepeatedCollect token.span) loc
    refine ⟨_,_,?_,?_,done,Motion.report _ _,rfl⟩
    · simp only [loc,across] at put
      simp [readTargetMarker,single,yes,reader.through,put,targetBinder,different]
    simp [checkTargetMarker,different,repeated]
    exact error _ _ _ _
  have no : ¬n > 1#usize := repeated
  exact ⟨v,p,by simp [readTargetMarker,single,no,targetBinder,different],
    by simp [checkTargetMarker,different,repeated];exact .value _ _,h,(Motion.stay _).weaken (by decide),rfl⟩

end

/-! The target rule split at the two marker runs. -/

section

variable {w : SourceFile} {r : Mask} {v z : Reader}

variable {s : Source} {b : Syntax.Arm} {m : Parser}

open Machine (Steps dispatch)

def assignmentPat (b : raw.Binding) : Pat := .bind b.name (Storage.binding b.binder)

def assignName (first token : Token) (n : Nat) : raw.Binding :=
  ⟨token.span,targetBinder first token n⟩

theorem assignment_parts (s : Source) : targetItem s = (do
    let first ← peek s
    let count ← stars s
    let token ← consume s
    checkTargetMarker first token count
    Grammar.binding s token.span
    stripAssignment s token.span
    pure (assignmentPat (assignName first token count))) := by
  unfold targetItem
  repeat' first | apply congrArg | funext v
  rename_i first count
  by_cases single : count = 1 <;> cases tight : adjacent first v <;>
    simp [assignmentPat,assignName,stripAssignment,checkTargetMarker,targetBinder,
      single,tight,seqIf,seqAssoc,seqValue,Storage.binding]

def oneTarget (w : SourceFile) (m : Parser) : Result (raw.Binding × Parser) := do
  let first ← Reader.current m.input
  let r ← Parser.assignment_target_loop0 m.input
  let count := core.num.Usize.saturating_sub r.at m.input.at
  let (token,v) ← Reader.advance r
  let (z,b) ← readTargetMarker v first token count
  let bound ← Reader.binding z w.text token.span
  let after ← dropMarkers bound token.span
  .ok (⟨token.span,b⟩,{m with input := after})

theorem oneTarget_eq (w : SourceFile) (m : Parser) :
    Parser.assignment_target m w.text = oneTarget w m := by
  simp only [Parser.assignment_target,oneTarget,lift,bind_ok,readTargetMarker,dropMarkers,
    Aeneas.Std.bind_assoc]
  repeat' first | apply congrArg | funext v
  cases v <;> simp [Aeneas.Std.bind_assoc]
  apply congrArg
  funext pair
  rcases pair with ⟨_,_⟩
  simp [Aeneas.Std.bind_assoc]

end

/-! One deconstruction target with the exact source position and diagnostics. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {more : List Group} {word : Word} {b : Syntax.Arm} {m y : Parser}

variable {next : Items}

open Machine (Steps dispatch)

variable {start : Parser}

variable {c d e : Point}

def insideText (w : SourceFile) (b : raw.Binding) : Prop :=
  b.name.start.val ≤ b.name.end.val ∧ b.name.end.val ≤ w.text.val.length

theorem assignmentWord (h : At w r t p v) (room : Space w p 3)
    (test : Layout.target (w.s.label p.index) = true) :
    ∃ b z a, (∀ m : Parser, Parser.assignment_target {m with input := v} w.text =
        .ok (b,{m with input := z})) ∧
      Read w (targetItem w.s) p a (assignmentPat b) ∧ At w r t a z ∧
      Motion p a 3 ∧ p.index < a.index ∧ targetEnd w.s a.index ∧ insideText w b := by
  obtain ⟨ident,last⟩ := bindingWord (roleAt w _) test
  obtain ⟨u,run,ok⟩ := starRun (f := Parser.assignment_target_loop0) h
    (by intro v;rw [Parser.assignment_target_loop0])
  let n := starCount w.s p.index
  let c := shifted p n
  let first := w.s.word p.index
  let token := w.s.word c.index
  have ne : token.kind ≠ .EndOfFile := by change token.kind = .Identifier at ident;simp [ident]
  have next : At w r t (advancePoint w c) (take w c u) := ok.advance ne
  have move := (shiftMotion p n).trans (Motion.consume w c)
  let count := core.num.Usize.saturating_sub u.at v.at
  have value : count.val = n := by simp [count,sub_val,ok.clock,h.clock,shifted,n]
  obtain ⟨y,d,mark,cut,valid,moved,same⟩ :=
    assignmentMarker next (move.space room (by decide)) first token count
  rw [value] at mark cut
  have bounds := situated w c.index
  have charge := move.trans moved
  obtain ⟨e,x,put,get,after,more,eq⟩ :=
    valid.binding (charge.space room (by decide)) token.span bounds.1 bounds.2.1
  have paid := charge.trans more.motion
  obtain ⟨z,a,drop,consume,done,cost,endAt⟩ :=
    stripMarkers after (paid.space room (by decide)) token.span
  refine ⟨assignName first token n,z,a,?_,?_,done,paid.trans cost,?_,?_,bounds.1,bounds.2.1⟩
  · intro m
    simp only [take,first,token,c,n,count] at mark
    simp [oneTarget_eq,oneTarget,h.current,run,ok.toCursor.advance,mark,first,token,n,c,assignName,
      put,drop]
  · rw [assignment_parts]
    apply Read.seq (look _ _)
    apply Read.seq (readMarkers _ _ (isStar w.s))
    apply Read.seq (eat _ _)
    apply Read.seq cut
    apply Read.seq get
    exact consume.seq (.value _ _)
  · have := cost.progress
    rw [eq,same,consumedIndex ne] at this
    change p.index + n + 1 ≤ a.index at this
    omega
  rw [endAt,eq,same,consumedIndex ne]
  exact last

end

end RustM3.Driver
