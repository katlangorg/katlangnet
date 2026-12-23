import Proofs.Driver.AssignmentEnd

/-! Separate target scanning from the scheduled right-hand side. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {more : List Group} {b : Syntax.Arm} {m : Parser} {zone : Zone}
  {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {frame : Action}

variable {id loc : source.Span} {rows : raw.Bundle}

variable {k : raw.Patterns} {d : Point}

def assignedFrame (scope : ScopeState) (k : raw.Patterns) (begins : Bool) (errors : Usize)
    (fill : Option source.Offset) (v : Reader) (rows : raw.Bundle) : Assignment :=
  ⟨scope,k,rows,begins,errors,fill,v.recovered_literals⟩

def warnAssignment (place : Grammar.Place) (t : raw.Tree) (k : raw.Patterns) (v : Reader) :
    Result Reader := do
  if inParens place then
    let span ← Tree.target_span t k
    Reader.error v .DeclarationInGroup span
  else .ok v

def readAssignment (w : SourceFile) (zone : Zone) (items : Items) (m : Parser) : Result Parser := do
  let begins ← atBreak m.input
  let errors ← Reader.recovery_errors m.input
  let (k,t) ← raw.Tree.parameters m.tree
  let (v,u,nums,d,stack,result) ← scanTarget w {m with tree := t} k
  let next ← warnAssignment zone.place u k v
  let z ← Reader.expect next .Equals
  beginRows (fun id => .Assignment
    (assignedFrame (zone.frame items) k begins errors m.input.fill z id))
    ⟨z,u,nums,d,stack,result⟩

set_option maxHeartbeats 1300000 in
theorem readAssignmentEq (w : SourceFile) (zone : Zone) (items : Items) (m : Parser) :
    Parser.assignment m w.text (zone.frame items) = readAssignment w zone items m := by
  simp only [Parser.assignment,readAssignment,atBreak,scanTarget,explicitBind,Aeneas.Std.bind_assoc]
  cases h : zone.place <;>
    simp [Zone.frame,Zone.kind,h,warnAssignment,inParens,beginRows,assignedFrame,
      Aeneas.Std.bind_assoc] <;> rfl

theorem assignmentPlace (place : Grammar.Place)
    (live : Live w r p m) (room : Space w p 2)
    (get : Tree.target_span m.tree k = .ok loc) :
    ∃ z, ∃ a : Point × Point, (do
      let x ← warnAssignment place m.tree k m.input
      Reader.expect x .Equals) = .ok z ∧
      Read w (maybeIssue (inParens place) .DeclarationInGroup loc (by trivial)) p a.fst () ∧
      Read w (Grammar.expect w.s .Equals) a.fst a.snd () ∧
      Live w r a.snd {m with input := z} ∧ Motion p a.snd 2 := by
  obtain ⟨v,a,run,note,after,cost,_⟩ :=
    live.toAt.whenTrue ((Motion.stay _).space room (by decide)) (inParens place) .DeclarationInGroup loc
  obtain ⟨z,b,step,proof,ok,more,_⟩ := after.expect (cost.space room (by decide)) .Equals (by decide)
  have both := cost.trans more.motion
  refine ⟨z,⟨a,b⟩,?_,note,proof,live.reading ok both.holes both.assignments,both⟩
  cases h : inParens place <;> simp [h] at run <;> simp [warnAssignment,h,get,run,step]

end

/-! Dispatch the row with its original diagnostics and recovery counters. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {ids : List raw.Group} {b : Syntax.Arm} {m q : Parser} {zone : Zone}
  {items : Items} {xs : List Action}

variable {next : Items}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {id : source.Span}

variable {bs : List raw.Binding} {k : raw.Patterns}

def assignmentJob (zone : Zone) (items : Items) (k : raw.Patterns) (begins : Bool)
    (errors : Usize) (fill : Option source.Offset) (v : Reader) :=
  fun id => BodyStep.Assignment (assignedFrame (zone.frame items) k begins errors fill v id)

theorem assignmentLaunch {errors : Usize} {begins : Bool}
    (call : Leading w start frame xs zone m items
      (fun q => Parser.assignment q w.text (zone.frame items)))
    (room : m.tree.patterns.val.length < Usize.max)
    (det : atBreak m.input = .ok begins)
    (err : Reader.recovery_errors m.input = .ok errors)
    (scan : ∀ stack, scanTarget w {(longer m room) with stack := stack} k =
      targetResult {(longer m room) with stack := stack} v t)
    (eq : k = Arena.fresh m.tree.patterns)
    (step : (do
      let x ← warnAssignment zone.place t k v
      Reader.expect x .Equals) = .ok z) :
    Leading w start frame xs zone (assignmentMemory m z t) items
      (beginRows (assignmentJob zone items k begins errors m.input.fill z)) := by
  subst k
  apply Invokes.change call
  intro stack
  rw [readAssignmentEq,readAssignment,det,err,Arena.parameters m.tree room]
  have next := scan stack
  simp only [longer] at next
  simp [next,assignmentMemory,targetResult]
  simp only [explicitBind] at step
  rw [←Aeneas.Std.bind_assoc,step,bind_ok]
  rfl

structure Began (w : SourceFile) (zone : Zone) (ids : List raw.Group)
    (m : Parser) (p : Point) (k : raw.Patterns) (bs : List raw.Binding)
    (q : Parser) (a : Point) : Prop
    extends Live w (protect (zone.activeMask ids) (.patterns k)) a q where
  stored : NamesAt q.tree k bs
  free : ¬zone.activeMask ids (.patterns k)
  fresh : ¬existsAt m.tree (.patterns k)
  toBase : Base m q
  valid : ∀ b ∈ bs, insideText w b
  moved : Motion p a (3*bs.length+2)
  advance : positionOf p < positionOf a
  paid : Paid m p q a 0 (500+5*bs.length)

theorem budgetAssignment
    (fit : budgetRow w m p xs items) :
    m.tree.patterns.val.length < Usize.max ∧
      Space w p (3*(w.s.page.words.length-p.index)+2) := by
  have := mark_bound p
  unfold budgetRow Allows positionOf bill at fit
  unfold Space;omega

end

/-! Scan an entire deconstruction head and account for each binding. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {s : Source} {more : List Group} {ids : List raw.Group} {b : Syntax.Arm} {m q : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {id loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns} {c : Point}

variable {n : Usize}

set_option maxHeartbeats 1300000 in
theorem beginAssignment (h : Live w (zone.activeMask ids) p m)
    (fit : budgetRow w m p xs items) (label : w.s.label p.index = .Binding)
    (call : Leading w start frame xs zone m items
      (fun q => Parser.assignment q w.text (zone.frame items))) :
    ∃ k bs loc a b c q, ∃ job : raw.Bundle → Assignment,
      Began w zone ids m p k bs q c ∧
      Read w (part .targets) p a (bs.map assignmentPat) ∧
      targetCover (bs.map assignmentPat) = some loc ∧
      Read w (maybeIssue (inParens zone.place) .DeclarationInGroup loc (by trivial)) a b () ∧
      Read w (Grammar.expect w.s .Equals) b c () ∧
      Leading w start frame xs zone q items (beginRows (fun id => .Assignment (job id))) ∧
      ∀ id, OnAssignment w (job id) p c.literals ∧ (job id).targets = k ∧ (job id).rows = id ∧
        (job id).scope = zone.frame items := by
  obtain ⟨space,room⟩ := budgetAssignment fit
  obtain ⟨n,errors,equal⟩ := h.recovery
  let k := Arena.fresh m.tree.patterns
  obtain ⟨active,base,fresh,get,charge⟩ := startLevel h space
  obtain ⟨bs,a,v,t,scanned⟩ :=
    scanBindings _ _ [] active ((Motion.stay _).space room (by omega))
      (by rw [label];rfl) (k := k) (.inr rfl) ⟨_,get,rfl⟩ (Nat.zero_le _)
  have stored : NamesAt t k bs := scanned.stored
  obtain ⟨loc,where',span⟩ := stored.span scanned.existsName
  have tokens := scanned.tokens
  have limit := scanned.limit
  obtain ⟨z,⟨b,c⟩,step,noted,expect,ready,more⟩ :=
    assignmentPlace zone.place scanned.toLive (scanned.moved.space room (by omega)) where'
  have invoke := assignmentLaunch call space h.toCursor.atBreak errors scanned.run rfl step
  let job := assignedFrame (zone.frame items) k (startOfLine w.s p) n m.input.fill z
  have cost : Motion p c (3*bs.length+2) := scanned.moved.trans more
  refine ⟨k,bs,loc,a,b,c,assignmentMemory m z t,job,⟨ready,stored,freshOutside h fresh,fresh,
    {scanned.toApart.restore base fresh with },scanned.input,cost,?_,?_⟩,scanned.derivation,
    span,noted,expect,invoke,fun id => ⟨⟨rfl,equal,h.standIn,ready.literal⟩,rfl,rfl,rfl⟩⟩
  · have := List.length_pos_iff.mpr scanned.existsName
    have := cost.filled
    have progress : a.index ≤ c.index := more.progress
    unfold positionOf;omega
  have := List.length_pos_iff.mpr scanned.existsName
  have := cost.filled
  have progress : a.index ≤ c.index := more.progress
  have price := scanned.paid
  have diff : bill (assignmentMemory m z t) c ≤
      bill (assignmentMemory (longer m space) v t) a+2 := more.bill _
  unfold Paid positionOf
  omega

end

/-! Compose target parsing, the ordinary slot parser and declaration publication. -/

section

variable {w : SourceFile} {p a : Point}

variable {i : Nat}

variable {s : Source} {more : List Group} {idx : Usize} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm} {m q y : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {b' : Point} {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {es : List Term} {start : Parser}

variable {loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns} {c d : Point} {op : Assignment}

variable {seen : Bool}

theorem completeAssignment (state : State w zone m items ids names)
    (fit : budgetRow w m p xs items)
    (start' : Began w zone ids m p k bs y a)
    (span : targetCover (bs.map assignmentPat) = some loc)
    (right : RightHand w (protect (zone.activeMask ids) (.patterns k)) y a rows q c es)
    (origin : OnAssignment w op p a.literals) (key : op.targets = k) (out : op.rows = rows)
    (body : op.scope = zone.frame items) :
    Runs w q c (.Body (.Assignment op)::rowAt zone items::xs)
      (assignmentTail w.s items (bs.map assignmentPat) loc p a.literals es)
      (rowAt zone items::xs) (Resumed w zone m p items items) := by
  subst k rows
  have move := start'.moved.forward
  have progress := move.trans right.forward
  have paid : Paid m p q c 0 (amounts es+2*bs.length+11) :=
    start'.paid.trans right.paid move right.forward (by omega)
  have space : Slack w q c (unitsFor items+amounts es+bs.length+10) := by
    have budget : Allows w q c xs (unitsFor items+amounts es+bs.length+10) :=
      Allows.after fit paid progress right.limit (by omega)
    unfold Allows at budget;unfold Slack;omega
  obtain ⟨after,e',next,step,proof,done⟩ :=
    finishAssignment right.toLive state start'.fresh (start'.toBase.trans right.toBase)
      (by rw [body];rfl) (by rw [body];rfl) start'.free origin start'.valid
      (start'.stored.more right.toBase.toExtends) span right.rows space (rowAt zone items::xs)
  have back := Nat.add_le_add done.progress done.filled
  have trace : positionOf c ≤ positionOf e' := back
  refine .done step proof ⟨done.ready,done.same,(start'.moved.progress.trans right.progress).trans done.progress,
    (start'.moved.filled.trans right.filled).trans done.filled,
    (start'.advance.trans_le right.forward).trans_le trace,
    done.opens.trans (right.opensBack.trans start'.moved.opens),
    done.level.trans (right.depthBack.trans start'.moved.level),?_⟩
  have := done.cost
  have := done.size
  unfold Paid at paid ⊢
  omega

theorem afterOptional (b : Bool) (loc : source.Span) (rest : Judgement Items) :
    (do maybeIssue b .DeclarationInGroup loc (by trivial); rest) =
    (if b then (do issue .DeclarationInGroup loc; rest) else rest) := by
  cases b <;> rfl

theorem assignmentLines (slots : SlotLists w i) : AssignmentLines w i := by
  intro zone m items ids names p xs start frame lo state h fit label live call
  obtain ⟨k,bs,loc,a,b',c,y,job,active,scan,span,noted,expect,invoke,info⟩ :=
    beginAssignment h fit label call
  have fit' : Allows w y c (rowAt zone items::xs) 99 :=
    Allows.after fit active.paid active.moved.forward active.limit (by simp;omega)
  have run := oneRow slots (lo.trans active.moved.forward) active.toLive fit' live invoke
  unfold Doing
  rw [assignmentRuleTail]
  apply follows (seen w p)
  apply follows scan
  simp only [span]
  rw [← afterOptional]
  apply follows noted
  apply follows expect
  apply follows (seen w c)
  apply run.seq
  intro q d es right
  obtain ⟨origin,idx,out,scope⟩ := info (Arena.fresh y.tree.bundles)
  exact completeAssignment state fit active span right origin idx out scope

end

end RustM3.Driver
