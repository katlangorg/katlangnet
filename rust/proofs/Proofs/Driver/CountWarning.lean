import Proofs.Driver.AssignmentBody

/-! An arity warning refers to the repaired bindings and the written span. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point} {z : Reader}

variable {ps : List Pat}

variable {m : Parser}

open Machine (Steps dispatch)

variable {act : Judgement Items}

variable {loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns}

variable {n count : Usize}

def warningFor (ps : List Pat) (span : source.Span) (actual : Nat) : Judgement Unit := do
  let collects := ps.any matchesCollect
  let n := ps.length - collects.toNat
  if actual < n ∨ (collects = false ∧ n < actual) then
    tell (.count ps n collects actual) span .Warning

def checkCount (ps : List Pat) (span : source.Span) (rows : List Term)
    (written : Bool) : Judgement Unit := do
  if written then
    if let some actual := predictedCount rows then warningFor ps span actual

def countError (m : Parser) (k : raw.Patterns) (fixed : Usize) (collects : Bool)
    (actual : Usize) : Result Parser := do
  let span ← Tree.target_span m.tree k
  let r ← Reader.warn m.input (.AssignmentCount k fixed collects actual) span
  Result.ok {m with input := r}

def reportCount (m : Parser) (k : raw.Patterns) (collects : Bool) (actual : Usize) :
    Result Parser := do
  let n ← raw.Tree.arity m.tree k
  let fixed ← (if collects then Result.ok (core.num.Usize.saturating_sub n 1#usize) else .ok n)
  if actual < fixed then countError m k fixed collects actual
  else if collects then .ok m
  else if actual > fixed then countError m k fixed collects actual
  else .ok m

def predictedWarning (m : Parser) (k : raw.Patterns) (rows : raw.Bundle)
    (collects written : Bool) : Result Parser := do
  if written then
    let o ← counts.Tree.captured_count m.tree rows
    match o with
    | none => .ok m
    | some actual => reportCount m k collects actual
  else .ok m

def warned (act : Parser → Result Parser) (m : Parser) (z : Reader) :=
  ∀ stack, act {m with stack := stack} = .ok {m with stack := stack,input := z}

theorem countNotice (h : Live w r p m)
    (stored : NamesAt m.tree k bs) (free : ¬r (.patterns k)) (room : Space w p)
    (span : targetCover (bs.map assignmentPat) = some loc)
    (fixed actual : Usize) (collects : Bool) :
    ∃ z, warned (fun u => countError u k fixed collects actual) m z ∧
      At w r m.tree (said p ⟨.count (bs.map assignmentPat) fixed.val collects actual.val,
        some loc,.Warning⟩) z := by
  obtain ⟨span',run,where'⟩ := stored.span (by intro eq;subst bs;contradiction)
  rw [span] at where'
  have same := Option.some.inj where'
  subst span'
  have note : Stable r m.tree (fun u => Refers u (.AssignmentCount k fixed collects actual)
      (.count (bs.map assignmentPat) fixed.val collects actual.val)) :=
    fun _ hold => .count (stored.sealed free hold)
  obtain ⟨_,send,ok⟩ := h.warning room loc note rfl
  exact ⟨_,by intro stack;simp [countError,run,send],ok⟩

end

/-! A warning uses exact counts for fixed targets and a lower bound with a collecting target. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {ps : List Pat}

variable {m : Parser}

open Machine (Steps dispatch)

variable {loc : source.Span}

variable {bs : List raw.Binding} {k : raw.Patterns} {op : Assignment}

variable {n count : Usize}

def CountAdvice (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (op : Parser → Result Parser) (test : Judgement Unit) :=
  ∃ z a, warned op m z ∧ Read w test p a () ∧ At w r m.tree a z ∧ Motion p a 1

theorem CountAdvice.skip {op : Parser → Result Parser} {test : Judgement Unit}
    (h : Live w r p m)
    (step : ∀ stack, op {m with stack := stack} = .ok {m with stack := stack})
    (read : test = pure ()) : CountAdvice w r m p op test := by
  subst test
  exact ⟨m.input,p,step,.value _ _,h.toAt,(Motion.stay _).weaken (by decide)⟩

theorem CountAdvice.change {op first : Parser → Result Parser} {test rule : Judgement Unit}
    (h : CountAdvice w r m p op test)
    (step : ∀ stack, first {m with stack := stack} = op {m with stack := stack})
    (same : rule = test) : CountAdvice w r m p first rule := by
  obtain ⟨z,a,run,read,ok,cost⟩ := h
  subst rule
  exact ⟨z,a,fun t => (step t).trans (run t),read,ok,cost⟩

def fixedWidth (n : Usize) (collects : Bool) :=
  if collects then core.num.Usize.saturating_sub n 1#usize else n

theorem emitCount (h : Live w r p m)
    (stored : NamesAt m.tree k bs) (free : ¬r (.patterns k)) (room : Space w p)
    (span : targetCover (bs.map assignmentPat) = some loc) (actual : Usize) :
    let ps := bs.map assignmentPat
    CountAdvice w r m p (fun u => reportCount u k (ps.any matchesCollect) actual)
      (warningFor ps loc actual.val) := by
  let ps := bs.map assignmentPat
  let collects := ps.any matchesCollect
  obtain ⟨n,get,len⟩ := stored.arity
  let fixed := fixedWidth n collects
  have eq : fixed.val = ps.length - collects.toNat := by
    cases has : collects <;> simp [fixed,fixedWidth,has,ps,len,sub_val]
  let showIt : Prop := actual.val < fixed.val ∨ (collects = false ∧ fixed.val < actual.val)
  let : Decidable showIt := by unfold showIt;infer_instance
  have run (stack : Stack) :
      reportCount {m with stack := stack} k collects actual =
        (if showIt then countError {m with stack := stack} k fixed collects actual
          else .ok {m with stack := stack}) := by
    rcases Bool.eq_false_or_eq_true collects with has|has <;>
      simp [showIt,reportCount,get,fixed,fixedWidth,has,UScalar.lt_equiv];split_ifs <;> first | rfl | omega
  change CountAdvice w r m p (fun u => reportCount u k collects actual) (warningFor ps loc actual.val)
  have rule : warningFor ps loc actual.val =
      (if showIt then tell (.count ps fixed.val collects actual.val) loc .Warning else pure ()) := by
    rw [warningFor]
    simp only [showIt,eq,collects]
  by_cases test : showIt
  · obtain ⟨z,put,ok⟩ := countNotice h stored free room span fixed actual collects
    rw [rule,ite_eq_left test]
    exact ⟨z,_,fun stack => (run stack).trans ((ite_eq_left test).trans (put stack)),
      emit _ _ _ _ _,ok,Motion.report _ _⟩
  apply CountAdvice.skip h
  · intro stack;rw [run,ite_eq_right test]
  rw [rule,ite_eq_right test]

end

/-! Conditional count warnings on the stored right-hand side. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {ps : List Pat} {x : Pat}

variable {idx : Usize} {b : Syntax.Arm} {m q y : Parser} {zone : Zone}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns} {c : Point} {op : Assignment}

theorem adviseAssignment (h : Live w r p m)
    (stored : NamesAt m.tree k bs) (free : ¬r (.patterns k)) (room : Space w p)
    (span : targetCover (bs.map assignmentPat) = some loc) (written : Bool)
    (content : Saved r m.tree (.bundle rows) (.rows es))
    (small : amounts es < Usize.max) :
    let ps := bs.map assignmentPat
    CountAdvice w r m p (fun u => predictedWarning u k rows (ps.any matchesCollect) written)
      (checkCount ps loc es written) := by
  dsimp only
  cases written with
  | false => exact CountAdvice.skip h (fun _ => rfl) rfl
  | true =>
    obtain ⟨answers,pred,eq⟩ := capturedCount content.read small
    cases answers with
    | none =>
      refine CountAdvice.skip h ?_ ?_
      · intro t;simp [predictedWarning,pred]
      simp [checkCount,←eq]
    | some actual =>
      apply (emitCount h stored free room span actual).change
      · intro t;simp [predictedWarning,pred]
      simp [checkCount,←eq]

def afterTargets (zone : Zone) (op : Assignment) (collects written : Bool)
    (m : Parser) : Result Parser := do
  let q ← writeAssignment zone op.targets op.rows m
  predictedWarning q op.targets op.rows collects written

def postAssignment (w : SourceFile) (zone : Zone) (op : Assignment)
    (m : Parser) : Result Parser := do
  let (collects,next) ← Parser.recover_targets m op.targets
  let written ← Parser.as_written next op
  let (distinct,after) ← Parser.add_targets next w.text zone.table op.targets
  afterTargets zone op collects (written && distinct) after

private theorem bothFlags {α : Type} (b c : Bool) (x y : α) :
    (if b && c then x else y) = (if b then if c then x else y else y) := by
  cases b <;> cases c <;> rfl

set_option maxHeartbeats 1400000 in
theorem assignmentAction (w : SourceFile) (zone : Zone) (op : Assignment) (m : Parser)
    (key : op.scope.table = zone.table) (idx : op.scope.body = zone.body) :
    dispatch w.text m (.Body (.Assignment op)) = postAssignment w zone op m := by
  change Parser.finish_assignment m w.text op = _
  simp only [Parser.finish_assignment,key,idx,postAssignment,afterTargets,writeAssignment,
    predictedWarning,numbered,Layout.inc,lift,Aeneas.Std.bind_assoc,bind_ok]
  simp only [reportCount,countError,bothFlags]
  repeat' first | apply congrArg | funext v
  rcases v with ⟨body,tree⟩
  simp [Aeneas.Std.bind_assoc]
  rfl

end

end RustM3.Driver
