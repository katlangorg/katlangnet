import Proofs.Driver.ErrorPrefix
import Proofs.Driver.ClauseRows
import Proofs.Driver.PatternSequence
import Proofs.Driver.ReplacePatterns
import Proofs.Driver.SignatureFacts

/-! Local preservation for each pattern rule under any recursive calls. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {t : raw.Tree}

variable {n : Nat} {s : Source}

theorem stableHole (n : Nat) : Maintained n holePattern :=
  .view fun _ h => .pass h (.value _)
theorem stableMarkers (s : Source) (n : Nat) (test : Nat → Bool) : Maintained n (markers s test) :=
  .view fun _ h => .pass h (.value _)
theorem stableNumeric (n : Nat) (t : Token) (sign : Option source.Span) : Maintained n (numeric t sign) := by
  unfold numeric
  split <;> first | exact .no | exact .value _
theorem stableBindPat (s : Source) (n : Nat) (id : source.Span) (b : Syntax.NameKind) :
    Maintained n (bindPattern s id b) := by
  unfold bindPattern
  apply Maintained.seq (stableBinding _ _ _)
  exact fun _ => .value _

theorem stableSkip (s : Source) (n : Nat) : Maintained n (skip s) := by
  unfold skip
  apply Maintained.seq (stableConsume _ _)
  exact fun _ => .view fun _ h => .pass h (.value _)

local macro "maintain" : tactic => `(tactic|
  repeat' first
    | exact Maintained.value _
    | exact Maintained.no
    | exact Maintained.use .one (fun _ => .value _)
    | exact Maintained.use .many (fun _ => .value _)
    | exact stableIssue _ _ _ _
    | exact stableConsume _ _
    | exact stableBindPat _ _ _ _
    | exact stableNumeric _ _ _
    | exact stableHole _
    | exact stableTake _ _ _
    | exact stableMarkers _ _ _
    | exact stableSubstitute _ _ _
    | exact stableSeparate _ _ _ _ _
    | exact stableExpect _ _ _
    | exact stableSkip _ _
    | exact Maintained.view fun _ _ => .value _
    | exact Maintained.view fun _ h => .pass h (.value _)
    | apply Maintained.seq
    | (intro)
    | dsimp only
    | split)

theorem maintainStructure (s : Source) (n : Nat) (t : Token) :
    Maintained n (structuralPattern s t) := by
  unfold structuralPattern
  maintain

theorem maintainInvalid (s : Source) (n : Nat) (t : Token) :
    Maintained n (invalidPattern s t) := by
  unfold invalidPattern
  maintain

theorem maintainCollect (s : Source) (n : Nat) : Maintained n (collectPattern s) := by
  unfold collectPattern
  maintain

theorem maintainGrace (s : Source) (n : Nat) : Maintained n (misplacedGrace s) := by
  unfold misplacedGrace
  maintain

theorem maintainIdentifier (s : Source) (n : Nat) : Maintained n (identifierPattern s) := by
  unfold identifierPattern
  maintain

theorem maintainSign (s : Source) (n : Nat) : Maintained n (minusPattern s) := by
  unfold minusPattern
  maintain

theorem maintainPatterns (s : Source) (n : Nat) : Maintained n (Grammar.patterns s) := by
  unfold Grammar.patterns
  maintain

end

/-! A real head derivation never removes earlier diagnostics. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {t : raw.Tree} {p a : Point}

variable {ps : List Pat} {x : Pat}

theorem maintainBody (s : Source) (n : Nat) (t : Token) :
    Maintained n (bodyPat s t) := by
  unfold bodyPat
  cases t.kind <;> first
    | exact maintainCollect _ _
    | exact maintainGrace _ _
    | exact maintainSign _ _
    | exact maintainStructure _ _ _
    | exact maintainIdentifier _ _
    | exact maintainInvalid _ _ _
    | apply Maintained.seq (stableConsume _ _)
      intro a
      first
        | exact .value _
        | exact stableNumeric _ _ _
        | split <;> first | exact .no | exact .value _

theorem maintainTerm (s : Source) (n : Nat) :
    Maintained n (patternTerm s) := by
  unfold patternTerm weighted
  apply Maintained.view
  intro p h
  dsimp only [join]
  split
  · unfold Grammar.stop
    apply Maintained.seq (stableIssue _ _ _ _)
    exact fun _ => .stop
  refine .pass h ?_
  dsimp only [join]
  have sub : Maintained n (do bodyPat s (← peek s)) :=
    .view fun q _ => maintainBody _ _ (s.word q.index)
  apply Maintained.seq sub
  intro x
  exact .view fun _ ok => .pass ok (.value _)

theorem errorsInHead (d : Read w (part Category.patterns) p a ps) : p.errors ≤ a.errors := by
  refine inherited (out := .endOf a ps) ?_ d le_rfl (.use .many (fun _ => .value _))
  intro α c symbol
  cases symbol with
  | one => exact maintainTerm _ _
  | many => exact maintainPatterns _ _

end

/-! The entry schedules a level of patterns only for a nonempty parameter list. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {ps : List Pat}

variable {s : Source} {word : Word} {m y : Parser} {zone : Zone} {xs ys : List Action}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

variable {pub : Bool}

variable {slot first : Usize}
variable {st : HeadStart} {stop errors : Usize} {k : catalog.Key}

theorem expectErrors {k : Kind} (read : Read w (expect w.s k) p a ()) :
    p.errors ≤ a.errors := by
  refine inherited (out := .endOf a ()) ?_ read le_rfl (stableExpect _ _ _)
  intro α c symbol
  cases symbol with
  | one => exact maintainTerm _ _
  | many => exact maintainPatterns _ _

theorem insideErrors (read : Read w (patternInside w.s p .RParen) p a ps) :
    p.errors ≤ a.errors := by
  unfold patternInside at read
  split at read
  · cases read; exact le_rfl
  exact errorsInHead read

def openingHead (zone : Zone) (m : Parser) (slot first stop : Usize)
    (pub : Bool) (errors : Usize) : HeadStart :=
  ⟨zone.table,slot,first,stop,pub,errors,Arena.fresh m.tree.patterns⟩

theorem scheduleHead
    (live : start.input.stopped = false)
    (run : Invokes w start frame xs m ys
      (fun z => Parser.begin_head z zone.table slot first stop pub))
    (size : ys.length + 3 ≤ Usize.max) (room : m.tree.patterns.val.length < Usize.max)
    (errorsAt : Reader.recovery_errors m.input = .ok errors)
    (step : Reader.expect m.input .LParen = .ok v)
    (next : Cursor w p v) :
    let tail := Action.Body (.Head (openingHead zone m slot first stop pub errors))::ys
    Steps w.text start (frame::xs) (longer {m with input := v} room)
      (if (w.s.word p.index).kind = .RParen then tail
        else Fragment.tasks (Arena.fresh m.tree.patterns) tail) := by
  let st := openingHead zone m slot first stop pub errors
  let top := Action.Body (.Head st)
  apply run.step live
  intro stack pending
  obtain ⟨u,put,under⟩ := Machine.push pending top (by omega)
  let y := {longer {m with input := v} room with stack := u}
  have eq : Parser.begin_head {m with stack := stack} zone.table slot first stop pub = (do
      if (w.s.word p.index).kind = .RParen then Result.ok y
      else patterns.Parser.pattern_item y (Arena.fresh m.tree.patterns)) := by
    unfold top st openingHead at put
    simp [Parser.begin_head,Arena.parameters m.tree room,errorsAt,step,Parser.body,put,
      next.check,y,longer]
  rw [eq]
  by_cases nil : (w.s.word p.index).kind = .RParen
  · rw [ite_eq_left nil,ite_eq_left nil]
    exact ⟨u,under,rfl⟩
  rw [ite_eq_right nil,ite_eq_right nil]
  obtain ⟨s,get,ready⟩ := Fragment.schedule (m := y) under (Arena.fresh m.tree.patterns) (by simp;omega)
  exact ⟨s,ready,get⟩

end

/-! The complete parameter table fits and its initial signature scan returns normally. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {ps : List Pat} {x : Pat}

variable {id : Usize}

theorem readHead (lists : Levels t id.val (levelsOf ps))
    (endLevel : t.patterns.val.length = id.val + (levelsOf ps).length)
    (ordered : InOrder w p a ps) (room : pieces ps + 1 ≤ Usize.max) :
    ∃ n h u, raw.Tree.arity t id = .ok n ∧
      Parser.signature_loop0 t w.initial.numbers w.text (Fragment.stampHead id n) id =
        .ok (u.nodes,u.bundles,u.links,u.bodies,u.patterns,u.groups,h) ∧
      Swept t id.val u ∧ Levels u id.val (levelsOf (interim ps)) ∧ MeasuredHead w.s ps h := by
  obtain ⟨v,get,read,_⟩ := lists.split
  let n := Arena.fresh v
  have count : n.val = ps.length := (Arena.index v).trans read.length
  have trail : InOrder w p a (interim ps) := Trail.repair ordered (repairPlace false false ps)
  have size : pieces (interim ps) + 1 ≤ Usize.max := by
    simpa only [pieces,interim,repairFlatLength] using room
  have budget := levelBudget trail size
  have space : FitsHead (Fragment.stampHead id n) [] (levelsCost (collectorsFixed (levelsOf ps))) := by
    rw [collected]
    constructor <;> simpa [Fragment.stampHead,levelsCost,levelsOf] using budget
  have usable : ∀ x ∈ (collectorsFixed (levelsOf ps)).flatten,
      guardAt w 0 w.text.val.length x := by
    rw [collected]
    exact fun x hx => Trail.valid trail (offset_end w a.index) x ((orderVisit _).mem_iff.mp hx)
  obtain ⟨h,u,run,changes,levels,examined,bad⟩ :=
    checkLevels (w := w) lists endLevel (le_refl id.val) (outer := true) (by simp [Fragment.stampHead])
      (Examined.empty w.s id n).2 usable rfl space
  rw [collected] at levels
  simp only [collected,List.nil_append,show (Fragment.stampHead id n).root = id by rfl,Nat.sub_self] at examined
  refine ⟨n,h,u,patternSize get,run,changes,levels,measuredHead ordered count examined ?_⟩
  simpa [Fragment.stampHead,excessive,levelsOf] using bad

end

end RustM3.Driver
