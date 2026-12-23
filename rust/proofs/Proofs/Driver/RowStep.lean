import Proofs.Driver.RowEnd

/-! A stray closer is owned and skipped only at file level. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {s : Source} {word : Word} {m : Parser} {zone : Zone} {items : Items}
  {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

theorem strayStep (h : Live w r p m)
    (room : Space w p) (space : xs.length < Usize.max) (items : Items)
    (stop : terminal (w.s.word p.index).kind = true)
    (file : stray zone (w.s.word p.index)) :
    let t := w.s.word p.index
    let a := said p (Grammar.report (.StrayCloser t.kind) t.span)
    let e := ownedBy w (advancePoint w a)
    ∃ z, Steps w.text m (rowAt zone items::xs) {m with input := z} (rowAt zone items::xs) ∧
      At w r m.tree e z ∧ Motion p e 1 ∧ positionOf p < positionOf e := by
  let t := w.s.word p.index
  let msg := Grammar.report (.StrayCloser t.kind) t.span
  let a := said p msg
  obtain ⟨_,issue,seen⟩ := h.issue room (.StrayCloser t.kind) t.span
  obtain ⟨skip,ok⟩ := seen.skip file.1
  have move := (Motion.report p msg).trans ((Motion.consume w a).trans (Motion.own w _))
  refine ⟨_,?_,ok,move,?_⟩
  · apply Steps.single h.live
    intro stack tail
    obtain ⟨s,get,ready⟩ := Machine.push tail (rowAt zone items) space
    have root : zone.place = .file := by
      have := file.2;cases code : zone.place <;> first | rfl | simp [code] at this
    have ne := file.1
    dsimp only [t] at issue skip
    simp only [rowAt,Zone.frame,Zone.kind,root] at get
    refine ⟨s,ready,?_⟩
    simp [dispatch,rowAt,Parser.parse_body,Parser.row,h.current,Layout.sameKind,ne,
      close_eq,stop,Zone.frame,Zone.kind,root,issue,skip,Parser.body,get]
    rfl
  change positionOf p < positionOf (ownedBy w (advancePoint w a))
  have gt := consumedIndex (p := a) (w := w) file.1
  change positionOf p < (advancePoint w a).index + mark p.used
  rw [gt];unfold positionOf a said;dsimp;omega

end

/-! A stray closer strictly advances the file and preserves all declarations. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {z : Reader}

variable {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

theorem strayRow (h : State w zone m items ids names)
    (live : Live w (zone.activeMask ids) p m)
    (fit : Allows w m p xs (unitsFor items+188))
    (stop : terminal (w.s.word p.index).kind = true)
    (file : stray zone (w.s.word p.index)) (lo : i ≤ positionOf p) (rec' : Rows w (i+1)) :
    Runs w m p (rowAt zone items::xs) (Grammar.scope w.s zone.place items) xs
      (ReturnedScope w zone m p items) := by
  let t := w.s.word p.index
  let first := said p (Grammar.report (.StrayCloser t.kind) t.span)
  let a := ownedBy w (advancePoint w first)
  obtain ⟨z,run,ok,move,gt⟩ := strayStep live (fit.space (by omega))
    (fit.slots (k := 1) (by omega)) items stop file
  have charged : Paid m p {m with input := z} a (unitsFor items) (unitsFor items) := by
    have d : bill m a ≤ bill m p+1 := move.bill m
    change positionOf p < positionOf a at gt
    change bill m a + _ ≤ _
    omega
  have done : RowDone w zone m p items {m with input := z} a items :=
    ⟨⟨ids,names,h.grow {(Base.refl m) with },live.reading ok move.holes move.assignments⟩,
      move.progress,move.filled,gt,move.opens,move.level,charged⟩
  apply Runs.earlier _ run
  unfold Grammar.scope
  apply follows (look _ _)
  rw [ite_eq_left stop]
  erw [ite_eq_left file]
  apply follows (error _ _ _ _)
  apply follows (discard w _)
  exact done.proceed lo fit rec'

end

/-! Composition of row parsing with the next scope action and its abort path. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {i : Nat}

variable {s : Source} {more : List Group} {word : Word} {m q : Parser} {zone : Zone}
  {items : Items} {xs ys : List Action}

variable {next : Items}

open Machine (Steps dispatch)

/-- A nonterminal row resumes its own scope or aborts the entire
parser. The continuation records whether an open has already appeared. -/
inductive Did (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (xs : List Action) (act : Judgement Items) : Prop where
  | done {q : Parser} {a : Point} {next : Items} : Steps w.text m (rowAt zone items::xs) q (rowAt zone next::xs) →
    Read w act p a next → RowDone w zone m p items q a next → Did w zone m p items xs act
  | halt {q : Parser} {a : Point} {ys : List Action} {r : Mask} : Steps w.text m (rowAt zone items::xs) q ys → Quit w act p a →
    Halt w r q.tree a q.input → q.numbers = w.initial.numbers → Did w zone m p items xs act

theorem Did.continueRow (h : Did w zone m p items xs (scopeItem w.s zone.place items))
    (rec' : Rows w (i+1)) (lo : i ≤ positionOf p)
    (fit : Allows w m p xs (unitsFor items+188))
    (more : terminal (w.s.word p.index).kind ≠ true) :
    Runs w m p (rowAt zone items::xs) (Grammar.scope w.s zone.place items) xs
      (ReturnedScope w zone m p items) := by
  unfold Grammar.scope
  apply follows (look _ _)
  rw [ite_eq_right more]
  cases h with
  | done step proof after => exact (follows proof (after.proceed lo fit rec')).earlier step
  | halt step quit dead nums => exact .halt step quit.seq dead nums

def NonterminalRows (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m p items xs⦄, i ≤ positionOf p → OnRow w zone m p items →
    Allows w m p xs (unitsFor items+188) →
    terminal (w.s.word p.index).kind ≠ true →
    Did w zone m p items xs (scopeItem w.s zone.place items)

theorem rowsRule (next : Rows w (i+1)) (more : NonterminalRows w i) : Rows w i := by
  intro zone m p items xs lo ready fit
  by_cases stop : terminal (w.s.word p.index).kind = true
  · obtain ⟨_,_,state,live⟩ := ready
    by_cases root : stray zone (w.s.word p.index)
    · exact strayRow state live fit stop root lo next
    exact endRow state live fit stop root
  exact (more lo ready fit stop).continueRow next lo fit stop

end

end RustM3.Driver
