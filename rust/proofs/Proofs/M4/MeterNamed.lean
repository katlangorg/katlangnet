import Proofs.M4.MeterHead
import Proofs.M4.MeterBeginOpen
import Proofs.M4.JournalNamed

/-! A named head advances over its visibility marker or the
declaration name. Errors before that advance preserve the tape. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations Journal

theorem named_progress {text scope pub close t} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : declarations.Parser.named p text scope pub close = .ok q) :
    clock p.input < clock q.input := by
  rw [declarations.Parser.named.eq_def] at step
  obtain ⟨m,visibility,step⟩ := returned step
  cases pub
  case true =>
    obtain ⟨⟨_,v⟩,take,visibility⟩ := returned visibility
    cases Result.ok_injective visibility
    apply (Meter.advance ok current live take).trans_le
    refine keep_run ?_ step
    repeat' first
      | apply Journal.output_marker | apply Journal.plan | apply Journal.expr
      | apply Journal.begin_head | parse_step
  cases Result.ok_injective visibility
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨r,bind,step⟩ := returned step
  have move : Tracked (stamp p.input) (stamp r) := Journal.binding _ _ _ _ bind
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨⟨_,_⟩,_,step⟩ := returned step
  obtain ⟨⟨_,_⟩,_,step⟩ := returned step
  obtain ⟨dup,_,step⟩ := returned step
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨r1,report,step⟩ := returned step
  have first : Tracked (stamp r) (stamp r1) := by
    cases dup
    · cases Result.ok_injective report;exact .refl _
    exact Journal.error _ _ _ _ report
  obtain ⟨inGroup,_,step⟩ := returned step
  obtain ⟨r2,issue,step⟩ := returned step
  have second : Tracked (stamp r1) (stamp r2) := by
    cases inGroup
    · cases Result.ok_injective issue;exact .refl _
    exact Journal.error _ _ _ _ issue
  obtain ⟨⟨_,r3⟩,take,step⟩ := returned step
  apply (past ok current live ((move.trans first).trans second) take).trans_le
  refine keep_run ?_ step
  repeat' first
    | apply Journal.output_marker | apply Journal.plan | apply Journal.expr
    | apply Journal.begin_head | parse_step

theorem Start.within {m : Parser} {t} (h : Start w p q)
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (prior : Flow p.tree p.stack m.tree m.stack 0)
    (track : Tracked (stamp p.input) (stamp m.input))
    (later : Tracked (stamp m.input) (stamp q.input))
    (strict : Journal.OnTape w (stamp m.input) →
      reader.Reader.current m.input = .ok t → t.kind ≠ .EndOfFile → clock m.input < clock q.input)
    (work : Flow m.tree m.stack q.tree q.stack i) (price : i ≤ 380) (empty : key x = [])
    (none : ¬Due p.input x) :
    Issued p x q := by
  have progress : clock p.input < clock q.input := by
    by_cases earlier : clock p.input < clock m.input
    · exact earlier.trans_le (monotone later)
    have eq := Nat.le_antisymm (Nat.le_of_not_gt earlier) (monotone track)
    exact (monotone track).trans_lt (strict (track.bound h.prior) (still track eq read) live)
  exact h.advanced progress empty none (prior.trans work) (by omega)

end RustM4.ParserRoom.Meter
