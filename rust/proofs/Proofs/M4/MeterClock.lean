import Proofs.M4.JournalReader

/-! Charge an action to significant tokens or to recovery sites.
Only genuine movement earns credit. Both coordinates are bounded
on the original tape, including after a terminal stop. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

def clock (r : reader.Reader) := r.at.val + Driver.mark r.fill

theorem limit (ok : Journal.OnTape w (stamp r)) : clock r ≤ 4194305 := by
  have high : r.at.val ≤ 2097152 := ok.2.trans (w.start.short.trans w.start.bound)
  unfold clock
  cases r.fill <;> simp only [Driver.mark] <;> omega

theorem monotone (h : Tracked (stamp r) (stamp v)) : clock r ≤ clock v :=
  Nat.add_le_add h.index h.used

theorem same_index (h : Tracked (stamp r) (stamp v)) (equal : clock v = clock r) :
    v.at = r.at := by
  have le : r.at.val ≤ v.at.val := h.index
  have used : Driver.mark r.fill ≤ Driver.mark v.fill := h.used
  unfold clock at equal
  apply UScalar.eq_of_val_eq
  omega

theorem aligned (ok : Journal.OnTape w (stamp r)) : Grammar.Realizes w.s r.tape := by
  rw [show r.tape = w.initial.input.tape from ok.1]
  exact w.start.syntaxPage

theorem advance {token t} (ok : Journal.OnTape w (stamp r)) (read : reader.Reader.current r = .ok token)
    (live : token.kind ≠ .EndOfFile) (step : reader.Reader.advance r = .ok (t,v)) :
    clock r < clock v := by
  have real := aligned ok
  have le : r.at.val ≤ r.tape.end.val := by rw [real.last];exact ok.2
  obtain ⟨eq,next⟩ := Recovery.movement (r := r) real.toAligned le
  have atWord := Recovery.current (r := r) real.toAligned
  cases Result.ok_injective (atWord.symm.trans read)
  have short := Nat.lt_of_not_ge (mt (w.s.page.final _).mpr live)
  cases Result.ok_injective (eq.symm.trans step)
  apply Nat.add_lt_add_of_lt_of_le _ (Nat.le_refl (Driver.mark r.fill))
  rw [next]
  omega

theorem filled {token l} (ok : Journal.OnTape w (stamp r))
    (step : reader.Reader.stand_in r l = .ok (some token,v)) :
    clock r < clock v := by
  have real := aligned ok
  have le : r.at.val ≤ r.tape.end.val := by rw [real.last];exact ok.2
  have eq := Recovery.recovered (r := r) real.toAligned l
  rw [←real.missed le] at eq
  have same := Result.ok_injective (eq.symm.trans step)
  have pick : Recovery.substitute (w.s.missed r.at.val) r.fill l = some token :=
    congrArg Prod.fst same
  rw [pick] at same
  cases same
  exact Nat.add_lt_add_left (Driver.mark_strict pick) _

end RustM4.ParserRoom.Meter
