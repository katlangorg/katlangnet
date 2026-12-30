import Proofs.M4.MeterGaps

/-! Charge an action to significant tokens or to recovery sites.
The second coordinate counts only skipped tokens through the last
stand-in. It can never exceed the previous offset bound. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

def recovered (s : Journal.Stamp) :=
  min s.used (tally (s.tape.tokens.val.filter Layout.skipped) s.used)

def clock (r : reader.Reader) := r.at.val + recovered (stamp r)

theorem offset_bound (r : reader.Reader) : clock r ≤ r.at.val + Driver.mark r.fill :=
  Nat.add_le_add_left (Nat.min_le_left _ _) _

theorem length_bound (ok : Journal.OnTape w (stamp r)) : clock r ≤ w.text.val.length := by
  apply Nat.le_trans _ (physical w)
  refine Nat.add_le_add ok.2 ?_
  simp only [recovered,stamp]
  rw [show r.tape = w.initial.input.tape from ok.1]
  exact (Nat.min_le_right _ _).trans (List.length_filter_le _ _)

theorem limit (ok : Journal.OnTape w (stamp r)) : clock r ≤ 4194305 :=
  ((length_bound ok).trans w.start.bound).trans (by decide)

theorem recovered_le {s t : Journal.Stamp} (h : Tracked s t) :
    recovered s ≤ recovered t := by
  unfold recovered
  rw [h.tape]
  exact min_le_min h.used (tally_le _ h.used)

theorem recovery_mono (h : Tracked (stamp r) (stamp v)) :
    recovered (stamp r) ≤ recovered (stamp v) := recovered_le h

theorem monotone (h : Tracked (stamp r) (stamp v)) : clock r ≤ clock v :=
  Nat.add_le_add h.index (recovery_mono h)

theorem same_index (h : Tracked (stamp r) (stamp v)) (equal : clock v = clock r) :
    v.at = r.at := by
  have le : r.at.val ≤ v.at.val := h.index
  have used := recovery_mono h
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
  apply Nat.add_lt_add_of_lt_of_le _ (Nat.le_refl (recovered (stamp r)))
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
  have skip := missed_skipped w (Option.filter_eq_some_iff.mp pick).1
  rw [←show r.tape = w.initial.input.tape from ok.1] at skip
  have move := Driver.mark_strict pick
  have more := tally_lt skip move (Nat.le_refl _)
  apply Nat.add_lt_add_left
  simp only [recovered,stamp,Recovery.fillIn]
  omega

end RustM4.ParserRoom.Meter
