import Proofs.M4.Orbit
import Proofs.M4.Growth
import Proofs.Unicode

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {σ : Type} {c : Context} {d : Model σ}

/-- The budget for the age/window representation is conserved at a
checkpoint. Doubling happens only after visiting that many more rounds.
The reference fuel is not the meter used by the executable. -/
theorem charged (law : Linked c d) {a r x y w} (now : d.current a r x)
    (saved : d.checkpoint a w y) (fuel : Nat) (age width : Usize)
    (bound : fuel + age.val + width.val ≤ Usize.max)
    (decides : completeLoop d.step d.same fuel x y age.val width.val ≠ .exhausted ∨ Payable a fuel) :
    conclusion d (completeLoop d.step d.same fuel x y age.val width.val)
      (onward c a r w age width) := by
  induction fuel generalizing a r x y w age width with
  | zero =>
    have impossible := decides.resolve_left (fun h => h rfl)
    rcases law.one a r x now with available | stopped
    · obtain ⟨attempt⟩ := available
      have actual := progress attempt.evaluate law.inhabited
      have := actual.increases
      have := actual.bounded
      unfold Payable at impossible
      omega
    exact incomplete stopped law.inhabited w age width _
  | succ fuel ih =>
    rcases law.one a r x now with available | stopped
    · obtain ⟨single⟩ := available
      obtain ⟨z,t,snapshot,next,run⟩ := once saved single age width
      rw [run,verdict,completeLoop]
      have remaining :
          completeLoop d.step d.same (fuel+1) x y age.val width.val ≠ .exhausted ∨
            Payable single.finish fuel :=
        decides.imp_right (fun h => less h (progress single.evaluate law.inhabited))
      rw [completeLoop] at remaining
      cases h : d.same x (d.step x)
      · cases q : d.same y (d.step x)
        · simp only [h,q,Bool.false_eq_true,ite_false,advance] at remaining ⊢
          have size := RustM3.add_val age 1#usize (by simp;omega)
          change (core.num.Usize.saturating_add age 1#usize).val = age.val + 1 at size
          by_cases same : age.val + 1 = width.val
          · have endOfWindow : core.num.Usize.saturating_add age 1#usize = width :=
              RustM2.eqval.mpr (size.trans same)
            have double := RustM3.add_val width width (by omega)
            simp only [same,endOfWindow,BEq.rfl,ite_true] at remaining ⊢
            have step := ih next snapshot 0#usize (core.num.Usize.saturating_add width width)
              (by simp [double];omega) (by simpa [double,Nat.mul_two] using remaining)
            simpa [double,Nat.mul_two] using step
          have different : core.num.Usize.saturating_add age 1#usize ≠ width :=
            fun eq => same (size.symm.trans (RustM2.eqval.mp eq))
          simp [same,different] at remaining ⊢
          have step := ih next (single.preserved w y saved) (core.num.Usize.saturating_add age 1#usize) width
            (by omega) (by simpa [size] using remaining)
          simpa [size] using step
        obtain ⟨u,reset,invalid⟩ := law.cycle _ _ _ next
        simp [reset]
        exact ⟨single.finish,u,rfl,.inl ⟨invalid,single.ready⟩⟩
      simp
      exact ⟨single.finish,t,rfl,.inl ⟨next,single.ready⟩⟩
    exact incomplete stopped law.inhabited w age width _

theorem either (law : Linked c d) {a r x} (now : d.current a r x)
    (fuel : Nat) (room : fuel + 1 ≤ Usize.max)
    (decides : completeLoop d.step d.same fuel x x 0 1 ≠ .exhausted ∨ Payable a fuel) :
    conclusion d (completeLoop d.step d.same fuel x x 0 1)
      (signature.rounds.Reading.settle r a.graph c.env c.equations c.members a.bill) := by
  obtain ⟨w,start,valid⟩ := law.copy _ _ _ now
  rw [signature.rounds.Reading.settle,start,bind_ok]
  exact charged law now valid fuel 0#usize 1#usize (by simpa using room) decides

theorem settle (law : Linked c d) {a r x} (now : d.current a r x)
    (fuel : Nat) (room : fuel + 1 ≤ Usize.max)
    (decides : completeLoop d.step d.same fuel x x 0 1 ≠ .exhausted) :
    conclusion d (completeLoop d.step d.same fuel x x 0 1)
      (signature.rounds.Reading.settle r a.graph c.env c.equations c.members a.bill) :=
  either law now fuel room (.inl decides)

/-- No hypothesis about the reference run. An explicit bound sufficient
for the *meter*, checked without executing any round, guarantees that the
Rust loop stops with a reference verdict or the operative host failure. -/
theorem termination (law : Linked c d) {a r x} (now : d.current a r x)
    (room : a.bill.max_work.val + 2 ≤ Usize.max) :
    conclusion d (completeLoop d.step d.same (a.bill.max_work.val + 1) x x 0 1)
      (signature.rounds.Reading.settle r a.graph c.env c.equations c.members a.bill) := by
  obtain ⟨w,start,valid⟩ := law.copy _ _ _ now
  rw [signature.rounds.Reading.settle,start,bind_ok]
  exact charged law now valid _ 0#usize 1#usize (by simp;omega)
    (.inr (by unfold Payable; omega))

/-- A terminal failure cannot justify reporting non-settlement. -/
theorem classified {v t call} {b : State} (relation : conclusion d v call)
    (run : call = .ok (t,b.graph,b.bill)) (ok : b.bill.failure = none) :
    means d b t v := by
  obtain ⟨u,x,got,holds⟩ := relation
  cases b
  cases u
  cases Result.ok_injective (got.symm.trans run)
  exact holds.resolve_right (fun fail => fail ok)

end RustM4.Rounds
