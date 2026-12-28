import Relations.M4.Force
import Proofs.M4.Support
import Proofs.M4.Split

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {a b : Assignment} {s : Reading} {i : Usize} {k : Key} {ks : List Key}
variable {support : Bool} {v : Marking} {x : Choice}

theorem satisfied {xs : Bits} (atI : xs[i.val]? = some x) :
    Satisfies i.val (k::ks) s support xs v ↔
      (∀ w, advice support x (known s k) = some w → v i.val = w) ∧
      Satisfies (i.val+1) ks s support xs v := by
  constructor
  · intro h
    refine ⟨fun w p => h 0 k w rfl (by simpa [atI] using p),?_⟩
    intro j q w read
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact h (j+1) q w read
  rintro ⟨here,more⟩ j q w atJ
  cases j with
  | zero =>
    simp at atJ
    subst q
    simpa [atI] using here w
  | succ j =>
    rw [Nat.add_comm j 1,←Nat.add_assoc]
    exact more j q w atJ

theorem following {xs : Bits} (w : Bool) :
    Satisfies (i.val+1) ks s support (xs.set i.val (some w)) v ↔
      Satisfies (i.val+1) ks s support xs v := by
  unfold Satisfies
  simp [show ∀ j : Nat, i.val ≠ i.val + 1 + j from by intro j;omega]

theorem fewer {xs : Bits} (free : xs[i.val]? = some none) (w : Bool) :
    holes (xs.set i.val (some w)) + 1 = holes xs := by
  unfold holes
  generalize i.val = n at *
  induction xs generalizing n with
  | nil => simp at free
  | cons h t ih =>
    cases n with
    | zero =>
      simp at free
      subst h
      simp
    | succ n =>
      have step := ih (n := n) free
      simp only [List.set_cons_succ,List.count_cons]
      omega

theorem observed (size : k.val < s.cells.val.length) :
    ∃ wait result,
      signature.rounds.Reading.pending s k = .ok wait ∧
      signature.rounds.Reading.get s k = .ok result ∧
      known s k = if wait then none else result.map flag := by
  have wait : ∃ v, signature.rounds.Reading.pending s k = .ok v ∧
      v = decide (s.waiting.val[k.val]? = some true) := by
    refine ⟨_,?_,rfl⟩
    simp [signature.rounds.Reading.pending,fetch]
    cases s.waiting.val[k.val]? with
    | none => rfl
    | some b => cases b <;> rfl
  obtain ⟨w,run,rfl⟩ := wait
  refine ⟨_,s.cells.val[k.val],run,?_,?_⟩
  · simp [signature.rounds.Reading.get,fetch,List.getElem?_eq_getElem size]
  simp [known,List.getElem?_eq_getElem size]

end RustM4.Support
