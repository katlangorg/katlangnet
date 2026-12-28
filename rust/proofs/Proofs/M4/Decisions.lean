import Relations.M4.Decisions
import Proofs.M4.SearchLoop

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {a b : Assignment} {ks : List Key} {s : Reading} {c : Meaning} {v : Marking}

theorem conflict (a b : Assignment) (s : Reading) (ks : List Key) (i : Nat) :
    disproved a b s i ks = true ↔ ∃ j k, ks[j]? = some k ∧
      b.values.val[i+j]? = some (some true) ∧ a.values.val[i+j]? = some (some false) ∧
      known s k = some true := by
  induction ks generalizing i with
  | nil => simp [disproved]
  | cons k ks ih =>
    rw [disproved,Bool.or_eq_true,ih]
    simp only [dropped,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨⟨old,new⟩,seen⟩|⟨j,l,read,old,new,seen⟩)
      · exact ⟨0,k,rfl,old,new,seen⟩
      exact ⟨j+1,l,read,by rw [show i+(j+1) = i+1+j by omega];exact old,
        by rw [show i+(j+1) = i+1+j by omega];exact new,seen⟩
    rintro ⟨j,l,read,old,new,seen⟩
    cases j with
    | zero =>
      cases Option.some.inj read
      exact .inl ⟨⟨old,new⟩,seen⟩
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega] at old new
      exact .inr ⟨j,l,read,old,new,seen⟩

theorem bit_at {j : Nat} (h : Complete a.values.val) (pos : j < a.values.val.length)
    (fit : Extends a.values.val v) : a.values.val[j]? = some (some (v j)) := by
  have item := List.getElem?_eq_getElem pos
  generalize eq : a.values.val[j]'pos = x at item
  cases x with
  | none => exact False.elim (h (List.mem_of_getElem? item))
  | some t => rwa [fit j t item]

theorem extend_true (a : Assignment) {i : Nat} (free : a.values.val[i]? = some none) :
    ∃ v, Extends a.values.val v ∧ v i = true := by
  let v : Marking := fun j => (a.values.val[j]?).join.getD true
  exact ⟨v,fun j b h => by simp [v,h],by simp [v,free]⟩

theorem decided (ok : Independent ks c a s) : Certified (Matches ks c) a none s ks := by
  simp only [Certified,Option.any_none,Bool.false_eq_true,↓reduceIte,Option.isSome_none]
  constructor
  · intro v h j k b hit seen
    simp [advice] at seen
    simpa using h.1 j k b hit (ok.fixed v h.2 k (List.mem_of_getElem? hit) b seen)
  intro finished v fit consistent j k b hit seen
  have reply := consistent j k b hit
    (by simpa [advice,ok.total finished v fit k (List.mem_of_getElem? hit)] using seen)
  simpa using reply

theorem disagrees (ok : Independent ks c a s) (bad : disproved a b s 0 ks)
    (fit : Extends a.values.val v) : ¬ KeepsSupport ks c b v := by
  obtain ⟨i,k,hit,old,new,seen⟩ := (conflict ..).mp bad
  simp only [Nat.zero_add] at old new
  exact fun goal => goal i k hit old (fit i false new)
    (ok.fixed v fit k (List.mem_of_getElem? hit) true seen)

end RustM4.Support
