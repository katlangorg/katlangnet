import Proofs.M4.Fits

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {ks : List Key} {prior : List Nat} {b : Assignment} {v : Marking} {c : Meaning}
variable {sys : System} {fuel : Nat}

inductive Charge : Grade → Option Bool → Prop
  | failure : Charge .Unsupported (some false)
  | unknown : Charge .Undetermined none

theorem charges {g : Grade} {y : Option Bool} (caseAt : Charge g y) (cells : Cells)
    (xs : List Nat) :
    (xs.any (stillCalculation cells) = false ∧ outcome cells xs false = g) ↔
      (xs ≠ [] ∧ refutedWithout cells xs = y) := by
  cases caseAt <;> cases xs <;> simp [outcome,refutedWithout] <;> split_ifs <;> simp_all <;> grind

theorem objection {x : Grade} {answer : Option Bool} (caseAt : Charge x answer)
    (d : ks.Nodup) (valid : validClass ks prior)
    (len : b.values.val.length = ks.length) (marks : Marks b (classOf prior) 0 ks) :
    Raises (opposition ks (meanings sys fuel ks) b) (grade ks (meanings sys fuel ks) prior) x ↔
      Challenge sys fuel ks prior answer := by
  constructor
  · rintro ⟨v,⟨kept,scope⟩,level⟩
    refine ⟨removedBy ks prior v,choices ..,?_⟩
    have same : trial sys fuel prior (removedBy ks prior v) = meanings sys fuel ks v := by
      unfold trial meanings
      rw [reduction d valid len marks scope]
    rw [same,←charges caseAt]
    exact ⟨(admissible_iff d marks).mp kept,level⟩
  rintro ⟨chosen,h,accept⟩
  let v := withdraw ks prior chosen
  have loss : removedBy ks prior v = chosen := removed_exact d valid h
  have same : meanings sys fuel ks v = trial sys fuel prior chosen := by
    unfold trial meanings
    rw [without_pick d valid]
  have yes : removedBy ks prior v ≠ [] ∧
      refutedWithout (meanings sys fuel ks v) (removedBy ks prior v) = answer := by
    rwa [loss,same]
  rw [←charges caseAt] at yes
  exact ⟨v,⟨(admissible_iff d marks).mpr yes.1,permitted len marks chosen⟩,yes.2⟩

end RustM4.Support
