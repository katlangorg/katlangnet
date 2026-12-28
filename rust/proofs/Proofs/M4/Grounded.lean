import Proofs.M4.ObjectionMatch
import Proofs.M4.SupportLoop

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {ks : List Key} {prior : List Nat} {b : Assignment} {v : Marking} {x : Grade}
variable {sys : System} {fuel : Nat}

open scoped Classical in
theorem resolved_ground (d : ks.Nodup) (valid : validClass ks prior)
    (all : Computable sys fuel ks) :
    groundednessOf sys fuel (ids ks) (classOf prior) =
      if Challenge sys fuel ks prior (some false) then .ungrounded
      else if Challenge sys fuel ks prior none then .undetermined else .grounded := by
  classical
  let tests := (subsetsOf (active ks prior)).filter fun z => !z.isEmpty
  let readings := tests.map fun z => (z,evalVector sys (without prior z) fuel)
  have complete : readings.any (fun x => noVerdict sys x.2.get) = false := by
    rw [List.any_eq_false]
    intro pair mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    have checked := all (pick ks (withdraw ks prior z)) (filtered ..)
    rw [without_pick d valid] at checked
    simpa using checked
  have found (answer : Option Bool) :
      ((readings.map fun x => refutedWithout x.2.get x.1).contains answer) = true ↔
        Challenge sys fuel ks prior answer := by
    simp [readings,tests,Challenge,trial]
  unfold groundednessOf
  change (if readings.any (fun x => noVerdict sys x.2.get) then Groundedness.noVerdict
    else if (readings.map fun x => refutedWithout x.2.get x.1).contains (some false) then .ungrounded
    else if (readings.map fun x => refutedWithout x.2.get x.1).contains none then .undetermined
    else .grounded) = _
  simp only [complete,found,Bool.false_eq_true,↓reduceIte]

theorem grounded (d : ks.Nodup) (valid : validClass ks prior) (all : Computable sys fuel ks)
    (len : b.values.val.length = ks.length) (marks : Marks b (classOf prior) 0 ks)
    (h : Verdict (opposition ks (meanings sys fuel ks) b) (grade ks (meanings sys fuel ks) prior)
      .Grounded x) :
    Votes.ground x = groundednessOf sys fuel (ids ks) (classOf prior) := by
  classical
  have bad := h.bad
  have pending := h.unknown
  rw [objection .failure d valid len marks] at bad pending
  rw [objection .unknown d valid len marks] at pending
  rw [resolved_ground d valid all]
  cases x <;> simp [Votes.ground] at bad pending ⊢ <;> split_ifs <;> simp_all

end RustM4.Support
