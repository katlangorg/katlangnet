import Proofs.M4.Exchange
import Proofs.M4.Iterate

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {a : Reading} {keys : Slice Key} {ks : List Key}

def liftsAt (a : Reading) (k : Key) := (cell a k).any (·.requires)

private theorem test {it} (tail : Rest it ks) (ok : valid a ks) :
    signature.rounds.Reading.lifts_loop it a = .ok (ks.any (liftsAt a)) := by
  induction ks generalizing it with
  | nil =>
    rw [signature.rounds.Reading.lifts_loop,exhausted tail,bind_ok]
    rfl
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    have again := ih next (drop_first ok rfl)
    rw [signature.rounds.Reading.lifts_loop,step,bind_ok]
    have read := get (ok k List.mem_cons_self)
    cases h : cell a k with
    | none => simp [read,h,liftsAt,again]
    | some ans => cases b : ans.requires <;> simp [read,h,liftsAt,b,again]

theorem lifts (ok : valid a keys.val) :
    signature.rounds.Reading.lifts a keys = .ok (keys.val.any (liftsAt a)) := by
  let it : Iter Key := ⟨keys,0⟩
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys = .ok it := rfl
  simpa [signature.rounds.Reading.lifts,go] using test (it := it) (by simp [Rest,it]) ok

variable {sys : System} {opened : Nat → Bool} {lower : Nat → Patterns}
variable {members : List Nat} {recursive : Bool}

def Internal (sys : System) (opened : Nat → Bool) (members : List Nat) (recursive : Bool) : Prop :=
  ∀ t ∈ members, (recursive = true ↔ ∃ k ∈ members, t ∈ activeTargets (sys.equation k) opened)

/-- In a nontrivial strongly connected component every member is
someone's internal read. A singleton needs its own edge. This exact
condition suffices to replace the reference's nested scan. -/
theorem gate_test (layout : members = keys.val.map UScalar.val)
    (edges : Internal sys opened members recursive)
    (admission : ∀ k ∈ keys.val, liftsAt a k =
      !acceptsZero ((gateState sys opened members lower).get k.val).patterns) :
    (recursive && keys.val.any (liftsAt a)) = gateLifts sys opened members lower := by
  apply Bool.eq_iff_iff.mpr
  simp only [gateLifts,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨loop,k,member,yes⟩
    have entry : k.val ∈ members := by rw [layout];exact List.mem_map.mpr ⟨k,member,rfl⟩
    obtain ⟨j,atJ,reads⟩ := (edges k.val entry).mp loop
    exact ⟨j,atJ,k.val,reads,entry,(admission k member).symm.trans yes⟩
  rintro ⟨j,atJ,t,reads,entry,yes⟩
  have loop := (edges t entry).mpr ⟨j,atJ,reads⟩
  rw [layout] at entry
  obtain ⟨k,atK,rfl⟩ := List.mem_map.mp entry
  exact ⟨loop,k,atK,(admission k atK).trans yes⟩

end RustM4.Rounds
