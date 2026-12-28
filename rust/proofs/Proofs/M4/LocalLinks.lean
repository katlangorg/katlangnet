import Proofs.M4.ReadGuards

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {it : Iter Key} {guard : scope.Index Unit}
variable {v : Vec Key} {ks seen : List Key}

theorem collect_guards (ok : Ownership.Aligned guard) (w : Lifting.Known guard seen)
    (tail : Rest it ks) (room : v.val.length + ks.length ≤ Usize.max) :
    ∃ t, signature.components.Domain.of_loop1 it guard v = .ok t ∧
      t.val = v.val ++ ks.filter (fun k => seen.contains k) := by
  induction ks generalizing it v with
  | nil =>
    rw [signature.components.Domain.of_loop1,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    obtain ⟨a,lookup,found⟩ := Ownership.indexed ok k 0#usize
    rw [signature.components.Domain.of_loop1,get,bind_ok]
    have yes := (found ()).trans (w k).symm
    simp only [List.length_cons] at room
    cases a with
    | none =>
      have miss : k ∉ seen := fun h => by cases yes.mpr h
      obtain ⟨t,run,eq⟩ := ih (v := v) more (by omega)
      exact ⟨t,by simp [lookup,core.option.Option.is_some,run],by simp [eq,miss]⟩
    | some a =>
      have present := yes.mp (show some a = some () from rfl)
      obtain ⟨u,put,added⟩ := RustM2.push v k (by omega)
      obtain ⟨t,run,eq⟩ := ih (v := u) more (by simp [added];omega)
      exact ⟨t,by simp [lookup,core.option.Option.is_some,put,run],by simp [eq,added,present]⟩

end RustM4.Support
