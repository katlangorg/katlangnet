import Relations.M4.LinkDomain
import Proofs.M4.UniqueDemand

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {it : Iter signature.Read} {seen : List Key} {guard : scope.Index Unit}
variable {rs : List signature.Read}

theorem remember (valid : Ownership.Aligned guard) (w : Lifting.Known guard seen)
    (tail : Rest it rs) (cap : guard.entries.val.length + (guards rs).length ≤ Usize.max) :
    ∃ t, signature.components.Domain.of_loop0_loop0 it guard = .ok t ∧
      Ownership.Aligned t ∧ Lifting.Known t (seen ++ guards rs) ∧
      t.entries.val.length ≤ guard.entries.val.length + (guards rs).length := by
  induction rs generalizing it guard seen with
  | nil =>
    rw [signature.components.Domain.of_loop0_loop0,exhausted tail,bind_ok]
    exact ⟨guard,rfl,valid,by simpa [guards] using w,by simp [guards]⟩
  | cons r rs ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    rw [signature.components.Domain.of_loop0_loop0,get,bind_ok]
    cases test : r.guard with
    | none =>
      obtain ⟨t,run,ok,h,b⟩ := ih valid w more (by simpa [guards,test] using cap)
      exact ⟨t,by simp [test,run],ok,by simpa [guards,test] using h,by simpa [guards,test] using b⟩
    | some k =>
      have size : guards (r::rs) = k::guards rs := by simp [guards,test]
      rw [size,List.length_cons] at cap
      obtain ⟨b,t,add,ok,new,h,lim⟩ := Lifting.once valid w k (by omega)
      have track : Lifting.Known t (k::seen) := by
        cases b
        · have mem : k ∈ seen := by simpa using new
          intro y
          rw [List.mem_cons,←(show Lifting.Known t seen from h) y]
          exact ⟨fun z => z.elim (fun eq => eq.symm ▸ mem) id,Or.inr⟩
        exact h
      obtain ⟨u,run,ok',h',bound⟩ := ih ok track more (by omega)
      refine ⟨u,by simp [test,add,run],ok',?_,by rw [size,List.length_cons];omega⟩
      intro y
      rw [size,←h' y]
      simp only [List.mem_append,List.mem_cons]
      simp only [or_assoc,or_left_comm]

end RustM4.Support
