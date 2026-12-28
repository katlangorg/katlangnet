import Relations.M4.Remainder
import Proofs.M4.SearchSpace

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {size : Nat} {a : Assignment} {xs ys : SearchSpace} {p goal : Goal} {ans : Option Assignment}

theorem smaller_space (start : shape size (a::xs)) (distinct : Separate (a::xs))
    (ok : Admissible goal a p) (answer : ∀ b, ans = some b → b = a) (two : ys.length ≤ 2)
    (same : ∀ b ∈ ans.toList ++ ys, b.values.val.length = a.values.val.length)
    (step : Advances a ys ans p) :
    AdvancesOnce size goal (a::xs) (ys ++ xs) ans := by
  obtain ⟨len,space,rest⟩ := start
  have fit := coverage (show Distinct (a::xs) from distinct) step.1
  refine ⟨preserves_shape (a := a) ⟨len,space,rest⟩ two
      (fun b h => same b (List.mem_append_right _ h)) step.2.1,?_,
    reduced_mass two step.2.1,?_,?_,?_⟩
  · rw [←List.append_assoc]; exact fit
  · intro v
    have old := (replacement (xs := xs) step.1 ok.safe v).symm
    rw [old]
    cases ans with
    | none => simp
    | some b =>
      have identity := answer b rfl
      subst b
      have valid := step.2.2 _ rfl
      have one (ext : Extends a.values.val v) : goal v :=
        ok.done valid.1 v ext ((step.1.2 v).mp ⟨a,by simp,ext⟩).2
      rw [valid.2]
      simp [compatible,front_entry]
      by_cases good : goal v
      · simp [good,or_comm]
      · simp [good,mt one good]
  · intro b h
    obtain rfl := answer b h
    exact ⟨rfl,(step.2.2 b h).1,len⟩
  · intro v h
    rw [front_entry]
    rcases (union ys xs v).mp h with ⟨b,hb,fit⟩|stay
    · exact .inl ((step.1.2 v).mp ⟨b,List.mem_append_right _ hb,fit⟩).1
    · exact .inr stay

theorem refused (start : shape size (a::xs)) (distinct : Separate (a::xs))
    (bad : ∀ v, Extends a.values.val v → ¬goal v) :
    AdvancesOnce size goal (a::xs) xs none := by
  have pos := positive a
  refine ⟨start.2.2,(List.pairwise_cons.mp distinct).2,by rw [cons_mass];omega,?_,by simp,fun v h => (front_entry a xs v).mpr (.inr h)⟩
  intro v
  simp only [compatible,front_entry,reduceCtorEq,false_and,exists_false,or_false]
  exact ⟨fun ⟨g,h⟩ => ⟨g,h.resolve_left fun ext => bad v ext g⟩,
    fun ⟨g,h⟩ => ⟨g,Or.inr h⟩⟩

end RustM4.Support
