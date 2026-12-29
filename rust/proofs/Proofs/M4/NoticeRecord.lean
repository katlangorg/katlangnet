import Proofs.M4.NoticeRanges
import Proofs.M4.Builder

/-! Every unsupplied fault records a slice of the omission table.
Appending a later slice cannot change the census in an earlier one. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

variable {s : scope.Scopes} {is₀ is₁ : Issues} {os os' : Omissions}

def Indexed (s : scope.Scopes) (is₀ : Issues) (os : Omissions) : Prop :=
  ∀ f ∈ is₀.val, ∀ d miss, f.problem = .Unsupplied d miss →
    ∃ (xs tail : List Item) (owns : graph.Name → Bool),
      miss.first.val ≤ os.val.length ∧ os.val.drop miss.first.val = xs ++ tail ∧
      miss.first.val + xs.length = miss.end.val ∧
      Matches s f.owner owns xs ∧ xs.countP (needed owns) = miss.count.val

theorem Indexed.census (ix : Indexed s is₀ os) : Census s is₀ os := by
  intro j f entry d miss eq
  obtain ⟨_,_,_,_,stored,size,matching,number⟩ :=
    ix _ (List.mem_of_getElem? entry) _ _ eq
  obtain ⟨js,ps,len⟩ := range matching stored size
  exact ⟨js,ps,len.trans number⟩

theorem Indexed.empty (s : scope.Scopes) (os : Omissions) (empty : is₀.val = []) :
    Indexed s is₀ os := by
  intro f h
  simp [empty] at h

theorem Indexed.extend (ix : Indexed s is₀ os) {xs : List Item}
    (add : os'.val = os.val ++ xs) : Indexed s is₀ os' := by
  intro f h d miss eq
  obtain ⟨seen,after,owns,within,stored,size,matching,number⟩ := ix _ h _ _ eq
  refine ⟨seen,after ++ xs,owns,by rw [add,List.length_append]; omega,?_,size,matching,number⟩
  rw [add,List.drop_append_of_le_length within,stored,List.append_assoc]

theorem Indexed.family (ix : Indexed s is₀ os) {o n target why lone}
    (push : alloc.vec.Vec.push is₀ ⟨o,.Family n target why lone⟩ = .ok is₁) :
    Indexed s is₁ os := by
  intro f h
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at h
  rcases h with old | rfl
  · exact ix _ old
  intro d miss eq
  contradiction

theorem Indexed.add (ix : Indexed s is₀ os) {owner d miss xs tail owns}
    (push : alloc.vec.Vec.push is₀ ⟨owner,.Unsupplied d miss⟩ = .ok is₁)
    (within : miss.first.val ≤ os.val.length)
    (stored : os.val.drop miss.first.val = xs ++ tail)
    (size : miss.first.val + xs.length = miss.end.val)
    (matching : Matches s owner owns xs)
    (number : xs.countP (needed owns) = miss.count.val) : Indexed s is₁ os := by
  intro f h
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at h
  rcases h with old | rfl
  · exact ix _ old
  intro d' miss' eq
  cases eq
  exact ⟨_,_,_,within,stored,size,matching,number⟩

theorem Indexed.direct (ix : Indexed s is₀ os) {owner d xs}
    (add : os'.val = os.val ++ xs) (plain : ∀ x ∈ xs, x.unless = none)
    (push : alloc.vec.Vec.push is₀ ⟨owner,.Unsupplied d ⟨alloc.vec.Vec.len os,
      alloc.vec.Vec.len os',core.num.Usize.saturating_sub
        (alloc.vec.Vec.len os') (alloc.vec.Vec.len os)⟩⟩ = .ok is₁) : Indexed s is₁ os' := by
  apply (ix.extend add).add (xs := xs) (tail := []) (owns := fun _ => false) push
  · simp [add]
  · simp [add]
  · simp [add]
  · intro x h n eq
    rw [plain x h] at eq
    contradiction
  have every : needed (fun _ => false) = fun _ => true := by
    funext x
    unfold needed
    split <;> rfl
  simp [every,RustM3.sub_val,add]

end RustM4.Reporting.Forward
