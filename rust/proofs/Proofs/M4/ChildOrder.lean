import Proofs.M4.ArgumentSteps

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {xs : List Address} {term : graph.Term}

theorem dot_children {receiver ref fallback site args}
    (ordered : children g (.Dot receiver ref site args fallback) = some xs) (i : Usize) :
    At (walk.child g (.Dot receiver ref site args fallback) i) xs i.val := by
  have shape : ∃ tail, xs = tagged .Receiver receiver :: tagged .Fallback fallback :: tail ∧
      (match args with
       | none => tail = []
       | some r => ∃ v, g.rows.val[r.val]? = some v ∧ tail = arguments v.val) := by
    cases args with
    | none => simp [children] at ordered;exact ⟨[],ordered.symm,rfl⟩
    | some r =>
      obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp ordered
      exact ⟨_,rfl,_,read,rfl⟩
  obtain ⟨tail,rfl,spec⟩ := shape
  simp only [walk.child.eq_def]
  by_cases zero : i = 0#usize
  · subst i
    simp [At,address,tagged]
  rw [ite_eq_right zero]
  by_cases one : i = 1#usize
  · subst i
    simp [At,address,tagged]
  rw [ite_eq_right one]
  have first := step_one zero
  have ne : i.val ≠ 1 := fun h => one (UScalar.eq_of_val_eq h)
  let j := core.num.Usize.saturating_sub i 2#usize
  have eq : i.val = j.val + 1 + 1 := by simp [j,RustM3.sub_val];omega
  apply At.next _ _ eq
  apply At.next (j := j.val) _ _ rfl
  cases args with
  | none => rw [show tail = [] from spec];exact leaf _
  | some r =>
    obtain ⟨v,read,rfl⟩ := spec
    simp only [lift,bind_ok]
    exact argument read _

theorem child_order (ordered : children g term = some xs) (i : Usize) :
    At (walk.child g term i) xs i.val := by
  cases term with
  | Number _ | Text _ _ | Boolean _ | Empty | Read _ | Parameter _ | Hole | Block _ =>
    simp [children] at ordered
    subst xs
    rw [walk.child]
    exact leaf _
  | Grace n _ _ | Unary _ n | Spread n _ =>
    simp [children] at ordered
    subst xs
    rw [walk.child]
    exact one_child _ _ _
  | Capture r | List r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp ordered
    rw [walk.child]
    exact items read _
  | Dot _ _ _ _ _ => exact dot_children ordered i
  | Call n r | Select n r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp ordered
    rw [walk.child]
    by_cases zero : i = 0#usize
    · subst i
      simp [At,address,tagged]
    simp only [zero,ite_false,lift,bind_ok]
    apply At.next _ _ (step_one zero)
    first | exact argument read _ | exact selector read _
  | Binary _ a b =>
    simp [children] at ordered
    subst xs
    rw [walk.child]
    by_cases zero : i = 0#usize
    · subst i
      simp [At,address,tagged]
    simp only [zero,ite_false,lift,bind_ok]
    apply At.next _ _ (step_one zero)
    exact one_child _ _ _
  | Comparison n r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp ordered
    rw [walk.child]
    by_cases zero : i = 0#usize
    · subst i
      simp [At,address,tagged]
    simp only [zero,ite_false,fetch,deref_val,bind_ok,read,lift]
    apply At.next _ _ (step_one zero)
    cases h : v.val[(core.num.Usize.saturating_sub i 1#usize).val]? <;>
      simp [At,address,tagged,h]

end RustM4.Ownership
