import Proofs.M4.ScopeNew

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes}

def retainsFlags (s t : scope.Scopes) : Prop :=
  ∀ i : graph.Patterns, s.indexed.val[i.val]? = some true → t.indexed.val[i.val]? = some true

theorem pad {k : Nat} (dir : Directory g s)
    (distance : s.indexed.val.length + k = g.patterns.val.length) :
    ∃ bits, scope.Scopes.extend_loop2 s.indexed g.patterns = .ok bits ∧
      Directory g {s with indexed := bits} ∧ bits.val.length = g.patterns.val.length ∧
      retainsFlags s {s with indexed := bits} := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.add_zero] at distance
    refine ⟨s.indexed,?_,dir,distance,fun _ => id⟩
    rw [scope.Scopes.extend_loop2]
    simp [distance]
  | succ k ih =>
    have short : s.indexed.val.length < g.patterns.val.length := by omega
    obtain ⟨bits,push,eq⟩ := RustM2.push s.indexed false (lt_of_lt_of_le short (by simp))
    let t := {s with indexed := bits}
    have same (i : graph.Patterns) :
        t.indexed.val[i.val]? = some true ↔ s.indexed.val[i.val]? = some true := by
      by_cases inside : i.val < s.indexed.val.length
      · simp [t,eq,List.getElem?_append_left inside]
      rw [List.getElem?_eq_none (by omega : s.indexed.val.length ≤ i.val)]
      simp only [t,eq,List.getElem?_append_right (by omega : s.indexed.val.length ≤ i.val)]
      cases i.val - s.indexed.val.length <;> simp
    have formed : Directory g t := by
      intro i
      have original := dir i
      by_cases marked : s.indexed.val[i.val]? = some true
      · rw [ite_eq_left ((same i).mpr marked)]
        rw [ite_eq_left marked] at original
        exact original
      rw [ite_eq_right (mt (same i).mp marked)]
      rw [ite_eq_right marked] at original
      exact original
    obtain ⟨u,run,ok,size,prior⟩ :=
      ih formed (by simp [t,eq];omega)
    refine ⟨u,?_,ok,size,fun i h => prior i ((same i).mpr h)⟩
    rw [scope.Scopes.extend_loop2]
    simp [short,push]
    exact run

end RustM4.Ownership
