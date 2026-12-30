import Proofs.M4.FlagBodies
import Proofs.M4.ModuleBits

/-! The extracted write always puts true in the bit slot. Growing
the table before the write preserves all earlier marks, including
those at higher addresses. Only a false bit pays for more work. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {r : scope.Occurrence}
  {k : Nat}

def marked (s : scope.Scopes) (v : Vec Bool) (n : graph.Node) :=
  {s with module_reads := RustM3.write v n true}

theorem bit_slot (routes : Routes g s) (marks : Unmarked s k)
    (read : s.sites.val[n.val]? = some (some r)) :
    ∃ v bit, Clause.expression_loop s n = .ok (Deferred.reserved s v n) ∧
      v.val[n.val]? = some bit ∧ Routes g (marked s v n) ∧
      (if bit then Unmarked (marked s v n) k
       else 0 < k ∧ Unmarked (marked s v n) (k-1)) := by
  obtain ⟨v,run,low,eq⟩ := Deferred.reserve (s := s) (n := n)
    (List.getElem?_eq_some_iff.mp read).choose rfl
  have original (i : Nat) (old : s.module_reads.val[i]? = some true) :
      v.val[i]? = some true := by
    rwa [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  have yes : (RustM3.write v n true).val[n.val]? = some true := by
    rw [RustM3.write_val,List.getElem?_set_self low]
  have keep (i : Nat) (old : s.module_reads.val[i]? = some true) :
      (RustM3.write v n true).val[i]? = some true := by
    by_cases same : n.val = i
    · rwa [←same]
    rw [RustM3.write_val,List.getElem?_set_ne same]
    exact original i old
  obtain ⟨bit,get⟩ := Configured.Absent.element low
  refine ⟨v,bit,run,get,⟨routes.size,routes.entries,routes.sites⟩,?_⟩
  cases bit
  · have no : s.module_reads.val[n.val]? ≠ some true := by
      intro old
      cases (get.symm.trans (original _ old))
    exact marks.node read no keep yes
  exact marks.bits keep

end RustM4.FixedMiss
