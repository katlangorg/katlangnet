import Proofs.M4.Inspection

/-! Storage for the dependence of a site on a pending module.
Only an existing occurrence can require a new mark. Its slot in
the ownership table gives a bound for the entire growth loop. -/

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel scope.deferred RustM2

variable {s : scope.Scopes} {n : graph.Node}

def reserved (s : scope.Scopes) (v : Vec Bool) (n : graph.Node) :=
  (s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,
    s.captures,s.inferred,s.excluded,s.indexed,v,n)

/-- Growing the mark table preserves every existing bit and never
requires a slot beyond the registered sites. -/
theorem reserve {k : Nat} (bound : n.val < s.sites.val.length)
    (distance : n.val + 1 - s.module_reads.val.length = k) :
    ∃ v, Clause.expression_loop s n = .ok (reserved s v n) ∧ n.val < v.val.length ∧
      v.val = s.module_reads.val ++ List.replicate k false := by
  induction k generalizing s with
  | zero =>
    have full : ¬s.module_reads.val.length ≤ n.val := by omega
    refine ⟨s.module_reads,?_,by omega,by simp⟩
    rw [Clause.expression_loop]
    simp [full,reserved]
  | succ k ih =>
    have short : s.module_reads.val.length ≤ n.val := by omega
    have room : s.module_reads.val.length < Usize.max :=
      lt_of_lt_of_le (lt_of_le_of_lt short bound) (by simp)
    obtain ⟨u,put,eq⟩ := RustM2.push s.module_reads false room
    obtain ⟨v,run,ok,size⟩ := ih (s := {s with module_reads := u}) bound (by simp [eq]; omega)
    refine ⟨v,?_,ok,by simp [size,eq,List.replicate_succ]⟩
    rw [Clause.expression_loop]
    simp [short,put,run,reserved]

theorem site_bound {r : scope.Occurrence} (read : scope.Scopes.site s n = .ok (some r)) :
    n.val < s.sites.val.length := by
  by_contra miss
  simp [scope.Scopes.site,fetch,List.getElem?_eq_none (Nat.le_of_not_gt miss)] at read

theorem module_bit (s : scope.Scopes) (n : graph.Node) :
    scope.deferred.Scopes.reads_module s n = .ok (s.module_reads.val[n.val]?.getD false) := by
  cases h : s.module_reads.val[n.val]? with
  | none => simp [scope.deferred.Scopes.reads_module,fetch,h]
  | some b => cases b <;> simp [scope.deferred.Scopes.reads_module,fetch,h]

end RustM4.Ownership.Deferred
