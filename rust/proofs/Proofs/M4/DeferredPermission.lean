import Proofs.M4.Route

/-! Initial analysis cannot grant itself access to a deferred
clause. In particular, diagnostics recovered from an earlier
prefix cannot publish a successful admission. -/

namespace RustM4.Clauses.Permission

open Aeneas.Std katlang_kernel

theorem acquired {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l) :
    l.deferred.admitted = false := by
  rw [acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,made,call⟩ := returned call
  cases Result.ok_injective call
  rw [materialization.Deferred.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  rfl

theorem initial {l a old root} (call : katlang_kernel.begin l = .ok (a,old,root)) :
    a.deferred = l.deferred := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

theorem retained {d g s p u} (call : materialization.Deferred.retain d g s p = .ok u) :
    u.admitted = d.admitted := by
  rw [materialization.Deferred.retain] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

theorem reported {a b} (call : report_prefix a = .ok b) :
    b.deferred = a.deferred := by
  rw [report_prefix] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

theorem resolved {a root b} (call : resolve a root = .ok b) :
    b.deferred.admitted = a.deferred.admitted := by
  rw [resolve] at call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,keep,call⟩ := returned call
  have same := retained keep
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact same
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact same
  all_goals
    split at call
    · obtain ⟨_,recover,call⟩ := returned call
      cases Result.ok_injective call
      exact (congrArg materialization.Deferred.admitted (reported recover)).trans same
    cases Result.ok_injective call
    exact same

end RustM4.Clauses.Permission
