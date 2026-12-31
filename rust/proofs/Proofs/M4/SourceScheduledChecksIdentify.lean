import Proofs.M4.SourceScheduledChecksCalls
import Proofs.M4.DeferredPermission

/-! Only a program with waiting clauses has a history of declarations. In
every other one the loader's empty history is still in place, and the
identification returns the program as it is. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

private theorem acquired {t d profile ops policy inputs l}
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    admission.history.History.new = .ok l.deferred.history := by
  rw [katlang_kernel.acquire] at call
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
  obtain ⟨_,fresh,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact fresh

private theorem kept {a b} (call : report_prefix a = .ok b) :
    b.deferred = a.deferred ∧ b.scopes = a.scopes := by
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
      exact ⟨rfl,rfl⟩
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  cases Result.ok_injective call
  exact ⟨rfl,rfl⟩

private theorem retention {a root b} (call : resolve a root = .ok b) :
    ∃ k, materialization.Deferred.retain {a.deferred with layers := k} a.program b.scopes a.prelude =
      .ok b.deferred := by
  rw [resolve] at call
  obtain ⟨⟨_,_,k,_⟩,_,call⟩ := returned call
  obtain ⟨_,keep,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨k,keep⟩
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨k,keep⟩
  all_goals
    split at call
    · obtain ⟨_,recover,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨one,two⟩ := kept recover
      refine ⟨k,?_⟩
      dsimp only at one two ⊢
      rw [one,two]
      exact keep
    cases Result.ok_injective call
    exact ⟨k,keep⟩

/-- The identification of a program that kept its waiting clauses. -/
def Reidentifying : Prop :=
  ∀ l a b, Stood l a b → b.scopes.regions.val ≠ [] →
    ∃ y, materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok y

/-- Without waiting clauses nothing was retained, so nothing changes. -/
theorem Stood.unchanged {l a b} (h : Stood l a b) (plain : b.scopes.regions.val = []) :
    materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (b.deferred,b.program) := by
  obtain ⟨_,start⟩ := h.start
  have same := Clauses.Permission.initial start
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,load,_⟩ := h.input
  have fresh := acquired load
  obtain ⟨k,keep⟩ := retention h.run
  have blank : alloc.vec.Vec.is_empty b.scopes.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,plain]
  rw [materialization.Deferred.retain,blank,bind_ok,ite_eq_left rfl] at keep
  obtain ⟨_,_,keep⟩ := returned keep
  have history : b.deferred.history = l.deferred.history := by
    rw [← Result.ok_injective keep,same]
  have empty : scope.Index.len b.deferred.history.original = .ok 0#usize := by
    rw [history]
    unfold admission.history.History.new at fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    obtain ⟨t,make,fresh⟩ := returned fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    rw [← Result.ok_injective fresh]
    obtain ⟨u,made,_,none,_⟩ := Ownership.empty Usize
    cases Result.ok_injective (make.symm.trans made)
    unfold scope.Index.len
    exact congrArg Result.ok (UScalar.eq_of_val_eq (by simp [none]))
  rw [materialization.Deferred.identify,admission.history.History.identify,empty,bind_ok,
    ite_eq_left rfl,bind_ok]
  rfl

theorem identifying (again : Reidentifying) : Identifying := by
  intro l a b h
  by_cases plain : b.scopes.regions.val = []
  · exact ⟨_,h.unchanged plain⟩
  · exact again l a b h plain

end RustM4.Configured.SourceScheduledChecks
