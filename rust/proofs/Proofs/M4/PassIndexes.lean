import Proofs.M4.ResolutionPlacement

/-! Limit checks and publication cannot alter the returned parent
chain. If the second preflight refuses the rewritten graph, the
table from settlement survives without padding. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel

theorem published_index {a b} (call : katlang_kernel.publish a = .ok b) :
    b.scopes = a.scopes ∧ b.program.names = a.program.names ∧
    b.program.members = a.program.members := by
  obtain ⟨flag,read,iff⟩ := Route.decision a
  cases flag
  · rw [katlang_kernel.publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl⟩
  cases root : a.root with
  | none =>
    rw [katlang_kernel.publish,read,bind_ok,ite_eq_left rfl,root] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl⟩
  | some id =>
    obtain ⟨_,_,_,check,rfl,_⟩ := Route.on_root call (iff.mp rfl) root
    obtain ⟨_,eq,_⟩ := admission_gate check
    have words := congrArg graph.Graph.names eq
    have properties := congrArg graph.Graph.members eq
    exact ⟨rfl,words,properties⟩

private theorem limited {a b} (h : check_limits a = .ok b) :
    b.scopes = a.scopes ∧ b.program = a.program := by
  rw [check_limits] at h
  split at h
  · obtain ⟨⟨_,_⟩,_,h⟩ := returned h
    simp only [uncurry_apply_pair] at h
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl,rfl⟩
    obtain ⟨_,_,h⟩ := returned h
    cases Result.ok_injective h
    exact ⟨rfl,rfl⟩
  cases Result.ok_injective h
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2600000 in
theorem after_resolution {l z a old root b}
    (pass : passes l = .ok z)
    (start : katlang_kernel.begin l = .ok (a,old,root))
    (next : resolve a root = .ok b) (trace : Applied.Resolution a b) :
    Stable a.program z.program ∧
    (z.scopes = b.scopes ∨ scope.Scopes.complete b.scopes z.program = .ok z.scopes) := by
  simp only [passes,start,bind_ok,uncurry_apply_pair,next] at pass
  obtain ⟨⟨_,g⟩,identify,pass⟩ := returned pass
  have shape : Stable a.program g := by
    simp only [trace.clear,core.option.Option.is_none] at identify
    obtain ⟨_,_,identify⟩ := returned identify
    exact (resolved trace).trans (identity_frame identify)
  obtain ⟨_,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨s,_⟩,index,pass⟩ := returned pass
  have copy : s = b.scopes ∨ scope.Scopes.complete b.scopes g = .ok s := by
    split at index
    · simp only [trace.clear,core.option.Option.is_none] at index
      obtain ⟨_,build,index⟩ := returned index
      obtain ⟨_,_,index⟩ := returned index
      cases Result.ok_injective index
      exact .inr build
    cases Result.ok_injective index
    exact .inl rfl
  obtain ⟨_,step,pass⟩ := returned pass
  obtain ⟨_,_,_,_,_,rfl,_⟩ := Applied.classified step
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨⟨_,_⟩,_,pass⟩ := returned pass
  obtain ⟨y,limit,pass⟩ := returned pass
  obtain ⟨table,program⟩ := limited limit
  change y.scopes = s at table
  change y.program = g at program
  cases why : y.structural with
  | none =>
    rw [why] at pass
    cases Result.ok_injective pass
    rwa [program,table,and_iff_right shape]
  | some problem =>
    rw [why] at pass
    obtain ⟨_,_,pass⟩ := returned pass
    cases Result.ok_injective pass
    change Stable a.program y.program ∧
      (y.scopes = b.scopes ∨ scope.Scopes.complete b.scopes y.program = .ok y.scopes)
    rwa [program,table,and_iff_right shape]

end RustM4.Access.Placement
