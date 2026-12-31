import Proofs.M4.PermissionStage

/-! The two tables that trace copied expressions are made once, while the
source is acquired. The passes can replace the layers, the kept text and
the identity history beside them. A successful admission adds the flag
and the undecided bodies. None of these steps writes either table. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceInitialOrigins

private theorem acquired {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l) :
    materialization.copy.Origins.new = .ok l.deferred.origins := by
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
  obtain ⟨_,fresh,made⟩ := returned made
  cases Result.ok_injective made
  exact fresh

private theorem retained {d g s p u}
    (call : materialization.Deferred.retain d g s p = .ok u) : u.origins = d.origins := by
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

private theorem identified {d g s access u h}
    (call : materialization.Deferred.identify d g s access = .ok (u,h)) :
    u.origins = d.origins := by
  rw [materialization.Deferred.identify] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem resolved {a root b} (call : resolve a root = .ok b) :
    b.deferred.origins = a.deferred.origins := by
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
      exact (congrArg materialization.Deferred.origins (Permission.reported recover)).trans same
    cases Result.ok_injective call
    exact same

/-- A stopped or structurally refused analysis returns the recovery root.
It keeps the tables as well. -/
private theorem passed {l a} (call : passes l = .ok a) :
    a.deferred.origins = l.deferred.origins := by
  rw [passes] at call
  obtain ⟨⟨_,_,_⟩,opened,call⟩ := returned call
  obtain ⟨_,solve,call⟩ := returned call
  have start := (resolved solve).trans
    (congrArg materialization.Deferred.origins (Permission.initial opened))
  obtain ⟨⟨d,_⟩,choice,call⟩ := returned call
  have keep : d.origins = l.deferred.origins := by
    split at choice
    · obtain ⟨_,_,named⟩ := returned choice
      exact (identified named).trans start
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective choice)
    exact start
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,classified,call⟩ := returned call
  obtain ⟨_,_,_,_,_,rfl,_⟩ := Applied.classified classified
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  change Configured.conclude _ = _ at call
  obtain ⟨_,ended,_⟩ := Configured.concluded _
  cases Result.ok_injective (call.symm.trans ended)
  exact keep

/-- An ineligible analysis, an absent root and a refused root leave the
whole deferred state alone. An admitted root writes the flag and the
undecided bodies only. -/
private theorem published {a b} (call : publish a = .ok b) :
    b.deferred.origins = a.deferred.origins := by
  rw [publish] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases root : a.root <;> rw [root] at call
    · cases Result.ok_injective call
      rfl
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,record,call⟩ := returned call
      cases Result.ok_injective call
      rw [materialization.record_admission] at record
      obtain ⟨_,_,record⟩ := returned record
      cases Result.ok_injective record
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

end SourceInitialOrigins

open SourceInitialOrigins

/-- The guard excludes only the aggregate refusal, which never parses the
source. The module table may be absent, and nothing is assumed about the
returned root, the diagnostics, the meter or the verdict. -/
theorem source_initial_origins {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (regular : ¬Loading.Over t inputs) :
    materialization.copy.Origins.new = .ok a.deferred.origins := by
  rw [Route.normal regular] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,load,call⟩ := returned call
  rw [katlang_kernel.complete] at call
  obtain ⟨_,run,call⟩ := returned call
  rw [published call,passed run]
  exact acquired load

end RustM4.Clauses
