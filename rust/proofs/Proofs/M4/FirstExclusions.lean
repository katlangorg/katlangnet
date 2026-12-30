import Proofs.M4.ExclusionEntry
import Proofs.M4.Origins

/-! Inspect the index allocated by the original build and carry it
through every work item. Neither a pending region nor re-entry of an
already registered level installs an exclusion at this stage. -/

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root

private theorem task {g x y item} (run : scope.Builder.step x g item = .ok y) :
    y.scopes.excluded = x.scopes.excluded := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact excluded_enter run
  | Visit => exact excluded_visit run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; rfl
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl

theorem untouched (g : graph.Graph) :
    ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude => p.1.excluded = x.scopes.excluded)
      (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude => p.1.excluded = x.scopes.excluded) (loop x))
  · frame_admissible
  · intro loop ih x p run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      have kept := task action
      exact (ih y p run).trans kept

private theorem fresh {g s u} (make : scope.Scopes.new = .ok s)
    (expand : scope.Scopes.extend s g = .ok u) :
    scope.Index.new Unit = .ok u.excluded := by
  obtain ⟨_,build,_⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at expand
  obtain ⟨_,_,expand⟩ := returned expand
  obtain ⟨_,_,expand⟩ := returned expand
  cases Result.ok_injective expand
  rw [scope.Scopes.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,start,make⟩ := returned make
  cases Result.ok_injective make
  exact start

theorem first_exclusions {g p entry t} (built : scope.build g p entry = .ok t) :
    scope.Index.new Unit = .ok t.excluded ∧ Aligned t.excluded := by
  rw [scope.build] at built
  obtain ⟨_,init,built⟩ := returned built
  obtain ⟨_,expand,built⟩ := returned built
  obtain ⟨_,_,built⟩ := returned built
  obtain ⟨_,top,built⟩ := returned built
  obtain ⟨s,math,built⟩ := returned built
  obtain ⟨x,beginAt,built⟩ := returned built
  have start : x.scopes = s := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact begins beginAt
  rw [scope.Builder.run] at built
  obtain ⟨⟨q,r⟩,run,built⟩ := returned built
  change inspected q g r = Result.ok t at built
  have first : q.excluded = x.scopes.excluded := untouched g x (q,r) run
  rw [(inspection_keeps_sites built).excluded,first,start,
    (registration_fields math).1,(registration_fields top).1]
  have ok := fresh init expand
  obtain ⟨_,make,aligned,_⟩ := empty Unit
  cases Result.ok_injective (make.symm.trans ok)
  exact ⟨ok,aligned⟩

end RustM4.Ownership.Enrollment
