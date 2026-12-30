import Proofs.M4.ImportHistory

/-! The source table uses one-based unit numbers. Prove the exact
mutable access and show how an update preserves earlier load events. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source RustM2

variable {m : Modules} {u j : graph.Unit} {s t : Source}

def position (u : graph.Unit) := core.num.Usize.saturating_sub u 1#usize

def replace (m : Modules) (u : graph.Unit) (s : Source) :=
  {m with sources := RustM3.write m.sources (position u) s}

theorem position_val (u : graph.Unit) : (position u).val = u.val - 1 := by
  simp [position,RustM3.sub_val]

theorem lookup (atUnit : Recorded m u s) : Modules.source m u = .ok (some s) := by
  simp [Modules.source,atUnit.1,lift,fetch,RustM3.sub_val,atUnit.2]

theorem edit (atUnit : Recorded m u s) :
    ∃ back, Modules.edit m u = .ok (some s,back) ∧ ∀ t, back (some t) = replace m u t := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Source)
      m.sources.slice (position u) = .ok (some s,m.sources.slice.set_opt (position u)) := by
    have same := RustM3.update m.sources (position u)
    rwa [position_val,atUnit.2] at same
  unfold position at access
  simp only [Modules.edit,ite_eq_right atUnit.1,lift,alloc.vec.Vec.deref_mut,bind_ok,access,
    uncurry_apply_pair]
  exact ⟨_,rfl,fun _ => rfl⟩

theorem written (atUnit : Recorded m u s) (t : Source) : Recorded (replace m u t) u t := by
  have inside := (List.getElem?_eq_some_iff.mp atUnit.2).choose
  exact ⟨atUnit.1,by simp [replace,RustM3.write_val,position_val,inside]⟩

private theorem positive (atUnit : Recorded m u s) : 0 < u.val := by
  exact Nat.pos_of_ne_zero fun eq => atUnit.1 (UScalar.eq_of_val_eq eq)

theorem other (atUnit : Recorded m u s) (record : Recorded m j t)
    (diff : j ≠ u) (x : Source) : Recorded (replace m u x) j t := by
  have ne : u.val - 1 ≠ j.val - 1 := by
    have := positive atUnit
    have := positive record
    intro eq
    exact diff (UScalar.eq_of_val_eq (by omega))
  exact ⟨record.1,by simpa [replace,RustM3.write_val,position_val,ne] using record.2⟩

theorem advance (atUnit : Recorded m u s)
    (later : s.root ≠ none → Stable s t) : Extends m (replace m u t) := by
  refine ⟨?_,fun _ mem => mem⟩
  intro j a record placed
  by_cases same : j = u
  · subst j
    cases Option.some.inj (atUnit.2.symm.trans record.2)
    exact ⟨_,written atUnit t,later placed⟩
  exact ⟨_,other atUnit record same t,.refl _⟩

end RustM4.SourceImage.Imported
