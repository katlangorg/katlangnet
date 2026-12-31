import Proofs.M4.RegionGate
import Proofs.Frames
import Proofs.Unicode

/-! Termination of the last pass over newly met clause regions.
The offset is relative to the old table length. The sum bound rules
out saturating at the last region while its flag is still readable. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2

def finish_regions (c : signature.Selection) (known : Vec (Vec graph.Instance))
    (base : Usize) (met : Vec Bool) (atRegion : Usize) :=
  materialization.undecided.record_loop2 c.finished c.system.units c.system.equations
    c.system.earlier c.system.uses c.system.signatures c.system.conflicts c.system.order
    c.system.rows c.plans c.forms c.bundles c.gates c.cycles c.answers c.refusals c.ranges
    c.rounds c.classifications c.interrupted known base met atRegion

theorem finish_regions_total (c : signature.Selection) (known : Vec (Vec graph.Instance))
    (base : Usize) (met : Vec Bool) (atRegion : Usize) (start : base.val ≤ atRegion.val)
    (room : base.val + met.val.length ≤ Usize.max) :
    ∃ out, finish_regions c known base met atRegion = .ok out := by
  rw [finish_regions,materialization.undecided.record_loop2]
  simp only [lift,bind_ok,fetch,deref_val,RustM3.sub_val]
  cases hit : met.val[atRegion.val - base.val]? with
  | none => exact ⟨_,rfl⟩
  | some flag =>
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    let j := core.num.Usize.saturating_add atRegion 1#usize
    have advance : j.val = atRegion.val + 1 := RustM3.add_val _ _ (by simp; omega)
    have decreases : base.val + met.val.length - j.val <
        base.val + met.val.length - atRegion.val := by rw [advance]; omega
    have again (v : Vec (Vec graph.Instance)) :
        ∃ out, finish_regions c v base met j = .ok out :=
      finish_regions_total c v base met j (by omega) room
    have test := Lifting.refusal_range c j
    cases flag
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [test,bind_ok]
      split
      · exact again known
      let k := core.num.Usize.saturating_sub j 1#usize
      have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
          (Vec graph.Instance)) known.slice k =
          .ok (known.val[k.val]?,known.slice.set_opt k) := RustM3.update _ _
      simp only [alloc.vec.Vec.deref_mut,uncurry_apply_pair]
      rw [edit,bind_ok]
      cases known.val[k.val]? <;> exact again _
    exact again known
termination_by base.val + met.val.length - atRegion.val
decreasing_by exact decreases

end RustM4.Configured.Schedule
