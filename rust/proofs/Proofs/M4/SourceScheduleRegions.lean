import Proofs.M4.SourceScheduleRefusals

/-! The two vectors do not start at the same offset. A row is
appended to the old table for every new flag. Existing rows remain
outside the interval in which the subsequent loop can append owners. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2

def Sizes (c : signature.Selection) (base : Usize) (known : Vec (Vec graph.Instance))
    (bound : Nat) : Prop :=
  ∀ j : Usize, base.val < j.val → Lifting.blocked c j = false →
    ∀ v, known.val[j.val - 1]? = some v → v.val.length ≤ bound

def Intervals (c : signature.Selection) (base : Usize) (s : scope.Scopes) : Prop :=
  ∀ j : Usize, base.val < j.val → j.val ≤ s.regions.val.length → Refusals c j

private theorem next_size {c : signature.Selection} {base j : Usize}
    {known after : Vec (Vec graph.Instance)} {v : Vec graph.Instance}
    (empty : Sizes c base known 0) (pos : j.val = known.val.length + 1)
    (fresh : Lifting.blocked c j = false → v.val = [])
    (push : after.val = known.val ++ [v]) : Sizes c base after 0 := by
  intro i lt yes xs read
  rw [push] at read
  by_cases old : i.val - 1 < known.val.length
  · rw [List.getElem?_append_left old] at read
    exact empty i lt yes xs read
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  simp only [List.length_append,List.length_singleton] at inside
  have same : i = j := UScalar.eq_of_val_eq (by omega)
  subst i
  simp [pos] at read
  subst xs
  simp [fresh yes]

theorem new_regions {s : scope.Scopes} {c : signature.Selection} {base : Usize}
    (intervals : Intervals c base s) (known : Vec (Vec graph.Instance)) (met : Vec Bool)
    (empty : Sizes c base known 0) (count : base.val + met.val.length = known.val.length) :
    ∃ ys flags, materialization.undecided.record_loop0 s c known met =
      .ok (s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,
        s.captures,s.inferred,s.excluded,s.indexed,s.module_reads,ys,flags) ∧
      Sizes c base ys 0 ∧ base.val + flags.val.length ≤ Usize.max := by
  rw [materialization.undecided.record_loop0]
  by_cases lt : known.val.length < s.regions.val.length
  · have less : alloc.vec.Vec.len known < alloc.vec.Vec.len s.regions := by simpa using lt
    have room := lt.trans_le s.regions.property
    let j := core.num.Usize.saturating_add (alloc.vec.Vec.len known) 1#usize
    have pos : j.val = known.val.length + 1 := by
      unfold j
      rw [RustM3.add_val _ _ (by simpa using room)]
      rfl
    obtain ⟨v,got,clear⟩ := refused_total (intervals j (by omega) (by omega))
    obtain ⟨flags,added,mark⟩ := RustM2.push met false (by omega)
    obtain ⟨after,pushed,add⟩ := RustM2.push known v room
    have grow : after.val.length = known.val.length + 1 := by simp [add]
    have balanced : base.val + flags.val.length = after.val.length := by
      simp only [mark,List.length_append,List.length_singleton]; omega
    rw [ite_eq_left less,added,bind_ok]
    simp only [lift,bind_ok]
    rw [got,bind_ok,pushed,bind_ok]
    exact new_regions intervals after flags (next_size empty pos clear add) balanced
  have stop : ¬alloc.vec.Vec.len known < alloc.vec.Vec.len s.regions := by simpa using lt
  exact ⟨known,met,by rw [ite_eq_right stop],empty,count.trans_le known.property⟩
termination_by s.regions.val.length - known.val.length
decreasing_by omega

end RustM4.Configured.Schedule
