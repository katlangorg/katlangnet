import Proofs.M4.SourceScheduleVisits
import Proofs.M4.SourceSchedulePublish

/-! Compose the initial region and ordinal bounds with both traversals
on the admitted graph. Storage for the flags comes from the scope
table. Storage for undisputed owners comes from the order itself. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2

theorem save_regions (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (m : overlay.Map) (c : signature.Selection) (known : Vec (Vec graph.Instance))
    (bounds : Intervals c (alloc.vec.Vec.len known) s)
    (read : ∀ i ∈ c.system.order.val, Reads g s f m c (alloc.vec.Vec.len known) i) :
    ∃ ys, materialization.undecided.record g ⟨s,f,m⟩ c known = .ok ys := by
  let base := alloc.vec.Vec.len known
  have empty : Sizes c base known 0 := by
    intro j lt _ _ got
    have low := (List.getElem?_eq_some_iff.mp got).choose
    change known.val.length < j.val at lt
    omega
  obtain ⟨table,met,init,free,room⟩ :=
    new_regions bounds known (alloc.vec.Vec.new Bool) empty (by simp)
  rw [materialization.undecided.record,init,bind_ok]
  simp only [uncurry_apply_pair,alloc.vec.Vec.is_empty,bind_ok]
  split
  · exact ⟨_,rfl⟩
  have all : Rest ⟨alloc.vec.Vec.deref c.system.order,0⟩ c.system.order.val := by simp [Rest]
  obtain ⟨rows,flags,run,same⟩ := visits_total (met := met) all read free
    (by simp)
  rw [←same] at room
  obtain ⟨ys,final⟩ := finish_regions_total c rows base flags base (le_refl _) room
  simp only [core.slice.Slice.iter,bind_ok]
  unfold visits at run
  rw [run,bind_ok]
  exact ⟨ys,final⟩

def Tables : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → RustM3.Projection.Eligible a →
    ∀ id, a.root = some id → ∀ h, admission.check_root a.program id = .ok (.Admitted,h) →
      a.deferred.undecided.val.length < a.scopes.regions.val.length →
      Intervals a.selection (alloc.vec.Vec.len a.deferred.undecided) a.scopes ∧
      ∀ i ∈ a.selection.system.order.val,
        Reads h a.scopes a.facts a.map a.selection (alloc.vec.Vec.len a.deferred.undecided) i

theorem publication_of_tables (root : Checks) (storage : Tables) : Publication := by
  apply publication root
  intro l input a pass yes i atRoot h admitted fresh
  obtain ⟨intervals,read⟩ := storage l input a pass yes i atRoot h admitted fresh
  exact save_regions _ _ _ _ _ _ intervals read

end RustM4.Configured.Schedule
