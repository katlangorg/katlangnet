import Proofs.M4.SourceScheduleRows
import Proofs.M4.SourceScheduleFormation
import Proofs.M4.SourceScheduleSuccessors

/-! Address conditions for publication refer to the admitted graph
and the actual selection. No summary, member or rule lookup is
required for the old regions or the blocked regions of the order. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel

def Owner (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (m : overlay.Map) (c : signature.Selection) (base : Usize) (i : graph.Instance) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧
    (base.val < l.region.val → Lifting.blocked c l.region = false →
      ∃ v, f.summaries.val[i.val]? = some v ∧ NeededRow g f v ∧
        ListedOperands g ⟨s,f,m⟩ c.system i)

theorem owner_read {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
    {m : overlay.Map} {c : signature.Selection} {base : Usize} {i : graph.Instance}
    (table : Recoveries g f) (chains : Markers g f) (safe : Owner g s f m c base i) :
    Reads g s f m c base i := by
  obtain ⟨l,level,guard⟩ := safe
  refine ⟨l,by simp [scope.Scopes.level,fetch,level],?_⟩
  intro fresh free
  obtain ⟨v,read,needed,operands⟩ := guard fresh free
  obtain ⟨b,run⟩ := waits_read (c := c) (r := ⟨s,f,m⟩) table operands read
    (fun _ => formation_read read chains needed)
  exact ⟨b,v,run,Lookup.summary read⟩

def Addresses : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → RustM3.Projection.Eligible a →
    ∀ id, a.root = some id → ∀ h, admission.check_root a.program id = .ok (.Admitted,h) →
      a.deferred.undecided.val.length < a.scopes.regions.val.length →
      Intervals a.selection (alloc.vec.Vec.len a.deferred.undecided) a.scopes ∧
      Recoveries h a.facts ∧ Endpoints a.facts ∧ MarkerRows h a.facts ∧
      ∀ i ∈ a.selection.system.order.val,
        Owner h a.scopes a.facts a.map a.selection (alloc.vec.Vec.len a.deferred.undecided) i

theorem tables (storage : Addresses) : Tables := by
  intro l input a pass yes i atRoot h admitted fresh
  obtain ⟨intervals,recoveries,ends,rows,owners⟩ :=
    storage l input a pass yes i atRoot h admitted fresh
  exact ⟨intervals,fun j inside => owner_read recoveries (markers ends rows) (owners j inside)⟩

theorem publication_of_addresses (root : Checks) (storage : Addresses) : Publication :=
  publication_of_tables root (tables storage)

end RustM4.Configured.Schedule
