import Proofs.M4.DiscoverCount

/-! Transfer a count across an extension of the stored graph.
This permits counting the source before installation of the prelude,
and before interning the resource table. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership Configured.Absent

variable {g h : graph.Graph} {r : Record} {root : graph.Instance} {limit : Nat}

private theorem addresses_kept (stay : Preserved g h) (t : graph.Term)
    {es : List Ownership.Address} (read : children g t = some es) :
    children h t = some es := by
  have keep := stay.retains
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,atRow,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,keep.rows _ _ atRow,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,atRow,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,keep.rows _ _ atRow,rfl⟩
  case Comparison =>
    obtain ⟨_,atList,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,keep.links _ _ atList,rfl⟩
  all_goals exact read

private theorem body_kept (stay : Preserved g h) (safe : Readable g)
    {a : graph.Algorithm} (mem : a ∈ g.bodies.val) : contents h a = contents g a := by
  have keep := stay.retains
  have rowsAt (id : graph.Rows) (inside : id.val < g.rows.val.length) :
      rowJobs h id = rowJobs g id := by
    obtain ⟨_,get⟩ := element inside
    simp [rowJobs,get,keep.rows _ _ get]
  have propertiesAt : a.properties.val.map (propJob h) = a.properties.val.map (propJob g) := by
    apply List.map_congr_left
    intro m hit
    obtain ⟨_,get⟩ := element (safe.properties _ mem m hit)
    simp [propJob,get,keep.members _ _ get]
  simp only [contents,rowsAt _ (safe.opens _ mem),propertiesAt,rowsAt _ (safe.outputs _ mem)]

theorem Written.kept (stay : Preserved g h) (safe : Readable g) (item : Written g r) :
    Written h r := by
  cases item with
  | body read =>
    rw [← body_kept stay safe (List.mem_of_getElem? read)]
    exact .body (stay.2.2.1 _ _ read)
  | row read order => exact .row (stay.1 _ _ read) (addresses_kept stay _ order)

theorem Covered.kept (stay : Preserved g h) (safe : Readable g) (count : Covered g root limit) :
    Covered h root limit := by
  obtain ⟨rs,rest,written,balance,slots⟩ := count
  exact ⟨rs,rest,fun r hit => (written r hit).kept stay safe,balance,slots⟩

end RustM4.SourceImage.Discovery
