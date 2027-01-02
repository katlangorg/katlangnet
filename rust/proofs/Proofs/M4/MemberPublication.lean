import Proofs.M4.ResolutionPlacement
import Proofs.M4.AcquiredPlacement

/-! Publication preserves the member owners and the empty table
of host contexts established during acquisition. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel SourceImage.PropertyOwners

theorem published_fields {text cap profile ops policy inputs a v l}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    (load : katlang_kernel.acquire text a.document profile ops policy inputs = .ok l) :
    Stable l.program a.program := by
  obtain ⟨_,_,_,b,_,_,_,read,pass,ok,_,_,_,_,_,check⟩ := source_entry call verdict
  cases Result.ok_injective (read.symm.trans load)
  have prior := checked pass ok
  have noLevels := (prior.listed (acquired load)).1
  obtain ⟨size,_,shape,_⟩ := admission_frame check
  have same : a.program.levels = b.program.levels := by
    apply alloc.vec.Vec.ext
    rw [noLevels]
    exact List.eq_nil_of_length_eq_zero (by rw [size,noLevels]; rfl)
  rw [same] at shape
  rw [shape]
  exact ⟨prior.members,prior.names,prior.levels,prior.fields⟩

theorem published_owners {text cap profile ops policy inputs a v}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) : Listed a.program := by
  obtain ⟨_,_,_,_,_,_,_,load,_⟩ := source_entry call verdict
  exact (published_fields call verdict load).listed (acquired load)

end RustM4.Access.Placement
