import Proofs.M4.MemberSource
import Proofs.M4.ResolutionPlacement

/-! Initial acquisition creates no host contexts. Source admission keeps
that table empty. The published graph retains owners even on refusal. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel SourceImage.PropertyOwners

variable {g h : graph.Graph}

theorem Stable.listed (s : Stable g h) (prior : Listed g) : Listed h := by
  refine ⟨by rw [s.levels,prior.1],?_⟩
  intro i a hit m mem
  have atSlot := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) s.fields
  simp only [List.getElem?_map,hit,Option.map_some] at atSlot
  obtain ⟨b,old,same⟩ := Option.map_eq_some_iff.mp atSlot.symm
  have eq := congrArg graph.Algorithm.properties same
  change b.properties = a.properties at eq
  rw [s.members]
  exact prior.2 i b old m (by rwa [eq])

theorem member_owner (prior : Listed g) (i : graph.Instance) a m v
    (hit : g.bodies.val[i.val]? = some a) (read : m ∈ a.properties.val)
    (get : g.members.val[m.val]? = some v) : v.owner = i := by
  obtain ⟨_,atKey,owner⟩ := prior.2 i a hit m read
  cases Option.some.inj (atKey.symm.trans get)
  exact owner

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
