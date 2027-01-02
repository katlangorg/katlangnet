import Proofs.M4.SourceKeyFields
import Proofs.M4.MemberPublication
import Proofs.M4.SourceAcquiredSites

/-! No caller-supplied key capacity. The initial validation meter of
the source graph covers the member table and all counted vector items.
Use the same empty access vector as the production join. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel HostRules SourceAdmission SourceAdmission.SourceBranches
  SourceImage SourceImage.PropertyOwners Written.Keys RustM3.Projection

private theorem property_cost (xs : List graph.Member) :
    (xs.map (entryCost empty_access)).sum = 7 * xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have word : entryCost empty_access i = 7 := by
      have empty : empty_access.val = [] := rfl
      simp [entryCost,empty,metadata]
    simp only [List.map_cons,List.sum_cons,word,ih,List.length_cons]
    omega

private theorem charged {α : Type} {v : alloc.vec.Vec α}
    {xs : List (alloc.vec.Vec α)} (hit : v ∈ xs) :
    v.val.length ≤ (xs.map (fun x => x.val.length)).sum := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem hit
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

private theorem within (g : graph.Graph) (listed : Listed g) (once : Distinct g)
    (arms : SourceFields.Short g) (nodes : nodeUnits g ≤ 33554432)
    (links : linkUnits g ≤ 134217728) : Room g empty_access := by
  unfold nodeUnits at nodes
  unfold linkUnits at links
  have max : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  constructor
  · intro b hit
    have := SourceFields.declarations listed once b hit
    rw [property_cost]
    omega
  · intro b hit
    have := arms b hit
    omega
  · intro x hit
    have := charged hit
    omega
  intro x hit
  have := charged hit
  omega

theorem source_comparison_room (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy table a} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (run : with_modules t cap profile ops policy (some table) = .ok a)
    (admitAt : a.admission = some .Admitted)
    (eligible : Admissible a) : Room a.program empty_access := by
  obtain ⟨_,_,l,_,_,_,_,load,_,_,_,_,_,_,_,check⟩ := Access.source_entry run admitAt
  have stable := Access.Placement.published_fields run admitAt load
  have read := (Route.entry run legal).1
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (allocation_room read) fit)
  obtain ⟨_,_,_,slot,prior⟩ := one.recovery live fit legal read eligible.1.1 stage load
  dsimp only at prior
  obtain ⟨_,_,_,_,_,path,_⟩ := prior
  obtain ⟨_,_,_,validated⟩ := admitted_validation check
  obtain ⟨nodes,links⟩ := SourceMeter.admitted_size validated
  exact within _ (Access.Placement.published_owners run admitAt)
    (SourceFields.distinct load stable) (((SourceFields.loaded path).slot slot).stable stable)
    nodes links

end RustM4.Clauses
