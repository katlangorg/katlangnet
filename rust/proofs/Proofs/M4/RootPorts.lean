import Proofs.M4.RootBody
import Proofs.M4.RowSource
import Proofs.M4.Network

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
  {map : overlay.Map} {id : graph.Instance} {a : graph.Algorithm} {f : Flow}
  {d : Network}

/-- The very row ports the collector used, in the order of the stored
bundle. Slot association is checked against the initial network, before
the transfer closure. -/
structure Visits (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (a : graph.Algorithm) (d : Network) : Prop where
  table : Rows.RowTable g id a d
  reads : ∃ v, g.rows.val[a.output.val]? = some v ∧
    List.Forall₂ (Scans g s facts map id) v.val d.rows

theorem ports (valid : Routed d) (input : Tables d f)
    (survey : Collected g s facts map id a f) : Visits g s facts map id a d := by
  obtain ⟨v,get,actual⟩ := survey.called
  rw [input.rows] at actual
  refine ⟨⟨by rw [← input.rows];exact survey.unique,v,get,actual.length_eq,?_⟩,v,get,actual⟩
  intro i lt
  have bound : i < d.rows.length := actual.length_eq ▸ lt
  let k := d.rows[i]
  have hit : k ∈ d.rows := List.getElem_mem bound
  obtain ⟨p,found,filter,reader⟩ := survey.attached k (by rw [input.rows]; exact hit)
  have read := List.getElem?_eq_getElem (valid.captured k hit)
  obtain ⟨_,atK,tag,back⟩ := input.address k _ read
  cases Option.some.inj (atK.symm.trans found)
  exact ⟨k,List.getElem?_eq_getElem bound,_,read,tag.symm.trans filter,by rw [← back];exact reader⟩

end RustM4.Access.Root
