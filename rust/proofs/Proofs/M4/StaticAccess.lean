import Relations.M4.StaticAccess
import Proofs.M4.PublishMembers

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {l : NSD.Located} {spell : Spell} {reader : Path} {rs : List Requirement}

theorem position {xs : Path} {owner : graph.Instance} {k : Nat}
    (loc : distance owner xs = some k) : xs[k]? = some (some owner) := by
  induction xs generalizing k with
  | nil => simp [distance] at loc
  | cons a xs ih =>
    by_cases same : a = some owner
    · simp [distance,same] at loc
      subst k
      simp [same]
    cases hit : distance owner xs <;> simp [distance,same,hit] at loc
    subst k
    exact ih hit

theorem mapped {d : Network} {p : graph.Property} {v : Published}
    (classified : Classified d p v) (agreement : declaredAt l = v.val.map (member spell))
    (same : Rebased (d.paths p.owner) reader l) : Mapped l spell reader v.val := by
  refine ⟨agreement,?_⟩
  intro r occurs
  have item := (classified.2 ⟨r.name,r.owner⟩ r.depth.val).mp
    (List.mem_map.mpr ⟨r,occurs,rfl⟩)
  exact same _ _ (position item.2)

private theorem located (l : NSD.Located) :
    KatLang.NavigationSourceDomain.Located.impossibleRequirement? l =
      (declaredAt l).find? fun r => (l.map[r.2]?.join).isNone := by
  cases h : l.prop <;>
    simp [KatLang.NavigationSourceDomain.Located.impossibleRequirement?,declaredAt,h]

private theorem find {rs : List Requirement} (l : NSD.Located) (spell : Spell) (reader : Path)
    (positions : ∀ r ∈ rs, l.map[r.depth.val]?.join = distance r.owner reader) :
    ((rs.map (member spell)).find? fun r => (l.map[r.2]?.join).isNone) =
      (rs.find? (outsideReader reader)).map (member spell) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have tail := ih (fun q h => positions q (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.find?_cons,List.find?_cons,tail]
    have eq := positions r (by simp)
    cases d : distance r.owner reader <;> simp [outsideReader,member,eq,d]

theorem Mapped.failure (h : Mapped l spell reader rs) :
    KatLang.NavigationSourceDomain.Located.impossibleRequirement? l =
      (rs.find? (outsideReader reader)).map (member spell) := by
  rw [located,h.names,find l spell reader h.offsets]

theorem Mapped.checked (h : Mapped l spell reader rs) (inner : NSD.Reader) :
    KatLang.NavigationSourceDomain.selectedRequirements inner l =
      rs.flatMap (charge inner spell reader) := by
  let bill := fun r : NSD.Pair =>
    match l.map[r.2]?.join with
    | some k => KatLang.NavigationSourceDomain.escaping inner r.1 k
    | none => []
  have eq : KatLang.NavigationSourceDomain.selectedRequirements inner l =
      (declaredAt l).flatMap bill := by
    cases selected : l.prop <;>
      simp [KatLang.NavigationSourceDomain.selectedRequirements,declaredAt,selected,bill]
    congr 1
  rw [eq,h.names,List.flatMap_map]
  have offsets := h.offsets
  clear h
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun q mem => offsets q (List.mem_cons_of_mem _ mem))
    rw [List.flatMap_cons,List.flatMap_cons,tail]
    have index := offsets r (by simp)
    cases loc : distance r.owner reader <;>
      simp [bill,member,index,loc,charge,KatLang.NavigationSourceDomain.escaping]

end RustM4.Access
