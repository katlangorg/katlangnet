import Proofs.M4.AccessLineage
import Proofs.M4.RequestedClause

/-! A selected arm was already a registered arm when the source
scopes were built. Later levels are vacant on entry and cannot
account for the request. The pending item was present at acquisition. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

private theorem built_arm {s t : scope.Scopes} {g : graph.Graph} {i : graph.Instance}
    {l : scope.Level} {f k} (history : Access.Lineage s t g)
    (level : t.levels.val[i.val]? = some l) (arm : l.ingress = some (.Arm f k)) :
    ∃ b, s.levels.val[i.val]? = some b ∧ b.ingress = some (.Arm f k) := by
  have pos := congrArg (fun ls : List scope.Level => ls[i.val]?) history.placement
  simp only [List.getElem?_map,level,Option.map_some] at pos
  by_cases earlier : i.val < s.levels.val.length
  · rw [List.getElem?_append_left (by simpa using earlier),List.getElem?_map] at pos
    obtain ⟨prior,get,eq⟩ := Option.map_eq_some_iff.mp pos.symm
    exact ⟨prior,get,(congrArg scope.Level.ingress eq).trans arm⟩
  have bound := (List.getElem?_eq_some_iff.mp level).choose
  rw [history.length] at bound
  rw [List.getElem?_append_right (by simp; omega),List.length_map,
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),List.getElem_replicate] at pos
  have off : l.ingress = none := congrArg scope.Level.ingress (Option.some.inj pos)
  cases off.symm.trans arm

theorem request_source {t cap profile ops policy inputs a i r}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some .Admitted) (arm : EnteredArm a i r) :
    ∃ l start, acquire t a.document profile ops policy inputs = .ok l ∧
      scope.build l.program l.prelude l.root = .ok start ∧
      r.item ∈ l.modules.deferred.val ∧ r.item.body = i ∧
      ∃ b f k, start.levels.val[i.val]? = some b ∧ b.ingress = some (.Arm f k) := by
  have value := (requested_iff call).mpr ⟨verdict,arm⟩
  rw [requests] at value
  have found := Result.ok_injective value
  obtain ⟨l,start,acquired,built,history⟩ := Access.lineage call verdict
  obtain ⟨lev,f,k,_,level,_,entry,_⟩ := arm
  obtain ⟨b,read,ingress⟩ := built_arm history level entry
  obtain ⟨item,body⟩ := pending found
  refine ⟨l,start,acquired,built,?_,body,b,f,k,read,ingress⟩
  obtain ⟨_,_,u,_,_,_,_,load,pass,ok,pub,root,_⟩ := Access.source_entry call verdict
  have sameInput : u = l := Result.ok_injective (load.symm.trans acquired)
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have same : a.modules.deferred = l.modules.deferred := by
    rw [eq,(Route.retains pass).2.2.1,sameInput]
  rwa [same] at item

end RustM4.Clauses
