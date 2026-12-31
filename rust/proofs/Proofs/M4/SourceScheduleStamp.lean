import Proofs.M4.SourceScheduleIdentify

/-! None of the storage bounds used at the root depends on the
particular identity assigned to a body. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Host.Storage Access.Placement

variable {g h : graph.Graph}

theorem Arena.identified (ok : Arena g) {d s access out}
    (call : materialization.Deferred.identify d g s access = .ok (out,h)) :
    Arena h := by
  have stamp := identity_stamp call
  have length := stamp.stable.fixed.length
  have slots := identity_storage call
  simp only [storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,rows,patterns,links⟩ := slots
  have frame : h = {g with bodies := h.bodies, next_identity := h.next_identity} := by
    have same : h = ⟨h.levels,h.next_identity,h.names,h.nodes,h.rows,h.links,
        h.patterns,h.bodies,h.members⟩ := rfl
    conv =>
      lhs
      rw [same]
    rw [stamp.levels,stamp.names,←nodes,←rows,←links,←patterns,stamp.members]
  let k := {g with bodies := h.bodies, next_identity := h.next_identity}
  rw [frame]
  refine ⟨?_,ok.lists,ok.chains,?_,?_,ok.rows,ok.operands,?_⟩
  · have size := ok.size
    simp only [cells,length] at size ⊢
    exact size
  · intro a hit
    have mem : unstamped a ∈ h.bodies.val.map unstamped := List.mem_map_of_mem hit
    rw [stamp.fields] at mem
    obtain ⟨b,inside,eq⟩ := List.mem_map.mp mem
    have safe : Host.Bounds.Body g g.bodies.val.length (unstamped b) := ok.bodies b inside
    rw [eq] at safe
    change Host.Bounds.Body k h.bodies.val.length a
    rw [length]
    exact safe
  · intro e hit
    change TermAddress k h.bodies.val.length e.term
    rw [length]
    have term := ok.terms e hit
    generalize e.term = t at term ⊢
    cases term with
    | grace inside => exact .grace inside
    | hole => exact .hole
    | ordinary valid =>
      apply TermAddress.ordinary
      cases t <;> exact valid
  intro ps hit p present
  have valid := ok.patterns ps hit p present
  unfold Host.Bounds.Pattern at valid ⊢
  cases shape : p.kind <;> rw [shape] at valid <;> exact valid

end RustM4.Configured.Schedule
