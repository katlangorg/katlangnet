import Relations.M4.ScanSpace
import Proofs.M4.HostEdges

/-! Every algorithm reached from a child edge was one of the
original submitted bodies. A host cannot reach a synthetic parent
view as a body by forging a forward handle. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2 ParentGraph

variable {g : graph.Graph} {n : Nat}

private theorem properties {ids xs} (t : Tables g n)
    (edges : List.Forall₂ (memberEdge g) ids xs) :
    ∀ x ∈ xs, Submitted n x.part := by
  induction edges with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨v,a,read,_,rfl⟩ := h
    intro x hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact t.members _ (List.mem_of_getElem? read)
    exact ih x later

private theorem from_payload (t : Tables g n) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    ∀ x ∈ payload a, Submitted n x.part := by
  intro x hit
  cases shape : a.kind with
  | Family =>
    simp only [payload,shape,arms,List.mem_flatMap] at hit
    obtain ⟨arm,inside,which⟩ := hit
    rcases List.mem_cons.mp which with rfl|last
    · trivial
    cases List.mem_singleton.mp last
    exact ((t.entries _ mem).2.2.2.2.2 _ inside).1
  | Alias _ _ _ =>
    simp only [payload,shape,List.mem_singleton] at hit
    subst x
    trivial
  | _ =>
    simp [payload,shape] at hit
    rcases hit with rfl|rfl <;> trivial

private theorem of_body {a ids} (t : Tables g n) (mem : a ∈ g.bodies.val)
    (edges : List.Forall₂ (memberEdge g) a.properties.val ids) :
    ∀ x ∈ bodyEdges a ids false, Submitted n x.part := by
  intro x h
  simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,List.mem_append,contents,List.mem_cons] at h
  rcases h with parent|rfl|property|rest
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp parent
    trivial
  · trivial
  · exact properties t edges _ property
  exact from_payload t mem _ rest

private theorem term (t : Tables g n) (xs : List Ownership.Address)
    {e : graph.Expression} (mem : e ∈ g.nodes.val) :
    ∀ x ∈ termEdges e.term xs, Submitted n x.part := by
  intro x h
  have addr := t.terms _ mem
  cases shape : e.term <;>
    simp [Host.Bounds.Term,shape,termEdges] at h addr <;>
    solve
    | subst x; exact addr
    | subst x; trivial
    | rcases h with rfl|rfl <;> trivial
    | rcases h with rfl|rfl|⟨_,_,rfl⟩ <;> trivial
    | obtain ⟨_,_,rfl⟩ := h; trivial

theorem submitted {p xs} (t : Tables g n) (read : Children g false p xs) :
    ∀ x ∈ xs, Submitted n x.part := by
  cases read with
  | body get edges => exact of_body t (List.mem_of_getElem? get) edges
  | level _ get edges => exact fun x h => of_body t (List.mem_of_getElem? get) edges x (level_subset h)
  | @expr _ _ ys get => exact term t ys (List.mem_of_getElem? get)
  | rows | patterns =>
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    trivial
  | head =>
    intro x h
    cases List.mem_singleton.mp h
    trivial

end RustM4.Host.Storage
