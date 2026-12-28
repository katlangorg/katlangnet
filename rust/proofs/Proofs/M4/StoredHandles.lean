import Proofs.M4.PrivateViews
import Proofs.M4.PublicChildren
import Proofs.M4.ParentGraph

/-! Reordering the edges moves just the parent. Submitted body
handles and parent views use disjoint storage throughout a tour. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2 ParentGraph

variable {g : graph.Graph} {n : Nat}

private theorem level_handle {k : graph.Parent} {i} (unique : PrivateViews g n)
    (read : Admit.Walk.stored g (.Level k) = some i) :
    i.val = n + k.val := by
  obtain ⟨l,get,rfl⟩ := Option.map_eq_some_iff.mp read
  exact (unique _ _ get).1

theorem distinct_handles (unique : PrivateViews g n) (p q : Part) (a : Submitted n p)
    (b : Submitted n q) (i : graph.Instance) (x : Admit.Walk.stored g p = some i)
    (y : Admit.Walk.stored g q = some i) :
    p = q := by
  cases p <;> try cases x
  all_goals cases q <;> try cases y
  all_goals first
    | rfl
    | (have left := level_handle unique x
       have right := level_handle unique y
       exact congrArg preflight.Part.Level (eqval.mpr (by omega)))
    | (have left := level_handle unique x
       simp only [Submitted] at b
       omega)
    | (have right := level_handle unique y
       simp only [Submitted] at a
       omega)

theorem parent_last {p xs} (read : Children g false p xs) :
    ∃ ys, Children g true p ys ∧ ys.Perm xs := by
  cases read with
  | body get props size =>
    refine ⟨_,.body get props size,?_⟩
    simp only [bodyEdges,Bool.false_eq_true,↓reduceIte]
    exact List.perm_append_comm
  | level atLevel get props size =>
    refine ⟨_,.level atLevel get props size,?_⟩
    simp only [levelEdges,Bool.false_eq_true,↓reduceIte]
    exact List.perm_append_comm
  | expr get ok => exact ⟨_,.expr get ok,.refl _⟩
  | rows get => exact ⟨_,.rows get,.refl _⟩
  | patterns get => exact ⟨_,.patterns get,.refl _⟩
  | head => exact ⟨_,.head,.refl _⟩

theorem public_handle {r : Network} {root p : Part} (t : Tables g n)
    (spec : Describes g r) (first : Submitted n root) (inside : root ∈ r.nodes)
    (reach : Reached r root p) : Submitted n p := by
  cases reach with
  | here => exact first
  | next prior link =>
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp link
    exact submitted t (spec.read _ (prior.inside spec inside)) _ mem

end RustM4.Host.Storage
