import Proofs.M4.HostContents
import Proofs.M4.HostTermsRead

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

theorem Traversable.algorithm (t : Traversable g n) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    ∃ ms, List.Forall₂ (memberEdge g) a.properties.val ms ∧
      (contents a ms).length ≤ Usize.max ∧ Linked g (bodyEdges a ms false) := by
  obtain ⟨ms,rel,valid⟩ := t.declarations _ (t.properties a mem)
  have size := rel.length_eq
  have space := t.room.arms _ mem
  have payload := small_payload a
  obtain ⟨count,all⟩ := t.parent_inside mem
  refine ⟨ms,rel,?_,?_,?_⟩
  · simp only [contents,List.length_append,List.length_cons]
    omega
  · simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,contents,List.length_append,List.length_cons]
    omega
  intro e hit
  rw [bodyEdges,ite_eq_right (by decide),List.mem_append] at hit
  rcases hit with up|own
  · exact all _ up
  rw [contents,List.mem_cons,List.mem_append] at own
  rcases own with rfl|property|rest
  · exact (t.entries a mem).1
  · exact valid _ property
  exact t.payload_inside mem _ rest

theorem Addressed.algorithm (t : Addressed g n) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    ∃ ms, List.Forall₂ (memberEdge g) a.properties.val ms ∧
      (contents a ms).length ≤ Usize.max ∧ Linked g (bodyEdges a ms false) :=
  t.traversable.algorithm mem

theorem algorithm (t : Tables g n) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    ∃ ms, List.Forall₂ (memberEdge g) a.properties.val ms ∧
      (contents a ms).length ≤ Usize.max ∧ Linked g (bodyEdges a ms false) :=
  t.addressed.algorithm mem

theorem level_subset {a : graph.Algorithm} {ms : List Arc} :
    levelEdges a ms false ⊆ bodyEdges a ms false := by
  intro e mem
  simp only [levelEdges,bodyEdges,Bool.false_eq_true,↓reduceIte,List.mem_append,
    levelContents,contents,List.mem_cons] at mem ⊢
  exact mem.imp_right (fun h => h.imp_right Or.inl)

theorem Traversable.edges (t : Traversable g n) (h : InRange g p) :
    ∃ xs, Children g false p xs ∧ Linked g xs := by
  cases p with
  | Body i =>
    have stored := List.getElem?_eq_getElem (show i.val < g.bodies.val.length from h)
    obtain ⟨_,rel,small,linked⟩ := t.algorithm (List.mem_of_getElem? stored)
    exact ⟨_,.body stored rel small,linked⟩
  | Level i =>
    have level := List.getElem?_eq_getElem (show i.val < g.levels.val.length from h)
    have stored := List.getElem?_eq_getElem (t.levels _ (List.mem_of_getElem? level))
    obtain ⟨ms,rel,small,size,linked⟩ := t.algorithm (List.mem_of_getElem? stored)
    refine ⟨_,.level level stored rel ?_,?_,fun e mem => linked e (level_subset mem)⟩
    · simp only [contents,levelContents,List.length_cons,List.length_append] at small ⊢
      omega
    simp only [levelEdges,bodyEdges,Bool.false_eq_true,↓reduceIte,contents,levelContents,
      List.length_append,List.length_cons] at size ⊢
    omega
  | Expr i => exact t.terms h
  | Rows i b => exact t.row b h
  | Head i =>
    have := RustM2.room
    exact ⟨_,.head,by simp;omega,by simpa [bare,InRange] using h⟩
  | Patterns i => exact t.patterns h

theorem Addressed.edges (t : Addressed g n) (h : InRange g p) :
    ∃ xs, Children g false p xs ∧ Linked g xs :=
  t.traversable.edges h

theorem edges (t : Tables g n) (h : InRange g p) :
    ∃ xs, Children g false p xs ∧ Linked g xs :=
  t.addressed.edges h

end RustM4.Host.Storage
