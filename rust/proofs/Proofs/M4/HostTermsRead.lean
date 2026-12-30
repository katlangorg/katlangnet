import Proofs.M4.HostReach

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

theorem Traversable.atom_edges (t : Traversable g n) (term : graph.Term) (h : Bounds.Term g n term) :
    ∃ atoms, Ownership.children g term = some atoms ∧ Linked g (termEdges term atoms) := by
  have capacity := RustM2.room
  cases term
  case Comparison i k =>
    obtain ⟨node,list⟩ := h
    have read := List.getElem?_eq_getElem list
    have mem := List.mem_of_getElem? read
    have limit := t.room.links _ mem
    simp only [Ownership.children,read,Option.map_some,Option.some.injEq,exists_eq_left']
    constructor
    · simp [termEdges]
      omega
    simp [termEdges,rowEdge,bare,InRange,Ownership.tagged,node]
    exact t.chains _ mem
  case Dot a m l args b =>
    obtain ⟨head,_,fall,valid⟩ := h
    cases args with
    | none =>
      exact ⟨_,rfl,by simp [termEdges];omega,by simp [termEdges,rowEdge,bare,InRange,head,fall]⟩
    | some r =>
      have within := valid r rfl
      have read := List.getElem?_eq_getElem within
      simp only [Ownership.children,read,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨by simp [termEdges];omega,by simp [termEdges,rowEdge,bare,InRange,head,fall,within]⟩
  case Capture r | List r =>
    have inside : r.val < g.rows.val.length := h
    have read := List.getElem?_eq_getElem inside
    simp only [Ownership.children,read,Option.map_some,Option.some.injEq,exists_eq_left']
    exact ⟨by simp [termEdges];omega,by simp [termEdges,bare,InRange,inside]⟩
  case Call i r | Select i r =>
    obtain ⟨node,rows⟩ := h
    have read := List.getElem?_eq_getElem rows
    simp only [Ownership.children,read,Option.map_some,Option.some.injEq,exists_eq_left']
    exact ⟨by simp [termEdges];omega,by simp [termEdges,bare,rowEdge,InRange,node,rows]⟩
  case Block i =>
    have inside := lt_of_lt_of_le (show i.val < n from h) t.bodies
    exact ⟨_,rfl,by simp [termEdges];omega,by simp [termEdges,bare,InRange,inside]⟩
  case Grace | Hole => cases h
  all_goals
    refine ⟨_,rfl,?_,?_⟩
  all_goals simp [Bounds.Term,termEdges,Ownership.tagged,rowEdge,bare,InRange] at h ⊢
  all_goals first | exact h | omega

theorem Addressed.atom_edges (t : Addressed g n) (term : graph.Term) (h : Bounds.Term g n term) :
    ∃ atoms, Ownership.children g term = some atoms ∧ Linked g (termEdges term atoms) :=
  t.traversable.atom_edges term h

theorem atom_edges (t : Tables g n) (term : graph.Term) (h : Bounds.Term g n term) :
    ∃ atoms, Ownership.children g term = some atoms ∧ Linked g (termEdges term atoms) :=
  t.addressed.atom_edges term h

theorem Traversable.source_edges (t : Traversable g n) {e} (valid : TermAddress g n e) :
    ∃ atoms, Ownership.children g e = some atoms ∧ Linked g (termEdges e atoms) := by
  have capacity := RustM2.room
  cases valid with
  | ordinary bound => exact t.atom_edges _ bound
  | grace bound =>
    exact ⟨_,rfl,by simp [termEdges]; omega,
      by simp [termEdges,Ownership.tagged,rowEdge,bare,InRange,bound]⟩
  | hole => exact ⟨_,rfl,by simp [termEdges],by simp [termEdges]⟩

theorem Addressed.source_edges (t : Addressed g n) {e} (valid : TermAddress g n e) :
    ∃ atoms, Ownership.children g e = some atoms ∧ Linked g (termEdges e atoms) :=
  t.traversable.source_edges valid

theorem Traversable.terms (t : Traversable g n) {i : graph.Node} (inside : i.val < g.nodes.val.length) :
    ∃ xs, Children g false (.Expr i) xs ∧ Linked g xs := by
  have read := List.getElem?_eq_getElem inside
  rcases t.termsAt _ (List.mem_of_getElem? read) with valid|⟨_,leaf⟩
  · obtain ⟨atoms,get,ok⟩ := t.source_edges valid
    exact ⟨_,.expr read get,ok⟩
  refine ⟨_,.expr read (xs := []) ?_,?_⟩
  · rw [leaf];rfl
  rw [leaf]
  exact ⟨by simp [termEdges],by simp [termEdges]⟩

theorem Addressed.terms (t : Addressed g n) {i : graph.Node} (inside : i.val < g.nodes.val.length) :
    ∃ xs, Children g false (.Expr i) xs ∧ Linked g xs :=
  t.traversable.terms inside

theorem terms (t : Tables g n) {i : graph.Node} (inside : i.val < g.nodes.val.length) :
    ∃ xs, Children g false (.Expr i) xs ∧ Linked g xs :=
  t.addressed.terms inside

end RustM4.Host.Storage
