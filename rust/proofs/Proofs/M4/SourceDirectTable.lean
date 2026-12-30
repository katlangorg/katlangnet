import Proofs.M4.SourceStopTable

/-! When no body is pending, the validation table can use the actual
postorder as its domain. No address outside the returned scan is
required to satisfy the height bound. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {i : graph.Node} {r : Network} {d : Diagram}

private theorem stored_unique (empty : g.levels.val = []) {p : Part} {j}
    (read : stored g p = some j) : p = .Body j := by
  cases p <;> simp [stored,empty] at read
  subst j
  rfl

private theorem enabled {p : Part} {arcs}
    (direct : ∀ a ∈ g.bodies.val, a.pending = false)
    (read : Children g true p arcs) : available g p := by
  cases read with
  | body get => simp [available,get,direct _ (List.mem_of_getElem? get)]
  | level | expr | rows | head | patterns => rfl

theorem direct_table {s : admission.order.Order}
    (empty : g.levels.val = []) (direct : ∀ a ∈ g.bodies.val, a.pending = false)
    (layout : Layout g .Evaluation d) (depth : Below d (.Expr i) 300)
    (active : Active g i (selected g r)) (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p))
    (seq : Sequence g (selected g r) (.Expr i) s)
    (room : 2 * s.after.val.length + 2 ≤ Usize.max) (volume : total g ≤ Usize.max) :
    Table g ⟨s.after.val,r.children⟩ ∧ preflight.Part.Expr i ∈ s.after.val := by
  obtain ⟨xs,tour,_,_⟩ := seq.visit
  have reached (p) : p ∈ s.after.val ↔ Reached (selected g r) (.Expr i) p :=
    (seq.same _ tour).mem_iff.symm.trans (tour.exact p)
  have inside (p) (mem : p ∈ s.after.val) : p ∈ r.nodes :=
    (List.mem_filter.mp (Labels.included active tour ((seq.same _ tour).mem_iff.mpr mem))).1
  have prior (p) (mem : p ∈ s.after.val) : p ∈ d.nodes := nodes ▸ inside p mem
  refine ⟨⟨⟨room,volume⟩,direct,?_,fun p hp => (edges p (inside _ hp)).1,?_,?_,?_,
    d,layout,?_⟩,(reached _).mpr .here⟩
  · intro k l get
    simp [empty] at get
  · intro p hp e he
    have old := (edges p (inside _ hp)).2.mem_iff.mp he
    have mem : e.part ∈ r.nodes := by rw [nodes]; exact layout.closed p (prior _ hp) e old
    have kept : e ∈ (selected g r).children p :=
      List.mem_filter.mpr ⟨he,enabled direct (edges _ mem).1⟩
    exact (reached _).mpr (.next ((reached p).mp hp) (List.mem_map_of_mem kept))
  · intro p hp
    exact (edges _ (inside _ hp)).2.length_eq.le.trans (layout.bounded p (prior _ hp))
  · intro p _ q _ j x y
    exact (stored_unique empty x).trans (stored_unique empty y).symm
  intro p hp
  refine ⟨prior p hp,?_,(edges p (inside _ hp)).2⟩
  have path := (reached _).mp hp
  clear hp
  induction path with
  | here => exact depth
  | @next q _ hit step ih =>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
    have edge := (List.mem_filter.mp he).1
    have mem := (edges q (inside q ((reached q).mpr hit))).2.mem_iff.mp edge
    exact (ih.drop mem).2.raise (Nat.sub_le ..)

end RustM4.SourceAdmission
