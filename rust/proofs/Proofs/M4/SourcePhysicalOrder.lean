import Proofs.M4.SourceGatheredWalk

/-! A structural pass examines pending clauses too. Its depth witness
orders the physical children before their parent, independently of
the filtered declaration log used for member lookup. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph
open Admit.Walk (Finishes)

variable {g : graph.Graph} {d : Diagram} {r : Network}

private def Added (r : Network) (p : Part) : Prop :=
  ∀ xs, Finishes r xs → xs.Nodup → xs ⊆ r.nodes →
    ∃ ys, Finishes r ys ∧ ys.Nodup ∧ ys ⊆ r.nodes ∧ xs ⊆ ys ∧ p ∈ ys

private theorem append_children {arcs : List Arc}
    (add : ∀ e ∈ arcs, Added r e.part)
    {xs} (fin : Finishes r xs) (one : xs.Nodup) (within : xs ⊆ r.nodes) :
    ∃ ys, Finishes r ys ∧ ys.Nodup ∧ ys ⊆ r.nodes ∧ xs ⊆ ys ∧
      ∀ e ∈ arcs, e.part ∈ ys := by
  induction arcs generalizing xs with
  | nil => exact ⟨xs,fin,one,within,fun _ h => h,by simp⟩
  | cons e es ih =>
    obtain ⟨ys,made,unique,inside,more,hit⟩ := add e List.mem_cons_self xs fin one within
    obtain ⟨zs,ready,single,under,grow,all⟩ :=
      ih (fun a h => add a (List.mem_cons_of_mem _ h)) made unique inside
    refine ⟨zs,ready,single,under,fun _ h => grow (more h),?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|old
    · exact grow hit
    exact all a old

private theorem physical {p : Part} {n : Nat}
    (layout : Layout g .Evaluation d) (nodes : r.nodes = d.nodes)
    (edges : ∀ q ∈ r.nodes, Children g true q (r.children q) ∧
      (r.children q).Perm (d.edges q))
    (depth : Below d p n) (mem : p ∈ r.nodes) : Added r p := by
  induction depth with
  | @node p _ _ _ _ ih =>
    intro xs fin one within
    have children : ∀ e ∈ r.children p, Added r e.part := by
      intro e edge
      have step := (edges p mem).2.mem_iff.mp edge
      apply ih e step
      rw [nodes]
      exact layout.closed p (nodes ▸ mem) e step
    obtain ⟨ys,made,unique,inside,more,all⟩ := append_children children fin one within
    by_cases hit : p ∈ ys
    · exact ⟨ys,made,unique,inside,more,hit⟩
    refine ⟨ys ++ [p],.next made all,?_,?_,fun _ h => List.mem_append_left _ (more h),by simp⟩
    · refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
      intro a prev b last eq
      cases List.mem_singleton.mp last
      subst a
      exact hit prev
    intro a h
    rcases List.mem_append.mp h with old|last
    · exact inside old
    cases List.mem_singleton.mp last
    exact mem

theorem physical_order {i : graph.Node} (layout : Layout g .Evaluation d)
    (start : .Expr i ∈ d.nodes) (depth : Below d (.Expr i) 300)
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p)) :
    ∃ xs, Finishes r xs ∧ xs ⊆ r.nodes ∧ xs.length < Usize.max ∧
      ∀ q, Reached (selected g r) (.Expr i) q → q ∈ xs := by
  obtain ⟨xs,fin,one,within,_,first⟩ :=
    physical layout nodes edges depth (by rwa [nodes]) [] .start (by simp) (by simp)
  have size := one.length_le_of_subset within
  rw [nodes] at size
  have room := layout.capacity
  refine ⟨xs,fin,within,by omega,?_⟩
  intro q reach
  induction reach with
  | here => exact first
  | next _ step ih =>
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
    exact HostRules.finished_below fin _ ih e (List.mem_filter.mp edge).1

end RustM4.SourceAdmission
