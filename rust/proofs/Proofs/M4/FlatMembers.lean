import Relations.M4.DeclarationOrder
import Proofs.M4.Record

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network}

theorem reads {ids : List graph.Member} {ms : List Arc}
    (record : List.Forall₂ (memberEdge g) ids ms) :
    List.Forall₂ (Duplicate.Reads g) ids (ids.filterMap (site g)) := by
  induction record with
  | nil => exact .nil
  | @cons i e is es read _ ih =>
    obtain ⟨a,_,get,_⟩ := read
    have head : site g i = some ⟨i,a.name⟩ := by simp [site,get]
    simp only [List.filterMap_cons,head]
    exact .cons ⟨rfl,a,get,rfl⟩ ih

theorem bounded_id {p : Part} {i : graph.Instance} (table : Table g d)
    (here : p ∈ d.nodes) (hit : stored g p = some i) :
    i.val < g.bodies.val.length := by
  have edges := table.read _ here
  generalize d.children p = cs at edges
  cases edges with
  | body read =>
    cases Option.some.inj hit
    exact (List.getElem?_eq_some_iff.mp read).choose
  | level level read =>
    simp [stored,level] at hit
    subst i
    exact (List.getElem?_eq_some_iff.mp read).choose
  | expr | rows | head | patterns => simp [stored] at hit

def index (g : graph.Graph) (p : Part) := (stored g p).map (·.val)

theorem index_bound {xs : List Part} (table : Table g d) (inside : xs ⊆ d.nodes) :
    xs.filterMap (index g) ⊆ List.range g.bodies.val.length := by
  intro i hit
  obtain ⟨p,h,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨j,atP,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact List.mem_range.mpr (bounded_id table (inside h) atP)

theorem distinct {xs : List Part} (table : Table g d) (one : xs.Nodup) (inside : xs ⊆ d.nodes) :
    (xs.filterMap (index g)).Nodup := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨new,prior⟩ := List.nodup_cons.mp one
    obtain ⟨mem,sub⟩ := List.cons_subset.mp inside
    cases head : index g p with
    | none => simpa [head] using ih prior sub
    | some i =>
      simp only [List.filterMap_cons,head,List.nodup_cons]
      refine ⟨?_,ih prior sub⟩
      intro seen
      obtain ⟨q,h,get⟩ := List.mem_filterMap.mp seen
      obtain ⟨a,same,rfl⟩ := Option.map_eq_some_iff.mp head
      obtain ⟨b,eq,id⟩ := Option.map_eq_some_iff.mp get
      cases eqval.mpr id
      exact new ((table.distinct p mem q (sub h) _ same eq).symm ▸ h)

end RustM4.Admit.Walk
