import Proofs.M4.HostLayout
import Proofs.M4.StoredHandles
import Proofs.M4.CoherentStorage

/-! Build the declaration graph from the already inspected graph.
Filtering by reachability justifies both the public handle range and
termination of each receiver chase. No walk or ordering is assumed. -/

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2 ParentGraph

variable {g : graph.Graph} {n : Nat}

/-- Repeated handles in an indexing table cannot inflate the space
charged to a declaration tour. Retain one copy per reached part. -/
theorem unique_parts (xs : List Part) :
    ∃ ys : List Part, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ p, p ∈ ys ↔ p ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[],.nil,le_rfl,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,one,le,all⟩ := ih
    by_cases hit : x ∈ ys
    · refine ⟨ys,one,by simp;omega,?_⟩
      intro p
      rw [List.mem_cons,←all]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ hit) id⟩
    exact ⟨x::ys,List.nodup_cons.mpr ⟨hit,one⟩,by simpa using le,fun p => by simp [all]⟩

theorem orient {d : Diagram} {r : Network} {root : Part}
    (t : Tables g n) (layout : Layout g .Evaluation d) (spec : Describes g r)
    (start : root ∈ d.nodes) (nodes : r.nodes = d.nodes) (edges : r.children = d.edges)
    (below : Below d root 300) (first : Submitted n root)
    (views : PrivateViews g n) (cost : 2 * r.nodes.length + 2 ≤ Usize.max)
    (volume : Admit.Walk.total g ≤ Usize.max) :
    ∃ b : Network, Admit.Walk.Table g b ∧ root ∈ b.nodes ∧ b.nodes.Nodup ∧
      ∀ p, p ∈ b.nodes ↔ Reached r root p := by
  classical
  have inside : root ∈ r.nodes := by rw [nodes];exact start
  obtain ⟨xs,one,fewer,same⟩ :=
    unique_parts (r.nodes.filter (fun x => decide (Reached r root x)))
  have mem (p) : p ∈ xs ↔ Reached r root p := by
    simp only [same,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hit => ⟨hit.inside spec inside,hit⟩⟩
  have casesAt (p) : ∃ cs, p ∈ xs → Children g true p cs ∧ cs.Perm (r.children p) := by
    by_cases ok : p ∈ xs
    · obtain ⟨cs,valid⟩ := parent_last (spec.read _ (((mem p).mp ok).inside spec inside))
      exact ⟨cs,fun _ => valid⟩
    exact ⟨[],fun h => (ok h).elim⟩
  choose arcs atPart using casesAt
  have reached {p} (hit : p ∈ xs) := (mem p).mp hit
  have prior {p} (hit : p ∈ xs) := (reached hit).inside spec inside
  refine ⟨⟨xs,arcs⟩,⟨⟨?_,volume⟩,t.stored.direct,
    fun k l get => (views k l get).2,fun p h => (atPart p h).1,
    ?_,?_,?_,d,layout,?_⟩,(mem _).mpr .here,one,mem⟩
  · have size : xs.length ≤ r.nodes.length := fewer.trans (List.length_filter_le _ _)
    change 2 * xs.length + 2 ≤ _
    omega
  · intro p h e edge
    have old := (atPart p h).2.mem_iff.mp edge
    exact (mem _).mpr (.next (reached h) (List.mem_map.mpr ⟨e,old,rfl⟩))
  · intro p h
    exact (atPart p h).2.length_eq.le.trans (spec.bounded _ (prior h))
  · intro p h q k i x y
    exact distinct_handles views p q (public_handle t spec first inside (reached h))
      (public_handle t spec first inside (reached k)) i x y
  intro p h
  exact ⟨by rw [←nodes];exact prior h,reachable_below edges below (reached h),
    by rw [←edges];exact (atPart _ h).2⟩

end RustM4.Host.Storage
