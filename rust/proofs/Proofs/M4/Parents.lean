import Proofs.M4.Physical
import Proofs.M4.Filters

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {l : Levels} {height : graph.Instance → Nat}

private theorem finite (order : Ranked l.links.val height) (i : graph.Instance)
    (bound : i.val < l.links.val.length) :
    ∃ xs, Chain l (some i) xs ∧ xs.length ≤ 2 * (height i + 1) := by
  generalize e : height i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let x := l.links.val[i.val]
    have read : l.links.val[i.val]? = some x := List.getElem?_eq_getElem bound
    have length : ∀ tail, (layer i x.branch tail).length ≤ tail.length + 2 := by
      intro tail
      cases x.branch <;> simp [layer]
    cases up : x.parent with
    | none =>
      refine ⟨layer i x.branch [],.next read (by rw [up];exact .endAt),?_⟩
      have := length []
      simp only [List.length_nil] at this
      omega
    | some j =>
      obtain ⟨address,lt⟩ := order.down i x read j up
      obtain ⟨tail,chain,sz⟩ := ih (height j) (by omega) j address rfl
      refine ⟨layer i x.branch tail,.next read (by rw [up];exact chain),?_⟩
      have := length tail
      omega

theorem paths (order : Ranked l.links.val height) : ∃ table, Tree l table := by
  have full : ∀ i : graph.Instance, ∃ xs, i.val < l.links.val.length → Valid l (some i) xs := by
    intro i
    by_cases h : i.val < l.links.val.length
    · obtain ⟨xs,chain,fit⟩ := finite order i h
      exact ⟨xs,fun _ => ⟨chain,fit.trans (order.space i h)⟩⟩
    exact ⟨[],fun le => False.elim (h le)⟩
  exact Classical.skolem.mp full

theorem from_graph {g : graph.Graph} {s : scope.Scopes} (valid : Layout g s)
    (order : Ranked (physical g s) height) :
    ∃ l xs, exposure.levels.Levels.new g s = .ok l ∧
      l.links.val = physical g s ∧ Tree l xs ∧
      ∀ (i : graph.Instance), i.val < g.bodies.val.length → ∀ owner,
        ∃ k, exposure.levels.Levels.depth l i owner = .ok k ∧
          k.map UScalar.val = distance owner (xs i) := by
  obtain ⟨levels,create,stored,size⟩ := construct valid
  rw [←stored] at order
  obtain ⟨xs,tree⟩ := paths (l := levels) order
  exact ⟨levels,xs,create,stored,tree,fun i h owner => depth (tree i (by rwa [size])) owner⟩

end RustM4.Access
