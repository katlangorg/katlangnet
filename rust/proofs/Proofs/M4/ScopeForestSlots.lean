import Proofs.M4.ScopeCredits

/-! A frontier contains the active signature lists, with shared heads
counted once. Every nested list consumes a separate slot. Removing
the frontier leaves enough slots for precisely the children and
unused lists. This also handles unreachable lists. -/

namespace RustM4.Ownership.HeadLists

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {front slots : List Nat} {cost : Nat → Nat}

def children (ps : List graph.Pattern) :=
  ps.filterMap fun p => (Patterns.child p).map (·.val)

def row (g : graph.Graph) (i : Nat) :=
  ((g.patterns.val[i]?).map (·.val)).getD []

def width (g : graph.Graph) (i : Nat) := (row g i).length

def nested (g : graph.Graph) (ids : List Nat) := ids.flatMap fun i => children (row g i)

structure Available (g : graph.Graph) (front slots : List Nat) : Prop where
  separate : (front ++ nested g slots).Nodup
  inside : front ++ nested g slots ⊆ slots
  once : slots.Nodup
  bound : ∀ i ∈ slots, i < g.patterns.val.length

theorem Available.next (h : Available g front slots) (used : front ≠ []) :
    ∃ rest, rest.length < slots.length ∧ Available g (nested g front) rest ∧
      total (width g) front + total (width g) rest ≤ total (width g) slots := by
  let rest := slots.filter fun i => decide (i ∉ front)
  obtain ⟨single,unique,apart⟩ := List.nodup_append.mp h.separate
  have leftover (i) : i ∈ rest ↔ i ∈ slots ∧ i ∉ front := by simp [rest]
  have one : (front ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨single,h.once.filter _,?_⟩
    rintro i mem _ last rfl
    exact ((leftover i).mp last).2 mem
  have sub : (front ++ rest).Subperm slots := by
    apply one.subperm
    intro i hit
    rcases List.mem_append.mp hit with now | later
    · exact h.inside (List.mem_append.mpr (.inl now))
    exact ((leftover i).mp later).1
  have down : (nested g front ++ nested g rest).Subperm (nested g slots) := by
    have eq : nested g front ++ nested g rest = nested g (front ++ rest) := by
      simp [nested]
    rw [eq]
    obtain ⟨_,perm,part⟩ := sub
    exact ⟨_,perm.flatMap_right _,part.flatMap _⟩
  refine ⟨rest,?_,⟨?_,?_,h.once.filter _,?_⟩,?_⟩
  · have length := sub.length_le
    rw [List.length_append] at length
    have pos := List.length_pos_iff.mpr used
    omega
  · obtain ⟨_,perm,part⟩ := down
    exact perm.nodup_iff.mp (part.nodup unique)
  · intro j hit
    have origin := down.subset hit
    exact (leftover j).mpr ⟨h.inside (List.mem_append.mpr (.inr origin)),
      fun active => apart j active j origin rfl⟩
  · intro i hit
    exact h.bound i ((leftover i).mp hit).1
  simpa only [total,List.map_append,List.sum_append] using subcost sub (width g)

end RustM4.Ownership.HeadLists
