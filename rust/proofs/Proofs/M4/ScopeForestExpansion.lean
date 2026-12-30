import Proofs.M4.ScopeForestSlots

/-! Expand one level from the already accounted children. The order
is preorder, as required by the binding relation. The rate attached
to a list is the exact length of its expansion. -/

namespace RustM4.Ownership.HeadLists

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {front slots : List Nat} {cost : Nat → Nat}

def Sized (g : graph.Graph) (cost : Nat → Nat) (i : Nat) : Prop :=
  ∃ v ps, g.patterns.val[i]? = some v ∧ Patterns.Expansion g v.val ps ∧ ps.length = cost i

private theorem expand {ps : List graph.Pattern}
    (paid : ∀ i ∈ children ps, Sized g cost i) :
    ∃ ys, Patterns.Expansion g ps ys ∧ ys.length = ps.length + total cost (children ps) := by
  induction ps with
  | nil => exact ⟨[],.empty,rfl⟩
  | cons p ps ih =>
    cases link : Patterns.child p with
    | none =>
      have step : children (p::ps) = children ps := by simp [children,link]
      rw [step] at paid ⊢
      obtain ⟨ys,rest,len⟩ := ih paid
      exact ⟨p::([]++ys),.node (by rw [link]; rfl) .empty rest,by simp [len]; omega⟩
    | some j =>
      have step : children (p::ps) = j.val :: children ps := by simp [children,link]
      rw [step] at paid ⊢
      obtain ⟨here,after⟩ := List.forall_mem_cons.mp paid
      obtain ⟨v,xs,read,kids,size⟩ := here
      obtain ⟨ys,rest,len⟩ := ih after
      refine ⟨p::(xs++ys),.node (by rw [link]; exact ⟨v,read,rfl⟩) kids rest,?_⟩
      simp only [List.length_cons,List.length_append,size,len,total,List.map_cons,List.sum_cons]
      omega

def charge (g : graph.Graph) (cost : Nat → Nat) (i : Nat) :=
  width g i + total cost (children (row g i))

theorem Available.expand (h : Available g front slots)
    (paid : ∀ i ∈ nested g front, Sized g cost i) :
    ∀ i ∈ front, Sized g (charge g cost) i := by
  intro i hit
  have inside := h.bound i (h.inside (List.mem_append.mpr (.inl hit)))
  have read := List.getElem?_eq_getElem inside
  obtain ⟨ps,walk,exactSize⟩ := HeadLists.expand (ps := row g i) (g := g)
    (fun j step => paid j (List.mem_flatMap.mpr ⟨i,hit,step⟩))
  exact ⟨_,ps,read,by simpa [row,read] using walk,exactSize⟩

private theorem total_charge :
    total (charge g cost) front = total (width g) front + total cost (nested g front) := by
  induction front with
  | nil => rfl
  | cons i front ih =>
    simp only [total,List.map_cons,List.sum_cons,nested,List.flatMap_cons,
      List.map_append,List.sum_append] at ih ⊢
    rw [ih,charge]
    unfold total
    omega

theorem Available.account {front slots : List Nat} (h : Available g front slots) :
    ∃ cost, total cost front ≤ total (width g) slots ∧ ∀ i ∈ front, Sized g cost i := by
  by_cases empty : front = []
  · subst front
    exact ⟨fun _ => 0,by simp [total],by simp⟩
  obtain ⟨rest,less,next,space⟩ := h.next empty
  obtain ⟨cost,low,paid⟩ := Available.account next
  exact ⟨charge g cost,by rw [total_charge]; omega,h.expand paid⟩
termination_by slots.length
decreasing_by exact less

end RustM4.Ownership.HeadLists
