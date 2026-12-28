import Proofs.M4.MemberLog
import Proofs.M4.MemberTable

/-! The declaration pass records head names and the members at every
level. A part is completed after its children. The subsequent regions
pass uses that order to find the alias heads free below each part. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

def Marked (i : Marks) (p : Part) : Prop := Entry i (address p).1 (address p).2 ()

structure Holds (g : graph.Graph) (d : Network) (xs : List Part) (s : Order) : Prop where
  heads : ∀ n, Entry s.heads n 0#usize () ↔
    ∃ p ∈ xs, ∃ i t, stored g p = some i ∧ HostRules.target g i = some t ∧ HostRules.Leads g t n
  names : ∀ p ∈ xs, ∀ i, stored g p = some i → HostRules.Declares g s.members i
  seen : s.after.val ⊆ xs
  inner : ∀ p ∈ s.after.val, ∀ e ∈ d.children p, e.part ∈ s.after.val

structure Adds (g : graph.Graph) (i : graph.Instance) (s r : Order) : Prop where
  heads : ∀ n, Entry r.heads n 0#usize () ↔ Entry s.heads n 0#usize () ∨
    ∃ t, HostRules.target g i = some t ∧ HostRules.Leads g t n
  here : HostRules.Declares g r.members i
  rest : ∀ j, j ≠ i → ∀ n m, Entry r.members j n m ↔ Entry s.members j n m
  after : r.after = s.after

variable {g : graph.Graph} {d : Network} {xs : List Part} {s r : Order} {p : Part}
  {i : graph.Instance}

theorem Holds.skip (h : Holds g d xs s) (blank : stored g p = none) : Holds g d (xs ++ [p]) s := by
  have other {q i} (mem : q ∈ xs ++ [p]) (id : stored g q = some i) : q ∈ xs := by
    rcases List.mem_append.mp mem with old|last
    · exact old
    · rw [List.mem_singleton.mp last,blank] at id
      cases id
  refine ⟨fun n => ?_,fun q mem i id => h.names q (other mem id) i id,
    fun q mem => List.mem_append_left _ (h.seen mem),h.inner⟩
  rw [h.heads]
  constructor
  · rintro ⟨q,mem,rest⟩
    exact ⟨q,List.mem_append_left _ mem,rest⟩
  · rintro ⟨q,mem,j,t,id,rest⟩
    exact ⟨q,other mem id,j,t,id,rest⟩

theorem Holds.add (h : Holds g d xs s) (id : stored g p = some i) (c : Adds g i s r) :
    Holds g d (xs ++ [p]) r := by
  refine ⟨fun n => ?_,?_,?_,?_⟩
  · rw [c.heads,h.heads]
    constructor
    · rintro (⟨q,mem,rest⟩|⟨t,tar,lead⟩)
      · exact ⟨q,List.mem_append_left _ mem,rest⟩
      · exact ⟨p,by simp,i,t,id,tar,lead⟩
    · rintro ⟨q,mem,j,t,at',tar,lead⟩
      rcases List.mem_append.mp mem with old|last
      · exact .inl ⟨q,old,j,t,at',tar,lead⟩
      · rw [List.mem_singleton.mp last,id] at at'
        cases at'
        exact .inr ⟨t,tar,lead⟩
  · intro q mem j at'
    by_cases same : j = i
    · subst same
      exact c.here
    · rcases List.mem_append.mp mem with old|last
      · exact (h.names q old j at').keep (c.rest j same)
      · rw [List.mem_singleton.mp last,id] at at'
        cases at'
        exact (same rfl).elim
  · rw [c.after]
    exact fun q mem => List.mem_append_left _ (h.seen mem)
  rw [c.after]
  exact h.inner

theorem Holds.close (h : Holds g d xs s) (here : p ∈ xs)
    (settled : ∀ e ∈ d.children p, e.part ∈ s.after.val) (heads : r.heads = s.heads)
    (members : r.members = s.members) (after : r.after.val = s.after.val ++ [p]) :
    Holds g d xs r := by
  refine ⟨by rw [heads];exact h.heads,by rw [members];exact h.names,?_,?_⟩
  · rw [after]
    exact List.append_subset.mpr ⟨h.seen,by simpa using here⟩
  intro q mem e edge
  rw [after] at mem ⊢
  apply List.mem_append_left
  rcases List.mem_append.mp mem with old|last
  · exact h.inner q old e edge
  rw [List.mem_singleton.mp last] at edge
  exact settled e edge

theorem Holds.start (s : Order) (heads : ∀ n, ¬Entry s.heads n 0#usize ()) (after : s.after.val = []) :
    Holds g d [] s := by
  refine ⟨fun n => ⟨fun hit => (heads n hit).elim,by simp⟩,by simp,by simp [after],by simp [after]⟩

end RustM4.Admit.Walk
