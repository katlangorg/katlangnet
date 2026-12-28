import Relations.M4.HostStorage
import Proofs.M4.HostPacking

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural Registration

variable {g t : graph.Graph} {xs : Parents} {a b : Accesses}
    {l : host.Level} {ps : graph.Patterns}

theorem extends_arena (step : Adds g a l ps t b) (stored : Stored g)
    (room : Space g ((l,ps)::xs)) :
    Stored t ∧ Space t xs ∧ t.bodies.val.length = g.bodies.val.length + 1 := by
  obtain ⟨k,id,ids,_,slot,entry,row,indices,props⟩ := step.entry
  have patterns := congrArg graph.Graph.patterns step.frame
  have links := congrArg graph.Graph.links step.frame
  have rows := congrArg graph.Graph.rows step.frame
  have nodes := congrArg graph.Graph.nodes step.frame
  change t.patterns = g.patterns at patterns
  change t.links = g.links at links
  change t.rows = g.rows at rows
  change t.nodes = g.nodes at nodes
  have grows : t.bodies.val.length = g.bodies.val.length + 1 := by simp [row]
  have length : ids.val.length = l.declarations.val.length := by
    simpa using congrArg List.length indices
  have members : t.members.val.length = g.members.val.length + l.declarations.val.length := by
    simp [props]
  refine ⟨⟨by rw [patterns];exact stored.groups,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,grows⟩
  · intro alg mem i hit
    rw [row,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact lt_of_lt_of_le (stored.members _ prev _ hit) (by omega)
    have whereAt : i.val ∈ ids.val.map (·.val) := List.mem_map_of_mem hit
    rw [indices] at whereAt
    have := (List.mem_range'_1.mp whereAt).2
    omega
  · intro alg mem
    rw [row,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact stored.direct _ prev
    rfl
  · intro level mem
    rw [entry,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact lt_of_lt_of_le (stored.levels _ prev) (by omega)
    change id.val < _
    omega
  · have cap := room.slots
    simp only [cells,List.length_cons,entry,List.length_append,List.length_nil,
      grows,rows,nodes,patterns] at cap ⊢
    omega
  · intro alg mem
    rw [row,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact room.arms _ prev
    simpa [view,length] using room.parents (l,ps) List.mem_cons_self
  · exact fun p mem => room.parents p (.tail _ mem)
  rw [links]
  exact room.links

theorem packed (pack : Packed g a xs t b) (stored : Stored g) (room : Space g xs) :
    Stored t ∧ Space t [] ∧ g.bodies.val.length ≤ t.bodies.val.length := by
  induction pack with
  | nil => exact ⟨stored,room,le_rfl⟩
  | more step _ ih =>
    obtain ⟨current,space,grows⟩ := extends_arena step stored room
    obtain ⟨finish,endAt,count⟩ := ih current space
    exact ⟨finish,endAt,by omega⟩

end RustM4.Host.Storage
