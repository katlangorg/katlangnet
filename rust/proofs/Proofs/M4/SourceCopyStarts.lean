import Proofs.M4.SourceCopyExits

/-! Entering a body adds visits to its input lists and a final close.
Visiting a node can add children and a leave. Pay for those jobs from
the popped task. Any new bodies use their own reserved work. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

variable {a g h : graph.Graph} {text : Slice materialization.Original}
  {b : Budget a text} {c d : Copies} {xs : List Step} {unpaid : List graph.Instance}

private theorem schedule {ys : List Step} {js : List graph.Instance} {due : Nat}
    (state : State b g c xs unpaid) (room : Room g due)
    (step : Enqueued g c h d (ys ++ xs) js)
    (valid : js ⊆ b.domain) (once : js.Nodup)
    (dest : Destinations a.bodies.val.length h d)
    (known : ∀ x ∈ ys, Known b c x)
    (price : remaining b xs unpaid + work b.cost ys < due) :
    Next b h d due := by
  have next : State b g c (ys ++ xs) unpaid := by
    refine ⟨state.ok,state.kept,state.dest,state.paid,?_⟩
    intro x mem
    exact (List.mem_append.mp mem).elim (known x) (state.known x)
  have decrease : remaining b (ys ++ xs) unpaid < due := by
    simp only [remaining,work,List.map_append,List.sum_append] at price ⊢
    omega
  obtain ⟨tasks,left,stack,after,space,bound⟩ :=
    next.queue step valid once dest (room.reduce decrease.le)
  exact ⟨tasks,left,stack,after,space,lt_of_le_of_lt bound decrease⟩

theorem enter_job {i : graph.Instance} (places : Allocations)
    (state : State b g c xs unpaid) (stack : Stack c.work xs)
    (known : Known b c (.Body i))
    (room : Room g (remaining b (.Body i :: xs) unpaid)) :
    ∃ d h, Copies.enter c g text i = .ok (d,h) ∧
      Next b h d (remaining b (.Body i :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨inside,hit⟩ := known
  obtain ⟨x,_,u,v,read,saved,opens,output,members,children,terms,charge,_⟩ :=
    b.bodies i inside
  have sub : nested_bodies g x ⊆ b.domain := by
    rw [state.kept.nested members]
    exact children
  have valid : ∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p := by
    intro m mem
    obtain ⟨_,get⟩ := members m mem
    exact ⟨_,at_old state.kept.members get⟩
  have space : xs.length + 1 + v.val.length + u.val.length +
      (nested_bodies g x).length ≤ Usize.max := by
    have old := stack_size b.cost xs
    have add := stack_size b.cost (bodyTasks i u.val v.val)
    simp only [bodyTasks,List.length_append,List.length_map,List.length_singleton] at add charge
    rw [nested_bodies,List.length_append,List.length_map]
    have fields := List.length_filterMap_le (fun m => g.members.val[m.val]?.map (·.body))
      x.properties.val
    have bound := room.stack
    unfold remaining at bound
    omega
  obtain ⟨d,h,js,call,step,subset,once,_⟩ :=
    copy_enter state.ok stack saved (at_old state.kept.rows output) (at_old state.kept.rows opens)
      (at_old state.kept.bodies read) valid (fun j mem => b.read state.kept j (sub mem))
      (by have := room.bodies; omega) space
  refine ⟨d,h,call,schedule (ys := bodyTasks i u.val v.val) state room ?_
    (fun {_} mem => sub (subset.subset mem)) once (places.enter state.ok state.dest call)
    ?_ (by omega)⟩
  · simpa only [bodyTasks,List.append_assoc,List.singleton_append] using step
  intro t mem
  rw [bodyTasks,←List.map_append] at mem
  rcases List.mem_append.mp mem with row | done
  · obtain ⟨_,m,rfl⟩ := List.mem_map.mp row
    exact terms m
  cases List.mem_singleton.mp done
  exact ⟨inside,hit⟩

theorem visit_job {n : graph.Node} (places : Allocations)
    (state : State b g c xs unpaid) (stack : Stack c.work xs)
    (known : Known b c (.Visit n))
    (room : Room g (remaining b (.Visit n :: xs) unpaid)) :
    ∃ d h, Copies.visit c g n = .ok (d,h) ∧
      Next b h d (remaining b (.Visit n :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨e,es,get,children,block,sources,charge⟩ := b.nodes n known
  have add := stack_size b.cost (nodeTasks n es)
  have len : (nodeTasks n es).length = es.length + 1 := by simp [nodeTasks]
  rw [len] at add
  have old := stack_size b.cost xs
  have limit := room.stack
  unfold remaining at limit
  obtain ⟨d,h,call,step⟩ :=
    copy_visit state.ok stack (at_old state.kept.nodes get)
      (state.kept.children children) (by omega)
      (fun i eq => ⟨b.read state.kept i (block i eq),by have := room.bodies; omega,by omega⟩)
  have dest := places.visit state.ok state.dest call
  refine ⟨d,h,call,?_⟩
  cases step with
  | hit => exact ⟨xs,unpaid,stack,state,room.reduce (by omega),by omega⟩
  | ordinary _ _ st =>
    refine schedule (ys := nodeTasks n es) (js := []) state room ?_
      (List.nil_subset _) (by simp) dest ?_ (by omega)
    · simpa only [nodeTasks,List.append_assoc,List.singleton_append] using st
    intro x m
    rcases List.mem_append.mp m with child | leave
    · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp child)
      exact sources y mem
    cases List.mem_singleton.mp leave
    exact known
  | @block _ _ js i _ _ eq _ st sub _ =>
    have zero : es = [] := by
      rw [eq,Ownership.children] at children
      exact (Option.some.inj children).symm
    subst es
    refine schedule (ys := [.Leave n]) state room st ?_
      ((List.nodup_singleton _).sublist sub) dest ?_ ?_
    · intro j m
      cases List.mem_singleton.mp (sub.subset m)
      exact block _ eq
    · intro y m
      cases List.mem_singleton.mp m
      exact known
    change work b.cost [.Leave n] ≤ _ at charge
    omega

end RustM4.Clauses.CopyWalk
