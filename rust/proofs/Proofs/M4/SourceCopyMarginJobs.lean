import Proofs.M4.SourceCopyStack
import Proofs.M4.SourceCopyDestinations

/-! The copy stack with room to spare. Every table keeps an arbitrary
margin on top of the work that is still due, and no job spends it. The
jobs run as in `SourceCopyStack`. They are paid from their own price and
from the reserve of bodies that were not reached before, so whatever the
start had beyond the reserve is still there when the stack is empty. -/

namespace RustM4.Configured.SourceCopyMargin

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk materialization.copy

variable {a g h : graph.Graph} {text : Slice materialization.Original}
  {b : Budget a text} {c d : Copies} {xs : List Step} {unpaid : List graph.Instance}
  {margin : Nat}

/-- The next iteration has less work and the same margin. -/
private def Ahead (b : Budget a text) (g : graph.Graph) (c : Copies) (margin prior : Nat) :=
  ∃ ys left, Stack c.work ys ∧ State b g c ys left ∧
    Room g (remaining b ys left + margin) ∧ remaining b ys left < prior

/-- Tasks that a job pushes are paid by the job. Bodies that it reaches
for the first time move their own reserve to the stack. -/
private theorem schedule {ys : List Step} {js : List graph.Instance} {due : Nat}
    (state : State b g c xs unpaid) (room : Room g (due + margin))
    (step : Enqueued g c h d (ys ++ xs) js)
    (valid : js ⊆ b.domain) (once : js.Nodup)
    (dest : Destinations a.bodies.val.length h d)
    (known : ∀ x ∈ ys, Known b c x)
    (price : remaining b xs unpaid + work b.cost ys < due) :
    Ahead b h d margin due := by
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost state.paid step valid once
  have split : work b.cost (ys ++ xs) = work b.cost ys + work b.cost xs := by
    simp only [work,List.map_append,List.sum_append]
  unfold remaining at price
  refine ⟨_,left,step.pending,⟨step.ok,state.kept.enqueued step,dest,paid,?_⟩,
    room.queue step (by unfold remaining; omega),by unfold remaining; omega⟩
  intro y m
  rcases List.mem_append.mp m with fresh | old
  · obtain ⟨i,rev,rfl⟩ := List.mem_map.mp fresh
    have mem := List.mem_reverse.mp rev
    exact ⟨valid mem,(step.fresh i mem).2⟩
  have prior := (List.mem_append.mp old).elim (known y) (state.known y)
  cases y with
  | Body i | Close i =>
    obtain ⟨hit,j,get⟩ := prior
    exact ⟨hit,j,step.old _ _ get⟩
  | Visit | Leave => exact prior

private theorem enter_job {i : graph.Instance} (places : Allocations)
    (state : State b g c xs unpaid) (stack : Stack c.work xs)
    (known : Known b c (.Body i))
    (room : Room g (remaining b (.Body i :: xs) unpaid + margin)) :
    ∃ d h, Copies.enter c g text i = .ok (d,h) ∧
      Ahead b h d margin (remaining b (.Body i :: xs) unpaid) := by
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

private theorem visit_job {n : graph.Node} (places : Allocations)
    (state : State b g c xs unpaid) (stack : Stack c.work xs)
    (known : Known b c (.Visit n))
    (room : Room g (remaining b (.Visit n :: xs) unpaid + margin)) :
    ∃ d h, Copies.visit c g n = .ok (d,h) ∧
      Ahead b h d margin (remaining b (.Visit n :: xs) unpaid) := by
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

private theorem close_job {i : graph.Instance} (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (known : Known b c (.Close i))
    (room : Room g (remaining b (.Close i :: xs) unpaid + margin)) :
    ∃ d h, Copies.close c g text i = .ok (d,h) ∧
      Ahead b h d margin (remaining b (.Close i :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨inside,j,mapped⟩ := known
  obtain ⟨x,o,_,_,get,saved,opens,output,members,_,_,_,price⟩ := b.bodies i inside
  obtain ⟨fresh,y,target,width⟩ := state.dest.mapped i j mapped
  have space := room.members
  have lists : CloseLists g o :=
    ⟨fun _ => ⟨_,at_old state.kept.rows opens⟩,
      fun _ => ⟨_,at_old state.kept.rows output⟩,by have := room.rows; omega⟩
  obtain ⟨t,run,ok,step⟩ := copy_close state.ok.toCopyIndex saved
    (at_old state.kept.bodies get) mapped target lists
    (fun m mem => (members m mem).imp fun _ read => at_old state.kept.members read)
    (by omega) (by omega)
  have again : CopyState t c :=
    ⟨ok,by rw [step.bodies]; exact state.ok.small,
      fun k l hit => by rw [step.bodies]; exact state.ok.targets k l hit⟩
  exact ⟨_,_,run,xs,unpaid,stack,
    ⟨again,state.kept.close fresh step,state.dest.close target step,state.paid,state.known⟩,
    room.close step (by omega),by omega⟩

private theorem leave_job {n : graph.Node} (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (known : Known b c (.Leave n))
    (room : Room g (remaining b (.Leave n :: xs) unpaid + margin)) :
    ∃ d h, Copies.leave c g n = .ok (d,h) ∧
      Ahead b h d margin (remaining b (.Leave n :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨_,_,get,children,_,_,_⟩ := b.nodes n known
  obtain ⟨d,h,run,ok,frame,_,_,_,_,growth,shape,added⟩ :=
    copy_leave state.ok.toCopyIndex (at_old state.kept.nodes get)
      (term_space (due := 0) (state.kept.children children) (room.reduce (by omega)))
      (by have := room.nodes; omega)
  have same : d.bodies = c.bodies := by rw [frame]
  have size : h.bodies = g.bodies := by rw [shape,growth.shape]
  have again : CopyState h d := by
    refine ⟨ok,?_,?_⟩
    · rw [same,size]
      exact state.ok.small
    rw [same,size]
    exact state.ok.targets
  refine ⟨_,_,run,xs,unpaid,by rw [frame]; exact stack,
    ⟨again,state.kept.leave growth shape added,state.dest.leave growth shape same,?_,?_⟩,
    room.leave (by omega) growth shape added,by omega⟩
  · unfold Covered
    rw [same]
    exact state.paid
  intro x mem
  have old := state.known x mem
  cases x <;> simp only [Known,same] <;> exact old

private theorem drain (places : Allocations) (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (room : Room g (remaining b xs unpaid + margin)) :
    ∃ h, ∃ d : Copies, Copies.of_loop1 g text c =
      .ok (h,d.bodies,d.nodes,d.pairs,d.work) ∧ Retained a h ∧ Room h margin := by
  generalize count : remaining b xs unpaid = due
  induction due using Nat.strongRecOn generalizing g c xs unpaid with
  | ind due ih =>
    rw [Copies.of_loop1]
    cases xs with
    | nil =>
      exact ⟨g,c,by simp only [Stack.nil stack,bind_ok,uncurry_apply_pair],state.kept,
        room.reduce (Nat.le_add_left _ _)⟩
    | cons x xs =>
      obtain ⟨w,pop,tail⟩ := Stack.pop stack
      have prior := state.pop w
      have first := state.known x List.mem_cons_self
      have again (d : Copies) (h : graph.Graph)
          (step : Ahead b h d margin (remaining b (x :: xs) unpaid)) :
          ∃ t, ∃ z : Copies, Copies.of_loop1 h text d =
            .ok (t,z.bodies,z.nodes,z.pairs,z.work) ∧ Retained a t ∧ Room t margin := by
        obtain ⟨ys,left,work,next,space,less⟩ := step
        rw [count] at less
        exact ih _ less next work space rfl
      rw [pop,bind_ok]
      cases x with
      | Body i =>
        obtain ⟨d,h,call,step⟩ := enter_job (i := i) places prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Close i =>
        obtain ⟨d,h,call,step⟩ := close_job (i := i) prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Visit n =>
        obtain ⟨d,h,call,step⟩ := visit_job (n := n) places prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Leave n =>
        obtain ⟨d,h,call,step⟩ := leave_job (n := n) prior tail first room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step

/-- A copy spends at most the reserve of its domain. Any margin that the
tables had beyond it is left in each of them, and every old entry is in
its old place. Roots may repeat and may be shared. -/
theorem source_copy_margin {g : graph.Graph} (b : Budget g text)
    {roots : Slice graph.Instance} (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room g (reserve b.cost b.domain + margin)) :
    ∃ d k, Copies.of g text roots = .ok (d,k) ∧ Retained g k ∧ Room k margin := by
  obtain ⟨c,d,h,js,make,loop,step,subset,once,_⟩ :=
    copy_roots (roots := roots) (fun i m => b.read (.start g) i (inside m)) space
  have valid : js ⊆ b.domain := fun {_} mem => inside (subset.subset mem)
  have all : Covered c b.domain b.domain := fun _ m => .inl m
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost all step valid once
  have initial : State b h d (js.reverse.map materialization.copy.Task.Body ++ []) left := by
    refine ⟨step.ok,(Retained.start g).enqueued step,
      source_copy_destinations.roots make loop,paid,?_⟩
    intro x m
    rw [List.append_nil] at m
    obtain ⟨i,rev,rfl⟩ := List.mem_map.mp m
    have mem := List.mem_reverse.mp rev
    exact ⟨valid mem,(step.fresh i mem).2⟩
  have none : work b.cost [] = 0 := rfl
  obtain ⟨k,z,finish,kept,rest⟩ := drain (margin := margin)
    source_copy_destinations initial step.pending
    (room.queue step (by unfold remaining; omega))
  refine ⟨z,k,?_,kept,rest⟩
  simp only [Copies.of,make,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,loop,uncurry_apply_pair,finish]

end RustM4.Configured.SourceCopyMargin
