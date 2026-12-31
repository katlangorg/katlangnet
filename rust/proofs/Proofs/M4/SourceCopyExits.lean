import Proofs.M4.SourceCopyState

/-! A job that finishes a body or an expression does not schedule
another job. The cost of the finishing step pays for the writes and
leaves room for every job still on the stack. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

variable {a g h : graph.Graph} {text : Slice materialization.Original}
  {b : Budget a text} {c d : Copies} {xs : List Step} {unpaid : List graph.Instance}

/-- The next iteration has less work, counting the bodies that have
not yet received a place in the index. -/
def Next (b : Budget a text) (g : graph.Graph) (c : Copies) (prior : Nat) :=
  ∃ ys left, Stack c.work ys ∧ State b g c ys left ∧
    Room g (remaining b ys left) ∧ remaining b ys left < prior

theorem remaining_cons (b : Budget a text) (x : Step) (xs : List Step)
    (unpaid : List graph.Instance) :
    remaining b (x :: xs) unpaid = remaining b xs unpaid + b.cost x + 1 := by
  simp only [remaining,work,List.map_cons,List.sum_cons]
  omega

theorem close_job {i : graph.Instance} (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (known : Known b c (.Close i))
    (room : Room g (remaining b (.Close i :: xs) unpaid)) :
    ∃ d h, Copies.close c g text i = .ok (d,h) ∧
      Next b h d (remaining b (.Close i :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨inside,j,mapped⟩ := known
  obtain ⟨x,o,_,_,get,saved,opens,output,members,_,_,_,price⟩ := b.bodies i inside
  obtain ⟨fresh,y,target,width⟩ := state.dest.mapped i j mapped
  have lists : CloseLists g o :=
    ⟨fun _ => ⟨_,at_old state.kept.rows opens⟩,
      fun _ => ⟨_,at_old state.kept.rows output⟩,by have := room.rows; omega⟩
  have space : g.members.val.length + x.properties.val.length ≤ Usize.max := by
    have := room.members
    omega
  have valid : ∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p := by
    intro m mem
    obtain ⟨p,read⟩ := members m mem
    exact ⟨p,at_old state.kept.members read⟩
  obtain ⟨t,run,ok,step⟩ := copy_close state.ok.toCopyIndex saved
    (at_old state.kept.bodies get) mapped target lists valid space (by omega)
  have again : CopyState t c :=
    ⟨ok,by rw [step.bodies]; exact state.ok.small,
      fun k l hit => by rw [step.bodies]; exact state.ok.targets k l hit⟩
  exact ⟨_,_,run,xs,unpaid,stack,
    ⟨again,state.kept.close fresh step,state.dest.close target step,state.paid,state.known⟩,
    room.close step (by omega),by omega⟩

theorem leave_job {n : graph.Node} (state : State b g c xs unpaid)
    (stack : Stack c.work xs) (known : Known b c (.Leave n))
    (room : Room g (remaining b (.Leave n :: xs) unpaid)) :
    ∃ d h, Copies.leave c g n = .ok (d,h) ∧
      Next b h d (remaining b (.Leave n :: xs) unpaid) := by
  rw [remaining_cons] at room ⊢
  obtain ⟨_,_,get,children,_,_,_⟩ := b.nodes n known
  obtain ⟨d,h,run,ok,frame,_,_,_,_,growth,shape,added⟩ :=
    copy_leave state.ok.toCopyIndex (at_old state.kept.nodes get)
      (term_space (state.kept.children children) room) (by have := room.nodes; omega)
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

end RustM4.Clauses.CopyWalk
