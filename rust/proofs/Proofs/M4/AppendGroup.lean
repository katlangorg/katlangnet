import Proofs.M4.CompleteGuards

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {h : Table} {d : Domain} {a : Assignment} {s base t u : Reading} {decode : Decode}
variable {sys : signature.System} {prior ks : List Key} {atKey : Home} {i : Usize} {b : Bool}

theorem ignored (wait : Waiting s t ks true) : Evaluated h decode a t t ks := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,?_⟩
  intro k mem clear
  exact False.elim (clear (wait.marked k mem))

theorem append_group (plan : Earlier sys d base atKey i.val prior ks)
    (sweep : Sweep h d decode a base s prior)
    (wait : Waiting s t ks b) (done : Complete a.values.val → b = false)
    (run : Evaluated h decode a t u ks) :
    Sweep h d decode a base u (prior ++ ks) := by
  have cells : t.cells = s.cells := by
    have same := congrArg signature.rounds.Reading.cells wait.reads
    exact same
  have same (k : Key) (outside : k ∉ ks) :
      u.waiting.val[k.val]? = s.waiting.val[k.val]? ∧ Rounds.cell u k = Rounds.cell s k := by
    rw [run.waiting,wait.stable k outside,run.other k outside,Rounds.cell,cells]
    exact ⟨rfl,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro k mem
    rw [run.size,cells]
    exact sweep.size.valid k mem
  · intro k mem
    rw [run.waiting,wait.length]
    exact sweep.size.slots k mem
  · intro k mem
    exact (List.mem_append.mp mem).elim (sweep.inside k) (plan.inside k)
  · exact run.active.trans ((congrArg signature.rounds.Reading.classes wait.reads).trans sweep.active)
  · exact run.guard.trans ((congrArg signature.rounds.Reading.unassigned wait.reads).trans sweep.guard)
  · intro k out
    simp only [List.mem_append,not_or] at out
    obtain ⟨left,right⟩ := same k out.2
    exact ⟨left.trans (sweep.other k out.1).1,right.trans (sweep.other k out.1).2⟩
  · intro k mem clear v fit
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨w,c⟩ := same k (plan.separate k left)
      rw [c]
      rw [w] at clear
      exact sweep.agrees k left clear v fit
    exact run.agrees k right clear v fit
  intro total k mem
  rcases List.mem_append.mp mem with left|right
  · rw [(same k (plan.separate k left)).1]
    exact sweep.done total k left
  rw [run.waiting,wait.marked k right,done total]
  simp

end RustM4.Support
