import Proofs.M4.ScheduleEdge
import Proofs.M4.Traversal

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {w : Walk} {e : Arc} {f : preflight.Frame}
variable {extra : Usize}

def combine (f : preflight.Frame) (h extra : Usize) : preflight.Frame :=
  let v := core.num.Usize.saturating_add h extra
  {f with longest := if f.longest < v then v else f.longest}

theorem combined (f : preflight.Frame) (bound : w.height.val + extra.val ≤ Usize.max) :
    (combine f w.height extra).longest.val =
      max f.longest.val (w.height.val + extra.val) := by
  simp only [combine]
  split <;> rename_i cond <;> simp [UScalar.lt_equiv,RustM3.add_val _ _ bound] at cond ⊢ <;> omega

theorem return_edge {xs} (tasks : Stack w.work (.Return f extra :: xs)) (g : graph.Graph)
    (room : xs.length < Usize.max) :
    ∃ work, Stack work (.More (combine f w.height extra) :: xs) ∧
      run w g = run {w with work} g := by
  obtain ⟨u,pop,tail⟩ := Stack.pop tasks
  obtain ⟨v,push,ok⟩ := Stack.push tail (.More (combine f w.height extra)) room
  refine ⟨v,ok,?_⟩
  rw [run,preflight.check_loop,pop,bind_ok]
  simp [lift,run]
  by_cases lt : f.longest < core.num.Usize.saturating_add w.height extra
  · simp only [combine,ite_eq_left lt] at push
    rw [ite_eq_left (show f.longest.val < (core.num.Usize.saturating_add w.height extra).val from lt),bind_ok,push,bind_ok]
  simp only [combine,ite_eq_right lt] at push
  rw [ite_eq_right (show ¬f.longest.val < (core.num.Usize.saturating_add w.height extra).val from lt),bind_ok,push,bind_ok]

end RustM4.Structural
