import Relations.M4.ScopeTasks
import Proofs.M4.PreludeScope

/-! The builder allocates pending tasks from the end. Consequently the
stack exposes the first written item first. Steps which contribute no
task keep the predecessor's work. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

abbrev Work := walk.Pending scope.Task

def dec (i : Usize) := core.num.Usize.saturating_sub i 1#usize

def schedule {β : Type} (w : Work) (next : Work → Result β) : Option scope.Task → Result β
  | none => next w
  | some t => do
    let u ← walk.Pending.push w t
    next u

structure Stages {α β : Type} (xs : List α) (push : α → Option scope.Task)
    (pack : Work → β) (loop : Work → Usize → Result β) : Prop where
  endAt : ∀ w, loop w 0#usize = .ok (pack w)
  next : ∀ w i x, (i != 0#usize) = true → xs[(dec i).val]? = some x →
      loop w i = schedule w (fun u => loop u (dec i)) (push x)

variable {α β : Type} {xs : List α} {task : α → Option scope.Task}
variable {pack : Work → β} {loop : Work → Usize → Result β}
variable {w : Work} {ts : List scope.Task} {i : Usize}

theorem Stages.initial (plan : Stages xs task pack loop)
    (stack : Stack w ts) (bound : i.val ≤ xs.length)
    (room : ts.length + i.val ≤ Usize.max) :
    ∃ z, loop w i = .ok (pack z) ∧ Stack z ((xs.take i.val).filterMap task ++ ts) := by
  generalize eq : i.val = n at *
  induction n generalizing w ts i with
  | zero =>
    have zero : i = 0#usize := UScalar.eq_of_val_eq eq
    subst i
    exact ⟨w,plan.endAt w,by simpa using stack⟩
  | succ n ih =>
    have nonzero : (i != 0#usize) = true := by simp [bne_iff_ne,eq]
    have index : (dec i).val = n := by simp [dec,RustM3.sub_val,eq]
    have lt : n < xs.length := by omega
    have get : xs[(dec i).val]? = some xs[n] := by simp [index]
    rw [plan.next _ _ _ nonzero get,List.take_succ_eq_append_getElem lt,List.filterMap_append]
    cases hit : task xs[n] with
    | none =>
      obtain ⟨z,run,ok⟩ := ih stack index (by omega) (by omega)
      exact ⟨z,run,by simpa [hit] using ok⟩
    | some t =>
      obtain ⟨v,pushed,ready⟩ := stack.push t (by omega)
      obtain ⟨z,run,ok⟩ := ih ready index (by omega) (by simp;omega)
      exact ⟨z,by simp [schedule,pushed,run],by simpa [hit] using ok⟩

theorem Stages.all (plan : Stages xs task pack loop)
    (stack : Stack w ts) (size : i.val = xs.length)
    (room : ts.length + xs.length ≤ Usize.max) :
    ∃ z, loop w i = .ok (pack z) ∧ Stack z (xs.filterMap task ++ ts) := by
  simpa [size] using plan.initial stack size.le (by rwa [size])

end RustM4.Ownership
