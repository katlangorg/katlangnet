import Proofs.M4.Dispatch

/-! No assumed fixed-point fuel. Every successful pop costs work, and
the meter never recovers credit during propagation. A stopped clock
forces the next attempted step to return immediately. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {d : Network} {f : Flow} {xs : List Job}

def fields (f : Flow) :=
  (f.levels,f.sets,f.places,f.row_slots,f.bundles,f.joined,f.distinct,f.accepted,f.work,f.clock)

private theorem interrupted (h : Interrupted d f) :
    ∃ g, exposure.settle.Flow.solve_loop f = .ok (fields g) ∧ g.clock.failure ≠ none := by
  obtain ⟨xs,ready⟩ := h.stack
  cases xs with
  | nil =>
    exact ⟨f,by rw [exposure.settle.Flow.solve_loop,ready.nil];simp [fields],h.failed⟩
  | cons x xs =>
    obtain ⟨w,get,_⟩ := ready.pop
    obtain ⟨b,t,spent⟩ := tick f.clock
    obtain ⟨rfl,same⟩ := ceases h.failed spent
    refine ⟨{f with work := w,clock := t},?_,by change t.failure ≠ none;rw [same];exact h.failed⟩
    cases x
    rw [exposure.settle.Flow.solve_loop,get,bind_ok]
    simp [spent,fields]

theorem settle (valid : Routed d) (h : Frontier d f xs) :
    ∃ g, exposure.settle.Flow.solve_loop f = .ok (fields g) ∧
      (g.clock.failure = none → Frontier d g [] ∧ Fixed d g) := by
  generalize size : remaining f = count
  induction count using Nat.strong_induction_on generalizing f xs with
  | ind count ih =>
    cases xs with
    | nil =>
      exact ⟨f,by rw [exposure.settle.Flow.solve_loop,h.stack.nil];simp [fields],fun _ => ⟨h,h.fixed⟩⟩
    | cons x xs =>
      obtain ⟨i,n⟩ := x
      obtain ⟨w,get,stack⟩ := h.stack.pop
      obtain ⟨b,t,spent⟩ := tick f.clock
      rw [exposure.settle.Flow.solve_loop,get,bind_ok]
      simp only [spent,bind_ok]
      cases b
      · exact ⟨{f with work := w,clock := t},rfl,fun clean => False.elim (stopped spent clean)⟩
      obtain ⟨g,run,result⟩ := dispatch valid h stack spent
      simp [run]
      rcases result with abort | ⟨ys,ready,_,lt⟩
      · obtain ⟨u,done,fail⟩ := interrupted abort
        exact ⟨u,done,fun clean => False.elim (fail clean)⟩
      exact ih (remaining g) (by omega) ready rfl

theorem solve (valid : Routed d) (h : Frontier d f xs) :
    ∃ g, exposure.settle.Flow.solve f = .ok g ∧
      (g.clock.failure = none → Frontier d g [] ∧ ∀ i n, Holds g.sets.val i n ↔ Reaches d i n) := by
  obtain ⟨g,run,ok⟩ := settle valid h
  exact ⟨g,by simp [exposure.settle.Flow.solve,run,fields],ok⟩

end RustM4.Access
