import Proofs.M4.OneEvent
import Proofs.M4.ScopeMeasure

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {xs : Jobs}

theorem traverse {w : Work} {t : scope.Scopes} {ts : Jobs}
    (bounds : Bounded g p s xs) (trace : Prefix g p s xs t ts)
    (tables : Tables t) (dir : Directory g t) (work : Stack w ts) :
    ∃ u, scope.Builder.run_loop ⟨t,w,p⟩ g = .ok (u,p) ∧ Prefix g p s xs u [] ∧ Tables u ∧ Directory g u := by
  cases chosen : ts with
  | nil =>
    rw [chosen] at work trace
    exact ⟨t,by rw [scope.Builder.run_loop]; simp [Stack.nil work],trace,tables,dir⟩
  | cons x tail =>
    rw [chosen] at work trace
    obtain ⟨r,pop,stack⟩ := Stack.pop work
    obtain ⟨u,z,ys,step,tabs,d,ready,ev⟩ := one_event (bounds _ _ _ trace) tables dir stack
    obtain ⟨v,run,ok,vt,vd⟩ := traverse bounds (.next trace ev) tabs d ready
    refine ⟨v,?_,ok,vt,vd⟩
    rw [scope.Builder.run_loop,pop,bind_ok]
    simp [step,run]
termination_by (rooms t,total charge ts)
decreasing_by subst ts; exact consumes ev

end RustM4.Ownership
