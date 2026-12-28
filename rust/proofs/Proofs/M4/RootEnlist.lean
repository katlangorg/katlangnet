import Proofs.M4.EagerScope
import Proofs.M4.RootUpdate

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

/-- Even in a program containing pending clauses, the root and its
unique position are established before deferred inspection begins. -/
theorem enlisted_before_inspection {g : graph.Graph} {p : prelude.Prelude}
    {a base math : graph.Algorithm} {root : graph.Instance}
    (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a)
    (user : root ≠ p.owner) (fresh : root ≠ p.math)
    (bounds : SafeGraph g p root a base math) :
    ∃ t, scope.build g p (some root) = inspected t g p ∧ Starts t root := by
  obtain ⟨s,w,init,_,pending,run⟩ := start data read
  obtain ⟨t,done,events,_⟩ :=
    traverse (bounds s init.initial) .refl init.tables init.directory pending
  exact ⟨t,by simp [run,done],starts init.initial user fresh read events⟩

theorem root_enlisted {g : graph.Graph} {p : prelude.Prelude}
    {a base math : graph.Algorithm} {root : graph.Instance}
    (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a)
    (user : root ≠ p.owner) (fresh : root ≠ p.math)
    (bounds : SafeGraph g p root a base math) (eager : ∀ b ∈ g.bodies.val, b.pending = false) :
    ∃ t, scope.build g p (some root) = .ok t ∧ Starts t root := by
  obtain ⟨_,t,_,built,init,_,events,_⟩ := construct_scopes data read bounds eager
  exact ⟨t,built,starts init user fresh read events⟩

end RustM4.Ownership
