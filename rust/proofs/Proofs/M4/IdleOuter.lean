import Proofs.M4.PreludeScope
import Relations.M4.Completion

/-! Entering the prelude alone builds both real namespaces and
all of their properties. Neither namespace is a scheduled body.
Inspect the serial field of every position in the actual table. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
  {base math : graph.Algorithm}

theorem serial (data : Outer g p base math) (call : scope.build g p none = .ok s)
    {i : graph.Instance} {l : scope.Level} (read : s.levels.val[i.val]? = some l) :
    l.serial.val = 0 := by
  obtain ⟨_,built,init,_⟩ := no_input data
  cases Result.ok_injective (built.symm.trans call)
  have bound := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have moduleAt := (List.getElem?_eq_some_iff.mp data.module.1).choose
  obtain ⟨u,v,eq⟩ := init.shape
  by_cases right : p.math.val = i.val
  · have same := UScalar.eq_of_val_eq right
    subst i
    simp [eq,moduleAt] at read
    subst l
    rfl
  by_cases left : p.owner.val = i.val
  · have same := UScalar.eq_of_val_eq left
    subst i
    simp [eq,right,bound] at read
    subst l
    rfl
  have length := (List.getElem?_eq_some_iff.mp read).choose
  rw [init.size] at length
  simp [eq,right,left,length] at read
  subst l
  rfl

theorem settled {z : Analysis} (data : Outer g p base math)
    (call : scope.build g p none = .ok z.scopes) (done : z.facts.settled = true) :
    Completion.Settled z := by
  refine ⟨done,?_⟩
  intro i l read seen
  exact False.elim (seen (serial data call (i := i) read))

end RustM4.Configured.Idle
