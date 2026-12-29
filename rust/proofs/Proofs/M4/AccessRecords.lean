import Proofs.M4.ActualRows
import Proofs.M4.ReachedRows
import Proofs.M4.PhysicalOrder

/-! No caller-supplied root, decoded rows or access graph. The public
source call and its eligibility test determine whether an admission was
performed. A physical cycle cannot be ruled out from the length of the
two tables alone, so that part is separated from the row facts. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM3.Projection

/-- All the row conclusions of access construction, even when admission
refused the submitted graph. The row table itself may be absent. -/
theorem records {t cap profile ops policy inputs a id}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a) :
    Layout a.program a.scopes ∧
    ∃ b, a.program.bodies.val[id.val]? = some b ∧
      ∀ r, a.exposure.rows = some r → Rows.Current r id b ∧
        ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
          xs.val.length = r.names.val.length ∧ Rows.First (r.names.val.map (·.val)) r.first.val ns := by
  have room : ¬Loading.Over t inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  have present := (Route.entry call room).2.2.2.mpr ⟨ok,by rw [root]; rfl⟩
  obtain ⟨v,verdict⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨layout,_,_,b,entry,_,checked,read,_⟩ := reached_rows call verdict
  cases Option.some.inj (entry.symm.trans root)
  obtain ⟨_,shape,_⟩ := admission_gate checked
  have stored : a.program.bodies.val[id.val]? = some b := by rw [shape]; exact read
  refine ⟨layout,b,stored,?_⟩
  intro r saved
  obtain ⟨_,_,atRoot,_,hit,now,_,_,xs,ns,get,size,first,_⟩ :=
    Rows.saved t cap profile ops policy inputs a v r call verdict saved
  cases Option.some.inj (atRoot.symm.trans root)
  cases Option.some.inj (hit.symm.trans stored)
  exact ⟨now,xs,ns,get,size,first⟩

end RustM4.Access
