import Proofs.M4.SourceArmRoute
import Proofs.M4.SourceInitialHeaders
import Proofs.M4.SourcePendingRegion

/-! A selected arm supplies a witness that the loader had a region to
save. The flag is needed on its original body at acquisition, before
any clause is materialized. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def RecordedFlags (l : Loaded) : Prop :=
  ∀ x ∈ l.modules.deferred.val, ∃ b,
    l.program.bodies.val[x.body.val]? = some b ∧ b.pending = true

theorem Headers.requested {t cap profile ops policy inputs a i r}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some .Admitted) (arm : EnteredArm a i r)
    (flags : ∀ l, acquire t a.document profile ops policy inputs = .ok l → RecordedFlags l) :
    ∃ l, acquire t a.document profile ops policy inputs = .ok l ∧
      Headers l.program (alloc.vec.Vec.deref a.deferred.text) ∧
      ∃ b, l.program.bodies.val[i.val]? = some b ∧ b.pending = true := by
  obtain ⟨l,start,acquired,built,item,body,b,f,k,read,ingress⟩ :=
    request_source call verdict arm
  obtain ⟨v,get,wait⟩ := flags l acquired r.item item
  rw [body] at get
  have inside := source_pending_region built read ingress get wait
  have used : start.regions.val ≠ [] := by
    intro empty
    simp [empty] at inside
  exact ⟨l,acquired,Headers.initial call verdict acquired built used,v,get,wait⟩

end RustM4.Clauses
