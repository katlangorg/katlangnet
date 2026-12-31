import Proofs.M4.SourcePendingLoad
import Proofs.M4.SourceRequestedHeaders

/-! The last body reserved at acquisition is for recovery. It comes
after the bodies the loader marked as waiting. An actual request
therefore witnesses a nonempty region table at the initial build. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem recorded_flags {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l) : RecordedFlags l := by
  rw [acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro x mem
  obtain ⟨b,read,pending⟩ := source_pending_load load x mem
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨v,push,slot⟩ := returned slot
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective slot)
  refine ⟨b,?_,pending⟩
  change v.val[x.body.val]? = some b
  rwa [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]

theorem Headers.entered {t cap profile ops policy inputs a i r}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some .Admitted) (arm : EnteredArm a i r) :
    ∃ l, acquire t a.document profile ops policy inputs = .ok l ∧
      Headers l.program (alloc.vec.Vec.deref a.deferred.text) ∧
      ∃ b, l.program.bodies.val[i.val]? = some b ∧ b.pending = true :=
  Headers.requested call verdict arm fun _ => recorded_flags

end RustM4.Clauses
