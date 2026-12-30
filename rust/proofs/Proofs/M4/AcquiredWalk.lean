import Proofs.M4.ScopeAddresses
import Proofs.M4.LoadedScopes
import Proofs.M4.WiringWalk

/-! The loader retains a root in the original body's interval.
The structural test therefore needs only the internal edges of
the completed graph, regardless of how many units were spliced. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

theorem first_walk {t cap profile ops d inputs l}
    (read : parser.parse t cap profile = .ok d)
    (image : Acquired t d profile ops inputs l)
    (edges : Edges l.program) : Absent.Walk l := by
  unfold Absent.Walk
  cases root : l.root with
  | none => exact ⟨none,rfl,fun _ => rfl,by simp⟩
  | some id =>
    obtain ⟨_,_,_,get⟩ := image.position read root
    obtain ⟨d,reason,view,same,answer,exactly,fault⟩ :=
      edges.source id (List.getElem?_eq_some_iff.mp get).choose l.modules.enabled
    refine ⟨reason,answer,by simp,?_⟩
    intro x hit
    cases Option.some.inj hit
    exact ⟨d,view,same,exactly,fault⟩

end RustM4.Configured
