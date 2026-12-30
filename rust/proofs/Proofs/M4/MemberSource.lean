import Proofs.M4.MemberImports
import Proofs.M4.MemberPrelude

/-! No parser invariant is needed for property owners. Every returning
acquisition starts in an empty arena, including recovery documents. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel

theorem acquisition_positions {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) :
    Listed l.program ∧ Distinct l.program := by
  unfold katlang_kernel.acquire at run
  obtain ⟨g,fresh,run⟩ := returned run
  obtain ⟨⟨_,u⟩,appendAll,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,v⟩,catalogue,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,z,_⟩,modules,run⟩ := returned run
  obtain ⟨⟨_,h⟩,recovery,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  have lowered : Tracking.State g u := Tracking.append _ _ _ _ ⟨empty g fresh,id⟩ _ appendAll
  have installed : Tracking.State g v := Tracking.install _ _ lowered _ catalogue
  have joined : Tracking.State g z := Tracking.load _ _ _ _ _ _ installed _ modules
  have done := Tracking.slot joined _ recovery
  exact ⟨done.1,done.2 (Tracking.initial fresh)⟩

theorem acquired {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) :
    Listed l.program :=
  (acquisition_positions run).1

theorem distinct_slots {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) :
    Distinct l.program :=
  (acquisition_positions run).2

end RustM4.SourceImage.PropertyOwners
