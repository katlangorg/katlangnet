import Proofs.M4.MemberImports
import Proofs.M4.MemberPrelude

/-! No parser invariant is needed for property owners. Every returning
acquisition starts in an empty arena, including recovery documents. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel

theorem acquired {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) :
    Listed l.program := by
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
  have lowered : Listed u := append _ _ _ _ (empty g fresh) _ appendAll
  have installed : Listed v := install _ _ lowered _ catalogue
  have joined : Listed z := load _ _ _ _ _ _ installed _ modules
  exact slot joined _ recovery

end RustM4.SourceImage.PropertyOwners
