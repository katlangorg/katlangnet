import KatLangArityLaws.ActivationChainBinder

open KatLang.ActivationChainMinting

namespace KatLang.ActivationChainWalk

/-- View targets contain only original cell addresses. They introduce no activation. -/
theorem viewTargets_minted {w : MintWorld} {targets : List NeedPattern} {positions : List Nat} :
    minted w (viewTargetValues targets positions) := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact True.intro

end KatLang.ActivationChainWalk
