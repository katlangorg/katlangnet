import Relations.M4.HostCost

/-! Charges at the final validation stage are based on the full submitted
graph, even when some of it is not reachable. A declaration conflict or
duplicate is checked before that stage starts. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

def Oversized (g : graph.Graph) : Prop :=
  33554432 < nodeUnits g ∨ 134217728 < linkUnits g

/-- The host entry does not configure cancellation or a signature search.
Only three kinds of stop can come from its validation walk. -/
inductive ChargeLimit (g : graph.Graph) : budget.Stop → Prop where
  | source : Oversized g → ChargeLimit g .Source
  | work {k : Usize} : ¬ Oversized g →
      k.val = min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) →
      ChargeLimit g (.Work k)
  | storage {k : Usize} : ¬ Oversized g → k.val = 16777216 → ChargeLimit g (.Storage k)

structure Limits (g : graph.Graph) (v : admission.Verdict) : Prop where
  size : v = .Limit .Source ↔ Oversized g
  reason : ∀ stop, v = .Limit stop → ChargeLimit g stop

inductive AfterStructure (g : graph.Graph) : admission.Verdict → Prop where
  | conflict {c loc} : AfterStructure g (.Refused ⟨.Declaration c,loc⟩)
  | duplicate {m loc} : AfterStructure g (.Refused ⟨.Duplicate m,loc⟩)
  | checked {v} : Limits g v → AfterStructure g v

end RustM4.HostRules
