import Proofs.M4.AliasSubmission

namespace RustM4.Host.AliasPair

open Aeneas.Std katlang_kernel

set_option maxHeartbeats 30000000 in
set_option cbv.maxSteps 1100000 in
set_option maxRecDepth 8192 in
theorem refused : verdict true =
    .ok (.Refused ⟨.AliasCycle 2#usize,some ⟨0#usize,⟨44#usize,45#usize⟩⟩⟩) := by
  rcases System.Platform.numBits_eq with h|h <;> cbv

end RustM4.Host.AliasPair
