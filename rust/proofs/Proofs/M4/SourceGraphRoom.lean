import Proofs.M4.SourceGraphBounds
import Proofs.M4.ImportPrice

/-! The address inequalities supply the capacity used in the loader proofs.
The spelling index and written identities are separate invariants. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel
open SourceImage.Imported

variable {g h : graph.Graph} {p : budget.Policy}

theorem copy_load_room (fits : Fits g p) (part : CopyPrefix g h)
    (chains : g.links.val.length ≤ g.nodes.val.length)
    (issued : g.next_identity.val ≤ 2 * g.bodies.val.length)
    {used extra sent more headers payload : Nat}
    (words : g.names.words.val.length ≤ headers + 512 + price used sent)
    (lengths : used + extra ≤ 8388608) (count : sent + more ≤ 256)
    (caller : (16 * headers + 2 * payload : Nat) ≤ Usize.max)
    (indexed : Words.Indexed h.names) (counted : Lowering.Counted h) :
    Capacity h (price extra more + 1) := by
  obtain ⟨space,links⟩ := copy_load_space fits part chains issued words lengths count caller
  exact ⟨⟨indexed,counted,space⟩,links⟩

/-- Spend one request on failure even when no document was appended. -/
theorem failed_request {amount : Nat} {names : graph.Names} {id word}
    (cap : Capacity g (amount + 296)) (ins : Words.Inserted g.names names id word) :
    Capacity {g with names} amount :=
  cap.interned (by omega) ins

end RustM4.Configured.SourceGraphRoom
