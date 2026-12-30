import Proofs.M4.SourceChildCredit

/-! The structural slot calculation and the caller's aggregate limit
meet at the actual successful response. Only the response being
inserted is charged here. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

def AppendCharge :=
  ∀ unit t cap profile d, ∀ g h : graph.Graph, parser.parse t cap profile = .ok d →
    Words.Indexed g.names → Lowering.Budget unit g t d →
    lower.append unit t d g = .ok (Lowering.baseOf unit g,h) →
    Host.Storage.cells h ≤ Host.Storage.cells g + additions d.tree ∧
    (∀ p, Narrow g p → Narrow h (p + laterSlots d.tree d.tree.bodies.val)) ∧
    ((∀ xs ∈ g.links.val, xs.val.length < Usize.max) →
      ∀ xs ∈ h.links.val, xs.val.length < Usize.max)

variable {g arena : graph.Graph} {l : Loader} {r : Request} {room : Room}
  {text : Imported.Text} {s : modules.source.Source} {sources : Sources}
  {root : graph.Instance} {a : graph.Algorithm} {left : Nat}

theorem SlotRoom.append (price : SlotPrice) (charge : AppendCharge)
    (prior : SlotRoom g (futureSlots l + 301))
    (cap : Capacity g (spare 380 l + 296))
    (saved : Saved l g r room text s sources) (clean : s.tree.diagnostics.errors.val = 0)
    (put : Placed (Imported.next l) s g arena root a left) :
    SlotRoom arena (futureSlots (logged l text sources)) := by
  obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
  have read := saved.parsed
  have bound := price _ _ _ _ read
  rw [RustM2.deref_val] at bound
  have same : s.text = text := congrArg modules.source.Source.text saved.entry
  rw [←same] at read
  have fit := Imported.budget (u := Imported.next l) read
    (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
  obtain ⟨delta,branch,links⟩ := charge _ _ _ _ _ _ _ read ready.indexed fit put.appended.1
  obtain ⟨size,⟨p,fan,width⟩,chains⟩ := prior
  have paid := saved_slots saved
  refine ⟨by omega,⟨_,branch p fan,?_⟩,links chains⟩
  unfold additions at bound
  omega

end RustM4.SourceAdmission.SourceBranches
