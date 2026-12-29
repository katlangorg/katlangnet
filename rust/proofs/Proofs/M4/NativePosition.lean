import Proofs.M4.NativeBinders

/-! The two-stage relation uses the actual input to signature storage.
Coordinates come from the extracted graph allocation and start at zero. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Host.Input

variable {g : graph.Graph} {args : List Argument} {v : RustM2.Vec graph.Pattern}

private theorem capture (id i : Usize) (x : Item) (n : graph.Name) (mode : graph.Mode)
    (raw : item .New x = ⟨.Bind ⟨.New,none,n,mode,none,false,0#usize⟩,none,none⟩) :
    item (.Formal id i) x = ⟨.Bind ⟨.Formal id i,none,n,mode,none,false,0#usize⟩,none,none⟩ := by
  rcases x with ⟨head,span⟩
  cases head <;> simp [item,kind] at raw
  simp [item,kind,raw]

theorem positions {id j ys} {xs : List Item}
    (raw : List.Forall₂ (Formal g) args (xs.map (item .New)))
    (installed : Formals id j xs ys) :
    Positioned id j (xs.map (item .New)) ys := by
  induction installed generalizing args with
  | empty => exact .empty
  | @next i x xs ys _ ih =>
    cases raw with
    | cons first rest =>
      obtain ⟨n,_,eq⟩ := first
      have same := capture id i x n _ eq
      rw [List.map_cons,eq,same]
      exact .next (ih rest)

theorem registered (raw : List.Forall₂ (Formal g) args v.val)
    (room : g.patterns.val.length < Usize.max) :
    ∃ id h ps, graph.Graph.signature g v = .ok (id,h) ∧
      id.val = g.patterns.val.length ∧ h.patterns.val = g.patterns.val ++ [ps] ∧
      h.patterns.val[id.val]? = some ps ∧ h = {g with patterns := h.patterns} ∧
      List.Forall₂ (Formal h) args v.val ∧ Positioned id 0 v.val ps.val := by
  obtain ⟨id,h,xs,run,eq,frame,pos,ps,stored,placed⟩ := numbered raw room
  refine ⟨id,h,ps,run,pos,stored,by simp [pos,stored],frame,?_,?_⟩
  · rw [frame]
    exact raw
  · rw [eq] at raw ⊢
    exact positions raw placed

end RustM4.SourceImage.Allocation
