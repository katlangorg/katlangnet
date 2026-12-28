import Proofs.M4.DeclarationsRun
import Proofs.M4.DuplicateName
import Proofs.M4.Priority

/-! Distinct declaration identities discharge the first comparison
without allocating a catalog. The first repeated name is selected
from the actual encounter order, with the site of its second occurrence. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {m : graph.Member}

theorem located {p} (hit : sameLevel g p = some m) :
    ∃ a, g.members.val[m.val]? = some a := by
  unfold sameLevel Duplicate.candidate at hit
  obtain ⟨entry,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨t,_,look⟩ := List.mem_filterMap.mp (Duplicate.found found)
  unfold site at look
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp look
  exact ⟨a,ok⟩

theorem repeated (hit : xs.findSome? (sameLevel g) = some m) :
    ∃ a, g.members.val[m.val]? = some a := by
  induction xs with
  | nil => cases hit
  | cons p tail ih =>
    cases get : sameLevel g p with
    | none => exact ih (by simpa [List.findSome?,get] using hit)
    | some y =>
      have eq : y = m := by simpa [List.findSome?,get] using hit
      exact located (eq ▸ get)

theorem withoutCopies {e : host.Entry} {s : Order} {acc : Slice host.Access}
    {ps : Slice graph.Parent}
    (tokens : admission.provenance.verify g ps = .ok none)
    (read : admission.order.declarations g (Admit.start e) = .ok s)
    (sequence : Sequence g d (Admit.start e) s)
    (walk : Tour d [] [Admit.start e] xs)
    (different : (stamps g xs).Nodup) :
    (xs.findSome? (sameLevel g) = none →
      admission.identified g acc e ps = admission.validation.check g s (Admit.start e)) ∧
    (∀ m, xs.findSome? (sameLevel g) = some m →
      ∃ a, g.members.val[m.val]? = some a ∧
        admission.identified g acc e ps = .ok (.Refused ⟨.Duplicate m,a.site⟩)) := by
  have facts := (unique sequence walk).2
  have noConflict : admission.declarations.conflict g acc s = .ok none := by
    simp [admission.declarations.conflict,facts.collision.mpr different]
  rw [admission.identified,tokens,bind_ok]
  simp only [Admit.part,bind_ok,read,noConflict,facts.duplicate]
  constructor
  · intro missing;rw [missing]
  intro m hit
  obtain ⟨a,get⟩ := repeated hit
  exact ⟨a,get,by simp [hit,(Admit.property_iff g _ _).mpr get]⟩

end RustM4.Admit.Walk
