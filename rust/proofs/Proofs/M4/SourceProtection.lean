import Proofs.M4.SourceBodyVisit
import Proofs.M4.RegionReach

/-! Transport free alias heads through the selected source graph.
The current body's declared head can stop the outward lookup only
when that body is actually retained in the validator's path. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {i : graph.Node} {r : Network} {p q : Part}
    {R : Store} {n : graph.Name} {j : graph.Instance} {keep : graph.Instance → Bool}

theorem active_child (active : Active g i r) (here : OpenAt r (.Expr i) p)
    (edge : q ∈ destinations r p) : OpenAt r (.Expr i) q := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
  exact ⟨active.closed _ here.1 e mem,.next here.2 edge⟩

theorem external_used (active : Active g i r) (here : OpenAt r (.Expr i) p)
    (need : External g r n p) : Used g r (.Expr i) n := by
  induction need with
  | direct _ _ lead => exact ⟨_,here.1,here.2,lead⟩
  | childHead _ _ edge _ ih =>
    exact ih (active_child active here (List.mem_map.mpr ⟨_,edge,rfl⟩))

variable (active : Active g i r)
    (needs : ∀ q, Reached r (.Expr i) q → ∀ n, Free R q n ↔ External g r n q)
    (marks : ∀ j, keep j = true ↔ Listed g r (.Expr i) j)

include active needs marks in
theorem source_protects (here : OpenAt r (.Expr i) (.Body j))
    (input : Input g r R (.Body j) n) : Protected g keep (Incoming g R) j n := by
  by_cases reset : rooted g j = true
  · exact .inl reset
  have child {e} (edge : e ∈ r.children (.Body j)) (free : Free R e.part n) :
      External g r n e.part :=
    (needs _ (.next here.2 (List.mem_map.mpr ⟨e,edge,rfl⟩)) n).mp free
  by_cases hidden : Hidden g (some j) n
  · obtain ⟨_,eq,decl⟩ := hidden
    cases eq
    have used : Used g r (.Expr i) n := by
      rcases input with own|⟨e,edge,free⟩
      · exact ⟨_,here.1,here.2,own⟩
      exact external_used active (active_child active here (List.mem_map.mpr ⟨e,edge,rfl⟩))
        (child edge free)
    exact .inr (.inl ⟨(marks j).mpr (used.listed ⟨_,here.2,rfl⟩ decl),decl⟩)
  refine .inr (.inr ⟨reset,(needs _ here.2 n).mpr ?_⟩)
  rcases input with own|⟨e,edge,free⟩
  · exact .direct reset hidden own
  exact .childHead reset hidden edge (child edge free)

include needs in
theorem external_up (here : OpenAt r (.Expr i) p) (live : Relevant g p)
    (empty : level p = none) (edge : q ∈ destinations r p) (needed : Free R q n) :
    Free R p n := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
  refine (needs _ here.2 n).mpr (.childHead live ?_ mem
    ((needs _ (.next here.2 edge) n).mp needed))
  rintro ⟨_,eq,_⟩
  rw [empty] at eq
  contradiction

end RustM4.SourceAdmission
