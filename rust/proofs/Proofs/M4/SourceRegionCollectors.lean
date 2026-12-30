import Proofs.M4.SourceRegionMembers
import Proofs.M4.SourceRegionPut

/-! The member table needed by a region union is indexed by the
level of the part itself. Every such level is submitted, independently
of the alias marks. The two collectors still need their own proofs. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules
open HostRules.Regions

def RegionCollectors (g : graph.Graph) (r : Network) (i : graph.Node)
    (s : admission.order.Order) : Prop :=
  Ownership.Aligned s.members →
  ∀ links, Tracks g links → ∀ p xs ys, s.after.val = xs ++ p::ys →
    OpenAt (selected g r) (.Expr i) p →
    Children g true p (r.children p) → (r.children p).length ≤ Usize.max →
    (∀ j, level p = some j → Declares g s.members j) →
    ∀ t, Storage g (selected g r) (.Expr i) t xs →
      (∀ e ∈ r.children p, ∃ k ns, ReadsAt t e.part k ns ∧
        (∀ n ∈ ns, Used g (selected g r) (.Expr i) n) ∧
        (available g e.part = false → k = 0#usize ∧ ns = [])) →
      (∀ n, Input g (selected g r) t p n ↔ Input g r t p n) →
      Relevant g p → ∀ m k a z,
        ((∃ j, p = .Body j) ∧ admission.regions.Regions.union t g s links p m = .ok (k,a,z) ∨
         (∀ j, p ≠ .Body j) ∧ admission.regions.Regions.below t g s links p m = .ok (k,a,z)) →
        Collected g (selected g r) (.Expr i) t p m k a z

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))

include facts bounds layout start depth active nodes edges

variable {s : admission.order.Order} (scan : admission.order.declarations g (.Expr i) = .ok s)

include scan

theorem region_step (collect : RegionCollectors g r i s) : RegionStep g r i s := by
  obtain ⟨aligned,names⟩ := source_member_index g id v i acc facts bounds d r
    layout start depth active nodes edges s scan
  intro links tracked p xs ys order here fresh earlier t u m w before rows input call
  have known : ∀ j, level p = some j → Declares g s.members j := by
    intro j h
    cases p <;> simp only [level,reduceCtorEq,Option.some.injEq] at h
    subst j
    exact names _ ⟨_,here.2,rfl⟩
  have mem := (List.mem_filter.mp here.1).1
  obtain ⟨children,perm⟩ := edges p mem
  have cap := perm.length_eq.le.trans (layout.bounded p (nodes ▸ mem))
  refine put_region order fresh earlier before ?_ call
  intro rel
  exact collect aligned links tracked p xs ys order here children cap known t before.storage
    rows input rel m

end RustM4.SourceAdmission
