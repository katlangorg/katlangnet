import Proofs.M4.SourceVisitCurrent

/-! Every selected visit follows a strictly decreasing height until
it reaches a skipped child or a leaf. Two producer obligations remain
independent of this induction, namely availability of alias definitions
and the head and alias checks on a fresh algorithm visit. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

variable {g : graph.Graph} {id : graph.Instance}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Prepared g id i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    {s : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    {state : Validation} {rest : List Job} {k : Usize} {path : Path} {title : Option graph.Name}

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_levels (vis : VisitNames g i r R keep) (checks : AlgorithmChecks g i r s keep R)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true) :
    ∀ h, VisitLevel g i r s keep R h := by
  intro h
  induction h with
  | zero =>
    intro f seen tall
    cases yes : available g f.part with
    | true => cases tall yes
    | false =>
      exact visit_skipped facts bounds layout start depth active nodes edges scan reg seen yes
  | succ h ih =>
    rintro ⟨q,path,title⟩ seen tall
    cases yes : available g q with
    | false =>
      exact visit_skipped facts bounds layout start depth active nodes edges scan reg seen yes
    | true =>
      exact visit_current facts bounds layout start depth active nodes edges scan marks reg
        vis checks targets ih seen yes (tall yes)

theorem visit_root (needs : ∀ q, Reached (selected g r) (.Expr i) q → ∀ n,
    Regions.Free R q n ↔ Regions.External g (selected g r) n q)
    (checks : AlgorithmChecks g i r s keep R)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true) :
    BodyVisit g id i r s keep R := by
  have vis := visit_names facts bounds layout start depth active nodes edges scan marks reg needs
  intro a _ _ _ seen h room tall y t out live sound stack run ok
  have visit : ChildVisit g (selected g r) s keep R h ⟨.Body id,[],none⟩ :=
    visit_levels facts bounds layout start depth active nodes edges scan marks reg
      vis checks targets h _ seen (fun _ => tall)
  exact (visit (v := y) (k := 0#usize) (label := none) .nil .none live sound stack
    (by simp only [List.length_cons,List.length_nil]; omega)).imp_left (visit_running run ok)

end RustM4.SourceAdmission
