import Proofs.M4.SourceVisitChildren

/-! The depth used to justify memo reuse counts selected edges.
A skipped algorithm need not have any such height. The physical
layout still guarantees a stored body and space for its siblings. -/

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


def VisitLevel (g : graph.Graph) (i : graph.Node) (r : Network) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (h : Nat) : Prop :=
  ∀ f, Seen g keep (.Expr i) f →
    (available g f.part = true → Tall (Kid (selected g r)) h f.part) →
    ChildVisit g (selected g r) s keep R h f

include facts bounds layout start depth active nodes edges scan reg in
theorem visit_skipped {h : Nat} {f : Frame} (seen : Seen g keep (.Expr i) f)
    (skip : available g f.part = false) : ChildVisit g (selected g r) s keep R h f := by
  obtain ⟨node,_⟩ := visit_location facts bounds layout start active nodes edges seen
  obtain ⟨q,p,n⟩ := f
  simp only at node skip
  cases q with
  | Body j =>
    have kids := (edges _ node).1
    generalize r.children (.Body j) = arcs at kids
    cases kids with
    | @body _ a _ read _ _ =>
      have wait : a.pending = true := by simpa [available,read] using skip
      obtain ⟨seq,⟨_,tracked⟩,_⟩ :=
        source_tables facts bounds layout start depth active nodes edges scan
      intro k label state rest _ _ live _ stack _
      rcases Waiting.step facts.parents bounds active seq read wait tracked.valid reg live stack
        with stop|⟨z,calm⟩
      · exact .inl (stop.move rfl fun _ no => no.elim)
      exact .inr ⟨z,calm,Waiting.passes facts.parents bounds read wait p n⟩
  | _ => cases skip

include active in
theorem visit_smaller {h : Nat} {q : Part} {cs : List Frame}
    (here : Regions.OpenAt (selected g r) (.Expr i) q)
    (seen : Seen g keep (.Expr i) ⟨q,path,title⟩)
    (down : HostRules.Below g keep ⟨q,path,title⟩ cs)
    (tall : Tall (Kid (selected g r)) (h+1) q)
    (ind : VisitLevel g i r s keep R h) (empty : g.levels.val = []) (size : Remaining g) :
    ∀ c ∈ cs, ChildVisit g (selected g r) s keep R h c := by
  intro c mem
  apply ind c (seen.under down mem)
  intro yes
  have examined : Examined g i r q := .inl here
  obtain ⟨_,_,read,hit⟩ := examined.below empty size down mem
  obtain ⟨e,edge,eq⟩ := List.mem_map.mp (active_edge active here read hit yes)
  cases tall with
  | intro below => exact below _ ⟨e,edge,eq⟩

end RustM4.SourceAdmission
