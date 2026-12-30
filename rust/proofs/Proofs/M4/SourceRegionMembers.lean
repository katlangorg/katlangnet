import Proofs.M4.SourceMemberIndex
import Proofs.M4.SourceProbe

/-! Supply the member and region facts at a selected visit. The
declaration scan gives a row for each submitted owner. This is
separate from agreement of the free-name lists and from the meter
and stack invariants of the validator. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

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

theorem member_lookup (j : graph.Instance) (n : graph.Name)
    (owner : Submitted g (selected g r) (.Expr i) j) :
    ∃ answer, scope.Index.get s.members j n = .ok answer ∧
      ((answer = none ∧ declared g j n = none) ∨
       ∃ m p, answer = some m ∧ g.members.val[m.val]? = some p ∧
         declared g j n = some p.body) := by
  obtain ⟨aligned,names⟩ := source_member_index g id v i acc facts bounds d r
    layout start depth active nodes edges s scan
  obtain ⟨answer,read,spec⟩ := Ownership.indexed aligned j n
  exact ⟨answer,read,names j owner n answer spec⟩

theorem path_members {path : Path} (submitted : ∀ j ∈ path, Submitted g (selected g r) (.Expr i) j) :
    Ownership.Aligned s.members ∧ ∀ j ∈ path, Declares g s.members j := by
  obtain ⟨aligned,names⟩ := source_member_index g id v i acc facts bounds d r
    layout start depth active nodes edges s scan
  exact ⟨aligned,fun j h => names j (submitted j h)⟩

theorem source_region {path : Path} {c : Chains} {k : Usize}
    (submitted : ∀ j ∈ path, Submitted g (selected g r) (.Expr i) j)
    (code : Coded c.slots.val k path) (names : Slice graph.Name) (clock : Meter) :
    ∃ a w, admission.aliases.Chains.region c s names k clock = .ok (a,w) ∧
      Advances clock w ∧ Regions.Preserves g names.val c.slots.val path a := by
  obtain ⟨aligned,known⟩ := path_members facts bounds layout start depth active nodes edges scan submitted
  exact Regions.region aligned known code names clock

theorem retained_region {path : Path} {c : Chains} {k : Usize} {keep : graph.Instance → Bool}
    (marks : Listing s keep) (owners : KeptPath keep path)
    (code : Coded c.slots.val k path) (names : Slice graph.Name) (clock : Meter) :
    ∃ a w, admission.aliases.Chains.region c s names k clock = .ok (a,w) ∧
      Advances clock w ∧ ∃ q, Coded c.slots.val a q ∧
        Regions.Cut g (fun n => n ∈ names.val) path q ∧ KeptPath keep q := by
  have inside := path_submitted facts bounds layout start depth active nodes edges scan marks owners
  obtain ⟨a,w,run,adv,q,held,cut⟩ :=
    source_region facts bounds layout start depth active nodes edges scan inside code names clock
  exact ⟨a,w,run,adv,q,held,cut,owners.cut cut⟩

theorem source_first {q : Part} {state : Validation} {k : Usize} {path : Path} {n : Nat}
    {keep : graph.Instance → Bool} (marks : Listing s keep)
    (seen : Reached (selected g r) (.Expr i) q)
    (width : Regions.Width state.regions n)
    (reg : Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val)
    (live : Live g keep state.regions state)
    (needs : ∀ a, Regions.Free state.regions q a ↔ Regions.External g (selected g r) a q)
    (owners : KeptPath keep path) (code : Coded state.chains.slots.val k path) :
    ∃ b t w, admission.validation.Validation.first state s q k =
      .ok (b,{state with visited := t,clock := w}) ∧
      HostRules.Lookup g (selected g r) (.Expr i) state q path b t w ∧
      ProbeCost g (selected g r) (.Expr i) state q path b t w n := by
  have inside := path_submitted facts bounds layout start depth active nodes edges scan marks owners
  obtain ⟨aligned,known⟩ := path_members facts bounds layout start depth active nodes edges scan inside
  exact probe_at facts bounds layout start depth active nodes edges scan seen width reg live.memo
    live.clean needs aligned known code

end RustM4.SourceAdmission
