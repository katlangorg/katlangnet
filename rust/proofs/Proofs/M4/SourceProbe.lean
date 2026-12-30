import Proofs.M4.SourcePathStep
import Proofs.M4.SourceSharing

/-! A selected visit can rely on sharing at that part. The validator
sees exactly the mark from the selected tour even if the global index
also contains a skipped pending body. -/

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

theorem source_part {s : admission.order.Order}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (q : Part) :
    (q ∈ s.after.val ↔ Reached (selected g r) (.Expr i) q) ∧
      (q ∈ s.after.val → available g q = true) := by
  have seq := source_sequence facts bounds layout start depth active nodes edges scan
  obtain ⟨_,tour,_⟩ := seq.visit
  have mem : q ∈ _ ↔ q ∈ s.after.val := (seq.same _ tour).mem_iff
  exact ⟨mem.symm.trans (tour.exact q),
    fun hit => (List.mem_filter.mp (Labels.included active tour (mem.mpr hit))).2⟩

theorem probe_at {s : admission.order.Order} {q : Part}
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (seen : Reached (selected g r) (.Expr i) q)
    {state : Validation} {k : Usize} {p : Path} {n : Nat}
    (width : Regions.Width state.regions n)
    (reg : Regions.Storage g (selected g r) (.Expr i) state.regions s.after.val)
    (memo : Memo state.visited state.clock) (live : state.clock.failure = none)
    (needs : ∀ a, Regions.Free state.regions q a ↔ Regions.External g (selected g r) a q)
    (aligned : Ownership.Aligned s.members)
    (known : ∀ j ∈ p, Declares g s.members j)
    (code : Coded state.chains.slots.val k p) :
    ∃ b t w, admission.validation.Validation.first state s q k =
      .ok (b,{state with visited := t,clock := w}) ∧
      HostRules.Lookup g (selected g r) (.Expr i) state q p b t w ∧
      ProbeCost g (selected g r) (.Expr i) state q p b t w n := by
  obtain ⟨whereAt,enabled⟩ := source_part facts bounds layout start depth active nodes edges scan q
  have position := whereAt.mpr seen
  obtain ⟨shared,multiple⟩ := source_sharing facts bounds layout start depth active nodes edges scan
  exact priced_first_at width shared (multiple q (enabled position)) aligned reg memo live
    position needs known code

end RustM4.SourceAdmission
