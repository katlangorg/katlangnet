import Proofs.M4.SourceScheduledReportsStage
import Proofs.M4.SourceScheduledReportsTwin
import Proofs.M4.SourceChoosingRefs

/-! The settled facts and the places of the walk stay good when the rewrite
adds expressions to the program. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std Result katlang_kernel Ownership
open SourceScheduledSettlement (Tall Written Summed Refers Selected Routed Spaced Provided Linked Ended Within)

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {R : graph.Node → Prop}

/-- A bounded height stays when expressions are added. -/
theorem taller (nodes : g.nodes.val <+: p.nodes.val) (names : p.names = g.names)
    (count : p.bodies.val.length = g.bodies.val.length) {k : Nat} {n : graph.Node}
    (h : Tall g k n) : Tall p k n := by
  induction h with
  | intro read _ _ member words block grace dot =>
    exact .intro (ahead nodes read) grace dot (names ▸ member) (names ▸ words) (count ▸ block)

private theorem summed (nodes : g.nodes.val <+: p.nodes.val) (names : p.names = g.names)
    (count : p.bodies.val.length = g.bodies.val.length) {x : «structure».Summary}
    (h : Summed g x) : Summed p x := by
  refine ⟨fun n eq => taller nodes names count (h.row n eq),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have := h.link; unfold Linked at *; rwa [count]
  · have := h.endpoint; unfold Ended at *; rwa [count]
  · have := h.surface; unfold Spaced at *; rwa [count]
  · have := h.direct; unfold Spaced at *; rwa [count]
  · have := h.target; unfold Within at *; rwa [count]
  · have := h.wait; unfold Within at *; rwa [count]
  · rw [count]; exact h.providers
  · exact fun q hit => (h.inputs q hit).trans_le nodes.length_le

private theorem refers (members : p.members = g.members)
    (count : p.bodies.val.length = g.bodies.val.length) {x : «structure».Reference}
    (h : Refers g x) : Refers p x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h.resolution; unfold Selected at *; rwa [members]
  · have := h.route; unfold Routed at *; rwa [members]
  · have := h.receiver; unfold Spaced at *; rwa [count]
  · have := h.written; unfold Within at *; rwa [count]
  · have := h.provider; unfold Provided at *; rwa [count]

/-- What selection reads before the rewrite can be read after it. -/
theorem grown (w : SourceChoosing.World g s f t R) (nodes : g.nodes.val <+: p.nodes.val)
    (same : Access.Placement.Stable g p)
    (outputs : ∀ a ∈ p.bodies.val, a.output.val < p.rows.val.length) :
    SourceChoosing.World p s f u R := by
  have count := same.fixed.length
  have older {n e} (h : R n) (read : p.nodes.val[n.val]? = some e) : g.nodes.val[n.val]? = some e := by
    have here := List.getElem?_eq_getElem (w.sources.walk n h).low
    cases Option.some.inj ((ahead nodes here).symm.trans read)
    exact here
  exact {
    sources := ⟨w.sources.low,fun n h => taller nodes same.names count (w.sources.walk n h),
      fun n e m a b h read => w.sources.grace n e m a b h (older h read),
      fun n e m r h read => w.sources.call n e m r h (older h read),
      fun n e m k x o c h read => w.sources.dot n e m k x o c h (older h read)⟩
    members := by rw [same.members,count]; exact w.members
    outputs := outputs
    levels := w.levels.trans count.symm
    parents := by rw [count]; exact w.parents
    entered := by rw [same.members]; exact w.entered
    owners := by rw [count]; exact w.owners
    summaries := w.summaries.trans count.symm
    summed := fun x hit => summed nodes same.names count (w.summed x hit)
    refers := fun x hit => refers same.members count (w.refers x hit)
    recovered := by rw [same.members]; exact w.recovered
    visible := by rw [count]; exact w.visible }

theorem kept_on {h : graph.Graph} (nodes : h.nodes.val <+: p.nodes.val)
    (places : ∀ (i : Nat) (x : overlay.Place), t.places.val[i]? = some x →
      ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.origin = x.origin ∧ y.detected = x.detected)
    {n : graph.Node} (w : SourceChoosing.Kept h t R n) : SourceChoosing.Kept p u R n := by
  obtain ⟨low,x,read,known⟩ := w
  obtain ⟨y,other,same,_⟩ := places _ _ read
  exact ⟨low.trans_le nodes.length_le,y,other,fun m eq => known m (same ▸ eq)⟩

end RustM4.Configured.SourceScheduledReports
