import Proofs.M4.SourceClosedClock

/-! Split a real closed-body report trace at any diagnostic. Its claim
must come from the corresponding detected occurrence and a successful
lookup. This is true even for the part of the trace beyond the sink's
display limit. -/

namespace RustM4.Configured.EvidenceClock

open Aeneas.Std katlang_kernel «structure» gain FirstUse

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {m : overlay.Map}
  {x y : Gains} {site : graph.Instance} {ns : List graph.Node}
  {seen : List graph.Name} {xs : List Notice}

/-- The two sides of the very same occurrence trace, including the
names already reported and the intermediate receiver evidence. -/
def PaidAt (g : graph.Graph) (s : scope.Scopes) (f : Facts) (m : overlay.Map)
    (site : graph.Instance) (ns : List graph.Node) (x : Gains) (seen : List graph.Name)
    (before : List Notice) (item : Notice) (after : List Notice) (y : Gains) : Prop :=
  ∃ left n right start middle finish, ∃ u : Use g s f n item.key item.edge,
    ns = left ++ n :: right ∧
    Order g s f m site left x seen before start ∧
    item.site = u.expr.site ∧ item.key ∉ (before.map Notice.key).reverse ++ seen ∧
    reports.detection.participates m f item.edge = .ok true ∧
    Gains.certain_miss start g s f site item.edge = .ok (true,middle) ∧
    Gains.settled middle g s f site item.key none = .ok (true,finish) ∧
    start.uses.meter.failure = none ∧ middle.uses.meter.failure = none ∧
    finish.uses.meter.failure = none ∧
    Order g s f m site right finish (item.key :: ((before.map Notice.key).reverse ++ seen)) after y

theorem source_notice_position (order : Order g s f m site ns x seen xs y)
    {before item after} (atItem : xs = before ++ item :: after) :
    PaidAt g s f m site ns x seen before item after y := by
  induction order generalizing before with
  | done => simp at atItem
  | skip ignore _ ih =>
    obtain ⟨left,n,right,a,b,c,u,rfl,earlier,rest⟩ := ih atItem
    exact ⟨_::left,n,right,a,b,c,u,rfl,.skip ignore earlier,rest⟩
  | repeated use mem _ ih =>
    obtain ⟨left,n,right,a,b,c,u,rfl,earlier,rest⟩ := ih atItem
    exact ⟨_::left,n,right,a,b,c,u,rfl,.repeated use mem earlier,rest⟩
  | wait use fresh gate _ ih =>
    obtain ⟨left,n,right,a,b,c,u,rfl,earlier,rest⟩ := ih atItem
    exact ⟨_::left,n,right,a,b,c,u,rfl,.wait use fresh gate earlier,rest⟩
  | first use fresh gate tail ih =>
    cases before with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj atItem
      have clear := source_gate_complete gate
      cases gate with
      | lookup participate miss settled =>
        exact ⟨[],_,_,_,_,_,use,rfl,.done,rfl,fresh,participate,miss,settled,clear.1,
          (source_evidence_settled settled).1,clear.2,tail⟩
    | cons h t =>
      obtain ⟨rfl,atTail⟩ := List.cons.inj atItem
      obtain ⟨left,n,right,a,b,c,u,rfl,earlier,rest⟩ := ih atTail
      refine ⟨_::left,n,right,a,b,c,u,rfl,.first use fresh gate earlier,?_⟩
      simpa only [List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append] using rest

theorem source_closed_evidence {prior out early late cap}
    (summary : Reporting.Summary prior early late cap)
    (call : reports.detection.closed g s f m site prior x = .ok (out,y))
    (space : ∀ row, f.summaries.val[site.val]? = some row →
      early.length + late.length + row.detected.val.length ≤ Usize.max) :
    ∃ row notices, f.summaries.val[site.val]? = some row ∧
      (notices.map Notice.key).Nodup ∧
      Reporting.Summary out early (late ++ notices.map (notice site)) cap ∧
      out.errors.val = prior.errors.val + notices.length ∧
      out.count.val = prior.count.val + notices.length ∧
      ∀ before item after, notices = before ++ item :: after →
        PaidAt g s f m site row.detected.val x [] before item after y := by
  obtain ⟨row,notices,stored,order,once,sink,errors,count⟩ := reported summary call space
  exact ⟨row,notices,stored,once,sink,errors,count,fun _ _ _ h => source_notice_position order h⟩

end RustM4.Configured.EvidenceClock
