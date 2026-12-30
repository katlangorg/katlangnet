import Proofs.M4.ImportOrdering

/-! A receipt records the written site even when publication fails.
Only completed children contribute to direct imports. Both the child's
completion and the parent's import edit preserve the source coordinates
of every splice already in the log. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k b : Loader} {req : Request} {u : graph.Unit}
  {src : modules.source.Source} {region : lower.Region} {doc : raw.Document}

namespace SourceLoadSplices

private theorem replace_sites {m : modules.source.Modules}
    (sites : SpliceSites m region doc) (entry : Recorded m u src) (t : modules.source.Source)
    (same : t.region = src.region) (tree : t.tree = src.tree) :
    SpliceSites (replace m u t) region doc := by
  intro e mem
  have site := sites e mem
  by_cases root : e.owner = 0#usize
  · rw [ite_eq_left root] at site ⊢
    exact site
  rw [ite_eq_right root] at site ⊢
  obtain ⟨s,base,read,placed,addr⟩ := site
  by_cases eq : e.owner = u
  · rw [eq] at read ⊢
    cases Option.some.inj (entry.2.symm.trans read.2)
    exact ⟨t,base,written entry t,same.trans placed,by rw [tree]; exact addr⟩
  exact ⟨s,base,Imported.other entry read eq t,placed,addr⟩

private theorem direct_log {owner : graph.Unit} (add : Direct l k owner u)
    (sites : SpliceSites l.state region doc) (ordered : SpliceOrder l.state.splices.val) :
    SpliceSites k.state region doc ∧ SpliceOrder k.state.splices.val := by
  cases add with
  | top => exact ⟨sites,ordered⟩
  | @edge _ _ s imports entry _ =>
    exact ⟨replace_sites sites entry {s with imports} rfl rfl,ordered⟩

private theorem receipt_log {cached : Bool} (receipt : Receipt l b req u cached)
    (sites : SpliceSites l.state region doc) (ordered : SpliceOrder l.state.splices.val)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = req.context.owner)
    (other : u ≠ req.context.owner)
    (atSite : if req.context.owner = 0#usize then
        SourceImage.Address region doc req.literal.node
      else ∃ s base, Recorded l.state req.context.owner s ∧ s.region = some base ∧
        SourceImage.Address base s.tree req.literal.node) :
    SpliceSites b.state region doc ∧ SpliceOrder b.state.splices.val := by
  refine ⟨?_,ordered.splice openParent other receipt⟩
  obtain ⟨spl,rfl,log⟩ := receipt
  intro e mem
  change e ∈ spl.val at mem
  rw [log] at mem
  rcases List.mem_append.mp mem with old|here
  · exact sites e old
  obtain rfl := List.mem_singleton.mp here
  exact atSite

end SourceLoadSplices

open SourceLoadSplices

theorem source_finish_splices {errors prior : Usize}
    (sites : SpliceSites l.state region doc)
    (ordered : SpliceOrder l.state.splices.val) (exactList : ExactImports l.state)
    (known : Events l.state) (entry : Recorded l.state u src) (openUnit : src.completed = false)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = req.context.owner)
    (other : u ≠ req.context.owner)
    (atSite : if req.context.owner = 0#usize then
        SourceImage.Address region doc req.literal.node
      else ∃ s base, Recorded l.state req.context.owner s ∧ s.region = some base ∧
        SourceImage.Address base s.tree req.literal.node)
    (charge : Receipt (cleared l req) b req u false)
    (step : Publication b req u src errors prior k) :
    SpliceSites k.state region doc ∧ SpliceOrder k.state.splices.val ∧ ExactImports k.state := by
  refine and_assoc.mp ⟨?_,exactList.publication known entry openUnit first charge step⟩
  obtain ⟨posted,order⟩ := receipt_log charge sites ordered openParent other atSite
  cases step with
  | failed => exact ⟨posted,order⟩
  | @saved v weight _ _ _ add =>
    obtain ⟨_,rfl,_⟩ := charge
    have kept := replace_sites posted entry (completed src v weight) rfl rfl
    exact direct_log add kept order

theorem source_reuse_splices {g h : graph.Graph} {n out : reports.Reports} {id : graph.Instance}
    (sites : SpliceSites l.state region doc)
    (ordered : SpliceOrder l.state.splices.val) (exactList : ExactImports l.state)
    (known : Events l.state) (entry : Recorded l.state u src) (done : src.completed = true)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = req.context.owner)
    (other : u ≠ req.context.owner)
    (atSite : if req.context.owner = 0#usize then
        SourceImage.Address region doc req.literal.node
      else ∃ s base, Recorded l.state req.context.owner s ∧ s.region = some base ∧
        SourceImage.Address base s.tree req.literal.node)
    (step : Reuse l g n req u src id k h out) :
    SpliceSites k.state region doc ∧ SpliceOrder k.state.splices.val ∧ ExactImports k.state := by
  refine and_assoc.mp ⟨?_,exactList.reuse known entry done step⟩
  cases step with
  | over => exact ⟨sites,ordered⟩
  | paid _ _ receipt _ add =>
    obtain ⟨posted,order⟩ := receipt_log receipt sites ordered openParent other atSite
    exact direct_log add posted order

end RustM4.SourceAdmission
