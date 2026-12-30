import Proofs.M4.SourceLoadTargets
import Proofs.M4.SourceLoadDispatch
import Proofs.M4.SourceLoadPublish
import Proofs.M4.SourceLoadEvents

/-! A selected spelling fixes the cache slot even when other resources
have identical contents. A fetch can install a new source and set its
active bit, but it never publishes a cache entry. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure Registry (inputs : modules.source.Inputs) (l : Loader) : Prop where
  keys : ∀ key t, Ownership.Entry l.targets key 0#usize t →
    Ownership.Entry l.targets t.url 0#usize t
  files : Cached inputs.resources.val l

variable {l k : Loader} {g h : graph.Graph} {inputs : modules.source.Inputs}
    {r : Request} {item : SourceImage.Resource}
    {units ids : List graph.Unit} {todo tasks : List Step} {n out : reports.Reports}

theorem Registry.start {cfg names}
    (call : Loader.new g cfg inputs = .ok (l,{g with names}))
    (built : Resources.Built g cfg inputs l names) : Registry inputs l :=
  ⟨source_target_canonical call,Cached.start built⟩

theorem Registry.move (prior : Registry inputs l) (slots : k.cached = l.cached)
    (keys : k.targets = l.targets) (src : k.state.sources = l.state.sources)
    (log : k.state.splices = l.state.splices) : Registry inputs k :=
  ⟨by rw [keys]; exact prior.keys,prior.files.move slots keys src log⟩

theorem Registry.fetch (prior : Registry inputs l)
    (step : Fetch l g n r item units todo k h out ids tasks)
    (extra : ∃ xs, k.state.sources.val = l.state.sources.val ++ xs ∧ xs.length ≤ 1 ∧
      ∀ a ∈ xs, a.completed = false ∧ a.imports.val = []) : Registry inputs k := by
  obtain ⟨_,_,log,_,_,keys,_⟩ := fetch_fields step
  refine ⟨by rw [keys]; exact prior.keys,prior.files.append ?_ keys log extra⟩
  cases step with
  | depth | count | nested => rfl
  | request _ _ _ _ answer =>
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => rfl
    | source reply =>
      cases reply with
      | length | aggregate | invalid | deep => rfl
      | entered _ _ _ _ _ _ _ _ eq => rw [eq]; rfl

theorem Selected.canonical {x t w} {s : modules.source.Source}
    (sel : Selected l g inputs x t w item) (prior : Registry inputs l)
    (url : t.url = s.url) (source : item.response = .Source s.text) :
    Canonical inputs.resources.val l s t := by
  obtain ⟨key,_,_,get⟩ := sel.written
  exact ⟨by rw [←url]; exact prior.keys key t get,url,item,sel.atIndex,source⟩

end RustM4.SourceAdmission.SourceBranches
