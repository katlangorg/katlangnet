import Proofs.M4.SourceRootScan
import Proofs.M4.SourceWrittenCall
import Proofs.M4.SourceWaitingSources

/-! Every static load needs an address in its own document. A bound
on the entire lowered graph would also include assignment projections
and the native namespace. Exclude both before recording the site. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def SiteLocations (o : Origin) (l : Loader) (todo : List Step) :=
  ∀ task ∈ todo, ∀ key, (directive task).form = .Static key →
    Located o l.state (match task with | .Visit c _ => c | .Complete r _ _ => r.context)
      (pendingNode task)

variable {o : Origin} {l k : Loader} {g h v : graph.Graph} {x : Step}
  {price : Nat} {n : reports.Reports} {todo : List Step}

theorem scan_address {unit t d root key xs}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (append : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (keep : Lowering.Keeps h.nodes.val v.nodes.val)
    (region : Discovery.Region g v root)
    (upper : ∀ i, Needed v root (.row i) → i.val < v.nodes.val.length → i.val < h.nodes.val.length)
    (scan : modules.discover.sites v key (Imported.start root) = .ok xs) :
    ∀ site ∈ xs.val, ∀ url, site.form = .Static url →
      SourceImage.Address (Lowering.baseOf unit g) d site.node := by
  intro site hit url fixed
  obtain ⟨reached,inside⟩ := source_site_reachable region.edges region.readable scan site hit
  obtain ⟨f,item,args,a,b,c,e,_,_,_,call,read,_⟩ := source_static_call scan site hit url fixed
  exact source_written_call (v := v) (n := site.node) index fit append keep
    (region.fresh _ reached) (upper _ reached inside) call read

theorem root_budget {t cap profile d}
    (read : parser.parse t cap profile = .ok d) (first : graph.Graph.empty = .ok g) :
    Words.Indexed g.names ∧ Lowering.Budget 0#usize g t d := by
  obtain ⟨_,_,again,empty,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (read.symm.trans again)
  cases Result.ok_injective (first.symm.trans empty)
  obtain ⟨_,initial,index,_⟩ := Lowering.start
  cases Result.ok_injective (first.symm.trans initial)
  exact ⟨index,budget⟩

theorem SiteLocations.initial (one : SeparatedRoot) (first : Departure price o l g n todo) :
    SiteLocations o l todo := by
  cases first with
  | @start t cap empty lowered root a reports prior names xs fit _ read clean stage eq
      hit found _ init built scan linked w _ =>
    obtain ⟨region,_,upper⟩ := root_scan fit read (one t cap o.profile o.doc read clean)
      stage hit built.names
    obtain ⟨index,budget⟩ := root_budget read stage.first
    intro task mem url static
    obtain ⟨site,inside,rfl⟩ := List.mem_map.mp mem
    change SourceImage.Address o.region o.doc site.node
    rw [eq]
    exact scan_address (v := {o.graph with names}) index budget stage.appended stage.ready.holds.1
      region (fun i path _ => upper i path) scan site inside url static

theorem Located.later {c node} (whereAt : Located o l.state c node) (later : RetainedBy l k x) :
    Located o k.state c node := by
  unfold Located at whereAt ⊢
  split <;> rename_i eq
  · rwa [ite_eq_left eq] at whereAt
  rw [ite_eq_right eq] at whereAt
  obtain ⟨s,base,read,region,addr⟩ := whereAt
  obtain ⟨t,record,same⟩ := later.sources _ _ read
  exact ⟨t,base,record,same.region.trans region,by rw [same.tree]; exact addr⟩

theorem SiteLocations.tail (prior : SiteLocations o l (x :: todo)) (later : RetainedBy l k x) :
    SiteLocations o k todo := by
  intro y mem key static
  exact Located.later (prior y (List.mem_cons_of_mem _ mem) key static) later

end RustM4.SourceAdmission.SourceBranches
