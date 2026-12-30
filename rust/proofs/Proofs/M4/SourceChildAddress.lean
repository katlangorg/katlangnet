import Proofs.M4.SourceScanAddress
import Proofs.M4.SourceIssuedWork

/-! A newly scheduled site belongs to the source recorded for the
child. An earlier address still belongs to the same module, even when
the site changes from a visit to a saved completion. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

theorem SiteLocations.issued (prior : SiteLocations o l (.Visit r.context r.literal :: todo))
    (later : RetainedBy l k (.Visit r.context r.literal))
    (rate : Rate price) (cap : Capacity g (spare price l))
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g r item)
    (issued : Issued l g r item k h out todo tasks) : SiteLocations o k tasks := by
  cases issued with
  | unchanged => exact prior.tail later
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    have region := ((ranges _ record).children depth count room nested text response v log)
      s sources saved clean low arena root a left put
    have space : Capacity g (spare price (sent l v) + 296) := by
      rw [sent_cost count log]
      exact cap
    obtain ⟨ready,amount⟩ := saved.budget clean rate space
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    subst h
    have addresses := scan_address (v := tag arena (Imported.next l) root a) ready.indexed fit
      put.appended.1 (Lowering.Keeps.refl _) region (fun _ _ high => high) scan
    intro task mem url static
    rcases List.mem_append.mp mem with new | old
    · obtain ⟨site,inside,rfl⟩ := List.mem_map.mp new
      change Located o k.state (child (Imported.next l) r held) site.node
      have ne : (child (Imported.next l) r held).owner ≠ 0#usize := record.1
      rw [Located,ite_eq_right ne]
      exact ⟨_,_,record,rfl,addresses site inside url static⟩
    rcases List.mem_cons.mp old with rfl | rest
    · have here := prior (.Visit r.context r.literal) (List.mem_cons_self ..) url static
      exact Located.later here later
    exact prior.tail later task rest url static

theorem entered_eager {c site} {s : modules.source.Source}
    (call : Loader.step l g n o.table (.Visit c site) = .ok (k,h,out))
    (space : l.state.sources.val.length < Usize.max)
    (record : Recorded k.state (Imported.next l) s) : site.branch = none := by
  cases branch : site.branch with
  | none => rfl
  | some w =>
    have visit : Loader.visit l g n o.table c site = .ok (k,h,out) := call
    obtain ⟨_,rfl⟩ := Loading.pending branch visit
    have inside := (List.getElem?_eq_some_iff.mp record.2).choose
    change (Imported.next l).val - 1 < l.state.sources.val.length at inside
    rw [next_val space] at inside
    omega

theorem SiteLocations.after (prior : SiteLocations o l (x :: todo))
    (before : Walking price o l g units (x :: todo)) (rate : Rate price)
    (head : AtHead o l g x) (call : Loader.step l g n o.table x = .ok (k,h,out))
    (step : Effect o l g n units todo x k h out ids tasks) : SiteLocations o k tasks := by
  have later := step.retained before
  cases step with
  | refused | deferred | cached | closed => exact prior.tail later
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    refine SiteLocations.issued (r := requestAt l c y t) prior later rate
      before.loaded.state.reserve.graph ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty

theorem Journey.locations (path : Journey price o l g n units tasks) (rate : Rate price)
    (one : SeparatedRoot) : SiteLocations o l tasks := by
  induction path with
  | beginAt first => exact SiteLocations.initial one first
  | @advance l g n units x todo w _ _ _ _ _ _ before _ _ _ head call change _ _ ih =>
    have prior : SiteLocations o {l with work := w} (x :: todo) := ih
    exact prior.after (before.work w) rate head call change

end RustM4.SourceAdmission.SourceBranches
