import Proofs.M4.SourceLoadRun

/-! Edits of the source table leave the addresses of earlier sites
in the same module. Only closing a fresh child can give any unit its
first splice. Even a failed publication records that splice. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def closingUnit : Step → Option graph.Unit
  | .Visit .. => none
  | .Complete _ u _ => some u

structure RetainedBy (l k : Loader) (x : Step) : Prop where
  keys : k.targets = l.targets
  sources : ∀ j s, Recorded l.state j s → ∃ t, Recorded k.state j t ∧ Stable s t
  events : ∀ u, Unspliced l u → closingUnit x ≠ some u → Unspliced k u

variable {l k b : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {u : graph.Unit} {s : modules.source.Source} {x : Step}

theorem RetainedBy.move (keys : k.targets = l.targets) (src : k.state.sources = l.state.sources)
    (log : k.state.splices = l.state.splices) : RetainedBy l k x := by
  refine ⟨keys,?_,?_⟩
  · intro j a found
    exact ⟨a,⟨found.1,by rw [src]; exact found.2⟩,.refl _⟩
  intro j fresh _
  rwa [Unspliced,log]

private theorem update_page {m : modules.source.Modules} {t : modules.source.Source}
    (entry : Recorded m u s) (same : Stable s t) :
    ∀ j a, Recorded m j a → ∃ z, Recorded (replace m u t) j z ∧ Stable a z := by
  intro j a before
  by_cases eq : j = u
  · subst j
    cases Option.some.inj (entry.2.symm.trans before.2)
    exact ⟨t,written entry t,same⟩
  exact ⟨a,Imported.other entry before eq t,.refl _⟩

private theorem RetainedBy.direct {owner} (seen : RetainedBy l b x)
    (edge : Direct b k owner u) : RetainedBy l k x := by
  cases edge with
  | top => exact seen
  | @edge _ _ old imports entry _ =>
    refine ⟨seen.keys,?_,seen.events⟩
    intro j a prior
    obtain ⟨z,read,first⟩ := seen.sources j a prior
    have same : Stable old {old with imports} := ⟨rfl,rfl,rfl,rfl,rfl,id⟩
    obtain ⟨v,after,second⟩ := update_page entry same j z read
    exact ⟨v,after,second.url.trans first.url,second.text.trans first.text,
      second.tree.trans first.tree,second.region.trans first.region,second.root.trans first.root,
      second.completed ∘ first.completed⟩

private theorem posted {flag : Bool} (receipt : Receipt b k r u flag)
    (log : b.state.splices = l.state.splices)
    (prior : closingUnit x = some u ∨ ¬Unspliced l u) :
    ∀ j, Unspliced l j → closingUnit x ≠ some j → Unspliced k j := by
  obtain ⟨splices,rfl,extra⟩ := receipt
  rintro j fresh skip ⟨e,mem,unit⟩
  change e ∈ splices.val at mem
  rw [extra,log] at mem
  rcases List.mem_append.mp mem with old | here
  · exact fresh ⟨e,old,unit⟩
  cases List.mem_singleton.mp here
  change u = j at unit
  subst j
  exact prior.elim skip (fun used => used fresh)

private theorem closed_pages {prior errors}
    (entry : Recorded l.state u s)
    (receipt : Receipt (cleared l r) b r u false)
    (save : Publication b r u s errors prior k) : RetainedBy l k (.Complete r u prior) := by
  have events := posted (x := .Complete r u prior) (l := l) receipt rfl (.inl rfl)
  obtain ⟨v,rfl,_⟩ := receipt
  cases save with
  | failed => exact ⟨rfl,fun _ a hit => ⟨a,hit,.refl _⟩,events⟩
  | @saved reach weight _ _ _ edge =>
    apply RetainedBy.direct _ edge
    have same : Stable s (completed s reach weight) :=
      ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
    exact ⟨rfl,update_page entry same,events⟩

private theorem cache_pages {id c site}
    (prior : ¬Unspliced l u) (hit : Reuse l g n r u s id k h out) :
    RetainedBy l k (.Visit c site) := by
  cases hit with
  | over => exact .move rfl rfl rfl
  | paid _ _ receipt _ edge =>
    have events := posted (x := .Visit c site) (l := l) receipt rfl (.inr prior)
    obtain ⟨_,rfl,_⟩ := receipt
    apply RetainedBy.direct _ edge
    exact ⟨rfl,fun _ a entry => ⟨a,entry,.refl _⟩,events⟩

theorem Effect.retained {price}
    (step : Effect o l g n units todo x k h out ids tasks)
    (before : Walking price o l g units (x :: todo)) : RetainedBy l k x := by
  cases step with
  | refused => exact .move rfl rfl rfl
  | deferred tag run =>
    obtain ⟨_,rfl⟩ := Loading.pending tag run
    exact .move rfl rfl rfl
  | fresh _ _ fetch =>
    obtain ⟨_,_,log,_,_,keys,_⟩ := fetch_fields fetch
    obtain ⟨_,⟨extra,append,_⟩,_⟩ := source_fetch_history before.loaded.state.saved fetch
    refine ⟨keys,?_,?_⟩
    · intro j a entry
      have low := (List.getElem?_eq_some_iff.mp entry.2).choose
      exact ⟨a,⟨entry.1,by rw [append,List.getElem?_append_left low]; exact entry.2⟩,.refl _⟩
    intro j fresh _
    rwa [Unspliced,log]
  | cached _ found _ _ hit =>
    obtain ⟨_,_,_,_,_,_,_,_,earlier⟩ := before.registry.files.lookup _ _ found
    exact cache_pages (fun fresh => fresh earlier) hit
  | closed frame receipt _ save => exact closed_pages frame.entry receipt save

end RustM4.SourceAdmission.SourceBranches
