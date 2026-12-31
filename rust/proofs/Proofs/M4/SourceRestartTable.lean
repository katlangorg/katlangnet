import Proofs.M4.SourceLoadKeys

/-! A restored cache is indexed by the positions in the caller's
resource table. Two units cannot compete for one position if the
completed units retain their old targets. Neither equal text nor
the spelling used at a particular import identifies the position. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

/-- Only the completed URLs need the same target after the names
have been extended. The new loader need not share the old index. -/
structure Restart (rs : List SourceImage.Resource) (old : Loader) (state : Modules)
    (l : Loader) : Prop where
  files : Cached rs old
  sources : old.state.sources = state.sources
  events : old.state.splices = state.splices
  targets : ∀ u s, Recorded state u s → s.completed = true → ∀ t,
    Ownership.Entry old.targets s.url 0#usize t → Ownership.Entry l.targets s.url 0#usize t

variable {rs : List SourceImage.Resource} {old l : Loader} {state : Modules}
  {u v : graph.Unit} {s x : Source} {t p : Target}

private theorem Restart.slot (history : Restart rs old state l)
    (aligned : Ownership.Aligned l.targets)
    (read : Recorded state u s) (done : s.completed = true)
    (key : Ownership.Entry l.targets s.url 0#usize t) :
    old.cached.val[t.index.val]? = some (some u) := by
  obtain ⟨q,known,get⟩ :=
    history.files.covers u s (by simpa only [Recorded,history.sources] using read) done
  obtain ⟨_,_,spec⟩ := Ownership.indexed aligned s.url 0#usize
  have eq := Option.some.inj (((spec q).mpr (history.targets u s read done _ known)).symm.trans
    ((spec t).mpr key))
  exact eq ▸ get

theorem Restart.unique (history : Restart rs old state l) (aligned : Ownership.Aligned l.targets)
    (first : Recorded state u s) (left : s.completed = true)
    (a : Ownership.Entry l.targets s.url 0#usize t)
    (second : Recorded state v x) (right : x.completed = true)
    (b : Ownership.Entry l.targets x.url 0#usize p)
    (same : t.index.val = p.index.val) : u = v := by
  have one := history.slot aligned first left a
  rw [same] at one
  exact Option.some.inj (Option.some.inj (one.symm.trans (history.slot aligned second right b)))

theorem Restart.canonical (history : Restart rs old state l)
    (aligned : Ownership.Aligned l.targets)
    (read : Recorded state u s) (done : s.completed = true)
    (key : Ownership.Entry l.targets s.url 0#usize t) :
    ∃ id, s.root = some id ∧ Canonical rs l s t ∧ ∃ e ∈ state.splices.val, e.unit = u := by
  obtain ⟨a,q,id,record,ready,root,valid,_,event⟩ :=
    history.files.lookup _ _ (history.slot aligned read done key)
  have get := record.2
  rw [history.sources] at get
  have same := Option.some.inj (get.symm.trans read.2)
  subst a
  obtain ⟨_,_,spec⟩ := Ownership.indexed aligned s.url 0#usize
  have eq := Option.some.inj (((spec q).mpr (history.targets u s read ready _ valid.key)).symm.trans
    ((spec t).mpr key))
  subst q
  exact ⟨id,root,⟨key,valid.url,valid.reply⟩,by rwa [←history.events]⟩

theorem Restart.present (history : Restart rs old state l)
    (aligned : Ownership.Aligned l.targets) (read : Recorded state u s)
    (done : s.completed = true) :
    ∃ t, Ownership.Entry l.targets s.url 0#usize t ∧ t.index.val < rs.length := by
  obtain ⟨t,key,_⟩ :=
    history.files.covers u s (by simpa only [Recorded,history.sources] using read) done
  have hit := history.targets u s read done _ key
  obtain ⟨_,_,canonical,_⟩ := history.canonical aligned read done hit
  obtain ⟨_,slot,_⟩ := canonical.reply
  exact ⟨_,hit,(List.getElem?_eq_some_iff.mp slot).choose⟩

end RustM4.SourceAdmission.SourceBranches
