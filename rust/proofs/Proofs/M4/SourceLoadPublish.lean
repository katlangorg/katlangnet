import Proofs.M4.SourceLoadCached

/-! A successful finish inserts one cache entry at a vacant target.
The parent, if present, is still open. Updating its imports therefore
cannot alter an entry for a completed source. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {rs : List SourceImage.Resource} {l b k : Loader} {u : graph.Unit}
    {s : modules.source.Source} {r : Request} {id : graph.Instance}

private theorem inserted {v weight} (ok : Cached rs l) (record : Recorded l.state u s)
    (waiting : s.completed = false) (root : s.root = some id)
    (key : Canonical rs l s r.target)
    (event : ∃ e ∈ l.state.splices.val, e.unit = u)
    (free : l.cached.val[r.target.index.val]? = some none) :
    Cached rs (Imported.publish l r u s v weight) := by
  let next := completed s v weight
  have fresh := written record next
  have same := Retains.update record waiting next
  have low := (List.getElem?_eq_some_iff.mp free).choose
  constructor
  · intro i j get
    change (RustM3.write l.cached r.target.index (some u)).val[i]? = some (some j) at get
    rw [RustM3.write_val] at get
    by_cases atNew : r.target.index.val = i
    · rw [←atNew,List.getElem?_set_self low] at get
      cases Option.some.inj (Option.some.inj get)
      exact ⟨next,r.target,id,fresh,rfl,root,⟨key.key,key.url,key.reply⟩,atNew,event⟩
    rw [List.getElem?_set_ne atNew] at get
    obtain ⟨x,q,a,read,done,src,tag,slot,prior⟩ := ok.lookup _ _ get
    exact ⟨x,q,a,same _ _ read done,done,src,⟨tag.key,tag.url,tag.reply⟩,slot,prior⟩
  intro j x read done
  rcases read_after record next read with ⟨rfl,rfl⟩|⟨_,prior⟩
  · exact ⟨r.target,key.key,by simp only [Imported.publish,RustM3.write_val,List.getElem?_set_self low]⟩
  obtain ⟨q,known,get⟩ := ok.covers j x prior done
  have apart : r.target.index.val ≠ q.index.val := by
    intro eq
    rw [←eq,free] at get
    cases get
  exact ⟨q,known,by simpa only [Imported.publish,RustM3.write_val,List.getElem?_set_ne apart] using get⟩

theorem Cached.finish {errors prior} (ok : Cached rs l)
    (record : Recorded l.state u s) (waiting : s.completed = false) (root : s.root = some id)
    (key : Canonical rs l s r.target)
    (free : l.cached.val[r.target.index.val]? = some none)
    (other : r.context.owner ≠ u) (openParent : ¬ Finished l.state r.context.owner)
    (receipt : Receipt (cleared l r) b r u false) (step : Publication b r u s errors prior k) :
    Cached rs k := by
  have clear : Cached rs (cleared l r) := ok.move rfl rfl rfl rfl
  have after := clear.receipt receipt
  obtain ⟨es,rfl,log⟩ := receipt
  cases step with
  | failed => exact after
  | @saved v weight _ _ _ add =>
    have event : ∃ e ∈ es.val, e.unit = u := by
      rw [log]
      exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
    have saved := inserted (v := v) (weight := weight) (r := r) after record waiting root
      ⟨key.key,key.url,key.reply⟩ event free
    apply saved.direct _ add
    rintro ⟨x,get,done⟩
    rcases read_after record (completed s v weight) get with ⟨eq,_⟩|⟨_,old⟩
    · exact other eq
    exact openParent ⟨_,old,done⟩

theorem Cached.reuse {g h n out} (ok : Cached rs l)
    (openParent : ¬ Finished l.state r.context.owner)
    (step : Reuse l g n r u s id k h out) : Cached rs k := by
  cases step with
  | over => exact ok.move rfl rfl rfl rfl
  | paid _ _ receipt _ edge =>
    have paid : Cached rs (charged l s.weight) := ok.move rfl rfl rfl rfl
    have next := paid.receipt receipt
    obtain ⟨_,rfl,_⟩ := receipt
    exact next.direct openParent edge

end RustM4.SourceAdmission.SourceBranches
