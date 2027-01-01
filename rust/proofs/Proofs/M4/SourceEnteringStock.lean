import Proofs.M4.SourceEnteringSteps

/-! What a load that starts with files keeps of the files. The unit that owns the
clause takes new imports even when it is complete, so its closure need not list
them. The cycle search uses the imports, and each closure still names stored
files only. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

variable {l k b : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {m q : modules.source.Modules} {r : Request} {u v owner : graph.Unit}
  {s t : modules.source.Source} {id : graph.Instance} {rs : List SourceImage.Resource}

/-- The main document or a stored file. -/
def Known (m : modules.source.Modules) (u : graph.Unit) : Prop := u = 0#usize ∨ Present m u

/-- The files that the loader knows. -/
structure Shelf (m : modules.source.Modules) : Prop where
  closures : ∀ u s, Recorded m u s → ∀ j ∈ s.closure.val, Present m j
  events : Events m
  owners : ∀ e ∈ m.splices.val, Known m e.owner
  sources : m.sources.val.length ≤ m.requests.val.length

theorem Known.later (p : Known m u) (keep : ∀ j, Present m j → Present q j) : Known q u :=
  p.imp_right (keep u)

theorem present_replace (entry : Recorded m u s) (t : modules.source.Source) (p : Present m v) :
    Present (replace m u t) v := by
  by_cases same : v = u
  · rw [same]
    exact ⟨t,Imported.written entry t⟩
  obtain ⟨x,read⟩ := p
  exact ⟨x,other entry read same t⟩

theorem Shelf.move (p : Shelf m) (src : q.sources = m.sources) (log : q.splices = m.splices)
    (req : m.requests.val.length ≤ q.requests.val.length) : Shelf q := by
  have same : ∀ i x, Recorded q i x ↔ Recorded m i x := fun _ _ => by simp only [Recorded,src]
  have keep : ∀ j, Present m j → Present q j := fun _ hit => hit.imp fun x => (same _ x).mpr
  refine ⟨fun i x read j mem => keep j (p.closures i x ((same i x).mp read) j mem),?_,?_,?_⟩
  · intro e mem
    rw [log] at mem
    exact keep _ (p.events e mem)
  · intro e mem
    rw [log] at mem
    exact (p.owners e mem).later keep
  rw [src]
  exact p.sources.trans req

theorem Shelf.replace (p : Shelf m) (entry : Recorded m u s)
    (closure : ∀ j ∈ t.closure.val, Present m j) : Shelf (Imported.replace m u t) := by
  have keep : ∀ j, Present m j → Present (Imported.replace m u t) j :=
    fun _ => present_replace entry t
  refine ⟨?_,p.events.update entry t,fun e mem => (p.owners e mem).later keep,?_⟩
  · intro i x read j mem
    rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,old⟩
    · exact keep j (closure j mem)
    exact keep j (p.closures i x old j mem)
  simpa [Imported.replace,RustM3.write_val] using p.sources

theorem Shelf.direct (p : Shelf l.state) (step : Direct l k owner u) :
    Shelf k.state ∧ ∀ j, Present l.state j → Present k.state j := by
  cases step with
  | top => exact ⟨p,fun _ hit => hit⟩
  | @edge _ _ a imports entry _ =>
    exact ⟨p.replace (t := {a with imports}) entry (fun j mem => p.closures _ a entry j mem),
      fun _ => present_replace entry _⟩

theorem Shelf.receipt {flag : Bool} (p : Shelf l.state) (entry : Recorded l.state u s)
    (own : Known l.state r.context.owner) (step : Receipt l k r u flag) : Shelf k.state := by
  obtain ⟨splices,rfl,log⟩ := step
  refine ⟨p.closures,p.events.splice entry rfl rfl log,?_,p.sources⟩
  intro e mem
  change e ∈ splices.val at mem
  rw [log] at mem
  rcases List.mem_append.mp mem with old|new
  · exact p.owners e old
  rw [List.mem_singleton.mp new]
  exact own

/-- Appended files keep the earlier numbers, and each new file has a number of its own. -/
theorem recorded_append {extra : List modules.source.Source}
    (append : q.sources.val = m.sources.val ++ extra) :
    (∀ j x, Recorded m j x → Recorded q j x) ∧
      ∀ j x, Recorded q j x → Recorded m j x ∨ (x ∈ extra ∧ ¬Present m j) := by
  constructor
  · intro j x read
    have low := (List.getElem?_eq_some_iff.mp read.2).choose
    exact ⟨read.1,by rw [append,List.getElem?_append_left low]; exact read.2⟩
  intro j x read
  have get := read.2
  rw [append] at get
  by_cases low : j.val - 1 < m.sources.val.length
  · rw [List.getElem?_append_left low] at get
    exact .inl ⟨read.1,get⟩
  rw [List.getElem?_append_right (Nat.le_of_not_gt low)] at get
  refine .inr ⟨List.mem_of_getElem? get,?_⟩
  rintro ⟨_,_,hit⟩
  exact low (List.getElem?_eq_some_iff.mp hit).choose

/-- A file that is added is open and imports nothing. -/
theorem Shelf.append {extra : List modules.source.Source} (p : Shelf m) (imports : ExactImports m)
    (append : q.sources.val = m.sources.val ++ extra) (log : q.splices = m.splices)
    (fresh : ∀ t ∈ extra, Opened h t)
    (count : q.sources.val.length + m.requests.val.length ≤
      m.sources.val.length + q.requests.val.length) :
    Shelf q ∧ ExactImports q := by
  obtain ⟨keeps,sides⟩ := recorded_append append
  have keep : ∀ j, Present m j → Present q j := fun _ hit => hit.imp (keeps _)
  refine ⟨⟨?_,?_,?_,by have := p.sources; omega⟩,?_⟩
  · intro i x read j mem
    rcases sides i x read with old|⟨new,_⟩
    · exact keep j (p.closures i x old j mem)
    rw [(fresh x new).2.2.1] at mem
    cases mem
  · intro e mem
    rw [log] at mem
    exact keep _ (p.events e mem)
  · intro e mem
    rw [log] at mem
    exact (p.owners e mem).later keep
  intro i x read
  rcases sides i x read with old|⟨new,absent⟩
  · rw [direct_preserved p.events log (fun e _ y prior => ⟨y,keeps _ y prior,rfl⟩)]
    exact imports i x old
  rw [(fresh x new).2.1]
  symm
  unfold SourceImage.direct
  rw [log,List.filterMap_eq_nil_iff]
  intro e mem
  have apart : e.owner ≠ i := by
    intro eq
    rcases p.owners e mem with zero|known
    · exact read.1 (eq ▸ zero)
    exact absent (eq ▸ known)
  rw [ite_eq_right apart]

/-- An import changes no entry of the cache, whoever owns it. -/
private theorem joined (ok : Cached rs l) (step : Direct l k owner u) : Cached rs k := by
  cases step with
  | top => exact ok
  | @edge _ _ a imports entry _ =>
    constructor
    · intro i j get
      obtain ⟨x,z,w,read,done,root,key,slot,event⟩ := ok.lookup i j get
      by_cases same : j = owner
      · subst j
        cases Option.some.inj (entry.2.symm.trans read.2)
        exact ⟨{a with imports},z,w,Imported.written entry _,done,root,⟨key.key,key.url,key.reply⟩,slot,event⟩
      exact ⟨x,z,w,other entry read same _,done,root,⟨key.key,key.url,key.reply⟩,slot,event⟩
    intro j x read done
    rcases read_after entry {a with imports} read with ⟨rfl,rfl⟩|⟨_,old⟩
    · exact ok.covers _ a entry done
    exact ok.covers j x old done

private theorem inserted {v weight} (ok : Cached rs l) (record : Recorded l.state u s)
    (waiting : s.completed = false) (root : s.root = some id) (key : Canonical rs l s r.target)
    (event : ∃ e ∈ l.state.splices.val, e.unit = u)
    (free : l.cached.val[r.target.index.val]? = some none) :
    Cached rs (Imported.publish l r u s v weight) := by
  let next := completed s v weight
  have fresh := Imported.written record next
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
  · exact ⟨r.target,key.key,by
      simp only [Imported.publish,RustM3.write_val,List.getElem?_set_self low]⟩
  obtain ⟨q,known,get⟩ := ok.covers j x prior done
  have apart : r.target.index.val ≠ q.index.val := by
    intro eq
    rw [←eq,free] at get
    cases get
  exact ⟨q,known,by
    simpa only [Imported.publish,RustM3.write_val,List.getElem?_set_ne apart] using get⟩

theorem cached_reuse (ok : Cached rs l) (step : Reuse l g n r u s id k h out) : Cached rs k := by
  cases step with
  | over => exact ok.move rfl rfl rfl rfl
  | paid _ _ receipt _ edge =>
    have paid : Cached rs (charged l s.weight) := ok.move rfl rfl rfl rfl
    exact joined (paid.receipt receipt) edge

theorem cached_finish {errors prior} (ok : Cached rs l) (record : Recorded l.state u s)
    (waiting : s.completed = false) (root : s.root = some id) (key : Canonical rs l s r.target)
    (free : l.cached.val[r.target.index.val]? = some none)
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
    exact joined (inserted (v := v) (weight := weight) (r := r) after record waiting root
      ⟨key.key,key.url,key.reply⟩ event free) add

/-- An import changes the list of one file and nothing else. -/
theorem direct_fields (step : Direct l k owner u) :
    k.limits = l.limits ∧ k.state.requests = l.state.requests ∧ k.targets = l.targets ∧
    k.directive = l.directive ∧ k.state.aggregate = l.state.aggregate ∧
    k.state.splices = l.state.splices ∧ k.state.deferred = l.state.deferred ∧
    ∀ j x, Recorded l.state j x → ∃ y, Recorded k.state j y ∧ y.completed = x.completed ∧
      y.root = x.root ∧ y.url = x.url ∧ y.text = x.text := by
  cases step with
  | top => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ x read => ⟨x,read,rfl,rfl,rfl,rfl⟩⟩
  | @edge _ _ a imports entry _ =>
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro j x read
    by_cases same : j = owner
    · subst j
      cases Option.some.inj (entry.2.symm.trans read.2)
      exact ⟨_,Imported.written entry {a with imports},rfl,rfl,rfl,rfl⟩
    exact ⟨x,other entry read same _,rfl,rfl,rfl,rfl⟩

/-- The roots stay when a file changes its imports or is completed. -/
theorem direct_roots {B : Nat} (step : Direct l k owner u)
    (roots : ∀ j x i, Recorded l.state j x → x.root = some i → i.val < B) :
    ∀ j x i, Recorded k.state j x → x.root = some i → i.val < B := by
  cases step with
  | top => exact roots
  | @edge _ _ a imports entry _ =>
    intro j x i read root
    rcases read_after entry {a with imports} read with ⟨rfl,rfl⟩|⟨_,old⟩
    · exact roots _ _ i entry root
    exact roots j x i old root

end RustM4.Configured.SourceEntering
