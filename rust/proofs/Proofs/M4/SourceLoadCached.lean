import Proofs.M4.ImportCompletion
import Proofs.M4.ResourceStart

/-! A cache entry refers to one completed source, and each completed
source is still in the cache at its canonical target. Equality of file
contents alone would not identify that slot. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure Canonical (rs : List SourceImage.Resource) (l : Loader)
    (s : modules.source.Source) (t : Target) : Prop where
  key : Ownership.Entry l.targets s.url 0#usize t
  url : t.url = s.url
  reply : ∃ a, rs[t.index.val]? = some a ∧ a.response = .Source s.text

structure Cached (rs : List SourceImage.Resource) (l : Loader) : Prop where
  lookup : ∀ i u, l.cached.val[i]? = some (some u) →
    ∃ s t id, Recorded l.state u s ∧ s.completed = true ∧ s.root = some id ∧
      Canonical rs l s t ∧ t.index.val = i ∧ ∃ e ∈ l.state.splices.val, e.unit = u
  covers : ∀ u s, Recorded l.state u s → s.completed = true →
    ∃ t, Ownership.Entry l.targets s.url 0#usize t ∧
      l.cached.val[t.index.val]? = some (some u)

variable {rs : List SourceImage.Resource} {l k : Loader} {u : graph.Unit}
    {s : modules.source.Source} {t : Target}

theorem Cached.start {g cfg inputs names} (built : Resources.Built g cfg inputs l names) :
    Cached inputs.resources.val l := by
  constructor
  · intro i j get
    rw [built.cached,List.getElem?_replicate] at get
    split at get <;> cases get
  intro i x read
  have get := read.2
  simp [built.sources] at get

theorem Cached.free (ok : Cached rs l) (table : Ownership.Aligned l.targets)
    (known : Ownership.Entry l.targets s.url 0#usize t)
    (vacant : l.cached.val[t.index.val]? = some none) : Unclaimed l.state u s := by
  intro j x read url done
  obtain ⟨q,key,get⟩ := ok.covers j x read done
  rw [←url] at key
  obtain ⟨_,_,spec⟩ := Ownership.indexed table s.url 0#usize
  have eq := Option.some.inj (((spec t).mpr known).symm.trans ((spec q).mpr key))
  subst q
  rw [vacant] at get
  cases get

theorem Cached.use {g : graph.Graph} {node : graph.Node} {word : List U16}
    (ok : Cached rs l) (table : Resources.Complete g.names l.targets rs)
    (literal : Literal g node word) (matchWord : Resources.Match g.names rs word t)
    (hit : l.cached.val[t.index.val]? = some (some u)) :
    ∃ x id, Recorded l.state u x ∧ x.completed = true ∧ x.root = some id ∧
      FromLiteral rs g node x ∧ ∃ e ∈ l.state.splices.val, e.unit = u := by
  obtain ⟨x,q,id,record,done,root,key,slot,event⟩ := ok.lookup _ _ hit
  obtain ⟨item,which,_,select⟩ := matchWord
  obtain ⟨a,placed,response⟩ := key.reply
  obtain ⟨_,_,b,whereAt,spell,_⟩ := table.sound _ _ key.key
  rw [slot] at placed whereAt
  cases Option.some.inj (which.symm.trans placed)
  cases Option.some.inj (which.symm.trans whereAt)
  rw [key.url] at spell
  exact ⟨x,id,record,done,root,⟨word,item,literal,select,spell,response⟩,event⟩

private theorem Cached.same (ok : Cached rs l) (slots : k.cached = l.cached)
    (keys : k.targets = l.targets)
    (events : ∀ e ∈ l.state.splices.val, e ∈ k.state.splices.val)
    (records : ∀ j (x : modules.source.Source), x.completed = true → (Recorded k.state j x ↔ Recorded l.state j x)) :
    Cached rs k := by
  constructor
  · intro i j get
    rw [slots] at get
    obtain ⟨x,q,id,read,done,root,key,eq,e,mem,unit⟩ := ok.lookup i j get
    exact ⟨x,q,id,(records j x done).mpr read,done,root,
      ⟨by rw [keys]; exact key.key,key.url,key.reply⟩,eq,e,events _ mem,unit⟩
  intro j x read done
  rw [keys,slots]
  exact ok.covers j x ((records j x done).mp read) done

theorem Cached.move (ok : Cached rs l) (slots : k.cached = l.cached)
    (keys : k.targets = l.targets) (src : k.state.sources = l.state.sources)
    (log : k.state.splices = l.state.splices) : Cached rs k :=
  ok.same slots keys (by rw [log]; exact fun _ mem => mem)
    (fun _ _ _ => by simp only [Recorded,src])

theorem Cached.append (ok : Cached rs l) (slots : k.cached = l.cached)
    (keys : k.targets = l.targets) (log : k.state.splices = l.state.splices)
    (extra : ∃ xs, k.state.sources.val = l.state.sources.val ++ xs ∧ xs.length ≤ 1 ∧
      ∀ a ∈ xs, a.completed = false ∧ a.imports.val = []) : Cached rs k := by
  obtain ⟨xs,added,_,fresh⟩ := extra
  refine ok.same slots keys (by rw [log]; exact fun _ mem => mem) ?_
  intro j x done
  constructor
  · intro entry
    have get := entry.2
    rw [added] at get
    by_cases small : j.val - 1 < l.state.sources.val.length
    · exact ⟨entry.1,by rwa [List.getElem?_append_left small] at get⟩
    rw [List.getElem?_append_right (by omega)] at get
    exact Bool.noConfusion ((fresh _ (List.mem_of_getElem? get)).1.symm.trans done)
  intro entry
  have low := (List.getElem?_eq_some_iff.mp entry.2).choose
  exact ⟨entry.1,by rw [added,List.getElem?_append_left low]; exact entry.2⟩

theorem Cached.receipt {r : Request} {flag : Bool} (ok : Cached rs l)
    (step : Receipt l k r u flag) : Cached rs k := by
  obtain ⟨v,rfl,log⟩ := step
  refine ok.same rfl rfl ?_ (fun _ _ _ => Iff.rfl)
  intro e mem
  change e ∈ v.val
  rw [log]
  exact List.mem_append_left _ mem

theorem Cached.direct {owner} (ok : Cached rs l)
    (waiting : ¬ Finished l.state owner) (step : Direct l k owner u) : Cached rs k := by
  cases step with
  | top => exact ok
  | @edge _ _ a imports entry _ =>
    have openUnit : a.completed = false := by
      cases h : a.completed
      · rfl
      exact False.elim (waiting ⟨a,entry,h⟩)
    refine ok.same rfl rfl (fun _ mem => mem) ?_
    intro j x done
    refine ⟨?_,fun read => Retains.update entry openUnit _ j x read done⟩
    intro read
    rcases read_after entry {a with imports} read with ⟨rfl,rfl⟩|⟨_,prior⟩
    · exact Bool.noConfusion (openUnit.symm.trans done)
    exact prior

end RustM4.SourceAdmission.SourceBranches
