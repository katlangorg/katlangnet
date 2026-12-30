import Proofs.M4.Visit
import Proofs.M4.Stack

/-! Scheduling preserves the order of the discovered directives. Starting
at an empty work cursor gives enough space for every representable site
vector, even when every site requires its own pending task. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel RustM2

def visits (c : Context) (xs : List Load) := xs.map (modules.acquire.Step.Visit c)

private theorem scheduled {work : walk.Pending Step} {prior : List Step} (h : Stack work prior)
    (c : Context) (xs : Vec Load) (i : Usize) (le : i.val ≤ xs.val.length)
    (room : prior.length + i.val ≤ Usize.max) :
    ∃ out, modules.acquire.Loader.discover_loop work c xs i = .ok out ∧
      Stack out (visits c (xs.val.take i.val) ++ prior) := by
  generalize eq : i.val = k at *
  induction k generalizing work prior i with
  | zero =>
    have no : ¬ i > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [modules.acquire.Loader.discover_loop,ite_eq_right no]
    exact ⟨_,rfl,by simpa [visits]⟩
  | succ k ih =>
    let j := core.num.Usize.saturating_sub i 1#usize
    have low : 0#usize < i := by simp [UScalar.lt_equiv,eq]
    have dec : j.val = k := by simp [j,RustM3.sub_val,eq]
    have valid : k < xs.val.length := by omega
    obtain ⟨t,put,s⟩ := h.push (.Visit c xs.val[k]) (by omega)
    obtain ⟨v,run,final⟩ := ih s j dec valid.le (by simp;omega)
    refine ⟨v,?_,?_⟩
    · rw [modules.acquire.Loader.discover_loop,ite_eq_left low]
      have read : (alloc.vec.Vec.deref xs).val[j.val]? = some xs.val[k] := by simp [dec,valid]
      simp only [lift,bind_ok,fetch]
      unfold j at read run
      simp only [deref_val] at read
      simp [read,put,run]
    · rw [List.take_succ_eq_append_getElem valid]
      simpa only [visits,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append] using final

/-- A loaded child has to finish before its importer resumes. Preserve
the entire waiting stack when scheduling a non-root document. -/
theorem schedule {l : Loader} {g root xs prior} (stack : Stack l.work prior)
    (c : Context) (found : modules.discover.sites g l.directive root = .ok xs)
    (room : prior.length + xs.val.length ≤ Usize.max) :
    ∃ work, modules.acquire.Loader.discover l g root c = .ok {l with work} ∧
      Stack work (visits c xs.val ++ prior) := by
  obtain ⟨work,run,after⟩ := scheduled stack c xs (alloc.vec.Vec.len xs) (by simp)
    (by simpa using room)
  exact ⟨work,by simp only [modules.acquire.Loader.discover,found,bind_ok,run],
    by simpa using after⟩

theorem discovered {l : Loader} {g root c v} (none : Stack l.work [])
    (h : modules.acquire.Loader.discover l g root c = .ok v) :
    ∃ xs, modules.discover.sites g l.directive root = .ok xs ∧
      Stack v.work (visits c xs.val) ∧ v = {l with work := v.work} := by
  rw [modules.acquire.Loader.discover] at h
  obtain ⟨xs,get,h⟩ := returned h
  obtain ⟨out,run,after⟩ := scheduled none c xs (alloc.vec.Vec.len xs) (by simp)
    (by simp)
  simp only [run,bind_ok] at h
  cases Result.ok_injective h
  exact ⟨xs,get,by simpa using after,rfl⟩

private theorem new_cache {it : Cursor modules.source.Resource} {xs : List modules.source.Resource}
    {g t a} {cache : Vec (Option graph.Unit)} {g' t' a' cache'} (rest : Rest it.iter xs)
    (len : it.count.val + xs.length ≤ Usize.max)
    (room : cache.val.length + xs.length ≤ Usize.max)
    (empty : ∀ u, some u ∉ cache.val)
    (run : modules.acquire.Loader.new_loop0 it g t a cache = .ok (g',t',a',cache')) :
    ∀ u, some u ∉ cache'.val := by
  induction xs generalizing it g t a cache with
  | nil =>
    rw [modules.acquire.Loader.new_loop0,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact empty
  | cons x xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := it) rest len
    simp only [List.length_cons] at room len
    rw [modules.acquire.Loader.new_loop0,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,put,run⟩ := returned run
    have eq := pushed (by omega) put
    exact ih tail (by omega) (by rw [eq];simp;omega) (by simpa [eq] using empty) run

theorem initial {g settings inputs l g'}
    (h : modules.acquire.Loader.new g settings inputs = .ok (l,g')) :
    Cold l ∧ Stack l.work [] ∧ Skipped l.state settings.blocked ∧
      l.state.enabled = true ∧ l.state.missing = false := by
  rw [modules.acquire.Loader.new] at h
  obtain ⟨_,_,h⟩ := returned h
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at h
  obtain ⟨⟨_,_,_,cache⟩,run,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  simp only [walk.Pending.new,modules.source.Modules.new,bind_ok] at h
  cases Result.ok_injective h
  have rest : Rest ⟨alloc.vec.Vec.deref inputs.resources,0⟩ inputs.resources.val := by simp [Rest]
  have ok := new_cache rest (by simp)
    (by simp) (by simp) run
  exact ⟨fun _ u h => ok u (List.mem_of_getElem? h),RustM3.Slots.empty,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

end RustM4.Loading
