import Proofs.M4.SourceCycleReturn
import Proofs.M4.SourceSelectedIndex
import Proofs.M4.SourceLoadDispatch

/-! A selected load can hit the restored cache even in a different
unit. The production search decides whether the hit closes a cycle.
Both choices return to the same visit interface. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l : Loader} {g : graph.Graph} {n : reports.Reports}
    {inputs : modules.source.Inputs} {c : Context} {x : modules.discover.Load}
    {t : Target} {word : List U16} {item : SourceImage.Resource} {u : graph.Unit}

/-- On a cached visit during selection, retain the actual search
answer. A refusal records a cycle at this particular request. A
negative answer gives the cache operation on the original loader. -/
theorem CycleRoom.cached (cycles : CycleRoom l.state)
    (aligned : Ownership.Aligned l.targets) (now : x.branch = none)
    (selected : Selected l g inputs x t word item)
    (hit : l.cached.val[t.index.val]? = some (some u)) (joins : l.joining ≠ 0#usize) :
    ∃ b, modules.acquire.reaches l.state u l.joining = .ok b ∧
      if b then
        ∃ out, Loader.visit l g n inputs c x = .ok (missing l,g,out) ∧
          reports.Reports.record n .Loading (Loading.origin l c x) (.Loading (.Cycle t.url))
            .Error = .ok out
      else
        Loader.visit l g n inputs c x =
          cache.Loader.hit l g n ⟨t,x,c,Loading.origin l c x⟩ u := by
  obtain ⟨key,static,_,entry⟩ := selected.written
  obtain ⟨_,lookup,found⟩ := Ownership.indexed aligned key 0#usize
  rw [(found t).mpr entry] at lookup
  have status : Loader.is_active l t.index = .ok false := by
    simp only [Loader.is_active,RustM4.fetch,RustM2.deref_val,selected.idle,bind_ok]
  obtain ⟨b,check⟩ := source_cycle_return l.state u l.joining cycles.imports cycles.space
  refine ⟨b,check,?_⟩
  cases b
  · simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
      RustM4.fetch,RustM2.deref_val,hit,check]
  obtain ⟨out,run,record⟩ := Imported.refusal l n (Loading.origin l c x) (.Cycle t.url)
  simp only [↓reduceIte]
  refine ⟨out,?_,record⟩
  have nz : l.joining.val ≠ 0 := fun h => joins (UScalar.eq_of_val_eq h)
  simp [Loader.visit,Loader.spelling,now,static,Loading.placed,lookup,status,
    RustM4.fetch,RustM2.deref_val,hit,check,run,nz]

theorem SelectedIndex.cached (index : SelectedIndex inputs l g.names)
    (now : x.branch = none) (selected : Selected l g inputs x t word item)
    (hit : l.cached.val[t.index.val]? = some (some u)) : Dispatch l g n inputs c x := by
  by_cases first : l.joining = 0#usize
  · have slots := index.slots c [x]
    exact dispatch index.targets slots.1 slots.2.1 first now
  obtain ⟨b,_,result⟩ := index.cycles.cached (n := n) (c := c) index.targets.table
    now selected hit first
  cases b
  · exact .reuse selected hit result
  simp only [↓reduceIte] at result
  obtain ⟨_,run,_⟩ := result
  exact .refusal run

end RustM4.SourceAdmission.SourceBranches
