import Proofs.M4.ImportSplice

/-! A successful import appends one direct edge to a module. The root
of the submitted file has no source record. A repeated direct import
still appends an occurrence, even if its closure was already cached. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l k : Loader} {owner unit : graph.Unit}
    {rs : List Resource} {cap : Usize} {profile : reader.Profile}
    {base g : graph.Graph} {units : List graph.Unit}
    {m : modules.source.Modules} {s : modules.source.Source}

inductive Direct : Loader → Loader → graph.Unit → graph.Unit → Prop where
  | top {l : Loader} {unit : graph.Unit} : Direct l l 0#usize unit
  | edge {l : Loader} {owner unit : graph.Unit} {s : modules.source.Source}
      {imports : alloc.vec.Vec graph.Unit} :
      Recorded l.state owner s → imports.val = s.imports.val ++ [unit] →
      Direct l {l with state := replace l.state owner {s with imports}} owner unit

def ParentRoom (m : modules.source.Modules) (owner : graph.Unit) :=
  owner = 0#usize ∨ ∃ s, Recorded m owner s ∧ s.imports.val.length < Usize.max

theorem append_direct (room : ParentRoom l.state owner) (u : graph.Unit) :
    ∃ k, cache.Loader.import l owner u = .ok k ∧ Direct l k owner u := by
  rcases room with rfl|⟨a,entry,bound⟩
  · exact ⟨_,by simp [cache.Loader.import,modules.source.Modules.edit],.top⟩
  obtain ⟨back,call,eq⟩ := edit entry
  obtain ⟨v,push,log⟩ := RustM2.push a.imports u bound
  exact ⟨_,by simp [cache.Loader.import,call,push,eq],.edge entry log⟩

private theorem earlier {j t imports} (entry : Recorded m owner s)
    (now : Recorded (replace m owner {s with imports}) j t) :
    ∃ x, Recorded m j x ∧ t.url = x.url ∧ t.completed = x.completed := by
  rcases read_after entry _ now with ⟨rfl,rfl⟩|⟨_,old⟩
  · exact ⟨_,entry,rfl,rfl⟩
  exact ⟨_,old,rfl,rfl⟩

theorem Files.direct (prior : Files rs cap profile base l.state g units)
    (add : Direct l k owner unit) : Files rs cap profile base k.state g units := by
  cases add with
  | top => exact prior
  | @edge owner _ a imports entry _ =>
    let next := {a with imports}
    have more := advance (t := next) entry (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,id⟩)
    refine ⟨more.history prior.history,?_,?_,?_,?_⟩
    · rw [same_urls (t := next) entry rfl]
      exact prior.requests
    · intro t hit
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
      simp only [replace,RustM3.write_val,position_val] at get
      by_cases eq : owner.val - 1 = i
      · rw [←eq,List.getElem?_set_self (List.getElem?_eq_some_iff.mp entry.2).choose] at get
        cases Option.some.inj get
        exact parsed_later (prior.parsed _ (List.mem_of_getElem? entry.2))
          (fun _ _ h => h) rfl rfl rfl
      rw [List.getElem?_set_ne eq] at get
      exact prior.parsed _ (List.mem_of_getElem? get)
    · intro j x now ready
      rcases read_after entry next now with ⟨rfl,rfl⟩|⟨_,old⟩
      · exact prior.rooted _ _ entry ready
      exact prior.rooted _ _ old ready
    intro i j x y one two eq first second
    obtain ⟨_,p,u,c⟩ := earlier entry one
    obtain ⟨_,q,v,d⟩ := earlier entry two
    exact prior.unique i j _ _ p q (u.symm.trans (eq.trans v)) (c.symm.trans first)
      (d.symm.trans second)

end RustM4.SourceImage.Imported
