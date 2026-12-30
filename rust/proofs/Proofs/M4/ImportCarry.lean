import Proofs.M4.ImportClosed

/-! Extending an unfinished parent's imports cannot invalidate any
cached charge. The same argument applies when a new source is
recorded before it has any direct imports. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source modules.acquire

variable {m n : Modules} {j u : graph.Unit} {s : Source} {l k : Loader}

theorem Retains.finished (same : Retains m n) (done : Finished m j) : Finished n j := by
  obtain ⟨t,record,ready⟩ := done
  exact ⟨t,same _ _ record ready,ready⟩

theorem Retains.update (entry : Recorded m u s) (openUnit : s.completed = false)
    (t : Source) : Retains m (replace m u t) := by
  intro i r read done
  by_cases eq : i = u
  · subst i
    cases Option.some.inj (entry.2.symm.trans read.2)
    exact Bool.noConfusion (openUnit.symm.trans done)
  exact other entry read eq _

theorem Closures.move (ok : Closures m) (unchanged : n.sources = m.sources) : Closures n := by
  have eq : ∀ i s, Recorded n i s ↔ Recorded m i s := fun i s => by simp only [Recorded,unchanged]
  have same : Retains m n := fun i s read _ => (eq i s).mpr read
  exact ⟨fun i s read a hit => same.finished (ok.imports i s ((eq i s).mp read) a hit),
    fun i s read => ok.retained same ((eq i s).mp read)⟩

theorem Closures.fresh (ok : Closures m) (add : n.sources.val = m.sources.val ++ [s])
    (openUnit : s.completed = false) (blank : s.imports.val = []) : Closures n := by
  have same : Retains m n := by
    intro i x read _
    have lt := (List.getElem?_eq_some_iff.mp read.2).choose
    exact ⟨read.1,by rw [add,List.getElem?_append_left lt]; exact read.2⟩
  have back {i x} (read : Recorded n i x) : Recorded m i x ∨ x = s := by
    have get := read.2
    rw [add] at get
    by_cases small : i.val - 1 < m.sources.val.length
    · exact .inl ⟨read.1,by rwa [List.getElem?_append_left small] at get⟩
    rw [List.getElem?_append_right (by omega)] at get
    exact .inr (List.mem_singleton.mp (List.mem_of_getElem? get))
  constructor
  · intro i x read v hit
    rcases back read with prior|rfl
    · exact same.finished (ok.imports _ _ prior v hit)
    simp [blank] at hit
  intro i x read done
  rcases back read with prior|rfl
  · exact ok.retained same prior done
  exact Bool.noConfusion (openUnit.symm.trans done)

theorem Closures.direct (ok : Closures l.state) (step : Direct l k j u)
    (owner : ¬ Finished l.state j) (done : Finished l.state u) : Closures k.state := by
  cases step with
  | top => exact ok
  | @edge _ _ a imports entry more =>
    have openUnit : a.completed = false :=
      Bool.eq_false_iff.mpr (fun ready => owner ⟨a,entry,ready⟩)
    let t := {a with imports}
    have same := Retains.update entry openUnit t
    constructor
    · intro i x read v mem
      apply same.finished
      rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
      · change v ∈ imports.val at mem
        rw [more,List.mem_append,List.mem_singleton] at mem
        rcases mem with prev|rfl
        · exact ok.imports _ _ entry _ prev
        exact done
      exact ok.imports _ _ prior _ mem
    intro i x read yes
    rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
    · exact (Bool.noConfusion (openUnit.symm.trans yes))
    exact ok.retained same prior yes

end RustM4.SourceImage.Imported
