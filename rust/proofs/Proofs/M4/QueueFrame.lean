import Proofs.M4.Issued

namespace RustM4.Access.Recorded

open Aeneas.Std katlang_kernel RustM2

variable {f z : Flow} {i : Slot} {p q : Port}

theorem same (codes : z.distinct = f.distinct) (seen : z.accepted = f.accepted)
    (queue : z.work = f.work) (time : z.clock = f.clock) (sets : z.sets = f.sets)
    (levels : z.levels = f.levels) :
    Recorded f z := by
  intro clear
  refine ⟨by rw [time] at clear; exact clear,levels,?_⟩
  intro xs h
  refine ⟨xs,h.change codes seen queue (by rw [time]) (by rw [time]) ?_ ?_⟩
  · intro j r atJ
    exact .inr ⟨r,by rwa [← sets],rfl⟩
  · intro j r atJ
    exact ⟨r,by rwa [sets],rfl⟩

theorem slot {v : Vec Port}
    (tail : v.val = f.sets.val ++ [p]) (empty : p.needs.val = []) :
    Recorded f {f with sets := v} := by
  intro clear
  refine ⟨clear,rfl,?_⟩
  intro xs h
  refine ⟨xs,h.change rfl rfl rfl rfl rfl ?_ ?_⟩
  · intro j a read
    change v.val[j.val]? = some a at read
    rw [tail] at read
    by_cases earlier : j.val < f.sets.val.length
    · exact .inr ⟨a,by rw [List.getElem?_append_left earlier] at read; exact read,rfl⟩
    have same := (List.getElem?_eq_some_iff.mp read).choose
    simp only [List.length_append,List.length_cons,List.length_nil] at same
    have last : j.val = f.sets.val.length := by omega
    rw [List.getElem?_append_right (by omega),last,Nat.sub_self] at read
    cases Option.some.inj read
    exact .inl empty
  · intro j a read
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨a,by simp [tail,List.getElem?_append_left lt,read],rfl⟩

theorem edge (atI : f.sets.val[i.val]? = some p) (needs : q.needs = p.needs) :
    Recorded f { f with sets := RustM3.write f.sets i q } := by
  intro clear
  refine ⟨clear,rfl,?_⟩
  intro xs h
  have inside := (List.getElem?_eq_some_iff.mp atI).choose
  refine ⟨xs,h.change rfl rfl rfl rfl rfl ?_ ?_⟩
  · intro j a read
    by_cases eq : j.val = i.val
    · simp [RustM3.write_val,eq,inside] at read
      subst a
      exact .inr ⟨p,by rw [eq]; exact atI,needs.symm⟩
    exact .inr ⟨a,by simpa [RustM3.write_val,Ne.symm eq] using read,rfl⟩
  · intro j a read
    by_cases eq : j.val = i.val
    · rw [eq] at read
      cases Option.some.inj (read.symm.trans atI)
      exact ⟨q,by simp [RustM3.write_val,eq,inside],needs⟩
    exact ⟨a,by simp [RustM3.write_val,Ne.symm eq,read],rfl⟩

end RustM4.Access.Recorded
