import Proofs.M4.ImportReuse

/-! Completing a rooted unit updates its closure and weight without
altering any written source or direct import. Uniqueness concerns
successful completions only. A failed view may have the same URL. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

def completed (s : modules.source.Source) (closure : alloc.vec.Vec graph.Unit) (weight : Usize) :=
  {s with closure, weight, completed := true}

def Unclaimed (m : modules.source.Modules) (u : graph.Unit) (s : modules.source.Source) :=
  ∀ j t, Recorded m j t → s.url = t.url → t.completed = true → u = j

variable {m : modules.source.Modules} {u j : graph.Unit} {s : modules.source.Source}
    {rs : List Resource} {cap : Usize} {profile : reader.Profile}
    {base g : graph.Graph} {units : List graph.Unit}
    (closure : alloc.vec.Vec graph.Unit) (weight : Usize)

theorem ParentRoom.completed_entry (room : ParentRoom m j) (entry : Recorded m u s) :
    ParentRoom (replace m u (completed s closure weight)) j := by
  rcases room with top|⟨t,record,fit⟩
  · exact .inl top
  by_cases eq : j = u
  · subst j
    cases Option.some.inj (entry.2.symm.trans record.2)
    exact .inr ⟨_,written entry _,fit⟩
  exact .inr ⟨_,other entry record eq _,fit⟩

theorem Files.completed_entry (files : Files rs cap profile base m g units)
    (entry : Recorded m u s) (fresh : Unclaimed m u s) :
    Files rs cap profile base (replace m u (completed s closure weight)) g units := by
  let next := completed s closure weight
  have more := advance (t := next) entry (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩)
  refine ⟨more.history files.history,?_,?_,?_,?_⟩
  · rw [same_urls (t := next) entry rfl]
    exact files.requests
  · intro t hit
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
    simp only [replace,RustM3.write_val,position_val] at get
    by_cases eq : u.val - 1 = i
    · rw [←eq,List.getElem?_set_self (List.getElem?_eq_some_iff.mp entry.2).choose] at get
      cases Option.some.inj get
      exact parsed_later (files.parsed s (List.mem_of_getElem? entry.2))
        (fun _ _ h => h) rfl rfl rfl
    rw [List.getElem?_set_ne eq] at get
    exact files.parsed _ (List.mem_of_getElem? get)
  · intro i t now ready
    rcases read_after entry next now with ⟨rfl,rfl⟩|⟨_,old⟩
    · exact files.rooted _ _ entry ready
    exact files.rooted _ _ old ready
  intro i k x y one two same first second
  rcases read_after entry next one with ⟨hi,hx⟩|⟨_,old⟩ <;>
    rcases read_after entry next two with ⟨hk,hy⟩|⟨_,prior⟩
  · exact hi.trans hk.symm
  · subst x
    exact hi.trans (fresh _ _ prior same second)
  · subst y
    exact (fresh _ _ old same.symm first).symm.trans hk.symm
  exact files.unique _ _ _ _ old prior same first second

end RustM4.SourceImage.Imported
