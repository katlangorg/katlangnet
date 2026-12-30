import Proofs.M4.ImportFiles

/-! Publishing a module root changes neither the requested URLs nor
the parse attached to any entry. It adds one rooted unit without
adding any completed URLs. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

variable {rs : List Resource} {cap : Usize} {profile : reader.Profile}
  {base g h : graph.Graph} {m : modules.source.Modules} {units : List graph.Unit}
  {u j : graph.Unit} {root : graph.Instance} {s t : modules.source.Source} {a : graph.Algorithm} {left : Nat}

private theorem previous (entry : Recorded m u s)
    (now : Recorded (replace m u (installed g u s root)) j t) :
    ∃ x, Recorded m j x ∧ t.url = x.url ∧ t.completed = x.completed := by
  rcases read_after entry _ now with ⟨rfl,rfl⟩|⟨_,earlier⟩
  · exact ⟨_,entry,rfl,rfl⟩
  exact ⟨_,earlier,rfl,rfl⟩

private theorem remains (entry : Recorded m u s) (x : modules.source.Source)
    (hit : t ∈ (replace m u x).sources.val) : t = x ∨ t ∈ m.sources.val := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
  simp only [replace,RustM3.write_val,position_val] at get
  by_cases eq : u.val - 1 = i
  · rw [←eq,List.getElem?_set_self (List.getElem?_eq_some_iff.mp entry.2).choose] at get
    exact .inl (Option.some.inj get.symm)
  rw [List.getElem?_set_ne eq] at get
  exact .inr (List.mem_of_getElem? get)

theorem Files.install (old : Files rs cap profile base m g units)
    (entry : Recorded m u s) (blank : s.root = none)
    (put : Placed u s g h root a left) :
    Files rs cap profile base (replace m u (installed g u s root)) (tag h u root a)
      (units ++ [u]) := by
  have keep : Preserved g h := put.appended.2.2.1
  have names : Words.Embeds g.names (tag h u root a).names := keep.2.2.2.2.2.2.1
  refine ⟨(put.install entry blank old.history).1,?_,?_,?_,?_⟩
  · rw [same_urls (t := installed g u s root) entry rfl]
    exact old.requests
  · intro t hit
    rcases remains entry _ hit with rfl|earlier
    · exact parsed_later (old.parsed _ (List.mem_of_getElem? entry.2)) names rfl rfl rfl
    exact parsed_later (old.parsed _ earlier) names rfl rfl rfl
  · intro i x now ready
    rcases read_after entry _ now with ⟨rfl,_⟩|⟨_,prior⟩
    · simp
    exact List.mem_append.mpr (.inl (old.rooted _ _ prior ready))
  intro i j x y one two eq first second
  obtain ⟨b,seen,k1,done1⟩ := previous entry one
  obtain ⟨c,read,k2,done2⟩ := previous entry two
  exact old.unique i j b c seen read (k1.symm.trans (eq.trans k2)) (done1.symm.trans first)
    (done2.symm.trans second)

end RustM4.SourceImage.Imported
