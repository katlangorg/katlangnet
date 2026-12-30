import Proofs.M4.ImportInstall

/-! Source-table facts required at the acquisition boundary. A record
can be saved before it is usable, so a request, a parsed source, an
installed root and a completed module are four distinct facts. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

structure Files (rs : List Resource) (cap : Usize) (profile : reader.Profile)
    (base : graph.Graph) (m : modules.source.Modules) (g : graph.Graph)
    (units : List graph.Unit) : Prop where
  history : History rs m base g units m.splices.val
  requests : (m.sources.val.map (·.url)).Sublist m.requests.val
  parsed : ∀ s ∈ m.sources.val, Parsed rs g cap profile s
  rooted : ∀ u s, Recorded m u s → s.root.isSome = true → u ∈ units
  unique : ∀ i j x y, Recorded m i x → Recorded m j y →
    x.url = y.url → x.completed = true → y.completed = true → i = j

variable {rs : List Resource} {cap : Usize} {profile : reader.Profile}
  {base g h : graph.Graph} {m : modules.source.Modules} {units : List graph.Unit}
  {u j : graph.Unit} {s t : modules.source.Source}

theorem Files.member_iff (old : Files rs cap profile base m g units) (entry : Recorded m u s) :
    u ∈ units ↔ s.root.isSome = true := by
  refine ⟨?_,old.rooted u s entry⟩
  intro hit
  obtain ⟨_,atId,root⟩ := listed old.history hit
  cases Option.some.inj (atId.2.symm.trans entry.2)
  exact Option.isSome_iff_ne_none.mpr root

theorem parsed_later (prior : Parsed rs g cap profile s)
    (emb : Words.Embeds g.names h.names)
    (url : t.url = s.url) (text : t.text = s.text) (tree : t.tree = s.tree) :
    Parsed rs h cap profile t := by
  obtain ⟨w,r,p,word,rest⟩ := prior
  unfold Parsed
  rw [url,text,tree]
  exact ⟨w,r,p,emb _ _ word,rest⟩

private theorem slot {m : modules.source.Modules} (entry : Recorded m u s) :
    0 < u.val := Nat.pos_of_ne_zero fun eq => entry.1 (UScalar.eq_of_val_eq eq)

theorem read_after (atUnit : Recorded m u s) (x : modules.source.Source)
    (record : Recorded (replace m u x) j t) :
    (j = u ∧ t = x) ∨ (j ≠ u ∧ Recorded m j t) := by
  by_cases same : j = u
  · subst j
    exact .inl ⟨rfl,Option.some.inj (record.2.symm.trans (written atUnit x).2)⟩
  have ne : u.val - 1 ≠ j.val - 1 := by
    have := slot atUnit
    have := slot record
    intro eq
    exact same (UScalar.eq_of_val_eq (by omega))
  exact .inr ⟨same,record.1,by simpa [replace,RustM3.write_val,position_val,ne] using record.2⟩

theorem same_urls (atUnit : Recorded m u s) (url : t.url = s.url) :
    (replace m u t).sources.val.map (·.url) = m.sources.val.map (·.url) := by
  have read : (m.sources.val.map (·.url))[u.val-1]? = some t.url := by
    simp [atUnit.2,url]
  simp only [replace,RustM3.write_val,position_val,List.map_set]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
  rw [←eq,List.set_getElem_self]

end RustM4.SourceImage.Imported
