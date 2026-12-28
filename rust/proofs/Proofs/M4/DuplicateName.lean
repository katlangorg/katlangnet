import Relations.M4.Duplicates

namespace RustM4.Duplicate

open Aeneas.Std katlang_kernel

theorem found {p xs seen} (reported : second xs seen = some p) : p ∈ xs := by
  induction xs generalizing seen with
  | nil => cases reported
  | cons q qs ih =>
    rw [second] at reported
    split at reported
    · cases reported
      exact .head _
    exact .tail _ (ih reported)

theorem origin {g xs ids p} (reads : List.Forall₂ (Reads g) ids xs)
    (reported : second xs [] = some p) :
    p.id ∈ ids ∧ ∃ a, g.members.val[p.id.val]? = some a ∧ a.name = p.word := by
  have mem := found reported
  clear reported
  induction reads with
  | nil => cases mem
  | cons read _ ih =>
    rcases List.mem_cons.mp mem with eq|more
    · obtain ⟨rfl,proof⟩ := read
      subst p
      exact ⟨.head _,proof⟩
    obtain ⟨atI,body⟩ := ih more
    exact ⟨.tail _ atI,body⟩

private theorem corresponding {spell : graph.Name → KatLang.Ident} {xs seen}
    (faith : Faithful spell (xs.map Site.word ++ seen)) :
    (second xs seen).map (fun p => spell p.word) =
      KatLang.Algorithm.findDuplicatePropName.firstDuplicateName.go
        ((xs.map Site.word).map spell) (seen.map spell) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons p xs ih =>
    have equal : (seen.map spell).elem (spell p.word) = true ↔ p.word ∈ seen := by
      simp only [List.elem_iff,List.mem_map]
      constructor
      · rintro ⟨q,m,eq⟩
        have same := faith q (List.mem_append_right _ m) p.word (by simp) eq
        rwa [←same]
      intro mem
      exact ⟨p.word,mem,rfl⟩
    have keep : Faithful spell (xs.map Site.word ++ p.word::seen) := by
      have sub : ∀ i ∈ xs.map Site.word ++ p.word::seen,
          i ∈ (p::xs).map Site.word ++ seen := by
        intro i mem
        simp only [List.map_cons,List.mem_append,List.mem_cons] at mem ⊢
        rcases mem with m|e|m
        · exact .inl (.inr m)
        · exact .inl (.inl e)
        exact .inr m
      exact fun _ a _ b => faith _ (sub _ a) _ (sub _ b)
    rw [second,List.map_cons,List.map_cons,
      KatLang.Algorithm.findDuplicatePropName.firstDuplicateName.go]
    by_cases hit : p.word ∈ seen
    · rw [ite_eq_left hit,ite_eq_left (equal.mpr hit)]
      rfl
    rw [ite_eq_right hit,ite_eq_right (mt equal.mp hit)]
    exact ih keep

theorem canonical {spell : graph.Name → KatLang.Ident} {xs : List Site}
    (faith : Faithful spell (xs.map Site.word)) :
    (second xs []).map (fun p => spell p.word) =
    KatLang.Algorithm.findDuplicatePropName.firstDuplicateName
      ((xs.map Site.word).map spell) := corresponding (by simpa using faith)

theorem translated {n : Admit.Labels} {xs ids g}
    (faith : Faithful n.word (xs.map Site.word)) (reads : List.Forall₂ (Reads g) ids xs) :
    ((candidate xs).bind fun i => Admit.means n g (.Duplicate i)) =
      (KatLang.Algorithm.findDuplicatePropName.firstDuplicateName
        ((xs.map Site.word).map n.word)).map KatLang.AdmissionViolation.duplicateProperty := by
  rw [←canonical faith,candidate]
  cases hit : second xs [] with
  | none => rfl
  | some p =>
    obtain ⟨_,a,get,word⟩ := origin reads hit
    simp [Admit.means,get,word]

end RustM4.Duplicate
