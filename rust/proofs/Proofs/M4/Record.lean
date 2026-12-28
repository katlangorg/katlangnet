import Proofs.M4.DuplicateName
import Proofs.M4.Priority
import Proofs.M4.Index

/-! The table is shared between levels. An insertion by this level
cannot hide a duplicate useful to a later level. A miss does not move
the position retained for the first duplicate. -/

namespace RustM4.Duplicate

open Aeneas.Std katlang_kernel RustM2 Ownership

abbrev Order := admission.order.Order

def record (o : Order) (t : scope.Index graph.Member) (atSite : Option graph.Member) : Order :=
  { o with members := t, duplicate := o.duplicate.or atSite }

theorem scan {g ids xs owner} (reads : List.Forall₂ (Reads g) ids xs)
    {it} (tail : Rest it ids) {o : Order} (ok : Aligned o.members)
    {seen} (seenHere : Present o.members owner seen)
    (room : o.members.entries.val.length + ids.length ≤ Usize.max) :
    ∃ t, admission.order.Order.record_loop it o g owner =
        .ok (record o t ((second xs seen).map (·.id))) ∧
      Aligned t ∧ t.entries.val.length ≤ o.members.entries.val.length + ids.length ∧
      ∀ i, i ≠ owner → ∀ n m, Entry t i n m ↔ Entry o.members i n m := by
  induction reads generalizing o it seen with
  | nil =>
    refine ⟨o.members,?_,ok,by simp,fun _ _ _ _ => Iff.rfl⟩
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok]
    cases o with | mk _ _ dup _ _ _ _ _ _ => cases dup <;> rfl
  | @cons m p ps qs read _ ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨eq,a,stored,word⟩ := read
    subst m
    simp only [List.length_cons] at room
    obtain ⟨fresh,u,add,valid,isNew,updated⟩ := Ownership.insert ok owner p.word p.id (by omega)
    rw [←seenHere] at isNew
    rw [admission.order.Order.record_loop,get,bind_ok]
    have prop := (Admit.property_iff _ _ _).mpr stored
    cases fresh
    · change u = o.members at updated
      subst u
      have repeated : p.word ∈ seen := by simpa using isNew
      let found := record o o.members (some p.id)
      obtain ⟨t,run,good,len,old⟩ := ih rest (o := found) ok seenHere
        (by simp only [found,record]; omega)
      refine ⟨t,?_,good,by simp only [found,record] at len; simp; omega,old⟩
      cases h : o.duplicate <;>
        simp [prop,word,add,core.option.Option.is_none,second,repeated,record,found,h] at run ⊢ <;>
        exact run
    · obtain ⟨size,lookup⟩ := updated
      have notYet : p.word ∉ seen := isNew.mp rfl
      have now : Present u owner (p.word::seen) := by
        intro n
        rw [List.mem_cons,seenHere n]
        simp only [lookup]
        constructor
        · rintro (rfl|⟨id,before⟩)
          · exact ⟨_,.inr ⟨trivial,rfl,rfl⟩⟩
          exact ⟨id,.inl before⟩
        rintro ⟨id,before|⟨_,same,_⟩⟩
        · exact .inr ⟨id,before⟩
        exact .inl same
      let next := { o with members := u }
      have step : u.entries.val.length = o.members.entries.val.length + 1 := by simp [size]
      obtain ⟨t,run,good,len,old⟩ := ih rest (o := next) valid now
        (by simp only [next]; omega)
      refine ⟨t,?_,good,by simp only [next] at len; simp; omega,?_⟩
      · simpa [prop,word,add,second,notYet,record,next] using run
      intro i other n m
      rw [old i other]
      change Entry u i n m ↔ _
      simp [lookup,other]

theorem within {g a xs t}
    (read : List.Forall₂ (Reads g) a xs) {o : Order}
    (clean : o.duplicate = none) (aligned : Aligned o.members)
    (unused : Present o.members t []) (space : o.members.entries.val.length + a.length ≤ Usize.max)
    {it} (rest : Rest it a) {n : Admit.Labels} (faith : Faithful n.word (xs.map Site.word))
    : ∃ keys, admission.order.Order.record_loop it o g t =
        .ok (record o keys (candidate xs)) ∧ Aligned keys ∧
        ((record o keys (candidate xs)).duplicate.bind fun i => Admit.means n g (.Duplicate i)) =
          (KatLang.Algorithm.findDuplicatePropName.firstDuplicateName
            ((xs.map Site.word).map n.word)).map KatLang.AdmissionViolation.duplicateProperty := by
  obtain ⟨k,run,ok,_⟩ := scan read rest aligned unused space
  exact ⟨k,run,ok,by simpa [record,clean] using translated faith read⟩

end RustM4.Duplicate
