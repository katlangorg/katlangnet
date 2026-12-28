import Relations.M4.HostTree

/-! Two texts with the same UTF-16 units are the same text. A surrogate
pair starts with a unit that no other character has. So a stored name has
one text. -/

namespace RustM2.Encoding

open Aeneas.Std

theorem spelled (c : Char) : ∃ u us, utf16 c = u::us ∧
    ((c.toNat < 65536 ∧ u.val = c.toNat ∧ us = []) ∨
      (¬c.toNat < 65536 ∧ u.val = 55296 + (c.toNat - 65536) / 1024 ∧
        ∃ v, us = [v] ∧ v.val = 56320 + (c.toNat - 65536) % 1024)) := by
  unfold utf16
  split
  · next small => exact ⟨_,_,rfl,.inl ⟨small,rfl,rfl⟩⟩
  · next large => exact ⟨_,_,rfl,.inr ⟨large,rfl,_,rfl,rfl⟩⟩

theorem letter {c d : Char} (h : c.toNat = d.toNat) : c = d := by
  rw [←Char.ofNat_toNat c,h,Char.ofNat_toNat]

theorem letters_injective : ∀ {cs ds : List Char}, cs.flatMap utf16 = ds.flatMap utf16 → cs = ds
  | [],[],_ => rfl
  | [],d::ds,h => by
    obtain ⟨u,us,eq,_⟩ := spelled d
    simp [eq] at h
  | c::cs,[],h => by
    obtain ⟨u,us,eq,_⟩ := spelled c
    simp [eq] at h
  | c::cs,d::ds,h => by
    obtain ⟨u,us,eq,one⟩ := spelled c
    obtain ⟨v,vs,eq',two⟩ := spelled d
    simp only [List.flatMap_cons,eq,eq',List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,rest⟩ := h
    have valid : c.toNat.isValidChar := c.valid
    have valid' : d.toNat.isValidChar := d.valid
    unfold Nat.isValidChar at valid valid'
    rcases one with ⟨small,first,rfl⟩|⟨large,first,x,rfl,second⟩ <;>
      rcases two with ⟨small',first',rfl⟩|⟨large',first',y,rfl,second'⟩
    · rw [letter (first.symm.trans first'),letters_injective rest]
    · omega
    · omega
    · simp only [List.cons_append,List.nil_append,List.cons.injEq] at rest
      obtain ⟨rfl,rest⟩ := rest
      rw [letter (c := c) (d := d) (by omega),letters_injective rest]

theorem units_injective {s t : String} (h : units s = units t) : s = t :=
  String.toList_inj.mp (letters_injective h)

end RustM2.Encoding

namespace RustM4.HostTree

open katlang_kernel

/-- A stored name has one text. -/
theorem worded_one {g : graph.Graph} {word word' : graph.Name → String} {n : graph.Name}
    (h : Worded g word n) (h' : Worded g word' n) : word n = word' n := by
  unfold Worded Heads.readsText Words.Spells at h h'
  rw [h] at h'
  exact RustM2.Encoding.units_injective (Words.Word.text.inj (Option.some.inj h'))

end RustM4.HostTree
