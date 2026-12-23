import Proofs.Primitives

/-! Byte-string comparisons in the extracted code are against the entire
identifier. BMP surrogate replacement never participates in equality. -/

namespace RustM2

open Aeneas.Std katlang_kernel

def Ascii (xs : List U16) : Prop := ∀ u ∈ xs, u.val < 128

structure NameAt (t : Text) (s : Span) : Prop where
  ordered : s.start.val ≤ s.end.val
  bound : s.end.val ≤ t.val.length
  ascii : Ascii (unitsAt t s)
  free : ident t s ∉ reserved

theorem word_ascii {u : U16} {xs : List U16} (first : letter u.val)
    (tail : ∀ v ∈ xs, constituent v.val) : Ascii (u :: xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h
  · unfold letter at first
    omega
  · have := tail v h
    unfold constituent letter at this
    omega

private def codes (s : String) := s.toList.map Char.toNat

private theorem codes_inj {s t : String} : codes s = codes t ↔ s = t :=
  (List.map_inj_right (fun _ _ => Char.toNat_inj.mp)).trans String.toList_inj

private theorem spelling_codes {xs : List U16} (hx : Ascii xs) :
    codes (spelling xs) = xs.map UScalar.val := by
  simp only [codes, spelling, String.toList_ofList, List.map_map]
  apply List.map_inj_left.mpr
  intro x mem
  have := hx x mem
  exact (Char.toNat_ofNat _).trans (ite_eq_left (Or.inl (by omega)))

theorem ascii_word_eq {xs : List U16} (hx : Ascii xs) (s : String) :
    xs.map UScalar.val = s.toList.map Char.toNat ↔ spelling xs = s := by
  rw [← spelling_codes hx]
  exact codes_inj

private theorem cast_byte (u : U16) (b : U8) :
    u = UScalar.cast .U16 b ↔ u.val = b.val := by
  have small : b.val < 2 ^ 8 := b.hBounds
  rw [eqval,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by change _ < 2 ^ 16; omega)]

private theorem ascii_loop (bs : List U8) (xs : List U16) (it : Iter U8) (jt : Iter U16)
    (hb : Rest it bs) (hx : Rest jt xs) (len : xs.length = bs.length) :
    source.ascii_loop it jt = .ok (decide (xs.map UScalar.val = bs.map UScalar.val)) := by
  induction bs generalizing xs it jt with
  | nil =>
    have : xs = [] := by simpa using len
    rw [source.ascii_loop, exhausted hb]
    simp [this]
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨i,get,tl⟩ := more hb
      obtain ⟨j,get',tl'⟩ := more hx
      rw [source.ascii_loop,get]
      by_cases h : x.val = b.val <;>
        simp [get',lift,cast_byte,h,ih xs i j tl tl' (by simpa using len)]

theorem ordinal_ascii (word : Text) (bytes : Slice U8) :
    source.ascii word bytes = .ok (decide (word.val.map UScalar.val = bytes.val.map UScalar.val)) := by
  by_cases h : word.val.length = bytes.val.length
  · have p := ascii_loop _ _ _ _ (rest_start bytes) (rest_start word) h
    simpa [source.ascii,bne_iff_ne,eqval,h,core.slice.Slice.iter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using p
  have ne : word.val.map UScalar.val ≠ bytes.val.map UScalar.val :=
    fun e => h (by simpa using congrArg List.length e)
  simp [source.ascii,bne_iff_ne,h,ne]

theorem same (t : Text) {a b : Span} (ha : NameAt t a) (hb : NameAt t b) :
    source.same t a b = .ok (decide (ident t a = ident t b)) := by
  obtain ⟨l,get,hl⟩ := readRange t ha.ordered ha.bound
  obtain ⟨r,get',hr⟩ := readRange t hb.ordered hb.bound
  have cmp : ∀ x y, WP.spec (core.cmp.PartialEqU16.ne x y) (fun n => n = true ↔ ¬x = y) := by
    intro x y
    change WP.spec (.ok (decide (¬ x = y))) _
    simp [WP.spec_ok]
  obtain ⟨v,hv,eq⟩ := RustBinder.total
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU16 l r cmp)
  have he : ident t a = ident t b ↔ l = r := by
    rw [← codes_inj,ident,ident,spelling_codes ha.ascii,spelling_codes hb.ascii,
      List.map_inj_right (fun _ _ => UScalar.eq_of_val_eq), Slice.ext_iff, hl, hr]
    rfl
  simp only [source.same,get,get',bind_ok,hv]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [eq,decide_eq_true_iff,he]

private theorem ascii_array (word : Text) (n : Usize) (bs : List U8)
    (len : bs.length = n.val) (h : Ascii word.val) :
    source.ascii word (Array.to_slice (Array.make n bs len)) =
      .ok (decide (codes (spelling word.val) = bs.map UScalar.val)) := by
  rw [ordinal_ascii,spelling_codes h,Array.to_slice,Slice.from_val,Array.make_val]

theorem setting (t : Text) {s : Span} (h : NameAt t s) :
    source.setting t s = .ok (decide (ident t s ∈ ["MinDecimalPlaces","MaxDecimalPlaces"])) := by
  obtain ⟨w,get,eq⟩ := readRange t h.ordered h.bound
  change w.val = unitsAt t s at eq
  have hw : Ascii w.val := eq.symm ▸ h.ascii
  simp only [source.setting,get,lift,bind_ok,ascii_array _ _ _ _ hw,List.map_cons,List.map_nil]
  simp
  simp only [eq, ← show codes "MinDecimalPlaces" = [77,105,110,68,101,99,105,109,97,108,80,108,97,99,101,115] by rfl,
    ← show codes "MaxDecimalPlaces" = [77,97,120,68,101,99,105,109,97,108,80,108,97,99,101,115] by rfl,codes_inj,ident]
  split <;> simp_all
  rfl

end RustM2
