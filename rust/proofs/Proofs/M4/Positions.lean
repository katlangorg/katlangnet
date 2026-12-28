import Proofs.M4.Masks

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {xs ys : List Nat} {ks : List Key} {v w : Marking} {a : Assignment}

theorem unique_ids (h : ks.Nodup) : (ids ks).Nodup :=
  h.map (fun _ _ eq => UScalar.eq_of_val_eq eq)

theorem represents_pick (d : ks.Nodup) (v : Marking) : represents ks v (pick ks v) := by
  intro j k hit
  have item : (ids ks)[j]? = some k.val := by simp [ids,hit]
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp item
  have offset : (ids ks).idxOf k.val = j := by rw [←eq,(unique_ids d).idxOf_getElem]
  apply Bool.eq_iff_iff.mpr
  simp [classOf,pick,List.mem_of_getElem? item,offset]

theorem back (ks : List Key) (ys : List Nat) : represents ks (positions ks ys) ys := by
  intro i k h
  simp [positions,h]

theorem represented (d : ks.Nodup) (good : validClass ks ys) (h : represents ks v ys) :
    pick ks v = ys := by
  refine Eq.trans ?_ (recover (unique_ids d) good)
  apply List.filter_congr
  intro i mem
  obtain ⟨k,occurs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp occurs
  have get : (ids ks)[j]? = some k.val := by simp [ids,hit]
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp get
  have offset : (ids ks).idxOf k.val = j := by rw [←eq,(unique_ids d).idxOf_getElem]
  exact offset ▸ (h j k hit).symm

theorem fit_pick (d : ks.Nodup) (width : a.values.val.length = ks.length)
    (fit : Extends a.values.val v) : belongs ks a (pick ks v) := by
  intro j b atJ
  have pos := (List.getElem?_eq_some_iff.mp atJ).choose
  rw [width] at pos
  have item := List.getElem?_eq_getElem pos
  exact ((back ks (pick ks v) j _ item).symm.trans (represents_pick d v j _ item)).trans (fit j b atJ)

theorem consistent {a : Assignment} (closed : Complete a.values.val)
    (length : a.values.val.length = ks.length) (fit : Extends a.values.val v)
    (read : Extends a.values.val w) (i : Nat) (atI : i < ks.length) : v i = w i :=
  (read i _ (bit_at closed (by rwa [length]) fit)).symm

theorem extend (a : Assignment) : ∃ v, Extends a.values.val v :=
  ⟨fun i => (a.values.val[i]?).join.getD false,fun i b h => by simp [h]⟩

end RustM4.Support
