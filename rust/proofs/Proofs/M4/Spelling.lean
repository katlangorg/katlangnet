import Relations.M4.Spelling
import Proofs.M4.Iteration
import Proofs.Names.Index

/-! The two tables of Graph.Names are in lockstep. Equality of handles
coincides with equality of tagged spellings. A collision of the first
sequence with the two integers of a synthetic name is harmless. -/

namespace RustM4.Words

open Aeneas.Std katlang_kernel RustM2

def symbols : Word → List Usize
  | .text xs => xs.map core.convert.num.FromUsizeU16.from
  | .synthetic u n _ => [u,n]

def tags : Word → List U128
  | .text _ => []
  | .synthetic _ _ true => [1#u128]
  | .synthetic _ _ false => [0#u128]

structure Key (k : catalog.Key) (w : Word) : Prop where
  first : k.symbols.val = symbols w
  second : k.coefficients.val = tags w

structure Indexed (t : graph.Names) : Prop where
  valid : RustM3.Names.Indexed t.index
  size : t.index.keys.val.length = t.words.val.length
  keys : ∀ i w, Spells t i w → ∃ k, t.index.keys.val[i.val]? = some k ∧ Key k w

variable {t u v : graph.Names} {w z : Word} {k : catalog.Key}

theorem Key.deterministic (h : Key k w) (g : Key k z) : w = z := by
  have a := h.first.symm.trans g.first
  have b := h.second.symm.trans g.second
  have injective : Function.Injective core.convert.num.FromUsizeU16.from := by
    intro x y he
    have eq := congrArg UScalar.val he
    simp only [core.convert.num.FromUsizeU16.from_val_eq] at eq
    exact UScalar.eq_of_val_eq eq
  cases w <;> cases z
  · simp only [symbols] at a
    exact congrArg Word.text (List.map_injective_iff.mpr injective a)
  · rename_i _ _ _ f
    cases f <;> cases b
  · rename_i _ _ f _
    cases f <;> cases b
  · rename_i _ _ f _ _ g'
    cases f <;> cases g' <;> simp [tags,symbols] at a b ⊢ <;> exact a

theorem Key.unique {y : catalog.Key} (h : Key k w) (g : Key y w) : k = y := by
  apply RustM3.Names.identical
  simp [RustM3.Names.rank,h.first,h.second,g.first,g.second]

theorem Indexed.identifies (h : Indexed t) : Identifies t := by
  intro i j x y l r
  constructor
  · rintro rfl
    exact Option.some.inj (l.symm.trans r)
  intro eq
  subst y
  obtain ⟨_,get,a⟩ := h.keys _ _ l
  obtain ⟨_,got,b⟩ := h.keys _ _ r
  rw [a.unique b] at get
  exact UScalar.eq_of_val_eq ((List.Nodup.getElem?_inj
    (List.getElem?_eq_some_iff.mp get).choose h.valid.unique).mp (get.trans got.symm))

theorem Indexed.present (h : Indexed t) {i : graph.Name}
    (get : t.index.keys.val[i.val]? = some k) (p : Key k w) : Spells t i w := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [h.size] at lt
  have seen : Spells t i (label t.words.val[i.val]) := by simp [Spells,lt]
  obtain ⟨a,lookup,rep⟩ := h.keys _ _ seen
  have eq := Option.some.inj (get.symm.trans lookup)
  subst a
  exact p.deterministic rep ▸ seen

theorem Embeds.refl (t : graph.Names) : Embeds t t := fun _ _ h => h

theorem Embeds.trans (a : Embeds t u) (b : Embeds u v) : Embeds t v :=
  fun i x h => b i x (a i x h)

theorem Indexed.empty : Indexed ⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩ :=
  ⟨RustM3.Names.empty,rfl,by simp [Spells]⟩

structure Inserted (t u : graph.Names) (i : graph.Name) (w : Word) : Prop where
  index : Indexed u
  old : Embeds t u
  size : u.words.val.length ≤ t.words.val.length + 1
  «name» : Spells u i w

theorem reused (h : Indexed t) {i : graph.Name}
    (get : t.index.keys.val[i.val]? = some k) (p : Key k w) : Inserted t t i w :=
  ⟨h,Embeds.refl _,by omega,h.present get p⟩

theorem extended (h : Indexed t) (p : Key k w) {i : graph.Name} {d : catalog.Catalog}
    (ok : RustM3.Names.Indexed d) (atKey : i.val = t.index.keys.val.length)
    (keys : d.keys.val = t.index.keys.val ++ [k])
    (a : graph.Spelling) (spells : label a = w) {words : Vec graph.Spelling}
    (items : words.val = t.words.val ++ [a]) : Inserted t ⟨d,words⟩ i w := by
  rw [h.size] at atKey
  refine ⟨⟨ok,by simp [keys,items,h.size],?_⟩,?_,by simp [items],?_⟩
  · intro j x seen
    simp only [Spells,items] at seen
    by_cases earlier : j.val < t.words.val.length
    · rw [List.getElem?_append_left earlier] at seen
      obtain ⟨q,read,valid⟩ := h.keys j x seen
      exact ⟨q,by rw [keys,List.getElem?_append_left (by rwa [h.size])]; exact read,valid⟩
    rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at seen
    have last : j.val = t.words.val.length := by
      by_contra later
      have no : 1 ≤ j.val - t.words.val.length := by omega
      rw [List.getElem?_eq_none (by simpa using no)] at seen
      contradiction
    simp [last,spells] at seen
    subst x
    exact ⟨k,by simp [keys,last,←h.size],p⟩
  · intro j x seen
    obtain ⟨_,get,_⟩ := h.keys _ _ seen
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [h.size] at lt
    simp only [Spells,items,List.getElem?_append_left lt]
    exact seen
  · simp [Spells,atKey,items,spells]

end RustM4.Words
