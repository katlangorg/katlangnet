import Proofs.Driver.NewNames
import Proofs.Driver.ScopeBudget
import Proofs.DecimalComparison

/-! A conflict requires two occurrences of the same name, one of them marked. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {p a : Point} {z : Reader}

variable {ps qs : List Pat} {x : Pat}

variable {s : Source} {word : Word} {test : Pat → Bool}

def writtenAs (s : Source) (p : Pat) := (patternName p).map s.spelling

theorem wordsOf (s : Source) (ps : List Pat) :
    immediateNames s ps = ps.filterMap (writtenAs s) := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    unfold immediateNames at *
    rw [List.filterMap_cons,List.filterMap_cons,writtenAs]
    cases patternName x <;> simp [ih]

def Clash (s : Source) (ps : List Pat) (test : Pat → Bool) :=
  ∃ x ∈ ps, test x = true ∧ ∃ word, writtenAs s x = some word ∧
    1 < (immediateNames s ps).count word

theorem conflict (s : Source) (ps : List Pat) (test : Pat → Bool) :
    repeated s ps test = true ↔ Clash s (flattened ps) test := by
  simp [repeated,Clash,writtenAs,Option.any_eq_true]
  rfl

theorem sameClash (perm : ps.Perm qs) :
    Clash s ps test ↔ Clash s qs test := by
  have words : (immediateNames s ps).Perm (immediateNames s qs) := by
    rw [wordsOf,wordsOf];exact perm.filterMap _
  simp only [Clash,perm.mem_iff,words.count_eq]

theorem twoPlaces {α : Type} {xs : List α} {x y : α}
    (f : α → Option Word) (left : x ∈ xs) (right : y ∈ xs)
    (a : f x = some word) (b : f y = some word) (ne : x ≠ y) :
    1 < (xs.filterMap f).count word := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.filterMap_cons]
    rcases List.mem_cons.mp left with h|hx
    · subst z
      have hy := (List.mem_cons.mp right).resolve_left (Ne.symm ne)
      have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨y,hy,b⟩)
      rw [a,List.count_cons_self];omega
    rcases List.mem_cons.mp right with h|hy
    · subst z
      have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨x,hx,a⟩)
      rw [b,List.count_cons_self];omega
    specialize ih hx hy
    cases f z <;> simp [List.count_cons] <;> omega

end

/-! New and repeated binders extend the occurrence condition exactly. -/

section

variable {z : Reader}

variable {ps : List Pat} {x : Pat}

variable {s : Source} {word : Word} {test : Pat → Bool} {y : Pat}

theorem oneMore (s : Source) (ps : List Pat) {x : Pat} (eq : writtenAs s x = some word) :
    immediateNames s (ps++[x]) = immediateNames s ps ++ [word] := by
  simp [wordsOf,eq]

theorem sameNames (s : Source) (ps : List Pat) {x : Pat} (eq : patternName x = none) :
    immediateNames s (ps++[x]) = immediateNames s ps := by
  simp [immediateNames,eq]

theorem earlierWord (mem : x ∈ ps) (eq : writtenAs s x = some word) :
    word ∈ immediateNames s ps := by
  rw [wordsOf]
  exact List.mem_filterMap.mpr ⟨x,mem,eq⟩

theorem clashSkip (eq : patternName x = none) : Clash s (ps++[x]) test ↔ Clash s ps test := by
  simp only [Clash,sameNames s ps eq,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨y,mem|rfl,used,z,old,h⟩
    · exact ⟨y,mem,used,z,old,h⟩
    simp [writtenAs,eq] at old
  rintro ⟨y,mem,used,z,old,h⟩
  exact ⟨y,.inl mem,used,z,old,h⟩

theorem clashFresh (eq : writtenAs s x = some word) (fresh : word ∉ immediateNames s ps) :
    Clash s (ps++[x]) test ↔ Clash s ps test := by
  simp only [Clash,oneMore s ps eq,List.count_append,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨y,mem|rfl,used,z,old,h⟩
    · have ne : z ≠ word := by rintro rfl;exact fresh (earlierWord mem old)
      exact ⟨y,mem,used,z,old,by simpa [List.count_cons,Ne.symm ne] using h⟩
    obtain rfl := Option.some.inj (eq.symm.trans old)
    simp [List.count_eq_zero_of_not_mem fresh] at h
  rintro ⟨y,mem,used,z,old,h⟩
  exact ⟨y,.inl mem,used,z,old,by omega⟩

theorem clashAgain (eq : writtenAs s x = some word)
    (earlier : y ∈ ps) (same : writtenAs s y = some word) :
    Clash s (ps++[x]) test ↔ Clash s ps test ∨ test x = true ∨ test y = true := by
  simp only [Clash,oneMore s ps eq,List.count_append,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨z,mem|rfl,used,n,old,h⟩
    · by_cases identical : n = word
      · subst n
        by_cases original : z = y
        · exact .inr (.inr (original ▸ used))
        exact .inl ⟨z,mem,used,word,old,by
          rw [wordsOf];exact twoPlaces _ mem earlier old same original⟩
      exact .inl ⟨z,mem,used,n,old,by simpa [List.count_cons,Ne.symm identical] using h⟩
    exact .inr (.inl used)
  have size := List.count_pos_iff.mpr (earlierWord earlier same)
  rintro (⟨z,mem,used,n,old,h⟩|new|prev)
  · exact ⟨z,.inl mem,used,n,old,by omega⟩
  · exact ⟨x,.inr rfl,new,word,eq,by rw [List.count_cons_self,List.count_nil];omega⟩
  exact ⟨y,.inl earlier,prev,word,same,by rw [List.count_cons_self,List.count_nil];omega⟩

end

/-! First-occurrence classes record an actual earlier binder at the corresponding index. -/

section

variable {a : Point} {v : Reader}

variable {ps : List Pat} {x : Pat}

open catalog Names

def alphabet (words : List Word) := words.foldl introduce []

theorem alphabet_extra (ns : List Word) (x : Word) :
    alphabet (ns++[x]) = introduce (alphabet ns) x := by simp [alphabet]

theorem throughFold (ns vs : List Word) (x : Word) :
    x ∈ vs.foldl introduce ns ↔ x ∈ ns ∨ x ∈ vs := by
  induction vs generalizing ns with
  | nil => simp
  | cons a vs ih =>
    rw [List.foldl_cons,ih,introduce]
    split <;> simp <;> grind

theorem inAlphabet (ns : List Word) (x : Word) : x ∈ alphabet ns ↔ x ∈ ns := by
  simp [alphabet,throughFold]

theorem alphabet_bound (ns vs : List Word) :
    (vs.foldl introduce ns).length ≤ ns.length+vs.length := by
  induction vs generalizing ns with
  | nil => simp
  | cons x vs ih =>
    rw [List.foldl_cons,List.length_cons]
    apply (ih _).trans
    unfold introduce
    split <;> simp; omega

theorem wordsBound (s : Source) (ps : List Pat) :
    (alphabet (immediateNames s ps)).length ≤ ps.length := by
  have := alphabet_bound [] (immediateNames s ps)
  have size := List.length_filterMap_le (f := patternName) (l := ps)
  simp [immediateNames] at this
  unfold alphabet immediateNames
  omega

def classOf (s : Source) (ps : List Pat) :=
  alphabet (immediateNames s ps)

def firstTyped (s : Source) (ps : List Pat) (word : Word) (tag : raw.Binder) :=
  ∃ loc, Syntax.Pattern.bind loc (binding tag) ∈ ps ∧ s.spelling loc = word

def RecordOf (s : Source) (ps : List Pat) (c : Catalog) (v : Vec raw.Binder) :=
  Named c (classOf s ps) ∧ List.Forall₂ (firstTyped s ps) (classOf s ps) v.val

variable {s : Source} {c : Catalog} {v' : Vec raw.Binder}

theorem RecordOf.limit (h : RecordOf s ps c v') : v'.val.length ≤ ps.length :=
  h.2.length_eq.symm.le.trans (wordsBound s ps)

theorem RecordOf.lookup (h : RecordOf s ps c v') {word : Word}
    (mem : word ∈ immediateNames s ps) :
    ∃ tag, v'.val[(classOf s ps).idxOf word]? = some tag ∧ firstTyped s ps word tag := by
  have present : word ∈ classOf s ps := (inAlphabet _ _).mpr mem
  have chosen : (classOf s ps)[(classOf s ps).idxOf word]? = some word := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem present),List.getElem_idxOf]
  generalize (classOf s ps).idxOf word = n at chosen ⊢
  have valid := h.2
  generalize classOf s ps = xs at chosen valid
  generalize v'.val = ys at valid ⊢
  induction valid generalizing n with
  | nil => simp at chosen
  | cons first _ ih =>
    cases n with
    | zero => simp at chosen;cases chosen;exact ⟨_,rfl,first⟩
    | succ n => exact ih n chosen

theorem keepTypes (h : RecordOf s ps c v') (x : Pat) :
    List.Forall₂ (firstTyped s (ps++[x])) (classOf s ps) v'.val := by
  have old := h.2
  generalize classOf s ps = xs at *
  generalize v'.val = ys at *
  induction old with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨loc,mem,eq⟩ := first
    exact .cons ⟨loc,List.mem_append_left _ mem,eq⟩ ih

end

/-! An injective row code with one stream for symbols and a second stream for coefficients. -/

section

variable {a : Point} {v : Reader}

variable {ps : List Pat} {x : Pat} {i j : Nat}

open Names Grammar

/-- While reading one row, a structural marker carries the ordinal
of the row for its children. The logical source shape instead records
the size of that row. Both number occurrences in preorder. -/
def marker (s : Source) (names : List Word) (j : Nat) (x : Pat) :=
  match x with
  | .seq .. => Shape.seq j
  | .list .. => Shape.list j
  | _ => shape s names x

def rowShape (s : Source) (names : List Word) : Nat → List Pat → List Shape
  | _,[] => []
  | j,x::xs => marker s names j x :: rowShape s names (j+(sublevels x).length) xs

def tableShape (s : Source) (names : List Word) : Nat → List (List Pat) → List (List Shape)
  | _,[] => []
  | i,xs::xss => rowShape s names (i+1) xs :: tableShape s names (i+1) xss

def signed (negative : Bool) (coefficient quantum : Nat) : Int :=
  let v := Int.ofNat (coefficient * 10^quantum)
  if negative then -v else v

/-- Codes are length-prefixed per row. Inside a row the initial symbol
fixes the number of symbols consumed by an item. A numeric item also
consumes one coefficient from the separate coefficient stream. -/
inductive Piece : Shape → List Nat → List Nat → Prop where
  | plain (i : Nat) : Piece (.binder i false) [0,i] []
  | collect (i : Nat) : Piece (.binder i true) [1,i] []
  | hole (i : Nat) : Piece (.hole i) [2,i] []
  | number (neg : Bool) (c q : Nat) (normalized : Decimal.Canonical c q)
      (sign : neg = true → c ≠ 0) :
    Piece (.numeric (some (signed neg c q))) [if neg then 3 else 4,q] [c]
  | text (xs : Word) : Piece (.string xs) (5::xs.length::Names.digits xs) []
  | yes : Piece (.boolean true) [6] []
  | no : Piece (.boolean false) [7] []
  | seq (j : Nat) : Piece (.seq j) [8,j] []
  | list (j : Nat) : Piece (.list j) [9,j] []

inductive Row : List Shape → List Nat → List Nat → Prop where
  | nil : Row [] [] []
  | cons {x xs a b c d} : Piece x a b → Row xs c d → Row (x::xs) (a++c) (b++d)

inductive Matrix : List (List Shape) → List Nat → List Nat → Prop where
  | nil : Matrix [] [] []
  | cons {xs xss a b c d} : Row xs a b → Matrix xss c d →
    Matrix (xs::xss) (xs.length :: (a++c)) (b++d)

abbrev HasKey (s : Source) (ps : List Pat) (k : catalog.Key) :=
  let ls := ps :: restLevels ps
  Matrix (tableShape s (classOf s ls.flatten) 0 ls)
    (Names.digits k.symbols.val) (Names.digits k.coefficients.val)

end

end RustM3.Driver
