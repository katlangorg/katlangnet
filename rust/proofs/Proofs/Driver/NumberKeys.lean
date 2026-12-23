import Proofs.Driver.RepeatedBindings
import Proofs.Driver.Pieces

/-! Signs, including both spellings of zero, and exact reduced coefficient and quantum. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile}

variable {i : Nat}

variable {ns : List Word} {start : Bool} {idx : lexer.NumberId} {loc : source.Span}

theorem shapeSigned (w : SourceFile) {m n : decimal.Magnitude}
    (position : w.initial.numbers.val[idx.val]? = some m)
    (value : Decimal.unscaled n = Decimal.unscaled m)
    (neg : Bool) (ns : List Word) (i : Nat) :
    marker w.s ns i (.num neg idx.val loc) =
      .numeric (some (signed neg n.coefficient.val n.quantum.val)) := by
  simp [marker,shape,w.start.location.units,List.getElem?_map,position,Lex.value,signed]
  change n.coefficient.val*10^n.quantum.val = m.coefficient.val*10^m.quantum.val at value
  have same := congrArg Int.ofNat value
  simp at same
  rw [same]

def nonzeroSign (neg : Bool) (n : decimal.Magnitude) :=
  neg && decide (n.coefficient ≠ 0#u128)

def numberTag (neg : Bool) (n : decimal.Magnitude) :=
  if nonzeroSign neg n then 3#usize else 4#usize

theorem numbersSame (neg : Bool) (n : decimal.Magnitude) :
    signed neg n.coefficient.val n.quantum.val =
      signed (nonzeroSign neg n) n.coefficient.val n.quantum.val := by
  by_cases zero : n.coefficient = 0#u128
  · simp [nonzeroSign,zero,signed]
  simp [nonzeroSign,zero]

theorem numericPiece (neg : Bool) {n : decimal.Magnitude}
    (valid : Decimal.Canonical n.coefficient.val n.quantum.val) :
    Piece (.numeric (some (signed neg n.coefficient.val n.quantum.val)))
      [(numberTag neg n).val,n.quantum.val] [n.coefficient.val] := by
  have tag : (numberTag neg n).val = (if nonzeroSign neg n then 3 else 4) := by
    unfold numberTag;split <;> rfl
  rw [tag,numbersSame]
  apply Piece.number _ _ _ valid
  simp [nonzeroSign,eqval]

end

/-! Link the numeric head item directly to the lexical magnitude and the comparison law. -/

section

variable {w : SourceFile} {u : raw.Tree} {a : Point} {v : Reader}

variable {ps : List Pat} {i : Nat}

variable {ns : List Word} {h : Head} {outer start direct nested : Bool} {idx : lexer.NumberId}
  {loc : source.Span}

theorem observedNumber (a : Examined w.s start direct nested ps h)
    (position : idx.val < w.initial.numbers.val.length)
    (space : h.shape.symbols.val.length+2 ≤ Usize.max)
    (room : h.shape.coefficients.val.length < Usize.max) (neg : Bool) :
    Saw w ns start direct nested outer ps h i (.Number idx neg loc) (.num neg idx.val loc) := by
  let m := w.initial.numbers.val[idx.val]
  have present : w.initial.numbers.val[idx.val]? = some m := List.getElem?_eq_getElem position
  obtain ⟨n,get,unchanged,ok⟩ := Decimal.reduce m (w.start.numbers m (List.mem_of_getElem? present))
  obtain ⟨u,v,push,put,eq⟩ := twoWords (numberTag neg n) n.quantum space
  obtain ⟨cs,save,more⟩ := RustM2.push h.shape.coefficients n.coefficient room
  have item : Piece (marker w.s ns (i-h.root.val) (.num neg idx.val loc))
      [(numberTag neg n).val,n.quantum.val] [n.coefficient.val] := by
    rw [shapeSigned w present unchanged]
    exact numericPiece neg ok
  refine ⟨_,?_,otherPiece a (k := ⟨v,cs⟩) rfl rfl rfl rfl item eq (by simp [more,Names.digits])
    (by simp [stringWidth]) (by simp [stringWidth])⟩
  cases neg with
  | true =>
    by_cases zero : n.coefficient = 0#u128
    · simp [numberTag,nonzeroSign,zero] at push
      rw [zero] at save
      simp [Head.item,readAt,present,get,zero,push,put,save,simpleItem,general]
    have ne : n.coefficient.val ≠ 0 := by simpa [eqval] using zero
    simp [numberTag,nonzeroSign,zero] at push
    simp [Head.item,readAt,present,get,ne,push,put,save,simpleItem,general]
  | false =>
    simp [numberTag,nonzeroSign] at push
    simp [Head.item,readAt,present,get,push,put,save,simpleItem,general]

end

/-! Totality and the exact code for every item step of the real signature pass. -/

section

variable {w : SourceFile} {a : Point}

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {ns : List Word} {h : Head} {outer start direct nested : Bool} {row : raw.Pattern}

theorem examine (a : Examined w.s start direct nested ps h)
    (label : Label i row x) (valid : guardAt w 0 w.text.val.length x)
    (order : ns = classOf w.s (ps ++ (x::qs))) (room : ps.length < Usize.max)
    (space : h.shape.symbols.val.length+2+stringWidth x ≤ Usize.max)
    (coeffs : h.shape.coefficients.val.length < Usize.max) (outer : Bool) :
    Saw w ns start direct nested outer ps h i row x := by
  have two : h.shape.symbols.val.length+2 ≤ Usize.max := by omega
  cases label with
  | @bind b => exact readBinding (b := b) a valid room two order _ outer
  | hole => exact observedHole a two _
  | number => exact observedNumber a valid two coeffs _
  | text => exact observedText a valid space _
  | boolean => exact observedBool a two _ _
  | seq same => exact observedSequence a two same
  | list same => exact observedList a two same

end

/-! Budget forward through the symbol stream and both name and coefficient tables. -/

section

variable {w : SourceFile} {a : Point}

variable {ps : List Pat} {x : Pat} {i : Nat}

variable {ns : List Word} {h h' : Head} {start direct nested outer : Bool} {cost : Nat}

/-- The symbol and coefficient streams, and the set of names, are
separately bounded by the same remaining charge. -/
structure FitsHead (h : Head) (ps : List Pat) (cost : Nat) : Prop where
  names : ps.length + cost ≤ Usize.max
  symbols : h.shape.symbols.val.length + cost ≤ Usize.max
  coeffs : h.shape.coefficients.val.length + cost ≤ Usize.max

theorem FitsHead.change (fit : FitsHead h ps cost) (flag : Bool) :
    FitsHead {h with excess := flag} ps cost :=
  ⟨fit.names,fit.symbols,fit.coeffs⟩

theorem Contribution.next
    (e : Contribution w.s ns start direct nested outer ps h i x h')
    (fit : FitsHead h ps (2+stringWidth x+cost)) :
    FitsHead h' (ps++[x]) cost := by
  obtain ⟨a,b,_,sy,co,ha,hb⟩ := e.code
  have one := congrArg List.length sy
  have two := congrArg List.length co
  simp only [Names.digits,List.length_append,List.length_map] at one two
  obtain ⟨names,symbols,coeffs⟩ := fit
  constructor
  · simp only [List.length_append,List.length_singleton];omega
  · omega
  omega

end

end RustM3.Driver
