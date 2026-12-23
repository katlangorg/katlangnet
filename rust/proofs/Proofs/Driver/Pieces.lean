import Proofs.Driver.ScopeBudget
import Proofs.Driver.Binders
import Proofs.Driver.RepeatedBindings

/-! Disjoint written strings and bounded patterns fit every temporary signature vector. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {p a : Point}

variable {ps qs : List Pat} {x : Pat} {i j : Nat}

def stringWidth : Pat → Nat
  | .string loc _ => loc.end.val - loc.start.val
  | _ => 0

def outlay (ps : List Pat) := 2*ps.length + (ps.map stringWidth).sum

theorem Trail.width (ordered : Trail w i j ps) :
    (ps.map stringWidth).sum + i ≤ j := by
  induction ordered with
  | nil le => simpa using le
  | @cons i k j x xs le guard _ ih =>
    have size : stringWidth x + i ≤ k := by
      cases x with
      | string s _ =>
        obtain ⟨_,_,_⟩ := guard
        rw [stringWidth];omega
      | _ => simpa [stringWidth] using le
    rw [List.map_cons,List.sum_cons];omega

theorem Trail.valid (ordered : Trail w i j ps) (high : j ≤ w.text.val.length)
    (x : Pat) (mem : x ∈ ps) : guardAt w 0 w.text.val.length x := by
  induction ordered with
  | nil => contradiction
  | @cons i k j a xs _ guard tail ih =>
    rcases List.mem_cons.mp mem with rfl|e
    · have upto := tail.le.trans high
      cases x with
      | bind id nameForm => exact ⟨guard.1.widen (Nat.zero_le _) upto,guard.2⟩
      | string id _ => exact RangeAt.widen guard (Nat.zero_le _) upto
      | _ => exact guard
    exact ih high e

theorem levelBudget (ordered : InOrder w p a ps) (capacity : pieces ps + 1 ≤ Usize.max) :
    (ps::restLevels ps).length + outlay (ps::restLevels ps).flatten ≤ Usize.max := by
  have huge := platform
  have width := ordered.width
  have high := (offset_end w a.index).trans w.start.bound
  have bound := levelCount ps
  have perm := orderVisit ps
  unfold outlay
  rw [perm.length_eq,(perm.map stringWidth).sum_eq,List.length_cons]
  unfold pieces at capacity
  omega

theorem outlay_append (ps qs : List Pat) :
    outlay (ps++qs) = outlay ps + outlay qs := by
  simp [outlay];omega

theorem levelBudget_cons (x : Pat) (ps : List Pat) :
    outlay (x::ps) = 2+stringWidth x+outlay ps := by
  simp [outlay];omega

end

/-! One binding writes its exact marker and name class, preserving the head facts. -/

section

variable {w : SourceFile} {a : Point} {v : Reader}

variable {ps qs : List Pat} {x : Pat} {j : Nat}

variable {s : Source} {ns : List Word} {h h' : Head} {outer start direct nested : Bool}
  {b : raw.Binding}

structure Contribution (s : Source) (names : List Word) (start direct nested outer : Bool)
    (ps : List Pat) (h : Head) (j : Nat) (x : Pat) (h' : Head) : Prop where
  fact : Examined s start (direct || (outer && matchesCollect x))
    (nested || (!outer && metaBinder x)) (ps++[x]) h'
  root : h'.root = h.root
  excess : h'.excess = h.excess
  code : ∃ a b, Piece (marker s names j x) a b ∧
    Names.digits h'.shape.symbols.val = Names.digits h.shape.symbols.val ++ a ∧
    Names.digits h'.shape.coefficients.val = Names.digits h.shape.coefficients.val ++ b ∧
    a.length ≤ 2+stringWidth x ∧ b.length ≤ 2+stringWidth x

theorem pointer (b : raw.Binding) (n : Nat) :
    Piece (.binder n (matchesCollect (param b))) [(bindTag b).val,n] [] := by
  obtain ⟨loc,tag⟩ := b
  cases tag with
  | Collect mark => exact .collect n
  | _ => exact .plain n

theorem readBinding (a : Examined w.s start direct nested ps h)
    (valid : guardAt w 0 w.text.val.length (param b))
    (room : ps.length < Usize.max) (space : h.shape.symbols.val.length+2 ≤ Usize.max)
    (classEq : ns = classOf w.s (ps ++ (param b::qs))) (j : Nat) (outer : Bool) :
    ∃ h', Head.item h w.text w.initial.numbers.deref (.Bind b) outer = .ok h' ∧
      Contribution w.s ns start direct nested outer ps h j (param b) h' := by
  obtain ⟨k,id,fresh,c,prev,v,get,put,prior,index,record,unseen,again⟩ := enroll a.words valid room
  obtain ⟨u1,tag,first⟩ := RustM2.push h.shape.symbols (bindTag b) (by omega)
  obtain ⟨u2,write,second⟩ := RustM2.push u1 id (by simp [first];omega)
  have run := binderRun get put prior tag write outer
  refine ⟨storedType h b outer fresh prev c v {h.shape with symbols := u2},?_,basicFact a record unseen again,rfl,rfl,[(bindTag b).val,id.val],[],?_,?_,?_,?_,?_⟩
  · simp [Head.item,run]
  · have eq : id.val = ns.idxOf (w.s.spelling b.name) := by
      rw [classEq,registerIndex];exact index
    rw [eq]
    have piece := pointer b (ns.idxOf (w.s.spelling b.name))
    obtain ⟨loc,form⟩ := b
    cases form <;> exact piece
  · simp [storedType,Names.digits,second,first]
  · simp [storedType]
  · simp [param,stringWidth]
  · simp

end

/-! Every nonbinding item appends its own tag. Boolean patterns and recovered placeholders remain distinct. -/

section

variable {w : SourceFile} {u : raw.Tree} {a : Point} {v : Reader}

variable {ps : List Pat} {x : Pat} {i j : Nat}

variable {s : Source} {ns : List Word} {h h' : Head} {k : catalog.Key}
  {outer start direct nested : Bool} {a1 a2 : List Nat}

def simpleItem (h : Head) (x : Pat) (k : catalog.Key) :=
  {h with shape := k,facts := {h.facts with ordinary := h.facts.ordinary && general x,catch_all := false}}

theorem otherPiece (a : Examined s start direct nested ps h)
    (absent : patternName x = none) (plain : fixed x = false)
    (clean : metaBinder x = false) (nc : matchesCollect x = false)
    (code : Piece (marker s ns j x) a1 a2)
    (sy : Names.digits k.symbols.val = Names.digits h.shape.symbols.val ++ a1)
    (co : Names.digits k.coefficients.val = Names.digits h.shape.coefficients.val ++ a2)
    (short : a1.length ≤ 2+stringWidth x) (small : a2.length ≤ 2+stringWidth x) :
    Contribution s ns start direct nested outer ps h j x (simpleItem h x k) := by
  refine ⟨?_,rfl,rfl,_,_,code,sy,co,short,small⟩
  simp only [nc,clean,Bool.and_false,Bool.or_false]
  exact a.other absent plain clean k

theorem twoWords {k : catalog.Key} (tag arg : Usize)
    (space : k.symbols.val.length + 2 ≤ Usize.max) :
    ∃ a b, alloc.vec.Vec.push k.symbols tag = .ok a ∧
      alloc.vec.Vec.push a arg = .ok b ∧
      Names.digits b.val = Names.digits k.symbols.val ++ [tag.val,arg.val] := by
  obtain ⟨a,push,eq⟩ := RustM2.push k.symbols tag (by omega)
  obtain ⟨b,put,done⟩ := RustM2.push a arg (by simp [eq];omega)
  exact ⟨a,b,push,put,by simp [done,eq,Names.digits]⟩

def Saw (w : SourceFile) (names : List Word) (start direct nested outer : Bool)
    (ps : List Pat) (h : Head) (i : Nat) (x : raw.Pattern) (y : Pat) :=
  ∃ h', Head.item h w.text w.initial.numbers.deref x outer = .ok h' ∧
    Contribution w.s names start direct nested outer ps h (i-h.root.val) y h'

theorem observedHole (a : Examined w.s start direct nested ps h)
    (space : h.shape.symbols.val.length + 2 ≤ Usize.max) (k : Usize) :
    Saw w ns start direct nested outer ps h i (.Hole k) (.hole k.val) := by
  obtain ⟨u,v,push,put,eq⟩ := twoWords 2#usize k space
  refine ⟨_,?_,otherPiece a (k := {h.shape with symbols := v}) rfl rfl rfl rfl
    (.hole k.val) eq (by simp) (by simp [stringWidth]) (by simp [stringWidth])⟩
  simp [Head.item,push,put,simpleItem,general]

theorem observedBool (a : Examined w.s start direct nested ps h)
    (space : h.shape.symbols.val.length + 2 ≤ Usize.max) (e : Bool) (loc : source.Span) :
    Saw w ns start direct nested outer ps h i (.Boolean e loc) (.boolean e loc) := by
  cases e with
  | false =>
    obtain ⟨u,get,eq⟩ := RustM2.push h.shape.symbols 7#usize (by omega)
    refine ⟨_,?_,otherPiece a (k := {h.shape with symbols := u}) rfl rfl rfl rfl
      .no (by simp [eq,Names.digits]) (by simp) (by simp [stringWidth]) (by simp [stringWidth])⟩
    simp [Head.item,get,simpleItem,general]
  | true =>
    obtain ⟨u,get,eq⟩ := RustM2.push h.shape.symbols 6#usize (by omega)
    refine ⟨_,?_,otherPiece a (k := {h.shape with symbols := u}) rfl rfl rfl rfl
      .yes (by simp [eq,Names.digits]) (by simp) (by simp [stringWidth]) (by simp [stringWidth])⟩
    simp [Head.item,get,simpleItem,general]

end

/-! The text case retains every source unit. Group tags refer to the correct child level. -/

section

variable {w : SourceFile} {u : raw.Tree} {a : Point} {v : Reader}

variable {ps qs : List Pat} {i : Nat}

variable {ns : List Word} {h : Head} {outer start direct nested : Bool} {idx : raw.Patterns}
  {loc : source.Span} {span : Option source.Span}

theorem observedText (a : Examined w.s start direct nested ps h)
    (position : RangeAt 0 w.text.val.length loc)
    (room : h.shape.symbols.val.length+2+(loc.end.val-loc.start.val) ≤ Usize.max) (site : source.Span) :
    Saw w ns start direct nested outer ps h i (.Text loc site) (.string loc site) := by
  obtain ⟨v,push,eq⟩ := RustM2.push h.shape.symbols 5#usize (by omega)
  have size : (unitsAt w.text loc).length = loc.end.val-loc.start.val := by
    have := position.2.2
    simp [unitsAt];omega
  obtain ⟨k,get,more,written⟩ := Names.writeText (k := {h.shape with symbols := v}) position.2.1
    position.2.2 (by simp [size,eq];omega)
  have text : Names.digits k.symbols.val =
      Names.digits h.shape.symbols.val ++ (5::(w.s.spelling loc).length::Names.digits (w.s.spelling loc)) := by
    rw [spellingAt,written];simp [Names.digits,eq]
  refine ⟨_,?_,otherPiece a (k := k) rfl rfl rfl rfl (.text (w.s.spelling loc)) text
    (by simp [more]) (by simp [spellingAt,size,stringWidth,Names.digits];omega) (by simp)⟩
  simp [Head.item,push,get,simpleItem,general]

theorem observedSequence (a : Examined w.s start direct nested ps h)
    (space : h.shape.symbols.val.length + 2 ≤ Usize.max) (same : idx.val = i) :
    Saw w ns start direct nested outer ps h i (.Sequence idx span) (.seq qs span) := by
  obtain ⟨u,v,push,put,eq⟩ := twoWords 8#usize (core.num.Usize.saturating_sub idx h.root) space
  rw [sub_val,same] at eq
  refine ⟨_,?_,otherPiece a (k := {h.shape with symbols := v}) rfl rfl rfl rfl
    (.seq _) eq (by simp) (by simp [stringWidth]) (by simp)⟩
  simp [Head.item,push,lift,put,simpleItem,general]

theorem observedList (a : Examined w.s start direct nested ps h)
    (space : h.shape.symbols.val.length + 2 ≤ Usize.max) (same : idx.val = i) :
    Saw w ns start direct nested outer ps h i (.List idx span) (.list qs span) := by
  obtain ⟨u,v,push,put,eq⟩ := twoWords 9#usize (core.num.Usize.saturating_sub idx h.root) space
  rw [sub_val,same] at eq
  refine ⟨_,?_,otherPiece a (k := {h.shape with symbols := v}) rfl rfl rfl rfl
    (.list _) eq (by simp) (by simp [stringWidth]) (by simp)⟩
  simp [Head.item,push,lift,put,simpleItem,general]

end

end RustM3.Driver
