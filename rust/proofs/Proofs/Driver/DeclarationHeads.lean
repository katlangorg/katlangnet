import Proofs.Driver.PatternValues
import Proofs.Driver.RowItems
import Proofs.Driver.Progress
import Proofs.Driver.Markers

/-! The first balanced prefix after an invalid brace, or the end of the source. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {t : raw.Tree} {p : Point} {v : Reader}

def remaining (s : Source) (p : Point) := s.page.words.drop p.index
def beyond (s : Source) (p : Point) (k : Nat) :=
  ((remaining s p).take k).foldl Point.advance p

theorem wordsRead (w : SourceFile) (p : Point) (k : Nat) :
    Read w (takeWords w.s k) p (beyond w.s p k) () := .view (.pass (.value _ _))

theorem remainingMore (h : Cursor w p v) (ne : (w.s.word p.index).kind ≠ .EndOfFile) :
    remaining w.s p = w.s.word p.index :: remaining w.s (advancePoint w p) := by
  have lt := h.more ne
  simp only [remaining,consumedIndex ne]
  rw [List.drop_eq_getElem_cons lt]
  simp [Source.word,Layout.Page.word,List.getElem?_eq_getElem lt]

theorem remainingEnd (end' : (w.s.word p.index).kind = .EndOfFile) :
    remaining w.s p = [] :=
  List.drop_eq_nil_of_le ((w.s.page.final _).mp end')

theorem beyondMore (h : Cursor w p v) (ne : (w.s.word p.index).kind ≠ .EndOfFile) (n : Nat) :
    beyond w.s p (n+1) = beyond w.s (advancePoint w p) n := by
  unfold beyond
  rw [remainingMore h ne,List.take_succ_cons,List.foldl_cons]
  rfl

theorem beyondMotion (w : SourceFile) (p : Point) (n : Nat) :
    Motion p (beyond w.s p n) 0 := by
  unfold beyond
  generalize (remaining w.s p).take n = xs
  induction xs generalizing p with
  | nil => exact .stay _
  | cons x xs ih =>
    have step : Motion p (p.advance x) 0 :=
      ⟨by simp [Point.advance];split <;> omega,le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩
    exact step.trans (ih _)

def untilBalanced (seen rest : List Token) : Nat :=
  (List.range' 0 (rest.length+1)).findIdx fun j => !unclosed (seen ++ rest.take j)

def discardCount (xs : List Token) : Nat :=
  ((List.range' 1 xs.length).findIdx fun j => !unclosed (xs.take j)) + 1

theorem discardHead (t : Token) (ts : List Token) :
    discardCount (t::ts) = untilBalanced [t] ts + 1 := by
  simp only [discardCount,List.length_cons,untilBalanced,List.range'_succ_left (s := 0),List.findIdx_map]
  simp [Function.comp_def]

theorem balancedStop {seen : List Token} (h : unclosed seen = false) (rest : List Token) :
    untilBalanced seen rest = 0 := by
  simp [untilBalanced,List.range'_succ,List.findIdx_cons,h]

theorem balancedMore {seen : List Token} (h : unclosed seen = true) (t : Token) (ts : List Token) :
    untilBalanced seen (t::ts) = untilBalanced (seen++[t]) ts + 1 := by
  unfold untilBalanced
  rw [List.length_cons,List.range'_succ,List.findIdx_cons]
  simp only [List.take_zero,List.append_nil,h,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [List.range'_succ_left,List.findIdx_map]
  simp [Function.comp_def]

end

/-! Synchronization stops exactly at the matching parenthesis when still ahead. -/

section

open diagnostics lexer reader Grammar parser signatures declarations.groups

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {i j : Nat}

variable {id : Usize}

def readerFields (v : Reader) :=
  (v.tape,v.at,v.notes,v.owed,v.fill,v.first_reserved,v.recovered_literals,
    v.stopped,v.owned,v.reported,v.reserved,v.nesting,v.maximum)

theorem skipTo {p : Point} {v : Reader} (h : At w r t p v) (id : Usize) (bound : id.val ≤ w.s.page.words.length) :
    let a := beyond w.s p (id.val-p.index)
    ∃ z, Parser.finish_head_loop v id = .ok (readerFields z) ∧ At w r t a z ∧
      a.index = max p.index id.val ∧ a.errors = p.errors := by
  rw [Parser.finish_head_loop]
  by_cases lt : v.at < id
  · have less : p.index < id.val := by rwa [←h.clock]
    have ne : (w.s.word p.index).kind ≠ .EndOfFile :=
      fun e => (not_lt_of_ge ((w.s.page.final _).mp e)) (less.trans_le bound)
    have idx := consumedIndex ne
    obtain ⟨z,run,ok,same,errors⟩ := skipTo (p := advancePoint w p) (h.advance ne) id bound
    rw [show id.val-p.index = id.val-(advancePoint w p).index+1 by omega,beyondMore h.toCursor ne]
    rw [ite_eq_left lt,h.toCursor.advance,bind_ok]
    exact ⟨z,run,ok,by rw [same];omega,errors⟩
  have enough : id.val ≤ p.index := by
    rw [←h.clock];exact Nat.le_of_not_gt lt
  rw [ite_eq_right lt,Nat.sub_eq_zero_of_le enough]
  exact ⟨v,rfl,h,(Nat.max_eq_left enough).symm,rfl⟩
termination_by id.val - p.index
decreasing_by rw [consumedIndex ne];omega

def upTo (s : Source) (base : Point) (j : Nat) : Judgement Unit := do
  let q ← see
  if q.index < j then
    if q.errors = base.errors then issue (.Expected .RParen (s.word q.index).kind) (s.word q.index).span
    takeWords s (j-q.index)

def untilClose (v : Reader) (errors end' : Usize) : Result Reader := do
  if v.at < end' then
    let i ← Reader.recovery_errors v
    let r ← if i = errors then do
      let t ← Reader.current v
      Reader.here v (.Expected .RParen t.kind)
    else Result.ok v
    let (t,k,n,o,f,a,b,c,d,e,g,h,j) ← Parser.finish_head_loop r end'
    Result.ok ⟨t,k,n,o,f,a,b,c,d,e,g,h,j⟩
  else Result.ok v

end

/-! Every reserved Boolean declaration spans a finite run strictly before EOF. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {idx : Usize} {word : Word}

open Machine (Steps dispatch)

variable {id : Usize}

theorem booleanRole {h : layout.Head}
    (role : Layout.Role w.s.page i h) (eq : h = .Reserved id) :
    i ≤ id.val ∧ id.val < w.s.page.words.length := by
  induction role with
  | identifier k named after suffix close _ =>
    unfold Layout.nameRole at eq
    split at eq
    · split at eq
      · cases eq; exact ⟨le_rfl,after.1.trans_le after.2.1⟩
      contradiction
    split at eq
    · contradiction
    unfold Layout.clauseLabel at eq
    split at eq
    · contradiction
    split at eq
    · cases eq
      have actual := close.1 _ rfl
      have order := actual.2.2.1.order
      obtain ⟨_,bound,_⟩ := actual.2.2.2.2
      exact ⟨by omega,bound.1.trans_le bound.2.1⟩
    contradiction
  | @exposed i suffix _ _ ih =>
    split at eq
    · cases suffix <;> simp [Layout.published] at eq
      split at eq <;> first | contradiction | cases eq
      have both := ih rfl
      exact ⟨Nat.le_of_succ_le both.1,both.2⟩
    contradiction
  | collector _ _ _ | grace _ _ _ => split at eq <;> contradiction
  | _ => contradiction

theorem skipBoolean {p : Point} {v : Reader} (h : At w r t p v)
    (id : Usize) (bound : id.val < w.s.page.words.length) :
    let a := beyond w.s p (id.val+1-p.index)
    ∃ z, Parser.reserved_literal_loop0 v id = .ok (readerFields z) ∧ At w r t a z ∧
      a.index = max p.index (id.val+1) := by
  rw [Parser.reserved_literal_loop0]
  by_cases lt : v.at ≤ id
  · have less : p.index ≤ id.val := by rwa [←h.clock]
    have ne : (w.s.word p.index).kind ≠ .EndOfFile :=
      fun e => (not_lt_of_ge ((w.s.page.final _).mp e)) (less.trans_lt bound)
    have idx := consumedIndex ne
    obtain ⟨z,run,ok,same⟩ := skipBoolean (p := advancePoint w p) (h.advance ne) id bound
    rw [show id.val+1-p.index = id.val+1-(advancePoint w p).index+1 by omega,beyondMore h.toCursor ne]
    rw [ite_eq_left lt,h.toCursor.advance,bind_ok]
    exact ⟨z,run,ok,by rw [same];omega⟩
  have enough : id.val+1 ≤ p.index := by
    rw [←h.clock];exact Nat.lt_of_not_ge lt
  rw [ite_eq_right lt,Nat.sub_eq_zero_of_le enough]
  exact ⟨v,rfl,h,(Nat.max_eq_left enough).symm⟩
termination_by id.val+1-p.index
decreasing_by rw [consumedIndex ne];omega

end

/-! Proof of each generated marker loop from the same maximal run rule. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

def Scans (w : SourceFile) (f : Reader → Result Reader) (test : Nat → Bool) :=
  ∀ ⦃p v⦄, Cursor w p v →
    f v = if test p.index then f (take w p v) else .ok v

theorem readScan (p : Point) (v : Reader) (h : At w r t p v)
    {f : Reader → Result Reader} {test : Nat → Bool} (run : Scans w f test)
    (legal : ∀ i, test i = true → (w.s.word i).kind ≠ .EndOfFile ∧ faultWeight (w.s.word i) = 0) :
    ∃ z, f v = .ok z ∧ At w r t (shifted p (runLength w.s p.index test)) z := by
  rw [run h.toCursor]
  cases can : test p.index with
  | false =>
    rw [runStop can,shiftStart]
    exact ⟨v,rfl,h⟩
  | true =>
    obtain ⟨ne,zero⟩ := legal _ can
    have range := h.more ne
    have child := h.advance ne
    rw [shiftOne ne zero] at child
    obtain ⟨z,step,ok⟩ := readScan _ _ child run legal
    rw [runMore range can,←shiftNext]
    exact ⟨z,step,ok⟩
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

def StarLoop (f : Reader → Result Reader) :=
  ∀ v, f v = (do
    let yes ← Reader.is v .Star
    if yes then
      let (_,z) ← Reader.advance v
      f z
    else Result.ok v)

theorem starRun (h : At w r t p v) {f : Reader → Result Reader} (loop : StarLoop f) :
    ∃ z, f v = .ok z ∧ At w r t (shifted p (starCount w.s p.index)) z := by
  apply readScan p v h
  · intro p v now
    rw [loop v]
    simp [now.check,now.advance,isStar,take]
  intro i yes
  simp [isStar] at yes
  simp [faultWeight,yes]

theorem graceRun (h : At w r t p v) :
    ∃ z, Parser.graced_pattern_loop v = .ok z ∧ At w r t (shifted p (tildeCount w.s p.index)) z := by
  apply readScan p v h
  · intro p v now
    rw [Parser.graced_pattern_loop]
    by_cases tilde : (w.s.word p.index).kind = .Tilde
    · simp [now.check,now.advance,now.line,isTilde,take,tilde]
    simp [now.check,isTilde,tilde]
  intro i yes
  simp [isTilde] at yes
  simp [faultWeight,yes.1]

end

/-! A pattern suffix consumes exactly the run permitted by the physical line rule. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

def suffixTest (s : Source) (k : Kind) (i : Nat) :=
  (s.word i).kind == k && s.canContinue i

def suffixCount (s : Source) (k : Kind) (i : Nat) :=
  runLength s i (suffixTest s k)

theorem shiftMotion (p : Point) (n : Nat) : Motion p (shifted p n) 0 :=
  ⟨Nat.le_add_right _ _,le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩

theorem suffixLoop (p : Point) (v : Reader) (k : Kind) (test : k = .Star ∨ k = .Tilde)
    (h : At w r t p v) :
    ∃ z, Parser.consume_postfix_loop v k = .ok z ∧ At w r t (shifted p (suffixCount w.s k p.index)) z := by
  cases can : suffixTest w.s k p.index with
  | false =>
    rw [suffixCount,runStop can,shiftStart]
    refine ⟨v,?_,h⟩
    rw [Parser.consume_postfix_loop]
    simp [suffixTest] at can
    by_cases same : (w.s.word p.index).kind = k
    · simp [h.check,h.follows,same,can same]
    simp [h.check,same]
  | true =>
    have on := can
    simp [suffixTest] at on
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by
      rcases test with k|k <;> simp [on.1,k]
    have range := h.more ne
    have child := h.advance ne
    rw [shiftOne ne (by rcases test with k|k <;> simp [faultWeight,on.1,k])] at child
    obtain ⟨z,step,ok⟩ := suffixLoop _ _ k test child
    unfold suffixCount at ok ⊢
    rw [runMore range can,←shiftNext]
    refine ⟨z,?_,ok⟩
    rw [Parser.consume_postfix_loop]
    simp [h.check,on,h.follows,h.toCursor.advance,step]
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

theorem suffixRun (h : At w r t p v) (k : Kind) (test : k = .Star ∨ k = .Tilde) :
    ∃ n z, Read w (postfixMarkers w.s k) p (shifted p n) n ∧ At w r t (shifted p n) z ∧
      ∀ m : Parser,
        Parser.consume_postfix {m with input := v} k = .ok (decide (n > 0),{m with input := z}) := by
  obtain ⟨z,step,valid⟩ := suffixLoop p v k test h
  refine ⟨_,z,readMarkers w p (suffixTest w.s k),valid,?_⟩
  intro m
  simp [Parser.consume_postfix,step,h.clock,valid.clock,shifted,UScalar.lt_equiv,suffixCount]

end

end RustM3.Driver
