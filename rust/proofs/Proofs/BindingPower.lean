import Proofs.Steps

/-! Binding-power frames. A leading "not" recurs at level four so
comparison (five) binds inside it and "and" (three) stays outside.
A non-minus primary visits postfix before power. The right operand
of power starts at unary, which admits a minus and another power. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader expression Layout Recovery RustM2

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

def enterOne (m : Parser) := {m with input := under m.input 1#usize}

def operators (min : Usize) (xs : List Action) : List Action :=
  .Expr (.Operators min) :: .Exit :: xs

theorem plainStart (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (min : Usize) (plain : (p.word m.input.at.val).kind ≠ .KeywordNot ∨ 4 < min.val)
    (fits : m.input.nesting.val+1 ≤ m.input.maximum.val) (space : xs.length+3 ≤ Usize.max) :
    Steps text m (.Expr (.Expression min)::xs) (enterOne m) (.Expr .Unary::operators min xs) := by
  apply Steps.single live
  intro s tail
  obtain ⟨s₁,a,one⟩ := push tail .Exit (by omega)
  obtain ⟨s₂,b,two⟩ := push one (.Expr (.Operators min)) (by simp;omega)
  obtain ⟨s₃,c,three⟩ := push two (.Expr .Unary) (by simp;omega)
  have ok := (entered m.input 1#usize (by simpa using fits)).1
  refine ⟨s₃,three,?_⟩
  have check₁ : Reader.is (under m.input 1#usize) .KeywordNot = _ := check
    (r := under m.input 1#usize) h .KeywordNot
  simp [dispatch,Parser.parse_expression,Parser.begin_expression,Parser.level,ok,a,
    Parser.expression,b,c,enterOne,check₁,UScalar.le_equiv]
  rcases plain with neg|gt
  · simp [under,neg]
  simp [not_le.mpr gt]

theorem prefixNot (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (min : Usize) (small : min.val ≤ 4) (neg : (p.word m.input.at.val).kind = .KeywordNot)
    (fits : m.input.nesting.val+1 ≤ m.input.maximum.val) (space : xs.length+4 ≤ Usize.max) :
    Steps text m (.Expr (.Expression min)::xs)
      {m with input := consumed (under m.input 1#usize) (p.word m.input.at.val)}
      (.Expr (.Expression 4#usize) :: .Expr (.Negate m.input.at) :: operators min xs) := by
  apply Steps.single live
  intro s tail
  obtain ⟨s₁,a,one⟩ := push tail .Exit (by omega)
  obtain ⟨s₂,b,two⟩ := push one (.Expr (.Operators min)) (by simp;omega)
  obtain ⟨s₃,c,three⟩ := push two (.Expr (.Negate m.input.at)) (by simp;omega)
  obtain ⟨s₄,d,four⟩ := push three (.Expr (.Expression 4#usize)) (by simp;omega)
  have ok := (entered m.input 1#usize (by simpa using fits)).1
  let r := under m.input 1#usize
  have test : Reader.is r .KeywordNot = .ok true := by rw [check (r := r) h];simp [r,under,neg]
  have next : Reader.advance r = .ok (p.word m.input.at.val,consumed r (p.word m.input.at.val)) :=
    move r _ (current (r := r) h)
  dsimp only [r] at test next
  refine ⟨s₄,four,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.begin_expression,Parser.level,ok,a,
    Parser.expression,b,Parser.prefix_not,UScalar.le_equiv,small,test,next]
  simp [under,c,d]

def tails (min : Usize) (xs : List Action) :=
  Action.Expr .Postfix :: .Expr .Power :: .Exit :: operators min xs

theorem primaryStart (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (plain : (p.word m.input.at.val).kind ≠ .Minus)
    (fits : m.input.nesting.val+1 ≤ m.input.maximum.val) (space : xs.length+4 ≤ Usize.max) :
    Steps text m (.Expr .Unary::xs) (enterOne m)
      (.Expr .Primary :: .Expr .Postfix :: .Expr .Power :: .Exit :: xs) := by
  apply Steps.single live
  intro s tail
  obtain ⟨s₁,a,one⟩ := push tail .Exit (by omega)
  obtain ⟨s₂,b,two⟩ := push one (.Expr .Power) (by simp;omega)
  obtain ⟨s₃,c,three⟩ := push two (.Expr .Postfix) (by simp;omega)
  obtain ⟨s₄,d,four⟩ := push three (.Expr .Primary) (by simp;omega)
  have ok := (entered m.input 1#usize (by simpa using fits)).1
  have test : Reader.is (under m.input 1#usize) .Minus = .ok false := by
    rw [check (r := under m.input 1#usize) h];simp [under,plain]
  refine ⟨s₄,four,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.unary,Parser.level,ok,a,
    Parser.expression,b,c,d,enterOne,test]

theorem primary (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (min : Usize) (plain : (p.word m.input.at.val).kind ≠ .KeywordNot)
    (atom : (p.word m.input.at.val).kind ≠ .Minus)
    (fits : m.input.nesting.val+2 ≤ m.input.maximum.val) (space : xs.length+6 ≤ Usize.max) :
    Steps text m (.Expr (.Expression min)::xs) (enterOne (enterOne m))
      (.Expr .Primary :: tails min xs) := by
  apply (plainStart h live min (.inl plain) (by omega) (by omega)).trans
  apply primaryStart (m := enterOne m) (xs := operators min xs) h live atom
  · have one := (entered m.input 1#usize (by simp;omega)).2
    change (under m.input 1#usize).nesting.val + 1 ≤ m.input.maximum.val
    rw [one];simp;omega
  simp [operators];omega

end RustM3.Machine
