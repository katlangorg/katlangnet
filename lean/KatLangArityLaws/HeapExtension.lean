import KatLangArityLaws.HeapInsertionAllocation
import KatLangArityLaws.EvaluatorDiscipline

/-! Suspension preservation follows from the evaluator's stronger memo invariant.
The allocation laws below require only an exact append. -/
namespace KatLang.HeapExtension
open KatLang.CallPlan KatLang.HeapInsertionAllocation

/-- The cell relation of the heap order: the suspension is kept. -/
def SuspKept (c c' : NeedCell) : Prop := c'.suspension = c.suspension

/-- **THE HEAP ORDER.** `h'` extends `h`: every cell of `h` is still present at its address in `h'`
    with the same suspension (`CallPlan.HeapKeeps SuspKept`). Every production write keeps it: a push
    appends, and every cell write keeps the suspension of the cell it rewrites. -/
def HeapExt (h h' : Array NeedCell) : Prop := HeapKeeps SuspKept h h'

theorem HeapExt.refl (h : Array NeedCell) : HeapExt h h := HeapKeeps.refl (R := SuspKept) (fun _ => rfl) h

theorem HeapExt.trans {h1 h2 h3 : Array NeedCell} (k1 : HeapExt h1 h2) (k2 : HeapExt h2 h3) :
    HeapExt h1 h3 :=
  HeapKeeps.trans (R := SuspKept) (fun {_ _ _} e1 e2 => Eq.trans e2 e1) k1 k2

theorem HeapExt.push (h : Array NeedCell) (c : NeedCell) : HeapExt h (h.push c) :=
  HeapKeeps.push (R := SuspKept) (fun _ => rfl) h c

theorem HeapExt.append (h l : Array NeedCell) : HeapExt h (h ++ l) := HeapKeeps.append (R := SuspKept) (fun _ => rfl) h l

/-- A write at `a` that keeps the suspension of the cell it rewrites. -/
theorem HeapExt.modify (h : Array NeedCell) (a : Nat) (f : NeedCell → NeedCell)
    (hf : ∀ c, h[a]? = some c → (f c).suspension = c.suspension) : HeapExt h (h.modify a f) :=
  HeapKeeps.modify (R := SuspKept) (fun _ => rfl) h a f hf

theorem HeapExt.of_eq {h h' : Array NeedCell} (e : h' = h) : HeapExt h h' := e ▸ HeapExt.refl h

/-- The heap order does not shrink the heap. -/
theorem HeapExt.le {h h' : Array NeedCell} (k : HeapExt h h') : h.size ≤ h'.size := by
  rcases Nat.eq_zero_or_pos h.size with hz | hp
  · omega
  · have hl : h.size - 1 < h.size := by omega
    obtain ⟨c', hc', _⟩ := k (h.size - 1) h[h.size - 1] (Array.getElem?_eq_getElem hl)
    have := HeapKeeps.lt_of_get hc'
    omega

theorem appends_heapExt {α : Type} {k : Nat} {m : EvalM α} (hm : Appends k m) (s : EvalState) :
    ∃ v cells, cells.size = k ∧ m.runState s = (.ok v, { s with needs := s.needs ++ cells }) ∧
      HeapExt s.needs (s.needs ++ cells) := by
  obtain ⟨v, cells, hk, hrun⟩ := hm s
  exact ⟨v, cells, hk, hrun, HeapExt.append _ _⟩


theorem production (c : EvalCall) (s : EvalState) :
    HeapExt s.needs ((evalUnbounded c).runState s).2.needs := by
  intro i x hx
  obtain ⟨y, hy, kept⟩ := EvaluatorDiscipline.evalUnbounded_disciplined c s i x hx
  exact ⟨y, hy, kept.suspension⟩

end KatLang.HeapExtension
