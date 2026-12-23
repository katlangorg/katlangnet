import Proofs.Fragment.Call

/-! The structural pass uses the same slot invariant as the grammar stack. Every step consumes a task at a checked weighted depth. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

def Waiting (w : Work) (xs : List (Path × Part)) : Prop :=
  Slots w.tasks w.pending xs ∧ w.missing.val = []

theorem push (h : Waiting w xs) (p : Path) (a : Part) (space : xs.length < Usize.max) :
    ∃ q, Work.push w p a = .ok q ∧ Waiting q ((p,a)::xs) := by
  obtain ⟨v,store,kept⟩ := Slots.more h.1 (p,a) space
  refine ⟨{w with tasks := v, pending := Layout.inc w.pending},?_,kept,h.2⟩
  simp only [Work.push,lift,bind_ok]
  simp [alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,core.slice.index.Usize.get_mut]
  simp only [Slots.store,write,alloc.vec.Vec.val] at store
  cases eq : w.tasks.slice.val[w.pending.val]? <;> simp only [eq] at store
  · simp [store,Layout.inc]
  · simp at store
    simp [Layout.inc,store]

theorem pop (h : Waiting w ((p,a)::xs)) :
    ∃ q, Work.pop w = .ok (some (p,a),q) ∧ Waiting q xs := by
  obtain ⟨nz,get,kept⟩ := Slots.less h.1
  refine ⟨{w with pending := Slots.dec w.pending},?_,kept,h.2⟩
  simp [Work.pop,nz,lift,readAt,←Slots.dec.eq_def,get]

def Visits (m : parser.Parser) (xs : List (Path × Part)) : Prop :=
  ∀ w, Waiting w xs → ∃ height, measure.Parser.preflight_loop0 w m = .ok (some height,m)

theorem finished (m : parser.Parser) : Visits m [] := by
  intro w h
  have zero : w.pending = 0#usize := by simp [eqval,Slots.size h.1]
  refine ⟨w.height,?_⟩
  rw [measure.Parser.preflight_loop0]
  simp [Work.pop,zero,core.slice.Slice.iter]
  rw [measure.Parser.preflight_loop0_loop0]
  simp [core.slice.iter.IteratorSliceIter.next,h.2]

def Children (m : parser.Parser) (p : Path) (a : Part) (xs ys : List (Path × Part)) : Prop :=
  ∀ w, Waiting w xs → ∃ q, Work.children w m p a = .ok q ∧ Waiting q ys

theorem visit (step : measure.descend m.tree r a = .ok p) (ok : p.depth.val ≤ 640)
    (children : Children m p a xs ys) (rest : Visits m ys) : Visits m ((r,a)::xs) := by
  intro w h
  obtain ⟨v,get,tail⟩ := pop h
  rw [measure.Parser.preflight_loop0,get]
  simp [step,UScalar.lt_equiv,Nat.not_lt.mpr ok]
  split
  · obtain ⟨q,build,next⟩ := children {v with height := p.depth} tail
    simp [build];exact rest q next
  obtain ⟨q,build,next⟩ := children v tail
  simp [build];exact rest q next

end RustM3.Survey
