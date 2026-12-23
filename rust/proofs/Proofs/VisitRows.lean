import Proofs.Survey
import Proofs.Projection

/-! Rows push children in reverse to preserve the traversal order. The empty bundle schedules no child. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

def jobs (p : Path) (ns : List raw.Node) := ns.map fun n => (p,Part.Expression n)

theorem loadRows {ns : List raw.Node} (items : Fields t b ns)
    (h : Waiting w xs) (space : xs.length+ns.length ≤ Usize.max) (path : Path) :
    ∃ q, Work.rows w t path b = .ok q ∧ Waiting q (jobs path ns ++ xs) := by
  have loop (pre : List raw.Node) (post : List raw.Node) (eq : ns = pre ++ post)
      (w : Work) (xs : List (Path × Part)) (h : Waiting w xs)
      (space : xs.length+pre.length ≤ Usize.max) (i : Usize) (len : i.val = pre.length) :
      ∃ q, Work.rows_loop w t path b i = .ok q ∧ Waiting q (jobs path pre ++ xs) := by
    induction pre using List.reverseRecOn generalizing post w xs i with
    | nil =>
      exact ⟨w,by rw [Work.rows_loop];simp [UScalar.lt_equiv,len],h⟩
    | append_singleton pre n ih =>
      have lt : 0#usize < i := by simp [UScalar.lt_equiv,len]
      simp only [List.length_append,List.length_cons,List.length_nil] at len space
      have index : (Slots.dec i).val = pre.length := by simp [Slots.dec,sub_val,len]
      have item : raw.Tree.item t b (Slots.dec i) = .ok (some n) := by
        rw [items.item,index,eq,List.append_assoc];simp
      obtain ⟨v,pushOne,wait⟩ := push h path (.Expression n) (by omega)
      obtain ⟨q,run,ok⟩ := ih (n::post) (by simpa using eq) _ _ wait
        (by simp;omega) _ index
      refine ⟨q,?_,by simpa [jobs] using ok⟩
      rw [Work.rows_loop]
      simp [lt,lift,←Slots.dec.eq_def,item,pushOne,run]
  obtain ⟨i,get,len⟩ := items.size
  obtain ⟨q,run,ok⟩ := loop ns [] (by simp) _ _ h space i len
  exact ⟨q,by simp [Work.rows,get,run],ok⟩

end RustM3.Survey
