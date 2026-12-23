import Proofs.Unicode

/-! Position reporting counts UTF-16 code units, with LF and CR treated separately. -/

namespace RustM2

open Aeneas.Std katlang_kernel

private theorem walk (xs : List U16) (it : Iter U16) (l c : Usize)
    (tail : Rest it xs) (hl : l.val + xs.length ≤ Usize.max)
    (hc : c.val + xs.length ≤ Usize.max) (small : xs.length ≤ 2097152) :
    ∃ p, source.position_loop it l c = .ok (.Ok p) ∧
      (p.line.val,p.column.val) = xs.foldl advance (l.val,c.val) := by
  induction xs generalizing it l c with
  | nil =>
    rw [source.position_loop,exhausted tail]
    exact ⟨⟨l,c⟩,by simp only [bind_ok]; rfl,rfl⟩
  | cons u xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at hl hc small
    rw [source.position_loop,get,List.foldl_cons]
    by_cases h : u = 10#u16
    · obtain ⟨k,add,hk⟩ := plusOne l (by omega)
      have val : u.val = 10 := by simp [h]
      have r := ih j k 1#usize rest (by omega)
        (by have := RustM3.spaceForSource; simp; omega) (by omega)
      simp only [bind_ok, h,lift,add,advance]
      simpa [hk] using r
    have ne : u.val ≠ 10 := by simpa [eqval] using h
    by_cases cr : u = 13#u16
    · simpa [cr,advance] using ih j l c rest (by omega) (by omega) (by omega)
    have ne' : u.val ≠ 13 := by simpa [eqval] using cr
    obtain ⟨k,add,hk⟩ := plusOne c (by omega)
    simpa [bind_ok, h,cr,lift,add,advance,ne,ne',hk,bne_iff_ne] using
      ih j l k rest (by omega) (by omega) (by omega)

theorem source_positions (text : Text) (i : Usize)
    (small : text.val.length ≤ 2097152) (bound : i.val ≤ text.val.length) :
    ∃ p, source.position text i = .ok (.Ok p) ∧
      (p.line.val,p.column.val) = (text.val.take i.val).foldl advance (1,1) := by
  obtain ⟨pre,get,eq⟩ := readRange text (lo := 0#usize) (by simp) bound
  have hp : pre.val = text.val.take i.val := by simpa using eq
  have sz : pre.val.length ≤ 2097152 := by simp [hp]; omega
  have max : (1#usize).val + pre.val.length ≤ Usize.max := by have := RustM3.spaceForSource; simp; omega
  have r := walk pre.val _ 1#usize 1#usize (rest_start pre) max max sz
  simpa only [source.position,get,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,hp,
    show (1#usize).val = 1 by simp] using r

theorem coordinates : Coordinates := by
  intro text i small bound
  exact source_positions text i (by omega) bound

end RustM2

namespace RustM3

open Aeneas.Std katlang_kernel

theorem adjacency (left right : lexer.Token) :
    lexer.attached left right = .ok (decide (left.span.end.val = right.span.start.val)) := by
  simp [lexer.attached,RustM2.eqval]

theorem half_open (text : RustM2.Text) (s : source.Span)
    (small : text.val.length ≤ 2097152) (ordered : s.start.val ≤ s.end.val)
    (bound : s.end.val ≤ text.val.length) :
    ∃ p q, source.position text s.start = .ok (.Ok p) ∧
      source.position text s.end = .ok (.Ok q) ∧
      (p.line.val,p.column.val) = (text.val.take s.start.val).foldl RustM2.advance (1,1) ∧
      (q.line.val,q.column.val) = (text.val.take s.end.val).foldl RustM2.advance (1,1) := by
  obtain ⟨p,hp,sp⟩ := RustM2.source_positions text s.start small (ordered.trans bound)
  obtain ⟨q,hq,sq⟩ := RustM2.source_positions text s.end small bound
  exact ⟨p,q,hp,hq,sp,sq⟩

end RustM3
