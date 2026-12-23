import Proofs.VisitM2

/-! The structural pass schedules declarations before the output and starts with the root at depth one. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

/-- The order on the work list is the order of the preflight visits. -/
inductive Local (p : Path) : List raw.Declaration → List (Path × Part) → Prop where
  | none : Local p [] []
  | one {id} : Local p [.Clauses id] [(p,.Group id)]

variable {ds : List raw.Declaration} {root : raw.Body}

theorem locals (c : Local p ds ys) (v : Vec raw.Declaration) (decls : v.val = ds)
    (h : Waiting w xs) (cap : xs.length+ys.length ≤ Usize.max) :
    ∃ q, Work.body_loop w p v (alloc.vec.Vec.len v) = .ok q ∧ Waiting q (ys++xs) := by
  cases c with
  | none =>
    have zero : alloc.vec.Vec.len v = 0#usize := by simp [eqval,decls]
    exact ⟨w,by rw [zero,Work.body_loop];simp,h⟩
  | @one id =>
    have one : alloc.vec.Vec.len v = 1#usize := by simp [eqval,decls]
    have low : Slots.dec 1#usize = 0#usize := by simp [eqval,Slots.dec,sub_val]
    obtain ⟨q,run,k⟩ := push h p (.Group id) (by simp at cap;omega)
    refine ⟨q,?_,k⟩
    rw [one,Work.body_loop]
    simp [lift,←Slots.dec.eq_def,low,readAt,decls,run]
    rw [Work.body_loop];simp

theorem body (scope : Scope t root ds n) (c : Local p ds ys)
    (h : Waiting w xs) (cap : xs.length+ys.length+1 ≤ Usize.max) :
    ∃ q, Work.body w t p root = .ok q ∧ Waiting q (ys++(p,.Expression n)::xs) := by
  obtain ⟨s,get,_,opens,decls,out⟩ := scope
  obtain ⟨v,rows,ready⟩ := loadRows out h (by simp;omega) p
  obtain ⟨q,load,ok⟩ := locals c s.declarations decls ready (by simp [jobs];omega)
  have last : Work.rows q t p s.opens = .ok q := by
    rw [Work.rows,opens.empty]
    simp only [bind_ok]
    rw [Work.rows_loop]
    simp
  exact ⟨q,by simp [Work.body,Arena.scope get,rows,load,last],ok⟩

def top : Path := ⟨0#usize,none⟩
def first : Path := ⟨1#usize,none⟩

theorem traverse (s : Scope m.tree root ds n) (c : Local first ds ys)
    (children : Visits m (ys++[(first,.Expression n)])) :
    ∃ height, measure.Parser.preflight m root = .ok (some height,m) := by
  have huge := RustM2.room
  have path : measure.descend m.tree top (.Body root) = .ok first := by
    have inc : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize := by
      rw [eqval,add_val _ _ (by simp;omega)];simp
    simp [measure.descend,Path.plus,top,first,lift,inc]
  have check : Visits m [(top,.Body root)] := by
    apply visit path (by simp [first]) _ children
    intro w h
    have low : ys.length ≤ 1 := by cases c <;> simp
    simpa [Work.children] using body s c h (by simp;omega)
  let w : Work := ⟨alloc.vec.Vec.new _,0#usize,0#usize,alloc.vec.Vec.new _⟩
  have empty : Waiting w [] := ⟨Slots.empty,rfl⟩
  obtain ⟨v,pushOne,ready⟩ := push empty top (.Body root) (by simp;omega)
  unfold measure.Parser.preflight
  obtain ⟨height,answer⟩ := check v ready
  refine ⟨height,?_⟩
  simp [w,top] at pushOne
  simp [pushOne,answer]

end RustM3.Survey
