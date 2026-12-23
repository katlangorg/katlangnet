import Proofs.VisitBody

/-! A flat M2 signature is traversed without scheduling any nested pattern. Only nonempty pattern lists add a level. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

open parser.declarations.groups

variable {id : raw.Patterns} {ps : List syntax.Parameter}

theorem binders {rs : List raw.Pattern} (rel : List.Forall₂ Fragment.Parameter rs ps) :
    ∀ x ∈ rs, ∃ v, x = .Bind v := by
  induction rel with
  | nil => simp
  | cons h _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl|e
    · cases h <;> exact ⟨_,rfl⟩
    exact ih x e

theorem formals (h : Formals t id ps) :
    ∃ i, raw.Tree.arity t id = .ok i ∧ i.val = ps.length ∧
      ∀ w p, Work.parameters w t p id = .ok w := by
  obtain ⟨v,get,all⟩ := h
  have list : raw.Tree.pattern_list t id = .ok (alloc.vec.Vec.deref v) := by
    simp [raw.Tree.pattern_list,readAt,get]
  let length := alloc.vec.Vec.len v
  have count : raw.Tree.arity t id = .ok length := by
    simp [raw.Tree.arity,list,eqval,length]
  refine ⟨length,count,by simpa [length] using all.length_eq,?_⟩
  intro w p
  have run (k : Nat) (i : Usize) (eq : i.val = k) (le : k ≤ v.val.length) :
      Work.parameters_loop w t p id i = .ok w := by
    induction k generalizing i with
    | zero => rw [Work.parameters_loop];simp [UScalar.lt_equiv,eq]
    | succ k ih =>
      have lt : 0#usize < i := by simp [UScalar.lt_equiv,eq]
      have prev : (Slots.dec i).val = k := by simp [Slots.dec,sub_val,eq]
      have atK := List.getElem?_eq_getElem (show k < v.val.length by omega)
      obtain ⟨x,yes⟩ := binders all _ (List.mem_of_getElem? atK)
      rw [yes] at atK
      have read : raw.Tree.pattern t id (Slots.dec i) = .ok (.Bind x) := by
        simp [raw.Tree.pattern,list,readAt,prev,atK]
      rw [Work.parameters_loop]
      simp [lt,lift,←Slots.dec.eq_def,read,ih _ prev (by omega)]
  simp [Work.parameters,count,run _ length rfl (by simp [length])]

theorem parameters (h : Formals m.tree id ps) (d : r.depth.val+1 ≤ 640)
    (rest : Visits m xs) : Visits m ((r,.Parameters id)::xs) := by
  obtain ⟨k,get,_,scan⟩ := formals h
  have step : ∃ p, measure.descend m.tree r (.Parameters id) = .ok p ∧ p.depth.val ≤ 640 := by
    by_cases empty : k = 0#usize
    · exact ⟨r,by simp [measure.descend,get,empty],by omega⟩
    have := RustM2.room
    refine ⟨{r with depth := Layout.inc r.depth},?_,?_⟩
    · simp [measure.descend,get,empty,Path.plus,lift,Layout.inc]
    change (Layout.inc r.depth).val ≤ 640
    rwa [Layout.inc_val _ (by omega)]
  obtain ⟨p,edge,low⟩ := step
  apply visit edge low _ rest
  intro w pending
  exact ⟨w,by simp [Work.children,scan],pending⟩

end RustM3.Survey
