import Proofs.M4.BooleanTour
import Proofs.M4.SubmittedVerdict

namespace RustM4.Host.BooleanPair

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys Structural ParentGraph

variable {s : host.Submission} {a : Slice host.Access} {d : Network}

def conflict : admission.Conflict := ⟨0#usize,1#usize,.Output⟩

private theorem labels (h : Holds s) {l} (law : Faithful s.arena a order l) :
    l 0#usize 0#usize ≠ l 0#usize 1#usize ∧ l 1#usize 1#usize ≠ l 1#usize 2#usize ∧
    l 3#usize 0#usize = l 3#usize 1#usize := by
  have diff : l 0#usize 0#usize ≠ l 0#usize 1#usize := by
    rw [Ne,law _ _ _ (.inl ⟨rfl,by simp [order]⟩) (.inl ⟨rfl,by simp [order]⟩)]
    simp [description,h.nodes,nodes,term]
  refine ⟨diff,?_,?_⟩
  · rw [Ne,law _ _ _ (.inr (.inl ⟨rfl,false,by simp [order]⟩))
      (.inr (.inl ⟨rfl,false,by simp [order]⟩))]
    simp [description,h.rows,bundles,unitRow,diff]
  rw [law _ _ _ (.inr (.inr (.inr (.inl ⟨rfl,by simp [order]⟩))))
    (.inr (.inr (.inr (.inl ⟨rfl,by simp [order]⟩))))]
  simp [description,h.bodies,body,Input.payload,procedure]

theorem answer (h : Holds s) (tab : Admit.Walk.Table s.arena d) (here : .Expr 4#usize ∈ d.nodes)
    {out} (chosen : FirstConflict s.arena a d (.Expr 4#usize) out) : out = some conflict := by
  obtain ⟨xs,os,tour,⟨l,faithful,items⟩,eq⟩ := chosen
  cases tour.unique ((h.branches true).tour tab here)
  obtain ⟨_,outputs,props⟩ := labels h faithful
  have list : order.filterMap (Admit.Walk.written s.arena) =
      [(0#usize,14#usize),(1#usize,14#usize)] := by
    simp [order,List.filterMap,Admit.Walk.written,h.bodies,body,Input.payload,procedure]
  rw [list] at items
  cases items with
  | cons first tail =>
    cases tail with
    | cons second tail =>
      cases tail
      obtain ⟨x,left,_,rfl⟩ := first
      obtain ⟨y,right,_,rfl⟩ := second
      simp [h.bodies] at left right
      subst x y
      rw [eq]
      have unequal : (l 1#usize 1#usize).val ≠ (l 1#usize 2#usize).val :=
        fun h => outputs (by scalar_tac)
      simp [differences,compareWith,reference,difference,bodyDifference,format,body,Input.payload,
        procedure,props,unequal]
      rfl

/-- Two distinct boolean requests with otherwise equal bodies and the
same identity must reach the output check, before evaluation. -/
theorem refused :
    ∃ ids s, Input.Calls requests ids s ∧ Input.Record requests ids s ∧ Holds s ∧
      host.submit s (.Expression 4#usize) =
        .ok ⟨s.arena,s.access,.Expression 4#usize,.Refused ⟨.Declaration conflict,none⟩⟩ := by
  obtain ⟨cap,keys⟩ := fits
  obtain ⟨ids,s,run,record,_,room,g,a,packedAt,start⟩ :=
    submission_verdict requests (.Expression 4#usize) cap
  have shape := preserves record
  refine ⟨ids,s,run,record,shape,?_⟩
  have width := room keys g a packedAt
  rw [shape.parents] at packedAt
  cases packedAt
  rcases start with ⟨bad,_⟩|⟨_,d,layout,here,next⟩
  · exact (bad shape.validated).elim
  rcases next with ⟨bad,_⟩|⟨_,answerAt⟩
  · exact (bad (shape.shallow layout here)).elim
  obtain ⟨b,_,table,root,_,c,chosen,decision⟩ := answerAt.written width
  rw [answer shape table root chosen] at decision
  obtain ⟨site,whereAt,stop⟩ := decision
  have loc : site = none := (Option.some.inj whereAt).symm
  rwa [loc] at stop

end RustM4.Host.BooleanPair
