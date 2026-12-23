import Proofs.Lookup

/-! Name resolution, shape validation and refusal before evaluation. -/

namespace RustM2

open Aeneas.Std katlang_kernel

namespace Elab

theorem collect_count (t : Text) (ps : Params) :
    ((patterns t ps).filter KatLang.NeedPattern.isCollecting).length = collectors ps := by
  rw [patterns,List.filter_map,List.length_map]
  rfl

theorem valid (t : Text) (ps : Params) :
    RustBinder.Valid (patterns t ps) ↔ collectors ps ≤ 1 := by rw [RustBinder.Valid,collect_count]

@[simp] theorem pattern_count (t : Text) (ps : Params) :
    (patterns t ps).length = ps.length := List.length_map _

theorem collecting {t : Text} {ps : Vec syntax.Parameter} {l}
    (d : RustBinder.Describes l (patterns t ps.val)) :
    (l.fixed != alloc.vec.Vec.len ps) = decide (0 < collectors ps.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,ne_eq,eqval,d.minimum,KatLang.needMinimumSuppliedSlots,collect_count,pattern_count,
    decide_eq_true_iff]
  have len : (alloc.vec.Vec.len ps).val = ps.val.length := by simp
  rw [len]
  have le : collectors ps.val ≤ ps.val.length := List.length_filter_le _ _
  omega

structure Ready (t : Text) (a : syntax.Application) (p : elaboration.Procedure) : Prop where
  source : SourceFacts t a
  closed : Closed t a none
  proc : p.name = a.name
  params : p.parameters = a.parameters
  collecting : p.collecting = decide (0 < collectors a.parameters.val)
  kinds : p.tags.val = typed t a.parameters.val
  valid : RustBinder.Valid (patterns t a.parameters.val)
  body : Body t a.parameters.val a.body.term p.body

def Prepared (t : Text) (w : syntax.Worksheet) (program : elaboration.Program) : Prop :=
  match w, program with
  | .Literal v, .Literal l => v = l
  | .Application a, .Call p s args => Ready t a p ∧ s = a.site ∧ args = a.arguments
  | _,_ => False

/-- Validation of the same application the projection produces. Front-end
rejections are accounted for before this stage. -/
theorem checked_call (t : Text) (a : syntax.Application)
    (h : SourceFacts t a) (hc : Closed t a none) (few : collectors a.parameters.val ≤ 1) :
    ∃ program, elaboration.application t a = .ok (.Ok (.Accepted program)) ∧
      Prepared t (.Application a) program := by
  have display := setting t h.decl
  rw [decide_eq_false hc.ordinary] at display
  have cmp := same t h.decl h.useSite
  rw [decide_eq_true hc.callee.symm] at cmp
  obtain ⟨b,ck,iff⟩ := calls _ (deref_val a.arguments) h.decl h.args
  rw [iff.mpr hc.nested] at ck
  rcases signature _ (deref_val a.parameters) h.parameters with ⟨_,rep⟩|⟨w,sig,kinds,_⟩
  · exact (rep hc.unique).elim
  rcases resolve _ (deref_val a.parameters) h.parameters h.body with
    ⟨_,sp,eq,no⟩|⟨body,res,bind⟩
  · exact (no (hc.bound sp eq)).elim
  have layout := RustBinder.validate _ (patterns t a.parameters.val)
    ((deref_val w).trans kinds)
  have good := (valid t _).mpr few
  unfold RustBinder.Validation at layout
  rw [ite_eq_left good] at layout
  obtain ⟨l,ok,desc⟩ := layout
  let p := elaboration.Procedure.mk a.name a.parameters
    (l.fixed != alloc.vec.Vec.len a.parameters) w body
  have ready : Ready t a p := ⟨h,hc,rfl,rfl,collecting desc,kinds,good,bind⟩
  exact ⟨.Call p a.site a.arguments,by
    simp [elaboration.application,display,cmp,ck,sig,res,ok,
      binder.Layout.minimum,p],ready,rfl,rfl⟩

end Elab
end RustM2
