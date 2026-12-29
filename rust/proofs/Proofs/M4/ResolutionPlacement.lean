import Proofs.M4.SignaturePlacement
import Proofs.M4.RewritePlacement
import Proofs.M4.IdentityPlacement
import Proofs.M4.HolderPublication

/-! No post-resolution shape hypothesis. The actual solver can append
new patterns and rewrite expressions before identification and admission.
None of those calls moves a holder, even on a later refusal. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Ownership RustM3.Projection

private theorem applied {s f sel u ids v} (h : Applied.Process s f sel u ids v) :
    Stable u.program v.program := by
  induction h with
  | nil => exact .refl _
  | skipped _ _ _ ih => exact ih
  | @cons a i rest z spent r g m b next level _ _ _ write convert _ ih =>
    have first : Stable a.program g := Pass.rewritten _ _ _ _ _ _ _ _ write
    have second : Stable g next := Pass.aliasBody _ _ _ _ _ _ convert
    exact (first.trans second).trans ih

theorem resolved {a b} (trace : Applied.Resolution a b) : Stable a.program b.program := by
  obtain ⟨_,_,_,d,g,_,_,_,_,_,_,_,detect,selectAt,_,steps,_⟩ := trace.stages
  have one : Stable a.program d := Pass.detected _ _ _ _ _ detect
  have two : Stable d g := Pass.completed _ _ _ _ _ _ _ selectAt
  exact (one.trans two).trans (applied steps)

theorem checked {l b} (pass : passes l = .ok b) (ok : Eligible b) :
    Stable l.program b.program := by
  obtain ⟨_,_,_,_,_,before,result,_,_,_,_,_,_,_,_,_,eq,_,_,_,_,_,_,_,_,_,res,
    _,_,_,_,_,check,_⟩ := (Applied.join pass ok).route
  rw [←eq]
  exact (resolved res).trans (identity_frame check)

theorem admitted {text cap profile ops policy inputs a v l}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v)
    (load : acquire text a.document profile ops policy inputs = .ok l) :
    Fixed l.program a.program := by
  obtain ⟨_,_,_,_,_,_,_,read,pass,ok,_,_,_,_,_,check⟩ := source_entry call verdict
  cases Result.ok_injective (read.symm.trans load)
  have prior := checked pass ok
  obtain ⟨_,shape,_⟩ := admission_gate check
  rw [shape]
  exact ⟨prior.members,prior.fixed.bodies⟩

/-- Only facts on the acquired graph remain. No graph field, exposure
table, rank or occurrence site after resolution is a premise. -/
theorem source {text cap profile ops policy inputs a id}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a) {l}
    (load : acquire text a.document profile ops policy inputs = .ok l)
    (bounds : Traversable l.program l.prelude l.root) (data : Addresses l.program)
    (roots : Roots l.program l.prelude l.root) (writers : Authors l.program) :
    Forest (physical a.program a.scopes) := by
  have room : ¬Loading.Over text inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  have present := (Route.entry call room).2.2.2.mpr ⟨ok,by rw [root]; rfl⟩
  obtain ⟨v,verdict⟩ := Option.isSome_iff_exists.mp present
  exact published call root ok load bounds data roots writers (admitted call verdict load)

end RustM4.Access.Placement
