import Proofs.M4.SourceSealingSearches

/-! The choice of one unit only adds parameter lists. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root

private theorem local_grows (c g s x ks m) : Enlarges g (signature.select.Selection.local c g s x ks m) := by
  unfold signature.select.Selection.local
  repeat' first | apply component_grows | apply classify_grows | apply search_grows | growth_step

private theorem local_units_grow (s gs) : ∀ c g x m rs i,
    Enlarges g (signature.select.Selection.unit_loop0 c g s x m gs rs i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct s gs
    (motive := fun loop => ∀ c g x m rs i, Enlarges g (loop c g x m rs i))
  · frame_admissible
  · intro loop ih c g x m rs i
    dsimp only
    repeat' first | apply ih | apply local_grows | growth_step

private theorem region_grows (c g s x gs ps m) : Enlarges g (signature.select.Selection.region c g s x gs ps m) := by
  unfold signature.select.Selection.region
  repeat' first | apply search_grows | growth_step

private theorem joint_grows (c g s x gs r m) : Enlarges g (signature.select.Selection.joint c g s x gs r m) := by
  unfold signature.select.Selection.joint
  repeat' first | apply region_grows | growth_step

private theorem joint_units_grow (s gs) : ∀ it c g x m,
    Enlarges g (signature.select.Selection.unit_loop1 it c g s x m gs) := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct s gs
    (motive := fun loop => ∀ it c g x m, Enlarges g (loop it c g x m))
  · frame_admissible
  · intro loop ih it c g x m
    dsimp only
    repeat' first | apply ih | apply joint_grows | growth_step

theorem unit_grows (c g s x ks m) : Enlarges g (signature.select.Selection.unit c g s x ks m) := by
  unfold signature.select.Selection.unit
  repeat' first | apply local_units_grow | apply joint_units_grow | growth_step

end RustM4.Configured.SourceSealing
