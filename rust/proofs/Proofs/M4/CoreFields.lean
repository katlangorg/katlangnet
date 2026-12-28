import Relations.M4.CoreFields
import Proofs.M4.Differences

namespace RustM4.Written

open Aeneas.Std katlang_kernel

/-- Field priority inside each of the nine pairs of algorithm variants.
Alias target names are retained on the conflict by keeping both original
handles. Only the kind of field participates in ranking. -/
theorem law {a b x y} (h : Shared x y a b) :
    difference x y = (KatLang.declarationDifference? a b).map Admit.key := by
  obtain ⟨first,second,properties,opens,written⟩ := h
  unfold difference KatLang.declarationDifference?
  generalize x.form = f at first written ⊢
  generalize y.form = k at second written ⊢
  generalize a.algorithm = left at first written ⊢
  generalize b.algorithm = right at second written ⊢
  cases first <;> cases second <;> simp only [commonParts] at written
  all_goals try obtain ⟨params,rows⟩ := written
  all_goals unfold bodyDifference
  all_goals unfold KatLang.declarationBodyDifference?
  all_goals
    have mapped (c : Prop) [Decidable c] (v w : Option KatLang.DeclarationField) :
        (if c then v else w).map Admit.key =
          if c then v.map Admit.key else w.map Admit.key := by split <;> rfl
    simp [Admit.key, *]

theorem agrees {g i j x y a b} {s : admission.written.Shapes}
    (index : Ownership.Aligned s.table)
    (first : Stored g s i x) (second : Stored g s j y) (parts : Shared x y a b) :
    admission.declarations.difference g s i j =
      .ok ((KatLang.declarationDifference? a b).map Admit.key) := by
  rw [compare index first second,law parts]

end RustM4.Written
