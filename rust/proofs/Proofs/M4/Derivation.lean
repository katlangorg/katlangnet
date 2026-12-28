import Proofs.M4.Measure

namespace RustM4.Access.Judgment

open Aeneas.Std katlang_kernel KatLang KatLang.NavigationSourceDomain

variable {m : Model} {ctx : NSD.Reader} {shape : Expr → Prop} {e : Expr}

theorem completes (law : Local m ctx shape)
    (seed : ∀ i n, Holds m.network.ports i n → n ∈ m.binders)
    (tree : shape e) (h : Increasing m e) (fuel step : Nat)
    (enough : cost (reported m e) (positions m) < fuel) :
    ∃ c r, deriveExposureRounds ctx fuel step e = .complete c r ∧
      Faithful m c ∧ shape c ∧ chkExpr (.exposure ruleMode) ctx c = true := by
  induction fuel generalizing e step with
  | zero => omega
  | succ fuel ih =>
    rw [deriveExposureRounds]
    have checked := law.complete e tree
    change (mapExpr deriveRule ctx e).2 = true at checked
    simp only [checked,Bool.not_true, Bool.false_eq_true,ite_false]
    by_cases same : (memberExposures (installed ctx e).1 == memberExposures e) = true
    · have closure := law.closure e tree same
      exact ⟨e,step,by simp [←show installed ctx e = mapExpr deriveRule ctx e from rfl,same,closure],
        h.finished law tree same,tree,closure⟩
    have progress := decreases law seed tree h same
    have smaller := ih (law.preserve e tree) (h.step law tree) (step+1) (by omega)
    unfold installed at same
    rw [ite_eq_right same]
    exact smaller

theorem derive {program : Expr} {prelude : List PropDef}
    (law : Basis m (exposurePrelude prelude) shape (eraseExposure program)) :
    ∃ c r, deriveExposure program prelude = .complete c r ∧ Faithful m c ∧ shape c ∧
      exposureRuleClosed c prelude = true ∧
      neverPassingReads program prelude = some (neverPassingReadsIn (exposurePrelude prelude) c) := by
  let init := eraseExposure program
  have increasing : Increasing m init :=
    ⟨fun i n read => False.elim (law.empty i n read),fun i n read => False.elim (law.empty i n read)⟩
  let levels := (exposurePrelude prelude).map fun level => level.params.length
  have bound := Nat.mul_le_mul law.members law.names
  have fit := upper (reported m init) (positions m)
  rw [card] at fit
  obtain ⟨c,r,run,good,valid,closed⟩ := completes law.toLocal law.seeds law.start increasing
    ((sizeExpr init).1 * ((sizeExpr init).2 + levels.sum + 1) + 2) 0 (by unfold init at fit;unfold levels init;omega)
  have actual : deriveExposure program prelude = .complete c r := by
    rw [deriveExposure,deriveErasedExposure]
    simp only [law.unwired,Bool.not_true,Bool.false_eq_true,ite_false]
    exact run
  exact ⟨c,r,actual,good,valid,closed,by simp [neverPassingReads,actual]⟩

end RustM4.Access.Judgment
