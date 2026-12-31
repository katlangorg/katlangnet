import Proofs.M4.SourceFrontierDeclare

/-! Publishing a property consumes the expression list saved on
the callback. The marked-load diagnostic can change the marker
and the reader without changing the new body. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery

theorem Frontier.property {p q : parser.Parser} {text owner spelling pub marker out}
    {xs : List Job} (prior : Frontier p.tree
      (SourceFormJobs.rows p.tree out ++ .body owner :: xs))
    (ok : Configured.Absent.Indices p.tree)
    (call : parser.declarations.Parser.property p text owner spelling pub marker out = .ok q) :
    Frontier q.tree (.body owner :: xs) := by
  rw [parser.declarations.Parser.property.eq_def] at call
  obtain ⟨⟨i,u⟩,make,call⟩ := returned call
  have body := prior.output_body ok make
  obtain ⟨⟨v,m⟩,adjust,call⟩ := returned call
  have same : v.tree = u.tree := by
    cases marker
    · cases Result.ok_injective adjust
      rfl
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    rfl
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  rw [same] at put
  apply declare _ put
  exact body.permute (.swap _ _ _)

end RustM4.SourceAdmission.SourceBranches.Expansion
