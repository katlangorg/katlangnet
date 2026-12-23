import Proofs.ScopePath
import Proofs.Provenance.Reports
import Proofs.WholeSource
import Proofs.GroupTag
import Proofs.ReadUnique

/-! No caller-supplied group state. The remaining parameter is the
correspondence between the resulting arms and core branches. -/

namespace RustM3.Clauses

open Aeneas.Std katlang_kernel Grammar Provenance Storage

theorem sameRoot {d : raw.Document} {root : Syntax.Scope} {o : Option Syntax.Scope}
    (given : Corresponds d (some root)) (observed : Corresponds d o) : o = some root := by
  unfold Corresponds at given observed
  cases h : d.root <;> cases o <;> simp only [h] at given observed
  exact congrArg some (scopeUnique observed given)

theorem typedRoot {s : Source} {o : Outcome} {root : Syntax.Scope}
    (ok : PageOk s) (grammar : whole s o) (retained : o.root = some root) : ScopeAt s root := by
  obtain ⟨result,derived,finished⟩ := grammar
  have sources := Traced.holds ok.closed derived
    (ok.scope .file (ItemsAt.empty _)) (initialLog s)
  cases result with
  | halted q =>
    obtain ⟨rfl,_⟩ := finished
    cases retained
  | endOf p b =>
    obtain ⟨_,_,_,rfl⟩ := finished
    cases eq : (weightedPaths b).find? (fun v => decide (640 < v.height)) <;>
      simp [finalTree,eq] at retained
    subst root
    exact sources.2

theorem fromSource (text : Units) (cap : Usize) (profile : reader.Profile) :
    ∃ d, parser.parse text cap profile = .ok d ∧
      ∀ {root g a rest}, Corresponds d (some root) →
      Within root (.declaration (.clauses g a rest)) →
      g.kind = kind (a :: rest) ∧
      ∀ {lower bs}, List.Forall₂ (Branch ⟨text.val,d.numbers.val.map Lex.value⟩ lower)
        (a :: rest) bs → Produces g.kind bs (KatLang.Algorithm.elaborateClauseGroup bs) := by
  obtain ⟨d,run,ds,o,_,grammar,stored,_,_,_⟩ := source_parser text cap profile
  refine ⟨d,run,?_⟩
  intro root g a rest read path
  have retained := sameRoot read stored
  unfold language at grammar
  split at grammar
  · obtain ⟨s,link,wholeTree⟩ := grammar
    have d := (typedRoot (Provenance.page link) wholeTree retained).descend path
    cases d with
    | clauses _ _ eq _ =>
      refine ⟨eq,?_⟩
      intro lower bs ch
      rw [eq]
      exact authority ch
  rw [grammar.2.2] at retained
  cases retained

end RustM3.Clauses
