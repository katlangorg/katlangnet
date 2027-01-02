import Proofs.M4.RootedSignatures
import Proofs.M4.RewritePlacement
import Proofs.M4.SourceFinalPlansStart
import Proofs.M4.SourceFinalPlansCompleted

/-! The plans of a program with a root. The rewrite is complete, so the
choice finished and the eager unit was accepted. That run began with the
empty selection and went through every phase. The rewrite adds no list,
so the plans keep their meaning on the final graph. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel

variable {a b : Analysis} {g : graph.Graph} {p : prelude.Prelude} {entry : Option graph.Instance}

/-- `P` holds for the resolution of every program with a root and a complete rewrite. -/
def FromRoot (P : Analysis → Prop) : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
  ∀ d l a first original root staged,
    parser.parse t cap profile = .ok d → d.root ≠ none →
    acquire t d profile ops policy inputs = .ok l →
    with_modules t cap profile ops policy inputs = .ok a →
    EntryChecks l policy inputs →
    katlang_kernel.begin l = .ok (first,original,root) →
    resolve first root = .ok staged → a.selection = staged.selection →
    Applied.Reported first root staged → root = l.root →
    staged.rewrites.complete = true → P staged

/-- Every address that a lifting step reads is stored in the final program. -/
def ReadyAt (b : Analysis) : Prop := Lifting.Ready b.selection b.program b.scopes

/-- Every equation has the plan that its answer and its reads require. -/
def PlansAt (b : Analysis) : Prop :=
  Lifting.Plans b.selection b.program b.scopes
    b.selection.system.equations.val b.selection.answers.val b.selection.plans.val

/-- The ordered rewrite adds no parameter list. -/
private theorem process_lists {env : scope.Scopes} {facts : Applied.Facts} {s : signature.Selection}
    {x z : Applied.State} {ids} (h : Applied.Process env facts s x ids z) :
    z.program.patterns = x.program.patterns := by
  induction h with
  | nil => rfl
  | skipped _ _ _ ih => exact ih
  | @cons a i rest z spent r g m b next level _ _ _ write convert _ ih =>
    have first := Access.Placement.Keep.rewritten _ _ _ _ _ _ _ _ write
    have second := Access.Placement.Keep.aliasBody _ _ _ _ _ _ convert
    exact ih.trans (second.patterns.trans first.patterns)

/-- **The plans of one resolution**, with or without a root, from the state that `begin` leaves. -/
theorem source_resolved (trace : Applied.Resolution a b)
    (empty : signature.Selection.empty = .ok a.selection)
    (built : scope.build g p entry = .ok a.scopes) : Lifted b.selection b.program b.scopes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,settled,_,_,_,chosen,_,steps,_⟩ := trace.stages
  have start := (settle_start settled).trans (build_start built)
  exact (source_lifted empty start chosen trace.finished trace.accepted).moved (.refl _) rfl
    (process_lists steps)

private theorem lifted : FromRoot fun b => Lifted b.selection b.program b.scopes := by
  intro t cap profile ops policy inputs _ within d l a first old root b
    read _ run call _ start next _ trace _ _
  obtain ⟨_,_,_,_,_,_,get,take,entry,_,_,_,_,_,built,_,empty,_⟩ := Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨rfl,same⟩ := Prod.mk.inj (Result.ok_injective (entry.symm.trans start))
  obtain ⟨_,_,_,resolved,_⟩ := trace
  exact source_resolved resolved empty built

/-- **Readiness.** -/
theorem source_ready_at_root : FromRoot ReadyAt := by
  intro t cap profile ops policy inputs fit within d l a first old root b
    read nil run call checks start next same trace whole active
  exact (lifted _ _ _ _ _ _ fit within _ _ _ _ _ _ _
    read nil run call checks start next same trace whole active).ready

/-- **The plans.** -/
theorem source_plans_at_root : FromRoot PlansAt := by
  intro t cap profile ops policy inputs fit within d l a first old root b
    read nil run call checks start next same trace whole active
  exact (lifted _ _ _ _ _ _ fit within _ _ _ _ _ _ _
    read nil run call checks start next same trace whole active).plans

/-- The queries and the survey are all that `RootedSignatures` still needs. -/
theorem source_rooted_of_survey
    (survey : FromRoot fun b => ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
      Roles.Queries b.selection b.program ⟨b.scopes,b.facts,b.map⟩ spell m ∧
      Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m ∧
      Completion.WrittenSurvey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m) :
    RootedSignatures := by
  intro t cap profile ops policy inputs fit within d l a first old root b
    read nil run call checks start next same trace whole active
  exact ⟨source_ready_at_root _ _ _ _ _ _ fit within _ _ _ _ _ _ _
      read nil run call checks start next same trace whole active,
    source_plans_at_root _ _ _ _ _ _ fit within _ _ _ _ _ _ _
      read nil run call checks start next same trace whole active,
    survey _ _ _ _ _ _ fit within _ _ _ _ _ _ _
      read nil run call checks start next same trace whole active⟩

end RustM4.Configured.SourceFinalPlans
