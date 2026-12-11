import KatLangArityLaws.MayCaptureCallsCorpus
import CoreTests.ExposureJudgment

/-!
# The exposure judgment on the differential corpora (Q-59)

The C# front end's classification of every SOURCE program of the Lean differential corpora is compared
with THE EXPOSURE JUDGMENT (`KatLang.deriveExposure`, `lean/KatLang.lean`): the LanguageSpec, surface
explorer, SEM-2B generated, loaded-module, planned-loop and consulted-level re-entry programs that
`MayCaptureCallsCorpus.lean` lists. Each program is the definition its corpus's own generated module
holds — the encoded elaborated tree, whose declarations carry, for transport, the exposure C#
published. `exposureAgrees` derives the classification from the tree with that metadata erased and
requires, declaration by declaration, the same exported or local-only verdict, the same names and the
same owner positions. The explorer's internal-node trees and the host-parent trees are host-built: a
host annotates them, both evaluators evaluate them as supplied, and the judgment does not concern them.

The controls start from each program's derived classification. For a program with local-only
members they make three copies. One drops the first required binding of every local-only member,
one adds a spurious binding to each, and one pairs each member's first required name with a wrong
owner. The latter two prefer bindings or levels in the declaring chain when available. Every copy
must keep the derivation of the original program and fail the comparison.

The never-passing judgment (owner decision of 2026-12-09, Option B; `KatLang.neverPassingReads`)
finds no read that can never pass in any program of these lists but the consulted-level re-entry
family's: the C# front end refuses such a program before it runs, so the other corpora hold none
(a refused LanguageSpec or explorer case is parse-level, with no Lean program). The family's clean
trees include its refused cases, and its own module guards each one's exact reads.

A failing guard names no program; `disagreements`, `failedControls` and `neverPassingRefusals` give
the indices in the list (`#eval`). Counts are pinned by the corpus module's own length guards. The number of programs the
controls change is pinned per list too: the corpus module states in how many programs of each list
C# published a local-only member (`…WithLocalOnlyMember`), counted by its generator
(`MayCaptureCallsLeanArtifactTests`) from the published metadata, and `controlled` must find a
local-only member in the derived classification of exactly that many. Nothing in this file holds
such a number, so it moves only when the corpus module is regenerated.
-/

namespace KatLang.ExposureJudgmentCorpus
open KatLang KatLang.NavigationSourceDomain KatLang.MayCaptureCallsCorpus
open ExposureJudgmentGuards (csharpPrelude)

/-- The indices of the programs whose carried classification is not the derived one. -/
def disagreements (programs : List Expr) : List Nat :=
  (programs.zipIdx.filter fun entry => !exposureAgrees entry.1 csharpPrelude).map (·.2)

/-- Perturb the locally captured declarations in one way on a copy of the same classified tree.
    No positional label is assumed unique across anonymous blocks or clauses. -/
def changeLocalMembers (classified : Expr) (change : Stack → List Requirement → List Requirement) : Expr :=
  (mapExpr (fun stack name a =>
      let (requirements, decided) := deriveRule stack name a
      if requirements.isEmpty then ([], decided)
      else (change stack (normalizeRequirements requirements), decided))
    (exposurePrelude csharpPrelude) classified).1

/-- A binding of the declaring chain that `required` does not hold. -/
def spuriousBinding (stack : Stack) (required : List Requirement) : Option Requirement :=
  (stack.zipIdx.findSome? fun (level, depth) =>
    level.params.findSome? fun name => if required.contains (name, depth) then none else some (name, depth))

/-- `required` with its first name moved to another level of the chain: a same-named binder of
    another owner when the chain has one, else the nearest other level. -/
def wrongOwner (stack : Stack) (required : List Requirement) : List Requirement :=
  match required with
  | [] => []
  | (name, depth) :: rest =>
      let others := (List.range stack.length).filter fun d => d != depth && !required.contains (name, d)
      let shadowing := others.find? fun d => (stack[d]?.map (·.params.contains name)).getD false
      match shadowing <|> others.head? with
      | some d => (name, d) :: rest
      | none => (name, depth + stack.length) :: rest

/-- The three controls on one program: `none` when it has no local-only member (nothing to change),
    else whether every changed tree keeps the derivation and is refused by the comparison. -/
def controlsHold (program : Expr) : Option Bool :=
  match deriveExposure program csharpPrelude with
  | .incomplete _ => some false
  | .complete classified _ =>
      let answer := memberExposures classified
      if !answer.any (fun m => m.owners.isSome) then none else
        let changed :=
          [changeLocalMembers classified (fun _ required => required.drop 1),
           changeLocalMembers classified (fun stack required =>
             required ++ [(spuriousBinding stack required).getD ("#spurious", 0)]),
           changeLocalMembers classified wrongOwner]
        some (changed.all fun tree =>
          derivedExposures tree csharpPrelude == some answer && !exposureAgrees tree csharpPrelude)

/-- The indices of the programs a control fails on. -/
def failedControls (programs : List Expr) : List Nat :=
  (programs.zipIdx.filter fun entry => controlsHold entry.1 == some false).map (·.2)

/-- How many programs of a list the controls change (a program with a local-only member). -/
def controlled (programs : List Expr) : Nat :=
  (programs.filter fun program => (controlsHold program).isSome).length

/-- The indices of the programs in which the never-passing judgment finds a read that can never pass
    where it is written, or cannot judge (an incomplete derivation). -/
def neverPassingRefusals (programs : List Expr) : List Nat :=
  (programs.zipIdx.filter fun entry => !neverPassingFree entry.1 csharpPrelude).map (·.2)

-- The C# classification of every source program is the derived one.
#guard disagreements languageSpecPrograms == []
#guard disagreements explorerPrograms == []
#guard disagreements generatedPrograms == []
#guard disagreements modulePrograms == []
#guard disagreements plannedLoopTempPrograms == []
#guard disagreements consultedLevelReentryPrograms == []

-- The controls: every changed tree keeps the derivation and is refused.
#guard failedControls languageSpecPrograms == []
#guard failedControls explorerPrograms == []
#guard failedControls generatedPrograms == []
#guard failedControls modulePrograms == []
#guard failedControls plannedLoopTempPrograms == []
#guard failedControls consultedLevelReentryPrograms == []
-- They change exactly the programs that have a local-only member: per list, as many as C# published
-- one in (the corpus module's count, from its generator). Whatever a regeneration states, the
-- corpora that hold such programs keep some; the loaded modules' list need not hold any.
#guard controlled languageSpecPrograms == languageSpecProgramsWithLocalOnlyMember
  && languageSpecProgramsWithLocalOnlyMember > 0
#guard controlled explorerPrograms == explorerProgramsWithLocalOnlyMember
  && explorerProgramsWithLocalOnlyMember > 0
#guard controlled generatedPrograms == generatedProgramsWithLocalOnlyMember
  && generatedProgramsWithLocalOnlyMember > 0
#guard controlled modulePrograms == moduleProgramsWithLocalOnlyMember
#guard controlled plannedLoopTempPrograms == plannedLoopTempProgramsWithLocalOnlyMember
  && plannedLoopTempProgramsWithLocalOnlyMember > 0
-- Every consulted-level re-entry program has one: `D` requires the binding `U` reads, so the
-- controls run on all of the family's clean trees (its recovery trees have no Lean program).
#guard controlled consultedLevelReentryPrograms == consultedLevelReentryProgramsWithLocalOnlyMember
  && consultedLevelReentryProgramsWithLocalOnlyMember == consultedLevelReentryPrograms.length

-- The never-passing judgment refuses no program the C# front end accepted (Option B).
#guard neverPassingRefusals languageSpecPrograms == []
#guard neverPassingRefusals explorerPrograms == []
#guard neverPassingRefusals generatedPrograms == []
#guard neverPassingRefusals modulePrograms == []
#guard neverPassingRefusals plannedLoopTempPrograms == []

end KatLang.ExposureJudgmentCorpus
