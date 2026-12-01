import KatLangArityLaws.MayCaptureCallsCorpus
import CoreTests.ExposureJudgment

/-!
# The exposure judgment on the differential corpora (Q-59)

The C# front end's classification of every SOURCE program of the Lean differential corpora is compared
with THE EXPOSURE JUDGMENT (`KatLang.deriveExposure`, `lean/KatLang.lean`): the LanguageSpec, surface
explorer, SEM-2B generated, loaded-module and planned-loop programs that `MayCaptureCallsCorpus.lean`
lists. Each program is the definition its corpus's own generated module holds — the encoded elaborated
tree, whose declarations carry, for transport, the exposure C# published. `exposureAgrees` derives the
classification from the tree with that metadata erased and requires, declaration by declaration, the
same exported or local-only verdict, the same names and the same owner positions. The explorer's
internal-node trees and the host-parent trees are host-built: a host annotates them, both evaluators
evaluate them as supplied, and the judgment does not concern them.

The controls run on the same trees. For each program with a local-only member, each such member
is given one mutation at a time on top of the derived classification: a missing
capture (its first required binding dropped), a spurious capture (a binding of its declaring chain it
does not require, when the chain has one), and the right name paired with the wrong owner (the first
required name at another level of its declaring chain, a same-named binder of another owner when there
is one). Each changed tree has the derivation of the unchanged one, and the comparison refuses it.

A failing guard names no program; `disagreements` and `failedControls` give the indices in the list
(`#eval`). Counts are pinned by the corpus module's own length guards.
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

-- The C# classification of every source program is the derived one.
#guard disagreements languageSpecPrograms == []
#guard disagreements explorerPrograms == []
#guard disagreements generatedPrograms == []
#guard disagreements modulePrograms == []
#guard disagreements plannedLoopTempPrograms == []

-- The controls: every changed tree keeps the derivation and is refused.
#guard failedControls languageSpecPrograms == []
#guard failedControls explorerPrograms == []
#guard failedControls generatedPrograms == []
#guard failedControls modulePrograms == []
#guard failedControls plannedLoopTempPrograms == []
-- They change trees in the corpora that have local-only members.
#guard controlled languageSpecPrograms > 0
#guard controlled explorerPrograms > 0
#guard controlled generatedPrograms > 0

end KatLang.ExposureJudgmentCorpus
