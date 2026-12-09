import Lean
import KatLangArityLaws.EvalRecAccessorMonotonicityGuards

/-!
# Every public accessor has its monotonicity rule and both guard entries (ledger E-38)

`EvalRecAccessorMonotonicityGuards.lean` checks the accessor monotonicity rules as an importer of
`KatLang` alone uses them, for the accessors its hand-written list names. This module checks that
the list and the rules are complete. It needs Lean's metaprogramming library, so it is a module of
its own: the model and the guard module keep their imports, and this module builds with the rest
of `KatLangArityLaws`.

THE INVENTORY is read from the declarations of `KatLang`, never from the rules or the guard
entries. A PUBLIC ACCESSOR is a definition `KatLang.EvalRec.<f>` whose first parameter is the
answer (`EvalRec`) and whose result is an evaluator computation (`EvalM _`): each call accessor
(one per `EvalCall` constructor) and each derived answer. The check unfolds type abbreviations
to recognize both types. The record builders `EvalRec.planRoute`
and `EvalRec.bindingChannels` return records of callbacks, not computations, so they are not
accessors. A private definition has no public name, so it is not one either.

THE CHECK. For an accessor `<f>` whose parameters after the answer are `args`, the expected
statement is

    ∀ {γ : Type} [PartialOrder γ] (recOf : γ → EvalRec), monotone recOf →
      ∀ args, monotone (fun ρ => (recOf ρ).<f> args)

with the binder kinds shown, and with those of `args` as the accessor declares them. The build
fails, naming each accessor and what it lacks, unless every accessor has:
1. the public theorem `KatLang.EvalRec.<f>_mono` with the expected statement;
2. its `@[partial_fixpoint_monotone]` registration: the rule lookup of the `monotonicity` tactic
   (`Lean.Meta.Monotonicity.findMonoThms`) returns it for the application `(recOf ρ).<f> args`;
3. its goal entry `KatLang.EvalRecAccessorMonotonicity.<f>`, a theorem with the expected
   statement whose proof applies the rule (the guard module proves each goal entry by tactic
   lookup, with `monotonicity_crosses`);
4. its name entry `KatLang.EvalRecAccessorMonotonicity.<f>_rule`, a theorem with the expected
   statement whose proof is the public theorem.
A statement matches when it is definitionally equal to the expected one (`isDefEq`, as the name
entries check) and has the same binder kinds. The check also fails when an `EvalCall` constructor
has no call accessor in the inventory, so an inventory that no longer finds the accessors cannot
pass by finding none.
-/

namespace KatLang.EvalRecAccessorMonotonicityCoverage

open Lean Meta

/-- The namespace of the accessors and of their rules. -/
def accessorNamespace : Name := `KatLang.EvalRec

/-- The namespace of the guard entries (`EvalRecAccessorMonotonicityGuards.lean`). -/
def guardNamespace : Name := `KatLang.EvalRecAccessorMonotonicity

/-- Whether `info` declares a public accessor: a definition whose first parameter is the answer and
    whose result is an evaluator computation. -/
def isAccessor (info : ConstantInfo) : MetaM Bool := do
  unless info matches .defnInfo _ do return false
  forallTelescope info.type fun params result => do
    match params[0]? with
    | some answer =>
        let receiver ← whnfUntil (← inferType answer) ``KatLang.EvalRec
        let computation ← whnfUntil result ``KatLang.EvalM
        return receiver.isSome && computation.isSome
    | none => return false

/-- The public accessors, in name order: the definitions `KatLang.EvalRec.<f>` that `isAccessor`
    accepts. -/
def accessors : MetaM (Array Name) := do
  let candidates := (← getEnv).constants.fold (init := #[]) fun found name info =>
    if name.getPrefix == accessorNamespace && !name.isInternal then found.push (name, info) else found
  let mut result := #[]
  for (name, info) in candidates do
    if ← isAccessor info then
      result := result.push name
  return result.qsort Name.lt

/-- Runs `k` on the expected statement of the rule of `accessor` and on the application
    `(recOf ρ).<f> args` that the `monotonicity` tactic looks up, with `recOf`, `ρ` and `args` in
    the local context. -/
def withExpectedStatement (accessor : Name) (k : Lean.Expr → Lean.Expr → MetaM α) : MetaM α := do
  forallTelescope (← getConstInfo accessor).type fun params _ => do
    let args := params.extract 1 params.size
    withLocalDecl `γ .implicit (mkSort Level.one) fun γ => do
      withLocalDecl `inst .instImplicit (← mkAppM ``Lean.Order.PartialOrder #[γ]) fun inst => do
        withLocalDeclD `recOf (← mkArrow γ (mkConst ``KatLang.EvalRec)) fun recOf => do
          withLocalDeclD `hrec (← mkAppM ``Lean.Order.monotone #[recOf]) fun hrec => do
            withLocalDeclD `ρ γ fun ρ => do
              let application := mkAppN (mkConst accessor) (#[mkApp recOf ρ] ++ args)
              let goal ← mkAppM ``Lean.Order.monotone #[← mkLambdaFVars #[ρ] application]
              k (← mkForallFVars (#[γ, inst, recOf, hrec] ++ args) goal) application

/-- Whether two statements have the same leading binders, kind by kind. -/
def sameBinderKinds : Lean.Expr → Lean.Expr → Bool
  | .forallE _ _ body kind, .forallE _ _ body' kind' => kind == kind' && sameBinderKinds body body'
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

/-- Whether the theorem `name` has the statement `expected`, and its proof when it does. -/
def provedAt? (name : Name) (expected : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (.thmInfo info) := (← getEnv).find? name | return none
  unless sameBinderKinds info.type expected && (← isDefEq info.type expected) do return none
  return some info.value

/-- What `accessor` lacks, in the order of the module comment; empty when it is covered. -/
def gaps (accessor : Name) : MetaM (Array MessageData) := do
  let rule := accessor.appendAfter "_mono"
  let goalEntry := accessor.replacePrefix accessorNamespace guardNamespace
  let nameEntry := goalEntry.appendAfter "_rule"
  withExpectedStatement accessor fun expected application => do
    let mut gaps := #[]
    if (← provedAt? rule expected).isNone then
      gaps := gaps.push m!"no public theorem `{rule}` with the expected statement"
    unless (← Monotonicity.findMonoThms application).contains rule do
      gaps := gaps.push m!"no `@[partial_fixpoint_monotone]` registration of `{rule}`"
    match ← provedAt? goalEntry expected with
    | none => gaps := gaps.push m!"no goal entry `{goalEntry}` with the expected statement"
    | some proof =>
        unless proof.getUsedConstants.contains rule do
          gaps := gaps.push m!"the goal entry `{goalEntry}` is not proved by `{rule}`"
    match ← provedAt? nameEntry expected with
    | none => gaps := gaps.push m!"no name entry `{nameEntry}` with the expected statement"
    | some proof =>
        unless proof.getUsedConstants.contains rule do
          gaps := gaps.push m!"the name entry `{nameEntry}` is not `{rule}`"
    return gaps

run_meta do
  let inventory ← accessors
  let mut report : Array MessageData := #[]
  for constructor in (← getConstInfoInduct ``KatLang.EvalCall).ctors do
    let accessor := constructor.replacePrefix ``KatLang.EvalCall accessorNamespace
    unless inventory.contains accessor do
      report := report.push m!"`{constructor}` has no call accessor `{accessor}` in the inventory"
  for accessor in inventory do
    let lacking ← try gaps accessor catch error => pure #[m!"the check failed: {error.toMessageData}"]
    unless lacking.isEmpty do
      report := report.push m!"`{accessor}`: {MessageData.joinSep lacking.toList "; "}"
  unless report.isEmpty do
    let lines := MessageData.joinSep report.toList (MessageData.ofFormat Std.Format.line)
    throwError "{report.size} public accessor(s) of an evaluator answer lack monotonicity coverage. \
      Each accessor needs its registered rule in `lean/KatLang.lean` § Monotonicity of the \
      accessors and its goal and name entries in \
      `lean/KatLangArityLaws/EvalRecAccessorMonotonicityGuards.lean`:{indentD lines}"

end KatLang.EvalRecAccessorMonotonicityCoverage
