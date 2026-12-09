import KatLang

open Lean.Order

/-!
# The accessor monotonicity rules, as an importer of `KatLang` uses them (ledger E-38)

`lean/KatLang.lean` § Monotonicity of the accessors registers one `@[partial_fixpoint_monotone]`
rule per public accessor of an evaluator answer: `EvalRec.<f>_mono` for each of the 82 call
accessors and each of the 22 derived answers. The names and the registrations are a proof
interface of the model. This module checks the rules available with `import KatLang` alone.

Each accessor `<f>` has two entries, kept together:

* **Its goal.** The theorem `<f>` of this module states
  `monotone (fun ρ => (recOf ρ).<f> args)` for a family `recOf : γ → EvalRec` with
  `hrec : monotone recOf`, and is proved by `monotonicity_crosses EvalRec.<f>`: one `monotonicity`
  step, then `assumption` for the premise `monotone recOf` the rule leaves. The proof relies on
  tactic lookup. Its only matching rule is `EvalRec.<f>_mono`. When the registration is missing
  the error names the accessor.
* **Its public name.** The theorem `<f>_rule` that follows is `@EvalRec.<f>_mono` at the full
  type of the goal theorem. Removing or renaming the public theorem fails name resolution here.
  Changing its type to one that is not definitionally equal fails the type check.

A NEW PUBLIC ACCESSOR (a call accessor of a new `EvalCall` constructor, or a new derived answer)
gets its registered `EvalRec.<f>_mono` in `KatLang.lean` and its two entries here, in the order
of the theorems in `KatLang.lean`. The list is written by hand, so that this module imports
`KatLang` alone. `EvalRecAccessorMonotonicityCoverage.lean`, in the same `KatLangArityLaws`
build, finds the accessors in the declarations of `KatLang`. The build fails there, naming the
accessor, when an accessor lacks its rule, its registration or either entry. The composites
`EvalRec.planRoute` and `EvalRec.bindingChannels` build records of callbacks and are not
accessors. `EvaluatorCore.lean` proves `planRoute_mono` for the route and `bindingCaps_mono` for
`bindingChannels.capabilities`.
-/

namespace KatLang.EvalRecAccessorMonotonicity

/-- `monotonicity_crosses EvalRec.<f>` closes `monotone (fun ρ => (recOf ρ).<f> args)` as an
    importer does: `monotonicity <;> assumption`. The accessor is named for the two error messages
    only. The first check keeps the name honest: `unfold` succeeds exactly when the goal calls
    that accessor, and the doubled `fail_if_success` discards what it did. -/
local macro "monotonicity_crosses " f:ident : tactic => do
  let label := Lean.Syntax.mkStrLit
    s!"this goal does not call `{f.getId}`: name the accessor the goal is about"
  let missing := Lean.Syntax.mkStrLit
    s!"`monotonicity` did not cross `{f.getId}`: its rule `{f.getId}_mono` is not registered \
      with `@[partial_fixpoint_monotone]`, or no longer proves this goal from `hrec` \
      (`lean/KatLang.lean` § Monotonicity of the accessors)"
  `(tactic| (
    first | fail_if_success (fail_if_success (unfold $f:ident)) | fail $label:str
    first | (monotonicity <;> assumption) | fail $missing:str))

/-! ## The 82 call accessors, in the order of the `EvalCall` constructors -/

theorem whileLoop {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced) :
    monotone (fun ρ => (recOf ρ).whileLoop step ctx env stepName cells) := by
  monotonicity_crosses EvalRec.whileLoop
theorem whileLoop_rule : type_of% @whileLoop := @EvalRec.whileLoop_mono

theorem aliasStepIsRuntime {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (step : Algorithm) (target : Expr) (ctx : EvalCtx) (visited : List AliasChaseKey) :
    monotone (fun ρ => (recOf ρ).aliasStepIsRuntime step target ctx visited) := by
  monotonicity_crosses EvalRec.aliasStepIsRuntime
theorem aliasStepIsRuntime_rule : type_of% @aliasStepIsRuntime := @EvalRec.aliasStepIsRuntime_mono

theorem aliasValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (wired : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).aliasValue wired ctx env) := by
  monotonicity_crosses EvalRec.aliasValue
theorem aliasValue_rule : type_of% @aliasValue := @EvalRec.aliasValue_mono

theorem resolveAliasChase {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List AliasChaseKey) (last : Option (Algorithm × PropDef)) :
    monotone (fun ρ => (recOf ρ).resolveAliasChase followCarriers projectRuntime a ctx visited last) := by
  monotonicity_crosses EvalRec.resolveAliasChase
theorem resolveAliasChase_rule : type_of% @resolveAliasChase := @EvalRec.resolveAliasChase_mono

theorem resolveAliasTarget {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveAliasTarget a ctx) := by
  monotonicity_crosses EvalRec.resolveAliasTarget
theorem resolveAliasTarget_rule : type_of% @resolveAliasTarget := @EvalRec.resolveAliasTarget_mono

theorem resolveAliasStructure {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveAliasStructure a ctx) := by
  monotonicity_crosses EvalRec.resolveAliasStructure
theorem resolveAliasStructure_rule : type_of% @resolveAliasStructure := @EvalRec.resolveAliasStructure_mono

theorem resolveAliasValueTarget {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveAliasValueTarget a ctx) := by
  monotonicity_crosses EvalRec.resolveAliasValueTarget
theorem resolveAliasValueTarget_rule : type_of% @resolveAliasValueTarget := @EvalRec.resolveAliasValueTarget_mono

theorem aliasOriginBinding? {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).aliasOriginBinding? a ctx) := by
  monotonicity_crosses EvalRec.aliasOriginBinding?
theorem aliasOriginBinding?_rule : type_of% @aliasOriginBinding? := @EvalRec.aliasOriginBinding?_mono

theorem lookupLexicalProperty {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).lookupLexicalProperty a name ctx) := by
  monotonicity_crosses EvalRec.lookupLexicalProperty
theorem lookupLexicalProperty_rule : type_of% @lookupLexicalProperty := @EvalRec.lookupLexicalProperty_mono

theorem lookupLexicalValueProperty {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).lookupLexicalValueProperty a name ctx) := by
  monotonicity_crosses EvalRec.lookupLexicalValueProperty
theorem lookupLexicalValueProperty_rule : type_of% @lookupLexicalValueProperty := @EvalRec.lookupLexicalValueProperty_mono

theorem needPlanNormalizeCallee {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).needPlanNormalizeCallee callee ctx) := by
  monotonicity_crosses EvalRec.needPlanNormalizeCallee
theorem needPlanNormalizeCallee_rule : type_of% @needPlanNormalizeCallee := @EvalRec.needPlanNormalizeCallee_mono

theorem resolveAlg {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveAlg e ctx) := by
  monotonicity_crosses EvalRec.resolveAlg
theorem resolveAlg_rule : type_of% @resolveAlg := @EvalRec.resolveAlg_mono

theorem projectNeedCallable {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) :
    monotone (fun ρ => (recOf ρ).projectNeedCallable address) := by
  monotonicity_crosses EvalRec.projectNeedCallable
theorem projectNeedCallable_rule : type_of% @projectNeedCallable := @EvalRec.projectNeedCallable_mono

theorem projectNeedWrittenAt {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) (source : Expr) (caller : EvalCtx) :
    monotone (fun ρ => (recOf ρ).projectNeedWrittenAt address source caller) := by
  monotonicity_crosses EvalRec.projectNeedWrittenAt
theorem projectNeedWrittenAt_rule : type_of% @projectNeedWrittenAt := @EvalRec.projectNeedWrittenAt_mono

theorem linkCallable {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) :
    monotone (fun ρ => (recOf ρ).linkCallable address) := by
  monotonicity_crosses EvalRec.linkCallable
theorem linkCallable_rule : type_of% @linkCallable := @EvalRec.linkCallable_mono

theorem projectParameterCallable {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (x : Ident) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).projectParameterCallable x ctx) := by
  monotonicity_crosses EvalRec.projectParameterCallable
theorem projectParameterCallable_rule : type_of% @projectParameterCallable := @EvalRec.projectParameterCallable_mono

theorem projectNeedWritten {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (source : Expr) (caller : EvalCtx) :
    monotone (fun ρ => (recOf ρ).projectNeedWritten source caller) := by
  monotonicity_crosses EvalRec.projectNeedWritten
theorem projectNeedWritten_rule : type_of% @projectNeedWritten := @EvalRec.projectNeedWritten_mono

theorem projectNeedStructuralMember {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (source : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).projectNeedStructuralMember source ctx) := by
  monotonicity_crosses EvalRec.projectNeedStructuralMember
theorem projectNeedStructuralMember_rule : type_of% @projectNeedStructuralMember := @EvalRec.projectNeedStructuralMember_mono

theorem resolveCalleeAlg {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (f : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveCalleeAlg f ctx) := by
  monotonicity_crosses EvalRec.resolveCalleeAlg
theorem resolveCalleeAlg_rule : type_of% @resolveCalleeAlg := @EvalRec.resolveCalleeAlg_mono

theorem expectPreparedSequenceBuiltinAlgorithmSuffixArg {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) :
    monotone (fun ρ => (recOf ρ).expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index) := by
  monotonicity_crosses EvalRec.expectPreparedSequenceBuiltinAlgorithmSuffixArg
theorem expectPreparedSequenceBuiltinAlgorithmSuffixArg_rule : type_of% @expectPreparedSequenceBuiltinAlgorithmSuffixArg := @EvalRec.expectPreparedSequenceBuiltinAlgorithmSuffixArg_mono

theorem resolveDotReceiver? {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveDotReceiver? e ctx) := by
  monotonicity_crosses EvalRec.resolveDotReceiver?
theorem resolveDotReceiver?_rule : type_of% @resolveDotReceiver? := @EvalRec.resolveDotReceiver?_mono

theorem resolveDotReceiver {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).resolveDotReceiver e ctx) := by
  monotonicity_crosses EvalRec.resolveDotReceiver
theorem resolveDotReceiver_rule : type_of% @resolveDotReceiver := @EvalRec.resolveDotReceiver_mono

theorem algorithmIntrinsicRoute {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (receiver : Expr) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).algorithmIntrinsicRoute receiver ctx) := by
  monotonicity_crosses EvalRec.algorithmIntrinsicRoute
theorem algorithmIntrinsicRoute_rule : type_of% @algorithmIntrinsicRoute := @EvalRec.algorithmIntrinsicRoute_mono

theorem demandNeedRecursive {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) :
    monotone (fun ρ => (recOf ρ).demandNeedRecursive address) := by
  monotonicity_crosses EvalRec.demandNeedRecursive
theorem demandNeedRecursive_rule : type_of% @demandNeedRecursive := @EvalRec.demandNeedRecursive_mono

theorem evalSuppliedAt {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalSuppliedAt address e ctx env) := by
  monotonicity_crosses EvalRec.evalSuppliedAt
theorem evalSuppliedAt_rule : type_of% @evalSuppliedAt := @EvalRec.evalSuppliedAt_mono

theorem linkValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (address : Nat) :
    monotone (fun ρ => (recOf ρ).linkValue address) := by
  monotonicity_crosses EvalRec.linkValue
theorem linkValue_rule : type_of% @linkValue := @EvalRec.linkValue_mono

theorem algorithmOfValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).algorithmOfValue val argsOpt ctx env) := by
  monotonicity_crosses EvalRec.algorithmOfValue
theorem algorithmOfValue_rule : type_of% @algorithmOfValue := @EvalRec.algorithmOfValue_mono

theorem capturedCallee {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Nat) :
    monotone (fun ρ => (recOf ρ).capturedCallee callee) := by
  monotonicity_crosses EvalRec.capturedCallee
theorem capturedCallee_rule : type_of% @capturedCallee := @EvalRec.capturedCallee_mono

theorem referenceReceiverValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).referenceReceiverValue target targetAlg ctx env) := by
  monotonicity_crosses EvalRec.referenceReceiverValue
theorem referenceReceiverValue_rule : type_of% @referenceReceiverValue := @EvalRec.referenceReceiverValue_mono

theorem algorithmCalleeOf {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).algorithmCalleeOf receiver ctx env) := by
  monotonicity_crosses EvalRec.algorithmCalleeOf
theorem algorithmCalleeOf_rule : type_of% @algorithmCalleeOf := @EvalRec.algorithmCalleeOf_mono

theorem evalSuppliedCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalSuppliedCallCounted origin callee cells ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalSuppliedCallCounted
theorem evalSuppliedCallCounted_rule : type_of% @evalSuppliedCallCounted := @EvalRec.evalSuppliedCallCounted_mono

theorem evalNeedUserSupply {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalNeedUserSupply callee cells ctx env) := by
  monotonicity_crosses EvalRec.evalNeedUserSupply
theorem evalNeedUserSupply_rule : type_of% @evalNeedUserSupply := @EvalRec.evalNeedUserSupply_mono

theorem evalNeedFamilySupply {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalNeedFamilySupply callee cells ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalNeedFamilySupply
theorem evalNeedFamilySupply_rule : type_of% @evalNeedFamilySupply := @EvalRec.evalNeedFamilySupply_mono

theorem invokeNeed {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (arg : ResolvedArgumentAlgorithm) :
    monotone (fun ρ => (recOf ρ).invokeNeed arg) := by
  monotonicity_crosses EvalRec.invokeNeed
theorem invokeNeed_rule : type_of% @invokeNeed := @EvalRec.invokeNeed_mono

theorem argumentNeed {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).argumentNeed arg ctx env) := by
  monotonicity_crosses EvalRec.argumentNeed
theorem argumentNeed_rule : type_of% @argumentNeed := @EvalRec.argumentNeed_mono

theorem runNeedStepSlots {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    monotone (fun ρ => (recOf ρ).runNeedStepSlots step ctx env cells stepName) := by
  monotonicity_crosses EvalRec.runNeedStepSlots
theorem runNeedStepSlots_rule : type_of% @runNeedStepSlots := @EvalRec.runNeedStepSlots_mono

theorem runNeedWhileRound {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) :
    monotone (fun ρ => (recOf ρ).runNeedWhileRound step ctx env cells stepName) := by
  monotonicity_crosses EvalRec.runNeedWhileRound
theorem runNeedWhileRound_rule : type_of% @runNeedWhileRound := @EvalRec.runNeedWhileRound_mono

theorem evalAlgOutputSlots {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutputSlots a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutputSlots
theorem evalAlgOutputSlots_rule : type_of% @evalAlgOutputSlots := @EvalRec.evalAlgOutputSlots_mono

theorem formOutputRow {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (ctx : EvalCtx) (env : ValEnv) (e : Expr) :
    monotone (fun ρ => (recOf ρ).formOutputRow ctx env e) := by
  monotonicity_crosses EvalRec.formOutputRow
theorem formOutputRow_rule : type_of% @formOutputRow := @EvalRec.formOutputRow_mono

theorem whileVerdictSlots {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).whileVerdictSlots a ctx env) := by
  monotonicity_crosses EvalRec.whileVerdictSlots
theorem whileVerdictSlots_rule : type_of% @whileVerdictSlots := @EvalRec.whileVerdictSlots_mono

theorem evalAlgOutputPreparedCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutputPreparedCore a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutputPreparedCore
theorem evalAlgOutputPreparedCore_rule : type_of% @evalAlgOutputPreparedCore := @EvalRec.evalAlgOutputPreparedCore_mono

theorem evalOutputRowsPreparedCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalOutputRowsPreparedCore rows rowCtx env) := by
  monotonicity_crosses EvalRec.evalOutputRowsPreparedCore
theorem evalOutputRowsPreparedCore_rule : type_of% @evalOutputRowsPreparedCore := @EvalRec.evalOutputRowsPreparedCore_mono

theorem evalAlgOutputCountedCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutputCountedCore a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutputCountedCore
theorem evalAlgOutputCountedCore_rule : type_of% @evalAlgOutputCountedCore := @EvalRec.evalAlgOutputCountedCore_mono

theorem evalZeroArgumentDemandOutputCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalZeroArgumentDemandOutputCounted a ctx env) := by
  monotonicity_crosses EvalRec.evalZeroArgumentDemandOutputCounted
theorem evalZeroArgumentDemandOutputCounted_rule : type_of% @evalZeroArgumentDemandOutputCounted := @EvalRec.evalZeroArgumentDemandOutputCounted_mono

theorem evalArgumentValueCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalArgumentValueCounted arg ctx env) := by
  monotonicity_crosses EvalRec.evalArgumentValueCounted
theorem evalArgumentValueCounted_rule : type_of% @evalArgumentValueCounted := @EvalRec.evalArgumentValueCounted_mono

theorem evalZeroArgPropertyAccessCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest) :
    monotone (fun ρ => (recOf ρ).evalZeroArgPropertyAccessCounted accessKind owner binding resolvedAlgorithm ctx env request) := by
  monotonicity_crosses EvalRec.evalZeroArgPropertyAccessCounted
theorem evalZeroArgPropertyAccessCounted_rule : type_of% @evalZeroArgPropertyAccessCounted := @EvalRec.evalZeroArgPropertyAccessCounted_mono

theorem evalConditionalCallbackCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalConditionalCallbackCallCounted callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalConditionalCallbackCallCounted
theorem evalConditionalCallbackCallCounted_rule : type_of% @evalConditionalCallbackCallCounted := @EvalRec.evalConditionalCallbackCallCounted_mono

theorem evalUserCallbackCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalUserCallbackCallCounted callee args ctx env) := by
  monotonicity_crosses EvalRec.evalUserCallbackCallCounted
theorem evalUserCallbackCallCounted_rule : type_of% @evalUserCallbackCallCounted := @EvalRec.evalUserCallbackCallCounted_mono

theorem evalResolvedCallbackCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalResolvedCallbackCallCounted callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalResolvedCallbackCallCounted
theorem evalResolvedCallbackCallCounted_rule : type_of% @evalResolvedCallbackCallCounted := @EvalRec.evalResolvedCallbackCallCounted_mono

theorem demandSequenceBuiltinCallItemValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (item : CallableCallItem) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).demandSequenceBuiltinCallItemValue item ctx env) := by
  monotonicity_crosses EvalRec.demandSequenceBuiltinCallItemValue
theorem demandSequenceBuiltinCallItemValue_rule : type_of% @demandSequenceBuiltinCallItemValue := @EvalRec.demandSequenceBuiltinCallItemValue_mono

theorem bindSequenceBuiltinArguments {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).bindSequenceBuiltinArguments b metadata args ctx env) := by
  monotonicity_crosses EvalRec.bindSequenceBuiltinArguments
theorem bindSequenceBuiltinArguments_rule : type_of% @bindSequenceBuiltinArguments := @EvalRec.bindSequenceBuiltinArguments_mono

theorem evalReduceCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalReduceCounted collection stepAlg start ctx env) := by
  monotonicity_crosses EvalRec.evalReduceCounted
theorem evalReduceCounted_rule : type_of% @evalReduceCounted := @EvalRec.evalReduceCounted_mono

theorem evalFilterCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalFilterCounted start items predicateAlg ctx env) := by
  monotonicity_crosses EvalRec.evalFilterCounted
theorem evalFilterCounted_rule : type_of% @evalFilterCounted := @EvalRec.evalFilterCounted_mono

theorem evalMapCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalMapCounted collection transformAlg ctx env) := by
  monotonicity_crosses EvalRec.evalMapCounted
theorem evalMapCounted_rule : type_of% @evalMapCounted := @EvalRec.evalMapCounted_mono

theorem applyBuiltinCountedSequence {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).applyBuiltinCountedSequence b metadata args ctx env) := by
  monotonicity_crosses EvalRec.applyBuiltinCountedSequence
theorem applyBuiltinCountedSequence_rule : type_of% @applyBuiltinCountedSequence := @EvalRec.applyBuiltinCountedSequence_mono

theorem applyBuiltinCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).applyBuiltinCounted b args ctx env) := by
  monotonicity_crosses EvalRec.applyBuiltinCounted
theorem applyBuiltinCounted_rule : type_of% @applyBuiltinCounted := @EvalRec.applyBuiltinCounted_mono

theorem evalExplicitSequenceValueItems {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalExplicitSequenceValueItems a ctx env) := by
  monotonicity_crosses EvalRec.evalExplicitSequenceValueItems
theorem evalExplicitSequenceValueItems_rule : type_of% @evalExplicitSequenceValueItems := @EvalRec.evalExplicitSequenceValueItems_mono

theorem evalExplicitSequenceValueRowSlots {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalExplicitSequenceValueRowSlots rows rowCtx env) := by
  monotonicity_crosses EvalRec.evalExplicitSequenceValueRowSlots
theorem evalExplicitSequenceValueRowSlots_rule : type_of% @evalExplicitSequenceValueRowSlots := @EvalRec.evalExplicitSequenceValueRowSlots_mono

theorem evalExplicitSequenceValueExprSlots {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (expr : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalExplicitSequenceValueExprSlots expr ctx env) := by
  monotonicity_crosses EvalRec.evalExplicitSequenceValueExprSlots
theorem evalExplicitSequenceValueExprSlots_rule : type_of% @evalExplicitSequenceValueExprSlots := @EvalRec.evalExplicitSequenceValueExprSlots_mono

theorem evalUserCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalUserCallCounted callee args ctx env) := by
  monotonicity_crosses EvalRec.evalUserCallCounted
theorem evalUserCallCounted_rule : type_of% @evalUserCallCounted := @EvalRec.evalUserCallCounted_mono

theorem evalConditionalCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalConditionalCallCounted callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalConditionalCallCounted
theorem evalConditionalCallCounted_rule : type_of% @evalConditionalCallCounted := @EvalRec.evalConditionalCallCounted_mono

theorem evalResolvedCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) (origin : CalleeOrigin) :
    monotone (fun ρ => (recOf ρ).evalResolvedCallCounted callee args ctx env calleeName origin) := by
  monotonicity_crosses EvalRec.evalResolvedCallCounted
theorem evalResolvedCallCounted_rule : type_of% @evalResolvedCallCounted := @EvalRec.evalResolvedCallCounted_mono

theorem evalCallCountedExpr {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCallCountedExpr f args ctx env) := by
  monotonicity_crosses EvalRec.evalCallCountedExpr
theorem evalCallCountedExpr_rule : type_of% @evalCallCountedExpr := @EvalRec.evalCallCountedExpr_mono

theorem callLexicalWithReceiverCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env) := by
  monotonicity_crosses EvalRec.callLexicalWithReceiverCounted
theorem callLexicalWithReceiverCounted_rule : type_of% @callLexicalWithReceiverCounted := @EvalRec.callLexicalWithReceiverCounted_mono

theorem rejectDotStringIntrinsicArguments {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).rejectDotStringIntrinsicArguments argsOpt ctx env) := by
  monotonicity_crosses EvalRec.rejectDotStringIntrinsicArguments
theorem rejectDotStringIntrinsicArguments_rule : type_of% @rejectDotStringIntrinsicArguments := @EvalRec.rejectDotStringIntrinsicArguments_mono

theorem evalDotStringReceiverValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalDotStringReceiverValue target targetAlg ctx env) := by
  monotonicity_crosses EvalRec.evalDotStringReceiverValue
theorem evalDotStringReceiverValue_rule : type_of% @evalDotStringReceiverValue := @EvalRec.evalDotStringReceiverValue_mono

theorem evalDotCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalDotCallCounted target name fallback argsOpt ctx env) := by
  monotonicity_crosses EvalRec.evalDotCallCounted
theorem evalDotCallCounted_rule : type_of% @evalDotCallCounted := @EvalRec.evalDotCallCounted_mono

theorem rejectInvokeIntrinsicArguments {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).rejectInvokeIntrinsicArguments argsOpt ctx env) := by
  monotonicity_crosses EvalRec.rejectInvokeIntrinsicArguments
theorem rejectInvokeIntrinsicArguments_rule : type_of% @rejectInvokeIntrinsicArguments := @EvalRec.rejectInvokeIntrinsicArguments_mono

theorem invokeCallReferenceValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (val : Result) :
    monotone (fun ρ => (recOf ρ).invokeCallReferenceValue val) := by
  monotonicity_crosses EvalRec.invokeCallReferenceValue
theorem invokeCallReferenceValue_rule : type_of% @invokeCallReferenceValue := @EvalRec.invokeCallReferenceValue_mono

theorem argumentViewCells {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Nat) :
    monotone (fun ρ => (recOf ρ).argumentViewCells a) := by
  monotonicity_crosses EvalRec.argumentViewCells
theorem argumentViewCells_rule : type_of% @argumentViewCells := @EvalRec.argumentViewCells_mono

theorem evalArgumentViewBuiltin {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (a : Nat) :
    monotone (fun ρ => (recOf ρ).evalArgumentViewBuiltin b a) := by
  monotonicity_crosses EvalRec.evalArgumentViewBuiltin
theorem evalArgumentViewBuiltin_rule : type_of% @evalArgumentViewBuiltin := @EvalRec.evalArgumentViewBuiltin_mono

theorem evalSequenceSpreadOperandValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalSequenceSpreadOperandValue e ctx env) := by
  monotonicity_crosses EvalRec.evalSequenceSpreadOperandValue
theorem evalSequenceSpreadOperandValue_rule : type_of% @evalSequenceSpreadOperandValue := @EvalRec.evalSequenceSpreadOperandValue_mono

theorem evalRunValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalRunValue e ctx env) := by
  monotonicity_crosses EvalRec.evalRunValue
theorem evalRunValue_rule : type_of% @evalRunValue := @EvalRec.evalRunValue_mono

theorem evalSequenceSpreadCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalSequenceSpreadCounted e ctx env) := by
  monotonicity_crosses EvalRec.evalSequenceSpreadCounted
theorem evalSequenceSpreadCounted_rule : type_of% @evalSequenceSpreadCounted := @EvalRec.evalSequenceSpreadCounted_mono

theorem evalSupplySpread {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalSupplySpread e ctx env) := by
  monotonicity_crosses EvalRec.evalSupplySpread
theorem evalSupplySpread_rule : type_of% @evalSupplySpread := @EvalRec.evalSupplySpread_mono

theorem evalListLiteralCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (elements : List Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalListLiteralCounted elements ctx env) := by
  monotonicity_crosses EvalRec.evalListLiteralCounted
theorem evalListLiteralCounted_rule : type_of% @evalListLiteralCounted := @EvalRec.evalListLiteralCounted_mono

theorem evalSequenceConstructCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalSequenceConstructCounted e ctx env) := by
  monotonicity_crosses EvalRec.evalSequenceConstructCounted
theorem evalSequenceConstructCounted_rule : type_of% @evalSequenceConstructCounted := @EvalRec.evalSequenceConstructCounted_mono

theorem evalUnaryCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalUnaryCounted op operand ctx env) := by
  monotonicity_crosses EvalRec.evalUnaryCounted
theorem evalUnaryCounted_rule : type_of% @evalUnaryCounted := @EvalRec.evalUnaryCounted_mono

theorem evalBinaryCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalBinaryCounted op a b ctx env) := by
  monotonicity_crosses EvalRec.evalBinaryCounted
theorem evalBinaryCounted_rule : type_of% @evalBinaryCounted := @EvalRec.evalBinaryCounted_mono

theorem evalComparisonCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalComparisonCounted first links ctx env) := by
  monotonicity_crosses EvalRec.evalComparisonCounted
theorem evalComparisonCounted_rule : type_of% @evalComparisonCounted := @EvalRec.evalComparisonCounted_mono

theorem evalComparisonLinksCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalComparisonLinksCounted previousExpr previous holds links ctx env) := by
  monotonicity_crosses EvalRec.evalComparisonLinksCounted
theorem evalComparisonLinksCounted_rule : type_of% @evalComparisonLinksCounted := @EvalRec.evalComparisonLinksCounted_mono

theorem evalCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCounted e ctx env) := by
  monotonicity_crosses EvalRec.evalCounted
theorem evalCounted_rule : type_of% @evalCounted := @EvalRec.evalCounted_mono

/-! ## The 22 derived answers -/

theorem lookupLexical {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (name : Ident) (ctx : EvalCtx) :
    monotone (fun ρ => (recOf ρ).lookupLexical a name ctx) := by
  monotonicity_crosses EvalRec.lookupLexical
theorem lookupLexical_rule : type_of% @lookupLexical := @EvalRec.lookupLexical_mono

theorem evalAlgOutputCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutputCore a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutputCore
theorem evalAlgOutputCore_rule : type_of% @evalAlgOutputCore := @EvalRec.evalAlgOutputCore_mono

theorem evalAlgOutput {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutput a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutput
theorem evalAlgOutput_rule : type_of% @evalAlgOutput := @EvalRec.evalAlgOutput_mono

theorem evalAlgOutputCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalAlgOutputCounted a ctx env) := by
  monotonicity_crosses EvalRec.evalAlgOutputCounted
theorem evalAlgOutputCounted_rule : type_of% @evalAlgOutputCounted := @EvalRec.evalAlgOutputCounted_mono

theorem evalCapturePreparedCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (rows : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCapturePreparedCore rows ctx env) := by
  monotonicity_crosses EvalRec.evalCapturePreparedCore
theorem evalCapturePreparedCore_rule : type_of% @evalCapturePreparedCore := @EvalRec.evalCapturePreparedCore_mono

theorem evalCaptureCountedCore {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (rows : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCaptureCountedCore rows ctx env) := by
  monotonicity_crosses EvalRec.evalCaptureCountedCore
theorem evalCaptureCountedCore_rule : type_of% @evalCaptureCountedCore := @EvalRec.evalCaptureCountedCore_mono

theorem evalCaptureValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (rows : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCaptureValue rows ctx env) := by
  monotonicity_crosses EvalRec.evalCaptureValue
theorem evalCaptureValue_rule : type_of% @evalCaptureValue := @EvalRec.evalCaptureValue_mono

theorem evalZeroArgumentDemandOutput {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalZeroArgumentDemandOutput a ctx env) := by
  monotonicity_crosses EvalRec.evalZeroArgumentDemandOutput
theorem evalZeroArgumentDemandOutput_rule : type_of% @evalZeroArgumentDemandOutput := @EvalRec.evalZeroArgumentDemandOutput_mono

theorem evalProgramOutput {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalProgramOutput a ctx env) := by
  monotonicity_crosses EvalRec.evalProgramOutput
theorem evalProgramOutput_rule : type_of% @evalProgramOutput := @EvalRec.evalProgramOutput_mono

theorem evalArgumentValue {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (arg : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalArgumentValue arg ctx env) := by
  monotonicity_crosses EvalRec.evalArgumentValue
theorem evalArgumentValue_rule : type_of% @evalArgumentValue := @EvalRec.evalArgumentValue_mono

theorem evalZeroArgPropertyAccess {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (accessKind : ZeroArgPropertyAccessKind) (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalZeroArgPropertyAccess accessKind owner binding resolvedAlgorithm ctx env) := by
  monotonicity_crosses EvalRec.evalZeroArgPropertyAccess
theorem evalZeroArgPropertyAccess_rule : type_of% @evalZeroArgPropertyAccess := @EvalRec.evalZeroArgPropertyAccess_mono

theorem evalResolvedCallbackCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalResolvedCallbackCall callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalResolvedCallbackCall
theorem evalResolvedCallbackCall_rule : type_of% @evalResolvedCallbackCall := @EvalRec.evalResolvedCallbackCall_mono

theorem evalSequenceCallbackCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalSequenceCallbackCall callee item ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalSequenceCallbackCall
theorem evalSequenceCallbackCall_rule : type_of% @evalSequenceCallbackCall := @EvalRec.evalSequenceCallbackCall_mono

theorem evalSequenceCallbackCallCounted {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (item : CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalSequenceCallbackCallCounted callee item ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalSequenceCallbackCallCounted
theorem evalSequenceCallbackCallCounted_rule : type_of% @evalSequenceCallbackCallCounted := @EvalRec.evalSequenceCallbackCallCounted_mono

theorem applyBuiltin {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).applyBuiltin b args ctx env) := by
  monotonicity_crosses EvalRec.applyBuiltin
theorem applyBuiltin_rule : type_of% @applyBuiltin := @EvalRec.applyBuiltin_mono

theorem applyBuiltinCountedResolved {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).applyBuiltinCountedResolved b args ctx env) := by
  monotonicity_crosses EvalRec.applyBuiltinCountedResolved
theorem applyBuiltinCountedResolved_rule : type_of% @applyBuiltinCountedResolved := @EvalRec.applyBuiltinCountedResolved_mono

theorem evalUserCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalUserCall callee args ctx env) := by
  monotonicity_crosses EvalRec.evalUserCall
theorem evalUserCall_rule : type_of% @evalUserCall := @EvalRec.evalUserCall_mono

theorem evalConditionalCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalConditionalCall callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalConditionalCall
theorem evalConditionalCall_rule : type_of% @evalConditionalCall := @EvalRec.evalConditionalCall_mono

theorem evalResolvedCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) :
    monotone (fun ρ => (recOf ρ).evalResolvedCall callee args ctx env calleeName) := by
  monotonicity_crosses EvalRec.evalResolvedCall
theorem evalResolvedCall_rule : type_of% @evalResolvedCall := @EvalRec.evalResolvedCall_mono

theorem evalCallExpr {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalCallExpr f args ctx env) := by
  monotonicity_crosses EvalRec.evalCallExpr
theorem evalCallExpr_rule : type_of% @evalCallExpr := @EvalRec.evalCallExpr_mono

theorem evalDotCall {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).evalDotCall target name fallback argsOpt ctx env) := by
  monotonicity_crosses EvalRec.evalDotCall
theorem evalDotCall_rule : type_of% @evalDotCall := @EvalRec.evalDotCall_mono

theorem eval {γ : Type} [PartialOrder γ]
    (recOf : γ → EvalRec) (hrec : monotone recOf) (e : Expr) (ctx : EvalCtx) (env : ValEnv) :
    monotone (fun ρ => (recOf ρ).eval e ctx env) := by
  monotonicity_crosses EvalRec.eval
theorem eval_rule : type_of% @eval := @EvalRec.eval_mono

end KatLang.EvalRecAccessorMonotonicity
