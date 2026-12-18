import KatLangArityLaws.ActivationChainBodiesResolve
import KatLangArityLaws.ActivationChainBodiesNeeds
import KatLangArityLaws.ActivationChainBodiesSupply
import KatLangArityLaws.ActivationChainBodiesOutput
import KatLangArityLaws.ActivationChainBodiesProperty
import KatLangArityLaws.ActivationChainBodiesCallbacks
import KatLangArityLaws.ActivationChainBodiesSequenceArgs
import KatLangArityLaws.ActivationChainBodiesBuiltins
import KatLangArityLaws.ActivationChainBodiesCalls
import KatLangArityLaws.ActivationChainBodiesDot
import KatLangArityLaws.ActivationChainBodiesExpr

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting

/-!
# Activation chains: the remaining bodies and the production theorems (ledger E-37, December 2026)

`ActivationChainDialogues` reduces the public chase association and the repeat decision to
`DialogueBodyMintedRest`, the dialogue contract of the evaluator bodies outside `dischargedCall`. The modules
`ActivationChainBodies*` prove it body by body, by walking each actual body dialogue (`ActivationChainWalk`).
This module assembles them, and states the two public theorems with no premise left: for every public program
and every root-row input, the wrapper refuses before its first request, or ONE map `outer` covers the declaring
chain of every alias-chase request the run observes (`production_chase_association`), and the nearest
activation decides repeats exactly as the full chain does (`production_chase_repeat`).
-/

namespace KatLang.ActivationChainDialogues

open KatLang.ActivationChainWalk

/-- **THE REMAINING BODIES.** Every evaluator body outside `dischargedCall` meets its dialogue contract. -/
theorem dialogueBodyMintedRest_holds : DialogueBodyMintedRest := by
  intro c w s hd hs hc
  cases c
  case whileLoop => exact body_whileLoop_minted _ _ _ _ _ hs hc
  case resolveAlg => exact body_resolveAlg_minted _ _ hs hc
  case projectNeedWrittenAt => exact body_projectNeedWrittenAt_minted _ _ _ hs hc
  case linkCallable => exact body_linkCallable_minted _ hs hc
  case projectParameterCallable => exact body_projectParameterCallable_minted _ _ hs hc
  case projectNeedWritten => exact body_projectNeedWritten_minted _ _ hs hc
  case projectNeedStructuralMember => exact body_projectNeedStructuralMember_minted _ _ hs hc
  case resolveCalleeAlg => exact body_resolveCalleeAlg_minted _ _ hs hc
  case expectPreparedSequenceBuiltinAlgorithmSuffixArg => exact body_expectPreparedSequenceBuiltinAlgorithmSuffixArg_minted _ _ _ _ hs hc
  case resolveDotReceiver? => exact body_resolveDotReceiverQ_minted _ _ hs hc
  case resolveDotReceiver => exact body_resolveDotReceiver_minted _ _ hs hc
  case demandNeedRecursive => exact body_demandNeedRecursive_minted _ hs hc
  case evalSuppliedAt => exact body_evalSuppliedAt_minted _ _ _ _ hs hc
  case linkValue => exact body_linkValue_minted _ hs hc
  case algorithmOfValue => exact body_algorithmOfValue_minted _ _ _ _ hs hc
  case capturedCallee => exact body_capturedCallee_minted _ hs hc
  case referenceReceiverValue => exact body_referenceReceiverValue_minted _ _ _ _ hs hc
  case algorithmCalleeOf => exact body_algorithmCalleeOf_minted _ _ _ hs hc
  case evalSuppliedCallCounted => exact body_evalSuppliedCallCounted_minted _ _ _ _ _ _ hs hc
  case evalNeedUserSupply => exact body_evalNeedUserSupply_minted _ _ _ _ hs hc
  case evalNeedFamilySupply => exact body_evalNeedFamilySupply_minted _ _ _ _ _ hs hc
  case invokeNeed => exact body_invokeNeed_minted _ hs hc
  case runNeedStepSlots => exact body_runNeedStepSlots_minted _ _ _ _ _ hs hc
  case runNeedWhileRound => exact body_runNeedWhileRound_minted _ _ _ _ _ hs hc
  case evalAlgOutputSlots => exact body_evalAlgOutputSlots_minted _ _ _ hs hc
  case formOutputRow => exact body_formOutputRow_minted _ _ _ hs hc
  case whileVerdictSlots => exact body_whileVerdictSlots_minted _ _ _ hs hc
  case evalOutputRowsPreparedCore => exact body_evalOutputRowsPreparedCore_minted _ _ _ hs hc
  case evalZeroArgumentDemandOutputCounted => exact body_evalZeroArgumentDemandOutputCounted_minted _ _ _ hs hc
  case evalArgumentValueCounted => exact body_evalArgumentValueCounted_minted _ hs hc
  case evalZeroArgPropertyAccessCounted => exact body_evalZeroArgPropertyAccessCounted_minted _ _ _ _ _ _ hs hc
  case evalConditionalCallbackCallCounted => exact body_evalConditionalCallbackCallCounted_minted _ _ _ _ _ hs hc
  case evalUserCallbackCallCounted => exact body_evalUserCallbackCallCounted_minted _ _ _ _ hs hc
  case evalResolvedCallbackCallCounted => exact body_evalResolvedCallbackCallCounted_minted _ _ _ _ _ hs hc
  case demandSequenceBuiltinCallItemValue => exact body_demandSequenceBuiltinCallItemValue_minted _ _ hs hc
  case bindSequenceBuiltinArguments => exact body_bindSequenceBuiltinArguments_minted _ _ _ _ hs hc
  case evalReduceCounted => exact body_evalReduceCounted_minted _ _ _ _ _ hs hc
  case evalFilterCounted => exact body_evalFilterCounted_minted _ _ _ _ _ hs hc
  case evalMapCounted => exact body_evalMapCounted_minted _ _ _ _ hs hc
  case applyBuiltinCountedSequence => exact body_applyBuiltinCountedSequence_minted _ _ _ _ _ hs hc
  case applyBuiltinCounted => exact body_applyBuiltinCounted_minted _ _ _ _ hs hc
  case evalExplicitSequenceValueItems => exact body_evalExplicitSequenceValueItems_minted _ _ _ hs hc
  case evalExplicitSequenceValueRowSlots => exact body_evalExplicitSequenceValueRowSlots_minted _ _ _ hs hc
  case evalExplicitSequenceValueExprSlots => exact body_evalExplicitSequenceValueExprSlots_minted _ _ _ hs hc
  case evalUserCallCounted => exact body_evalUserCallCounted_minted _ _ _ _ hs hc
  case evalConditionalCallCounted => exact body_evalConditionalCallCounted_minted _ _ _ _ _ hs hc
  case evalResolvedCallCounted => exact body_evalResolvedCallCounted_minted _ _ _ _ _ _ hs hc
  case evalCallCountedExpr => exact body_evalCallCountedExpr_minted _ _ _ _ hs hc
  case callLexicalWithReceiverCounted => exact body_callLexicalWithReceiverCounted_minted _ _ _ _ _ _ hs hc
  case rejectDotStringIntrinsicArguments => exact body_rejectDotStringIntrinsicArguments_minted _ _ _ hs hc
  case evalDotStringReceiverValue => exact body_evalDotStringReceiverValue_minted _ _ _ _ hs hc
  case evalDotCallCounted => exact body_evalDotCallCounted_minted _ _ _ _ _ _ hs hc
  case rejectInvokeIntrinsicArguments => exact body_rejectInvokeIntrinsicArguments_minted _ _ _ hs hc
  case invokeCallReferenceValue => exact body_invokeCallReferenceValue_minted _ hs hc
  case argumentViewCells => exact body_argumentViewCells_minted _ hs hc
  case evalArgumentViewBuiltin => exact body_evalArgumentViewBuiltin_minted _ _ hs hc
  case evalSequenceSpreadOperandValue => exact body_evalSequenceSpreadOperandValue_minted _ _ _ hs hc
  case evalRunValue => exact body_evalRunValue_minted _ _ _ hs hc
  case evalSequenceSpreadCounted => exact body_evalSequenceSpreadCounted_minted _ _ _ hs hc
  case evalSupplySpread => exact body_evalSupplySpread_minted _ _ _ hs hc
  case evalListLiteralCounted => exact body_evalListLiteralCounted_minted _ _ _ hs hc
  case evalUnaryCounted => exact body_evalUnaryCounted_minted _ _ _ _ hs hc
  case evalBinaryCounted => exact body_evalBinaryCounted_minted _ _ _ _ _ hs hc
  case evalComparisonCounted => exact body_evalComparisonCounted_minted _ _ _ _ hs hc
  case evalComparisonLinksCounted => exact body_evalComparisonLinksCounted_minted _ _ _ _ _ _ hs hc
  case evalCounted => exact body_evalCounted_minted _ _ _ hs hc
  all_goals simp [dischargedCall] at hd

/-- **EVERY BODY.** The dialogue contract of every evaluator body, with no premise. -/
theorem dialogueBodyMinted_holds : DialogueBodyMinted := dialogueBodyMinted_of_rest dialogueBodyMintedRest_holds

/-- Every evaluator body also preserves minting at its endpoints. -/
theorem bodyMinted_holds : BodyMinted := dialogueBodyMinted_holds.endpoints

/-- Every outcome of the public run from the empty state leaves a described final state. -/
theorem production_minted_from_empty (program : Expr) (rows : RootRowInputs) :
    ∃ w, MInv w ((runResultM program rows).runState EvalState.empty).2 :=
  public_minted_from_empty bodyMinted_holds program rows

/-- **ONE ASSOCIATION PER RUN (E-37).** For every public program and every root-row input, from the empty
    state: the wrapper refuses before its first request, or the run is its prepared root request, a completed
    production root has a finite history with its outcome and final state, and ONE map `outer` covers the
    declaring chain of every observed alias-chase request, in every chase mode, at every fuel, nested requests
    and observations before an incomplete result included. -/
theorem production_chase_association (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result) (outer : Nat → List (Option Nat)),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      (ProductionCompletes (evalUnbounded root) EvalState.empty → ∃ n,
        (history (fun _ _ => false) n root EvalState.empty).answer =
          (evalUnbounded root).runState EvalState.empty) ∧
      ∀ fc pr a ctx keys last s,
        ObservedAt root EvalState.empty (.resolveAliasChase fc pr a ctx keys last) s → MintedChain outer a.parent :=
  public_chase_association_of_rest dialogueBodyMintedRest_holds program rows

/-- **THE SAME REPEAT DECISION (E-37).** For every public program and every root-row input: the wrapper refuses
    before its first request, or for the algorithms the run supplies to its alias-chase requests, membership of
    the full-chain component among earlier ones is membership of the nearest-activation component. -/
theorem production_chase_repeat (program : Expr) (rows : RootRowInputs) :
    (∃ err : Error, ∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
      (.error err, EvalState.empty)) ∨
    ∃ (root : EvalCall) (k : root.Ret → EvalM Result),
      (∀ rec, (PublicRunBridge.runResultWith rec program rows).runState EvalState.empty =
        (rec root >>= k).runState EvalState.empty) ∧
      ∀ a (past : List Algorithm), ObservedChaseAlgorithm root a → (∀ b ∈ past, ObservedChaseAlgorithm root b) →
        (chainComponent a ∈ past.map chainComponent ↔ nearestComponent a ∈ past.map nearestComponent) :=
  public_chase_repeat_of_rest dialogueBodyMintedRest_holds program rows

/-- info: 'KatLang.ActivationChainDialogues.production_minted_from_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms production_minted_from_empty

/-- info: 'KatLang.ActivationChainDialogues.production_chase_association' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms production_chase_association

/-- info: 'KatLang.ActivationChainDialogues.production_chase_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms production_chase_repeat

end KatLang.ActivationChainDialogues
