import KatLangArityLaws.ActivationChainViewTargets

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Supply (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `evalNeedUserSupply`: every request meets its contract, and its result is minted. -/
theorem body_evalNeedUserSupply_minted (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalNeedUserSupply callee cells ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalNeedUserSupply callee cells ctx env) r) w (body (.evalNeedUserSupply callee cells ctx env) s) := by
  dm_tac <;> exact viewTargets_minted

set_option maxHeartbeats 40000000 in
/-- The body of `evalNeedFamilySupply`: every request meets its contract, and its result is minted. -/
theorem body_evalNeedFamilySupply_minted (callee : Algorithm) (cells : List Nat) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalNeedFamilySupply callee cells ctx env calleeName)) :
    DialogueMinted (fun v r => CallPostM v (.evalNeedFamilySupply callee cells ctx env calleeName) r) w (body (.evalNeedFamilySupply callee cells ctx env calleeName) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `invokeNeed`: every request meets its contract, and its result is minted. -/
theorem body_invokeNeed_minted (arg : ResolvedArgumentAlgorithm) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.invokeNeed arg)) :
    DialogueMinted (fun v r => CallPostM v (.invokeNeed arg) r) w (body (.invokeNeed arg) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `runNeedStepSlots`: every request meets its contract, and its result is minted. -/
theorem body_runNeedStepSlots_minted (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.runNeedStepSlots step ctx env cells stepName)) :
    DialogueMinted (fun v r => CallPostM v (.runNeedStepSlots step ctx env cells stepName) r) w (body (.runNeedStepSlots step ctx env cells stepName) s) := by
  dm_tac <;> exact viewTargets_minted

set_option maxHeartbeats 40000000 in
/-- The body of `runNeedWhileRound`: every request meets its contract, and its result is minted. -/
theorem body_runNeedWhileRound_minted (step : Algorithm) (ctx : EvalCtx) (env : ValEnv) (cells : List NeedSupply.Sourced) (stepName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.runNeedWhileRound step ctx env cells stepName)) :
    DialogueMinted (fun v r => CallPostM v (.runNeedWhileRound step ctx env cells stepName) r) w (body (.runNeedWhileRound step ctx env cells stepName) s) := by
  dm_tac <;> exact viewTargets_minted

set_option maxHeartbeats 40000000 in
/-- The body of `whileLoop`: every request meets its contract, and its result is minted. -/
theorem body_whileLoop_minted (step : ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) (stepName : String) (cells : List NeedSupply.Sourced) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.whileLoop step ctx env stepName cells)) :
    DialogueMinted (fun v r => CallPostM v (.whileLoop step ctx env stepName cells) r) w (body (.whileLoop step ctx env stepName cells) s) := by
  dm_tac

end KatLang.ActivationChainWalk
