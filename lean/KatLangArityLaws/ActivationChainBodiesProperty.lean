import KatLangArityLaws.ActivationChainViewTargets

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Property (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 100000000 in
/-- The body of `evalZeroArgPropertyAccessCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalZeroArgPropertyAccessCounted_minted (owner : Algorithm) (binding : PropDef) (resolvedAlgorithm : Algorithm) (ctx : EvalCtx) (env : ValEnv) (request : ZeroArgPropertyRequest) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalZeroArgPropertyAccessCounted owner binding resolvedAlgorithm ctx env request)) :
    DialogueMinted (fun v r => CallPostM v (.evalZeroArgPropertyAccessCounted owner binding resolvedAlgorithm ctx env request) r) w (body (.evalZeroArgPropertyAccessCounted owner binding resolvedAlgorithm ctx env request) s) := by
  dm_tac <;> exact viewTargets_minted

end KatLang.ActivationChainWalk
