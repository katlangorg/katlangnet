import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies SequenceArgs (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 100000000 in
/-- The body of `bindSequenceBuiltinArguments`: every request meets its contract, and its result is minted. -/
theorem body_bindSequenceBuiltinArguments_minted (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.bindSequenceBuiltinArguments b metadata args ctx)) :
    DialogueMinted (fun v r => CallPostM v (.bindSequenceBuiltinArguments b metadata args ctx) r) w (body (.bindSequenceBuiltinArguments b metadata args ctx) s) := by
  dm_tac

end KatLang.ActivationChainWalk
