import KatLangArityLaws.ActivationChainBinder

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Builtins (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 100000000 in
/-- The body of `evalReduceCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalReduceCounted_minted (collection : List CountedResult) (stepAlg : Algorithm) (start : NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalReduceCounted collection stepAlg start ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalReduceCounted collection stepAlg start ctx env) r) w (body (.evalReduceCounted collection stepAlg start ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `evalFilterCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalFilterCounted_minted (start : Nat) (items : List CountedResult) (predicateAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalFilterCounted start items predicateAlg ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalFilterCounted start items predicateAlg ctx env) r) w (body (.evalFilterCounted start items predicateAlg ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `evalMapCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalMapCounted_minted (collection : List CountedResult) (transformAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalMapCounted collection transformAlg ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalMapCounted collection transformAlg ctx env) r) w (body (.evalMapCounted collection transformAlg ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `applyBuiltinCountedSequence`: every request meets its contract, and its result is minted. -/
theorem body_applyBuiltinCountedSequence_minted (b : Builtin) (metadata : SequenceBuiltinMetadata) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.applyBuiltinCountedSequence b metadata args ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.applyBuiltinCountedSequence b metadata args ctx env) r) w (body (.applyBuiltinCountedSequence b metadata args ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `applyBuiltinCounted`: every request meets its contract, and its result is minted. -/
theorem body_applyBuiltinCounted_minted (b : Builtin) (args : List ResolvedArgumentAlgorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.applyBuiltinCounted b args ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.applyBuiltinCounted b args ctx env) r) w (body (.applyBuiltinCounted b args ctx env) s) := by
  dm_tac

end KatLang.ActivationChainWalk
