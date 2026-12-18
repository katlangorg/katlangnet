import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Needs (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `demandNeedRecursive`: every request meets its contract, and its result is minted. -/
theorem body_demandNeedRecursive_minted (address : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.demandNeedRecursive address)) :
    DialogueMinted (fun v r => CallPostM v (.demandNeedRecursive address) r) w (body (.demandNeedRecursive address) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalSuppliedAt`: every request meets its contract, and its result is minted. -/
theorem body_evalSuppliedAt_minted (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalSuppliedAt address e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalSuppliedAt address e ctx env) r) w (body (.evalSuppliedAt address e ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `linkValue`: every request meets its contract, and its result is minted. -/
theorem body_linkValue_minted (address : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.linkValue address)) :
    DialogueMinted (fun v r => CallPostM v (.linkValue address) r) w (body (.linkValue address) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `algorithmOfValue`: every request meets its contract, and its result is minted. -/
theorem body_algorithmOfValue_minted (val : Result) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.algorithmOfValue val argsOpt ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.algorithmOfValue val argsOpt ctx env) r) w (body (.algorithmOfValue val argsOpt ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `capturedCallee`: every request meets its contract, and its result is minted. -/
theorem body_capturedCallee_minted (callee : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.capturedCallee callee)) :
    DialogueMinted (fun v r => CallPostM v (.capturedCallee callee) r) w (body (.capturedCallee callee) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `referenceReceiverValue`: every request meets its contract, and its result is minted. -/
theorem body_referenceReceiverValue_minted (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.referenceReceiverValue target targetAlg ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.referenceReceiverValue target targetAlg ctx env) r) w (body (.referenceReceiverValue target targetAlg ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `algorithmCalleeOf`: every request meets its contract, and its result is minted. -/
theorem body_algorithmCalleeOf_minted (receiver : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.algorithmCalleeOf receiver ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.algorithmCalleeOf receiver ctx env) r) w (body (.algorithmCalleeOf receiver ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalSuppliedCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalSuppliedCallCounted_minted (origin : CalleeOrigin) (callee : Algorithm) (cells : List NeedSupply.Sourced) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalSuppliedCallCounted origin callee cells ctx env calleeName)) :
    DialogueMinted (fun v r => CallPostM v (.evalSuppliedCallCounted origin callee cells ctx env calleeName) r) w (body (.evalSuppliedCallCounted origin callee cells ctx env calleeName) s) := by
  dm_tac

end KatLang.ActivationChainWalk
