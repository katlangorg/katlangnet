import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Dot (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 100000000 in
/-- The body of `rejectDotStringIntrinsicArguments`: every request meets its contract, and its result is minted. -/
theorem body_rejectDotStringIntrinsicArguments_minted (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.rejectDotStringIntrinsicArguments argsOpt ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.rejectDotStringIntrinsicArguments argsOpt ctx env) r) w (body (.rejectDotStringIntrinsicArguments argsOpt ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `evalDotStringReceiverValue`: every request meets its contract, and its result is minted. -/
theorem body_evalDotStringReceiverValue_minted (target : Expr) (targetAlg : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalDotStringReceiverValue target targetAlg ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalDotStringReceiverValue target targetAlg ctx env) r) w (body (.evalDotStringReceiverValue target targetAlg ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `evalDotCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalDotCallCounted_minted (target : Expr) (name : Ident) (fallback : Expr) (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalDotCallCounted target name fallback argsOpt ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalDotCallCounted target name fallback argsOpt ctx env) r) w (body (.evalDotCallCounted target name fallback argsOpt ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `rejectInvokeIntrinsicArguments`: every request meets its contract, and its result is minted. -/
theorem body_rejectInvokeIntrinsicArguments_minted (argsOpt : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.rejectInvokeIntrinsicArguments argsOpt ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.rejectInvokeIntrinsicArguments argsOpt ctx env) r) w (body (.rejectInvokeIntrinsicArguments argsOpt ctx env) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `invokeCallReferenceValue`: every request meets its contract, and its result is minted. -/
theorem body_invokeCallReferenceValue_minted (val : Result) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.invokeCallReferenceValue val)) :
    DialogueMinted (fun v r => CallPostM v (.invokeCallReferenceValue val) r) w (body (.invokeCallReferenceValue val) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `argumentViewCells`: every request meets its contract, and its result is minted. -/
theorem body_argumentViewCells_minted (a : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.argumentViewCells a)) :
    DialogueMinted (fun v r => CallPostM v (.argumentViewCells a) r) w (body (.argumentViewCells a) s) := by
  dm_tac

set_option maxHeartbeats 100000000 in
/-- The body of `evalArgumentViewBuiltin`: every request meets its contract, and its result is minted. -/
theorem body_evalArgumentViewBuiltin_minted (b : Builtin) (a : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.evalArgumentViewBuiltin b a)) :
    DialogueMinted (fun v r => CallPostM v (.evalArgumentViewBuiltin b a) r) w (body (.evalArgumentViewBuiltin b a) s) := by
  dm_tac

end KatLang.ActivationChainWalk
