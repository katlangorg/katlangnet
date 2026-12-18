import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Calls (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `evalExplicitSequenceValueItems`: every request meets its contract, and its result is minted. -/
theorem body_evalExplicitSequenceValueItems_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalExplicitSequenceValueItems a ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalExplicitSequenceValueItems a ctx env) r) w (body (.evalExplicitSequenceValueItems a ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalExplicitSequenceValueRowSlots`: every request meets its contract, and its result is minted. -/
theorem body_evalExplicitSequenceValueRowSlots_minted (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalExplicitSequenceValueRowSlots rows rowCtx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalExplicitSequenceValueRowSlots rows rowCtx env) r) w (body (.evalExplicitSequenceValueRowSlots rows rowCtx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalExplicitSequenceValueExprSlots`: every request meets its contract, and its result is minted. -/
theorem body_evalExplicitSequenceValueExprSlots_minted (expr : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalExplicitSequenceValueExprSlots expr ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalExplicitSequenceValueExprSlots expr ctx env) r) w (body (.evalExplicitSequenceValueExprSlots expr ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalUserCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalUserCallCounted_minted (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalUserCallCounted callee args ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalUserCallCounted callee args ctx env) r) w (body (.evalUserCallCounted callee args ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalConditionalCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalConditionalCallCounted_minted (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalConditionalCallCounted callee args ctx env calleeName)) :
    DialogueMinted (fun v r => CallPostM v (.evalConditionalCallCounted callee args ctx env calleeName) r) w (body (.evalConditionalCallCounted callee args ctx env calleeName) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalResolvedCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalResolvedCallCounted_minted (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) (origin : CalleeOrigin) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalResolvedCallCounted callee args ctx env calleeName origin)) :
    DialogueMinted (fun v r => CallPostM v (.evalResolvedCallCounted callee args ctx env calleeName origin) r) w (body (.evalResolvedCallCounted callee args ctx env calleeName origin) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalCallCountedExpr`: every request meets its contract, and its result is minted. -/
theorem body_evalCallCountedExpr_minted (f : Expr) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalCallCountedExpr f args ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalCallCountedExpr f args ctx env) r) w (body (.evalCallCountedExpr f args ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `callLexicalWithReceiverCounted`: every request meets its contract, and its result is minted. -/
theorem body_callLexicalWithReceiverCounted_minted (name : Ident) (receiver : Expr) (fallback : Expr) (extraArgs : Option OutputBundle) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env) r) w (body (.callLexicalWithReceiverCounted name receiver fallback extraArgs ctx env) s) := by
  dm_tac

end KatLang.ActivationChainWalk
