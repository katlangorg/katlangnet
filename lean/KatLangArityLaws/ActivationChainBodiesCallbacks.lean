import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Callbacks (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `evalConditionalCallbackCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalConditionalCallbackCallCounted_minted (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalConditionalCallbackCallCounted callee args ctx env calleeName)) :
    DialogueMinted (fun v r => CallPostM v (.evalConditionalCallbackCallCounted callee args ctx env calleeName) r) w (body (.evalConditionalCallbackCallCounted callee args ctx env calleeName) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalUserCallbackCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalUserCallbackCallCounted_minted (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalUserCallbackCallCounted callee args ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalUserCallbackCallCounted callee args ctx env) r) w (body (.evalUserCallbackCallCounted callee args ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalResolvedCallbackCallCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalResolvedCallbackCallCounted_minted (callee : Algorithm) (args : List CountedResult) (ctx : EvalCtx) (env : ValEnv) (calleeName : String) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalResolvedCallbackCallCounted callee args ctx env calleeName)) :
    DialogueMinted (fun v r => CallPostM v (.evalResolvedCallbackCallCounted callee args ctx env calleeName) r) w (body (.evalResolvedCallbackCallCounted callee args ctx env calleeName) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `demandSequenceBuiltinCallItemValue`: every request meets its contract, and its result is minted. -/
theorem body_demandSequenceBuiltinCallItemValue_minted (item : CallableCallItem) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.demandSequenceBuiltinCallItemValue item ctx)) :
    DialogueMinted (fun v r => CallPostM v (.demandSequenceBuiltinCallItemValue item ctx) r) w (body (.demandSequenceBuiltinCallItemValue item ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `expectPreparedSequenceBuiltinAlgorithmSuffixArg`: every request meets its contract, and its result is minted. -/
theorem body_expectPreparedSequenceBuiltinAlgorithmSuffixArg_minted (b : Builtin) (descriptors : List SequenceBuiltinSuffixArgDescriptor) (args : List PreparedSequenceBuiltinSuffixArg) (index : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index)) :
    DialogueMinted (fun v r => CallPostM v (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index) r) w (body (.expectPreparedSequenceBuiltinAlgorithmSuffixArg b descriptors args index) s) := by
  dm_tac

end KatLang.ActivationChainWalk
