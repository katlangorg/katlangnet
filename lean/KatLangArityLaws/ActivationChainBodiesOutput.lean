import KatLangArityLaws.ActivationChainBinder

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Output (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `evalAlgOutputSlots`: every request meets its contract, and its result is minted. -/
theorem body_evalAlgOutputSlots_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalAlgOutputSlots a ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalAlgOutputSlots a ctx env) r) w (body (.evalAlgOutputSlots a ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `formOutputRow`: every request meets its contract, and its result is minted. -/
theorem body_formOutputRow_minted (ctx : EvalCtx) (env : ValEnv) (e : Expr) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.formOutputRow ctx env e)) :
    DialogueMinted (fun v r => CallPostM v (.formOutputRow ctx env e) r) w (body (.formOutputRow ctx env e) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `whileVerdictSlots`: every request meets its contract, and its result is minted. -/
theorem body_whileVerdictSlots_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.whileVerdictSlots a ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.whileVerdictSlots a ctx env) r) w (body (.whileVerdictSlots a ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalOutputRowsPreparedCore`: every request meets its contract, and its result is minted. -/
theorem body_evalOutputRowsPreparedCore_minted (rows : OutputBundle) (rowCtx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalOutputRowsPreparedCore rows rowCtx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalOutputRowsPreparedCore rows rowCtx env) r) w (body (.evalOutputRowsPreparedCore rows rowCtx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalZeroArgumentDemandOutputCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalZeroArgumentDemandOutputCounted_minted (a : Algorithm) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalZeroArgumentDemandOutputCounted a ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalZeroArgumentDemandOutputCounted a ctx env) r) w (body (.evalZeroArgumentDemandOutputCounted a ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalArgumentValueCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalArgumentValueCounted_minted (arg : ResolvedArgumentAlgorithm) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.evalArgumentValueCounted arg)) :
    DialogueMinted (fun v r => CallPostM v (.evalArgumentValueCounted arg) r) w (body (.evalArgumentValueCounted arg) s) := by
  dm_tac

end KatLang.ActivationChainWalk
