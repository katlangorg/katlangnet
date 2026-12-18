import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Expr (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `evalSequenceSpreadOperandValue`: every request meets its contract, and its result is minted. -/
theorem body_evalSequenceSpreadOperandValue_minted (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalSequenceSpreadOperandValue e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalSequenceSpreadOperandValue e ctx env) r) w (body (.evalSequenceSpreadOperandValue e ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalRunValue`: every request meets its contract, and its result is minted. -/
theorem body_evalRunValue_minted (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalRunValue e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalRunValue e ctx env) r) w (body (.evalRunValue e ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalSequenceSpreadCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalSequenceSpreadCounted_minted (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalSequenceSpreadCounted e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalSequenceSpreadCounted e ctx env) r) w (body (.evalSequenceSpreadCounted e ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalSupplySpread`: every request meets its contract, and its result is minted. -/
theorem body_evalSupplySpread_minted (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalSupplySpread e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalSupplySpread e ctx env) r) w (body (.evalSupplySpread e ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalListLiteralCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalListLiteralCounted_minted (elements : List Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalListLiteralCounted elements ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalListLiteralCounted elements ctx env) r) w (body (.evalListLiteralCounted elements ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalUnaryCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalUnaryCounted_minted (op : UnaryOp) (operand : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalUnaryCounted op operand ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalUnaryCounted op operand ctx env) r) w (body (.evalUnaryCounted op operand ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalBinaryCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalBinaryCounted_minted (op : BinaryOp) (a b : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalBinaryCounted op a b ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalBinaryCounted op a b ctx env) r) w (body (.evalBinaryCounted op a b ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalComparisonCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalComparisonCounted_minted (first : Expr) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalComparisonCounted first links ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalComparisonCounted first links ctx env) r) w (body (.evalComparisonCounted first links ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalComparisonLinksCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalComparisonLinksCounted_minted (previousExpr : Expr) (previous : Result) (holds : Bool) (links : List ComparisonLink) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalComparisonLinksCounted previousExpr previous holds links ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalComparisonLinksCounted previousExpr previous holds links ctx env) r) w (body (.evalComparisonLinksCounted previousExpr previous holds links ctx env) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `evalCounted`: every request meets its contract, and its result is minted. -/
theorem body_evalCounted_minted (e : Expr) (ctx : EvalCtx) (env : ValEnv) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.evalCounted e ctx env)) :
    DialogueMinted (fun v r => CallPostM v (.evalCounted e ctx env) r) w (body (.evalCounted e ctx env) s) := by
  dm_tac

end KatLang.ActivationChainWalk
