import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: evaluator bodies Resolve (ledger E-37, December 2026)

Each theorem walks the actual dialogue of one evaluator body (`EvaluatorDialogue.body`) against the minting
contract with `dm_tac` (`ActivationChainWalk`). `ActivationChainRest` assembles them into
`DialogueBodyMintedRest`.
-/

namespace KatLang.ActivationChainWalk

set_option maxHeartbeats 40000000 in
/-- The body of `resolveAlg`: every request meets its contract, and its result is minted. -/
theorem body_resolveAlg_minted (e : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveAlg e ctx)) :
    DialogueMinted (fun v r => CallPostM v (.resolveAlg e ctx) r) w (body (.resolveAlg e ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `projectNeedWrittenAt`: every request meets its contract, and its result is minted. -/
theorem body_projectNeedWrittenAt_minted (address : Nat) (source : Expr) (caller : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.projectNeedWrittenAt address source caller)) :
    DialogueMinted (fun v r => CallPostM v (.projectNeedWrittenAt address source caller) r) w (body (.projectNeedWrittenAt address source caller) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `linkCallable`: every request meets its contract, and its result is minted. -/
theorem body_linkCallable_minted (address : Nat) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.linkCallable address)) :
    DialogueMinted (fun v r => CallPostM v (.linkCallable address) r) w (body (.linkCallable address) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `projectParameterCallable`: every request meets its contract, and its result is minted. -/
theorem body_projectParameterCallable_minted (x : Ident) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (_hc : CallPreM w (.projectParameterCallable x ctx)) :
    DialogueMinted (fun v r => CallPostM v (.projectParameterCallable x ctx) r) w (body (.projectParameterCallable x ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `projectNeedWritten`: every request meets its contract, and its result is minted. -/
theorem body_projectNeedWritten_minted (source : Expr) (caller : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.projectNeedWritten source caller)) :
    DialogueMinted (fun v r => CallPostM v (.projectNeedWritten source caller) r) w (body (.projectNeedWritten source caller) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `projectNeedStructuralMember`: every request meets its contract, and its result is minted. -/
theorem body_projectNeedStructuralMember_minted (source : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.projectNeedStructuralMember source ctx)) :
    DialogueMinted (fun v r => CallPostM v (.projectNeedStructuralMember source ctx) r) w (body (.projectNeedStructuralMember source ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `resolveCalleeAlg`: every request meets its contract, and its result is minted. -/
theorem body_resolveCalleeAlg_minted (f : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveCalleeAlg f ctx)) :
    DialogueMinted (fun v r => CallPostM v (.resolveCalleeAlg f ctx) r) w (body (.resolveCalleeAlg f ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `resolveDotReceiver?`: every request meets its contract, and its result is minted. -/
theorem body_resolveDotReceiverQ_minted (e : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveDotReceiver? e ctx)) :
    DialogueMinted (fun v r => CallPostM v (.resolveDotReceiver? e ctx) r) w (body (.resolveDotReceiver? e ctx) s) := by
  dm_tac

set_option maxHeartbeats 40000000 in
/-- The body of `resolveDotReceiver`: every request meets its contract, and its result is minted. -/
theorem body_resolveDotReceiver_minted (e : Expr) (ctx : EvalCtx) {w : MintWorld} {s : EvalState} (hs : MInv w s)
    (hc : CallPreM w (.resolveDotReceiver e ctx)) :
    DialogueMinted (fun v r => CallPostM v (.resolveDotReceiver e ctx) r) w (body (.resolveDotReceiver e ctx) s) := by
  dm_tac

end KatLang.ActivationChainWalk
