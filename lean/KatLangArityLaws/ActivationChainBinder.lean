import KatLangArityLaws.ActivationChainSpecs

open KatLang KatLang.EvaluatorCore KatLang.EvaluatorDialogue KatLang.ActivationChainMinting
  KatLang.ActivationChainDialogues

/-!
# Activation chains: the binder dialogue (ledger E-37, December 2026)

`NeedBinder.bindSources` and `NeedBinder.bindOne` are one mutual recursion over patterns. Their dialogue witness
(`Proofs.KatLang.NeedBinder.bindSources`) is one application of the mutual recursor `NeedPattern.rec_1`, with the
binder capabilities of `EvalRec.bindingChannels` unfolded in place. This module proves the minting contract of
that witness by the same recursion (`bindSources_dm`), and of the clause search over it
(`NeedBinder.chooseBranch`, `chooseBranch_dm`). Only the bodies that bind patterns import it.
-/

namespace KatLang.ActivationChainWalk

open Lean Elab Term Meta in
/-- The first-motive component of the witness a mutual recursor application builds: the sibling recursor at the
    same motives and minor premises, over the witness's own binders. -/
elab "first_motive_component% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let info ← getConstInfo n
  let some v := info.value? | throwError "{n} has no value"
  lambdaTelescope v fun xs body => do
    let b ← whnfCore body
    let .const recName lvls := b.getAppFn | throwError "not a recursor application: {b.getAppFn}"
    let rec0 := recName.getPrefix ++ `rec
    let recInfo ← getConstInfoRec rec0
    let k := recInfo.numParams + recInfo.numMotives + recInfo.numMinors
    mkLambdaFVars xs (mkAppN (mkConst rec0 lvls) (b.getAppArgs.extract 0 k))

/-- The witness of one pattern's binding inside the binder witness. -/
noncomputable def bindOneW (repeated : List Ident) (family : Bool) (p : NeedPattern) :
    ∀ (address : Nat) (bound : NeedBindState),
      Sequential (fun r => NeedBinder.bindOne r.bindingChannels.capabilities p address repeated bound family) :=
  (first_motive_component% Proofs.KatLang.NeedBinder.bindSources) [] [] repeated {} family p

set_option maxHeartbeats 40000000 in
/-- **THE BINDER.** Every request of the binder witness meets its contract: each capability read of a supplied
    cell (a demand, a callable projection, a reference capture, a positions read, a materialization) is asked in
    the world of its entry state, and every cell the binder allocates is minted. By the mutual recursion the
    witness itself is built with: one pattern (`bindOneW`) and a level of patterns. -/
theorem bindSources_dm (repeated : List Ident) (family : Bool) :
    ∀ (ps : List NeedPattern) (sources : List (NeedSource Nat)) (current : NeedBindState) {w : MintWorld}
      {s : EvalState}, MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.NeedBinder.bindSources ps sources repeated current family) s).1 := by
  intro ps
  refine NeedPattern.rec_1
    (motive_1 := fun p => ∀ (address : Nat) (bound : NeedBindState) {w : MintWorld} {s : EvalState}, MInv w s →
      DialogueMinted (fun u x => minted u x) w ((bindOneW repeated family p address bound) s).1)
    (motive_2 := fun ps => ∀ (sources : List (NeedSource Nat)) (current : NeedBindState) {w : MintWorld}
      {s : EvalState}, MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.NeedBinder.bindSources ps sources repeated current family) s).1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ps
  all_goals intros
  all_goals dm_open
  all_goals dm_tac

attribute [dm_spec] bindSources_dm

set_option maxHeartbeats 4000000 in
/-- **BRANCH CHOICE.** `NeedBinder.chooseBranch` over minted branches, given the contract of its activation: every
    binder request meets its contract and the activated result is minted. -/
theorem chooseBranch_dm {β : Type} [Minted β] (cells : List Nat) (name : String)
    (activate : CondBranch → NeedEnv → EvalM β) :
    ∀ (branches : List CondBranch) {w : MintWorld} {s : EvalState},
      (∀ b bindings v, w.Le v → minted v b → MSound v (activate b bindings) (fun u x => minted u x)) →
      minted w branches → MInv w s →
      DialogueMinted (fun u x => minted u x) w
        ((Proofs.KatLang.NeedBinder.chooseBranch cells name activate branches) s).1
  | [], w, s, _, _, hs => by dm_open; dm_tac
  | b :: rest, w, s, hact, hb, hs => by
    have ih := @chooseBranch_dm β _ cells name activate rest
    dm_open; dm_tac

attribute [dm_spec] chooseBranch_dm

/-- Supply the activation contract of `chooseBranch_dm` from the production handoff to the counted reader.
    The world here is the one reached after binding, including any earlier unsuccessful matches. -/
theorem activateBranch_ms {w : MintWorld} {callee : Algorithm} {ctx : EvalCtx}
    (env : ValEnv) (branch : CondBranch) (bindings : NeedEnv)
    (ha : minted w callee) (hc : minted w ctx) (hb : minted w branch) :
    MSound w (needActivateBranch callee ctx env branch bindings) (fun v r => minted v r) :=
  MSound.conseq (selected_branch_request env branch bindings ha hc (branch_body_minted hb))
    (fun _ _ _ h => ⟨h.2.1, h.2.2, fun _ _ => ⟨trivial, trivial⟩⟩)

attribute [ms_spec] activateBranch_ms

end KatLang.ActivationChainWalk
