import KatLangArityLaws.HeapInsertionConsumerBodies

/-!
# A conditional call under heap insertion (ledger E-18.11)

The E-37 walk (`ActivationChainWalk.body_evalConditionalCallCounted_minted`) checks each
request of one dialogue. Its `form_dm` proves that the supply is minted. Already at the
projection to addresses that leaves a gap: `Minted Nat` is scope-free, so it cannot tell
us that the other run returns the image of this list, in order, at the embedded state.
For a computed spread the same gap occurs earlier, at the answer to `evalSupplySpread`.

Use the consumer's two-run formation proof and the binder's sequencing law instead.
The last two lemmas expose actual request boundaries of the dialogue that E-37 walks.
-/

namespace KatLang.HeapInsertionConditionalCall

open KatLang.HeapInsertion
open KatLang.HeapInsertionBinderExits (Sim Answers answers_of sim_pure_eq)
open KatLang.HeapInsertionConsumerBodies (WriteClosed writeClosed_framed sim_form_at)
open KatLang.HeapInsertionInvariant (Framed)
open KatLang.HeapInsertionPendingStages (BodyInsertedAt)
open KatLang.EvaluatorDialogue (Answer Dialogue body)

/-- Projection forgets only the written sources. The consumer proof handles transport,
    allocation, both kinds of spread reply and the state at each intervening request. -/
theorem sim_addresses {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
    (hp : ι.plan < ι.base) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv)
    (hspread : ∀ e, Expr.sequenceSpread e ∈ args → Q (.evalSupplySpread (.sequenceSpread e) ctx env)) :
    Sim P ι (List.map ι.site.addr)
      (NeedSupply.addresses recp.evalSupplySpread (shiftCtx ι.site ctx) (shiftValEnv ι.site env) args)
      (NeedSupply.addresses reco.evalSupplySpread ctx env args) := by
  unfold NeedSupply.addresses
  refine (sim_form_at ι hans hw hb hp ctx env args hspread).bind (fun cells => sim_pure_eq ι ?_)
  simp only [shiftSourced, List.map_map]
  rfl

/-- At the final request `shiftCall` takes exactly the projected addresses, and
    `shiftRet` for both calls is `shiftCounted`. A failed supply never asks the family.
    `Sim` also gives preservation of `P` on completed exits, including errors. -/
theorem sim_conditionalCall {Q : EvalCall → Prop} {P : EvalState → Prop} (ι : Insertion) {recp reco : EvalRec}
    (hans : Answers Q P ι recp reco) (hw : WriteClosed P) (hb : ∀ s, P s → ι.base ≤ s.needs.size)
    (hp : ι.plan < ι.base) (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (hspread : ∀ e, Expr.sequenceSpread e ∈ args → Q (.evalSupplySpread (.sequenceSpread e) ctx env))
    (hfamily : ∀ cells, Q (.evalNeedFamilySupply callee cells ctx env name)) :
    Sim P ι (shiftCounted ι.site)
      (EvalBody.evalConditionalCallCounted recp callee args (shiftCtx ι.site ctx) (shiftValEnv ι.site env) name)
      (EvalBody.evalConditionalCallCounted reco callee args ctx env name) := by
  unfold EvalBody.evalConditionalCallCounted
  exact (sim_addresses ι hans hw hb hp args ctx env hspread).bind (fun cells => hans _ (hfamily cells))

/-- The conditional-call fragment of `PlanAlgorithmBridge.BodyInserted` on every state of
    `P`. The two recursive premises of `BodyInsertedAt` give `Answers` on `Q`. The domain
    covers the written spreads (conservatively including known slices) and family requests
    with arbitrary address lists for this one callee, caller, environment and name. -/
theorem conditional_bodyInsertedAt (Q : EvalCall → Prop) (P : EvalState → Prop) (base count plan : Nat)
    (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (hspread : ∀ e, Expr.sequenceSpread e ∈ args → Q (.evalSupplySpread (.sequenceSpread e) ctx env))
    (hfamily : ∀ cells, Q (.evalNeedFamilySupply callee cells ctx env name))
    (hw : WriteClosed P) (hframe : ∀ s, P s → Frame base plan s) :
    BodyInsertedAt Q P base count plan (.evalConditionalCallCounted callee args ctx env name) (fun _ _ => True) := by
  intro ι hbase _ hplan recp reco hkeep hrec s hs
  subst hbase hplan
  exact (sim_conditionalCall ι (answers_of hkeep hrec) hw (fun t ht => (hframe t ht).2.1)
    (hframe s hs.1).1 callee args ctx env name hspread hfamily).1 s hs.1

/-- The insertion invariant supplies the frame and write closure. Recursive preservation
    and simulation at the two request families still have to be supplied. -/
theorem conditional_bodyInsertedAt_framed (Q : EvalCall → Prop) (base count plan : Nat)
    (callee : Algorithm) (args : OutputBundle) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (hspread : ∀ e, Expr.sequenceSpread e ∈ args → Q (.evalSupplySpread (.sequenceSpread e) ctx env))
    (hfamily : ∀ cells, Q (.evalNeedFamilySupply callee cells ctx env name)) :
    BodyInsertedAt Q (Framed base plan) base count plan
      (.evalConditionalCallCounted callee args ctx env name) (fun _ _ => True) :=
  conditional_bodyInsertedAt Q _ base count plan callee args ctx env name hspread hfamily
    (writeClosed_framed base plan) (fun _ hs => hs.frame)

/-- The two dialogues below at the insertion invariant. Only the second fragment
    requires the spread request in the domain, and just for the written slot. -/
theorem number_and_spread_bodyInsertedAt (Q : EvalCall → Prop) (base count plan : Nat)
    (callee : Algorithm) (n : Int) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (hfamily : ∀ cells, Q (.evalNeedFamilySupply callee cells ctx env name)) :
    BodyInsertedAt Q (Framed base plan) base count plan
      (.evalConditionalCallCounted callee [.num n] ctx env name) (fun _ _ => True) ∧
    (Q (.evalSupplySpread (.sequenceSpread (.num n)) ctx env) →
      BodyInsertedAt Q (Framed base plan) base count plan
        (.evalConditionalCallCounted callee [.sequenceSpread (.num n)] ctx env name) (fun _ _ => True)) := by
  constructor
  · exact conditional_bodyInsertedAt_framed Q base count plan callee _ ctx env name (by simp) hfamily
  · intro hs
    exact conditional_bodyInsertedAt_framed Q base count plan callee _ ctx env name (by simpa using hs) hfamily

/-- An ordinary slot needs no spread answer. The first request already sees the fresh
    cell. On the other side its address is shifted by `HeapInsertionPendingStages.embed_size`. -/
theorem number_dialogue (callee : Algorithm) (n : Int) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (s : EvalState) :
    body (.evalConditionalCallCounted callee [.num n] ctx env name) s =
      .ask (.evalNeedFamilySupply callee [s.needs.size] ctx env name)
        { s with needs := s.needs.push { suspension := .expression (.num n) ctx env } } Dialogue.done := rfl

/-- A computed spread really asks the evaluator. An item allocates at the *reply* heap
    size, transported cells keep their addresses, and failure stops at the reply state.
    These equations describe the continuation for possible answers, without assuming
    that a numeric operand in production can return all of them. -/
theorem spread_dialogue (callee : Algorithm) (n : Int) (ctx : EvalCtx) (env : ValEnv) (name : String)
    (s : EvalState) :
    ∃ k : Answer SpreadSupply → Dialogue CountedResult,
      body (.evalConditionalCallCounted callee [.sequenceSpread (.num n)] ctx env name) s =
        .ask (.evalSupplySpread (.sequenceSpread (.num n)) ctx env) s k ∧
      (∀ v t, k (.ok (.items [v]), t) =
        .ask (.evalNeedFamilySupply callee [t.needs.size] ctx env name)
          { t with needs := t.needs.push { suspension := .ready (v, v.valueCount) } } Dialogue.done) ∧
      (∀ a b t, k (.ok (.cells [(a, none), (b, none)]), t) =
        .ask (.evalNeedFamilySupply callee [a, b] ctx env name) t Dialogue.done) ∧
      (∀ err t, k (.error err, t) = .done (.error err, t)) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> intros <;> rfl

end KatLang.HeapInsertionConditionalCall
