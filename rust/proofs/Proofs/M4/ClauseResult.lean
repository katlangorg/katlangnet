import Proofs.M4.ClauseJoin

/-! Composition for the actual source and host clause entries. The
request is determined by the recorded ingress and the first matching
pending body. A prior refusal must really have been a refusal. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

theorem pending {a : Analysis} {body} {r : materialization.Request} (found : request a body = some r) :
    r.item ∈ a.modules.deferred.val ∧ r.item.body = body := by
  unfold request at found
  split at found
  case isFalse => contradiction
  cases level : a.scopes.levels.val[body.val]? with
  | none => simp [level] at found
  | some l =>
    simp only [level] at found
    split at found
    · contradiction
    cases atSite : l.ingress with
    | none => simp [atSite] at found
    | some k =>
      cases k <;> simp only [atSite] at found <;> try contradiction
      unfold find at found
      obtain ⟨item,hit,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem selected {a} {r : materialization.Request} {table b} (valid : r.item.refused ≠ some .Admitted)
    (call : materialization.select a r table = .ok b) :
    Decision a.document r.item.body b := by
  rw [materialization.select] at call
  obtain ⟨first,start,call⟩ := returned call
  have orig := started start
  cases refused : r.item.refused with
  | some v =>
    simp only [refused] at call
    cases Result.ok_injective call
    exact ⟨orig.2.1,orig.1,fun _ => rfl,fun eq => (valid (refused.trans eq)).elim⟩
  | none =>
    simp only [refused] at call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨doc,site,fresh⟩ := Route.limits_context call
      exact Origin.stopped ⟨doc.trans orig.1,site.trans orig.2.1,fresh.trans orig.2.2⟩
    obtain ⟨attempt,_,call⟩ := returned call
    obtain ⟨⟨item,second⟩,copy,call⟩ := returned call
    obtain ⟨third,load,call⟩ := returned call
    have haveBody := loaded (copied orig copy) load
    obtain ⟨stage,prepare,call⟩ := returned call
    have retained : Origin a.document r.item.body stage := by
      split_ifs at prepare <;> first
        | exact compiled haveBody prepare
        | cases Result.ok_injective prepare; exact haveBody
    obtain ⟨ready,gate,call⟩ := returned call
    obtain ⟨⟨checked,_⟩,publish,call⟩ := returned call
    have decision : Decision a.document r.item.body checked := by
      cases ready with
      | false =>
        obtain ⟨_,_,publish⟩ := returned publish
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective publish)
        exact Origin.stopped retained
      | true =>
        obtain ⟨_,judge,publish⟩ := returned publish
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective publish)
        refine judged ?_ ?_ rfl judge
        · exact retained
        exact (Route.decided stage).mp gate
    obtain ⟨⟨reported,passed⟩,matched,call⟩ := returned call
    have status : reported = checked.admission ∧ (passed = true ↔ checked.admission = some .Admitted) := by
      cases v : checked.admission with
      | none =>
        simp only [v] at matched
        cases Result.ok_injective matched
        simp
      | some code =>
        cases code <;> simp only [v,bind_ok] at matched <;> cases Result.ok_injective matched <;> simp
    have eq : {checked with admission := reported} = checked := by rw [status.1]
    cases passed with
    | false =>
      simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,eq] at call
      exact withdrawn decision (fun yes => Bool.false_ne_true (status.2.mpr yes)) call
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,eq] at call
      cases Result.ok_injective call
      exact decision

/-- No hypothesis about the input tables, graph or host copies. -/
theorem unrequested (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs)
    (miss : request a body = none) : Completion.SelectedBody a body table := by
  refine ⟨none,(invalid a body table miss none).1,by simp [miss],by simp,?_⟩
  intro changes host _
  exact (invalid a body table miss (some host)).2

/-- Only the case where both the host and the newly selected source
were actually admitted can require a new comparison. -/
def Progress (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs) : Prop :=
  ∀ r, request a body = some r →
    ∃ b, materialization.select a r table = .ok b ∧
      (b.admission = some .Admitted → ∀ changes host, admission.joining.submit a changes = .ok host →
        host.result = .Admitted → ∃ after, admission.joining.Submitted.join host b body r.«import» = .ok after)

theorem required {a body table} (complete : Completion.SelectedBody a body table) :
    Progress a body table := by
  intro r found
  obtain ⟨answer,call,_,_,pairedCall⟩ := complete
  rw [plain,found] at call
  obtain ⟨b,step,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨b,step,?_⟩
  intro _ changes host submit admitted
  have pair := pairedCall changes host submit
  rw [found,admitted] at pair
  obtain ⟨after,join,_⟩ := pair
  exact ⟨after,join⟩

theorem sufficient {a : Analysis} {body table}
    (valid : ∀ x ∈ a.modules.deferred.val, x.body = body → x.refused ≠ some .Admitted)
    (progress : Progress a body table) : Completion.SelectedBody a body table := by
  cases found : request a body with
  | none => exact unrequested a body table found
  | some r =>
    obtain ⟨mem,addr⟩ := pending found
    obtain ⟨b,step,joins⟩ := progress r found
    have result : Decision a.document body b := by
      rw [←addr]
      exact selected (valid _ mem addr) step
    have call : materialization.select_clause a body table = .ok (some b) := by
      simp only [plain,found,step,bind_ok]
    refine ⟨some b,call,by simp [found],?_,?_⟩
    · intro other same
      cases Option.some.inj same
      refine ⟨result.clause,result.document,result.published,?_⟩
      intro admitted
      obtain ⟨⟨_,certain,clear,structural,paid,rewritten,exposed⟩,removed⟩ := result.admitted admitted
      exact ⟨exposed,rewritten,paid,clear,structural,certain,removed⟩
    intro changes host submit
    rw [found]
    by_cases admitted : host.result = .Admitted
    · rw [admitted]
      by_cases accept : b.admission = some .Admitted
      · obtain ⟨after,join⟩ := joins accept changes host submit admitted
        exact ⟨after,join,by simp only [paired a body table host admitted,found,step,bind_ok,join],
          fun no => (no accept).elim⟩
      have stable := unchanged call accept host admitted
      refine ⟨host,?_,stable,fun _ => rfl⟩
      rw [paired a body table host admitted,found] at stable
      simp only [step,bind_ok] at stable
      obtain ⟨after,join,answer⟩ := returned stable
      have eq : after = host := by simpa using answer
      exact eq ▸ join
    have no := refused_host a body table host admitted
    cases v : host.result <;> first | exact no | exact (admitted v).elim

end RustM4.Clauses
