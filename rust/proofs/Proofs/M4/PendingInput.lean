import Proofs.M4.PendingCache

/-! Initial loading. Parsing a module can discover more work. It cannot
assign a prior selection verdict to any waiting clause. -/

namespace RustM4.Clauses.Cache

open Aeneas.Std katlang_kernel modules.source modules.acquire

theorem discovered {l g start c k} (h : Loader.discover l g start c = .ok k) :
    k.state = l.state := by
  rw [Loader.discover] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  cases Result.ok_injective h
  rfl

set_option maxHeartbeats 1600000 in
theorem parsed {l g n r unit room k graph' result}
    (call : Loader.parsed l g n r unit room = .ok (k,graph',result)) :
    k.state.deferred = l.state.deferred := by
  rw [Loader.parsed] at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some s =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases height : s.tree.height <;> simp only [uncurry_apply_pair,height] at call
    case' some =>
      split at call
      · obtain ⟨⟨_,_⟩,rejected,call⟩ := returned call
        cases Result.ok_injective call
        exact refused rejected
    all_goals
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨root,_,call⟩ := returned call
      cases root with
      | none => simp at call
      | some =>
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨entry,back⟩,edit,call⟩ := returned call
        obtain ⟨⟨m,_⟩,update,call⟩ := returned call
        have same : m.deferred = l.state.deferred := by
          cases entry <;> cases Result.ok_injective update <;> exact edited edit _
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,scan,call⟩ := returned call
        cases Result.ok_injective call
        rw [discovered scan]
        exact same

theorem accepted {l g n r room text k graph' result}
    (call : Loader.accept l g n r room text = .ok (k,graph',result)) :
    k.state.deferred = l.state.deferred := by
  rw [Loader.accept] at call
  split at call
  · obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
    cases Result.ok_injective call
    exact refused fail
  obtain ⟨⟨b,_,_⟩,pay,call⟩ := returned call
  cases b with
  | false => cases Result.ok_injective call; exact charged pay
  | true =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨bad,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    have same := charged pay
    cases bad with
    | false => exact (parsed call).trans same
    | true =>
      obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
      cases Result.ok_injective call
      exact (refused fail).trans same

theorem fetched {l g n inputs r k graph' result}
    (call : Loader.fetch l g n inputs r = .ok (k,graph',result)) :
    k.state.deferred = l.state.deferred := by
  rw [Loader.fetch] at call
  split at call
  · obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
    cases Result.ok_injective call
    exact refused fail
  dsimp only at call
  split at call
  · obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
    cases Result.ok_injective call
    exact refused fail
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
    cases Result.ok_injective call
    exact refused fail
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨entry,_,call⟩ := returned call
    cases entry with
    | none => simp at call
    | some item =>
      cases response : item.response <;> simp only [response] at call
      · have kept := accepted call
        exact kept
      · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,fail,call⟩ := returned call
        cases Result.ok_injective call
        have kept := refused fail
        exact kept
      cases Result.ok_injective call
      rfl

end RustM4.Clauses.Cache
