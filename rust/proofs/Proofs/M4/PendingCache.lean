import Proofs.M4.Iteration

/-! A module can be charged, read from cache, spliced and edited before
a clause is selected. None of those operations writes a refusal into
the pending table. The frame includes cache hits and failed charges. -/

namespace RustM4.Clauses.Cache

open Aeneas.Std katlang_kernel modules.source modules.acquire

theorem edited {m id o back} (edit : Modules.edit m id = .ok (o,back)) (x) :
    (back x).deferred = m.deferred := by
  rw [Modules.edit] at edit
  split at edit
  · cases Result.ok_injective edit
    rfl
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨_,_,edit⟩ := returned edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  cases Result.ok_injective edit
  rfl

theorem refused {l n s issue k result}
    (call : Loader.refuse l n s issue = .ok (k,result)) :
    k.state.deferred = l.state.deferred := by
  rw [Loader.refuse] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

theorem charged {l n r size cached b k result}
    (call : cache.Loader.charge l n r size cached = .ok (b,k,result)) :
    k.state.deferred = l.state.deferred := by
  rw [cache.Loader.charge] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨⟨_,_⟩,reject,call⟩ := returned call
    cases Result.ok_injective call
    exact refused reject
  cases Result.ok_injective call
  rfl

theorem imported {l owner unit k}
    (call : cache.Loader.«import» l owner unit = .ok k) :
    k.state.deferred = l.state.deferred := by
  rw [cache.Loader.«import»] at call
  obtain ⟨⟨o,back⟩,edit,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact edited edit none
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact edited edit _

theorem spliced {l g r unit cached k graph'}
    (call : cache.Loader.splice l g r unit cached = .ok (k,graph')) :
    k.state.deferred = l.state.deferred := by
  rw [cache.Loader.splice] at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some s =>
    cases root : s.root with
    | none => simp [root] at call
    | some =>
      simp only [root] at call
      obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl

theorem hit {l g n r unit k graph' result}
    (call : cache.Loader.hit l g n r unit = .ok (k,graph',result)) :
    k.state.deferred = l.state.deferred := by
  rw [cache.Loader.hit] at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some =>
    obtain ⟨⟨b,_,_⟩,pay,call⟩ := returned call
    cases b with
    | false => cases Result.ok_injective call; exact charged pay
    | true =>
      obtain ⟨⟨_,_⟩,splice,call⟩ := returned call
      obtain ⟨_,add,call⟩ := returned call
      cases Result.ok_injective call
      exact (imported add).trans ((spliced splice).trans (charged pay))

theorem finished {l g n r unit prior k graph'}
    (call : cache.Loader.finish l g n r unit prior = .ok (k,graph')) :
    k.state.deferred = l.state.deferred := by
  rw [cache.Loader.finish] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨s,_⟩,splice,call⟩ := returned call
  have same := spliced splice
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
    exact same
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,back⟩,edit,call⟩ := returned call
  obtain ⟨m,update,call⟩ := returned call
  have table : m.deferred = s.state.deferred := by
    cases o <;> cases Result.ok_injective update <;> exact edited edit _
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,add,call⟩ := returned call
  cases Result.ok_injective call
  exact (imported add).trans (table.trans same)

end RustM4.Clauses.Cache
