import Proofs.M4.Iteration
import Relations.M4.Loading

/-! The loader performs fixed checks even with a pending clause. Its
missing bit distinguishes an eager failure from a report inside a clause.
In either case the branch is classified before any request lookup. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel modules.acquire

private theorem delayed {l g body load c l' g'}
    (h : modules.acquire.Loader.defer l g body load c = .ok (l',g')) :
    ∃ d, l' = {l with state := {l.state with deferred := d}} := by
  rw [modules.acquire.Loader.defer] at h
  obtain ⟨_,_,h⟩ := returned h
  split at h
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨_,rfl⟩
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨_,rfl⟩

theorem postponed {l g n inputs c load l' g' n' body}
    (marked : modules.discover.Load.branch load = some body)
    (h : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    modules.acquire.Loader.defer l g body load c = .ok (l',g') := by
  rw [modules.acquire.Loader.visit] at h
  obtain ⟨⟨spelled,mid,arena,notes⟩,read,h⟩ := returned h
  have done : mid = l' ∧ arena = g' := by
    cases spelled <;> simp [marked,core.option.Option.is_some] at h <;> exact ⟨h.1,h.2.1⟩
  obtain ⟨rfl,rfl⟩ := done
  simp only [modules.acquire.Loader.spelling,marked] at read
  obtain ⟨⟨v,a,o⟩,start,read⟩ := returned read
  obtain ⟨⟨l₁,g₁⟩,st,finish⟩ := returned start
  cases Result.ok_injective finish
  suffices mid = v ∧ arena = a by rw [this.1,this.2]; exact st
  cases form : load.form <;> simp [form,core.option.Option.is_none] at read
  all_goals first
    | exact ⟨read.2.1.symm,read.2.2.1.symm⟩
    | (obtain ⟨_,_,read⟩ := returned read
       obtain ⟨_,_,read⟩ := returned read
       have after := Prod.mk.inj (Prod.mk.inj (Result.ok_injective read)).2
       exact ⟨after.1.symm,(Prod.mk.inj after.2).1.symm⟩)

theorem pending {l g n inputs c load l' g' n' body}
    (marked : modules.discover.Load.branch load = some body)
    (h : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    ∃ d, l' = {l with state := {l.state with deferred := d}} :=
  delayed (postponed marked h)

private theorem invalid {l g n c load v a q}
    (eager : modules.discover.Load.branch load = none)
    (h : modules.acquire.Loader.spelling l g n load c = .ok (none,v,a,q)) :
    v = {l with state := {l.state with missing := true}} ∧ a = g := by
  simp only [modules.acquire.Loader.spelling,eager,bind_ok] at h
  cases form : load.form with
  | Static => simp [form] at h
  | Recovered =>
    simp [form,core.option.Option.is_none] at h
    exact ⟨h.1.symm,h.2.1.symm⟩
  | Runtime | Arity | NotLiteral =>
    simp only [form] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    have after := Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2
    exact ⟨after.1.symm,(Prod.mk.inj after.2).1.symm⟩

theorem direct {l g n c load v a q word}
    (eager : modules.discover.Load.branch load = none)
    (h : modules.acquire.Loader.spelling l g n load c = .ok (some word,v,a,q)) :
    v = l ∧ a = g ∧ q = n ∧ load.form = .Static word := by
  simp only [modules.acquire.Loader.spelling,eager,bind_ok] at h
  cases form : load.form with
  | Static w =>
    simp [form] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp
  | Recovered => simp [form,core.option.Option.is_none] at h
  | Runtime | Arity | NotLiteral =>
    simp only [form] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    simp [core.option.Option.is_none] at h

private theorem refusal_state {l n site issue l' n'}
    (h : modules.acquire.Loader.refuse l n site issue = .ok (l',n')) :
    l' = {l with state := {l.state with missing := true}} := by
  rw [modules.acquire.Loader.refuse] at h
  obtain ⟨_,_,h⟩ := returned h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

theorem blocked_graph {l g n inputs c load l' g' n'}
    (cold : Cold l) (stopped : l.state.syntax_blocked = true)
    (eager : modules.discover.Load.branch load = none)
    (result : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    l' = {l with state := {l.state with missing := true}} ∧ g' = g := by
  rw [modules.acquire.Loader.visit] at result
  obtain ⟨⟨o,v,a,q⟩,read,h⟩ := returned result
  cases o with
  | none => cases Result.ok_injective h; exact invalid eager read
  | some word =>
    obtain ⟨rfl,rfl,rfl,_⟩ := direct eager read
    simp [eager,core.option.Option.is_some] at h
    obtain ⟨_,_,h⟩ := returned (x := modules.acquire.Loader.place v c load) h
    obtain ⟨target,_,h⟩ := returned (x := scope.Index.get v.targets word 0#usize) h
    cases target with
    | none =>
      obtain ⟨⟨u,_⟩,refusal,h⟩ := returned h
      cases Result.ok_injective h
      exact ⟨refusal_state refusal,rfl⟩
    | some t =>
      obtain ⟨active,_,h⟩ := returned h
      cases active
      · simp only [Bool.false_eq_true,ite_false,fetch,RustM2.deref_val] at h
        obtain ⟨cached,get,h⟩ := returned h
        cases cached with
        | none =>
          simp only [stopped,ite_true] at h
          cases Result.ok_injective h
          exact ⟨by simp only [stopped],rfl⟩
        | some u =>
          cases u with
          | none =>
            simp only [stopped,ite_true] at h
            cases Result.ok_injective h
            exact ⟨by simp only [stopped],rfl⟩
          | some unit => exact (cold _ unit (Result.ok_injective get)).elim
      · simp only [ite_true] at h
        obtain ⟨⟨u,_⟩,refusal,h⟩ := returned h
        cases Result.ok_injective h
        exact ⟨refusal_state refusal,rfl⟩

theorem blocked {l g n inputs c load l' g' n'}
    (cold : Cold l) (stopped : l.state.syntax_blocked = true)
    (eager : modules.discover.Load.branch load = none)
    (result : modules.acquire.Loader.visit l g n inputs c load = .ok (l',g',n')) :
    l' = {l with state := {l.state with missing := true}} :=
  (blocked_graph cold stopped eager result).1

end RustM4.Loading
