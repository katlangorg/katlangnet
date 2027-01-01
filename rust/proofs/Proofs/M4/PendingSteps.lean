import Proofs.M4.PendingInput
import Proofs.M4.Builder
import Proofs.M4.RootReturns

/-! Only the loader's defer operation appends a pending clause.
An initial load starts with an empty list. A later selection keeps every
earlier entry in order, even during cancellation, parsing failures and
hits on the module cache. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source modules.acquire Access.Root

def Fresh (m : Modules) : Prop :=
  ∀ x ∈ m.deferred.val, x.refused = none

/-- The suffix consists entirely of new pending bodies with no verdict.
The prefix may contain any mixture of old refusals and untried clauses. -/
def Appended (prior : List PendingBody) (m : Modules) : Prop :=
  ∃ suffix, m.deferred.val = prior ++ suffix ∧ ∀ x ∈ suffix, x.refused = none

private theorem from_empty (m : Modules) : Appended [] m ↔ Fresh m := by
  constructor
  · rintro ⟨xs,eq,h⟩ x hit
    rw [eq,List.nil_append] at hit
    exact h x hit
  exact fun h => ⟨_,List.nil_append _ |>.symm,h⟩

variable {prior : List PendingBody}

private theorem deferred {l : Loader} {g clause load c k graph'}
    (h : Appended prior l.state) (step : Loader.defer l g clause load c = .ok (k,graph')) :
    Appended prior k.state := by
  rw [Loader.defer] at step
  obtain ⟨_,_,step⟩ := returned step
  split at step
  · cases Result.ok_injective step
    exact h
  obtain ⟨⟨_,_⟩,_,step⟩ := returned step
  obtain ⟨v,push,step⟩ := returned step
  cases Result.ok_injective step
  obtain ⟨suffix,parts,fresh⟩ := h
  unfold Appended
  dsimp only
  rw [Host.pushedAny push,parts,List.append_assoc]
  refine ⟨_,rfl,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with old | new
  · exact fresh x old
  cases List.mem_singleton.mp new
  rfl

private theorem spelled {l : Loader} {g n load c key k graph' result}
    (h : Appended prior l.state)
    (step : Loader.spelling l g n load c = .ok (key,k,graph',result)) : Appended prior k.state := by
  rw [Loader.spelling] at step
  obtain ⟨⟨mid,_,o⟩,prepare,step⟩ := returned step
  have kept : Appended prior mid.state := by
    split at prepare
    · cases Result.ok_injective prepare
      exact h
    obtain ⟨⟨_,_⟩,add,prepare⟩ := returned prepare
    cases Result.ok_injective prepare
    exact deferred h add
  cases form : load.form <;> simp only [form,uncurry_apply_pair] at step
  · cases Result.ok_injective step
    exact kept
  · cases o <;> cases Result.ok_injective step <;> exact kept
  all_goals
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    cases o <;> cases Result.ok_injective step <;> exact kept

set_option maxHeartbeats 1500000 in
theorem visited_append {l : Loader} {g n inputs c load k graph' result}
    (h : Appended prior l.state)
    (step : Loader.visit l g n inputs c load = .ok (k,graph',result)) : Appended prior k.state := by
  rw [Loader.visit] at step
  obtain ⟨⟨key,mid,_,_⟩,read,step⟩ := returned step
  have kept := spelled h read
  cases key with
  | none => cases Result.ok_injective step; exact kept
  | some =>
    dsimp only [uncurry_apply_pair] at step
    split at step
    · cases Result.ok_injective step
      exact kept
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨target,_,step⟩ := returned step
    cases target with
    | none =>
      obtain ⟨⟨_,_⟩,bad,step⟩ := returned step
      cases Result.ok_injective step
      unfold Appended
      rw [Cache.refused bad]
      exact kept
    | some =>
      obtain ⟨active,_,step⟩ := returned step
      cases active with
      | true =>
        obtain ⟨⟨_,_⟩,bad,step⟩ := returned step
        cases Result.ok_injective step
        unfold Appended
        rw [Cache.refused bad]
        exact kept
      | false =>
        obtain ⟨slot,_,step⟩ := returned step
        rcases slot with _|(_|unit)
        · cases bit : mid.state.syntax_blocked <;> simp only [bit,↓reduceIte,Bool.false_eq_true] at step
          · unfold Appended
            rw [Cache.fetched step]
            exact kept
          cases Result.ok_injective step
          exact kept
        · cases bit : mid.state.syntax_blocked <;> simp only [bit,↓reduceIte,Bool.false_eq_true] at step
          · unfold Appended
            rw [Cache.fetched step]
            exact kept
          cases Result.ok_injective step
          exact kept
        dsimp only at step
        split at step
        · obtain ⟨cycle,_,step⟩ := returned step
          cases cycle with
          | false =>
            unfold Appended
            rw [Cache.hit step]
            exact kept
          | true =>
            obtain ⟨⟨_,_⟩,bad,step⟩ := returned step
            cases Result.ok_injective step
            unfold Appended
            rw [Cache.refused bad]
            exact kept
        unfold Appended
        rw [Cache.hit step]
        exact kept

private theorem advanced {l : Loader} {g n inputs task k graph' result}
    (h : Appended prior l.state) (step : Loader.step l g n inputs task = .ok (k,graph',result)) :
    Appended prior k.state := by
  cases task with
  | Visit => exact visited_append h step
  | Complete =>
    rw [Loader.step] at step
    obtain ⟨⟨_,_⟩,done,step⟩ := returned step
    cases Result.ok_injective step
    unfold Appended
    rw [Cache.finished done]
    exact h

private theorem loop_append (inputs : Inputs) :
    ∀ (l : Loader) g n, Returns (fun p => Appended prior l.state → Appended prior p.2.2.2.2.2.2.2.2.1)
      (Loader.execute_loop l g n inputs) := by
  apply Loader.execute_loop.fixpoint_induct inputs
    (motive := fun loop => ∀ (l : Loader) g n,
      Returns (fun p => Appended prior l.state → Appended prior p.2.2.2.2.2.2.2.2.1) (loop l g n))
  · frame_admissible
  intro loop ih l g n out run h
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some =>
    simp only [uncurry_apply_pair] at run
    split at run
    · cases Result.ok_injective run
      exact h
    obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
    apply ih _ _ _ out run
    refine advanced ?_ step
    exact h

theorem executed_append {l : Loader} {g n inputs k graph' result}
    (h : Appended prior l.state) (call : Loader.execute l g n inputs = .ok (k,graph',result)) :
    Appended prior k.state := by
  rw [Loader.execute] at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact loop_append _ _ _ _ _ run h

theorem visited {l : Loader} {g n inputs c load k graph' result}
    (h : Fresh l.state)
    (step : Loader.visit l g n inputs c load = .ok (k,graph',result)) : Fresh k.state :=
  (from_empty _).mp (visited_append ((from_empty _).mpr h) step)

theorem executed {l : Loader} {g n inputs k graph' result}
    (h : Fresh l.state) (call : Loader.execute l g n inputs = .ok (k,graph',result)) :
    Fresh k.state :=
  (from_empty _).mp (executed_append ((from_empty _).mpr h) call)

/-- Restoring a registry clears three outcome flags but keeps the
deferred list. The result holds on every return of the required load. -/
theorem required_append {g settings inputs m item reports k h out}
    (call : modules.acquire.require g settings inputs m item reports = .ok (k,h,out)) :
    Appended m.deferred.val k := by
  rw [modules.acquire.require] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,restore,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,discover,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,loop,call⟩ := returned call
  cases Result.ok_injective call
  refine executed_append ?_ loop
  rw [Cache.discovered discover]
  rw [Loader.restore] at restore
  iterate 3 obtain ⟨_,_,restore⟩ := returned restore
  cases Result.ok_injective restore
  exact ⟨[],(List.append_nil _).symm,by simp⟩

end RustM4.Clauses
