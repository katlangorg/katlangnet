import Proofs.M4.SourceSelectionExit
import Proofs.M4.PendingSteps
import Proofs.M4.SourceCopyRoot

/-! A selected copy starts just beyond the old graph. Neither a failed
load nor the second source check can enter that new scope. The original
request remains available even when loading appended more requests. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source

theorem begin_scopes {a b : Analysis} {r : materialization.Request}
    (run : materialization.begin a r = .ok b) :
    b.scopes = a.scopes := by
  rw [materialization.begin] at run
  iterate 5 obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

theorem loaded_pending {d z : Analysis} {item : PendingBody}
    {r : materialization.Request} {table : Inputs}
    (load : materialization.load d r item table = .ok z) :
    z.scopes = d.scopes ∧ z.deferred = d.deferred ∧
      d.modules.deferred.val <+: z.modules.deferred.val := by
  rw [materialization.load] at load
  obtain ⟨⟨m,_,_⟩,call,load⟩ := returned load
  obtain ⟨suffix,rows,_⟩ := required_append call
  have kept : d.modules.deferred.val <+: m.deferred.val := ⟨suffix,rows.symm⟩
  simp only [uncurry_apply_pair] at load
  split at load
  · obtain ⟨_,_,load⟩ := returned load
    cases Result.ok_injective load
    exact ⟨rfl,rfl,kept⟩
  obtain ⟨o,_,load⟩ := returned load
  cases o with
  | none => cases Result.ok_injective load; exact ⟨rfl,rfl,kept⟩
  | some =>
    obtain ⟨_,_,load⟩ := returned load
    cases Result.ok_injective load
    exact ⟨rfl,rfl,kept⟩

/-- Only the addressed copy and its new origin entries are relevant
here. No uniqueness condition on the submitted expression table is needed. -/
theorem copy_boundary {first d : Analysis} {x item : PendingBody}
    (call : materialization.copied first x = .ok (item,d)) :
    item.body.val = first.program.bodies.val.length ∧ d.modules = first.modules ∧
      d.scopes = first.scopes ∧ d.deferred.admitted = first.deferred.admitted ∧
      d.deferred.policy = first.deferred.policy := by
  rw [materialization.copied,lift,bind_ok] at call
  obtain ⟨⟨c,g⟩,make,call⟩ := returned call
  obtain ⟨root,_⟩ := source_copy_root (i := x.body) make
  simp only [uncurry_apply_pair] at call
  obtain ⟨_,_,call⟩ := returned call
  rw [root,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨by simp,rfl,rfl,rfl,rfl⟩

end RustM4.Clauses

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel modules.source Clauses

/-- The first graph fits. The graph at the end of loading does not.
An earlier error, a provisional response or cancellation retains its
precedence. Withdrawal adds no graph record. The next selection, on
any table, returns without a new copy or module request. -/
theorem source_after_load {a first d z : Analysis} {r : materialization.Request}
    {item : PendingBody} {body : graph.Instance} {table : Inputs}
    (waiting : request a body = some r) (fresh : r.item.refused = none)
    (levels : a.scopes.levels.val.length ≤ a.program.bodies.val.length)
    (room : Fits a.program a.deferred.policy)
    (start : materialization.begin a r = .ok first)
    (copy : materialization.copied first r.item = .ok (item,d))
    (load : materialization.load d r item table = .ok z)
    (large : ¬Fits z.program a.deferred.policy) (next : Inputs) :
    ∃ b q c, materialization.select_clause a body table = .ok (some b) ∧
      Withdrawn first z b ∧ request b body = some q ∧ q.item = r.item ∧
      materialization.select_clause b body next = .ok (some c) ∧ Refused b c q ∧
      request c body = some q ∧ ¬Fits c.program c.deferred.policy := by
  obtain ⟨f,call,_,program,mods,kept,_⟩ := source_clause_begin a r
  have ident := Result.ok_injective (start.symm.trans call)
  subst f
  obtain ⟨atBody,before,same,live,policy⟩ := copy_boundary copy
  obtain ⟨after,paid,pending⟩ := loaded_pending load
  have scopes := after.trans (same.trans (begin_scopes start))
  have unused : z.scopes.levels.val.length ≤ item.body.val := by
    rw [scopes,atBody,program]
    exact levels
  have big : ¬Fits z.program z.deferred.policy := by
    rw [paid,policy,kept]
    exact large
  obtain ⟨b,one,exit⟩ := source_selection_exit start fresh
    (by rw [program,kept]; exact room) copy load unused (fun _ => big)
  rw [before,mods] at pending
  obtain ⟨q,c,rest⟩ := exit.retry waiting fresh start pending
    (by rw [paid,live,kept]) scopes big next
  refine ⟨b,q,c,?_,exit,rest⟩
  rw [plain,waiting]
  simp only [one,bind_ok]

end RustM4.Configured.SourceGraphRoom
