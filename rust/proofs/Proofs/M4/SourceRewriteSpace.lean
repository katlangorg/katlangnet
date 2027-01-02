import Proofs.M4.SourceScanReserve

/-! Address space at the public rewrite operation. An incomplete
selection does not enter the loop. A failed operation can grow the
graph even if there is no corresponding increase in the meter. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {m v : overlay.Map} {env : scope.Scopes}
  {sel : signature.Selection} {facts : Applied.Facts}
  {b t : budget.Meter} {z : rewrite.Rewrites}

theorem source_rewrite_space {initial visits detection : Nat}
    (call : rewrite.apply g m env facts sel b = .ok (z,h,v,t))
    (small : initial ≤ 268435456) (calls : visits ≤ 33554432)
    (early : detection ≤ 33554432) (later : Sites env sel.system.order.val ≤ 33554432)
    (held : extent g ≤ initial + 3 * visits + 2 * detection)
    (fit : b.storage.val ≤ b.max_storage.val)
    (storage : b.max_storage.val ≤ 16777216)
    (path : sel.finished = true → Lifting.blocked sel 0#usize = false →
      ∀ r, rewrite.Rewrites.empty = .ok r →
        Reached env facts sel ⟨g,m,b,r⟩ sel.system.order.val) :
    extent h ≤ 3107979280 + 2 * Sites env sel.system.order.val ∧
    extent h ≤ Usize.max ∧
    (t.failure = none → extent h + b.storage.val ≤
      extent g + t.storage.val + 2 * Sites env sel.system.order.val ∧
      extent h + (t.max_storage.val - t.storage.val) ≤ 692060160) := by
  obtain ⟨r,init,_⟩ := Applied.start
  have platform := RustM3.Driver.platform
  have start := source_reserve_start (a := ⟨g,m,b,r⟩) small calls early later held fit storage
  by_cases stop : sel.finished = false ∨ Lifting.blocked sel 0#usize = true
  · obtain ⟨_,keep,_⟩ := Applied.incomplete stop g m env facts b
    cases Result.ok_injective (keep.symm.trans call)
    have bound : extent g ≤ 692060160 := start.reserve.start
    have room : extent g + (b.max_storage.val - b.storage.val) ≤ 692060160 := start.reserve.2
    exact ⟨by omega,by omega,fun _ => ⟨by omega,room⟩⟩
  have active : sel.finished = true ∧ Lifting.blocked sel 0#usize = false := by
    cases h₁ : sel.finished <;> cases h₂ : Lifting.blocked sel 0#usize <;> simp [h₁,h₂] at stop ⊢
  simp only [rewrite.apply,rewrite.prepared,init,active.1,Lifting.refusal_range,active.2,
    Bool.false_eq_true,↓reduceIte,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨a,p,k,last⟩,scan,call⟩ := returned call
  cases Result.ok_injective call
  have rest : Rest (α := graph.Instance) ⟨alloc.vec.Vec.deref sel.system.order,0⟩
      sel.system.order.val := by simp [Rest]
  rw [← active.1] at scan
  obtain ⟨max,clear⟩ := source_scan_space (env := env) (facts := facts) (sel := sel)
    (a := ⟨g,m,b,r⟩) (z := ⟨h,v,t,last⟩) rest scan start later (path active.1 active.2 r init)
  change extent h ≤ _ at max
  refine ⟨max,by omega,fun ok => ?_⟩
  obtain ⟨saved,cost⟩ := clear ok
  exact ⟨cost,saved.reserve.2⟩

end RustM4.Configured.SourceGraphRoom
