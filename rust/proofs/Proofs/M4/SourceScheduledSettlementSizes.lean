import Proofs.M4.SourceScheduledSettlementLimits
import Proofs.M4.SourceScheduledSettlementStep

/-! The granted request for the queue bounds the cost of every visit. It
counts four places for each recorded expression of an enrolled body, and the
measured program bounds the rows of opened names. Three layers of one visit
therefore fit into a counter, on 32-bit targets as well. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership HostRules

variable {g : graph.Graph} {s : scope.Scopes} {d : Nat} {i : graph.Instance}

/-- The number of places counts every recorded expression. -/
theorem counted (q : Ground g s d) {n : Usize} (run : scope.Scopes.fresh s = .ok n) :
    ∀ i ∈ s.order.val, span s i ≤ n.val := by
  have loop : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (t : Usize), Rest it xs →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → ∀ n, scope.Scopes.fresh_loop it s.levels s.order
        s.earlier s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded
        s.indexed s.module_reads t = .ok n → t.val ≤ n.val ∧ ∀ i ∈ xs, span s i ≤ n.val := by
    intro xs
    induction xs with
    | nil =>
      intro it t pending _ n run
      rw [scope.Scopes.fresh_loop.eq_def,exhausted pending,bind_ok] at run
      cases Result.ok_injective run
      simp
    | cons x xs ih =>
      intro it t pending inside n run
      obtain ⟨next,get,later⟩ := RustM2.more pending
      obtain ⟨l,level,read,_⟩ := finishes (level_runs q (inside x List.mem_cons_self))
      rw [scope.Scopes.fresh_loop.eq_def,get,bind_ok] at run
      simp only [uncurry_apply_pair] at run
      obtain ⟨l',known,run⟩ := returned run
      cases Result.ok_injective (known.symm.trans level)
      obtain ⟨u,add,run⟩ := returned run
      cases Result.ok_injective add
      obtain ⟨more,rest⟩ := ih next _ later
        (fun i hit => inside i (List.mem_cons_of_mem _ hit)) n run
      rw [Structural.saturated,alloc.vec.Vec.len_val] at more
      have high : t.val ≤ Usize.max := by scalar_tac
      have size : l.occurrences.val.length ≤ Usize.max := l.occurrences.property
      have here : span s x ≤ n.val := by
        simp only [span,read]
        simp only [alloc.vec.Vec.length] at more
        omega
      refine ⟨by simp only [alloc.vec.Vec.length] at more; omega,fun i hit => ?_⟩
      rcases List.mem_cons.mp hit with rfl | old
      · exact here
      · exact rest i old
  rw [scope.Scopes.fresh] at run
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs s.order)
  obtain ⟨it',same,run⟩ := returned run
  cases Result.ok_injective (iter.symm.trans same)
  exact (loop s.order.val it _ pending q.listed n run).2

private theorem part_sum : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.sum := by
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x hit
    rw [List.sum_cons]
    rcases List.mem_cons.mp hit with rfl | old
    · omega
    · have := ih x old
      omega

/-- The rows of opened names are part of the measured program. -/
theorem measured (g : graph.Graph) (i : graph.Instance) : targets g i ≤ linkUnits g := by
  unfold targets
  split
  · next a _ =>
    split
    · next v read =>
      have := part_sum (g.rows.val.map fun v => v.val.length) v.val.length
        (List.mem_map.mpr ⟨v,List.mem_of_getElem? read,rfl⟩)
      unfold linkUnits
      omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The granted places fit into the storage of one meter. -/
theorem granted {m t : budget.Meter} {o n x y : Usize} (limit : m.max_storage.val ≤ 16777216)
    (levels : budget.scale o 8#usize = .ok x) (places : budget.scale n 4#usize = .ok y)
    (paid : budget.Meter.allocate m (core.num.Usize.saturating_add x y) = .ok (true,t)) :
    o.val ≤ 2097152 ∧ n.val ≤ 4194304 := by
  obtain ⟨_,_,_,room⟩ := allocated paid
  obtain ⟨x',run,eq⟩ := Cost.scaled o 8#usize
  cases Result.ok_injective (run.symm.trans levels)
  obtain ⟨y',run',eq'⟩ := Cost.scaled n 4#usize
  cases Result.ok_injective (run'.symm.trans places)
  rw [show (8#usize : Usize).val = 8 from rfl] at eq
  rw [show (4#usize : Usize).val = 4 from rfl] at eq'
  rw [Structural.saturated] at room
  have : 16777216 < Usize.max := by scalar_tac
  omega

/-- One visit records fewer waits and answers than a counter holds, and the
answers kept so far fit beside them. -/
theorem toll_fits (few : span s i ≤ 4194304) (rows : targets g i ≤ 134217728) :
    3*toll g s 302 i ≤ 4227858447 := by
  unfold toll
  omega

end RustM4.Configured.SourceScheduledSettlement
