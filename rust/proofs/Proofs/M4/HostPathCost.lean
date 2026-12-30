import Proofs.M4.HostExtensionCost

/-! Charges within one static target. Ascending the dot spine and
looking up the head cost work. Only descending into a member can
retain a lexical level. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : admission.order.Order} {c d : Chains}
    {k : Usize} {p : Path} {m t : Meter} {n : graph.Name}
    {ns : List graph.Name} {l o : Option Location}

theorem lexical_cost (code : Coded c.slots.val k p)
    (call : admission.aliases.Chains.lexical_loop c g s n m k l = .ok (o,t)) :
    Pays m t p.length 0 := by
  induction p generalizing m k with
  | nil =>
    cases code
    rw [admission.aliases.Chains.lexical_loop] at call
    simp at call
    obtain ⟨_,rfl⟩ := call
    exact Pays.zero _
  | cons i p ih =>
    cases code with
    | @cons _ up _ _ j read num tail =>
      have nz : (k != 0#usize) = true := by
        rw [bne_iff_ne]
        intro zero
        simp [zero] at num
      have low : (core.num.Usize.saturating_sub k 1#usize).val = j := by
        simp [RustM3.sub_val,num]
      rw [admission.aliases.Chains.lexical_loop] at call
      simp only [nz,↓reduceIte,lift,bind_ok,fetch,deref_val,low,read] at call
      obtain ⟨⟨_,w⟩,pay,call⟩ := returned call
      obtain ⟨x,_,call⟩ := returned call
      have first : Pays m w 1 0 := by simpa using spend pay
      cases x
      · simpa [Nat.add_comm] using first.trans (ih tail call)
      obtain ⟨_,_,call⟩ := returned call
      rw [admission.aliases.Chains.lexical_loop] at call
      simp at call
      obtain ⟨_,rfl⟩ := call
      exact first.increase (by simp) le_rfl

theorem push_cost {node head : graph.Node} {u z : walk.Pending graph.Name}
    (path : Spine g node head ns)
    (call : admission.aliases.Chains.step_loop0 g m u node = .ok (t,z,head)) :
    Pays m t ns.length 0 := by
  induction path generalizing m u with
  | @head a e get stop =>
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok] at call
    have same : m = t := by
      cases shape : e.term <;> simp only [shape] at call
      all_goals try exact (Prod.mk.inj (Result.ok_injective call)).1
      rename_i r i j args b
      cases args with
      | none => exact (stop _ _ _ _ shape).elim
      | some => exact (Prod.mk.inj (Result.ok_injective call)).1
    subst t
    exact Pays.zero _
  | dot get shape _ ih =>
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok] at call
    simp only [shape] at call
    obtain ⟨⟨_,_⟩,pay,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    simpa [Nat.add_comm] using (spend pay).trans (ih call)

theorem pop_cost {u : walk.Pending graph.Name} (stack : Stack u ns)
    (call : admission.aliases.Chains.step_loop1 u c g s m l = .ok (d,t,o)) :
    Pays m t 0 (3 * ns.length) := by
  induction ns generalizing u c m l with
  | nil =>
    rw [admission.aliases.Chains.step_loop1,Stack.nil stack,bind_ok] at call
    cases Result.ok_injective call
    simp only [List.length_nil,Nat.mul_zero]
    exact Pays.zero _
  | cons a ns ih =>
    obtain ⟨_,next,rest⟩ := Stack.pop stack
    rw [admission.aliases.Chains.step_loop1,next,bind_ok,uncurry_apply_pair] at call
    have skip : 3 * ns.length ≤ 3 * (a::ns).length :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    cases l
    · exact (ih rest call).increase le_rfl skip
    obtain ⟨entry,_,call⟩ := returned call
    cases entry
    · exact (ih rest call).increase le_rfl skip
    obtain ⟨⟨_,_,_⟩,add,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    simp only [List.length_cons,Nat.mul_succ]
    simpa [Nat.add_comm] using (extend_cost add).trans (ih rest call)

end RustM4.HostRules.Allowance
