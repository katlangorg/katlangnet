import Proofs.M4.DottedAdmissionFuel
import Proofs.M4.DottedAdmissionHeads

/-! Charges for following one dotted reference. The two loops that
handle the dot are bounded separately from the lexical search. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open RustM2 Structural

variable {z : Size} {block : Bool} {s : host.Submission} {g : graph.Graph}
  {st : admission.order.Order} {c d : Chains} {m t : Meter} {k : Usize} {p : Path}

theorem extend_cost {i j} (run : admission.aliases.Chains.extend c g st k i m = .ok (j,d,t)) :
    Costs m t 0 3 := by
  rw [admission.aliases.Chains.extend] at run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
    exact (Costs.same _).more le_rfl (by decide)
  obtain ⟨x,_,run⟩ := RustM4.returned run
  cases x with
  | some _ =>
    cases Result.ok_injective run
    exact (Costs.same _).more le_rfl (by decide)
  | none =>
    obtain ⟨⟨b,w⟩,pay,run⟩ := RustM4.returned run
    have bill : Costs m w 0 3 := by simpa [budget.ENTRY] using retain pay
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := RustM4.returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := RustM4.returned run
      cases Result.ok_injective run
      exact bill
    cases Result.ok_injective run
    exact bill

private theorem scan_cost {n x} (code : Coded c.slots.val k p)
    (run : admission.aliases.Chains.lexical_loop c g st n m k none = .ok (x,t)) :
    Costs m t p.length 0 := by
  induction p generalizing m k with
  | nil =>
    cases code
    rw [admission.aliases.Chains.lexical_loop] at run
    simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
    cases Result.ok_injective run
    exact Costs.same _
  | cons j q ih =>
    cases code with
    | @cons _ up _ _ a slot num rest =>
      have nz : (k != 0#usize) = true := by
        rw [bne_iff_ne]
        intro zero
        simp [zero] at num
      have low : (core.num.Usize.saturating_sub k 1#usize).val = a := by
        simp [RustM3.sub_val,num]
      obtain ⟨_,w,bill,_,_,_⟩ := charged m 1#usize
      have cost : Costs m w 1 0 := spend bill
      rw [admission.aliases.Chains.lexical_loop] at run
      simp only [nz,↓reduceIte,lift,bind_ok,fetch,deref_val,low,slot,bill,uncurry_apply_pair] at run
      obtain ⟨o,_,run⟩ := RustM4.returned run
      cases o with
      | none =>
        have paid := cost.thenPay (ih rest run)
        simpa only [List.length_cons,Nat.add_comm 1] using paid
      | some a =>
        obtain ⟨_,_,run⟩ := RustM4.returned run
        rw [admission.aliases.Chains.lexical_loop] at run
        simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
        cases Result.ok_injective run
        exact cost.more (by simp) le_rfl

private theorem down_cost {pending : walk.Pending graph.Name} {ns : List graph.Name} {here out}
    (stack : Stack pending ns)
    (run : admission.aliases.Chains.step_loop1 pending c g st m here = .ok (d,t,out)) :
    Costs m t 0 (3*ns.length) := by
  induction ns generalizing pending c here m with
  | nil =>
    rw [admission.aliases.Chains.step_loop1,Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact Costs.same _
  | cons n ns ih =>
    obtain ⟨u,go,rest⟩ := Stack.pop stack
    rw [admission.aliases.Chains.step_loop1,go,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    cases here with
    | none => exact (ih rest run).more le_rfl (by simp)
    | some a =>
      obtain ⟨o,_,run⟩ := RustM4.returned run
      cases o with
      | none => exact (ih rest run).more le_rfl (by simp)
      | some _ =>
        obtain ⟨⟨_,_,_⟩,add,run⟩ := RustM4.returned run
        obtain ⟨_,_,run⟩ := RustM4.returned run
        exact ((extend_cost add).thenPay (ih rest run)).more le_rfl (by simp; omega)

private theorem short_spine (h : familyChart z block s) {i : graph.Instance} {n}
    (tar : target s.arena i = some n) :
    ∃ r ns e a, Spine s.arena n r ns ∧ s.arena.nodes.val[r.val]? = some e ∧
      e.term = .Read a ∧ ns.length ≤ 1 := by
  have pos := alias_index h tar
  have len : s.arena.nodes.val.length = z.terms + (if block then 1 else 0) := h.nodes
  have small := alias_lt pos
  let e := s.arena.nodes.val[n.val]'(by omega)
  have get : s.arena.nodes.val[n.val]? = some e := List.getElem?_eq_getElem _
  have shape := (h.terms _ _ get).1
  generalize term : e.term = v at shape
  generalize key : n.val = j at shape
  cases shape with
  | literal | receiver | fallback | block =>
    rcases pos with ⟨_,eq⟩|⟨a,lt,_,eq⟩ <;> unfold Size.terms at small <;>
      try unfold Size.terms at key
    all_goals omega
  | readZ one => exact ⟨_,_,_,_,.head get (by simp [term]),get,term,by decide⟩
  | dot lt rx _ _ =>
    obtain ⟨u,a,getR,read⟩ := receiver h lt rx
    exact ⟨_,_,_,_,.dot get term (.head getR (by simp [read])),getR,read,le_rfl⟩

private theorem up_cost {n r ns} {stack next : walk.Pending graph.Name}
    (sp : Spine g n r ns)
    (run : admission.aliases.Chains.step_loop0 g m stack n = .ok (t,next,r)) :
    Costs m t ns.length 0 := by
  induction sp generalizing m stack with
  | @head n e get stop =>
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok] at run
    cases shape : e.term <;> simp only [shape] at run <;>
      try (cases Result.ok_injective run; exact Costs.same _)
    rename_i r a b args f
    cases args with
    | none => exact (stop _ _ _ _ shape).elim
    | some _ => cases Result.ok_injective run; exact Costs.same _
  | dot get shape _ ih =>
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok] at run
    simp only [shape] at run
    obtain ⟨⟨_,w⟩,pay,run⟩ := RustM4.returned run
    obtain ⟨_,_,run⟩ := RustM4.returned run
    have start : Costs m w 1 0 := spend pay
    simpa [Nat.add_comm] using start.thenPay (ih run)

theorem step_cost (h : familyChart z block s) {i : graph.Instance} {n out}
    (tar : target s.arena i = some n) (code : Coded c.slots.val k p)
    (run : admission.aliases.Chains.step c s.arena st k n m = .ok (out,d,t)) :
    Costs m t (1+p.length) 3 := by
  obtain ⟨r,ns,e,a,sp,get,read,short⟩ := short_spine h tar
  obtain ⟨u,make,blank⟩ := Stack.fresh graph.Name
  obtain ⟨w,u',up,_,stack⟩ := climb sp blank (by have := RustM2.room; simp; omega) m
  rw [List.append_nil] at stack
  rw [admission.aliases.Chains.step,make,bind_ok,up,bind_ok] at run
  simp only [uncurry_apply_pair,(Admit.expr_iff ..).mpr get,read,bind_ok] at run
  obtain ⟨⟨mid,x⟩,first,run⟩ := RustM4.returned run
  obtain ⟨⟨_,_⟩,bill,first⟩ := RustM4.returned first
  cases Result.ok_injective first
  obtain ⟨⟨_,_,y⟩,down,run⟩ := RustM4.returned run
  have total := ((up_cost sp up).thenPay (scan_cost code bill)).thenPay (down_cost stack down)
  cases y with
  | none => cases Result.ok_injective run; exact total.more (by omega) (by omega)
  | some _ =>
    obtain ⟨_,_,run⟩ := RustM4.returned run
    split at run <;> cases Result.ok_injective run <;> exact total.more (by omega) (by omega)

end RustM4.HostRules.DottedAdmission
