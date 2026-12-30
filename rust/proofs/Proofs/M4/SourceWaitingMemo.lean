import Proofs.M4.SourceScanBound

/-! A skipped part has no region entry. Its fallback list is slot
zero and therefore empty. The validator can nevertheless allocate a
visit key for this part. Account for that charge even on this path. -/

namespace RustM4.SourceAdmission.Waiting

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph Ownership HostRules

variable {g : graph.Graph} {s : admission.order.Order} {d : Network}
    {root q : Part} {v : Validation}

structure Probe (v z : Validation) (p : Part) : Prop where
  changed : z = {v with visited := z.visited, clock := z.clock}
  advances : Advances v.clock z.clock
  cost : Allowance.Pays v.clock z.clock 0 3
  memo : Memo z.visited z.clock
  kept : ∀ a i, Visited v.visited a i → Visited z.visited a i
  added : ∀ a i, Visited z.visited a i → Visited v.visited a i ∨ (a = p ∧ i = 0#usize)

private theorem vacant (reg : Regions.Storage g d root v.regions s.after.val)
    (outside : q ∉ s.after.val) (k : Usize) :
    ∃ b : Bool, admission.regions.Regions.independent v.regions q = .ok b ∧
      (if b then Result.ok (v.clock,0#usize) else do
        let names ← admission.regions.Regions.names v.regions q
        let (j,w) ← admission.aliases.Chains.region v.chains s names k v.clock
        Result.ok (w,j)) = .ok (v.clock,0#usize) := by
  have read : Regions.ReadsAt v.regions q 0#usize [] :=
    ⟨⟨none,reg.absent q outside,rfl⟩,reg.zero⟩
  obtain ⟨names,pick,eq⟩ := read.names reg.ok
  refine ⟨v.regions.absent.val[0]?.getD false,?_,?_⟩
  · cases hit : v.regions.absent.val[0]? with
    | none => simp [admission.regions.Regions.independent,read.place reg.ok,fetch,hit]
    | some b =>
      cases b <;> simp [admission.regions.Regions.independent,read.place reg.ok,fetch,hit]
  simp [pick,admission.aliases.Chains.region,core.slice.Slice.is_empty,Slice.length,eq]

theorem lookup (shared : Aligned s.shared)
    (reg : Regions.Storage g d root v.regions s.after.val)
    (outside : q ∉ s.after.val) (memo : Memo v.visited v.clock) (k : Usize) :
    ∃ fresh z, admission.validation.Validation.first v s q k = .ok (fresh,z) ∧ Probe v z q := by
  obtain ⟨o,look,_⟩ := indexed shared (address q).1 (address q).2
  rw [admission.validation.Validation.first,key,bind_ok,uncurry_apply_pair,look,bind_ok]
  obtain ⟨b,independent,cut⟩ := vacant reg outside k
  obtain ⟨x,y,out,pair,pushed,probeAt,_⟩ := probe memo q 0#usize
  have unchanged : Probe v v q :=
    ⟨rfl,.refl _,(Allowance.Pays.zero _).increase le_rfl (Nat.zero_le _),memo,
      fun _ _ h => h,fun _ _ h => .inl h⟩
  simp only [admission.regions.Regions.has_dependencies,independent,bind_ok,cut,
    pair,pushed,probeAt,uncurry_apply_pair]
  by_cases useKey : o.isSome = true ∨ 1 < v.regions.lists.val.length
  · have go (empty : o = none) : 1 < v.regions.lists.val.length := by simpa [empty] using useKey
    cases out with
    | some j =>
      exact ⟨false,{v with clock := v.clock},by simp [core.option.Option.is_some]; exact go,
        unchanged⟩
    | none =>
      obtain ⟨paid,w,alloc,adv,_,size⟩ := allocated v.clock budget.ENTRY
      have bill : Allowance.Pays v.clock w 0 3 := by
        simpa [budget.ENTRY] using Allowance.allocate alloc
      cases paid with
      | false =>
        exact ⟨false,{v with clock := w},by simp [core.option.Option.is_some,alloc]; exact go,
          rfl,adv,bill,memo.grow adv,fun _ _ h => h,fun _ _ h => .inl h⟩
      | true =>
        obtain ⟨_,_,_,fresh,t,pack,push,add,ok,noted⟩ :=
          note memo (entry_room (size rfl)) q 0#usize
        cases Result.ok_injective (pack.symm.trans pair)
        cases Result.ok_injective (push.symm.trans pushed)
        refine ⟨fresh,{v with visited := t,clock := w},?_,rfl,adv,bill,ok,
          noted.noted.kept,noted.noted.back⟩
        simp [core.option.Option.is_some,alloc,add]
        intro empty short
        exact (Nat.not_lt.mpr short (go empty)).elim
  have absent := not_or.mp useKey
  have off : o = none := by cases o <;> simp_all
  exact ⟨true,v,by simp [off,core.option.Option.is_some,UScalar.lt_equiv,absent.2],unchanged⟩

end RustM4.SourceAdmission.Waiting
