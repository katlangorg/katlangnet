import Proofs.M4.ShortMeter

namespace RustM4.HostRules.Short

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Surveyed)

variable {v : Validation} {s : admission.order.Order}
  {g : graph.Graph} {d : Network} {root q : Part} {seen : List Part}

theorem lookup (sv : Surveyed g d root s) (ready : Ready d root seen v)
    (clean : v.clock.failure = none) {bit : Bool} (flag : bit = true ↔ Multiple d root q ∧ q ∉ seen)
    (old : q ∈ seen → Multiple d root q) (bs : List Bool) :
    ∃ b t w, admission.validation.Validation.first v s q 0#usize =
      .ok (b,{v with visited := t,clock := w}) ∧ forecast w bs = due v.clock bit bs ∧
      ((b = false ∧ (w.failure ≠ none ∨
        (q ∈ seen ∧ Ready d root seen {v with visited := t,clock := w}))) ∨
       (b = true ∧ q ∉ seen ∧ Ready d root (seen ++ [q]) {v with visited := t,clock := w})) := by
  obtain ⟨_,shared⟩ := sv.shared
  obtain ⟨o,get,exactAt⟩ := indexed shared.valid (address q).1 (address q).2
  rw [admission.validation.Validation.first,key,bind_ok,uncurry_apply_pair,get,bind_ok]
  cases o with
  | none =>
    have absent : ¬Multiple d root q := fun shared =>
      nomatch (exactAt ()).mpr ((sv.multiple q).mpr shared)
    have no := Bool.eq_false_iff.mpr (fun yes => absent (flag.mp yes).1)
    refine ⟨true,v.visited,v.clock,by simp [core.option.Option.is_some,
      admission.regions.Regions.has_dependencies,UScalar.lt_equiv,ready.blank.one],by rw [no];rfl,.inr ⟨rfl,fun mem => absent (old mem),
      ready.blank,ready.memo,ready.calm,ready.cancel,?_⟩⟩
    intro a
    change Visited v.visited a 0#usize ↔ _
    by_cases same : a = q
    · subst a
      simp [ready.saved,absent]
    simp [ready.saved,same]
  | some tag =>
    have present : Multiple d root q := (sv.multiple q).mp ((exactAt ()).mp (by cases tag; rfl))
    have empty := ready.blank
    obtain ⟨names,pick,zero⟩ := (empty.empty q).names empty.ok
    have region : admission.aliases.Chains.region v.chains s names 0#usize v.clock =
        .ok (0#usize,v.clock) := by
      simp [admission.aliases.Chains.region,core.slice.Slice.is_empty,Slice.length,zero]
    have decide_scope : ∃ bit, admission.regions.Regions.independent v.regions q = .ok bit := by
      have atZero := (empty.empty q).place empty.ok
      cases h : v.regions.absent.val[0]? with
      | none => simp [admission.regions.Regions.independent,atZero,fetch,h]
      | some b =>
        cases b <;> simp [admission.regions.Regions.independent,atZero,fetch,h]
    obtain ⟨bit,decide_scope⟩ := decide_scope
    have result : (do
        let ignore ← admission.regions.Regions.independent v.regions q
        if ignore then Result.ok (v.clock,0#usize) else
          let names ← admission.regions.Regions.names v.regions q
          let (j,w) ← admission.aliases.Chains.region v.chains s names 0#usize v.clock
          Result.ok (w,j)) = .ok (v.clock,0#usize) := by
      cases bit <;> simp [decide_scope,pick,region]
    obtain ⟨x,y,out,pair,pushed,probeAt,law⟩ := probe ready.memo q 0#usize
    have found : out.isSome = true ↔ q ∈ seen := by rw [law,ready.saved];simp [present]
    cases out with
    | some j =>
      have mem := found.mp rfl
      have off := Bool.eq_false_iff.mpr (fun yes => (flag.mp yes).2 mem)
      refine ⟨false,v.visited,v.clock,?_,by rw [off];rfl,.inl ⟨rfl,.inr ⟨mem,ready⟩⟩⟩
      simp [result,pair,pushed,probeAt,core.option.Option.is_some]
    | none =>
      have fresh : q ∉ seen := fun h => nomatch found.mpr h
      rw [flag.mpr ⟨present,fresh⟩]
      by_cases room : v.clock.storage.val + 3 ≤ v.clock.max_storage.val
      · obtain ⟨w,alloc,kept,size,eq⟩ := reserve clean room bs
        obtain ⟨key',v',i,b,t,pack,push,add,ok,saved⟩ := note ready.memo size q 0#usize
        cases Result.ok_injective (pack.symm.trans pair)
        cases Result.ok_injective (push.symm.trans pushed)
        have yes := Bool.eq_true_of_not_eq_false (fun h => fresh ((ready.saved q).mp (saved.hit.mp h).2).2)
        subst b
        refine ⟨true,t,w,?_,eq,.inr ⟨rfl,fresh,ready.blank,ok,ready.calm,kept.trans ready.cancel,?_⟩⟩
        · simp [result,pair,pushed,probeAt,
            core.option.Option.is_some,alloc,add]
        intro a
        change Visited t a 0#usize ↔ _
        by_cases same : a = q
        · subst a
          simp [saved.saved,present]
        simp [saved.saved,ready.saved,same]
      · have lt : v.clock.max_storage.val - v.clock.storage.val < 3 := by omega
        refine ⟨false,v.visited,{v.clock with failure := some (.Storage v.clock.max_storage)},
          ?_,by simp [forecast,due,lt],.inl ⟨rfl,.inl (by simp)⟩⟩
        simp [result,pair,pushed,probeAt,
          core.option.Option.is_some,no_space clean room]

end RustM4.HostRules.Short
