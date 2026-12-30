import Proofs.M4.HostKeyCost

/-! The arm list is paid for on the first visit. The body check can
reject a declaration or use the shared alias pool. Only a successful
check needs to carry the remaining places to the next task. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

variable {i : graph.Instance} {out : Option admission.Verdict} {x : Point}
    {m : Meter} {c : Chains}

theorem Plan.algorithm_cost (plan : Plan g d root s keep R names keys places height steps)
    (live : Live g keep R v) (at' : Occurs g keep root i p)
    (code : Coded v.chains.slots.val x.context (outside g i p))
    (pool : Pool places height steps (armWork g (.Body i) + work) storage v.chains v.clock)
    (call : admission.validation.Validation.algorithm v g s i x = .ok (out,z)) :
    z.clock.failure = none ∧ (out = none → Pool places height steps work storage z.chains z.clock) := by
  obtain ⟨a,get⟩ := plan.world.field.stored at'
  obtain ⟨_,w,go,adv,_,_⟩ := charged v.clock (alloc.vec.Vec.len a.arms)
  have pay : Pays v.clock w (armWork g (.Body i)) 0 := by
    simpa [armWork,get] using spend go
  have rest : Pool places height steps work storage v.chains w :=
    pool.debit (.refl _) pay le_rfl (by omega)
  rw [admission.validation.Validation.algorithm] at call
  obtain ⟨_,_,call⟩ := returned call
  simp only [(Admit.body_iff ..).mpr get,bind_ok,go,uncurry_apply_pair] at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | some =>
    cases Result.ok_injective call
    exact ⟨rest.clean,by simp⟩
  | none =>
    simp only [uncurry_apply_pair,core.option.Option.is_some,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte] at call
    obtain ⟨⟨_,_,_⟩,inspect,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨rows,old,size⟩ := live.known
    obtain ⟨safe,next⟩ := check_cost plan.cover plan.world.field live.contexts at' code
      old.table.ok (live.capacity.trans adv.size) (old.table.size.le.trans (size.trans adv.size))
      rest inspect
    exact ⟨safe.clean,next⟩

theorem Fresh.algorithm
    (fresh : Fresh plan v (.Body i) ps n rank)
    (live : Live g keep R v) (at' : Occurs g keep root i p)
    (code : Coded v.chains.slots.val x.context (outside g i p))
    (call : admission.validation.Validation.algorithm v g s i x = .ok (out,z)) :
    z.clock.failure = none ∧ (out = none → ∀ {u : Validation},
      u.regions = v.regions → u.visited = v.visited →
      (∃ extra, u.chains.slots.val = v.chains.slots.val ++ extra) →
      Grows z.chains u.chains → Pays z.clock u.clock 0 3 →
      Ledger plan u (destinations d (.Body i) ++ ps)
        (n + schedule d (names.length * height) (.Body i)) rank) := by
  obtain ⟨spent,spare,past,time,pool⟩ := fresh
  obtain ⟨clean,rest⟩ := plan.algorithm_cost live at' code
    (work := n + schedule d (names.length * height) (.Body i) +
      PendingCost g d names.length height spare)
    (storage := PendingSpace g spare + 3) (pool.smaller (by omega) (by omega)) call
  refine ⟨clean,?_⟩
  intro clear u same kept more grow pay
  refine ⟨spent,spare,past.move same more (by rw [kept];simp),time,?_⟩
  exact (rest clear).debit grow pay (by omega) (by omega)

end RustM4.HostRules.Allowance
