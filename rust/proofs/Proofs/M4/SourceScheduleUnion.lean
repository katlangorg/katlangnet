import Proofs.M4.RegionSeed
import Proofs.M4.Meter

/-! A union pays for its seed and for every position of each list
before it attempts insertion. A successful charge therefore supplies
space even when the work limit is the largest platform integer. A
failed charge leaves the name list and index alone. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel RustM2 Ownership HostRules HostRules.Regions

variable {g : graph.Graph} {s : Order} {u : Group} {m t : Meter} {k : Nat}

structure Counted (u : Group) (n : Nat) : Prop where
  ok : Aligned u.seen
  entries : u.seen.entries.val.length ≤ n
  names : u.names.val.length ≤ n

def Funded (g : graph.Graph) (u : Group) (m : Meter) : Prop :=
  Account g m ∧ (m.failure = none → Counted u m.work.val)

private theorem paid {cost : Usize} (account : Account g m)
    (call : budget.Meter.spend m cost = .ok (true,t)) :
    t.work.val = m.work.val + cost.val ∧ m.work.val + cost.val ≤ Usize.max := by
  have within : m.work.val ≤ m.max_work.val := by
    clear call
    induction account with
    | start a => rw [a.empty.1]; exact Nat.zero_le _
    | spend _ _ fits eq ih => dsimp only; omega
    | store _ _ _ _ ih | workStop _ _ _ _ ih | storageStop _ _ _ _ ih => exact ih
  have enough : m.work.val + cost.val ≤ m.max_work.val := by
    by_contra insufficient
    have no : m.max_work.val - m.work.val < cost.val := by omega
    cases h : m.failure <;>
      simp [budget.Meter.spend,lift,RustM3.sub_val,no,budget.Meter.stop,
        core.option.Option.is_none,h] at call
  obtain ⟨_,_,accepted,advance,_,live⟩ := charged m cost
  cases Result.ok_injective (accepted.symm.trans call)
  obtain ⟨_,run,size,_⟩ := Resources.move (advance.clean (live.mp rfl)) enough
  cases (Prod.mk.inj (Result.ok_injective (run.symm.trans call))).2
  refine ⟨size,enough.trans ?_⟩
  simp only [Usize.max,Usize.numBits]
  exact Nat.le_sub_one_of_lt m.max_work.hBounds

private theorem insert (small : Counted u k) (space : k < Usize.max) (n : graph.Name) :
    ∃ v, record u n = .ok v ∧ Counted v (k+1) := by
  obtain ⟨b,t,put,ok,more,_⟩ := put_name small.ok n (lt_of_le_of_lt small.entries space)
  have short := more.trans (Nat.add_le_add_right small.entries 1)
  cases b
  · exact ⟨{u with seen := t},by simp [record,put],ok,short,small.names.trans (Nat.le_succ _)⟩
  obtain ⟨v,push,eq⟩ := RustM2.push u.names n (lt_of_le_of_lt small.names space)
  refine ⟨{u with seen := t,names := v},by simp [record,put,push],ok,short,?_⟩
  simpa [eq] using small.names

private theorem add_name (members : Aligned s.members) (small : Counted u k)
    (space : k < Usize.max) (n : graph.Name) :
    ∃ v, admission.regions.Union.add u s n = .ok v ∧ Counted v (k+1) := by
  obtain ⟨v,run,ok⟩ := insert small space n
  cases lv : u.level with
  | none => exact ⟨v,by simpa only [admission.regions.Union.add,record,lv] using run,ok⟩
  | some i =>
    obtain ⟨a,get,_⟩ := indexed members i n
    cases a with
    | none =>
      refine ⟨v,?_,ok⟩
      simpa only [admission.regions.Union.add,record,lv,get,bind_ok,
        core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using run
    | some m =>
      exact ⟨u,by simp [admission.regions.Union.add,lv,get,core.option.Option.is_some],
        small.ok,small.entries.trans (Nat.le_succ _),small.names.trans (Nat.le_succ _)⟩

private theorem add_all (members : Aligned s.members) {it : Iter graph.Name}
    {ns : List graph.Name} (rest : Rest it ns) (small : Counted u k)
    (space : k + ns.length ≤ Usize.max) :
    ∃ v, admission.regions.Union.join_loop it u s = .ok v ∧ Counted v (k + ns.length) := by
  induction ns generalizing it u k with
  | nil =>
    refine ⟨u,?_,small⟩
    rw [admission.regions.Union.join_loop,exhausted rest,bind_ok]
    rfl
  | cons n xs ih =>
    rw [List.length_cons] at space ⊢
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    obtain ⟨v,run,ok⟩ := add_name members small (by omega) n
    obtain ⟨z,next,final⟩ := ih tail ok (by omega)
    refine ⟨z,?_,by rwa [show k + (xs.length + 1) = k + 1 + xs.length by omega]⟩
    rw [admission.regions.Union.join_loop,get,bind_ok]
    simp only [uncurry_apply_pair,run,bind_ok,next]

theorem join (members : Aligned s.members) (h : Funded g u m) (ns : Slice graph.Name) :
    ∃ v w, admission.regions.Union.join u s ns m = .ok (v,w) ∧ Funded g v w := by
  obtain ⟨b,w,run,adv,_,yes⟩ := charged m (Slice.len ns)
  cases b
  · exact ⟨u,w,by simp [admission.regions.Union.join,run],adv.charge h.1,
      fun clean => (Bool.false_ne_true (yes.mpr clean)).elim⟩
  have old := h.2 (adv.clean (yes.mp rfl))
  obtain ⟨size,space⟩ := paid h.1 run
  have eq : (Slice.len ns).val = ns.val.length := by simp
  rw [eq] at size space
  obtain ⟨v,loop,final⟩ := add_all members (rest_start ns) old space
  exact ⟨v,w,by simp [admission.regions.Union.join,run,core.slice.Slice.iter,loop],
    adv.charge h.1,fun _ => size.symm ▸ final⟩

theorem single (members : Aligned s.members) (h : Funded g u m) (n : graph.Name) :
    ∃ b w v, budget.Meter.spend m 1#usize = .ok (b,w) ∧
      (if b then admission.regions.Union.add u s n else Result.ok u) = .ok v ∧ Funded g v w := by
  obtain ⟨b,w,run,adv,_,yes⟩ := charged m 1#usize
  cases b
  · exact ⟨false,w,u,run,rfl,adv.charge h.1,fun clean => (Bool.false_ne_true (yes.mpr clean)).elim⟩
  obtain ⟨size,space⟩ := paid h.1 run
  have one : (1#usize).val = 1 := rfl
  rw [one] at size space
  obtain ⟨v,add,final⟩ := add_name members (h.2 (adv.clean (yes.mp rfl))) (by omega) n
  exact ⟨true,w,v,run,add,adv.charge h.1,fun _ => size.symm ▸ final⟩

end RustM4.Configured.Schedule.Collection
