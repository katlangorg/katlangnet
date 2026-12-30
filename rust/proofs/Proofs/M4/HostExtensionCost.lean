import Proofs.M4.HostAllowance
import Proofs.M4.AliasCheck
import Proofs.M4.Pigeonhole

/-! Each added lexical level costs at most one entry. A complete
supplied parent path cannot see a parent twice. Its remaining length
is uniquely determined at each parent, even for equal views. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : admission.order.Order} {c d : Chains}
    {k r : Usize} {i : graph.Instance} {m t : Meter} {q : Option graph.Parent}
    {vs us : List graph.Instance}

theorem extend_cost
    (call : admission.aliases.Chains.extend c g s k i m = .ok (r,d,t)) :
    Pays m t 0 3 := by
  unfold admission.aliases.Chains.extend at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact (Pays.zero _).increase le_rfl (Nat.zero_le _)
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | some =>
    cases Result.ok_injective call
    exact (Pays.zero _).increase le_rfl (Nat.zero_le _)
  | none =>
    obtain ⟨⟨b,w⟩,pay,call⟩ := returned call
    have bill : Pays m w 0 3 := by simpa [budget.ENTRY] using allocate pay
    cases b
    · cases Result.ok_injective call
      exact bill
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact bill

theorem climb_unique (first : Climb g q vs) (second : Climb g q us) : vs = us := by
  induction first generalizing us with
  | root => cases second; rfl
  | level level body _ ih =>
    cases second with
    | level level' body' rest =>
      cases Option.some.inj (level.symm.trans level')
      cases Option.some.inj (body.symm.trans body')
      rw [ih rest]

private def Remaining (g : graph.Graph) (n j : Nat) : Prop :=
  ∃ (a : graph.Parent) (tail : List graph.Instance), a.val = j ∧ Climb g (some a) tail ∧ tail.length = n + 1

theorem climb_length (rise : Climb g q vs) : vs.length ≤ g.levels.val.length := by
  have found : ∀ n < vs.length, ∃ j < g.levels.val.length, Remaining g n j := by
    induction rise with
    | root => simp
    | @level a v b xs read stored prev ih =>
      intro n lt
      by_cases last : n = xs.length
      · exact ⟨a.val,(List.getElem?_eq_some_iff.mp read).choose,a,_,rfl,
          .level read stored prev,by simp [last]⟩
      exact ih n (by simp only [List.length_cons] at lt; omega)
  suffices (List.range vs.length).length ≤ (List.range g.levels.val.length).length by simpa
  apply RustM4.fits (Remaining g) List.nodup_range
  · intro a mem
    obtain ⟨b,lt,yes⟩ := found a (List.mem_range.mp mem)
    exact ⟨b,List.mem_range.mpr lt,yes⟩
  rintro a _ b _ j ⟨x,ys,rfl,one,h⟩ ⟨y,zs,eq,two,l⟩
  cases UScalar.eq_of_val_eq eq
  cases climb_unique one two
  omega

theorem climb_cost {stack : walk.Pending graph.Instance} (ready : Stack stack vs)
    (call : admission.aliases.Chains.host_loop1 stack c g s m k = .ok (r,d,t)) :
    Pays m t vs.length (3 * vs.length) := by
  induction vs generalizing stack c m k with
  | nil =>
    rw [admission.aliases.Chains.host_loop1,Stack.nil ready,bind_ok] at call
    cases Result.ok_injective call
    simp only [List.length_nil,Nat.mul_zero]
    exact Pays.zero _
  | cons v vs ih =>
    obtain ⟨_,pop,rest⟩ := Stack.pop ready
    rw [admission.aliases.Chains.host_loop1,pop,bind_ok,uncurry_apply_pair] at call
    obtain ⟨⟨_,_⟩,charge,call⟩ := returned call
    obtain ⟨⟨_,_,_⟩,add,call⟩ := returned call
    have paid := ((spend charge).trans (extend_cost add)).trans (ih rest call)
    simp only [List.length_cons,Nat.mul_succ]
    simpa [Nat.add_comm] using paid

theorem host_cost {a : graph.Parent} (rise : Climb g (some a) vs)
    (call : admission.aliases.Chains.host c g s a m = .ok (r,d,t)) :
    Pays m t g.levels.val.length (3 * g.levels.val.length) := by
  have count := climb_length rise
  have bound : g.levels.val.length ≤ Usize.max := by simp
  obtain ⟨_,make,blank⟩ := Stack.fresh graph.Instance
  obtain ⟨_,up,all⟩ := climb_up rise blank (by simpa using count.trans bound)
  simp only [admission.aliases.Chains.host,make,bind_ok,up] at call
  exact (climb_cost all call).increase (by simpa using count) (Nat.mul_le_mul_left _ (by simpa using count))

end RustM4.HostRules.Allowance
