import Proofs.M4.HostPathCost

/-! A static alias step pays once per edge on the way to its head,
once per lexical level tried there, and at most one entry per edge
on the way back. This includes failed lookups and module resets. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : admission.order.Order} {c d : Chains}
    {k : Usize} {p : Path} {m t : Meter} {u h : graph.Node}
    {ns : List graph.Name} {l : Option Location}

theorem step_cost (path : Spine g u h ns) (short : ns.length < Usize.max)
    (code : Coded c.slots.val k p)
    (call : admission.aliases.Chains.step c g s k u m = .ok (l,d,t)) :
    Pays m t (ns.length + p.length) (3 * ns.length) := by
  obtain ⟨_,make,blank⟩ := Stack.fresh graph.Name
  obtain ⟨_,_,up,_,names⟩ := climb path blank (by simpa using short) m
  rw [List.append_nil] at names
  have before := push_cost path up
  simp only [admission.aliases.Chains.step,make,bind_ok,up,uncurry_apply_pair] at call
  obtain ⟨e,_,call⟩ := returned call
  obtain ⟨⟨w,o⟩,head,call⟩ := returned call
  have first : Pays m w (ns.length + p.length) 0 := by
    cases shape : e.term <;> simp only [shape] at head
    case Read =>
      obtain ⟨⟨_,_⟩,read,head⟩ := returned head
      cases Result.ok_injective head
      exact before.trans (lexical_cost code read)
    case Block =>
      obtain ⟨_,_,head⟩ := returned head
      cases Result.ok_injective head
      exact before.increase (Nat.le_add_right _ _) le_rfl
    all_goals
      cases Result.ok_injective head
      exact before.increase (Nat.le_add_right _ _) le_rfl
  obtain ⟨⟨_,_,out⟩,down,call⟩ := returned call
  have paid := first.trans (pop_cost names down)
  cases out
  · cases Result.ok_injective call
    simpa using paid
  obtain ⟨_,_,call⟩ := returned call
  split at call <;> cases Result.ok_injective call <;> simpa using paid

theorem bounded_step {i : graph.Instance} {keep : graph.Instance → Bool}
    {here : graph.Instance → Path → Prop} {path : Path} {height steps : Nat}
    (field : Field g s keep here) (at' : here i path) (tar : target g i = some u)
    (code : Coded c.slots.val k p) (sub : p <:+ inside g keep i path)
    (budget : (inside g keep i path).length ≤ height)
    (shape : ∃ h ns, Spine g u h ns ∧ ns.length ≤ steps)
    (call : admission.aliases.Chains.step c g s k u m = .ok (l,d,t)) :
    Pays m t (steps + height) (3 * steps) := by
  obtain ⟨_,_,_,path',_,short⟩ := field.deep at' tar
  obtain ⟨_,_,other,limit⟩ := shape
  obtain ⟨rfl,rfl⟩ := path'.same other
  exact (step_cost path' short code call).increase
    (Nat.add_le_add limit (sub.length_le.trans budget)) (Nat.mul_le_mul_left _ limit)

end RustM4.HostRules.Allowance
