import Proofs.M4.SourceKeyVisit
import Proofs.M4.SourceDistinct

/-! Follow the returned tracker through the postorder. The continuation
starts with the untouched suffix of the actual iterator. On exhaustion
transport the established classes back to encounter order. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys Structural Completion ParentGraph
open Admit.Walk (Finishes Sequence)

variable {g : graph.Graph} {i : graph.Node} {acc : Slice host.Access} {d : Network}
  {xs : List Part} {order : admission.order.Order} {start t : admission.declarations.Tracker}

private theorem consume (active : Active g i d) (empty : acc.val = [])
    (fin : Finishes d xs) (inside : xs ⊆ d.nodes)
    {it} {ys : List Part} (tail : Rest it (xs ++ ys)) (ok : Sound g acc start.exact)
    (call : admission.declarations.Tracker.add_loop0 it start g acc = .ok t) :
    ∃ j u, Rest j ys ∧ admission.declarations.Tracker.add_loop0 j u g acc = .ok t ∧
      Sound g acc u.exact ∧ ∀ p ∈ xs, AvailablePart g u.exact p := by
  induction fin generalizing it ys with
  | start => exact ⟨it,start,tail,call,ok,by simp⟩
  | @next xs p _ earlier ih =>
    rw [List.append_assoc] at tail
    obtain ⟨j,u,left,run,sound,covered⟩ :=
      ih (fun {_} hx => inside (List.mem_append_left _ hx)) tail call
    have ready : Scheduled g u.exact (d.children p) := fun e he => covered _ (earlier e he)
    obtain ⟨next,get,rest⟩ := RustM2.more left
    rw [admission.declarations.Tracker.add_loop0,get,bind_ok] at run
    obtain ⟨v,step,run⟩ := returned run
    obtain ⟨good,keep,added⟩ := visit active (inside (by simp)) empty sound ready step
    refine ⟨next,{u with exact := v},rest,run,good,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with mem|last
    · exact keep.part (covered q mem)
    cases List.mem_singleton.mp last
    exact added

theorem fill (active : Active g i d) (empty : acc.val = [])
    (sequence : Sequence g d (.Expr i) order) (tour : Tour d [] [.Expr i] xs)
    (ok : Sound g acc start.exact)
    (run : admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref order.after,0⟩ start g acc = .ok t) :
    Sound g acc t.exact ∧ ∀ p ∈ xs, AvailablePart g t.exact p := by
  have same := sequence.same _ tour
  have inside : order.after.val ⊆ d.nodes :=
    fun _ h => Labels.included active tour (same.mem_iff.mpr h)
  have tail : Rest ⟨alloc.vec.Vec.deref order.after,0⟩ (order.after.val ++ []) := by
    rw [List.append_nil]
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref order.after)
  obtain ⟨j,u,last,call,good,done⟩ := consume active empty sequence.post inside tail ok run
  rw [admission.declarations.Tracker.add_loop0,exhausted last,bind_ok] at call
  cases Result.ok_injective call
  exact ⟨good,fun p h => done p (same.mem_iff.mp h)⟩

end RustM4.SourceAdmission.Tracker
