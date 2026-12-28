import Proofs.M4.NextGroup

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {s u : Reading} {sys : signature.System} {env : scope.Scopes}
variable {g g' : graph.Graph} {p : Groups} {m clock : budget.Meter}
variable {xs : Blocks} {x : Block} {it j : Cursor Block}

theorem classify_stop (bad : m.failure ≠ none) (tail : Rest it.iter xs)
    (room : it.count.val + xs.length ≤ Usize.max) (p : Groups) (s : Reading)
    (g : graph.Graph) (env : scope.Scopes) (sys : signature.System) :
    ∃ b, signature.rounds.Reading.classify_loop it s g env sys m p.groups p.owners =
      .ok (s,g,b) ∧ b.failure ≠ none := by
  rw [signature.rounds.Reading.classify_loop]
  cases xs with
  | nil => exact ⟨m,by rw [last tail,bind_ok];rfl,bad⟩
  | cons x xs =>
    obtain ⟨j,step,_⟩ := RustM4.advance tail room
    obtain ⟨paid,b,cost,paidAt,keep⟩ := spend m (alloc.vec.Vec.len x)
    have stop : b.failure ≠ none := fun eq => bad ((keep bad).trans eq)
    have no : paid = false := by rw [paidAt];cases h : b.failure <;> simp_all
    exact ⟨b,by simp [step,cost,no],stop⟩

theorem classify_following (step : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Block) it = .ok (some (it.count,x),j))
    (charge : budget.Meter.spend m (alloc.vec.Vec.len x) = .ok (true,clock))
    {b : budget.Meter} (call : classifyNext s g env sys p it.count x clock = .ok (u,g',b)) :
    signature.rounds.Reading.classify_loop it s g env sys m p.groups p.owners =
      signature.rounds.Reading.classify_loop j u g' env sys b p.groups p.owners := by
  rw [signature.rounds.Reading.classify_loop.eq_def,step,bind_ok]
  obtain ⟨⟨wait,t⟩,test,rest⟩ := RustM4.returned call
  cases wait
  · have act : (do
        let cyc ← signature.rounds.has_internal sys (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref t.classes)
        signature.rounds.Reading.component t g env sys (alloc.vec.Vec.deref x) cyc clock) =
        .ok (u,g',b) := rest
    obtain ⟨cyc,flag,pass⟩ := RustM4.returned act
    simp [charge,test,flag,pass]
  have yes : (t,g,clock) = (u,g',b) := Result.ok_injective rest
  obtain ⟨rfl,more⟩ := Prod.mk.inj yes
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj more
  simp [charge,test]

end RustM4.Support
