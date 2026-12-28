import Proofs.M4.ClassifiedTail

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {h : Table} {d : Domain} {a : Assignment} {s base : Reading} {decode : Decode}
variable {sys : signature.System} {prior : List Key} {atKey : Home} {ready : Ready}
variable {env : scope.Scopes} {g : graph.Graph} {p : Groups}
variable {xs : Blocks} {it : Cursor Block}

theorem classify_loop (index : Ownership.Aligned p.owners) (addr : Located p atKey)
    (policy : PerGroup h d sys env ready decode a base atKey) (order : KeyOrder h d)
    (marked : List.Forall₂ (Value base) d.links.val a.values.val)
    (valid : ready g s) (sweep : Sweep h d decode a base s prior)
    (tail : Rest it.iter xs) (room : it.count.val + xs.length ≤ Usize.max)
    (sched : Schedule sys d base atKey it.count.val prior xs) (m : budget.Meter) :
    ∃ t g' b, signature.rounds.Reading.classify_loop it s g env sys m p.groups p.owners =
      .ok (t,g',b) ∧ (b.failure = none → ready g' t ∧ Rounds.valid t d.keys.val ∧
        Independent d.links.val h.bits a t ∧
        (Complete a.values.val → (stateView h d decode ready).computed a t)) := by
  induction xs generalizing it prior g s m with
  | nil =>
    cases sched with
    | done cover =>
      rw [signature.rounds.Reading.classify_loop,last tail,bind_ok]
      exact ⟨s,g,m,rfl,fun _ => ⟨valid,sweep.size.valid,sweep.final order cover ready⟩⟩
  | cons x xs ih =>
    cases sched with
    | next bound rest =>
      obtain ⟨j,step,next,pos⟩ := RustM4.advance tail room
      have enough : j.count.val + xs.length ≤ Usize.max := by
        simp only [List.length_cons] at room
        omega
      obtain ⟨paid,b,cost,paidAt,_⟩ := spend m (alloc.vec.Vec.len x)
      cases paid
      · have stop : b.failure ≠ none := fun eq => by simp [eq] at paidAt
        exact ⟨s,g,b,by rw [signature.rounds.Reading.classify_loop];simp [step,cost],
          fun clear => False.elim (stop clear)⟩
      obtain ⟨u,h',c,run,ok⟩ := next_group (x := x) (i := it.count) index addr policy marked
        valid sweep bound (Option.isNone_iff_eq_none.mp paidAt.symm)
      rw [classify_following step cost run]
      by_cases good : c.failure = none
      · obtain ⟨current,work⟩ := ok good
        exact ih current work next enough (by rw [pos];exact rest) c
      obtain ⟨clock,run,final⟩ := classify_stop good next enough p u h' env sys
      exact ⟨u,h',clock,run,fun clear => False.elim (final clear)⟩

end RustM4.Support
