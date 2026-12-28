import Proofs.M4.Tally

/-! Adding the identity updates the two projections together. The
remaining work still has the original duplicate and alias tables. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order} {p : Part}
    {i : graph.Instance} {a : graph.Algorithm} {owner : Bool}

/-- The continuation after the identity insertion in Order.record.
All lookup and write operations are the extracted operations. -/
def suffix (s : Order) (g : graph.Graph) (a : graph.Algorithm) (i : graph.Instance) :
    Result Order := do
  let t ← includeHead s g i
  admission.order.Order.record_loop ⟨alloc.vec.Vec.deref a.properties,0⟩ t g i

def identity (owner : Bool) (a : graph.Algorithm) (i : graph.Instance) : Option Step :=
  if owner then match a.kind with
    | .Native _ => none
    | _ => some (i,a.identity)
  else none

structure Stamped (g : graph.Graph) (d : Network) (xs : List Part) (p : Part) (s : Order) : Prop where
  ids : Log g (xs ++ [p]) s.before s.repeated s.identities
  members : Names g xs s
  heads : Bounded s.heads xs.length
  shared : ∃ repeated, Tracked d s.shared repeated
  holds : Holds g d xs s

private theorem skipped (body : g.bodies.val[i.val]? = some a)
    (blank : identity owner a i = none) (s : Order) :
    admission.order.Order.record s g i owner = suffix s g a i := by
  have read := (body_iff g i a).mpr body
  rw [admission.order.Order.record,read,bind_ok]
  cases owner <;> cases shape : a.kind <;>
    simp [identity,shape] at blank <;>
    simp [suffix,includeHead,core.slice.Slice.iter] <;> rfl

private theorem submitted {j b u} (body : g.bodies.val[i.val]? = some a)
    (written : identity owner a i = some (i,a.identity))
    (put : scope.Index.insert s.identities a.identity 0#usize () = .ok (b,j))
    (add : alloc.vec.Vec.push s.before i = .ok u) :
    admission.order.Order.record s g i owner =
      suffix {s with before := u, identities := j, repeated := if b then s.repeated else true}
        g a i := by
  have read := (body_iff g i a).mpr body
  rw [admission.order.Order.record,read,bind_ok]
  cases owner <;> cases shape : a.kind <;>
    simp [identity,shape] at written <;>
    cases b <;> simp [put,add,suffix,includeHead,core.slice.Slice.iter] <;> rfl

theorem stamp (t : Tally g d xs s)
    (room : xs.length < Usize.max) (body : g.bodies.val[i.val]? = some a)
    (eq : written g p = identity owner a i) :
    ∃ r, admission.order.Order.record s g i owner = suffix r g a i ∧
      Stamped g d xs p r ∧ r.after = s.after ∧ r.shared = s.shared := by
  by_cases absent : identity owner a i = none
  · exact ⟨s,skipped body absent _,⟨t.ids.skip (eq.trans absent),t.members,t.heads,t.shared,t.holds⟩,rfl,rfl⟩
  have hit : identity owner a i = some (i,a.identity) := by
    cases owner <;> cases shape : a.kind <;> simp [identity,shape] at absent ⊢
  obtain ⟨b,j,u,put,add,log⟩ := t.ids.add (eq.trans hit) room
  exact ⟨_,submitted body hit put add,
    ⟨log,⟨t.members.valid,t.members.size,t.members.first,t.members.known⟩,t.heads,t.shared,
      ⟨t.holds.heads,t.holds.names,t.holds.seen,t.holds.inner⟩⟩,rfl,rfl⟩

end RustM4.Admit.Walk
