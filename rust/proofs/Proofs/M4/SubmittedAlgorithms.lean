import Proofs.M4.SubmittedBranches

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2 Registration

private def skeleton (x : host.Algorithm) (arms : Vec graph.Arm) : graph.Algorithm :=
  {payload x (alloc.vec.Vec.new _) arms with
    opens := 0#usize,parent := none,properties := alloc.vec.Vec.new _}

private def finish (s : host.Submission) (x : host.Algorithm) (id : Usize) (g : graph.Graph) :
    Result (Usize × host.Submission) := do
  let (t,w) ← host.declare g s.access id x.scope
  .ok (id,{s with arena := t,access := w,invalid := invalid s x})

private theorem complete {s : host.Submission} {x : host.Algorithm} {id : Usize}
    {g : graph.Graph} {arms : Vec graph.Arm}
    (exactArms : arms.val = branches x.body)
    (earlier : g = {s.arena with
      bodies := g.bodies, next_identity := RustM3.Layout.inc s.arena.next_identity})
    (last : Last g s.arena.bodies.val id (skeleton x arms))
    (fresh : s.arena.next_identity.val < Usize.max)
    (members : s.arena.members.val.length + x.scope.declarations.val.length ≤ Usize.max)
    (access : s.access.val.length + x.scope.declarations.val.length ≤ Usize.max)
    (route : host.Submission.algorithm s x = finish s x id g) :
    ∃ i t, host.Submission.algorithm s x = .ok (i,t) ∧ Preserved s (.algorithm x) i t := by
  have same : g.members = s.arena.members := by rw [earlier]
  obtain ⟨t,b,run,published⟩ := Registration.declare (v := s.access) last x.scope
    (by rw [same]; exact members) (by simp [skeleton]) access
  obtain ⟨ids,exactAt,order⟩ := published.slots
  have shape : {skeleton x arms with
      opens := x.scope.opens,parent := x.scope.parent,properties := ids} = payload x ids arms := by
    rcases x with ⟨key,l,body⟩
    cases body <;> rfl
  have next : t.next_identity = RustM3.Layout.inc s.arena.next_identity := by
    rw [published.same.eq,earlier]
  refine ⟨id,{s with arena := t,access := b,invalid := invalid s x},
    by simp [route,finish,run],rfl,?_,?_,last.id,⟨ids,arms,?_,?_,exactArms⟩,
    by simpa [same] using published.members,published.metadata⟩
  · change t = {s.arena with next_identity := t.next_identity,bodies := t.bodies,members := t.members}
    conv => lhs;rw [published.same.eq,earlier]
    rw [next]
  · exact (congrArg UScalar.val next).trans (RustM3.Layout.inc_val _ fresh)
  · rw [shape] at exactAt
    exact exactAt.sto
  · simpa [skeleton,same] using order

private def initialKind : host.Body → graph.Definition
  | .User _ explicit _ => if explicit then .Written else .Inferred
  | _ => .Written

theorem algorithm (s : host.Submission) (x : host.Algorithm)
    (room : s.arena.bodies.val.length < Usize.max)
    (fresh : s.arena.next_identity.val < Usize.max)
    (members : s.arena.members.val.length + x.scope.declarations.val.length ≤ Usize.max)
    (access : s.access.val.length + x.scope.declarations.val.length ≤ Usize.max) :
    ∃ i t, host.Submission.algorithm s x = .ok (i,t) ∧ Preserved s (.algorithm x) i t := by
  rcases x with ⟨key,l,body⟩
  let id := alloc.vec.Vec.len s.arena.bodies
  obtain ⟨v,slot,seq⟩ := Lowering.slot s.arena (initialKind body) room
  let a := Lowering.unused s.arena.next_identity (initialKind body)
  have last : Last (Lowering.reserved s.arena v) s.arena.bodies.val id a := ⟨rfl,seq⟩
  let one := {a with identity := key}
  let both := {one with written := key}
  have first := last.put one
  have ready := first.put both
  cases body with
  | User ps explicit rows =>
    let parameters := {both with parameters := ps}
    have third := ready.put parameters
    have writtenAt := third.put {parameters with output := rows}
    refine complete (s := s) (x := ⟨key,l,.User ps explicit rows⟩) (arms := alloc.vec.Vec.new _)
      rfl ?_ writtenAt fresh members access ?_
    · rfl
    cases explicit <;>
      simp only [initialKind,host.Submission.algorithm,bind_ok,uncurry_apply_pair,
        ite_true,Bool.false_eq_true,ite_false] at slot ⊢
    all_goals
      rw [slot,bind_ok,uncurry_apply_pair,Lowering.edit last.get,bind_ok,uncurry_apply_pair,
        Lowering.edit first.get,bind_ok,uncurry_apply_pair]
      rw [Lowering.edit ready.get,bind_ok,uncurry_apply_pair,Lowering.edit third.get,bind_ok,uncurry_apply_pair]
      rfl
  | Alias target ref =>
    have aliasAt := ready.put {both with kind := .Alias target ref false}
    refine complete (s := s) (x := ⟨key,l,.Alias target ref⟩) (arms := alloc.vec.Vec.new _)
      rfl ?_ aliasAt fresh members access ?_
    · rfl
    simp only [initialKind,host.Submission.algorithm,bind_ok,uncurry_apply_pair] at slot ⊢
    rw [slot,bind_ok,uncurry_apply_pair,Lowering.edit last.get,bind_ok,uncurry_apply_pair]
    rw [Lowering.edit first.get,bind_ok,uncurry_apply_pair,Lowering.edit ready.get,bind_ok,uncurry_apply_pair]
    rfl
  | Conditional xs =>
    have atFamily := ready.put {both with kind := .Family}
    obtain ⟨g,arms,run,prior,done,eq⟩ :=
      branch_list (rest_start (alloc.vec.Vec.deref xs)) atFamily (by simp [both,one,a,Lowering.unused])
    have kept : arms.val = xs.val.map clause := by
      simpa [both,one,a,Lowering.unused] using eq
    refine complete (s := s) (x := ⟨key,l,.Conditional xs⟩) (g := g) (arms := arms)
      kept prior done fresh members access ?_
    simp only [initialKind,host.Submission.algorithm,bind_ok,uncurry_apply_pair] at slot ⊢
    rw [slot,bind_ok,uncurry_apply_pair,Lowering.edit last.get,bind_ok,uncurry_apply_pair]
    rw [Lowering.edit first.get,bind_ok,uncurry_apply_pair]
    cases h : l.declarations.val <;>
      simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,h,finish,invalid,core.slice.Slice.iter] <;>
      rw [Lowering.edit ready.get,bind_ok,uncurry_apply_pair,run,bind_ok]

end RustM4.Host.Input
