import Relations.M4.SubmissionRecord
import Proofs.M4.HostProperties

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2 Registration

private theorem code (b : host.Builtin) :
    core.convert.num.FromUsizeU8.from (UScalar.cast .U8 (read_discriminant b)) = builtinId b := by
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromUsizeU8.from_val_eq]
  cases b <;> rfl

private theorem proceed {α β} {x : Result α} {f : α → Result β} {y : Result β}
    (i : α) (h : x = .ok i) (body : f i = y) : Aeneas.Std.bind x f = y := by
  rw [h,bind_ok,body]

theorem builtin (s : host.Submission) (b : host.Builtin)
    (room : s.arena.bodies.val.length < Usize.max) (fresh : s.arena.next_identity.val < Usize.max) :
    ∃ id t, host.Submission.builtin s b = .ok (id,t) ∧ Preserved s (.builtin b) id t := by
  let id := alloc.vec.Vec.len s.arena.bodies
  let k := graph.Definition.Native (contract b)
  obtain ⟨v,slot,seq⟩ := Lowering.slot s.arena k room
  let a := Lowering.unused s.arena.next_identity k
  have last : Last (Lowering.reserved s.arena v) s.arena.bodies.val id a := ⟨rfl,seq⟩
  let one := {a with identity := builtinId b}
  let g := Lowering.put (Lowering.reserved s.arena v) id one
  let t := Lowering.put g id (native b)
  have inserted : Last t s.arena.bodies.val id (native b) := (last.put one).put _
  refine ⟨id,{s with arena := t},?_,rfl,RustM3.Layout.inc_val _ fresh,rfl,inserted.sto⟩
  rw [host.Submission.builtin.eq_def]
  apply proceed (contract b)
  · cases b <;> rfl
  change graph.Graph.slot s.arena (.Native (contract b)) = _ at slot
  simp only [slot,bind_ok,uncurry_apply_pair,lift,code]
  rw [Lowering.edit last.get,bind_ok,uncurry_apply_pair,Lowering.edit (last.put one).get,
    bind_ok,uncurry_apply_pair]
  rfl

theorem branch_list {it xs g old id a} (tail : Rest it xs)
    (last : Last g old id a) (space : a.arms.val.length + xs.length ≤ Usize.max) :
    ∃ u v, host.Submission.algorithm_loop it g id = .ok u ∧
      u = {g with bodies := u.bodies} ∧ Last u old id {a with arms := v} ∧
      v.val = a.arms.val ++ xs.map clause := by
  induction xs generalizing it g a with
  | nil =>
    exact ⟨g,a.arms,by rw [host.Submission.algorithm_loop,exhausted tail,bind_ok];rfl,rfl,
      last,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at space
    obtain ⟨w,put,eq⟩ := RustM2.push a.arms (clause x) (by omega)
    obtain ⟨u,v,run,unchanged,ready,order⟩ :=
      ih rest (last.put {a with arms := w}) (by simp [eq];omega)
    refine ⟨u,v,?_,unchanged,ready,by simpa [eq] using order⟩
    rw [host.Submission.algorithm_loop,get,bind_ok]
    simp only [Lowering.edit last.get,bind_ok,uncurry_apply_pair]
    unfold clause at put
    rw [put,bind_ok]
    exact run

end RustM4.Host.Input
