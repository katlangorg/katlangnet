import Relations.M4.SubmissionRecord
import Proofs.M4.BooleanInput
import Proofs.M4.HostMetadata
import Proofs.M4.Intern

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2

/-- All three host list copies visit the whole slice and preserve order. -/
theorem mapped {α β : Type} (f : Iter α → Vec β → Result (Vec β)) (toItem : α → β)
    (last : ∀ {it} (v : Vec β), Rest it [] → f it v = .ok v)
    (step : ∀ {it j x v w},
      core.slice.iter.IteratorSliceIter.next it = .ok (some x,j) →
      alloc.vec.Vec.push v (toItem x) = .ok w → f it v = f j w)
    (xs : Slice α) :
    ∃ ys, f ⟨xs,0⟩ (alloc.vec.Vec.new _) = .ok ys ∧ ys.val = xs.val.map toItem := by
  have walk {it vs} (tail : Rest it vs) (v : Vec β)
      (room : v.val.length + vs.length ≤ Usize.max) :
      ∃ ys, f it v = .ok ys ∧ ys.val = v.val ++ vs.map toItem := by
    induction vs generalizing it v with
    | nil => exact ⟨_,last v tail,by simp⟩
    | cons x vs ih =>
      obtain ⟨j,get,rest⟩ := more tail
      simp only [List.length_cons] at room
      obtain ⟨w,put,eq⟩ := RustM2.push v (toItem x) (by omega)
      obtain ⟨ys,run,ok⟩ := ih rest w (by simp [eq];omega)
      exact ⟨ys,(step get put).trans run,by simp [ok,eq]⟩
  simpa using walk (rest_start xs) (alloc.vec.Vec.new _) (by simp)

theorem word (s : host.Submission) (text : Slice U16) (known : Words.Indexed s.arena.names)
    (room : s.arena.names.words.val.length < Usize.max) :
    ∃ id t, host.Submission.name s text = .ok (id,t) ∧ Preserved s (.word text) id t := by
  obtain ⟨id,u,run,added⟩ := Words.intern known room text
  refine ⟨id,{s with arena := {s.arena with names := u}},by simp [host.Submission.name,run],
    rfl,added.old,added.name,?_,added.size⟩
  intro i spell
  exact (added.index.identifies _ _ _ _ spell added.name).mpr rfl

theorem rows (s : host.Submission) (xs : Vec graph.Node)
    (room : s.arena.rows.val.length < Usize.max) :
    ∃ id t, host.Submission.rows s xs = .ok (id,t) ∧ Preserved s (.rows xs) id t := by
  obtain ⟨v,push,eq⟩ := RustM2.push s.arena.rows xs room
  exact ⟨alloc.vec.Vec.len s.arena.rows,{s with arena := {s.arena with rows := v}},
    by simp [host.Submission.rows,graph.Graph.bundle,push],rfl,rfl,eq⟩

private theorem comparison_op (op : host.Comparison) :
    host.comparison op = .ok (comparison op) := by cases op <;> rfl

private theorem expression_term (g : graph.Graph) (e : host.Expr)
    (room : g.links.val.length < Usize.max) :
    ∃ v, host.term g e = .ok (written (alloc.vec.Vec.len g.links) e,{g with links := v}) ∧
      Links g e v := by
  cases e
  case Boolean b => exact ⟨g.links,boolean_input g b,rfl⟩
  case Binary op x y =>
    cases op <;> exact ⟨g.links,by simp [host.term,written,host.binary,infixKind],rfl⟩
  case Compare x steps =>
    obtain ⟨xs,run,eq⟩ := mapped host.term_loop link
      (by intro it v h;rw [host.term_loop,exhausted h,bind_ok];rfl)
      (by
        intro it j x v w get put
        rcases x with ⟨op,y⟩
        rw [host.term_loop,get,bind_ok]
        simp only [link] at put
        simp [comparison_op,put])
      (alloc.vec.Vec.deref steps)
    obtain ⟨v,push,eq'⟩ := RustM2.push g.links xs room
    exact ⟨v,by simp [host.term,written,core.slice.Slice.iter,run,push],
      xs,eq',by simpa using eq⟩
  all_goals exact ⟨g.links,rfl,rfl⟩

theorem expression (s : host.Submission) (e : host.Expr) (span : Option source.Span)
    (nodes : s.arena.nodes.val.length < Usize.max)
    (links : s.arena.links.val.length < Usize.max) :
    ∃ id t, host.Submission.expression s e span = .ok (id,t) ∧
      Preserved s (.expression e span) id t := by
  obtain ⟨v,term,ok⟩ := expression_term s.arena e links
  let row : graph.Expression :=
    ⟨written (alloc.vec.Vec.len s.arena.links) e,location span,location span⟩
  obtain ⟨w,push,eq⟩ := RustM2.push s.arena.nodes row nodes
  refine ⟨alloc.vec.Vec.len s.arena.nodes,{s with arena := {s.arena with links := v,nodes := w}},
    ?_,rfl,rfl,ok,eq⟩
  unfold row location at push
  simp [host.Submission.expression,term,Registration.site,graph.Graph.expression,push]

end RustM4.Host.Input
