import Proofs.M4.SourceCopySlots
import Proofs.M4.RootSlot
import Proofs.M4.GateAdmission
import Relations.M4.WrittenLabels

/-! A host can copy one block many times. Each copy retains a written
property list and a written arm list. Their individual bounds, unlike
their sum, survive the edits. No identity or member lookup is equated. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

structure CopyPayload (g h : graph.Graph) : Prop where
  levels : h.levels.val.length = g.levels.val.length
  rows : h.rows = g.rows
  patterns : h.patterns = g.patterns
  links : h.links = g.links
  origins : ∀ b ∈ h.bodies.val, ∃ a ∈ g.bodies.val,
    b.properties = a.properties ∧ b.arms = a.arms

namespace CopyPayload

variable {g h u : graph.Graph}

theorem trans (first : CopyPayload g h) (next : CopyPayload h u) : CopyPayload g u := by
  refine ⟨next.levels.trans first.levels,next.rows.trans first.rows,
    next.patterns.trans first.patterns,next.links.trans first.links,?_⟩
  intro b hit
  obtain ⟨a,prior,fields,arms⟩ := next.origins b hit
  obtain ⟨x,seen,old,branches⟩ := first.origins a prior
  exact ⟨x,seen,fields.trans old,arms.trans branches⟩

theorem keys {acc : Slice host.Access} (frame : CopyPayload g h)
    (room : Written.Keys.Room g acc) : Written.Keys.Room h acc := by
  refine ⟨?_,?_,by rw [frame.patterns];exact room.patterns,
    by rw [frame.links];exact room.comparisons⟩
  · intro b hit
    obtain ⟨a,seen,eq,_⟩ := frame.origins b hit
    rw [eq]
    exact room.declarations a seen
  intro b hit
  obtain ⟨a,seen,_,eq⟩ := frame.origins b hit
  rw [eq]
  exact room.branches a seen

theorem wrapper {i v} (call : admission.check_root g i = .ok (v,h)) : CopyPayload g h := by
  obtain ⟨same,_,shape,_⟩ := Access.admission_frame call
  refine ⟨same,by rw [shape],by rw [shape],by rw [shape],?_⟩
  rw [shape]
  exact fun b hit => ⟨b,hit,rfl,rfl⟩

theorem copied (a : graph.Algorithm) : graph.Algorithm.copied a = .ok a := by
  simp only [graph.Algorithm.copied,copy_all,bind_ok]

private theorem bodies {it : Iter graph.Algorithm} {xs : List graph.Algorithm}
    {v w : Vec graph.Algorithm} (tail : Rest it xs)
    (call : graph.Graph.fork_loop1 it v = .ok w) : w.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil =>
    rw [graph.Graph.fork_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [graph.Graph.fork_loop1,get,bind_ok] at call
    simp only [uncurry_apply_pair,copied,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    simp [ih rest call,Access.Root.appended put]

theorem fork (run : graph.Graph.fork g = .ok h) : CopyPayload g h := by
  obtain ⟨levels,_,rows,links,patterns,_⟩ := fork_tables run
  refine ⟨by rw [levels],rows,patterns,links,?_⟩
  simp only [graph.Graph.fork,copy_all,copy_table,core.slice.Slice.iter,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,call,run⟩ := returned run
  cases Result.ok_injective run
  have eq : v.val = g.bodies.val := by simpa using bodies (rest_start _) call
  intro b hit
  exact ⟨b,eq ▸ (show b ∈ v.val from hit),rfl,rfl⟩

end CopyPayload
end RustM4.Clauses
