import Proofs.M4.SourceCopyEntry
import Proofs.M4.SourceCopyContents

/-! Entering a selected body needs only its original record, the saved
rows and the records of its members. The remaining loop sees precisely
the written body handles, even if an earlier entry shares one. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

/-- After the two row lists have been queued, the loop receives the
members followed by the arms. This is the actual iterator of enter. -/
theorem enter_children {g : graph.Graph} {text : Slice materialization.Original}
    {i : graph.Instance} {o : materialization.Original} {a : graph.Algorithm}
    {v u : alloc.vec.Vec graph.Node} {c : Copies} {xs : List materialization.copy.Task}
    (saved : text.val[i.val]? = some o)
    (output : g.rows.val[o.output.val]? = some v)
    (opens : g.rows.val[o.opens.val]? = some u)
    (work : Stack c.work xs)
    (space : xs.length + 1 + v.val.length + u.val.length ≤ Usize.max)
    (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (room : a.properties.val.length + a.arms.val.length ≤ Usize.max) :
    ∃ w it, Stack w (u.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs) ∧
      RustM2.Rest it ((a.properties.val.filterMap fun m => g.members.val[m.val]?.map (·.body)) ++
        a.arms.val.map (·.body)) ∧
      Copies.enter c g text i = Copies.enter_loop it {c with work := w} g := by
  obtain ⟨w,order,run⟩ := enter_rows saved output opens work space
  obtain ⟨children,call,eq⟩ := source_copy_contents read members room
  have rest := RustM2.rest_start (alloc.vec.Vec.deref children)
  rw [RustM2.deref_val,eq] at rest
  refine ⟨w,_,order,rest,?_⟩
  rw [run,call,bind_ok,core.slice.Slice.iter,bind_ok]

end RustM4.Clauses
