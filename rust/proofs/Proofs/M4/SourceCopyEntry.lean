import Proofs.M4.SourceCopyRows

/-! Entering a selected body queues its close, output and opens.
Only then does the production traversal reach the inner bodies. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

/-- Both bundles come from the saved text. Count the close once and
keep the order seen by the next pop, including repeated nodes. -/
theorem enter_rows {g : graph.Graph} {text : Slice materialization.Original}
    {i : graph.Instance} {o : materialization.Original}
    {v u : alloc.vec.Vec graph.Node} {c : Copies} {xs : List materialization.copy.Task}
    (saved : text.val[i.val]? = some o)
    (output : g.rows.val[o.output.val]? = some v)
    (opens : g.rows.val[o.opens.val]? = some u)
    (work : Stack c.work xs)
    (space : xs.length + 1 + v.val.length + u.val.length ≤ Usize.max) :
    ∃ w, Stack w (u.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs) ∧
      Copies.enter c g text i = (do
        let inner ← materialization.copy.contents g i
        let it ← core.slice.Slice.iter (alloc.vec.Vec.deref inner)
        Copies.enter_loop it {c with work := w} g) := by
  obtain ⟨p,push,close⟩ := work.push (.Close i) (by omega)
  obtain ⟨q,first,visits⟩ := source_copy_rows (c := {c with work := p})
    output close (by simp only [List.length_cons]; omega)
  obtain ⟨w,second,all⟩ := source_copy_rows (c := {c with work := q})
    opens visits (by simp only [List.length_append,List.length_map,List.length_cons]; omega)
  have read : materialization.copy.written text i = .ok o := by
    simp [materialization.copy.written,fetch,saved]
  refine ⟨w,by simpa only [List.append_assoc] using all,?_⟩
  rw [Copies.enter,read,bind_ok,push,bind_ok,first,bind_ok,second,bind_ok]

end RustM4.Clauses
