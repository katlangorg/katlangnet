import Proofs.M4.DiscoverChildren

/-! A body contributes its opens followed by the clause bodies of
a family, or by the properties and output rows of an ordinary body.
The reversed pushes put the opens first in both cases. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover RustM2 Ownership Configured.Absent

variable {g : graph.Graph} {s : Scan} {xs : List Job} {b : graph.Instance}
  {a : graph.Algorithm}

def rowJobs (g : graph.Graph) (r : graph.Rows) :=
  ((g.rows.val[r.val]?.map (·.val)).getD []).map Job.row

def contents (g : graph.Graph) (a : graph.Algorithm) :=
  rowJobs g a.opens ++ match a.kind with
    | .Family => a.arms.val.map armJob
    | _ => a.properties.val.map (propJob g) ++ rowJobs g a.output

private theorem bundle (c : Context) {r : graph.Rows} (inside : r.val < g.rows.val.length)
    (h : Holds s.work xs) (room : xs.length + (rowJobs g r).length ≤ Usize.max) :
    Scheduled s (rowJobs g r ++ xs) (Scan.rows s g r c) := by
  obtain ⟨ns,get⟩ := element inside
  have access : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref ns) := by
    simp [graph.Graph.bundle_items,fetch,get]
  rw [Scan.rows,access,bind_ok]
  simpa [rowJobs,get] using rows (s := s) c (alloc.vec.Vec.deref ns) h
    (by simpa [rowJobs,get] using room)

theorem body (links : Edges g) (safe : Readable g) (c : Context)
    (read : g.bodies.val[b.val]? = some a)
    (h : Holds s.work xs) (room : xs.length + (contents g a).length ≤ Usize.max) :
    Scheduled s (contents g a ++ xs) (Scan.body s g b c) := by
  have mem := List.mem_of_getElem? read
  let below : Context := {c with level := core.num.Usize.saturating_add c.level 1#usize}
  let openCtx : Context := {below with allowed := true, holder := none}
  rw [Scan.body,(Admit.body_iff ..).mpr read,bind_ok]
  by_cases family : a.kind = .Family
  · simp [contents,family] at room
    obtain ⟨q,run,ok⟩ := clauses (s := s) c read h (by omega)
    obtain ⟨u,last,done⟩ := bundle (s := {s with work := q}) openCtx (safe.opens _ mem) ok
      (by simp only [List.length_append,List.length_map];omega)
    refine ⟨u,?_,by simpa [contents,family] using done⟩
    simp only [family,bind_ok,↓reduceIte,run,Context.with,Context.below,lift]
    exact last
  have ordinary : contents g a = rowJobs g a.opens ++
      (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
    unfold contents
    split <;> first | contradiction | rfl
  rw [ordinary] at room ⊢
  simp only [List.length_append,List.length_map] at room
  obtain ⟨p,output,rowsOk⟩ := bundle (s := s) below (safe.outputs _ mem) h (by omega)
  obtain ⟨q,props,ok⟩ := properties (s := {s with work := p}) links safe c read rowsOk
    (by simp only [List.length_append];omega)
  obtain ⟨u,last,done⟩ := bundle (s := {s with work := q}) openCtx (safe.opens _ mem) ok
    (by simp only [List.length_append,List.length_map];omega)
  refine ⟨u,?_,by simpa using done⟩
  unfold below at output
  cases kind : a.kind <;> first | contradiction |
    (simp only [bind_ok,↓reduceIte,Bool.false_eq_true,Context.with,Context.below,lift,output,props]
     exact last)

end RustM4.SourceImage.Discovery
