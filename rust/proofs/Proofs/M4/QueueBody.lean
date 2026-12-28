import Proofs.M4.AttachBody

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {a : graph.Algorithm}
variable {p : prelude.Prelude} {e : scope.Entry} {l outer : scope.Level}
variable {w : Work} {ts : List scope.Task}

theorem queue_body (p : prelude.Prelude) (fresh : Fresh g s e a l outer ts)
    {t : scope.Scopes} {v : scope.Level}
    (here : t.levels.val[e.body.val]? = some v) (written : Written g e.body v.written.val)
    (stack : Stack w ts) :
    ∃ z jobs, queued t g p w e a = .ok ⟨t,z,p⟩ ∧ Stack z (jobs ++ ts) ∧
      adopted g e v.written.val a jobs := by
  have capacity := fresh.tasks
  obtain ⟨_,_,_,holders,_⟩ := fresh.rows
  by_cases familyKind : a.kind = .Family
  · simp [familyKind] at capacity
    simpa [queued,family,familyKind,adopted] using
      queue_branches t p e.parent fresh.body stack capacity
  have ordinary : ∃ targets, containsRows g a.opens targets ∧ ∀ rows, Written g e.body rows →
        ts.length + rows.length + a.properties.val.length + targets.length ≤ Usize.max := by
    cases how : a.kind <;> simp [how] at capacity familyKind <;> exact capacity
  obtain ⟨targets,stored,size⟩ := ordinary
  obtain ⟨z,run,ok⟩ := queue_children p here fresh.body holders stored stack (size _ written)
  refine ⟨z,_,?_,ok,?_⟩
  · cases how : a.kind <;> simp [how] at familyKind <;> simp [queued,family,how] <;> exact run
  · cases how : a.kind <;> simp [how] at familyKind <;>
      simp only [adopted,how] <;> exact ⟨targets,stored,rfl⟩

end RustM4.Ownership
