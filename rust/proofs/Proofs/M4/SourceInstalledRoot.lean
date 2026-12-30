import Proofs.M4.SourceChildRecord

/-! Every installed root remains in range. The write of the module
tag is the witness for a new unit. A later source installation adds
a suffix and neither form of splice removes a body. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {rs : List SourceImage.Resource} {m : modules.source.Modules}
  {base g h : graph.Graph} {units : List graph.Unit} {events : List modules.source.Splice}
  {u : graph.Unit} {s : modules.source.Source} {id : graph.Instance}

private theorem body_size {i unit} (mark : Marked g h i unit) :
    h.bodies.val.length = g.bodies.val.length := by
  obtain ⟨_,_,_,rfl,write⟩ := mark
  simp [write]

private theorem splice_bodies {node holder} (edit : Replacement g h node holder id) :
    h.bodies = g.bodies := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> rfl

theorem installed_root (history : History rs m base g units events)
    (entry : Recorded m u s) (root : s.root = some id) (mem : u ∈ units) :
    id.val < g.bodies.val.length := by
  induction history with
  | base => cases mem
  | words _ _ ih => exact ih mem
  | pending _ _ edit ih =>
    rw [body_size edit]
    exact ih mem
  | source _ _ latest _ mounted _ added tagged ih =>
    rw [body_size tagged]
    rcases List.mem_append.mp mem with old | new
    · have kept := added.2.2.1.2.2.1 _ _ (List.getElem?_eq_getElem (ih old))
      exact (List.getElem?_eq_some_iff.mp kept).choose
    cases List.mem_singleton.mp new
    cases Option.some.inj (entry.2.symm.trans latest.2)
    cases Option.some.inj (root.symm.trans mounted)
    obtain ⟨_,_,read,_⟩ := tagged
    exact (List.getElem?_eq_some_iff.mp read).choose
  | splice _ _ _ replace ih =>
    obtain ⟨_,_,_,_,_,_,_,edit,_⟩ := replace
    rw [splice_bodies edit]
    exact ih mem

theorem file_root {cap profile} (files : Files rs cap profile base m g units)
    (entry : Recorded m u s) (root : s.root = some id) : id.val < g.bodies.val.length :=
  installed_root files.history entry root (files.rooted _ _ entry (by simp [root]))

end RustM4.SourceAdmission.SourceBranches
