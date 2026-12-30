import Proofs.M4.ImportOccurrences

/-! A successful splice has one direct import still to record in its
owner. A failed completion still has a splice but no outgoing edge
to add. The top-level importer has no row of its own. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source modules.acquire

variable {m n : Modules} {u j : graph.Unit} {s : Source}
    {l k : Loader}

def Owed (m : Modules) (owner child : graph.Unit) :=
  ∀ i x, Recorded m i x →
    x.imports.val ++ (if i = owner then [child] else []) = direct m i

theorem Events.splice (known : Events m) (entry : Recorded m u s)
    (table : n.sources = m.sources) {e : Splice} (unit : e.unit = u)
    (add : n.splices.val = m.splices.val ++ [e]) : Events n := by
  intro event mem
  rw [add] at mem
  simp only [Recorded,table]
  rcases List.mem_append.mp mem with old|here
  · exact known _ old
  obtain rfl := List.mem_singleton.mp here
  rw [unit]
  exact ⟨_,entry⟩

theorem ExactImports.splice (ok : ExactImports m) (entry : Recorded m u s)
    (table : n.sources = m.sources) {e : Splice} (unit : e.unit = u)
    (add : n.splices.val = m.splices.val ++ [e]) (i : graph.Unit) (x : Source)
    (read : Recorded n i x) :
    direct n i = x.imports.val ++ (if i = e.owner ∧ s.completed = true then [u] else []) := by
  have old := ok i x (by simpa only [Recorded,table] using read)
  rw [old]
  unfold direct
  rw [add,table,List.filterMap_append]
  by_cases eq : i = e.owner
  · cases done : s.completed <;> simp [eq,unit,entry.2,done]
  simp [eq,Ne.symm eq]

theorem ExactImports.paid (ok : ExactImports m) (entry : Recorded m u s)
    (ready : s.completed = true) (table : l.state.sources = m.sources)
    {e : Splice} (unit : e.unit = u) (add : l.state.splices.val = m.splices.val ++ [e]) :
    Owed l.state e.owner u := by
  intro i x read
  simpa only [ready,and_true] using (ok.splice entry table unit add i x read).symm

theorem ExactImports.unpaid (ok : ExactImports m) (entry : Recorded m u s)
    (failed : s.completed = false) (table : n.sources = m.sources)
    {e : Splice} (unit : e.unit = u) (add : n.splices.val = m.splices.val ++ [e]) :
    ExactImports n := by
  intro i x read
  simpa [failed] using (ok.splice entry table unit add i x read).symm

theorem Owed.record (ok : Owed l.state j u) (known : Events l.state)
    (append : Direct l k j u) : ExactImports k.state := by
  cases append with
  | top =>
    intro i x read
    simpa [read.1] using ok i x read
  | @edge owner _ a imports entry more =>
    intro i x read
    have same := direct_update (t := {a with imports}) known entry (.inl rfl) i
    refine Eq.trans ?_ same.symm
    rcases read_after entry _ read with ⟨rfl,rfl⟩|⟨ne,old⟩
    · change imports.val = _
      rw [more]
      simpa using ok _ _ entry
    simpa [ne] using ok _ _ old

end RustM4.SourceImage.Imported
