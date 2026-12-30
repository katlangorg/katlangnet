import Proofs.M4.ImportCompletion

/-! A direct import is one occurrence in the splice log. Completing
a previously unspliced unit must not turn an earlier failed load into
an extra occurrence, even if the two units have the same URL. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source

def Events (m : Modules) :=
  ∀ e ∈ m.splices.val, ∃ t, Recorded m e.unit t

def ExactImports (m : Modules) :=
  ∀ u s, Recorded m u s → s.imports.val = direct m u

variable {m n : Modules} {u j : graph.Unit} {s t : Source}
    {rs : List Resource} {cap : Usize} {profile : reader.Profile}
    {base g : graph.Graph} {units : List graph.Unit}

private theorem recorded_events {es} (run : History rs m base g units es) :
    ∀ e ∈ es, ∃ t, Recorded m e.unit t := by
  induction run with
  | base => simp
  | words _ _ ih | pending _ _ _ ih | source _ _ _ _ _ _ _ _ ih => exact ih
  | splice _ _ _ step ih =>
    intro e mem
    rcases List.mem_append.mp mem with old|here
    · exact ih e old
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨_,_,_,entry,_⟩ := step
    exact ⟨_,entry⟩

theorem Files.events (valid : Files rs cap profile base m g units) : Events m :=
  recorded_events valid.history

theorem ExactImports.empty (blank : m.sources.val = []) : ExactImports m := by
  intro _ _ entry
  have := entry.2
  simp [blank] at this

theorem ExactImports.move (ok : ExactImports m) (table : n.sources = m.sources)
    (log : n.splices = m.splices) : ExactImports n := by
  intro i x read
  simp only [direct,log,table]
  exact ok i x (by simpa only [Recorded,table] using read)

private theorem map_same {α β} {f g : α → Option β} {es : List α}
    (same : ∀ e ∈ es, f e = g e) : es.filterMap f = es.filterMap g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filterMap_cons,same e List.mem_cons_self,
      ih (fun a mem => same a (List.mem_cons_of_mem _ mem))]

theorem direct_preserved (known : Events m) (log : n.splices = m.splices)
    (keep : ∀ e ∈ m.splices.val, ∀ x, Recorded m e.unit x →
      ∃ y, Recorded n e.unit y ∧ y.completed = x.completed) (i : graph.Unit) :
    direct n i = direct m i := by
  unfold direct
  rw [log]
  apply map_same
  intro e mem
  obtain ⟨x,prior⟩ := known e mem
  obtain ⟨y,now,eq⟩ := keep e mem x prior
  simp only [prior.2,now.2,eq]

theorem Events.update (known : Events m) (entry : Recorded m u s) (t : Source) :
    Events (replace m u t) := by
  intro e mem
  obtain ⟨x,read⟩ := known e mem
  by_cases eq : e.unit = u
  · rw [eq]
    exact ⟨_,written entry t⟩
  exact ⟨_,other entry read eq t⟩

theorem direct_update (known : Events m) (entry : Recorded m u s)
    (same : t.completed = s.completed ∨ ¬∃ e ∈ m.splices.val, e.unit = u)
    (i : graph.Unit) : direct (replace m u t) i = direct m i := by
  apply direct_preserved (n := replace m u t) known rfl
  intro e mem x read
  by_cases eq : e.unit = u
  · rw [eq] at read ⊢
    cases Option.some.inj (entry.2.symm.trans read.2)
    exact ⟨_,written entry t,same.resolve_right (fun no => no ⟨e,mem,eq⟩)⟩
  exact ⟨_,other entry read eq t,rfl⟩

theorem ExactImports.update (ok : ExactImports m) (known : Events m) (entry : Recorded m u s)
    (list : t.imports = s.imports)
    (same : t.completed = s.completed ∨ ¬∃ e ∈ m.splices.val, e.unit = u) :
    ExactImports (replace m u t) := by
  intro i x now
  rw [direct_update known entry same]
  rcases read_after entry _ now with ⟨rfl,rfl⟩|⟨_,prior⟩
  · rw [list]
    exact ok _ _ entry
  exact ok _ _ prior

end RustM4.SourceImage.Imported
