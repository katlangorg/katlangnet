import Proofs.M4.ImportFiles

/-! Initial files and the updates that only extend request and pending
logs. An aggregate refusal sets the missing bit without adding a source. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

variable {rs : List Resource} {cap : Usize} {profile : reader.Profile}
  {base g : graph.Graph} {m n : modules.source.Modules} {units : List graph.Unit}

theorem Files.empty (blank : m.sources.val = []) (edges : m.splices.val = []) :
    Files rs cap profile base m base [] := by
  refine ⟨by rw [edges];exact .base,by simp [blank],by simp [blank],?_,?_⟩
  · intro _ _ entry
    have := entry.2
    simp [blank] at this
  intro _ _ _ _ entry
  have := entry.2
  simp [blank] at this

theorem Files.move (old : Files rs cap profile base m g units)
    (saved : n.sources = m.sources) (more : m.requests.val.Sublist n.requests.val)
    (events : n.splices = m.splices) (later : ∀ p ∈ m.deferred.val, p ∈ n.deferred.val) :
    Files rs cap profile base n g units := by
  have record : ∀ u s, Recorded n u s ↔ Recorded m u s := by
    intro u s
    simp only [Recorded,saved]
  have change : Extends m n :=
    ⟨fun _ _ h _ => ⟨_,(record _ _).mpr h,.refl _⟩,later⟩
  refine ⟨by rw [events];exact change.history old.history,
    by rw [saved];exact old.requests.trans more,by rw [saved];exact old.parsed,
    fun u s entry => old.rooted u s ((record _ _).mp entry),?_⟩
  exact fun i j x y a b => old.unique i j x y ((record _ _).mp a) ((record _ _).mp b)

end RustM4.SourceImage.Imported
