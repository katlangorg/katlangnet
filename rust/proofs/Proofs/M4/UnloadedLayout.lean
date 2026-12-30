import Proofs.M4.AcquiredWalk
import Proofs.M4.UnloadedLinks

/-! No change in the body graph, whether the resource table is
absent or only contributed spellings. Take all size information
from the actual graph, after interning. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem layout (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : inputs = none ∨ Unchanged l) :
    Edges l.program ∧ Readable l.program ∧ Wiring.Sound l.program ∧
      Wiring.Nested l.program ∧ Distributed l.program ∧ Wiring.LocalBodies l.program := by
  have source : ∃ plain, katlang_kernel.acquire t d profile ops policy none = .ok plain ∧
      l.program = {plain.program with names := l.program.names} ∧
      Words.Embeds plain.program.names l.program.names := by
    rcases localOnly with rfl | unused
    · exact ⟨l,run,rfl,.refl _⟩
    exact same_graph read fit image unused policy
  obtain ⟨plain,actual,same,words⟩ := source
  have room := without_resources fit
  have stored := available read room actual
  have sound := Wiring.connected read room actual
  have nested := Wiring.lists read room actual
  have edges := Wiring.route stored sound nested
  have change := Wiring.EagerStep.names plain.program l.program.names
  rw [same]
  exact ⟨extended words edges,readable stored.readable _,change.keeps sound,
    change.nested nested,change.counted (Wiring.distribution read room actual),
    change.localBodies (Wiring.eager read room actual)⟩

theorem walk (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : inputs = none ∨ Unchanged l) : Absent.Walk l :=
  first_walk read image (layout read fit run image localOnly).1

end RustM4.Configured.Unloaded
