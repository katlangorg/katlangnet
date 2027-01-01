import Proofs.M4.SourceLocatingNames
import Proofs.M4.SourceSettlingArena

/-! The lists of a detected program hold the patterns of the loaded program and
the names of the levels, and both are stored. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel
open SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

/-- A detected program is a stored program. -/
theorem source_detected_arena (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    Schedule.Arena g :=
  SourceSettling.detected_arena_of wide narrow few state clean
    (source_loaded_patterns state.toSettled.input)
    (source_settled_names narrow few state.toSettled clean)

end RustM4.Configured.SourceLocating
