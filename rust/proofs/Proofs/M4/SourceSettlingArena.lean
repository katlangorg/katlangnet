import Proofs.M4.SourceSettlingWidths

/-! The address bounds of a detected program. They need two facts about
names: those in the loaded parameter lists and those that a level binds. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (detected_of)

/-- With both facts about names, a detected program keeps every handle inside its tables. -/
theorem detected_arena_of {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}
    (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none)
    (loaded : ∀ ps ∈ l.program.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern l.program p)
    (names : ∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < a.program.names.words.val.length) : Schedule.Arena g := by
  have facts := detected_of narrow few state clean
  obtain ⟨_,start⟩ := state.start
  have same := (SourceScheduledSettlement.opened start).1
  exact facts.arena (same ▸ loaded) names (facts.size wide)

end RustM4.Configured.SourceSettling
