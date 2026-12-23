import Relations.Storage

/-! The arena denotes one tree independently of allocation order. -/

namespace RustM3.Storage

open Aeneas.Std katlang_kernel RustM2 Syntax

variable {t : raw.Tree} {q : Query} {x y : Data}

set_option maxHeartbeats 4800000 in
theorem unique (h : Reads t q x) (g : Reads t q y) : x = y := by
  induction h generalizing y <;> cases g
  all_goals first | rfl | grind only

theorem nodeUnique {n : raw.Node} {a b} (h : Reads t (.node n) (.term a))
    (g : Reads t (.node n) (.term b)) : a = b :=
  Data.term.inj (unique h g)

theorem scopeUnique {id : raw.Body} {a b} (h : Reads t (.body id) (.scope a))
    (g : Reads t (.body id) (.scope b)) : a = b :=
  Data.scope.inj (unique h g)

theorem patternsUnique {id : raw.Patterns} {a b} (h : Reads t (.level id) (.patterns a))
    (g : Reads t (.level id) (.patterns b)) : a = b :=
  Data.patterns.inj (unique h g)

end RustM3.Storage
