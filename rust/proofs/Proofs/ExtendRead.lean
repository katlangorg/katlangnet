import Relations.Storage
import Proofs.Arena

/-! Stable readings under growth of all storage regions. -/

namespace RustM3.Storage

open Aeneas.Std katlang_kernel RustM2 Arena

/-! A denotation is unaffected by allocations in any region.
A completed read also remains valid when reserved slots owned by the
continuation are populated. These statements need no equality instance
on the generated recursive data. -/

variable {t u v : raw.Tree} {q : Query} {x : Data}

def Includes {α} (fromVec toVec : Vec α) : Prop :=
  ∀ ⦃j : Nat⦄ ⦃x⦄, fromVec.val[j]? = some x → toVec.val[j]? = some x

structure Extends (t u : raw.Tree) : Prop where
  nodes : Includes t.nodes u.nodes
  bundles : Includes t.bundles u.bundles
  links : Includes t.links u.links
  bodies : Includes t.bodies u.bodies
  patterns : Includes t.patterns u.patterns
  groups : Includes t.groups u.groups

theorem Extends.refl (t : raw.Tree) : Extends t t :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

theorem Extends.trans (h : Extends t u) (g : Extends u v) : Extends t v :=
  ⟨fun _ _ p => g.nodes (h.nodes p),fun _ _ p => g.bundles (h.bundles p),
    fun _ _ p => g.links (h.links p),fun _ _ p => g.bodies (h.bodies p),
    fun _ _ p => g.patterns (h.patterns p),fun _ _ p => g.groups (h.groups p)⟩

theorem Reads.extend (r : Reads t q x) (h : Extends t u) : Reads u q x := by
  induction r
  case node h₁ _ ih => exact .node (h.nodes h₁) ih
  case bundle h₁ _ ih => exact .bundle (h.bundles h₁) ih
  case chain h₁ _ ih => exact .chain (h.links h₁) ih
  case body h₁ _ _ _ a b c => exact .body (h.bodies h₁) a b c
  case group h₁ _ ih => exact .group (h.groups h₁) ih
  case level h₁ _ ih => exact .level (h.patterns h₁) ih
  all_goals constructor <;> assumption

end RustM3.Storage
