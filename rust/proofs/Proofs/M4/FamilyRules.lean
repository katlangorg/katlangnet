import Proofs.M4.FamilyFlow

/-! Composition rules for primitive arena writes and parser steps. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

scoped macro "family_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Flow.refl _ _ _)
  | apply Pass.impossible
  | apply Pass.expr
  | (apply Pass.plan; rfl; intros; trivial)
  | (apply Pass.onTree; intro; intro hit; first | exact put hit | exact link hit | exact extend hit)
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact chain hit | exact allocate hit
           | exact emit hit | exact group hit | exact push_expr hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem begin_block (p : Parser) (i) :
    Stays p.tree p.declarations.tables.val p.stack (declarations.Parser.start_block p i) :=
  fun _ get {_} ok => Registry.scope ok get

theorem begin_group (p : Parser) (i) :
    Stays p.tree p.declarations.tables.val p.stack (declarations.Parser.start_parentheses p i) :=
  fun _ get {_} ok => Registry.scope ok get

end RustM4.ParserRoom.Registry.Pass
