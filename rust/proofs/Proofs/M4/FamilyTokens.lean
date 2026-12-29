import Proofs.M4.FamilyRules

/-! Names, placeholders and the two forms of delimiter entry. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × Stack × Option raw.Node × grammar.Run) =>
    Flow p.tree p.declarations.tables.val p.stack out.2.1 out.2.2.2.1.tables.val out.2.2.2.2.1)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact Flow.refl _ _ _
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact Flow.refl _ _ _
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

theorem tildes (p : Parser) (first) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.tildes p first) := by
  intro result run
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact tildes_loop _ _ _ loop

theorem yield_node (p : Parser) (form span chain) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.yield_node p form span chain) := by
  unfold expression.Parser.yield_node
  repeat' family_step

theorem placeholder (p : Parser) (span) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  apply yield_node

theorem reference (p : Parser) (token grace span attached) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.reference p token grace span attached) := by
  unfold grammar.Parser.reference
  repeat' family_step

theorem after_token (p : Parser) (token) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

theorem delimited (p : Parser) (what) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.delimited p what) := by
  unfold expression.Parser.delimited
  repeat' first | apply begin_block | apply begin_group | family_step

theorem brackets (p : Parser) (lhs) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' family_step

theorem prefix_not (p : Parser) :
    Stays p.tree p.declarations.tables.val p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' family_step

theorem junk (p : Parser) (t issue) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | apply placeholder | family_step

theorem unexpected (p : Parser) (t) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | apply placeholder | family_step

theorem initial_star (p : Parser) (t) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | apply placeholder | family_step

theorem identifier (p : Parser) :
    Stays p.tree p.declarations.tables.val p.stack (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' first | apply tildes | apply reference | apply placeholder | family_step

end RustM4.ParserRoom.Registry.Pass
