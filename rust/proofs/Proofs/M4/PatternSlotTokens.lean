import Proofs.M4.PatternClaimFlow

/-! Reading a token preserves all stored pattern and clause addresses. -/

namespace RustM4.ParserRoom.PatternSlots.Claims.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × Stack × Option raw.Node × grammar.Run) =>
    Funded p.tree p.stack out.2.1 out.2.2.2.2.1)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact .refl _ _
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact .refl _ _
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

theorem tildes (p : Parser) (first) :
    Balanced p.tree p.stack (grammar.Parser.tildes p first) := by
  intro result run
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact tildes_loop _ _ _ loop

theorem yield_node (p : Parser) (form span chain) :
    Balanced p.tree p.stack (expression.Parser.yield_node p form span chain) := by
  unfold expression.Parser.yield_node
  repeat' budget_step

theorem placeholder (p : Parser) (span) :
    Balanced p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  apply yield_node

theorem reference (p : Parser) (token grace span attached) :
    Balanced p.tree p.stack (grammar.Parser.reference p token grace span attached) := by
  unfold grammar.Parser.reference
  repeat' budget_step

theorem after_token (p : Parser) (token) :
    Balanced p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

theorem delimited (p : Parser) (what) :
    Balanced p.tree p.stack (expression.Parser.delimited p what) := by
  unfold expression.Parser.delimited
  repeat' first | apply begin_block | apply begin_group | budget_step

theorem brackets (p : Parser) (lhs) :
    Balanced p.tree p.stack (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' budget_step

theorem prefix_not (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' budget_step

theorem junk (p : Parser) (t issue) :
    Balanced p.tree p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | apply placeholder | budget_step

theorem unexpected (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | apply placeholder | budget_step

theorem initial_star (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | apply placeholder | budget_step

theorem identifier (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' first | apply tildes | apply reference | apply placeholder | budget_step

end RustM4.ParserRoom.PatternSlots.Claims.Pass

namespace RustM4.ParserRoom.PatternSlots.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

theorem tildes (p : Parser) (first) :
    Stays p.tree p.stack (grammar.Parser.tildes p first) :=
  fun q get => (Claims.Pass.tildes p first q get).toFlow

theorem yield_node (p : Parser) (form span chain) :
    Stays p.tree p.stack (expression.Parser.yield_node p form span chain) :=
  fun q get => (Claims.Pass.yield_node p form span chain q get).toFlow

theorem placeholder (p : Parser) (span) :
    Stays p.tree p.stack (expression.Parser.placeholder p span) :=
  fun q get => (Claims.Pass.placeholder p span q get).toFlow

theorem reference (p : Parser) (token grace span attached) :
    Stays p.tree p.stack (grammar.Parser.reference p token grace span attached) :=
  fun q get => (Claims.Pass.reference p token grace span attached q get).toFlow

theorem after_token (p : Parser) (token) :
    Stays p.tree p.stack (expression.Parser.after_token p token) :=
  fun q get => (Claims.Pass.after_token p token q get).toFlow

theorem delimited (p : Parser) (what) :
    Stays p.tree p.stack (expression.Parser.delimited p what) :=
  fun q get => (Claims.Pass.delimited p what q get).toFlow

theorem brackets (p : Parser) (lhs) :
    Stays p.tree p.stack (expression.Parser.brackets p lhs) :=
  fun q get => (Claims.Pass.brackets p lhs q get).toFlow

theorem prefix_not (p : Parser) :
    Stays p.tree p.stack (expression.Parser.prefix_not p) :=
  fun q get => (Claims.Pass.prefix_not p q get).toFlow

theorem junk (p : Parser) (t issue) :
    Stays p.tree p.stack (grammar.Parser.junk p t issue) :=
  fun q get => (Claims.Pass.junk p t issue q get).toFlow

theorem unexpected (p : Parser) (t) :
    Stays p.tree p.stack (grammar.Parser.unexpected p t) :=
  fun q get => (Claims.Pass.unexpected p t q get).toFlow

theorem initial_star (p : Parser) (t) :
    Stays p.tree p.stack (grammar.Parser.initial_star p t) :=
  fun q get => (Claims.Pass.initial_star p t q get).toFlow

theorem identifier (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.name p) :=
  fun q get => (Claims.Pass.identifier p q get).toFlow

end RustM4.ParserRoom.PatternSlots.Pass
